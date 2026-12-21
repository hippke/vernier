# SPDX-License-Identifier: GPL-3.0-or-later
"""Validation harness: Tier-0 checks, Tier-1 reference reproductions, and acceptance helpers.
driver (M3) and cost reports. CLI: `vernier test t0|t1 [...]` and `vernier accept <setup> [...]` (cli_test, cli_accept;
also `python -m vernier.accept ...`).

Tier 0 (benchmark/T0, BENCHMARK.md): `t0_check(outputs)` is the pass/fail table of benchmark/T0/check_t0.py (same keys,
same rules: null law KS p > 0.01 and 4 SE in mean and variance, 2F vs LAL peak bin identical and < 2 % at the peak,
loud injection within one bin, regression); `t0_engine_outputs` produces those outputs with Vernier plans on the T0
data through the prep and spectra primitives.

Tier 1 (tests/t1/<lead>/: *.plan.json, expected.json, reference_outcomes.npz, injections.json): a campaign produces
an outcome file with the same keys as the lead's reference_outcomes.npz, and `t1_analyse` applies the lead's own
decision rule (expected.json "analysis") through the shared efficiency library to both, so engine and lead numbers come
from one implementation. `t1_compare` applies the M1 rule (D90 within the combined 1 sigma, cost not above the lead's).
"""
import argparse
import json
import math
import os
import sys
import time
from pathlib import Path

import numpy as np

from . import efficiency as eff

ROOT = Path(__file__).resolve().parents[2]
T0_DIR = Path(os.environ.get("VERNIER_T0_DIR", "benchmark/T0"))
T2_DIR = Path(os.environ.get("VERNIER_T2_DIR", "benchmark/T2"))
T1_DIR = Path(os.environ.get("VERNIER_T1_DIR", ROOT / "tests" / "t1"))
LEADS = ("i10", "i40k", "i100")
T0_SEEDS = range(10)
T0_KINDS = ("noise", "loudC", "weakC", "loudV", "weakV")


# =====================================================================================================================
# Tier 0
# =====================================================================================================================
def parse_law(s):
    """'chi2,dof=4' | 'chi2,dof=K,scale=S' | 'ncx2,dof=K,nc=L' | 'norm,loc=M,scale=S' -> scipy frozen law."""
    from scipy import stats
    name, *kv = [t.strip() for t in str(s).split(",")]
    p = {k: float(v) for k, v in (t.split("=") for t in kv)}
    if name == "chi2":
        return stats.chi2(p.get("dof", 4), scale=p.get("scale", 1.0))
    if name == "ncx2":
        return stats.ncx2(p["dof"], p["nc"], scale=p.get("scale", 1.0))
    if name == "norm":
        return stats.norm(p.get("loc", 0.0), p.get("scale", 1.0))
    raise ValueError(f"unknown law {s}")


def _t0_meta(t0_dir):
    with open(Path(t0_dir) / "grid.json") as f:
        grid = json.load(f)
    with open(Path(t0_dir) / "inj.json") as f:
        inj = json.load(f)
    return grid, inj


def t0_check(outputs, prev=None, rtol=0.0, t0_dir=None, refs=None):
    """Tier-0 table: list of (check, sky, ok (True/False/None = n/a), detail), as benchmark/T0/check_t0.py.

    outputs, prev: dicts (or npz files) with the keys of check_t0.py: twoF_<sky>_<kind>_s<seed> (nF, nFd) on the
    reference grid, stat_<sky>_noise_s<seed> + law, peak_<sky>_loud_s<seed>, bin_f, bin_fd.
    refs: {sky: {key: array}} LAL reference 2F (default: t0_dir/ref/twoF_<sky>.npz, loaded lazily)."""
    from scipy import stats
    t0_dir = Path(t0_dir or T0_DIR)
    O = _as_dict(outputs)
    G, INJ = _t0_meta(t0_dir)
    law_s = str(O["law"]) if "law" in O else "chi2,dof=4"
    law = parse_law(law_s)
    bin_f = float(O["bin_f"]) if "bin_f" in O else G["dFreq"]
    bin_fd = float(O["bin_fd"]) if "bin_fd" in O else G["df1dot"]
    rows = []
    for sky in ("C", "V"):
        has2F = any(k.startswith(f"twoF_{sky}_") for k in O)
        hasS = any(k.startswith(f"stat_{sky}_noise") for k in O)
        if not (has2F or hasS or any(k.startswith(f"peak_{sky}_") for k in O)):
            continue
        R = refs[sky] if refs is not None else _as_dict(t0_dir / "ref" / f"twoF_{sky}.npz")
        # 1 null law
        samp = []
        for s in T0_SEEDS:
            if f"stat_{sky}_noise_s{s}" in O:
                samp.append(np.ravel(O[f"stat_{sky}_noise_s{s}"]).astype(float))
            elif f"twoF_{sky}_noise_s{s}" in O:
                samp.append(np.asarray(O[f"twoF_{sky}_noise_s{s}"], float)[::12, 2])
        if samp:
            x = np.concatenate(samp)
            n = x.size
            mu, var = law.mean(), law.var()
            g2 = float(law.stats(moments="k"))
            zm = (x.mean() - mu) / np.sqrt(var / n)
            zv = (x.var(ddof=1) - var) / (var * np.sqrt((g2 + 2) / n))
            p = stats.kstest(x, law.cdf).pvalue
            ok = bool(p > 0.01 and abs(zm) < 4 and abs(zv) < 4)
            rows.append(("1 null law", sky, ok, f"law {law_s}; n {n} ({len(samp)} seeds); mean {x.mean():.4f} "
                         f"(mu {mu:.4f}, z {zm:+.2f}); var {x.var(ddof=1):.4f} (sigma2 {var:.4f}, z {zv:+.2f}); "
                         f"KS p {p:.3g}"))
        else:
            rows.append(("1 null law", sky, None, "no stat_/twoF_ noise outputs"))
        # 2 2F vs LAL
        injk = f"loud{sky}"
        inj = INJ["injections"][injk]
        if has2F:
            worst_peak = worst_reg = 0.0
            same, nseed, missing, shape_err = True, 0, [], None
            for s in T0_SEEDS:
                k = f"twoF_{sky}_{injk}_s{s}"
                if k not in O:
                    missing.append(s)
                    continue
                M = np.asarray(O[k], float)
                L = np.asarray(R[f"{injk}_s{s}"], float)
                if M.shape != L.shape:
                    shape_err = f"shape {M.shape} != reference {L.shape}"
                    break
                nseed += 1
                iL = np.unravel_index(np.argmax(L), L.shape)
                iM = np.unravel_index(np.argmax(M), M.shape)
                same &= iL == iM
                worst_peak = max(worst_peak, abs(M[iL] - L[iL]) / L[iL])
                reg = L >= 0.25 * L[iL]
                worst_reg = max(worst_reg, float(np.max(np.abs(M[reg] - L[reg]) / L[reg])))
            if shape_err:
                rows.append(("2 2F vs LAL", sky, False, shape_err))
            else:
                nz = [np.sqrt(np.mean((np.asarray(O[f"twoF_{sky}_noise_s{s}"], float) - R[f"noise_s{s}"]) ** 2))
                      for s in T0_SEEDS if f"twoF_{sky}_noise_s{s}" in O]
                ok = bool(same and worst_peak < 0.02 and nseed == 10)
                rows.append(("2 2F vs LAL", sky, ok, f"{nseed}/10 seeds; peak bin identical: {bool(same)}; max rel "
                             f"err at peak {worst_peak:.2e} (< 2e-2); max rel err where 2F >= 0.25 peak "
                             f"{worst_reg:.2e}; noise rms diff " + (f"{max(nz):.3g}" if nz else "n/a")
                             + (f"; missing seeds {missing}" if missing else "")))
        else:
            rows.append(("2 2F vs LAL", sky, None, "no twoF_ outputs (method computes no coherent 2F)"))
        # 3 loud injection recovered within one bin
        res = []
        for s in T0_SEEDS:
            if f"peak_{sky}_loud_s{s}" in O:
                fp, fdp = np.asarray(O[f"peak_{sky}_loud_s{s}"], float)[:2]
            elif f"twoF_{sky}_{injk}_s{s}" in O:
                M = np.asarray(O[f"twoF_{sky}_{injk}_s{s}"], float)
                i, j = np.unravel_index(np.argmax(M), M.shape)
                fp, fdp = G["Freq"] + i * G["dFreq"], G["f1dot"] + j * G["df1dot"]
            else:
                continue
            res.append((abs(fp - inj["Freq"]) / bin_f, abs(fdp - inj["f1dot"]) / bin_fd))
        if res:
            r = np.array(res)
            ok = bool(len(res) == 10 and np.all(r <= 1.0 + 1e-9))
            rows.append(("3 loud recovered", sky, ok, f"{len(res)}/10 seeds; max |df|/bin_f {r[:, 0].max():.2f}, "
                         f"max |dfd|/bin_fd {r[:, 1].max():.2f} (bins {bin_f:.3g} Hz, {bin_fd:.3g} Hz/s)"))
        else:
            rows.append(("3 loud recovered", sky, None, "no peak_/twoF_ loud outputs"))
        wk = f"weak{sky}"
        wi = INJ["injections"][wk]["grid_index"]
        if all(f"twoF_{sky}_{wk}_s{s}" in O for s in T0_SEEDS):
            m = np.mean([np.asarray(O[f"twoF_{sky}_{wk}_s{s}"])[wi[0], wi[1]] for s in T0_SEEDS])
            lv = np.mean([R[f"{wk}_s{s}"][wi[0], wi[1]] for s in T0_SEEDS])
            rows.append(("info weak inj", sky, None, f"mean 2F at injected cell over seeds: impl {m:.2f}, LAL {lv:.2f}"))
    if prev is not None:
        P = _as_dict(prev)
        common = sorted(set(O) & set(P))
        bad = []
        for k in common:
            x, y = np.asarray(O[k]), np.asarray(P[k])
            if x.shape != y.shape:
                bad.append(f"{k}: shape")
                continue
            if x.dtype.kind in "fc":
                same = np.array_equal(x, y, equal_nan=True) if rtol == 0 else \
                    np.allclose(x, y, rtol=rtol, atol=0, equal_nan=True)
                if not same:
                    bad.append(f"{k}: max rel {np.nanmax(np.abs(x - y) / np.maximum(np.abs(y), 1e-30)):.2e}")
            elif not np.array_equal(x, y):
                bad.append(f"{k}: differs")
        rows.append(("4 regression", "-", not bad, f"{len(common)} common arrays; "
                     + ("bit-identical" if rtol == 0 else f"rtol {rtol}") + ("" if not bad else "; FAIL: "
                                                                               + "; ".join(bad[:5]))))
    else:
        rows.append(("4 regression", "-", None, "not run (no --prev)"))
    return rows


def table_md(rows):
    lines = ["| check | sky | result | detail |", "|---|---|---|---|"]
    for c, s, ok, d in rows:
        lines.append(f"| {c} | {s} | {'n/a' if ok is None else ('PASS' if ok else 'FAIL')} | {d} |")
    return "\n".join(lines)


def all_pass(rows):
    return all(ok is None or bool(ok) for _, _, ok, _ in rows)


# vernier-timing/1 tables of the T0 data set (both skies, 600-s grid; fixture in the repository)
T0_TIMING = Path(os.environ.get("VERNIER_T0_TIMING",
                                Path(__file__).resolve().parents[2] / "tests" / "unit" / "data" / "t0_timing.npz"))


def t0_data_desc(seed, kind, t0_dir=None, timing=None):
    """`vernier-data/1` description (docs/data.md) of a T0 data set (data/s<seed>_<kind>.npz, the
    benchmark npz format). timing: the description's timing entry ({"file": path} of vernier-timing/1 tables, or
    {"lal": {...}}), or a path; default: T0_TIMING if present, else lalpulsar. vernier.run resolves the description
    for the plan's sky (vernier.ephem.load_data_description)."""
    npz = Path(t0_dir or T0_DIR) / "data" / f"s{seed}_{kind}.npz"
    if timing is None:
        timing = {"file": str(T0_TIMING)} if T0_TIMING.exists() else {"lal": {"dt": 60}}
    elif not isinstance(timing, dict):
        timing = {"file": str(timing)}
    return {"schema": "vernier-data/1", "source": "npz", "npz": str(npz.resolve()), "detectors": ["H1", "L1"],
            "noise": {"kind": "known", "sqrt_sn": [1.0, 1.0]}, "timing": timing}


def candidates_on_grid(cands, grid, fd_tol=0.5, f_tol=0.5):
    """Place final-stage candidate statistics on the T0 reference grid (nF, nFd): candidates within f_tol / fd_tol
    grid cells of a grid node; NaN where the engine produced none (check 2 then fails on shape/NaN)."""
    out = np.full((grid["nF"], grid["nFd"]), np.nan)
    i = (np.asarray(cands["f"], float) - grid["Freq"]) / grid["dFreq"]
    j = (np.asarray(cands["fd"], float) - grid["f1dot"]) / grid["df1dot"]
    ii, jj = np.rint(i).astype(int), np.rint(j).astype(int)
    ok = (np.abs(i - ii) <= f_tol) & (np.abs(j - jj) <= fd_tol) & (ii >= 0) & (ii < grid["nF"]) & (jj >= 0) & \
        (jj < grid["nFd"])
    stat = np.asarray(cands["stat"], float)
    for a, b, s in zip(ii[ok], jj[ok], stat[ok]):
        if not s <= out[a, b]:
            out[a, b] = s
    return out


def t0_engine_outputs(plans, timing_fn=None, t0_dir=None, run_kw=None):
    """Run Vernier's T0 plans (dict sky -> plan with a single coherent stage on the reference grid, x = 0) on the T0
    data and collect check_t0 outputs. timing_fn(sky) -> timing entry of the data description (default: T0_TIMING,
    which holds both skies)."""
    import tempfile
    from .run import run
    t0_dir = Path(t0_dir or T0_DIR)
    grid, _ = _t0_meta(t0_dir)
    out = {}
    for sky, plan in plans.items():
        timing = timing_fn(sky) if timing_fn else None
        for s in T0_SEEDS:
            for kind in ("noise", f"loud{sky}", f"weak{sky}"):
                # a fresh run directory per data set: checkpoints are keyed by plan and data *layout*, and all T0 data
                # sets of a sky share one layout (a common directory would resume the first data set's result)
                with tempfile.TemporaryDirectory() as tmp:
                    res = run(plan, data=t0_data_desc(s, kind, t0_dir, timing), uncertified=True,
                              out_dir=tmp, **(run_kw or {}))
                    out[f"twoF_{sky}_{kind}_s{s}"] = candidates_on_grid(res.candidates, grid).astype(np.float32)
    return out


def engine_available(plan, data, lib=None, out_dir=None):
    """True when Vernier can execute `plan` on `data` with the real primitives; False when a primitive is still the
    unimplemented stub (VN_ENOTIMPL). Any other error propagates."""
    import tempfile
    from . import lowlevel
    from .run import run
    with tempfile.TemporaryDirectory() as tmp:
        try:
            run(plan, data=data, uncertified=True, out_dir=out_dir or tmp, lib=lib)
        except lowlevel.VernierError as e:
            if e.status == 1:
                return False
            raise
    return True


# =====================================================================================================================
# Tier 1
# =====================================================================================================================
def load_lead(lead, t1_dir=None):
    """{'dir', 'expected', 'plans': {name: path}, 'reference': npz dict, 'injections': json} of a lead."""
    d = Path(t1_dir or T1_DIR) / lead
    with open(d / "expected.json") as f:
        exp = json.load(f)
    out = {"dir": d, "expected": exp, "plans": {k: d / v for k, v in exp["plans"].items()}}
    if (d / "reference_outcomes.npz").exists():
        out["reference"] = _as_dict(d / "reference_outcomes.npz")
    if (d / "injections.json").exists():
        with open(d / "injections.json") as f:
            out["injections"] = json.load(f)
    return out


def t1_analyse(analysis, outcomes, nboot=None, seed=None):
    """Apply a lead's decision rule (expected.json 'analysis') to an outcome set (reference or engine; same keys) and
    return the efficiency result (threshold, D90, D95 with bootstrap sd, table) from vernier.efficiency."""
    a = analysis
    O = _as_dict(outcomes)
    nb = a.get("nboot", 200) if nboot is None else nboot
    sd = a.get("seed", 0) if seed is None else seed
    kind = a["kind"]
    if kind == "region_empirical":
        p = eff.per_region_fa(a["fa"], a["n_regions_per_run"])
        thr = eff.region_threshold(O["noise_region_S2_finite"], p, int(O["noise_n_regions"]))
        m = np.asarray(O["inj_wander"]) == 0 if "inj_wander" in O else slice(None)
        D = np.asarray(O["inj_D"], float)[m]
        det = np.asarray(O["inj_S2_near"], float)[m] > thr
        res = eff.analyse(D, det, a.get("model", "mixture"), nboot=nb, seed=sd)
        res.update(threshold=thr, p_region=p, n_regions=int(O["noise_n_regions"]))
        return res
    if kind == "box_empirical":
        S = np.asarray(O["inj_stat"], float)
        amps = np.asarray(O["amps"], float)
        inj = [(amps[np.isfinite(r)], r[np.isfinite(r)]) for r, h in zip(S, np.asarray(O["has_inj"], bool)) if h]
        return eff.analyse_with_noise(O["noise_stat"], inj, a["alpha"], a.get("model", "logistic"), nboot=nb, seed=sd)
    if kind == "fixed":
        key = a.get("stat_key", "final_max_x1_90")
        D = np.asarray(O["inj_D"], float)
        det = np.asarray(O[key], float) >= a["x"]
        res = eff.analyse(D, det, a.get("model", "logistic"), nboot=nb, seed=sd)
        res["threshold"] = float(a["x"])
        return res
    raise ValueError(f"unknown T1 analysis kind {kind!r}")


def t1_reanalyse(lead, nboot=None, t1_dir=None):
    """The lead's own outcomes through the shared library (harness self-check; expected.json reference)."""
    L = load_lead(lead, t1_dir)
    return t1_analyse(L["expected"]["analysis"], L["reference"], nboot=nboot)


def t1_compare(lead, result, cost=None, t1_dir=None, k=1.0):
    """M1 rule for one lead: D90 within k combined sigma of the lead's (reference) D90; cost (if given, see
    t1_cost_summary) not above the lead's. Returns {'ok', 'depth': {...}, 'cost': {...}}."""
    exp = load_lead(lead, t1_dir)["expected"]
    ref = exp["reference"]
    ok_d, z = eff.compare(result["D90"], result.get("D90_sd", 0.0), ref["D90"], ref["D90_sd"], k)
    out = {"lead": lead, "depth": {"D90": result["D90"], "D90_sd": result.get("D90_sd"), "lead_D90": ref["D90"],
                                   "lead_D90_sd": ref["D90_sd"], "z": z, "ok": bool(ok_d)}}
    ok = ok_d
    if cost is not None:
        c = _cost_rule(exp["cost"], cost)
        out["cost"] = c
        ok = ok and c["ok"]
    out["ok"] = bool(ok)
    return out


def _cost_rule(lead_cost, cost):
    """cost: {'b_excl_per_hz', 'b_incl_per_box', 'wall_s_per_box', 'cpu_s', 'peak_rss_bytes'} (what applies)."""
    checks = []
    if "kernels_b" in lead_cost and "b_excl_per_hz" in cost:          # I10: search kernels per Hz of data band
        checks.append(("b_excl per Hz", cost["b_excl_per_hz"], lead_cost["kernels_b"],
                       cost["b_excl_per_hz"] <= lead_cost["kernels_b"]))
    if "b" in lead_cost and "b_incl_per_box" in cost:                  # I40K: b and wall per box within 15 %
        tol = lead_cost.get("tolerance", 0.15)
        checks.append(("b incl per box", cost["b_incl_per_box"], lead_cost["b"],
                       cost["b_incl_per_box"] <= lead_cost["b"] * (1 + tol)))
    if "wall_s" in lead_cost and "wall_s_per_box" in cost:
        tol = lead_cost.get("tolerance", 0.15)
        checks.append(("wall per box", cost["wall_s_per_box"], lead_cost["wall_s"],
                       cost["wall_s_per_box"] <= lead_cost["wall_s"] * (1 + tol)))
    if "cpu_s_max" in lead_cost and "cpu_s" in cost:                   # I100: CPU-s and RAM
        checks.append(("CPU-s", cost["cpu_s"], lead_cost["cpu_s_max"], cost["cpu_s"] <= lead_cost["cpu_s_max"]))
    if "ram_bytes_max" in lead_cost and "peak_rss_bytes" in cost:
        checks.append(("peak RSS", cost["peak_rss_bytes"], lead_cost["ram_bytes_max"],
                       cost["peak_rss_bytes"] <= lead_cost["ram_bytes_max"]))
    return {"checks": [{"what": w, "engine": float(e), "lead": float(l), "ok": bool(o)} for w, e, l, o in checks],
            "ok": bool(checks) and all(o for *_, o in checks)}


def t1_cost_summary(reports, data_band_hz=None):
    """Per-box cost from vernier-run-report/1 documents of a campaign (one per box): means of b incl / excl, wall,
    CPU-s, max peak RSS; per Hz of data band if data_band_hz is given."""
    reps = [_load_json(r) for r in reports]
    if not reps:
        raise ValueError("no run reports")
    c = [r["cost"] for r in reps]
    # I9: core-seconds first (1 thread: core_s per box; 8 threads: wall per box), normalised by the machine's
    # reference score when the reports carry one; b second
    by_thr = {}
    for r, x in zip(reps, c):
        by_thr.setdefault(int(x.get("threads", r.get("host", {}).get("threads", 1))), []).append(x)
    core = [x.get("core_s", x["cpu_s"]) for x in c]
    out = {"n_boxes": len(reps),
           "core_s_per_box": float(np.mean(core)),
           "core_s_per_box_1t": float(np.mean([x.get("core_s", x["cpu_s"]) for x in by_thr[1]])) if 1 in by_thr
           else None,
           "wall_s_per_box_8t": float(np.mean([x["wall_s"] for x in by_thr[8]])) if 8 in by_thr else None,
           "core_s_norm_per_box": (float(np.mean([x["core_s_norm"] for x in c]))
                                   if all(x.get("core_s_norm") is not None for x in c) else None),
           "machine": sorted({r.get("machine", {}).get("fingerprint_id", "?") for r in reps}),
           "threads": sorted(by_thr),
           "price_set": c[0]["price_set"],
           "b_incl_per_box": float(np.mean([x["b_incl"] for x in c])),
           "b_excl_per_box": float(np.mean([x["b_excl"] for x in c])),
           "pass_b_per_box": float(np.mean([x["pass_b"] for x in c])),
           "wall_s_per_box": float(np.mean([x["wall_s"] for x in c])),
           "cpu_s": float(np.mean([x["cpu_s"] for x in c])),
           "peak_rss_bytes": int(max(x["peak_rss_bytes"] for x in c)),
           "tiling_overhead": float(np.mean([x["tiling_overhead"] or 0.0 for x in c])),
           "pass_s_per_box": float(np.mean([_stage_ns(x, -1) for x in c])) / 1e9,
           "search_s_per_box": float(np.mean([sum(_stage_ns(x, k) for k in range(len(x.get("per_stage", [])) - 1))
                                              for x in c])) / 1e9,
           "status": sorted({r["status"] for r in reps})}
    if data_band_hz:
        out["b_excl_per_hz"] = out["b_excl_per_box"] / data_band_hz
        out["b_incl_per_hz"] = out["b_incl_per_box"] / data_band_hz
    return out


def _stage_ns(cost, k):
    """Primitive ns of stage k of a run report's cost section (k = -1: the barycentring pass)."""
    return float(sum(r["ns"] for r in cost.get("per_stage", []) if r["k"] == k))


# ---- outcome extraction from candidates (engine campaigns) -----------------------------------------------------------
def box_max(cands):
    """Largest final statistic in the box (I40K S1max); -inf without candidates."""
    s = np.asarray(cands["stat"], float)
    return float(s.max()) if s.size else float("-inf")


def region_max(cands, lo, hi, width):
    """Per-region maxima of the final statistic by candidate frequency (I10 0.1-Hz regions)."""
    edges = np.arange(lo, hi - 1e-9, width)
    out = np.full(len(edges), -np.inf)
    f = np.asarray(cands["f"], float)
    s = np.asarray(cands["stat"], float)
    k = np.floor((f - lo) / width).astype(int)
    m = (k >= 0) & (k < len(edges))
    np.maximum.at(out, k[m], s[m])
    return out


def near_max(cands, f_inj, match_hz):
    """Largest final statistic within match_hz of the injected frequency (I10, I100 local windows)."""
    f = np.asarray(cands["f"], float)
    s = np.asarray(cands["stat"], float)
    m = np.abs(f - f_inj) < match_hz
    return float(s[m].max()) if m.any() else float("-inf")


class Campaign:
    """A Tier-1 injection campaign of one lead with the engine, producing an outcome file with the lead's
    reference_outcomes keys.

    engine(plan_path, data_spec) -> candidates dict (f, fd, fdd, stat ...) and a run report; data_spec describes one
    data set: {'kind': 'noise'|'inj', 'noise_seed', 'inj': parameters or None, 'D'}; the engine callable owns data
    generation (MFD / SFT writer) and the run (vernier.run). The campaign only enumerates the reference's
    realisations (injections.json), extracts the statistics, and analyses them with t1_analyse."""

    def __init__(self, lead, engine, plan="like_for_like", t1_dir=None):
        self.L = load_lead(lead, t1_dir)
        self.lead, self.engine = lead, engine
        self.plan = self.L["plans"][plan]
        self.reports = []

    def specs(self, n_noise=None, n_inj=None):
        exp, rows = self.L["expected"], self.L["injections"]["rows"]
        kind = exp["analysis"]["kind"]
        if kind == "box_empirical":
            noise = [{"kind": "noise", "noise_seed": r["noise_seed"], "r": r["r"]} for r in rows][:n_noise]
            inj = [{"kind": "inj", "noise_seed": r["noise_seed"], "r": r["r"], "inj": r["inj"], "D": D}
                   for r in rows if "inj" in r for D in r["amps"]]
            if n_inj is not None:
                keep = sorted({s["r"] for s in inj})[:n_inj]
                inj = [s for s in inj if s["r"] in keep]
            return noise, inj
        if kind == "region_empirical":
            n = n_noise if n_noise is not None else exp["reference"]["n_noise_runs"]
            noise = [{"kind": "noise", "noise_seed": 1000 + i} for i in range(n)]
            inj = [{"kind": "inj", "noise_seed": r["noise_seed"], "inj": r, "D": r["D"]} for r in rows][:n_inj]
            return noise, inj
        inj = [{"kind": "inj", "inj": r, "D": r["D"], "i": r["i"]} for r in rows][:n_inj]
        return [], inj

    def run(self, n_noise=None, n_inj=None, out=None):
        a = self.L["expected"]["analysis"]
        noise, inj = self.specs(n_noise, n_inj)
        kind = a["kind"]
        O = {}
        if kind == "region_empirical":
            regs = []
            for s in noise:
                c, rep = self.engine(self.plan, s)
                self.reports.append(rep)
                regs.append(region_max(c, a["region_lo"], a["region_hi"], a["region_hz"]))
            regs = np.concatenate(regs) if regs else np.zeros(0)
            O["noise_region_S2_finite"] = np.sort(regs[np.isfinite(regs)])
            O["noise_n_regions"] = np.int64(regs.size)
            D, S = [], []
            for s in inj:
                c, rep = self.engine(self.plan, s)
                self.reports.append(rep)
                D.append(s["D"])
                S.append(near_max(c, _f_at(s["inj"]), a["match_hz"]))
            O["inj_D"], O["inj_S2_near"] = np.array(D, float), np.array(S, float)
            O["inj_wander"] = np.zeros(len(D), np.int64)
        elif kind == "box_empirical":
            # realisation by realisation: the noise box first, then its injections (same noise seed), so a data
            # generator / pass cache keyed by the noise realisation is reused for all amplitudes
            amps = sorted({s["D"] for s in inj})
            reals = sorted({s["r"] for s in inj})
            by_r = {}
            for s in inj:
                by_r.setdefault(s["r"], []).append(s)
            noise_stat = []
            S = np.full((len(noise), len(amps)), np.nan)
            for i, s in enumerate(noise):
                c, rep = self.engine(self.plan, s)
                self.reports.append(rep)
                noise_stat.append(box_max(c))
                for si in by_r.get(s["r"], []):
                    c, rep = self.engine(self.plan, si)
                    self.reports.append(rep)
                    S[i, amps.index(si["D"])] = box_max(c)
            O.update(noise_stat=np.array(noise_stat), amps=np.array(amps, float), inj_stat=S,
                     has_inj=np.array([s["r"] in reals for s in noise]))
        else:
            D, S = [], []
            for s in inj:
                c, rep = self.engine(self.plan, s)
                self.reports.append(rep)
                D.append(s["D"])
                S.append(near_max(c, _f_at(s["inj"]), a.get("match_hz", 1e9)))
            O["inj_D"], O[a.get("stat_key", "final_max_x1_90")] = np.array(D, float), np.array(S, float)
        self.timings = list(getattr(self.engine, "timings", []))
        if out is not None:
            np.savez_compressed(out, **O)
        return O


def window_plan(plan, inj, half_width_hz, ref_time=None):
    """A copy of `plan` whose box is the frequency window [f - w, f + w] around the injection's frequency at the
    plan's reference time (fd / fdd box unchanged), as the leads' local injection searches (I100 run_ours.py). The
    pass then covers only the window band (+ halo), not the full box; the threshold is the full-box one, so the
    window run is 'measured only' (its hash differs from the certified plan's)."""
    import copy
    p = copy.deepcopy(_load_json(plan))
    tref = p["box"]["ref_time_gps"]
    f = _f_at(inj)
    t_inj = float(inj.get("refTime", tref if ref_time is None else ref_time))
    f += float(inj.get("f1dot", inj.get("fd", 0.0))) * (tref - t_inj)
    lo, hi = p["box"]["f"]
    p["box"]["f"] = [max(lo, f - half_width_hz), min(hi, f + half_width_hz)]
    p["prep"]["tile"]["df_hz"] = min(p["prep"]["tile"]["df_hz"], 2 * half_width_hz)
    p.setdefault("meta", {})["window"] = {"f_inj": f, "half_width_hz": half_width_hz}
    return p


def _f_at(inj):
    return float(inj.get("Freq", inj.get("f")))


# ---- External Tier-1 data generators -> vernier.run ---------------------------------------------------------------------
LEAD_DATA = {
    # external module file (<root>/<lead>/code), timestamps, SFT band, noise seed rule, source reference time, sky
    "i10": {"code": "i10/code/pipe.py", "band": (398.50, 2.90), "ref": "T0", "sky": ("ALPHA", "DELTA")},
    "i40k": {"code": "i40k/code/prep.py", "band": ("FMIN", "BAND"), "ref": "TREF", "sky": ("ALPHA", "DELTA")},
    "i100": {"code": "i100/code/common.py", "band": ("SFT_FMIN", "SFT_BAND"), "ref": "TREF",
             "sky": ("ALPHA", "DELTA")},
}


class LeadData:
    """Data sets of an external Tier-1 campaign as vernier 'arrays' descriptions: noise SFTs from
    lalpulsar_Makefakedata_v5 with the campaign timestamps, band and noise seed, plus a noise-free MFD signal with the
    injection parameters (h0 = 1, scaled by 1 / D), added bin by bin (equal to MFD's own noise + signal up to
    float rounding). Needs lalsuite and an external reference campaign directory ($VERNIER_T1_REF). timing(lead) ->
    timing tables (vernier.ephem)."""

    def __init__(self, lead, r14=None, workdir=None, timing=None):
        import importlib.util
        self.lead, self.cfg = lead, LEAD_DATA[lead]
        r14 = Path(r14 or os.environ.get("VERNIER_T1_REF", "benchmark/T1"))
        path = r14 / self.cfg["code"]
        sys.path.insert(0, str(path.parent))
        spec = importlib.util.spec_from_file_location(f"lead_{lead}", path)
        self.mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.mod)
        self.workdir = Path(workdir or os.environ.get("VERNIER_T1_WORK", "/dev/shm"))
        self.timing = timing
        self._noise = (None, None)      # (noise seed, bins): one realisation is generated once for all its injections
        self._sig = (None, None)        # (source key, bins): one signal for all amplitudes of a realisation
        self.t_gen = 0.0

    def _const(self, x):
        return getattr(self.mod, x) if isinstance(x, str) else x

    def timestamps(self):
        m = self.mod
        if self.lead == "i10":
            return {X: m.T0 + np.nonzero(m.MASKS[X])[0] * m.TSFT for X in ("H1", "L1")}
        if self.lead == "i40k":
            return {X: np.asarray(m.TSTAMPS[X]) for X in ("H1", "L1")}
        return {X: np.loadtxt(self.workdir / f"ts_{X}.txt", dtype=np.int64) for X in ("H1", "L1")}  # gen_data.py

    def _mfd(self, outdir, seed=None, src=None):
        import glob
        import subprocess
        os.makedirs(outdir, exist_ok=True)
        ts = self.timestamps()
        tsf = []
        for X in ("H1", "L1"):
            fn = os.path.join(outdir, f"ts_{X}.txt")
            np.savetxt(fn, np.c_[ts[X], np.zeros_like(ts[X])], fmt="%d")
            tsf.append(fn)
        fmin, band = (self._const(v) for v in self.cfg["band"])
        cmd = ["lalpulsar_Makefakedata_v5", "--IFOs", "H1,L1", "--fmin", "%.6f" % fmin, "--Band", "%.6f" % band,
               "--timestampsFiles", ",".join(tsf), "--outSingleSFT", "--outSFTdir", outdir, "--outLabel", "x",
               "--SFTWindowType", "rectangular", "--Tsft", "1800"]
        if seed is not None:
            cmd += ["--sqrtSX", "1,1", "--randSeed", str(int(seed))]
        if src is not None:
            a, d = (self._const(v) for v in self.cfg["sky"])
            cmd += ["--injectionSources", "{Alpha=%.10f;Delta=%.10f;Freq=%.12f;f1dot=%.6e;f2dot=%.6e;refTime=%.3f;"
                    "h0=1.0;cosi=%.8f;psi=%.8f;phi0=%.8f}" % (a, d, src["f"], src["fd"], src["fdd"], src["ref"],
                                                             src["cosi"], src["psi"], src["phi0"])]
        subprocess.run(cmd, check=True, capture_output=True)
        return sorted(glob.glob(os.path.join(outdir, "*.sft")))

    @staticmethod
    def _bins(paths):
        import lalpulsar
        out = {}
        for X in ("H1", "L1"):
            fn = [p for p in paths if os.path.basename(p).startswith(X[0])]
            sv = lalpulsar.LoadSFTs(lalpulsar.SFTdataFind(fn[0], None), -1, -1)
            ep = np.array([v.epoch.gpsSeconds for v in sv.data], np.float64)
            out[X] = (ep, float(sv.data[0].f0), np.array([v.data.data for v in sv.data], np.complex64))
        return out

    def source(self, inj):
        f = float(inj.get("Freq", inj.get("f")))
        fd = float(inj.get("f1dot", inj.get("fd", 0.0)))
        fdd = float(inj.get("f2dot", inj.get("fdd", 0.0)))
        ref = float(inj.get("refTime", self._const(self.cfg["ref"])))
        return {"f": f, "fd": fd, "fdd": fdd, "ref": ref, "cosi": float(inj["cosi"]), "psi": float(inj["psi"]),
                "phi0": float(inj["phi0"])}

    def __call__(self, spec):
        import shutil
        t0 = time.monotonic()
        tag = f"vn_{self.lead}_{os.getpid()}"
        seed = spec.get("noise_seed", 4711)
        if self._noise[0] != seed:
            nd = self.workdir / (tag + "_n")
            self._noise = (seed, self._bins(self._mfd(str(nd), seed=seed)))
            shutil.rmtree(nd, ignore_errors=True)
        noise = self._noise[1]
        if spec["kind"] == "inj":
            src = self.source(spec["inj"])
            key = tuple(sorted(src.items()))
            if self._sig[0] != key:
                sd = self.workdir / (tag + "_s")
                self._sig = (key, self._bins(self._mfd(str(sd), src=src)))
                shutil.rmtree(sd, ignore_errors=True)
            sig = self._sig[1]
            noise = {X: (e, f0, b + sig[X][2] / np.float32(spec["D"])) for X, (e, f0, b) in noise.items()}
        self.t_gen += time.monotonic() - t0
        desc = {"source": "arrays", "noise": "known", "sqrt_sn_known": [1.0, 1.0],
                "arrays": [{"detector": X, "T_sft": 1800.0, "k0": int(round(f0 * 1800.0)), "t_start": e, "bins": b,
                            "sqrt_sn": None} for X, (e, f0, b) in noise.items()]}
        if self.timing is not None:
            desc["timing"] = self.timing(self.lead)
        return desc


class VernierEngine:
    """Campaign engine: data = LeadData (or any spec -> data description callable); runs vernier.run per data set and
    returns (candidates, run report). certificate=None runs 'measured only' (like-for-like plans)."""

    def __init__(self, data, certificate=None, price_table=None, out_root=None, **run_kw):
        self.data, self.cert, self.table = data, certificate, price_table
        self.out_root = Path(out_root or os.environ.get("VERNIER_T1_OUT", "vernier_t1_runs"))
        self.run_kw, self.n = run_kw, 0
        self.timings = []

    def __call__(self, plan_path, spec):
        from .run import run
        self.n += 1
        out = self.out_root / f"{spec['kind']}_{self.n:05d}"
        t0 = time.monotonic()
        data = self.data(spec)
        t1 = time.monotonic()
        res = run(str(plan_path), data=data, certificate=self.cert, uncertified=self.cert is None,
                  out_dir=out, price_table=self.table, **self.run_kw)
        self.timings.append({"data_s": t1 - t0, "run_s": time.monotonic() - t1})
        return res.candidates, res.report


# =====================================================================================================================
# Tier 2 (M3): acceptance against the competitors on the published setups (report, not pass/fail)
# =====================================================================================================================
def t2_setups(t2_dir=None):
    d = Path(t2_dir or T2_DIR) / "configs"
    return sorted(p.stem for p in d.glob("*.json")) if d.exists() else []


def accept(setup, plan, engine, competitor=None, n_noise=None, n_inj=None, t2_dir=None):
    """Tier-2 acceptance run: external cached noise boxes and injections (benchmark/T2), the
    engine-planned design, an equal-depth comparison with the competitor's cached results. Report only."""
    raise NotImplementedError("vernier accept (Tier 2): external benchmark suite not configured")


# =====================================================================================================================
# helpers and CLI
# =====================================================================================================================
def _as_dict(x):
    if isinstance(x, dict):
        return x
    with np.load(x, allow_pickle=False) as z:
        return {k: z[k] for k in z.files}


def _load_json(x):
    if isinstance(x, dict):
        return x
    with open(x) as f:
        return json.load(f)


def _fmt(res):
    s = f"D90 {res['D90']:.2f}"
    if "D90_sd" in res:
        s += f" +- {res['D90_sd']:.2f}"
    s += f", D95 {res['D95']:.2f}"
    if "D95_sd" in res:
        s += f" +- {res['D95_sd']:.2f}"
    if "threshold" in res:
        s += f" (threshold {res['threshold']:.6g})"
    return s


def cli_test(argv=None):
    """vernier test t0 [OUTPUTS.npz] [--prev P] [--rtol R] [--md F] | vernier test t1 [LEAD ...] [--nboot N]
    [--outcomes F] [--reports R ...]"""
    ap = argparse.ArgumentParser(prog="vernier test", description=cli_test.__doc__)
    sub = ap.add_subparsers(dest="tier", required=True)
    a0 = sub.add_parser("t0", help="Tier-0 checks of an outputs file (default: LAL's self-check outputs)")
    a0.add_argument("outputs", nargs="?")
    a0.add_argument("--prev")
    a0.add_argument("--rtol", type=float, default=0.0)
    a0.add_argument("--md")
    a0.add_argument("--t0-dir", default=None)
    a1 = sub.add_parser("t1", help="Tier-1: re-analyse the leads' outcomes (or an engine outcome file) and compare")
    a1.add_argument("leads", nargs="*", default=list(LEADS))
    a1.add_argument("--nboot", type=int, default=None, help="bootstrap size (default: the lead's)")
    a1.add_argument("--outcomes", help="engine outcome file (npz, keys of the lead's reference_outcomes.npz)")
    a1.add_argument("--reports", nargs="*", default=[], help="run reports of the campaign (cost check)")
    a1.add_argument("--band-hz", type=float, default=None, help="data band per box for b per Hz (I10)")
    a1.add_argument("--json", help="write the results here")
    a = ap.parse_args(argv)
    if a.tier == "t0":
        t0_dir = Path(a.t0_dir or T0_DIR)
        outputs = a.outputs or (t0_dir / "lal_selfcheck.npz")
        rows = t0_check(outputs, prev=a.prev, rtol=a.rtol, t0_dir=t0_dir)
        txt = table_md(rows)
        print(txt)
        if a.md:
            Path(a.md).write_text(txt + "\n")
        return 0 if all_pass(rows) else 1
    out, rc = {}, 0
    for lead in a.leads:
        t = time.monotonic()
        L = load_lead(lead)
        if a.outcomes:
            res = t1_analyse(L["expected"]["analysis"], a.outcomes, nboot=a.nboot)
            cost = t1_cost_summary(a.reports, a.band_hz) if a.reports else None
            cmp_ = t1_compare(lead, res, cost)
            print(f"{lead}: engine {_fmt(res)}; lead {L['expected']['reference']['D90']:.2f} +- "
                  f"{L['expected']['reference']['D90_sd']:.2f}: {'PASS' if cmp_['ok'] else 'FAIL'} "
                  f"(z {cmp_['depth']['z']:+.2f})")
            rc |= 0 if cmp_["ok"] else 1
            out[lead] = {"result": _jsonable(res), "compare": cmp_}
        else:
            res = t1_reanalyse(lead, nboot=a.nboot)
            ref = L["expected"]["reference"]
            ok = abs(res["D90"] - ref["D90"]) <= 0.01 * ref["D90_sd"] + 0.005
            print(f"{lead}: lead outcomes through vernier.efficiency: {_fmt(res)}; lead's analysis D90 "
                  f"{ref['D90']:.4f} +- {ref['D90_sd']:.3f}: {'PASS' if ok else 'FAIL'} "
                  f"({time.monotonic() - t:.1f} s)")
            rc |= 0 if ok else 1
            out[lead] = {"result": _jsonable(res), "reference": ref}
    if a.json:
        with open(a.json, "w") as f:
            json.dump(out, f, indent=1)
    return rc


def cli_accept(argv=None):
    """vernier accept <setup> (Tier 2, M3)."""
    ap = argparse.ArgumentParser(prog="vernier accept", description=cli_accept.__doc__)
    ap.add_argument("setup", nargs="?", help="T2 setup name; without: list the setups")
    a = ap.parse_args(argv)
    if not a.setup:
        print("\n".join(t2_setups()) or f"no T2 setups under {T2_DIR}")
        return 0
    try:
        accept(a.setup, None, None)
    except NotImplementedError as e:
        print(str(e), file=sys.stderr)
        return 2
    return 0


def _jsonable(x):
    if isinstance(x, dict):
        return {str(k): _jsonable(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [_jsonable(v) for v in x]
    if isinstance(x, (np.floating, float)):
        return None if not math.isfinite(float(x)) else float(x)
    if isinstance(x, np.integer):
        return int(x)
    return x


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if not argv or argv[0] not in ("test", "accept"):
        print("usage: python -m vernier.accept test t0|t1 ... | accept <setup>", file=sys.stderr)
        return 2
    return cli_test(argv[1:]) if argv[0] == "test" else cli_accept(argv[1:])


if __name__ == "__main__":
    sys.exit(main())
