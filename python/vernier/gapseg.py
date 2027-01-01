# SPDX-License-Identifier: GPL-3.0-or-later
"""Data-aware ladders on gapped data and their certificate.

The fixed-threshold gap law (gap_law.py) showed that on realistic O3 gap patterns the short-segment (power-spectra) stages lose
most of their depth because the stage threshold x_k is set for the FULL dof 4 N_k while the executor sums only the
segment/detector terms that hold data (e1400 stage 0: 6736 of 8192 dof; the gapped null mean sits ~12 sigma below x).
The data-aware ladder changes the statistic in two ways (APPROXIMATE class, executor knobs, plan-level opt-in):

  (a) adapt_dof (stage select): the executor counts, per tile, the ACTIVE dof d_act of the stage statistic (2 per
      provider segment and detector term that holds data and passes the mask (b)) and sets x_k = Q^-1_{chi2, d_act}(q_t)
      with the plan's per-template tail q_t (= q for chi2_tail, = Q_dof(x) for union_final).  The false-alarm law of
      every tile is the planned one (the stage statistic under noise is chi2(d_act) exactly: each kept term is
      normalised by its own valid samples), so the survivor/cost model of the plan holds at the planned q.
  (b) min_valid_frac (fft_seg power provider): a detector term of a segment is used only if it has at least
      ceil(frac x n_seg_samp) valid samples; poorly covered terms add full noise (chi2_2) but little signal.

Certificate (lower bound for the Lean power hypothesis; no Lean change).  For a stage with adapt_dof, let A be the
terms that are active for EVERY admissible timing (surely active), U the terms that may be active (d_A <= d_act <= d_U).
The executed statistic is S = S_A + S_rest with S_A ~ ncx2(d_A, lambda_A), S_rest >= 0, and x(d_act) <= x(d_U) (the
chi2 quantile increases with dof), so P(S > x(d_act)) >= P(S_A > x(d_U)): the miss law is F_ncx2(x(d_U); d_A, lambda_A)
with lambda_A from the covered seconds of the surely active terms only.  Stages without adapt_dof keep the plan's x
and the gap law's miss at (x; d_A, lambda_A).  The mismatch amplification a_k is gap_law's generalised eigenvalue over
the surely active covered intervals.

Timing: the band series is in SSB time; a detector sample at detector time t_e lands at t_q = t_e + Delta(t_q)
(prep/bandseries.c: te = tq - delay(tq)).  With the data's timing tables (layout["delay"]) the SFT intervals are
shifted by the delay (margin DELAY_TOL_S for the sampling and the per-block quadratic delay model); without them the
shift is only known to lie in [-DELAY_MAX_S, DELAY_MAX_S] and A / U are taken over that whole range.  (gap_law ignores
the shift; this law uses the shifted intervals for every stage.)
"""
import copy
import math

import numpy as np
from scipy import stats

from . import gap_law as gl

DELAY_MAX_S = 500.0       # |Roemer + Einstein + Shapiro| bound when the timing tables are not given
DELAY_TOL_S = 4.0         # timing-table interpolation, per-block quadratic delay model, sample rounding
POWER_KINDS = ("fft_seg", "sc_a")


# ------------------------------------------------------------------------------------------------ layout / timing
def layout_with_delay(layout, delay_tables):
    """layout + {'delay': {X: (t_grid, delay)}} (t_grid in GPS seconds, delay in seconds, SSB minus detector time)."""
    lay = dict(layout)
    lay["delay"] = {X: (np.asarray(t, dtype=float), np.asarray(d, dtype=float)) for X, (t, d) in delay_tables.items()}
    return lay


def layout_from_data(data):
    """gap layout + delay tables from a vernier data dict ('arrays' with t_start, 'timing' with t0_gps/dt/delay)."""
    lay = gl.layout_from_data(data)
    tabs = {}
    for arr, tm in zip(data["arrays"], data.get("timing") or []):
        d = np.asarray(tm["delay"], dtype=float)
        tabs[arr["detector"]] = (float(tm["t0_gps"]) + float(tm["dt"]) * np.arange(d.size), d)
    return layout_with_delay(lay, tabs) if tabs else lay


def _shifted_intervals(layout, X):
    """(lo_iv, hi_iv): SFT intervals in band-series (SSB) time, shrunk / expanded by the timing uncertainty."""
    iv = gl._intervals(layout, X)
    if iv.shape[0] == 0:
        return iv, iv
    tabs = (layout.get("delay") or {}).get(X)
    if tabs is not None:
        t, d = tabs
        da = np.interp(iv[:, 0], t, d)
        db = np.interp(iv[:, 1], t, d)
        c = np.column_stack([iv[:, 0] + da, iv[:, 1] + db])
        tol = DELAY_TOL_S
    else:
        c = iv.copy()
        tol = DELAY_MAX_S
    lo = np.column_stack([c[:, 0] + tol, c[:, 1] - tol])
    lo = lo[lo[:, 1] > lo[:, 0]]
    hi = np.column_stack([c[:, 0] - tol, c[:, 1] + tol])
    # merge overlaps of the expanded set
    out = [list(hi[0])]
    for a, b in hi[1:]:
        if a <= out[-1][1]:
            out[-1][1] = max(out[-1][1], b)
        else:
            out.append([a, b])
    return lo, np.asarray(out)


def _cov(iv, lo, hi, guard):
    return gl._covered(iv, lo, hi, guard)


# ------------------------------------------------------------------------------------------------ per-stage factors
def stage_segments(plan, k):
    """[(t_lo, t_hi, [provider segments])] of stage k, EXECUTOR rule (gap_law.stage_segments, the one implementation):
    the combiners take the provider segments s_start .. s_start + N G - 1, s_start = (n_seg - N G) // 2."""
    return gl.stage_segments(plan, k)


def _kept(sp, s, d, n_det):
    """Executor rule (gapseg.h vn_x_term_kept): term (s, d) is summed unless keep_mask[s n_det + d] == 0."""
    km = sp.get("keep_mask")
    if not km:
        return True
    i = s if sp.get("antenna", "per_detector") == "f" else s * n_det + d     # 'f': one entry per segment
    return i < 0 or i >= len(km) or km[i] != 0


def _provider(plan, sid):
    return {s["id"]: s for s in plan["spectra"]}[sid]


def is_power_provider(sp):
    return sp.get("kind") in POWER_KINDS and sp.get("emit", "power") == "power"


def stage_factors(plan, k, layout, guard=gl.EDGE_GUARD_S, frac=None, adapt=None):
    """Data-aware factors of stage k: dict(d_A, d_U, lam_C (surely active covered seconds), L_eff, amp, x_cert,
    adapt, frac, n_terms, n_sure, n_maybe).  frac / adapt default to the plan's own fields."""
    st = plan["stages"][k]
    sp = _provider(plan, st["spectra"])
    dets = list(plan["data"]["detectors"])
    sel = st["select"]
    power = sp.get("emit", "power") == "power"
    if frac is None:
        frac = float(sp.get("min_valid_frac", 0.0) or 0.0)
    if adapt is None:
        adapt = bool(sel.get("adapt_dof", False))
    if adapt and not is_power_provider(sp):
        raise ValueError(f"stage {k}: adapt_dof needs an fft_seg power provider")
    geom = layout.get("exec_geom") if isinstance(layout, dict) else None
    if geom is not None and int(geom.get("n_det", len(dets))) == len(dets):
        return _stage_factors_exec(plan, k, st, sp, sel, geom, frac, adapt, power)
    ivs = {X: _shifted_intervals(layout, X) for X in dets}
    segs = stage_segments(plan, k)
    _prov = gl._provider_segments(plan, sp)
    s_idx = {tuple(v): i for i, v in enumerate(_prov)}
    N = int(st["N"])
    dof_full = int(sel.get("dof", 4 * N))
    dof_seg_full = dof_full / max(1, N)
    T_seg = float(sp["T_seg"])
    thr = frac * T_seg
    ref = float(plan["box"]["ref_time_gps"])
    scale = max(1.0, float(st["L"]))
    d_A = d_U = 0
    C = 0.0
    n_terms = n_sure = n_maybe = 0
    gS = np.zeros((3, 3))
    gF = np.zeros((3, 3))
    wS = wF = 0.0
    for (lo, hi, grp) in segs:
        sure_iv = []
        if power:
            # one chi2_2 term per provider segment and detector
            for (a, b) in grp:
                for di, X in enumerate(dets):
                    n_terms += 1
                    if not _kept(sp, s_idx[(a, b)], di, len(dets)):
                        continue          # dropped by keep_mask (not summed, no dof)
                    c_lo, sub = _cov(ivs[X][0], a, b, guard)
                    c_hi, _ = _cov(ivs[X][1], a, b, 0.0)
                    sure = c_lo > 0 and c_lo >= thr + guard
                    maybe = c_hi > 0 and c_hi >= thr - guard
                    if sure:
                        n_sure += 1
                        d_A += 2
                        C += c_lo
                        sure_iv += sub
                    if maybe or sure:
                        n_maybe += 1
                        d_U += 2
        else:
            nd_sure = nd_maybe = 0
            for X in dets:
                c_lo, sub = _cov(ivs[X][0], lo, hi, guard)
                c_hi, _ = _cov(ivs[X][1], lo, hi, 0.0)
                if c_lo > 0:
                    nd_sure += 1
                    C += c_lo
                    sure_iv += sub
                if c_hi > 0:
                    nd_maybe += 1
            d_A += int(min(dof_seg_full, 2 * nd_sure))
            d_U += int(dof_seg_full) if nd_maybe else 0
        Cs, W = gl._basis_cov(sure_iv, ref, scale)
        if Cs is not None:
            gS += Cs * W
            wS += W
        Cf, Wf = gl._basis_cov([(lo, hi)], ref, scale)
        gF += Cf * Wf
        wF += Wf
    amp = 1.0
    if wS > 0 and wF > 0:
        gS /= wS
        gF /= wF
        ev, V = np.linalg.eigh(gF)
        keep = ev > ev.max() * 1e-10
        Vk = V[:, keep] / np.sqrt(ev[keep])
        M = Vk.T @ gS @ Vk
        amp = max(1.0, float(np.linalg.eigvalsh(0.5 * (M + M.T)).max()))
    d_A = int(min(d_A, dof_full))
    d_U = int(min(max(d_U, d_A), dof_full))
    x_plan = float(sel["x"])
    if adapt:
        q_t = float(sel.get("q_t") or stats.chi2.sf(x_plan, dof_full))
        x_cert = float(stats.chi2.isf(q_t, d_U)) if d_U > 0 else 0.0
    else:
        q_t = None
        x_cert = x_plan
    return {"k": k, "N": N, "dof_full": dof_full, "d_A": d_A, "d_U": d_U, "C_s": C,
            "L_eff": C / (len(dets) * gl.DUTY_REF), "L": float(st["L"]), "amp": amp, "x_plan": x_plan,
            "x_cert": x_cert, "q_t": q_t, "adapt": adapt, "frac": frac, "power": power,
            "n_terms": n_terms, "n_sure": n_sure, "n_maybe": n_maybe}


def _runs(bits, j0, j1, t0, dt):
    """Covered intervals [(t_a, t_b)] of the valid samples in [j0, j1)."""
    b = bits[j0:j1].astype(np.int8)
    if b.size == 0 or not b.any():
        return []
    d = np.diff(np.concatenate([[0], b, [0]]))
    st = np.flatnonzero(d == 1)
    en = np.flatnonzero(d == -1)
    return [(t0 + (j0 + a) * dt, t0 + (j0 + e) * dt) for a, e in zip(st, en)]


def _stage_factors_exec(plan, k, st, sp, sel, geom, frac, adapt, power=True):
    """Exact factors of stage k on the executor's geometry.  Power providers: d_A = d_U = 2 x the terms fft_seg / sc_a
    sum (n_valid >= max(1, ceil(frac n_seg_samp))).  Complex providers (coherent stages, no adapt): per stage segment
    of G provider segments min(dof per segment, 2 x detectors with valid samples) as gap_law.  lambda from the valid
    runs, minus EDGE_GUARD_S at every run edge inside a segment."""
    dets = list(plan["data"]["detectors"])
    t0, dt = geom["t0"], geom["dt"]
    prov_all = provider_segments_exec(sp, geom)
    N = int(st["N"])
    G = 1 if power else max(1, int(round(float(st["T"]) / float(sp["T_seg"]))))
    if len(prov_all) == 1:
        G = 1
    need_n = min(len(prov_all), N * G)
    s0 = (len(prov_all) - need_n) // 2
    prov = prov_all[s0:s0 + need_n]
    nss = max(1, int(_llround(np.array(float(sp["T_seg"]) / dt))))
    need = 1
    if frac > 0 and power:
        need = max(1, int(math.ceil(frac * nss - 1e-12)))
    dof_full = int(sel.get("dof", 4 * N))
    dof_seg_full = dof_full / max(1, N)
    ref = float(plan["box"]["ref_time_gps"])
    scale = max(1.0, float(st["L"]))
    d_act = 0
    C = 0.0
    n_terms = 0
    gS = np.zeros((3, 3)); gF = np.zeros((3, 3)); wS = wF = 0.0
    g_samp = gl.EDGE_GUARD_S
    for j in range(0, len(prov), G):
        grp = prov[j:j + G]
        J0, J1 = grp[0][0], grp[-1][1]
        sure_iv = []
        ndet = 0
        for X in dets:
            has = False
            for gi, (j0, j1) in enumerate(grp):
                n_terms += 1
                if power and not _kept(sp, s0 + j + gi, dets.index(X), len(dets)):
                    continue              # dropped by keep_mask (not summed, no dof)
                nv = int(geom["valid"][X][j0:j1].sum())
                if nv >= need:
                    has = True
                    if power:
                        d_act += 2
                    for (a, b) in _runs(geom["valid"][X], j0, j1, t0, dt):
                        a2 = a + (g_samp if a > t0 + j0 * dt + 1e-9 else 0.0)
                        b2 = b - (g_samp if b < t0 + j1 * dt - 1e-9 else 0.0)
                        if b2 > a2:
                            C += b2 - a2
                            sure_iv.append((a2, b2))
            ndet += int(has)
        if not power:
            d_act += int(min(dof_seg_full, 2 * ndet))
        Cs, W = gl._basis_cov(sure_iv, ref, scale)
        if Cs is not None:
            gS += Cs * W; wS += W
        Cf, Wf = gl._basis_cov([(t0 + J0 * dt, t0 + J1 * dt)], ref, scale)
        gF += Cf * Wf; wF += Wf
    amp = 1.0
    if wS > 0 and wF > 0:
        gS /= wS; gF /= wF
        ev, V = np.linalg.eigh(gF)
        keep = ev > ev.max() * 1e-10
        Vk = V[:, keep] / np.sqrt(ev[keep])
        M = Vk.T @ gS @ Vk
        amp = max(1.0, float(np.linalg.eigvalsh(0.5 * (M + M.T)).max()))
    d_act = int(min(d_act, dof_full))
    x_plan = float(sel["x"])
    if adapt:
        q_t = float(sel.get("q_t") or stats.chi2.sf(x_plan, dof_full))
        x_cert = float(stats.chi2.isf(q_t, d_act)) if 0 < d_act < dof_full else x_plan
    else:
        q_t, x_cert = None, x_plan
    return {"k": k, "N": N, "dof_full": dof_full, "d_A": d_act, "d_U": d_act, "C_s": C,
            "L_eff": C / (len(dets) * gl.DUTY_REF), "L": float(st["L"]), "amp": amp, "x_plan": x_plan,
            "x_cert": x_cert, "q_t": q_t, "adapt": adapt, "frac": frac, "power": power, "exact": True,
            "n_terms": n_terms, "n_sure": d_act // 2, "n_maybe": d_act // 2}


def plan_factors(plan, layout, **kw):
    return [stage_factors(plan, k, layout, **kw) for k in range(len(plan["stages"]))]


def ladder(stages, plan, layout, fracs=None, adapts=None, guard=gl.EDGE_GUARD_S):
    """plan_law ladder dicts (dof, L, x, mu, sigma) -> data-aware (dof = d_A, L = L_eff, x = x(d_U), amp)."""
    out, fac = [], []
    for k, s in enumerate(stages):
        f = stage_factors(plan, k, layout, guard=guard, frac=None if fracs is None else fracs[k],
                          adapt=None if adapts is None else adapts[k])
        s2 = dict(s)
        s2["L"] = float(f["L_eff"])
        s2["dof"] = max(1, int(f["d_A"]))
        s2["x"] = float(f["x_cert"]) if f["adapt"] else float(s["x"])
        s2["amp"] = float(f["amp"])
        out.append(s2)
        fac.append(f)
    return out, fac


# ------------------------------------------------------------------------------------------------ executor geometry
# The executor's band series spans the SSB image of the data (first SFT start + delay .. last SFT end + delay, on a dt
# grid aligned to refTime; bandseries.c), and the providers partition THAT span (spectra.c resolve_segments), so the
# segment grid depends on the data extent and on the tile's sample rate.  For an exact certificate the law takes the
# geometry and the validity mask from the executor itself: one vn_prep_bandseries call on zero-valued data with the
# layout's SFTs and timing tables (the mask does not depend on the values; every tile of a directed plan with the same
# band width has the same grid).
def executor_geometry(plan, data, tile=0, lib=None):
    """{'t0', 'dt', 'n_samp', 'ref', 'valid': {X: bool[n_samp]}} of the band series of `tile` on `data` (a vernier data
    dict: arrays with t_start / bins, timing tables)."""
    from . import lowlevel, plan as planmod
    ll = lowlevel.load(lib)
    ffi = ll.ffi
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    dd = lowlevel.Data(ll, data)
    prep = ffi.new("vn_prep_spec *", cp.prep())
    box = ffi.new("vn_box *", cp.box())
    tg = ffi.new("vn_tile_geom *")
    ll.check(ll.lib.vn_plan_tile(cp.ptr, dd.ptr, int(tile), tg), "vn_plan_tile")
    from .bench_probes import _Arena
    ar = _Arena(ll)
    try:
        bs = ffi.new("vn_bandseries *")
        cnt = ffi.new("vn_counters *")
        ll.check(ll.lib.vn_prep_bandseries(dd.ptr, prep, box, tg, ar.ptr, bs, cnt), "vn_prep_bandseries")
        n = int(bs.n_samp)
        nw = (n + 63) // 64
        valid = {}
        for X, det in enumerate(plan["data"]["detectors"][:int(bs.n_det)]):
            if bs.valid == ffi.NULL:
                valid[det] = np.ones(n, dtype=bool)
                continue
            w = np.frombuffer(ffi.buffer(bs.valid + X * nw, nw * 8), dtype=np.uint64).copy()
            valid[det] = np.unpackbits(w.view(np.uint8), bitorder="little")[:n].astype(bool)
        return {"t0": float(bs.t0_gps), "dt": float(bs.dt), "n_samp": n, "ref": float(bs.ref_time_gps),
                "valid": valid, "n_det": int(bs.n_det)}
    finally:
        ar.close()


def zero_data(plan, layout, tile_info, delay_tables):
    """Data dict with zero-valued SFT bins on the layout's SFTs (for executor_geometry): read band of the tile."""
    import math as _m
    lo = float(tile_info["read_lo_hz"]) - 0.5
    hi = float(tile_info["read_hi_hz"]) + 0.5
    T = float(layout["T_sft"])
    k0 = int(_m.floor(lo * T)) - 20
    nb = int(_m.ceil((hi - lo) * T)) + 40
    arrays, timing = [], []
    for X in plan["data"]["detectors"]:
        ts = np.sort(np.asarray(layout["t_start"][X], dtype=float))
        arrays.append({"detector": X, "T_sft": T, "k0": k0, "t_start": ts,
                       "bins": np.zeros((ts.size, nb), dtype=np.complex64), "sqrt_sn": None})
        timing.append(delay_tables[X])
    return {"source": "arrays", "arrays": arrays, "timing": timing, "noise": "known",
            "sqrt_sn_known": [1.0] * len(arrays), "detectors": list(plan["data"]["detectors"])}


def _llround(x):
    return np.where(x >= 0, np.floor(x + 0.5), np.ceil(x - 0.5)).astype(np.int64)


def provider_segments_exec(sp, geom):
    """[(j0, j1)] sample ranges of the provider's resolved segments on the executor's band series (spectra.c
    resolve_segments + segment_bounds_and_tmid; power providers, no full-span case)."""
    t0, dt, n = geom["t0"], geom["dt"], geom["n_samp"]
    T_bs = n * dt
    T_seg = float(sp["T_seg"])
    n_total = int(math.floor(T_bs / T_seg + 1e-9))
    seg = sp.get("segments", {})
    count = int(seg.get("count", 0) or 0)
    kind = seg.get("select", "all")
    if n_total < 1:
        raise ValueError("band series shorter than one segment")
    t_part0 = t0 + 0.5 * (T_bs - n_total * T_seg) if T_bs >= n_total * T_seg else t0
    if kind == "all" and (count <= 0 or count >= n_total):
        n_seg = count if count > 0 else n_total
        g_idx = list(range(n_seg))
    elif kind in ("all", "central"):       # spectra.c: 'all' with a strict subset is centred like 'central'
        n_seg = count if count > 0 else n_total
        g_idx = gl.central_segments(t_part0, T_seg, geom["ref"], n_total, n_seg)
    else:
        g_idx = list(seg["list"][:count])
    out = []
    for g in g_idx:
        a = t_part0 + g * T_seg
        b = a + T_seg
        j0 = int(min(max(_llround(np.array((a - t0) / dt)), 0), n))
        j1 = int(min(max(_llround(np.array((b - t0) / dt)), j0), n))
        out.append((j0, j1))
    return out


# ------------------------------------------------------------------------------------------------ plan transform
def adapt_plan(plan, frac=0.0, stages=None):
    """Copy of the plan with the data-aware knobs: min_valid_frac on every fft_seg power provider used by an adapted
    stage, adapt_dof + q_t on the stages (default: every stage on an fft_seg power provider)."""
    p = copy.deepcopy(plan)
    if (p.get("prep") or {}).get("merge_detectors"):
        return p          # merged band series: per-detector terms not available (decoder refuses adapt_dof)
    sps = {s["id"]: s for s in p["spectra"]}
    for k, st in enumerate(p["stages"]):
        sp = sps[st["spectra"]]
        if not is_power_provider(sp):
            continue
        if stages is not None and k not in stages:
            continue
        sel = st["select"]
        dof = int(sel.get("dof", 4 * int(st["N"])))
        if sel.get("q_t"):
            q_t = float(sel["q_t"])      # the plan's own planned per-tile tail (weighted plans set it)
        elif sel["kind"] == "chi2_tail":
            q_t = float(sel["q"])
        elif sp.get("term_weight"):
            # weighted stage: the planned tail is the certified weighted-chi2 null tail of the plan's x over
            # the stage's full weight levels (the executor's weighted adapt_dof keeps it on every tile)
            from . import weighted_chi2 as _wc
            ws, ds = weight_levels(p, k)
            q_t = float(_wc.null_sf_upper(float(sel["x"]), ws, ds))
        else:
            q_t = float(stats.chi2.sf(float(sel["x"]), dof))
        sel["adapt_dof"] = True
        sel["q_t"] = q_t
        if frac > 0:
            sp["min_valid_frac"] = float(frac)
    return p


def weight_levels(plan, k, active=None):
    """(ws descending, ds) of the weighted stage k: distinct term weights of the stage's central N provider segments and
    the chi2 dof per level (2 per per-detector term, 4 per antenna-'f' segment; executor rule, gapseg.h
    vn_x_spectra_active_levels).  active: optional bool array (n_seg_provider, n_det) (antenna 'f': (n_seg,)) of the
    terms that are active on a tile; None = all terms (gap-free).  Kept terms only (keep_mask)."""
    st = plan["stages"][k]
    sp = _provider(plan, st["spectra"])
    tw = sp.get("term_weight")
    if not tw:
        raise ValueError(f"stage {k}: provider {sp['id']} has no term_weight")
    is_f = sp.get("antenna", "per_detector") == "f"
    n_det = 1 if is_f else len(plan["data"]["detectors"])
    n_prov = len(gl._provider_segments(plan, sp))
    N = int(st["N"])
    s0 = (n_prov - N) // 2
    per = 4 if is_f else 2
    lv = {}
    for s in range(s0, s0 + N):
        for d in range(n_det):
            if not _kept(sp, s, d, n_det):
                continue
            if active is not None and not bool(np.asarray(active)[s] if is_f else np.asarray(active)[s, d]):
                continue
            i = s * n_det + d
            w = float(np.float32(tw[i])) if i < len(tw) else 1.0
            lv[w] = lv.get(w, 0) + per
    ws = sorted(lv, reverse=True)
    return ws, [lv[w] for w in ws]


def surrogate(plan):
    return gl._surrogate_ladder(plan)


def depth_scale(plan, layout, p_det=0.9, guard=gl.EDGE_GUARD_S):
    """Data-aware depth factor of a (data-aware) plan: D90(surrogate, data-aware law) / D90(surrogate, uniform),
    capped at gap_law.GAP_FACTOR_MAX; plus the gap-law factor of the same plan WITHOUT the knobs (delay-shifted)."""
    gl.assert_no_list_selection(plan)          # SOUNDNESS: no non-central 'list' selection (gF from the selected segments)
    from . import plan_law as pl
    sur = surrogate(plan)
    da, fac = ladder(sur, plan, layout, guard=guard)
    D_u = pl.ladder_d90(sur, p_det=p_det, tol=1e-5, conservative=True)
    D_d = pl.ladder_d90(da, p_det=p_det, tol=1e-5, conservative=True)
    raw = D_d / D_u if D_u > 0 else 0.0
    return {"factor": min(gl.GAP_FACTOR_MAX, raw), "factor_uncapped": raw, "D_surrogate_uniform": D_u,
            "D_surrogate_data_aware": D_d, "stages": fac,
            "rule": "data-aware gap law: adapt_dof thresholds x(d_U), miss at (d_A, lambda_A) of the surely active "
                    "terms, min_valid_frac mask, delay-shifted coverage, mismatch amplification"}
