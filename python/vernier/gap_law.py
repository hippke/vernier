# SPDX-License-Identifier: GPL-3.0-or-later
"""Gap-aware stage law: per-segment data coverage in each stage's
non-centrality lambda_k, dof_k and mismatch.

The default (paper, idealised model) is the uniform-duty law: lambda_k = SNR_RATE L_k g(c) r_k / D^2 with SNR_RATE = 0.24
per second = 2 detectors x duty 0.75 x 0.16 per detector-second, dof_k = 4 N_k.  When a data layout (the SFT start
times of every detector) is given, the certificate uses instead, per stage k:

  (1) lambda_k = 0.16 g(c) r_k / D^2 x C_k,   C_k = sum over the stage's segments j and detectors X of the covered
      seconds cov_{jX} (measure of the SFT intervals inside the segment, minus a guard at every interval edge).
      The executor normalises every segment spectrum by its own valid samples (fft_seg / sc_a / zoom: scale 2 / n_valid;
      fstat_seg / COH_SEGCOMB: A, B, C summed over the valid samples, vn_segment_abc), so the perfect-template
      non-centrality of a segment is proportional to its valid samples: C_k is the signal power the stage sums.
      Stored as an effective span L_eff,k = C_k / (n_det 0.75) so that SNR_RATE L_eff,k = 0.16 C_k.
  (2) dof_k(miss) = sum_j min(dof per segment, 2 x #detectors with data in j): a detector without valid samples in a
      segment contributes no term (power spectra skip it; the F-statistic loses rank), so the statistic has FEWER
      degrees of freedom than 4 N_k.  The miss F_ncx2(x; dof, lambda) increases as dof decreases, so the miss law must use
      this lower dof (using 4 N_k would be optimistic).  The null tail keeps 4 N_k (a smaller dof only lowers the tail).
  (3) mismatch amplification a_k >= 1: the template-offset power loss is the quadratic phase-mismatch form
      m(delta) = delta^T g delta, g = coverage-weighted mean over the stage segments of the covariance of the phase
      basis (tau, tau^2/2, tau^3/6) over the covered times of each segment (the segment phase is maximised out).  With
      gaps g_S differs from the full-coverage g; m_S(delta) <= a_k m_full(delta) for every delta with
      a_k = max(1, lambda_max(g_full^-1 g_S)) (generalised eigenvalue).  The retained power r of the design law is
      replaced by 1 - a_k (1 - r) (clipped at 0): the whole loss is amplified, which also covers the segment-spectra
      phase error sigma_e.
All three are LOWER bounds on the detection statistic's signal part (fewer counted seconds, fewer dof, more mismatch
than the executed statistic has), so the power hypothesis of the Lean certificate (the stage statistic dominates
ncx2(dof_k, lambda_k) stochastically) holds with these lambda_k and dof_k; the hypotheses themselves are unchanged.

Segment geometry follows the executor (spectra.c resolve_segments / segment_bounds_and_tmid): the provider's band
series of length T_bs = read_factor T_read centred on the reference time is partitioned into n_total = floor(T_bs /
T_seg) segments centred in it; 'all' takes the first `count`, 'central' the `count` nearest to the reference time.
A stage of N_k segments of length T_k = G T_seg combines G consecutive provider segments; it uses the central N_k G
provider segments.
"""
import math

import numpy as np

T_SFT_DEFAULT = 1800.0
DUTY_REF = 0.75
EDGE_GUARD_S = 2.0          # seconds dropped at each covered-interval edge inside a segment (resampler taps, rounding)
RATE_PER_DET = 0.24 / (2.0 * DUTY_REF)


def layout_from_offsets(offsets, w0, T_sft=T_SFT_DEFAULT, detectors=None):
    """Layout dict from per-detector SFT start offsets [s] relative to the window start w0."""
    dets = list(detectors or offsets.keys())
    return {"detectors": dets, "T_sft": float(T_sft),
            "t_start": {X: np.asarray(offsets[X], dtype=float) + float(w0) for X in dets}}


def layout_from_data(data):
    """Layout dict from a vernier data dict with 'arrays' (t_start per detector, T_sft)."""
    ts, dets, T = {}, [], T_SFT_DEFAULT
    for arr in data["arrays"]:
        dets.append(arr["detector"])
        ts[arr["detector"]] = np.asarray(arr["t_start"], dtype=float)
        T = float(arr["T_sft"])
    return {"detectors": dets, "T_sft": T, "t_start": ts}


def _intervals(layout, X):
    t = np.sort(np.asarray(layout["t_start"][X], dtype=float))
    T = float(layout["T_sft"])
    if t.size == 0:
        return np.zeros((0, 2))
    # merge contiguous SFTs into intervals
    starts, ends = [t[0]], [t[0] + T]
    for a in t[1:]:
        if a <= ends[-1] + 1e-6:
            ends[-1] = max(ends[-1], a + T)
        else:
            starts.append(a)
            ends.append(a + T)
    return np.column_stack([starts, ends])


def _covered(iv, lo, hi, guard=EDGE_GUARD_S):
    """Covered seconds of [lo, hi) and the covered sub-intervals (guard removed at every interval edge inside)."""
    if iv.shape[0] == 0:
        return 0.0, []
    i0 = np.searchsorted(iv[:, 1], lo, side="right")
    out = []
    tot = 0.0
    for a, b in iv[i0:]:
        if a >= hi:
            break
        a2, b2 = max(a, lo), min(b, hi)
        if a > lo:
            a2 += guard
        if b < hi:
            b2 -= guard
        if b2 > a2:
            out.append((a2, b2))
            tot += b2 - a2
    return tot, out


def _provider_segments(plan, sp):
    """[(t_lo, t_hi)] of the provider's selected segments (absolute GPS), executor geometry."""
    T_read = float(plan["data"]["T_read"])
    w0, w1 = (float(x) for x in plan["data"]["window_gps"])
    ref = float(plan["box"]["ref_time_gps"])
    rf = float(sp.get("read_factor") or 1.0)
    T_bs = min(w1 - w0, T_read * rf)
    t0 = min(max(w0, ref - 0.5 * T_bs), w1 - T_bs)
    T_seg = float(sp["T_seg"])
    n_total = max(1, int(math.floor(T_bs / T_seg + 1e-9)))
    t_part0 = t0 + 0.5 * (T_bs - n_total * T_seg) if T_bs >= n_total * T_seg else t0
    seg = sp.get("segments", {})
    n_seg = int(seg.get("count", n_total))
    n_seg = max(1, min(n_seg, n_total))
    kind = seg.get("select", "all")
    if kind == "central":
        ranks = sorted(range(n_total), key=lambda g: (abs(t_part0 + (g + 0.5) * T_seg - ref), g))
        g_idx = sorted(ranks[:n_seg])
    elif kind == "list":
        g_idx = list(seg["list"][:n_seg])
    else:
        g_idx = list(range(n_seg))
    if n_total == 1 and n_seg == 1 and T_bs <= 1.25 * T_seg:
        return [(t0, t0 + T_bs)]
    return [(t_part0 + g * T_seg, t_part0 + (g + 1) * T_seg) for g in g_idx]


def stage_segments(plan, k):
    """[(t_lo, t_hi)] of stage k's N_k segments (absolute GPS)."""
    st = plan["stages"][k]
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    prov = _provider_segments(plan, sp)
    N = int(st["N"])
    G = max(1, int(round(float(st["T"]) / float(sp["T_seg"]))))
    if len(prov) == 1:
        G = 1
    need = min(len(prov), N * G)
    ref = float(plan["box"]["ref_time_gps"])
    if need < len(prov):
        best, bv = 0, None
        for a in range(0, len(prov) - need + 1):
            c = 0.5 * (prov[a][0] + prov[a + need - 1][1])
            if bv is None or abs(c - ref) < bv - 1e-9:
                bv, best = abs(c - ref), a
        prov = prov[best:best + need]
    out = []
    for j in range(0, len(prov), G):
        grp = prov[j:j + G]
        out.append((grp[0][0], grp[-1][1], grp))
    return out[:N]


def _basis_cov(intervals, ref, scale, n_per=64):
    """Weighted covariance (weight = covered seconds) of (tau, tau^2/2, tau^3/6)/scale^p over the covered intervals."""
    pts, wts = [], []
    for a, b in intervals:
        n = max(4, int(math.ceil(n_per * (b - a) / max(scale, 1.0) * 8)))
        n = min(n, 4096)
        x, w = np.polynomial.legendre.leggauss(min(n, 64)) if n <= 64 else (None, None)
        if x is None:
            tt = np.linspace(a, b, n + 1)
            tm = 0.5 * (tt[1:] + tt[:-1])
            pts.append(tm)
            wts.append(np.full(n, (b - a) / n))
        else:
            pts.append(0.5 * (b - a) * x + 0.5 * (a + b))
            wts.append(0.5 * (b - a) * w)
    if not pts:
        return None, 0.0
    t = (np.concatenate(pts) - ref) / scale
    w = np.concatenate(wts)
    B = np.vstack([t, t * t / 2.0, t ** 3 / 6.0])
    W = w.sum()
    mu = (B * w).sum(axis=1) / W
    C = ((B - mu[:, None]) * w) @ (B - mu[:, None]).T / W
    return C, W


def stage_gap_factors(plan, k, layout, guard=EDGE_GUARD_S):
    """Gap-aware factors of stage k: dict(kappa, L_eff, dof_miss, dof_full, amp, cov, n_seg_empty, ...)."""
    st = plan["stages"][k]
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    dets = list(plan["data"]["detectors"])
    ivs = {X: _intervals(layout, X) for X in dets}
    segs = stage_segments(plan, k)
    L = float(st["L"])
    N = int(st["N"])
    dof_full = int(st["select"].get("dof", 4 * N))
    dof_seg_full = dof_full / max(1, N)
    power = sp.get("emit", "power") == "power"
    ref = float(plan["box"]["ref_time_gps"])
    scale = max(1.0, L)
    C_tot = 0.0
    dof_miss = 0
    cov_list = []
    gS = np.zeros((3, 3))
    gF = np.zeros((3, 3))
    wS = wF = 0.0
    empty = 0
    for (lo, hi, grp) in segs:
        cov_seg = 0.0
        ndet = 0
        ivs_all = []
        # power spectra: dof per provider segment and detector; complex/coherent: per stage segment
        if power and len(grp) > 1:
            for (a, b) in grp:
                for X in dets:
                    c, _ = _covered(ivs[X], a, b, guard)
                    if c > 0:
                        dof_miss += 2
        for X in dets:
            c, sub = _covered(ivs[X], lo, hi, guard)
            cov_seg += c
            ivs_all += sub
            if c > 0:
                ndet += 1
        if not (power and len(grp) > 1):
            dof_miss += int(min(dof_seg_full, 2 * ndet))
        if cov_seg <= 0:
            empty += 1
        C_tot += cov_seg
        cov_list.append(cov_seg)
        Cs, W = _basis_cov(ivs_all, ref, scale)
        if Cs is not None:
            gS += Cs * W
            wS += W
        Cf, Wf = _basis_cov([(lo, hi)], ref, scale)
        gF += Cf * Wf
        wF += Wf
    n_det = len(dets)
    amp = 1.0
    if wS > 0 and wF > 0:
        gS /= wS
        gF /= wF
        # generalised eigenvalue on the resolved subspace (directions where g_full is not negligible)
        ev, V = np.linalg.eigh(gF)
        keep = ev > ev.max() * 1e-10
        Vk = V[:, keep] / np.sqrt(ev[keep])
        M = Vk.T @ gS @ Vk
        amp = max(1.0, float(np.linalg.eigvalsh(0.5 * (M + M.T)).max()))
    L_eff = C_tot / (n_det * DUTY_REF)
    return {"k": k, "L": L, "N": N, "kappa": L_eff / L if L > 0 else 0.0, "L_eff": L_eff, "C_s": C_tot,
            "dof_full": dof_full, "dof_miss": int(dof_miss), "amp": amp, "n_seg": len(segs), "n_seg_empty": empty,
            "cov_min": float(min(cov_list)) if cov_list else 0.0, "cov_mean": float(np.mean(cov_list)) if cov_list else 0.0,
            "power_emit": power}


def plan_gap_factors(plan, layout, guard=EDGE_GUARD_S):
    return [stage_gap_factors(plan, k, layout, guard) for k in range(len(plan["stages"]))]


def amplify_law(law, amp):
    """StageLaw with the mismatch amplified by amp: a lattice law under a non-linear retained-power law (cos2/1)
    is re-evaluated at m -> amp m (vernier.retained); every other law (and the linear law) maps retained power
    r -> max(0, 1 - amp (1 - r)) (twins.StageLaw, atoms or tail_bound)."""
    from . import twins as _tw
    from . import retained as _ret
    if amp <= 1.0:
        return law
    lp = getattr(law, "lattice_params", None)
    if lp and lp.get("law", _ret.LINEAR) != _ret.LINEAR:
        r = _ret.retained(lp["mu"], lp["t"], lp["sigma"], amp=amp, law=lp["law"])
        return _tw.StageLaw(r=r, w=law.w, lemma=law.lemma + f" + gap mismatch x{amp:.4g}", offset_law=law.offset_law,
                            describe=law.describe + f" gap_amp={amp:.6g}", mode=law.mode, p=law.p,
                            lattice_params=dict(lp, amp=float(amp)))
    r = np.clip(1.0 - amp * (1.0 - np.asarray(law.r, dtype=float)), 0.0, None)
    return _tw.StageLaw(r=r, w=law.w, lemma=law.lemma + f" + gap mismatch x{amp:.4g}", offset_law=law.offset_law,
                        describe=law.describe + f" gap_amp={amp:.6g}", mode=law.mode, p=law.p)


def apply_to_model(model, plan, layout, guard=EDGE_GUARD_S):
    """Gap-aware LadderModel (copy): L -> L_eff, dof_miss, law amplified.  Returns (model, factors)."""
    import copy
    fac = plan_gap_factors(plan, layout, guard)
    m2 = copy.copy(model)
    m2.stages = []
    for st, f in zip(model.stages, fac):
        s2 = copy.copy(st)
        s2.L = float(f["L_eff"])
        s2.dof_miss = int(min(st.dof, f["dof_miss"]))
        s2.law = amplify_law(st.law, f["amp"])
        m2.stages.append(s2)
    m2.__dict__.pop("_ftabs", None)
    return m2, fac


def apply_to_ladder(stages, plan, layout, guard=EDGE_GUARD_S, cap_kappa=False):
    """plan_law ladder stage dicts (dof, L, x, mu, sigma) with the gap-aware L_eff, dof (miss) and amp."""
    fac = plan_gap_factors(plan, layout, guard)
    out = []
    for s, f in zip(stages, fac):
        s2 = dict(s)
        s2["L"] = float(f["L_eff"]) if not cap_kappa else min(float(f["L_eff"]), float(s["L"]))
        s2["dof"] = int(min(int(s["dof"]), f["dof_miss"]))
        s2["amp"] = float(f["amp"])
        out.append(s2)
    return out, fac


# ------------------------------------------------------------------------------------------------ depth scaling
# Families whose certificate comes from an external family certifier (atlas rows, N2 / N3 build_and_eval, azf, ss_chain,
# h: fftgrid banks without a closed-form plan law) cannot re-evaluate their own stage laws here.  Their stage misses all
# have the form beta_k(D) = E_r F(x_k; dof_k, 0.24 L_k g r / D^2).  The gap-aware law changes lambda (coverage, exact
# scaling), dof (the executor emits 0 for a detector without data in a segment, so the statistic loses dof while x_k
# stays: an additive shift of about dof_k - dof'_k in the lambda needed, i.e. NOT a depth scaling) and r (mismatch
# amplification).  Because the dof shift is additive, the depth factor depends on the stage's operating point; it is
# evaluated on a SURROGATE ladder of the plan (the plan's L_k, x_k, dof_k, stage-0..K-1 union bound, the A3* offset
# law with the stage's mu, or MU_SURROGATE for grids without mu):
#     factor = D90(surrogate, gap-aware law) / D90(surrogate, uniform duty),   D_gap = D_family x factor.
# The surrogate's operating point is the plan's own (same thresholds, dof and spans); the family's offset law enters
# only through its shape. APPROXIMATE-class certificate change, verified by gapped-data injections.
MU_SURROGATE = 0.3
# Coverage above the duty convention (kappa > 1, e.g. the fully covered O3 stretch around the reference time) is NOT
# credited: the family certificates' slack was verified at the convention, and the surrogate ratio over-credits it for
# fftgrid families (e.g. ss_chain at the uncapped factor 1.12 detected 174/200 = 87 % on gapped data,
# 98/100 at the capped factor 1).  The gap-aware law can only lower the certified depth.
GAP_FACTOR_MAX = 1.0


def _surrogate_ladder(plan):
    out = []
    for st in plan["stages"]:
        mu = (st.get("bank") or {}).get("mu")
        out.append({"dof": int(st["select"].get("dof", 4 * int(st["N"]))), "L": float(st["L"]),
                    "x": float(st["select"]["x"]), "mu": float(mu) if mu else MU_SURROGATE, "sigma": 0.0})
    return out


def depth_scale(plan, layout, guard=EDGE_GUARD_S, p_det=0.9):
    """Gap-aware depth factor of a plan: dict(factor, per-stage terms).  D_gap = D_family * factor."""
    from . import plan_law as _pl
    sur = _surrogate_ladder(plan)
    gap, fac = apply_to_ladder(sur, plan, layout, guard)
    D_u = _pl.ladder_d90(sur, p_det=p_det, tol=1e-5, conservative=True)
    D_g = _pl.ladder_d90(gap, p_det=p_det, tol=1e-5, conservative=True)
    terms = [dict(f, kappa_eff=f["kappa"]) for f in fac]
    if D_u > 0:
        raw = D_g / D_u
    else:
        raw = math.sqrt(max(0.0, min(f["kappa"] for f in fac))) if fac else 1.0
    factor = min(GAP_FACTOR_MAX, raw)
    return {"factor": factor, "factor_uncapped": raw, "D_surrogate_uniform": D_u, "D_surrogate_gap": D_g,
            "kappa_eff_min": factor * factor, "stages": terms,
            "rule": "gap-aware stage law: per-segment coverage in lambda_k, dof of the covered "
                    "segments, mismatch amplification; family depth x D90(surrogate ladder, gap) / D90(surrogate, uniform)"}


def layout_sha256(layout):
    import hashlib
    h = hashlib.sha256()
    h.update(repr(float(layout["T_sft"])).encode())
    for X in layout["detectors"]:
        h.update(X.encode())
        h.update(np.asarray(np.sort(layout["t_start"][X]), dtype=np.float64).tobytes())
    return h.hexdigest()


def is_gap_layout(data_layout):
    """True when the data layout carries per-detector SFT start times (selects the gap-aware law)."""
    return isinstance(data_layout, dict) and isinstance(data_layout.get("t_start"), dict) and bool(data_layout["t_start"])
