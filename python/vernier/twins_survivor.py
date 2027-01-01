# SPDX-License-Identifier: GPL-3.0-or-later
"""Correlation-aware survivor twin: joint-tail laws, price-model expectations, and arb upper bounds.

Under H0 (stationary white Gaussian noise, 2 complex polarizations = 4 real dof per segment), any two stages
(parent p with N_p segments of length T_p, child c with N_c segments of length T_c) have statistics

    S_p = sum_{j=1}^{N_p} ||Z_{p,j}||^2 ~ chi2(4 N_p),   S_c = sum_{b=1}^{N_c} ||Z_{c,b}||^2 ~ chi2(4 N_c),

with complex cross-correlation matrix C_{b,j} = <phi_{c,b}, phi_{p,j}> (orthonormal bases in L^2, so ||C||_op <= 1).
By the singular value decomposition C = U Sigma V^dagger with singular values sigma_1, ..., sigma_r in [0, 1]
(r = min(N_p, N_c)), unitary invariance of circularly symmetric complex Gaussian vectors decomposes (S_p, S_c) into
r independent bivariate chi2_4 pairs (U_m, V_m) of squared amplitude correlation sigma_m^2 plus independent central
chi2 residuals R_p ~ chi2(4(N_p - r)) and R_c ~ chi2(4(N_c - r)):

    S_p = sum_{m=1}^r U_m + R_p,    S_c = sum_{m=1}^r V_m + R_c.

Exact monotonicity theorem (certificate basis):
  For bivariate chi2_{2 nu} with squared correlation r = sigma^2 in (0, 1), differentiating the bivariate Laplace
  transform M(s, t) = [1 + 2s + 2t + 4(1 - r) s t]^{-nu} yields
      d/dr P(U >= a, V >= b) = 4 nu * f^{(nu+1)}_{U,V}(a, b; r) > 0   for all a, b > 0.
  Conditioning on all other modes and residuals proves P(S_p >= a, S_c >= b) is strictly increasing in every
  sigma_m^2 independently. Hence replacing all sigma_m^2 by any upper bound rho2_upper >= max_m sigma_m^2
  (in particular rho2_upper = 1, or min(1, L_ov / T_c) for coherent stages with T_c > T_p and N_c = 1) gives a
  rigorous upper bound on P(S_p >= a, S_c >= b) for every parameter offset, shift, and overlap geometry.

Multi-stage Ky Fan / Karamata theorem (certificate basis):
  For any chain of stages j..k with non-increasing dof d_j >= ... >= d_k, H = sum_i t_i P_i (P_i orthogonal
  projections of rank N_i = d_i/4, t_i >= 0) satisfies lambda^down(H) prec sum_i t_i lambda^down(P_i) by Ky Fan's
  eigenvalue majorization theorem. Since phi(lam) = -2 log(1 - 2 lam) is convex on [0, 1/2), Karamata's inequality
  bounds the joint MGF uniformly by the perfectly nested MGF, yielding a closed-form arb Chernoff bound via
  pool-adjacent-violators (isotonic) optimization.

Price-model twin (`predict_plan_survivors`):
  Evaluates per-offset segment overlap rho^2(delta) across both the child window and the parent Voronoi cell,
  integrates the exact uniform-rho^2 bivariate chi2 joint tail, and applies positive-correlation parent-deduplication
  between isolated-parent (full window) and clustered-parent (nearest-parent Voronoi cell) regimes.
"""
from functools import lru_cache
import math

import numpy as np
from scipy import special, stats

# 6-point Gauss-Legendre on [-0.5, 0.5] for intra-segment phase integral
_GL6_X, _GL6_W = np.polynomial.legendre.leggauss(6)
_GL6_X = 0.5 * _GL6_X
_GL6_W = 0.5 * _GL6_W

# 24-point Gauss-Legendre on [-1, 1] for fast conditioning integral (~15 us)
_GL32_X, _GL32_W = np.polynomial.legendre.leggauss(24)


def _is_lmax2(st):
    """COH_SEGCOMB stage with combine.stat = 'lmax2' (statistic not chi2: exact tail in lmax_law)."""
    c = st.get("combine") or {}
    return c.get("kind") == "COH_SEGCOMB" and c.get("stat", "2f") == "lmax2"


def _nonchi2(st):
    """Stages without the chi2 pair / chain / split laws: wander (MAXPLUS_TRACK), lmax2, and the Q14-only stages of a
    weighted plan (q14_view: weighted / adapted stages carry their certified per-tile tail '_q14_only')."""
    return ((st.get("combine") or {}).get("kind") == "MAXPLUS_TRACK" or _is_lmax2(st)
            or st.get("_q14_only") is not None)


def q14_view(plan):
    """Weighted plans: the plan as the survivor / size engine sees it.  Plans without term_weight are returned unchanged.
    In a weighted plan every weighted stage (provider with term_weight) and every stage with a per-tile threshold
    (adapt_dof or q_t) gets '_q14_only' = an upper bound of its per-template H0 tail on EVERY tile: weighted stages q_t
    (the executor's per-tile weighted adapt_dof keeps the certified weighted-chi2 tail <= q_t; mark_weights' plan x has
    tail <= q_t) or, without q_t, the arb weighted tail at x; adapted chi2 stages max(Q_dof(x), q_t).  Such stages get
    no pair / chain / split credit (their per-tile joint law with other stages is not a chi2 pair law): P(pass j and
    pass k) <= P(pass k) and the Q14 recursion min(K_k q_k, m_k Sv_{k-1}) are sound for any statistics.  An adapted
    final stage is marked too (its final-size bound is then the union L_fin Q(x_fin): adapt_plan's union_final q_t is
    Q_dof(x_fin), the per-tile tail bound)."""
    if not any(sp.get("term_weight") for sp in plan.get("spectra", [])):
        return plan
    from . import weighted_chi2 as _wc
    from . import gapseg as _gs
    sps = {sp["id"]: sp for sp in plan["spectra"]}
    out = dict(plan)
    stages = []
    for k, st in enumerate(plan["stages"]):
        sel = st["select"]
        sp = sps.get(st.get("spectra"))
        weighted = bool(sp and sp.get("term_weight"))
        adapted = bool(sel.get("adapt_dof") or sel.get("q_t"))
        if not (weighted or adapted) or "x" not in sel:
            stages.append(st)
            continue
        st2 = dict(st)
        if weighted:
            if sel.get("q_t"):
                q = float(sel["q_t"])
            else:
                ws, ds = _gs.weight_levels(plan, k)
                q = float(_wc.null_sf_upper(float(sel["x"]), ws, ds))
        else:
            dof = int(sel.get("dof", 4 * int(st["N"])))
            q = max(float(_chi2_sf_fast(float(sel["x"]), dof)) * (1.0 + 1e-9), float(sel.get("q_t") or 0.0))
        st2["_q14_only"] = min(1.0, q)
        stages.append(st2)
    out["stages"] = stages
    return out


def stage_q_arb(st, x_eff_arb, dof):
    """arb upper-bound ball of the stage's H0 tail at the (guarded) threshold: chi2_dof, or S_N for lmax2."""
    from . import cert as _cert
    if st.get("_q14_only") is not None:      # q14_view: certified per-tile tail bound
        return _cert._flint().arb(float(st["_q14_only"]))
    if _is_lmax2(st):
        from . import lmax_law as _lm
        return _lm.arb_sf(x_eff_arb, int(st["N"]))
    return _cert.arb_chi2_sf(x_eff_arb, dof)


def _chi2_sf_fast(x, dof):
    """Fast C-level P(chi2_dof >= x) via scipy.special.chdtrc (identical to stats.chi2.sf)."""
    return special.chdtrc(dof, np.maximum(x, 0.0))


def _chi2_pdf_fast(xs, dof):
    """Fast vectorized chi2 PDF without scipy.stats wrapper overhead."""
    k2 = 0.5 * float(dof)
    xs_pos = np.maximum(xs, 1e-300)
    logp = -k2 * math.log(2.0) - special.gammaln(k2) + (k2 - 1.0) * np.log(xs_pos) - 0.5 * xs_pos
    return np.where(xs > 0.0, np.exp(logp), 0.0)


def _ncx2_sf_fast(x, dof, lams, mask=None):
    """Fast vectorized P(ncx2_dof(lam) >= x): uses special.chndtr, falling back to stats.ncx2.sf only on active deep-tail points."""
    sf = np.zeros_like(lams, dtype=float)
    active = np.ones(len(lams), dtype=bool) if mask is None else mask
    if not np.any(active):
        return sf
    la = np.maximum(lams[active], 1e-300)
    cdf = special.chndtr(x, dof, la)
    sfa = 1.0 - cdf
    deep = cdf > (1.0 - 1e-11)
    if np.any(deep):
        sfa[deep] = stats.ncx2.sf(x, dof, la[deep])
    sf[active] = np.clip(sfa, 0.0, 1.0)
    return sf


# ---------------------------------------------------------------------------------------------- overlap geometry
def seg_overlap_sq(df, dfd, dfdd, t_mids, T_p, jitter_hz=0.0):
    """Squared complex overlap |1/T_p int_{-T_p/2}^{T_p/2} exp(-2pi i [df_j tau + 0.5 dfd_j tau^2 + 1/6 dfdd tau^3])|^2
    for offsets (M,) and segment midpoints t_mids (S,). Returns array (M, S) in [0, 1]."""
    df = np.asarray(df, dtype=float)[:, None, None]
    dfd = np.asarray(dfd, dtype=float)[:, None, None]
    dfdd = np.asarray(dfdd, dtype=float)[:, None, None]
    tm = np.asarray(t_mids, dtype=float)[None, :, None]
    tau = (_GL6_X * float(T_p))[None, None, :]
    w = _GL6_W[None, None, :]
    f_loc = df + dfd * tm + 0.5 * dfdd * tm * tm
    fd_loc = dfd + dfdd * tm
    if jitter_hz > 0.0:
        out = np.zeros((df.shape[0], tm.shape[1]), dtype=float)
        for s_off, sw in ((-0.7745966692414834, 5.0 / 18.0), (0.0, 8.0 / 18.0), (0.7745966692414834, 5.0 / 18.0)):
            fl = f_loc + s_off * jitter_hz
            phase = 2.0 * math.pi * (fl * tau + 0.5 * fd_loc * tau * tau + (1.0 / 6.0) * dfdd * tau * tau * tau)
            re = np.sum(w * np.cos(phase), axis=2)
            im = np.sum(w * np.sin(phase), axis=2)
            out += sw * np.clip(re * re + im * im, 0.0, 1.0)
        return out
    phase = 2.0 * math.pi * (f_loc * tau + 0.5 * fd_loc * tau * tau + (1.0 / 6.0) * dfdd * tau * tau * tau)
    re = np.sum(w * np.cos(phase), axis=2)
    im = np.sum(w * np.sin(phase), axis=2)
    return np.clip(re * re + im * im, 0.0, 1.0)


def stage_is_refinement(plan, k):
    """True when stage k >= 1 shares substantial data with stage k-1 (L_k < 2 L_{k-1} or coherent recombination
    over overlapping segments), so the independence product underestimates E0 #surv_k."""
    if k <= 0:
        return False
    stages = plan["stages"]
    st, pr = stages[k], stages[k - 1]
    if any(key not in d for d in (st, pr) for key in ("L", "T")):
        return True     # no span metadata (minimal plans): conservative, the stage gets the rigorous refinement bound
    L_c, L_p = float(st["L"]), float(pr["L"])
    T_c, T_p = float(st["T"]), float(pr["T"])
    if L_c < 2.0 * L_p * (1.0 - 1e-6):
        return True
    if T_c > T_p * (1.0 + 1e-6) and min(L_c, L_p) > 0.0:
        return True
    return False


def stage_pair_overlap_rank_bound(plan, j, k):
    """Rigorous upper bound r_max on the rank of the segment cross-correlation matrix C = Phi_k^dagger 1_{I_j cap I_k} Phi_j.

    Always <= min(N_j, N_k). When stages j and k occupy single contiguous spans L_j, L_k made of disjoint segments of
    length T_j, T_k, an interval of length L_j intersects at most ceil(L_j / T_k) + 1 disjoint length-T_k segments in
    positive measure (removing the two endpoint segments leaves at most floor(L_j / T_k) interior segments), and
    symmetrically ceil(L_k / T_j) + 1 for j.
    """
    st_j, st_k = plan["stages"][j], plan["stages"][k]
    T_j, L_j, N_j = float(st_j["T"]), float(st_j["L"]), int(st_j["N"])
    T_k, L_k, N_k = float(st_k["T"]), float(st_k["L"]), int(st_k["N"])
    r = min(max(1, N_j), max(1, N_k))
    if T_k > 0.0 and L_j > 0.0:
        r = min(r, int(math.ceil(L_j / T_k * (1.0 - 1e-12))) + 1)
    if T_j > 0.0 and L_k > 0.0:
        r = min(r, int(math.ceil(L_k / T_j * (1.0 - 1e-12))) + 1)
    return max(1, r)


def stage_split3_overlap_bound(plan, j1, j2, k):
    """Rigorous upper bound rho3 in [0, 1] on |I_k cap (I_{j1} cup I_{j2})| / L_k when stage k is coherent
    (N_k == 1, T_k == L_k, non-MAXPLUS).

    If neither j1 nor j2 uses a lazy provider extending beyond T_read, both I_{j1} and I_{j2} lie inside the base
    bandseries interval of length T_read, so |I_{j1} cup I_{j2}| <= min(T_read, L_{j1} + L_{j2}). Otherwise
    |I_{j1} cup I_{j2}| <= L_{j1} + L_{j2}.
    """
    st1, st2, stk = plan["stages"][j1], plan["stages"][j2], plan["stages"][k]
    if int(stk.get("N", 0)) != 1 or (stk.get("combine") or {}).get("kind") == "MAXPLUS_TRACK":
        return 1.0
    Lk = float(stk.get("L", 0.0))
    Tk = float(stk.get("T", 0.0))
    if Lk <= 0.0 or abs(Tk - Lk) > 1e-6 * max(Lk, 1.0):
        return 1.0
    specs = {s["id"]: s for s in plan.get("spectra", [])}
    sp1 = specs.get(st1.get("spectra"), {})
    sp2 = specs.get(st2.get("spectra"), {})
    lazy_ext = any(
        bool(sp.get("lazy")) and float(sp.get("read_factor", 1.0) or 1.0) > 1.0 + 1e-9
        for sp in (sp1, sp2)
    )
    L_sum = float(st1.get("L", 0.0)) + float(st2.get("L", 0.0))
    T_read = float((plan.get("data") or {}).get("T_read", 0.0) or 0.0)
    if not lazy_ext and T_read > 0.0:
        L_A = min(T_read, L_sum)
    else:
        L_A = L_sum
    if L_A <= 0.0:
        return 0.0
    return min(1.0, L_A / Lk)


def stage_pair_overlap_bound(plan, j, k):
    """Rigorous upper bound rho2_upper in [0, 1] on max_m sigma_m^2 between stages j and k (j < k).

    By Weyl/Horn singular value inequalities on C = Phi_k^dagger 1_{I_j cap I_k} Phi_j:
      - Always <= 1.0 (orthonormal bases in L^2).
      - If stage k is coherent with T_k > T_j and N_k == 1 (e.g. coherent_prefix or zoom), I_j cap I_k has length
        <= min(L_j, L_k) inside the single block of length T_k = L_k, so sigma_1^2 <= min(1, L_j / T_k).
      - More generally, if T_k > T_j and L_j < T_k, every child block overlaps I_j on at most L_j, so
        sigma_m^2 <= L_j / T_k.
    """
    st_j, st_k = plan["stages"][j], plan["stages"][k]
    T_j, L_j = float(st_j["T"]), float(st_j["L"])
    T_k, L_k, N_k = float(st_k["T"]), float(st_k["L"]), int(st_k["N"])
    if L_j <= 0.0 or L_k <= 0.0:
        return 0.0
    if T_k > T_j * (1.0 + 1e-6):
        if N_k == 1:
            return min(1.0, L_j / max(L_k, 1e-12))
        if L_j < T_k:
            return min(1.0, L_j / max(T_k, 1e-12))
    return 1.0


# ---------------------------------------------------------------------------------------------- float joint tail
@lru_cache(maxsize=8192)
def _pair_joint_tail_cached(a_q, b_q, d_p, d_c, rho2_q):
    a, b, rho2 = float(a_q), float(b_q), float(rho2_q)
    if a <= 0.0:
        return float(special.chdtrc(d_c, max(b, 0.0)))
    if b <= 0.0:
        return float(special.chdtrc(d_p, max(a, 0.0)))
    d_ov = min(d_p, d_c)
    d_p_ex = d_p - d_ov
    d_c_ex = d_c - d_ov
    qa = float(special.chdtrc(d_p, a))
    qb = float(special.chdtrc(d_c, b))
    if d_ov <= 0 or rho2 <= 1e-12:
        return qa * qb
    if d_p_ex == 0 and d_c_ex > 0:
        return _pair_joint_tail_cached(b_q, a_q, d_c, d_p, rho2_q)
    if rho2 >= 1.0 - 1e-9:
        if d_p_ex == 0 and d_c_ex == 0:
            return float(special.chdtrc(d_ov, max(a, b)))
        if b >= a:
            return qb
        tail = float(special.chdtrc(d_ov, a))
        sd_ov = math.sqrt(2.0 * max(d_ov, 4.0))
        u_mid = min(a, max(b, float(d_ov)) + 10.0 * sd_ov + 30.0)
        tot = tail
        for lo, hi in ((b, u_mid), (u_mid, a)):
            if hi <= lo + 1e-12:
                continue
            xs = 0.5 * (hi - lo) * _GL32_X + 0.5 * (hi + lo)
            ws = 0.5 * (hi - lo) * _GL32_W
            ys = _chi2_pdf_fast(xs, d_ov) * _chi2_sf_fast(a - xs, d_p_ex)
            tot += float(np.sum(ws * ys))
        return min(qa, qb, tot)
    # 0 < rho2 < 1, d_c_ex == 0: condition on U ~ chi2(d_ov)
    lo = a if d_p_ex == 0 else 0.0
    u_c = max(lo, float(d_ov), rho2 * b + (1.0 - rho2) * d_ov, a * d_ov / max(1, d_p))
    sd = math.sqrt(2.0 * max(d_ov, u_c))
    a_lo = max(lo, u_c - 10.0 * sd)
    a_hi = u_c + 14.0 * sd + 30.0
    xs = 0.5 * (a_hi - a_lo) * _GL32_X + 0.5 * (a_hi + a_lo)
    ws = 0.5 * (a_hi - a_lo) * _GL32_W
    pdf = _chi2_pdf_fast(xs, d_ov)
    if d_p_ex > 0:
        pdf = pdf * _chi2_sf_fast(a - xs, d_p_ex)
    pmax = float(np.max(pdf)) if len(pdf) else 0.0
    if pmax <= 0.0:
        return 0.0
    active = pdf > (pmax * 1e-14)
    lam = xs * (rho2 / (1.0 - rho2))
    q_v = _ncx2_sf_fast(b / (1.0 - rho2), d_ov, lam, mask=active)
    val = float(np.sum(ws * pdf * q_v))
    return min(qa, qb, max(0.0, val))


def pair_joint_tail(a, b, d_p, d_c, rho2=1.0):
    """Float P0(S_p >= a, S_c >= b) under the uniform-rho2 SVD bivariate chi2 law."""
    r2 = float(np.clip(rho2, 0.0, 1.0))
    return _pair_joint_tail_cached(round(float(a), 5), round(float(b), 5), int(d_p), int(d_c), round(r2, 4))


def pair_tail_recombination(a, b, d_c, d_r, n=None):
    """Backward-compatible alias for the exact aligned coherent-recombination pair law
    P0(S_p >= a, S_c >= b) where S_p = S_c + R, S_c ~ chi2(d_c), R ~ chi2(d_r) independent."""
    return pair_joint_tail(a, b, int(d_c) + max(0, int(d_r)), int(d_c), rho2=1.0)


# ---------------------------------------------------------------------------------------------- price model
def _clipped_window_1d(lo, hi, n_box):
    w = hi - lo + 1
    if n_box <= 1.0:
        return 1.0
    if w >= n_box:
        return float(n_box)
    h = 0.5 * (w - 1)
    return max(1.0, w - h * (h + 1.0) / n_box)


def _fast_stage_step(plan, idx):
    """Fast stage step vector matching twins_bank.plan_bank_geom without _stage_centre segment scan."""
    from . import planner_shapes as _ps
    st = plan["stages"][idx]
    spec = next(s for s in plan["spectra"] if s["id"] == st["spectra"])
    b = st["bank"]
    lk = b.get("lattice", b["kind"]) if b["kind"] == "children" else b["kind"]
    eff_P = 2 if spec["kind"] in ("dib", "h4", "sc_a") else spec["P"]
    f_bin = 1.0 / (float(eff_P) * float(spec["T_seg"]))
    given = list(b.get("step", [])) + [0.0] * 3
    if lk in ("fftgrid", "rect_fmean") and any(x > 0 for x in given[:3]):
        return [float(given[0]) or f_bin, float(given[1]), float(given[2])]
    if lk in ("fftgrid", "rect_fmean") and st["combine"]["kind"] in ("COH_SEGCOMB", "COH_DIRECT"):
        stp, _, _ = _ps._coherent_fftgrid_step(st["T"], spec["P"], plan["box"], L=st["L"], N=st["N"])
        return [stp[0] or f_bin, stp[1], stp[2]]
    if lk in ("fftgrid", "rect_fmean") and (st["combine"]["kind"] == "INCOH_TREE" or (st["combine"]["kind"] == "INCOH_DIRECT" and int(st["N"]) > 1)):
        T, L, N = float(st["T"]), float(st["L"]), int(st["N"])
        sfd = f_bin / max(L - T, T) if N > 1 else 0.0
        sfdd = (2.0 * f_bin / (0.25 * (L - T) ** 2)) if N > 2 else 0.0
        return [f_bin, sfd, sfdd]
    return [f_bin, 0.0, 0.0]


def _stage_K_decoded(plan, idx, spans):
    """Effective stage-idx bank count on `plan['box']` (respecting unresolved dims on narrow boxes)."""
    from . import planner_shapes as _ps
    s = plan["stages"][idx]
    bk = s["bank"]
    lat = bk.get("lattice", bk["kind"])
    if lat == "a3star" and bk.get("mu"):
        met = bk.get("metric") or ("coh" if int(s["N"]) == 1 else "semi")
        g00, _, g11, g22 = _ps._stage_metric_3x3(s["T"], s["L"], s["N"], met)
        mu = float(bk["mu"])
        sf = 4.0 * math.sqrt(mu / 5.0) / math.sqrt(max(1e-30, g00))
        sfd = 2.0 * math.sqrt(mu / max(1e-30, g11))
        sfdd = 2.0 * math.sqrt(mu / max(1e-30, g22))
        if spans[0] > sf and spans[1] > sfd and spans[2] > sfdd:
            sp = next(x for x in plan["spectra"] if x["id"] == s["spectra"])
            return _ps._a3star_bank_count(
                plan["box"], s["T"], s["L"], s["N"], met, mu,
                contraction=float(bk.get("contraction", 1.0) or 1.0),
                f_stride_q0=int(bk.get("f_stride_q0", 0) or 0),
                f_bin_hz=1.0 / (float(sp["P"]) * float(sp["T_seg"])),
                orient=bk.get("orient", "100"),
            )
        return max(1.0, spans[0] / sf) * max(1.0, spans[1] / sfd) * max(1.0, spans[2] / sfdd)
    stp = _fast_stage_step(plan, idx)
    tot = 1.0
    for d in range(3):
        if stp[d] > 0 and spans[d] > 0:
            tot *= max(1.0, spans[d] / stp[d])
    return tot


def _sample_stage_offsets(plan, k, spans, n_pts=64):
    """Deterministic offset samples in (a) stage k's child window and (b) stage k-1's Voronoi cell.
    Returns (win_deltas, m_win_clipped, vor_deltas, m_vor)."""
    from . import planner_shapes as _ps
    st, pr = plan["stages"][k], plan["stages"][k - 1]
    rng = np.random.default_rng(777 + k)
    Kp = _stage_K_decoded(plan, k - 1, spans)
    Kc = _stage_K_decoded(plan, k, spans)
    m_vor = Kc / max(Kp, 1.0)

    bk = st["bank"]
    encl = bk.get("enclosure", "rect_window")
    if encl == "rect_window" and bk.get("win"):
        cstep = _fast_stage_step(plan, k)
        ranges = []
        m_win = 1.0
        for d, w in enumerate(bk["win"][:3]):
            lo, hi = (int(w[0]), int(w[1])) if isinstance(w, (list, tuple)) else (-int(w), int(w))
            if cstep[d] <= 0 or spans[d] <= 0:
                ranges.append(np.array([0.0]))
            else:
                n_box = spans[d] / cstep[d]
                m_win *= _clipped_window_1d(lo, hi, n_box)
                lim = max(0, int(math.floor(0.5 * n_box)))
                ranges.append(np.arange(max(lo, -lim), min(hi, lim) + 1, dtype=float))
        while len(ranges) < 3:
            ranges.append(np.array([0.0]))
        n0, n1, n2 = len(ranges[0]), len(ranges[1]), len(ranges[2])
        tot_g = n0 * n1 * n2
        if tot_g <= n_pts:
            g0, g1, g2 = np.meshgrid(ranges[0], ranges[1], ranges[2], indexing="ij")
            rep = max(1, n_pts // max(1, tot_g))
            f0, f1, f2 = np.tile(g0.ravel(), rep), np.tile(g1.ravel(), rep), np.tile(g2.ravel(), rep)
        else:
            f0 = ranges[0][rng.integers(0, n0, size=n_pts)]
            f1 = ranges[1][rng.integers(0, n1, size=n_pts)]
            f2 = ranges[2][rng.integers(0, n2, size=n_pts)]
        xi = rng.uniform(-0.5, 0.5, size=(len(f0), 3))
        win_d = ((f0 + xi[:, 0]) * cstep[0], (f1 + xi[:, 1]) * cstep[1], (f2 + xi[:, 2]) * cstep[2])
    elif encl in ("minkowski_ellipsoid", "exact_cell", "pattern") and bk.get("mu") and pr["bank"].get("mu"):
        p_met = pr["bank"].get("metric") or ("coh" if int(pr["N"]) == 1 else "semi")
        c_met = bk.get("metric") or ("coh" if int(st["N"]) == 1 else "semi")
        gp = _ps._stage_metric_3x3(pr["T"], pr["L"], pr["N"], p_met)
        gc = _ps._stage_metric_3x3(st["T"], st["L"], st["N"], c_met)
        Uip = np.linalg.inv(np.array(_ps._chol_upper_3x3(*gp)))
        Uic = np.linalg.inv(np.array(_ps._chol_upper_3x3(*gc)))
        mu_p, mu_c = float(pr["bank"]["mu"]), float(bk["mu"])
        m_win = _ps._minkowski_children_a3star(
            pr["T"], pr["L"], pr["N"], p_met, mu_p,
            st["T"], st["L"], st["N"], c_met, mu_c,
            c_kappa=float(bk.get("contraction", 1.0) or 1.0),
        )
        if encl == "pattern":
            m_win = float(len(bk["pattern"]["offsets"]))
            mu_c = mu_c * float(bk["pattern"]["t_max"])
        elif encl == "exact_cell":
            # pattern enclosure: the exact child count (twin, meta.children_expected); the offsets keep the ellipsoid model
            m_ex = (plan.get("meta", {}).get("children_expected") or {}).get(str(k))
            if m_ex:
                m_win = float(m_ex)
        if pr["bank"].get("enclosure") == "pattern":
            mu_p = mu_p * float(pr["bank"]["pattern"]["t_max"])
        Qp, Qc = mu_p * (Uip @ Uip.T), mu_c * (Uic @ Uic.T)
        best_det, best_Q = float("inf"), None
        for u in np.linspace(-5.0, 5.0, 21):
            t = 10.0 ** u
            Q = (1.0 + 1.0 / t) * Qp + (1.0 + t) * Qc
            det = float(np.linalg.det(Q))
            if det > 0.0 and det < best_det:
                best_det, best_Q = det, Q
        L_chol = np.linalg.cholesky(best_Q)
        v = rng.standard_normal((n_pts, 3))
        v /= np.linalg.norm(v, axis=1, keepdims=True)
        r = rng.uniform(0.0, 1.0, size=(n_pts, 1)) ** (1.0 / 3.0)
        deltas = (v * r) @ L_chol.T
        in_box = (
            (np.abs(deltas[:, 0]) <= 0.5 * spans[0])
            & (np.abs(deltas[:, 1]) <= 0.5 * spans[1])
            & (np.abs(deltas[:, 2]) <= 0.5 * spans[2])
        )
        clip_frac = max(1.0 / n_pts, float(np.mean(in_box)))
        m_win = max(1.0, m_win * clip_frac)
        if np.any(in_box):
            deltas = deltas[in_box]
        win_d = (deltas[:, 0], deltas[:, 1], deltas[:, 2])
    else:
        m_win = float(bk.get("m_max", 1.0) or 1.0)
        win_d = (np.zeros(1), np.zeros(1), np.zeros(1))

    p_lat = pr["bank"].get("lattice", pr["bank"]["kind"])
    if p_lat == "a3star" and pr["bank"].get("mu"):
        p_met = pr["bank"].get("metric") or ("coh" if int(pr["N"]) == 1 else "semi")
        Uip = np.linalg.inv(np.array(_ps._chol_upper_3x3(*_ps._stage_metric_3x3(pr["T"], pr["L"], pr["N"], p_met))))
        mu_p = float(pr["bank"]["mu"])
        v = rng.standard_normal((n_pts, 3))
        v /= np.linalg.norm(v, axis=1, keepdims=True)
        r = (rng.uniform(0.0, 1.0, size=(n_pts, 1)) ** (1.0 / 3.0)) * (0.8803 * math.sqrt(mu_p))
        d_vor = (v * r) @ Uip.T
        vor_d = (
            np.clip(d_vor[:, 0], -0.5 * spans[0], 0.5 * spans[0]),
            np.clip(d_vor[:, 1], -0.5 * spans[1], 0.5 * spans[1]),
            np.clip(d_vor[:, 2], -0.5 * spans[2], 0.5 * spans[2]),
        )
    else:
        pstep = _fast_stage_step(plan, k - 1)
        xi = rng.uniform(-0.5, 0.5, size=(n_pts, 3))
        vor_d = (
            xi[:, 0] * min(pstep[0], spans[0]),
            xi[:, 1] * min(pstep[1], spans[1]),
            xi[:, 2] * min(pstep[2], spans[2]),
        )
    return win_d, m_win, vor_d, m_vor


_STAGE_COND_CACHE = {}

# Survivor-replay calibration: per transition class (transition_class(plan, k)) a scale s applied to the
# per-offset squared correlation, rho^2 -> min(rho2_max, s rho^2), fitted against executor
# counts.  Keys "<plan shape>|<class>" take precedence over "<class>".  Empty (s = 1 everywhere) = unscaled model.  Prices only: the certificate's rigorous bounds
# (certify_survivor_bounds_arb) never read it.
RHO2_SCALE = {}


def transition_class(plan, k):
    """Coarse geometry class of the stage pair (k-1, k): parent/child combiner kinds and whether the child keeps the
    parent's coherent length (same T: re-test of the same data / child batch) or lengthens it (recombination)."""
    st, pr = plan["stages"][k], plan["stages"][k - 1]
    rel = "sameT" if abs(float(st["T"]) - float(pr["T"])) <= 1e-6 * max(1.0, float(pr["T"])) else "longT"
    return f"{pr['combine']['kind']}>{st['combine']['kind']}:{rel}"


def _stage_cond_key(plan, k, spans, n_pts):
    st, pr = plan["stages"][k], plan["stages"][k - 1]
    specs = {s["id"]: s for s in plan["spectra"]}
    sp_p, sp_c = specs[pr["spectra"]], specs[st["spectra"]]
    bp, bc = pr["bank"], st["bank"]
    win = bc.get("win")
    win_k = tuple(tuple(w) if isinstance(w, (list, tuple)) else int(w) for w in win) if win else None
    step_p = tuple(bp.get("step", ())) if bp.get("step") else None
    step_c = tuple(bc.get("step", ())) if bc.get("step") else None
    return (
        k, n_pts,
        round(spans[0], 6), round(spans[1], 18), round(spans[2], 26),
        pr["combine"]["kind"], st["combine"]["kind"],
        float(pr["T"]), float(pr["L"]), int(pr["N"]),
        float(st["T"]), float(st["L"]), int(st["N"]),
        float(sp_p["T_seg"]), int(sp_p["P"]), sp_p["kind"], sp_p.get("subbin_shift", "none"),
        float(sp_c["T_seg"]), int(sp_c["P"]), sp_c["kind"], sp_c.get("subbin_shift", "none"),
        bp.get("lattice", bp["kind"]), bp.get("metric"), float(bp.get("mu", 0.0) or 0.0),
        float(bp.get("contraction", 1.0) or 1.0), int(bp.get("f_stride_q0", 0) or 0), step_p,
        bc.get("lattice", bc["kind"]), bc.get("metric"), float(bc.get("mu", 0.0) or 0.0),
        float(bc.get("contraction", 1.0) or 1.0), int(bc.get("f_stride_q0", 0) or 0), step_c,
        bc.get("enclosure", "rect_window"), win_k, int(bc.get("m_max", 0) or 0),
        int(pr["select"].get("dof", 4 * int(pr["N"]))), float(pr["select"].get("x", 0.0) or 0.0),
        int(st["select"].get("dof", 4 * int(st["N"]))), float(st["select"].get("x", 0.0) or 0.0),
    )


def _keep_equiv_tail(plan, k, d, x):
    """Keep masks (price model only): (dof, threshold) of a keep-masked stage of a pair on different providers, mapped to
    the unmasked stage (all terms, same tail q): the masked stage keeps its planned pass fraction, and the measured
    downstream survivor counts of keep plans stay within +1..+28 % of the base plan's (measured on production runs),
    while the correlated twin evaluated at the masked dof over-predicts them ~2x (it assumes the masked sum sees every
    term of the other stage).  Unchanged without a mask."""
    sp = {s_["id"]: s_ for s_ in plan.get("spectra", [])}.get(plan["stages"][k].get("spectra")) or {}
    if not sp.get("keep_mask"):
        return d, x
    from . import antenna_keep as _ak
    sk = _ak.stage_keep(plan, k)
    if sk is None:
        return d, x
    d_all = _ak.term_dof(sp) * int(sk[1].size)
    q = float(special.chdtrc(d, max(x, 0.0)))
    return d_all, float(stats.chi2.isf(q, d_all))


def conditional_stage_survival(plan, k, K_prev=None, K_cur=None, prev_surv=None, n_pts=64, rho2_scale=None):
    """Expected conditional survival for stage k given stage k-1 survivors, under the correlated SVD twin.

    rho2_scale: optional explicit per-transition-class scale mapping (or scalar float) overriding module-global
    `RHO2_SCALE` without mutating it (thread-safe for price_counts). Pass `{}` to force unscaled (s = 1.0).

    Returns dict: {'p_cond_win', 'p_cond_vor', 'm_win', 'm_vor', 'mean_rho2', 'rho2_max', 'E_surv', 'q_k'}.
    """
    from . import planner_shapes as _ps
    from . import twins_select as _ts
    stages = plan["stages"]
    st, pr = stages[k], stages[k - 1]
    bx = plan["box"]
    spans = [_ps.box_bandwidth(bx), _ps.box_fd_span(bx), _ps.box_fdd_span(bx)]

    # An lmax2 stage (or parent) has no chi2 pair law: Q14 proxy min(K_k q_k, m_k Sv_{k-1}) with the exact tail
    if _is_lmax2(st) or _is_lmax2(pr):
        from . import lmax_law as _lm
        q_k = (_lm.sf(_ts.guarded(float(st["select"]["x"])), int(st["N"])) if _is_lmax2(st)
               else float(stats.chi2.sf(_ts.guarded(float(st["select"]["x"])), int(st["select"].get("dof", 4 * int(st["N"]))))))
        m_k = float(st["bank"].get("m_max", 1.0) or 1.0)
        e_ev = (prev_surv * m_k) if prev_surv is not None else 0.0
        kq = (K_cur * q_k) if (K_cur is not None and K_cur > 0.0) else float("inf")
        e_s = min(kq, e_ev) if prev_surv is not None else 0.0
        return {"p_cond_win": min(1.0, e_s / e_ev) if e_ev > 0 else q_k, "p_cond_vor": q_k, "m_win": m_k, "m_vor": m_k,
                "mean_rho2": 0.0, "rho2_max": 0.0, "E_surv": e_s, "q_k": q_k}
    # Non-chi2 / wander stages fall back to independence
    if st["combine"]["kind"] == "MAXPLUS_TRACK" or pr["combine"]["kind"] == "MAXPLUS_TRACK":
        q_k = float(st["select"].get("q", st["select"].get("alpha", 0.01) / max(1.0, K_cur or 1.0)))
        m_k = float(st["bank"].get("m_max", 1.0) or 1.0)
        e_s = (prev_surv * m_k * q_k) if prev_surv is not None else 0.0
        return {"p_cond_win": q_k, "p_cond_vor": q_k, "m_win": m_k, "m_vor": 1.0,
                "mean_rho2": 0.0, "rho2_max": 0.0, "E_surv": e_s, "q_k": q_k}

    rho_s = 1.0
    scale_map = RHO2_SCALE if rho2_scale is None else rho2_scale
    if scale_map:
        if isinstance(scale_map, (int, float)):
            rho_s = float(scale_map)
        else:
            cls = transition_class(plan, k)
            shp = (plan.get("meta") or {}).get("shape", "")
            rho_s = float(scale_map.get(f"{shp}|{cls}", scale_map.get(cls, 1.0)))
    ckey = (_stage_cond_key(plan, k, spans, n_pts), rho_s)
    cached = _STAGE_COND_CACHE.get(ckey)
    if cached is not None:
        p_cond_win, p_cond_vor, m_win, m_vor, mean_rho2, rho2_max, qc = cached
    else:
        specs = {s["id"]: s for s in plan["spectra"]}
        sp_p, sp_c = specs[pr["spectra"]], specs[st["spectra"]]
        sel_p, sel_c = pr["select"], st["select"]
        d_p = int(sel_p.get("dof", 4 * int(pr["N"])))
        d_c = int(sel_c.get("dof", 4 * int(st["N"])))
        a = _ts.guarded(float(sel_p["x"])) if "x" in sel_p else float(stats.chi2.isf(float(sel_p.get("q", 1e-4)), d_p))
        b = _ts.guarded(float(sel_c["x"])) if "x" in sel_c else float(stats.chi2.isf(float(sel_c.get("q", 1e-6)), d_c))
        if pr.get("spectra") != st.get("spectra"):      # keep masks (no-op without a mask)
            d_p, a = _keep_equiv_tail(plan, k - 1, d_p, a)
            d_c, b = _keep_equiv_tail(plan, k, d_c, b)
        qp = float(special.chdtrc(d_p, max(a, 0.0)))
        qc = float(special.chdtrc(d_c, max(b, 0.0)))

        T_p, L_p, N_p = float(pr["T"]), float(pr["L"]), int(pr["N"])
        T_c, L_c = float(st["T"]), float(st["L"])

        win_d, m_win, vor_d, m_vor = _sample_stage_offsets(plan, k, spans, n_pts=n_pts)
        L_ov = min(L_p, L_c)
        n_samp = min(max(1, N_p), 6)
        if n_samp == 1:
            t_sub = np.array([0.0])
        else:
            half = 0.5 * L_ov * (1.0 - 1.0 / max(N_p, 1))
            t_sub = np.linspace(-half, half, n_samp)

        f_bin_p = 1.0 / max(1e-30, float(sp_p["P"]) * float(sp_p["T_seg"]))
        jitter_hz = 0.0
        if pr["combine"]["kind"] == "INCOH_TREE" and st["combine"]["kind"] != "INCOH_TREE":
            jitter_hz = max(jitter_hz, 0.5 * f_bin_p)
        if sp_p.get("subbin_shift", "none") != sp_c.get("subbin_shift", "none"):
            jitter_hz = max(jitter_hz, 0.5 * f_bin_p)

        r2_win = np.mean(seg_overlap_sq(*win_d, t_sub, T_p, jitter_hz), axis=1)
        r2_vor = np.mean(seg_overlap_sq(*vor_d, t_sub, T_p, jitter_hz), axis=1)
        if T_c > T_p * (1.0 + 1e-6):
            f_ov = min(1.0, L_p / max(L_c, 1e-12))
            r2_win = r2_win * f_ov
            r2_vor = r2_vor * f_ov
            rho2_max = f_ov
        else:
            rho2_max = 1.0

        if rho_s != 1.0:
            r2_win = np.minimum(rho2_max, r2_win * rho_s)
            r2_vor = np.minimum(rho2_max, r2_vor * rho_s)
        r_grid = np.linspace(0.0, rho2_max, 6)
        p_grid = np.array([pair_joint_tail(a, b, d_p, d_c, r) for r in r_grid])
        p_cond_win = float(np.mean(np.interp(r2_win, r_grid, p_grid))) / max(qp, 1e-300)
        p_cond_vor = float(np.mean(np.interp(r2_vor, r_grid, p_grid))) / max(qp, 1e-300)
        p_cond_win = min(1.0, max(qc, p_cond_win))
        p_cond_vor = min(1.0, max(qc, p_cond_vor))
        mean_rho2 = float(np.mean(r2_win))
        if len(_STAGE_COND_CACHE) >= 4096:
            _STAGE_COND_CACHE.clear()
        _STAGE_COND_CACHE[ckey] = (p_cond_win, p_cond_vor, m_win, m_vor, mean_rho2, rho2_max, qc)

    # Deduplicated survivor count when prev_surv is supplied
    if K_cur is None and K_prev is not None:
        K_cur = K_prev * m_vor
    E_surv = 0.0
    if prev_surv is not None and prev_surv > 0.0:
        m_cap = float(st["bank"].get("m_max", m_win) or m_win)
        m_w = min(m_cap, m_win)
        m_v = min(m_w, m_vor)
        e_win = prev_surv * m_w * p_cond_win
        e_vor = prev_surv * m_v * p_cond_vor
        K_k_qc = (K_cur * qc) if (K_cur is not None and K_cur > 0.0) else float("inf")
        if K_k_qc <= 0.0:
            E_surv = 0.0
        elif not math.isfinite(K_k_qc):
            E_surv = e_win
        else:
            p_near = min(1.0, e_vor / K_k_qc)
            p_w = e_win / K_k_qc
            p_extra = max(0.0, p_w - p_near)
            p_eff = min(1.0, p_near + ((1.0 - p_near) ** 2) * p_extra)
            E_surv = K_k_qc * p_eff
    return {
        "p_cond_win": p_cond_win,
        "p_cond_vor": p_cond_vor,
        "m_win": m_win,
        "m_vor": m_vor,
        "mean_rho2": mean_rho2,
        "rho2_max": rho2_max,
        "E_surv": E_surv,
        "q_k": qc,
    }


def predict_plan_survivors(plan, K_fulls=None, m_wins=None, n_pts=128):
    """End-to-end correlated survivor expectation per stage of `plan`.

    Returns list of dicts per stage: {'k', 'K_full', 'evaluated', 'expected_survivors',
    'expected_survivors_indep', 'p_cond_win', 'mean_rho2', 'refinement'}.
    """
    from . import planner_shapes as _ps
    from . import twins_select as _ts
    bx = plan["box"]
    spans = [_ps.box_bandwidth(bx), _ps.box_fd_span(bx), _ps.box_fdd_span(bx)]
    stages = plan["stages"]
    out = []
    e_corr = 0.0
    e_indep = 0.0
    for k, st in enumerate(stages):
        K_k = float(K_fulls[k]) if (K_fulls is not None and k < len(K_fulls)) else _stage_K_decoded(plan, k, spans)
        sel = st["select"]
        dof = int(sel.get("dof", 4 * int(st["N"])))
        if "x" in sel and _is_lmax2(st):
            from . import lmax_law as _lm
            q_k = _lm.sf(_ts.guarded(float(sel["x"])), int(st["N"]))
        elif "x" in sel and st["combine"]["kind"] != "MAXPLUS_TRACK":
            q_k = float(stats.chi2.sf(_ts.guarded(float(sel["x"])), dof))
        else:
            q_k = float(sel.get("q", sel.get("alpha", 0.01) / max(1.0, K_k)))
        if k == 0:
            e_eval = K_k
            e_corr = K_k * q_k
            e_indep = K_k * q_k
            out.append({
                "k": 0, "K_full": K_k, "evaluated": e_eval,
                "expected_survivors": e_corr, "expected_survivors_indep": e_indep,
                "p_cond_win": q_k, "mean_rho2": 0.0, "refinement": False,
            })
            continue
        res = conditional_stage_survival(plan, k, K_prev=out[-1]["K_full"], K_cur=K_k, prev_surv=e_corr, n_pts=n_pts)
        m_use = float(m_wins[k]) if (m_wins is not None and k < len(m_wins)) else min(
            float(st["bank"].get("m_max", res["m_win"]) or res["m_win"]), res["m_win"]
        )
        e_eval = e_corr * m_use
        e_corr_new = res["E_surv"]
        e_indep = e_indep * m_use * q_k
        out.append({
            "k": k, "K_full": K_k, "evaluated": e_eval,
            "expected_survivors": e_corr_new, "expected_survivors_indep": e_indep,
            "p_cond_win": res["p_cond_win"], "mean_rho2": res["mean_rho2"],
            "refinement": stage_is_refinement(plan, k),
        })
        e_corr = e_corr_new
    return out


# ---------------------------------------------------------------------------------------------- rigorous arb bounds
def _flint():
    from . import cert as _cert
    return _cert._flint()


def arb_ncx2_sf_grid_enclosure(y_arb, dof, lam_grid):
    """Rigorous arb two-sided enclosures (lo_list, hi_list) on P(ncx2_dof(lam) >= y) for lam in lam_grid (even dof = 2n).

    Q(y; lam) = sum_{j=0}^J Pois(j; m) Q_{2(n+j)}(y) + rem, with 0 <= rem <= 1 - sum_{j=0}^J Pois(j; m) since Q in [0, 1].
    Thus lo = em * P(m) <= Q(y; lam) <= em * P(m) + rem = hi.
    """
    from . import cert as _cert
    fl = _flint()
    arb = fl.arb
    if dof % 2:
        raise ValueError("odd dof not supported")
    n = dof // 2
    yh = (y_arb if isinstance(y_arb, arb) else arb(float(y_arb))) / 2
    if _cert.arb_hi(yh) <= 0.0:
        ones = [arb(1) for _ in lam_grid]
        return ones, list(ones)
    mmax = max((_cert.arb_hi(l) if isinstance(l, arb) else float(l)) for l in lam_grid) / 2.0 if len(lam_grid) else 0.0
    J = int(mmax + 20.0 * math.sqrt(mmax + 1.0) + 60)
    Q = [yh.gamma_upper(arb(n), regularized=1)]
    term = (-yh).exp() * (yh ** n) / arb(n + 1).gamma()
    for j in range(J):
        Q.append(Q[-1] + term)
        term = term * yh / (n + j + 1)
    coef_P, coef_S = [], []
    f = arb(1)
    for j in range(J + 1):
        if j:
            f = f * j
        coef_P.append(Q[j] / f)
        coef_S.append(1 / f)
    P = fl.arb_poly(coef_P)
    S = fl.arb_poly(coef_S)
    lo_out, hi_out = [], []
    for lam in lam_grid:
        m = (lam if isinstance(lam, arb) else arb(float(lam))) / 2
        if _cert.arb_hi(m) <= 0.0:
            lo_out.append(Q[0])
            hi_out.append(Q[0])
            continue
        em = (-m).exp()
        v_lo = em * P(m)
        rem = 1 - em * S(m)
        if _cert.arb_hi(rem) <= 0.0:
            rem = arb(0)
        v_hi = v_lo + rem
        if _cert.arb_lo(v_lo) >= 1.0:
            v_lo = arb(1)
        if _cert.arb_lo(v_hi) >= 1.0:
            v_hi = arb(1)
        lo_out.append(v_lo)
        hi_out.append(v_hi)
    return lo_out, hi_out


def arb_ncx2_sf_grid(y_arb, dof, lam_grid):
    """Rigorous arb upper bounds on P(ncx2_dof(lam) >= y) for lam in lam_grid (even dof = 2n)."""
    return arb_ncx2_sf_grid_enclosure(y_arb, dof, lam_grid)[1]


def arb_chernoff_pair_upper(a_arb, b_arb, d_p, d_c, rho2_upper=1.0):
    """Rigorous arb 2-D Chernoff upper bound on P(S_p >= a, S_c >= b) with singular values <= sqrt(rho2_upper).
    Fast (O(1) arithmetic) for any dof and any rho2_upper in [0, 1]."""
    from . import cert as _cert
    from scipy import optimize
    fl = _flint()
    arb = fl.arb
    a_arb = a_arb if isinstance(a_arb, arb) else arb(float(a_arb))
    b_arb = b_arb if isinstance(b_arb, arb) else arb(float(b_arb))
    a_lo, b_lo = max(0.0, _cert.arb_lo(a_arb)), max(0.0, _cert.arb_lo(b_arb))
    r2 = float(np.clip(rho2_upper, 0.0, 1.0))
    d_ov = min(int(d_p), int(d_c))
    nu_ov, nu_p, nu_c = 0.5 * d_ov, 0.5 * (int(d_p) - d_ov), 0.5 * (int(d_c) - d_ov)

    def f_float(xy):
        s, t = xy
        if s < 0.0 or t < 0.0 or s >= 0.499999 or t >= 0.499999:
            return 1e30
        denom = 1.0 - 2.0 * s - 2.0 * t + 4.0 * (1.0 - r2) * s * t
        if denom <= 1e-14:
            return 1e30
        val = -s * a_lo - t * b_lo
        if nu_p > 0.0:
            val -= nu_p * math.log(1.0 - 2.0 * s)
        if nu_c > 0.0:
            val -= nu_c * math.log(1.0 - 2.0 * t)
        if nu_ov > 0.0:
            val -= nu_ov * math.log(denom)
        return val

    s0 = max(0.0, 0.5 * (1.0 - d_p / max(a_lo, 1e-9)))
    t0 = max(0.0, 0.5 * (1.0 - d_c / max(b_lo, 1e-9)))
    best_v, best_xy = 0.0, (0.0, 0.0)
    for cand in ((s0, 0.0), (0.0, t0), (0.5 * s0, 0.5 * t0), (0.25 * s0, 0.25 * t0), (0.1 * s0, 0.1 * t0)):
        v = f_float(cand)
        if v < best_v:
            best_v, best_xy = v, cand
    res = optimize.minimize(f_float, best_xy, method="Nelder-Mead",
                            options={"xatol": 1e-9, "fatol": 1e-9, "maxiter": 400})
    if res.fun < best_v:
        best_xy = (max(0.0, float(res.x[0])), max(0.0, float(res.x[1])))
    s_a, t_a = arb(best_xy[0]), arb(best_xy[1])
    r2_a = arb(r2)
    denom = 1 - 2 * s_a - 2 * t_a + 4 * (1 - r2_a) * s_a * t_a
    if _cert.arb_lo(denom) <= 0.0 or _cert.arb_lo(1 - 2 * s_a) <= 0.0 or _cert.arb_lo(1 - 2 * t_a) <= 0.0:
        return arb(1)
    logp = -s_a * a_arb - t_a * b_arb
    if nu_p > 0.0:
        logp = logp - arb(int(d_p) - d_ov) / 2 * (1 - 2 * s_a).log()
    if nu_c > 0.0:
        logp = logp - arb(int(d_c) - d_ov) / 2 * (1 - 2 * t_a).log()
    if nu_ov > 0.0:
        logp = logp - arb(d_ov) / 2 * denom.log()
    return logp.exp()


def arb_pair_tail_upper(a_arb, b_arb, d_p, d_c, rho2_upper=1.0, n_bins=128, d_ov_max=None, cutoff=None):
    """Rigorous arb upper bound on P0(S_p >= a, S_c >= b) for arbitrary cross-correlation singular values
    sigma_m^2 <= rho2_upper with at most d_ov_max / 4 non-zero singular values.

    Uses monotone Riemann-Stieltjes upper sums over U ~ chi2(d_ov) with exact tail, capped by the marginals
    Q_{d_p}(a), Q_{d_c}(b) and (for 0 < rho2_upper < 1) also min'd with the aligned bound and 2-D Chernoff.
    If `cutoff` (float) is provided, summation may stop early once `arb_lo(tot) > cutoff` (returns a partial
    lower-bounded value > cutoff so callers testing `< cutoff` get the identical boolean result).
    """
    from . import cert as _cert
    fl = _flint()
    arb = fl.arb
    d_p, d_c = int(d_p), int(d_c)
    a_arb = a_arb if isinstance(a_arb, arb) else arb(float(a_arb))
    b_arb = b_arb if isinstance(b_arb, arb) else arb(float(b_arb))
    qa = arb(1) if _cert.arb_lo(a_arb) <= 0.0 else _cert.arb_chi2_sf(a_arb, d_p)
    qb = arb(1) if _cert.arb_lo(b_arb) <= 0.0 else _cert.arb_chi2_sf(b_arb, d_c)
    marg = qa if _cert.arb_hi(qa) <= _cert.arb_hi(qb) else qb
    r2 = float(np.clip(rho2_upper, 0.0, 1.0))
    if r2 <= 0.0:
        return qa * qb
    d_ov = min(d_p, d_c)
    if d_ov_max is not None:
        d_ov = min(d_ov, int(d_ov_max))
    if d_ov <= 0:
        return qa * qb
    d_p_ex = d_p - d_ov
    d_c_ex = d_c - d_ov
    if d_p_ex == 0 and d_c_ex > 0:
        return arb_pair_tail_upper(b_arb, a_arb, d_c, d_p, r2, n_bins=n_bins, d_ov_max=d_ov, cutoff=cutoff)

    if r2 >= 1.0 or (d_p_ex > 0 and d_c_ex > 0):
        if d_p_ex == 0 and d_c_ex == 0:
            return marg
        a_hi, b_hi = _cert.arb_hi(a_arb), _cert.arb_hi(b_arb)
        b_lo = _cert.arb_lo(b_arb)
        if d_c_ex == 0:
            if b_lo <= 0.0:
                return qa
            if b_lo >= a_hi:
                return qb
            u_lo = b_lo
            u_top = a_hi
        else:
            # Both d_p_ex > 0 and d_c_ex > 0: S_p = U + R_p, S_c = U + R_c (U ~ chi2(d_ov), R_p, R_c independent).
            # Conditioned on U = u, P(S_p >= a, S_c >= b | U = u) = Q_{d_p_ex}(a - u) * Q_{d_c_ex}(b - u), increasing in u.
            u_lo = 0.0
            u_top = max(a_hi, b_hi)
            if u_top <= 0.0:
                return arb(1)
        sd_ov = math.sqrt(2.0 * max(d_ov, 4.0))
        u_mid = min(u_top, max(u_lo, float(d_ov)) + 12.0 * sd_ov + 40.0)
        if u_mid < u_top - 1e-6:
            n1 = max(16, int(0.75 * n_bins))
            n2 = max(8, n_bins - n1)
            pts = np.concatenate([np.linspace(u_lo, u_mid, n1 + 1), np.linspace(u_mid, u_top, n2 + 1)[1:]])
        else:
            pts = np.linspace(u_lo, u_top, n_bins + 1)
        us = [arb(float(x)) for x in pts]
        n_seg = len(us) - 1
        q_prev = arb(1) if _cert.arb_lo(us[0]) <= 0.0 else _cert.arb_chi2_sf(us[0], d_ov)
        q_last = arb(1) if _cert.arb_lo(us[-1]) <= 0.0 else _cert.arb_chi2_sf(us[-1], d_ov)
        tot = q_last
        marg_hi = _cert.arb_hi(marg)
        for i in range(n_seg):
            if _cert.arb_hi(tot) >= marg_hi:
                break
            if cutoff is not None and _cert.arb_lo(tot) > cutoff:
                break
            u_next = us[i + 1]
            q_next = q_last if i == n_seg - 1 else (arb(1) if _cert.arb_lo(u_next) <= 0.0 else _cert.arb_chi2_sf(u_next, d_ov))
            mass = q_prev - q_next
            q_prev = q_next
            if _cert.arb_hi(mass) <= 0.0:
                continue
            rem_a = a_arb - u_next
            q_rp = arb(1) if _cert.arb_lo(rem_a) <= 0.0 else _cert.arb_chi2_sf(rem_a, d_p_ex)
            if d_c_ex > 0:
                rem_b = b_arb - u_next
                q_rc = arb(1) if _cert.arb_lo(rem_b) <= 0.0 else _cert.arb_chi2_sf(rem_b, d_c_ex)
                tot = tot + mass * q_rp * q_rc
            else:
                tot = tot + mass * q_rp
        best = tot if _cert.arb_hi(tot) < marg_hi else marg
        if r2 < 1.0 and d_p_ex > 0 and d_c_ex > 0:
            # Also compare with full-rank r2 bound (d_ov_max=None) in case r2 < 1 beats rank reduction at r2=1
            alt = arb_pair_tail_upper(a_arb, b_arb, d_p, d_c, rho2_upper=r2, n_bins=n_bins, d_ov_max=None, cutoff=cutoff)
            if _cert.arb_hi(alt) < _cert.arb_hi(best):
                best = alt
        return best

    # 0 < r2 < 1, d_c_ex == 0
    best = marg
    # Check if exact ncx2 Poisson-mixture quadrature is fast (mmax <= 1500)
    a_lo, b_lo = max(0.0, _cert.arb_lo(a_arb)), max(0.0, _cert.arb_lo(b_arb))
    u0 = a_lo if d_p_ex == 0 else 0.0
    u_center = max(u0, float(d_ov), r2 * b_lo + (1.0 - r2) * d_ov, a_lo * d_ov / max(1, d_p))
    sd = math.sqrt(2.0 * max(d_ov, u_center))
    u_hi = max(u_center + 20.0 * sd + 120.0, a_lo + 10.0 * sd + 60.0)
    mmax_est = 0.5 * u_hi * r2 / max(1.0 - r2, 1e-12)
    if mmax_est <= 400.0:
        r2_arb = arb(r2)
        omr2 = 1 - r2_arb
        y_arb = b_arb / omr2
        u_d1 = max(u0, u_center - 8.0 * sd)
        u_d2 = min(u_hi, u_center + 10.0 * sd)
        pts = [u0]
        if u_d1 > u0 + 1e-6:
            pts.extend(np.linspace(u0, u_d1, 13)[1:])
        pts.extend(np.linspace(u_d1, u_d2, max(32, n_bins // 2) + 1)[1:])
        if u_hi > u_d2 + 1e-6:
            pts.extend(np.linspace(u_d2, u_hi, 13)[1:])
        us = [arb(float(x)) for x in pts]
        q_ov = [_cert.arb_chi2_sf(u, d_ov) for u in us]
        ratio = r2_arb / omr2
        q_nc = arb_ncx2_sf_grid(y_arb, d_ov, [u * ratio for u in us[1:]])
        tot = q_ov[-1]
        for i in range(len(us) - 1):
            mass = q_ov[i] - q_ov[i + 1]
            if _cert.arb_hi(mass) <= 0.0:
                continue
            if d_p_ex > 0:
                rem_a = a_arb - us[i + 1]
                q_r = arb(1) if _cert.arb_lo(rem_a) <= 0.0 else _cert.arb_chi2_sf(rem_a, d_p_ex)
            else:
                q_r = arb(1)
            tot = tot + mass * q_r * q_nc[i]
        if _cert.arb_hi(tot) < _cert.arb_hi(best):
            best = tot
    else:
        # Fast rigorous fallbacks for huge dof + intermediate rho2: min(aligned r2=1 bound, 2-D Chernoff bound)
        al = arb_pair_tail_upper(a_arb, b_arb, d_p, d_c, rho2_upper=1.0, n_bins=n_bins, cutoff=cutoff)
        if _cert.arb_hi(al) < _cert.arb_hi(best):
            best = al
        ch = arb_chernoff_pair_upper(a_arb, b_arb, d_p, d_c, rho2_upper=r2)
        if _cert.arb_hi(ch) < _cert.arb_hi(best):
            best = ch
    return best


def arb_kyfan_chain_upper(xs_arb, dofs):
    """Rigorous arb universal multi-stage upper bound on P0(S_0 >= x_0, ..., S_m >= x_m)
    for non-increasing even dofs d_0 >= d_1 >= ... >= d_m > 0, via Ky Fan eigenvalue majorization
    and Karamata convexity (holds for EVERY offset/alignment/segmentation)."""
    from . import cert as _cert
    fl = _flint()
    arb = fl.arb
    m = len(dofs)
    if m == 0:
        return arb(1)
    for i in range(m - 1):
        if dofs[i] < dofs[i + 1]:
            raise ValueError("Ky Fan chain requires non-increasing dofs")
    xs_lo = [max(0.0, _cert.arb_lo(x if isinstance(x, arb) else arb(float(x)))) for x in xs_arb]
    # Pool-Adjacent-Violators (isotonic regression) for optimal 0 <= u_0 <= ... <= u_{m-1} < 0.5
    blocks = []
    for j in range(m):
        dj = dofs[j] - (dofs[j + 1] if j + 1 < m else 0)
        xj = xs_lo[j] - (xs_lo[j + 1] if j + 1 < m else 0.0)
        blocks.append([float(dj), float(xj), [j]])
        while len(blocks) >= 2:
            d1, x1, i1 = blocks[-2]
            d2, x2, i2 = blocks[-1]
            u1 = 0.0 if x1 <= d1 else 0.5 * (1.0 - d1 / x1)
            u2 = 0.0 if x2 <= d2 else 0.5 * (1.0 - d2 / x2)
            if u1 > u2:
                blocks[-2] = [d1 + d2, x1 + x2, i1 + i2]
                blocks.pop()
            else:
                break
    u = [0.0] * m
    for db, xb, idxs in blocks:
        ub = 0.0 if xb <= db else min(0.5 - 1e-12, 0.5 * (1.0 - db / xb))
        for idx in idxs:
            u[idx] = ub
    # Evaluate -sum_{j=0}^{m-1} t_j x_j - sum 0.5 (d_j - d_{j+1}) log(1 - 2 u_j) with t_j >= 0 exact in arb.
    # Construct non-negative binary-exact increments t_j directly and accumulate u_j = sum_{i<=j} t_i
    # in arb; previously arb_lo(arb(0)) == -5e-324 < 0 tripped the guard whenever pooling set u[j] == u[j-1].
    logp = arb(0)
    prev_u = arb(0)
    prev_u_f = 0.0
    for j in range(m):
        uf = max(prev_u_f, min(0.5 - 1e-12, float(u[j])))
        if uf <= prev_u_f:
            tj = arb(0)
            uj = prev_u
        else:
            tj = arb(uf - prev_u_f)
            uj = prev_u + tj
        if _cert.arb_lo(1 - 2 * uj) <= 0.0:
            return arb(1)
        xj_a = xs_arb[j] if isinstance(xs_arb[j], arb) else arb(float(xs_arb[j]))
        if uf > prev_u_f:
            logp = logp - tj * xj_a
        dj = dofs[j] - (dofs[j + 1] if j + 1 < m else 0)
        if dj > 0:
            logp = logp - (arb(dj) / 2) * (1 - 2 * uj).log()
        prev_u = uj
        prev_u_f = uf
    val = logp.exp()
    return arb(1) if _cert.arb_lo(val) >= 1.0 else val


def arb_split3_tail_upper(x1_arb, x2_arb, x3_arb, d1, d2, d3, rho12_upper=1.0, rho3_upper=1.0,
                          d_ov12_max=None, n_bins=96, p12_arb=None):
    """Rigorous arb upper bound on P0(S_1 >= x_1, S_2 >= x_2, S_3 >= x_3) when (S_1, S_2) are measurable w.r.t.
    a data set A and S_3 ~ chi2(d_3) (coherent single-segment stage, d_3 = 4) has squared overlap sigma^2 <= rho3_upper
    with A (so S_3 | F_A ~ (1 - sigma^2) chi2_{d_3}(sigma^2 / (1 - sigma^2) U_in) with U_in ~ chi2_{d_3} in F_A).

    Proof:
      Let E = {S_1 >= x_1, S_2 >= x_2} in F_A and F(u) = P0(E, U_in >= u). For every u >= 0,
          F(u) <= F_bar(u) := min(p_pair(x_1, x_2; rho12), p_pair(x_1, u; 1), p_pair(x_2, u; 1), Q_{d_3}(u)).
      Since g(u; r) = P((1 - r) chi2_{d_3}(r/(1 - r) u) >= x_3) is increasing in u, integration by parts gives
          P0(E, S_3 >= x_3) <= g(0; sigma^2) F_bar(0) + int_0^inf F_bar(u) dg(u; sigma^2) =: I(sigma^2).
      Each branch of F_bar(u) has non-decreasing Radon-Nikodym density -f_i'(u) / f_{chi2_{d_3}}(u) in u (0, Q_{d_1-d_3}(x_1-u),
      Q_{d_2-d_3}(x_2-u), 1), and at any crossover of min_i f_i the active -f_i' jumps upward, so h(u) = -F_bar'(u) / f_{chi2_{d_3}}(u)
      is non-decreasing on [0, inf). Writing h(u) = h(0) + int_0^inf 1{u >= a} dh(a) with dh >= 0, Fubini yields
          I(r) = h(0) Q_{d_3}(x_3) + int_0^inf P(U >= a, V_r >= x_3) dh(a),
      which is increasing in r in [0, 1] by exact bivariate chi2 correlation monotonicity. Hence I(sigma^2) <= I(rho3_upper).
      Finally, the monotone Riemann-Stieltjes sum over 0 = u_0 < ... < u_M using two-sided arb enclosures (g_lo, g_hi)
      of g(u_i; rho3_upper) bounds I(rho3_upper) rigorously outward.
    """
    from . import cert as _cert
    fl = _flint()
    arb = fl.arb
    d1, d2, d3 = int(d1), int(d2), int(d3)
    x1_arb = x1_arb if isinstance(x1_arb, arb) else arb(float(x1_arb))
    x2_arb = x2_arb if isinstance(x2_arb, arb) else arb(float(x2_arb))
    x3_arb = x3_arb if isinstance(x3_arb, arb) else arb(float(x3_arb))
    q3 = arb(1) if _cert.arb_lo(x3_arb) <= 0.0 else _cert.arb_chi2_sf(x3_arb, d3)
    p12 = p12_arb if p12_arb is not None else arb_pair_tail_upper(
        x1_arb, x2_arb, d1, d2, rho2_upper=rho12_upper, n_bins=64, d_ov_max=d_ov12_max,
    )
    if d1 < d3 or d2 < d3:
        return p12 if _cert.arb_hi(p12) <= _cert.arb_hi(q3) else q3
    r3 = float(np.clip(rho3_upper, 0.0, 1.0))
    if r3 <= 0.0:
        return p12 * q3
    if r3 >= 1.0 - 1e-12:
        p13 = arb_pair_tail_upper(x1_arb, x3_arb, d1, d3, rho2_upper=1.0, n_bins=64)
        p23 = arb_pair_tail_upper(x2_arb, x3_arb, d2, d3, rho2_upper=1.0, n_bins=64)
        best = p12
        for cand in (p13, p23, q3):
            if _cert.arb_hi(cand) < _cert.arb_hi(best):
                best = cand
        return best

    x3_lo = max(0.0, _cert.arb_lo(x3_arb))
    u_c = max(float(d3), r3 * x3_lo + (1.0 - r3) * d3)
    sd = math.sqrt(2.0 * max(float(d3), u_c))
    u_hi = max(u_c + 20.0 * sd + 120.0, x3_lo + 80.0)
    mmax_est = 0.5 * u_hi * r3 / max(1.0 - r3, 1e-12)
    if mmax_est > 400.0:
        # Monotone upper bound at r3 = 1: avoids degree > 1500 arb_poly when r3 is very close to 1
        p13 = arb_pair_tail_upper(x1_arb, x3_arb, d1, d3, rho2_upper=1.0, n_bins=64)
        p23 = arb_pair_tail_upper(x2_arb, x3_arb, d2, d3, rho2_upper=1.0, n_bins=64)
        best = p12
        for cand in (p13, p23, q3):
            if _cert.arb_hi(cand) < _cert.arb_hi(best):
                best = cand
        return best
    u_d1 = max(0.0, u_c - 6.0 * sd)
    u_d2 = min(u_hi, u_c + 10.0 * sd)
    pts = [0.0]
    if u_d1 > 1e-6:
        pts.extend(np.linspace(0.0, u_d1, 17)[1:])
    pts.extend(np.linspace(u_d1, u_d2, max(32, n_bins) + 1)[1:])
    if u_hi > u_d2 + 1e-6:
        pts.extend(np.linspace(u_d2, u_hi, 17)[1:])
    us = [arb(float(u)) for u in pts]

    r3_a = arb(r3)
    omr3 = 1 - r3_a
    y_a = x3_arb / omr3
    ratio = r3_a / omr3
    g_lo, g_hi = arb_ncx2_sf_grid_enclosure(y_a, d3, [u * ratio for u in us])

    # Compute Q_{d3}(u_i) and cumulative aligned pair bounds p_pair(x_a, u_i; d_a, d_3, 1) in one O(M) backward pass.
    q_u = [arb(1)] + [_cert.arb_chi2_sf(u, d3) for u in us[1:]]

    def _aligned_pair_on_grid(xa, da):
        qa = arb(1) if _cert.arb_lo(xa) <= 0.0 else _cert.arb_chi2_sf(xa, da)
        if da == d3:
            res = []
            for i in range(len(us)):
                res.append(qa if _cert.arb_hi(qa) <= _cert.arb_hi(q_u[i]) else q_u[i])
            return res
        dex = da - d3
        res = [None] * len(us)
        res[-1] = q_u[-1]
        qa_hi = _cert.arb_hi(qa)
        for i in range(len(us) - 2, -1, -1):
            prev_r = res[i + 1]
            mass = q_u[i] - q_u[i + 1]
            if _cert.arb_hi(mass) <= 0.0:
                val = prev_r
            elif prev_r is qa and _cert.arb_lo(mass) >= 0.0:
                # Adding non-negative mass*qr to qa can only increase arb_hi, which clamps back to qa
                val = qa
            else:
                rem = xa - us[i + 1]
                qr = arb(1) if _cert.arb_lo(rem) <= 0.0 else _cert.arb_chi2_sf(rem, dex)
                val = prev_r + mass * qr
            if qa_hi < _cert.arb_hi(val):
                val = qa
            if _cert.arb_hi(q_u[i]) < _cert.arb_hi(val):
                val = q_u[i]
            res[i] = val
        return res

    p1_grid = _aligned_pair_on_grid(x1_arb, d1)
    p2_grid = _aligned_pair_on_grid(x2_arb, d2)

    F_hat = []
    for i in range(len(us)):
        fb = p12
        for cand in (q_u[i], p1_grid[i], p2_grid[i]):
            if _cert.arb_hi(cand) < _cert.arb_hi(fb):
                fb = cand
        F_hat.append(fb)

    tot = g_hi[1] * F_hat[0]
    for i in range(1, len(us) - 1):
        dg = g_hi[i + 1] - g_lo[i]
        if _cert.arb_hi(dg) > 0.0:
            tot = tot + F_hat[i] * dg
    rem_tail = 1 - g_lo[-1]
    if _cert.arb_hi(rem_tail) > 0.0:
        tot = tot + F_hat[-1] * rem_tail

    best = tot
    for cand in (p12, q3):
        if _cert.arb_hi(cand) < _cert.arb_hi(best):
            best = cand
    return best


def certify_survivor_bounds_arb(plan, K_fulls, m_maxs, x_effs, dofs, q_arbs=None, n_bins=128,
                                desc_pair_fn=None, triple_count_fn=None, lean_parts=False):
    """Rigorous arb upper bounds on E0 #surv_box_k for every stage k of `plan`.

    At stage 0: Sv_0 = K_0 Q_{d_0}(x'_0).
    At stage k >= 1: takes the minimum of:
      (1) Q14 recursion: min(K_k Q_{d_k}(x'_k), m_k Sv_{k-1});
      (2) Exact SVD-monotone pair bounds over every ancestor j < k:
          K_j * desc(j->k) * arb_pair_tail_upper(x'_j, x'_k, d_j, d_k, rho2_upper(j, k), d_ov_max=4*r_max(j, k)),
          where desc(j->k) = min(prod_{i=j+1}^k m_i, desc_pair_fn(j, k)) (distinct cells when desc_pair_fn is given);
      (3) Universal Ky Fan multi-stage Chernoff bounds over every non-increasing-dof contiguous chain j..k (k - j >= 2)
          and 3-stage chains (j1, j2, k) (sound triple count via triple_count_fn or K_{j1} * prod m_i);
      (4) Exact split-data 3-stage bounds arb_split3_tail_upper(j1, j2, k) whenever stage k is coherent (N_k == 1)
          with strictly new data relative to stages (j1, j2) (rho3 < 1), multiplied by the sound triple count.

    Returns list of dicts: {'k', 'Sv_arb', 'Sv_hi', 'q14_hi', 'basis', 'lemma'}.

    lean_parts=True adds 'lean' to every dict: the smallest of the candidates above that the Lean instance can
    re-derive (vernier.lean_emit), with its factors (arb balls): {'basis': 'tail', 'Sv'} (K_k q_k), {'basis': 'eval',
    'Sv'} (m_k Sv'_{k-1}, with the previous stage's Lean bound Sv'), {'basis': 'pair', 'j', 'K', 'desc', 'p', 'Sv'}
    (K_j desc p), {'basis': 'triple', 'j1', 'j2', 'T', 'p', 'Sv'} (T p, split-data or 3-stage Ky Fan),
    {'basis': 'chain', 'j', 'K', 'desc', 'p', 'Sv'} (K_j prod_m p, contiguous Ky Fan chain j..k). Only candidates that
    were evaluated in full (accepted as the running best when evaluated) enter, so every 'p' is an upper bound. The
    other keys do not change.
    """
    from . import cert as _cert
    fl = _flint()
    arb = fl.arb
    n_stages = len(plan["stages"])
    if q_arbs is None:
        q_arbs = [stage_q_arb(plan["stages"][k], x_effs[k], dofs[k]) for k in range(n_stages)]
    K_arbs = [arb(float(K)) for K in K_fulls]
    m_arbs = [arb(1)] + [arb(float(m)) for m in m_maxs[1:]]

    out = []
    # Minimal plans (e.g. synthetic test plans) without combine / span metadata: no stage pair structure to exploit,
    # so the rigorous Q14 recursion Sv_k = min(K_k q_k, m_k Sv_{k-1}) is used for every stage.
    if any(not isinstance(st.get("combine"), dict) or "kind" not in st["combine"] or "L" not in st or "T" not in st
           for st in plan["stages"]):
        prev = None
        for k in range(n_stages):
            kq = K_arbs[k] * q_arbs[k]
            if k == 0:
                sv = kq
            else:
                mp = m_arbs[k] * prev
                sv = kq if _cert.arb_hi(kq) <= _cert.arb_hi(mp) else mp
            out.append({"k": k, "Sv_arb": sv, "Sv_hi": _cert.arb_hi(sv), "q14_hi": _cert.arb_hi(sv),
                        "basis": "stage0" if k == 0 else "q14",
                        "lemma": ("stage-0 marginal expectation K_0 Q(x'_0)" if k == 0
                                  else "Q14 bound min(K_k q_k, m_k Sv_{k-1}) (minimal plan: no stage metadata)")})
            if lean_parts:
                out[-1]["lean"] = {"basis": "tail" if sv is kq else "eval", "Sv": sv}
            prev = sv
        return out
    sv_q14_prev = None
    sv_best_prev = None
    lean_prev = None
    for k in range(n_stages):
        st = plan["stages"][k]
        is_mp = _nonchi2(st)   # wander / lmax2 stages: no chi2 pair, chain or split laws (Q14 only)
        kq = K_arbs[k] * q_arbs[k]
        lean = None
        if lean_parts:
            lean = {"basis": "tail", "Sv": kq}
            if k > 0:
                ev_l = m_arbs[k] * lean_prev
                if _cert.arb_hi(ev_l) < _cert.arb_hi(kq):
                    lean = {"basis": "eval", "Sv": ev_l}

        def _offer(cand):
            nonlocal lean
            if lean is not None and _cert.arb_hi(cand["Sv"]) < _cert.arb_hi(lean["Sv"]):
                lean = cand
        if k == 0:
            sv_q14 = kq
            sv_best = kq
            basis = "stage0"
            lemma = "stage-0 marginal expectation K_0 Q(x'_0)"
        else:
            sv_q14 = kq if _cert.arb_hi(kq) <= _cert.arb_hi(m_arbs[k] * sv_q14_prev) else (m_arbs[k] * sv_q14_prev)
            # Tighter Q14 recursion using improved sv_best_prev
            m_prev = m_arbs[k] * sv_best_prev
            sv_best = kq if _cert.arb_hi(kq) <= _cert.arb_hi(m_prev) else m_prev
            basis = "q14"
            lemma = "Q14 bound min(K_k q_k, m_k Sv_{k-1})"
            if not is_mp:
                desc_prod = arb(1)
                prod_m_map = {}
                pair_specs = []
                for j in range(k - 1, -1, -1):
                    desc_prod = desc_prod * m_arbs[j + 1]
                    prod_m_map[j] = desc_prod
                    if _nonchi2(plan["stages"][j]):
                        continue
                    desc_use = desc_prod
                    if desc_pair_fn is not None:
                        d_alt = desc_pair_fn(j, k)
                        if d_alt is not None and math.isfinite(d_alt) and d_alt < _cert.arb_hi(desc_use):
                            desc_use = arb(float(d_alt))
                    pair_specs.append((j, desc_use, desc_prod))
                    # Evaluate O(1) Ky Fan chain first so sv_best is tight before expensive pair quadrature
                    if (k - j >= 2 and all(dofs[i] >= dofs[i + 1] for i in range(j, k))
                            and not any(_nonchi2(plan["stages"][i]) for i in range(j, k + 1))):
                        p_kf = arb_kyfan_chain_upper(x_effs[j:k + 1], dofs[j:k + 1])
                        cand_kf = K_arbs[j] * desc_prod * p_kf
                        if _cert.arb_hi(cand_kf) < _cert.arb_hi(sv_best):
                            _offer({"basis": "chain", "j": j, "K": K_arbs[j], "desc": desc_prod, "p": p_kf,
                                    "Sv": cand_kf})
                            sv_best = cand_kf
                            basis = f"kyfan({j}..{k})"
                            lemma = f"Ky Fan / Karamata multi-stage Chernoff bound (stages {j}..{k}, arb)"
                for j, desc_use, desc_prod in pair_specs:
                    # Exact lower-bound pruning: any valid pair bound >= Q(x_j) * Q(x_k) (attained at sigma = 0)
                    best_hi_cur = _cert.arb_hi(sv_best)
                    coeff_j = K_arbs[j] * desc_use
                    if _cert.arb_lo(coeff_j * q_arbs[j] * q_arbs[k]) * 0.99 > best_hi_cur:
                        continue
                    r2_ub = stage_pair_overlap_bound(plan, j, k)
                    d_ov_max = 4 * stage_pair_overlap_rank_bound(plan, j, k)
                    c_lo = _cert.arb_lo(coeff_j)
                    cut_j = (best_hi_cur / c_lo) * 1.0001 if (c_lo > 0.0 and math.isfinite(best_hi_cur)) else None
                    p_jk = arb_pair_tail_upper(x_effs[j], x_effs[k], dofs[j], dofs[k],
                                               rho2_upper=r2_ub, n_bins=n_bins, d_ov_max=d_ov_max, cutoff=cut_j)
                    cand = coeff_j * p_jk
                    if _cert.arb_hi(cand) < _cert.arb_hi(sv_best):
                        _offer({"basis": "pair", "j": j, "K": K_arbs[j], "desc": desc_use, "p": p_jk, "Sv": cand})
                        sv_best = cand
                        basis = f"pair({j}->{k})"
                        lemma = (f"correlated SVD-monotone pair bound (ancestor {j} -> {k}, "
                                 f"rho^2 <= {r2_ub:.4g}, arb Riemann-Stieltjes)")
                # 3-stage bounds (j1, j2, k): split-data exact conditioning (when stage k has strictly new coherent data)
                # and 3-stage Ky Fan chains (when non-increasing dofs), both using sound triple counts T_max(j1, j2, k).
                if k >= 2:
                    for j1 in range(k - 1):
                        if _nonchi2(plan["stages"][j1]):
                            continue
                        for j2 in range(j1 + 1, k):
                            if _nonchi2(plan["stages"][j2]):
                                continue
                            t_cnt = K_arbs[j1] * prod_m_map[j1]
                            if triple_count_fn is not None:
                                tc_val = triple_count_fn(j1, j2, k)
                                if tc_val is not None and math.isfinite(tc_val) and tc_val < _cert.arb_hi(t_cnt):
                                    t_cnt = arb(float(tc_val))
                            if not math.isfinite(_cert.arb_hi(t_cnt)) or _cert.arb_hi(t_cnt) >= 1e290:
                                continue
                            # 3-stage Ky Fan chain (O(1)) first to tighten sv_best before split3 quadrature
                            if dofs[j1] >= dofs[j2] >= dofs[k]:
                                p_kf3 = arb_kyfan_chain_upper(
                                    [x_effs[j1], x_effs[j2], x_effs[k]],
                                    [dofs[j1], dofs[j2], dofs[k]],
                                )
                                cand_kf3 = t_cnt * p_kf3
                                if _cert.arb_hi(cand_kf3) < _cert.arb_hi(sv_best):
                                    _offer({"basis": "triple", "j1": j1, "j2": j2, "T": t_cnt, "p": p_kf3,
                                            "Sv": cand_kf3})
                                    sv_best = cand_kf3
                                    basis = f"kyfan3({j1},{j2},{k})"
                                    lemma = f"Ky Fan / Karamata 3-stage Chernoff bound (stages {j1},{j2},{k}, arb)"
                            # Exact split-data 3-stage bound when stage k is coherent (N_k == 1) with new data (rho3 < 1)
                            rho3 = stage_split3_overlap_bound(plan, j1, j2, k)
                            if rho3 < 1.0 - 1e-6:
                                # Exact lower-bound pruning: Theorem B bound I(rho3) >= I(0) = p12 * q_k >= q_j1 * q_j2 * q_k
                                if _cert.arb_lo(t_cnt * q_arbs[j1] * q_arbs[j2] * q_arbs[k]) * 0.99 > _cert.arb_hi(sv_best):
                                    continue
                                r12 = stage_pair_overlap_bound(plan, j1, j2)
                                dov12 = 4 * stage_pair_overlap_rank_bound(plan, j1, j2)
                                p3 = arb_split3_tail_upper(
                                    x_effs[j1], x_effs[j2], x_effs[k],
                                    dofs[j1], dofs[j2], dofs[k],
                                    rho12_upper=r12, rho3_upper=rho3, d_ov12_max=dov12, n_bins=min(96, n_bins),
                                )
                                cand3 = t_cnt * p3
                                if _cert.arb_hi(cand3) < _cert.arb_hi(sv_best):
                                    _offer({"basis": "triple", "j1": j1, "j2": j2, "T": t_cnt, "p": p3, "Sv": cand3})
                                    sv_best = cand3
                                    basis = f"split3({j1},{j2}->{k})"
                                    lemma = (f"exact 3-stage split-data bound (stages {j1},{j2} -> {k}, "
                                             f"rho3 <= {rho3:.4g}, arb Riemann-Stieltjes)")
        sv_q14_prev = sv_q14
        sv_best_prev = sv_best
        out.append({
            "k": k,
            "Sv_arb": sv_best,
            "Sv_hi": _cert.arb_hi(sv_best),
            "q14_hi": _cert.arb_hi(sv_q14),
            "basis": basis,
            "lemma": lemma,
        })
        if lean_parts:
            out[-1]["lean"] = lean
            lean_prev = lean["Sv"]
    return out
