# SPDX-License-Identifier: GPL-3.0-or-later
"""Certificates (vernier-cert/1): the arb certifier, validation and consistency with the plan.

A certificate is written before the run, from the twins only (never from data), with arb enclosures rounded outward.
Its numbers (the `q14` block: bank bounds, child bounds, H0 tails, thresholds; the size, power and cost sections) are
the numerical hypotheses of the Lean theorem `GwReach.design_guarantee` (lean/GwReach/Design.lean, docs/lean.md).
For a certificate written by `certify` below, `vernier lean-emit --check` instantiates the theorem with these numbers
and Lean checks the size and cost arithmetic and the logical reduction. The H0 tails, the per-stage miss bounds and
the power average are arb computations under the model assumptions (Gaussian stationary noise with known floors,
exact timing, the plan's orientation law, the retained-power lemmas of the primitives); Lean takes them as
hypotheses and does not re-derive them. Planner/atlas certificates carry the numbers of their Lean instance in
meta.lean_inputs (vernier.lean_record: final-bank bounds, per-template unit rates, survivor-bound witnesses).

  size   P0(declare | u) <= sum of `size.terms` <= alpha for every shift u: the final-bank union K_K Q(x_K), or
         Theorem F (ancestor-pair bound) over an ancestor stage (min of the two), plus a Markov term
         E#surv_k / cap_k per capped stage (a cap declares, never drops), plus the union over admissible tracks for
         delta / J stages;
  power  for every source with depth D <= D_P: mean_c max(0, 1 - sum_k beta_k(D, c)) >= p_det, c on 400 left
         endpoints, beta_k from arb tables of the ncx2 CDF (upper bounds) at non-centralities rounded down;
  cost   E0[cost] <= c0 + sum_k (a_k E_k + b_k Sv_k) with E_0 = K_0, Sv_k = min(K_k q_k, E_k), E_{k+1} = m_k Sv_k,
         priced with a named price table (vernier.prices.cost).

Numerics: python-flint arb (ball arithmetic, 192 bits). Tails are evaluated at x (1 - THRESH_GUARD_CERT), which covers
the kernel's guard VN_THRESH_GUARD and the fp32 rounding of x. Decimal strings are rounded outward.
"""
import hashlib
import json
import math
import time
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal

import numpy as np

from . import plan as _plan
from . import prices as _prices
from . import retained as _retained
class _LazyTwins:
    """twins (scipy.stats, ~0.5-0.8 s to import) loaded on first use: a run only needs check_against_plan and
    sha256_file_bytes, which do not touch it."""

    def __getattr__(self, name):
        from . import twins
        return getattr(twins, name)


_tw = _LazyTwins()
from .schema import SchemaError, schema_errors

PREC_BITS = 192
THRESH_GUARD_CERT = 1.5e-6      # >= VN_THRESH_GUARD (1e-6) + fp32 rounding of x (6e-8)
LAM_RATIO = 1.0 + 5e-4          # geometric lambda grid of the ncx2 CDF tables
PSI_RATIO = 1.0 + 1e-4          # base grid of a psi-cell stage's offset-averaged miss table h(lam0)
PSI_REL_FLOOR = 1e-4            # psi-cell factors below this (relative) read h(0) (an upper bound)
POWER_SLACK = 1e-12
SOFTWARE_VERSION = "0.1.0"
ABI = 1


_FLINT_MOD = None
_ARB_HALF_DOF = {}


def _flint():
    global _FLINT_MOD
    fl = _FLINT_MOD
    if fl is None:
        import flint as fl
        _FLINT_MOD = fl
    if fl.ctx.prec != PREC_BITS:
        fl.ctx.prec = PREC_BITS
    return fl


# ---------------------------------------------------------------------------------------------- decimal helpers
def dec_up(v, digits=17):
    """Decimal string >= v (float, Decimal, or arb ball)."""
    if hasattr(v, "upper") and hasattr(v, "mid"):
        s = v.upper().str(digits + 8, radius=False)
        d = Decimal(s)
        if d == 0:
            return "0"
        q = Decimal(1).scaleb(d.adjusted() - digits + 1)
        return _fmt(d.quantize(q, rounding=ROUND_CEILING) + (q if d > 0 else Decimal(0)))
    d = v if isinstance(v, Decimal) else Decimal(repr(float(v)))
    if d == 0:
        return "0"
    q = Decimal(1).scaleb(d.adjusted() - digits + 1)
    return _fmt(d.quantize(q, rounding=ROUND_CEILING))


def dec_down(v, digits=17):
    d = Decimal(repr(float(v)))
    if d == 0:
        return "0"
    q = Decimal(1).scaleb(d.adjusted() - digits + 1)
    return _fmt(d.quantize(q, rounding=ROUND_FLOOR))


def _fmt(d):
    s = format(d.normalize(), "E") if (abs(d.adjusted()) > 15) else format(d.normalize(), "f")
    s = s.replace("E+", "e").replace("E-", "e-").replace("E", "e")
    return s


def arb_hi(a):
    """Float upper bound of an arb ball (outward by one ulp)."""
    v = float(a.mid() + a.rad())
    return math.nextafter(v, math.inf)


def arb_lo(a):
    v = float(a.mid() - a.rad())
    return math.nextafter(v, -math.inf)


def enclosure(a):
    return {"lo": dec_down(max(arb_lo(a), 0.0)), "hi": dec_up(arb_hi(a))}


# ---------------------------------------------------------------------------------------------- arb statistics
def x_eff(x, dof=0, fp16_rel_err=0.0):
    """Lower bound of the effective threshold x (1 - guard) as an arb; if fp16_rel_err > 0 (APPROXIMATE centred fp16
    storage), folds the deterministic worst-case quantization bound |S_fp16 - S| <= eps (S + dof) outward."""
    _flint()
    from flint import arb
    xg = arb(float(x)) * (1 - arb(THRESH_GUARD_CERT))
    if fp16_rel_err > 0.0:
        eps = arb(float(fp16_rel_err))
        val = (xg - eps * arb(int(dof))) / (1 + eps)
        if arb_lo(val) <= 0.0:
            return arb(0)
        return val
    return xg


def x_power_eff(x, dof=0, fp16_rel_err=0.0):
    """Upper bound (float) on the effective detection-miss threshold when fp16_rel_err > 0:
    S_fp16 < x implies S < (x + eps * dof) / (1 - eps)."""
    if fp16_rel_err <= 0.0:
        return float(x)
    _flint()
    from flint import arb
    eps = arb(float(fp16_rel_err))
    return arb_hi((arb(float(x)) + eps * arb(int(dof))) / (1 - eps))


def arb_chi2_sf(x, dof):
    """Q_dof(x) = P(chi2_dof >= x) as an arb ball, dof even (regularised upper gamma)."""
    fl = _flint()
    if dof % 2:
        raise ValueError("odd dof not supported (all statistics are sums of chi2_4 / chi2_2 terms)")
    xa = x if isinstance(x, fl.arb) else fl.arb(float(x))
    half = dof >> 1
    s = _ARB_HALF_DOF.get(half)
    if s is None:
        s = fl.arb(half)
        if len(_ARB_HALF_DOF) < 4096:
            _ARB_HALF_DOF[half] = s
    return (xa / 2).gamma_upper(s, regularized=1)


def chi2_tail_upper(x, dof, fp16_rel_err=0.0):
    """Upper bound (float) of P0(stat >= x (1 - guard)) for stat ~ chi2_dof."""
    return arb_hi(arb_chi2_sf(x_eff(x, dof, fp16_rel_err), dof))


def final_threshold(K, dof, alpha, rel=1e-9):
    """Smallest float x (up to rel) with K Q_dof(x (1 - guard)) <= alpha certified in arb (planner / translators)."""
    fl = _flint()
    x = _tw.chi2_isf(min(alpha / K, 0.5), dof)
    target = fl.arb(repr(float(alpha)))
    while not (fl.arb(K) * arb_chi2_sf(x_eff(x), dof) < target):
        x *= 1.0 + 1e-7
    lo = x * (1 - 1e-5)
    while fl.arb(K) * arb_chi2_sf(x_eff(lo), dof) < target:
        lo *= 1 - 1e-5
    hi = x
    while hi - lo > rel * hi:
        mid = 0.5 * (lo + hi)
        if fl.arb(K) * arb_chi2_sf(x_eff(mid), dof) < target:
            hi = mid
        else:
            lo = mid
    return hi


def stage_threshold(q, dof, rel=1e-9):
    """Smallest float x with Q_dof(x (1 - guard)) <= q certified (intermediate stages, selector chi2_tail)."""
    return final_threshold(1.0, dof, q, rel)


def ncx2_cdf_table(x, dof, grid):
    """Upper bounds of P(ncx2_dof(lam) <= x(1 - 0)) on a lambda grid (arb, dof even = 2n):
    CDF = sum_j Pois(j; m) G_j, m = lam/2, G_j = P(Gamma(n + j) <= x/2) decreasing in j, truncated at J with the tail
    weight bounded by G_{J+1} (AUDIT_R2 cert.py, generalised to any even dof). The threshold here is the plain x:
    the miss event is stat < x (1 - guard) <= x, so P(stat < x(1-g)) <= CDF(x)."""
    fl = _flint()
    arb, arb_poly = fl.arb, fl.arb_poly
    if dof % 2:
        raise ValueError("odd dof")
    n = dof // 2
    y = arb(float(x)) / 2
    mmax = float(np.max(grid)) / 2 if len(grid) else 0.0
    J = int(mmax + 20.0 * math.sqrt(mmax + 1.0) + 60)
    G = [y.gamma_lower(arb(n), regularized=1)]
    term = (-y).exp() * y ** n / arb(n + 1).gamma()      # e^{-y} y^n / n!
    for j in range(J + 1):
        G.append(G[-1] - term)                         # G_{j+1} = G_j - e^{-y} y^{n+j} / (n+j)!
        term = term * y / (n + j + 1)
    coef_P, coef_Q = [], []
    f = arb(1)
    for j in range(J + 1):
        if j:
            f = f * j
        coef_P.append(G[j] / f)
        coef_Q.append(1 / f)
    P = arb_poly(coef_P)
    Q = arb_poly(coef_Q)
    GJ1 = G[J + 1]
    out = np.empty(len(grid))
    for i, lam in enumerate(grid):
        m = arb(float(lam)) / 2
        em = (-m).exp()
        v = em * P(m) + (1 - em * Q(m)) * GJ1
        if not v.rad() < 1e-15:
            raise ArithmeticError(f"ncx2 table: wide ball {v} at lam {lam}")
        out[i] = min(1.0, arb_hi(v))
    return out


def theoremF_parts(Kp, desc, M, s, t, fp16_s=0.0, fp16_t=0.0):
    """arb components of R11 Lemma F0: returns (bound, p_pair, use_full), where bound = min(Kp Q_{4M}(s'),
    Kp * desc * P_M(s', t')), p_pair is Q_{4M}(s') if use_full else P_M(s', t')."""
    fl = _flint()
    arb = fl.arb
    s_, t_ = x_eff(s, 4 * M, fp16_s), x_eff(t, 4, fp16_t)
    q_full = arb_chi2_sf(s_, 4 * M)
    full = arb(Kp) * q_full
    if M == 1:
        xm = s_ if float(s) >= float(t) else t_
        PM = (-xm / 2).exp() * (1 + xm / 2)
    else:
        a = s_ - t_
        if arb_hi(a) <= 0:
            PM = (-t_ / 2).exp() * (1 + t_ / 2)
        else:
            if not arb_lo(a) > 0:
                raise ArithmeticError("Theorem F: s - t straddles 0")
            m = 2 * M - 2
            t1 = (-t_ / 2).exp() * (1 + t_ / 2) * (a / 2).gamma_upper(arb(m), regularized=1)
            br = (1 + s_ / 2) / m - a / (2 * (m + 1))
            t2 = (-s_ / 2).exp() * (a / 2) ** m / arb(m).gamma() * br
            if arb_hi(br) <= 0:
                t2 = arb(0)
            PM = t1 + t2
    pair = arb(Kp) * arb(desc) * PM
    if arb_hi(pair) < arb_hi(full):
        return pair, PM, False
    return full, q_full, True


def theoremF_upper(Kp, desc, M, s, t):
    """arb upper bound of Kp min(Q_{4M}(s'), desc P_M(s', t')) with guarded thresholds s', t' (R11 Lemma F0)."""
    return theoremF_parts(Kp, desc, M, s, t)[0]


def maxplus_track_counts(N, dm, dp, J=0, Jc=0):
    """Exact upper bound on admissible tracks per end cell for MAXPLUS_TRACK: (delta_tracks, jump_tracks).
    Matches MaxplusTrackTwin.paths_per_end_cell() and src/combine/maxplus.c:
      - delta_tracks = (dm + dp + 1)^(N - 1)
      - jump_tracks  = sum_{j=1}^{min(J, N-1)} C(N - 1, j) * w_jump_extra^j * (dm + dp + 1)^(N - 1 - j),
        where w_jump_extra = (2 * Jc + 1) - |[-Jc, Jc] cap [-dm, dp]| excludes transitions already counted in
        delta_tracks."""
    N = int(N)
    if N <= 1:
        return 1, 0
    dm, dp, J, Jc = int(dm), int(dp), int(J), int(Jc)
    W = dm + dp + 1
    tracks0 = W ** (N - 1)
    if J <= 0 or Jc <= 0:
        return tracks0, 0
    overlap = max(0, min(Jc, dm) - max(-Jc, -dp) + 1)
    w_jump_extra = max(0, (2 * Jc + 1) - overlap)
    if w_jump_extra == 0:
        return tracks0, 0
    tracks_j = 0
    for j in range(1, min(J, N - 1) + 1):
        tracks_j += math.comb(N - 1, j) * (w_jump_extra ** j) * (W ** (N - 1 - j))
    return tracks0, tracks_j


def maxplus_final_threshold(K, N, dof, dm, dp, alpha, J=0, Jc=0, rel=1e-9):
    """Smallest float x (up to rel) with K * (delta_tracks + jump_tracks) * Q_dof(x_eff) <= alpha in arb.
    Works in arb without float64 overflow/underflow even for large N (e.g. N = 640, delta = 2: 5^639 ~ 1e446)."""
    fl = _flint()
    t0, tj = maxplus_track_counts(N, dm, dp, J, Jc)
    n_paths = t0 + tj
    log_trials = math.log(float(K)) + math.log(n_paths)
    target_log = math.log(float(alpha)) - log_trials
    trials = fl.arb(float(K)) * fl.arb(int(n_paths))
    target = fl.arb(repr(float(alpha)))
    lo = float(dof)
    hi = float(dof) + 4.0 * max(1.0, -target_log) + 20.0 * math.sqrt(float(dof) * max(1.0, -target_log)) + 100.0
    while not (trials * arb_chi2_sf(x_eff(hi), dof) < target):
        hi *= 1.5
    while trials * arb_chi2_sf(x_eff(lo), dof) < target and lo > 1e-6:
        lo *= 0.5
    while hi - lo > rel * hi:
        mid = 0.5 * (lo + hi)
        if trials * arb_chi2_sf(x_eff(mid), dof) < target:
            hi = mid
        else:
            lo = mid
    return hi


def theoremF_final_threshold(Kp, desc, M, s, alpha):
    """Smallest final threshold t (float, up to 1e-9 relative) with the arb Theorem F pair bound <= alpha."""
    fl = _flint()
    target = fl.arb(repr(float(alpha)))
    t, ok = _tw.theoremF_threshold(Kp, desc, M, s, alpha)
    if not ok:
        raise ValueError("Theorem F: no threshold")
    t = max(t, 1e-6)
    while not (theoremF_upper(Kp, desc, M, s, t) < target):
        t *= 1.0 + 1e-8
    return t


# ---------------------------------------------------------------------------------------------- power
class PowerCertifier:
    """Rigorous power lower bound of a LadderModel at depths D in [D_lo, D_hi] (tables built once)."""

    def __init__(self, model, D_lo, D_hi, n=400):
        self.model, self.n = model, n
        self.g = _tw.g_pop(_tw.c_nodes(n))
        self.D_lo, self.D_hi = D_lo, D_hi
        self.tables = []
        for st in model.stages:
            if st.law.mode == "tail_bound":
                r, p, _ = st.law.tail_classes()
                rpos = r[(r > 0) & (p > 0)]
            else:
                r, w = st.law.classes()
                rpos = r[(r > 0) & (w > 0)]
            s = model.snr_rate * st.L
            lam_hi = s * float(self.g.max()) * (float(rpos.max()) if rpos.size else 1.0) / D_lo ** 2 * 1.001
            lam_lo = s * float(self.g.min()) * (float(rpos.min()) if rpos.size else 1.0) / D_hi ** 2 * 0.999
            floor = 1e-7
            psi = getattr(st, "am_psi", None)
            if psi is not None:          # psi-cell AM law: the factors rel <= 1 extend the table downwards
                rel = psi.factors(n)[0]
                rmin = max(float(rel[rel > 0].min()) if np.any(rel > 0) else 1.0, PSI_REL_FLOOR)
                lam_lo *= rmin
                floor *= rmin
            lam_lo = max(lam_lo, lam_hi * floor, 1e-12)
            ng = int(math.ceil(math.log(lam_hi / lam_lo) / math.log(LAM_RATIO))) + 2
            grid = lam_lo * LAM_RATIO ** np.arange(ng)
            xp = x_power_eff(st.x, st.dof, st.fp16_rel_err)
            dp = getattr(st, "dof_power", st.dof)                      # gap-aware law: dof of the covered segments
            tab = ncx2_cdf_table(xp, dp, grid)
            cdf0 = min(1.0, arb_hi(1 - arb_chi2_sf(xp, dp)))           # lam rounded down to 0
            self.tables.append((grid, tab, cdf0))

    def _miss_at(self, k, lam0):
        """Upper bounds of the offset-averaged miss of stage k at base non-centralities lam0 (1-d, before the
        retained-power law): array (classes, len(lam0)); lam0 is already rounded down by the caller."""
        st = self.model.stages[k]
        grid, tab, cdf0 = self.tables[k]
        m = lam0.size
        if st.law.mode == "tail_bound":
            r, p, cw = st.law.tail_classes()
            ncls = r.shape[0]
            res = np.empty((ncls, m), dtype=float)
            for cls in range(ncls):
                rc, pc, wc = r[cls], p[cls], cw[cls]
                p_cls = np.empty(m, dtype=float)
                step = max(1, min(50, int(4e6 // max(1, rc.size))))
                for c0 in range(0, m, step):
                    lc = lam0[c0:c0 + step, None, None] * rc[None, :, :]
                    idx = np.searchsorted(grid, lc, side="right") - 1
                    if np.any((lc > grid[-1] * LAM_RATIO) & (pc[None, :, :] > 0)):
                        raise ValueError("lambda above the table: widen D_lo")
                    f_hi = np.where(idx >= 0, tab[np.clip(idx, 0, None)], cdf0)
                    q_lo = np.clip(1.0 - f_hi, 0.0, 1.0)
                    p_cell = np.max(q_lo * pc[None, :, :], axis=2)
                    p_cell = np.clip(p_cell * (1.0 - 1e-12) - 1e-15, 0.0, 1.0)
                    p_cls[c0:c0 + step] = p_cell @ wc
                res[cls] = np.clip(1.0 - p_cls, 0.0, 1.0)
            return res
        r, w = st.law.classes()
        out = np.empty((r.shape[0], m), dtype=float)
        rem = np.maximum(0.0, 1.0 - w.sum(axis=1))[:, None]
        step = max(1, int(4e6 // max(1, r.size)))
        for c0 in range(0, m, step):
            lam = lam0[None, c0:c0 + step, None] * r[:, None, :]
            idx = np.searchsorted(grid, lam, side="right") - 1            # largest grid point <= lam
            if np.any((lam > grid[-1] * LAM_RATIO) & (w[:, None, :] > 0)):
                raise ValueError("lambda above the table: widen D_lo")
            vals = np.where(idx >= 0, tab[np.clip(idx, 0, None)], cdf0)
            out[:, c0:c0 + step] = np.clip((np.einsum("cna,ca->cn", vals, w) + rem) * (1 + 1e-12), 0.0, 1.0)
        return out

    def _psi_table(self, k):
        """Psi-cell AM law: the offset-averaged miss h(lam0) of stage k on a geometric base grid (ratio PSI_RATIO) covering the
        base non-centralities lam0 = snr L g(c) rel / D^2 of this certifier's D range with rel in [REL_FLOOR, 1]
        (rel <= 1 always; below the grid h(0), the miss at lam0 = 0, is used). h is nonincreasing in lam0 (every
        miss term is), so h at the largest grid point <= lam0 bounds the miss at lam0 from above."""
        cache = self.__dict__.setdefault("_psi_tabs", {})
        if k not in cache:
            st = self.model.stages[k]
            s = self.model.snr_rate * st.L
            hi = s * float(self.g.max()) / self.D_lo ** 2 * 1.001
            h0 = self._miss_at(k, np.zeros(1))[:, 0]
            if not hi > 0.0:                       # capture 0: every lambda is 0, the miss is h(0)
                cache[k] = (np.array([np.inf]), h0[:, None], h0)
                return cache[k]
            lo = max(s * float(self.g.min()) * PSI_REL_FLOOR / self.D_hi ** 2 * 0.999, hi * 1e-12, 1e-300)
            ng = int(math.ceil(math.log(hi / lo) / math.log(PSI_RATIO))) + 2
            base = lo * PSI_RATIO ** np.arange(ng)
            cache[k] = (base, self._miss_at(k, base), h0)
        return cache[k]

    def stage_miss(self, k, D):
        """Upper bounds beta_k(D, c_j) per class: array (classes, n).

        Psi-cell AM law: a stage with a psi-cell law (am_capture.PsiCells) averages the miss over its psi cells with the cell
        factors rel <= 1 (lower bounds of the per-orientation capture on each cell and c-interval), read from the
        stage's offset-averaged miss table h(lam0) (_psi_table) at the grid point below lam0 = snr L g rel / D^2."""
        from .am_capture import psi_factors
        st = self.model.stages[k]
        lam0 = (self.model.snr_rate * st.L * self.g / (D * D)) * (1.0 - 1e-12)
        psi = psi_factors(st, self.n)
        if psi is None:
            return self._miss_at(k, lam0)
        prel, pw = psi
        base, h, h0 = self._psi_table(k)
        lb = lam0[:, None] * prel * (1.0 - 1e-12)
        if np.any(lb > base[-1] * PSI_RATIO):
            raise ValueError("lambda above the psi table: widen D_lo")
        idx = np.searchsorted(base, lb, side="right") - 1
        vals = np.where(idx[None, :, :] >= 0, h[:, np.clip(idx, 0, None)], h0[:, None, None])   # (classes, n, N)
        return np.clip((vals @ pw) * (1.0 + 1e-12 * (len(pw) + 1)), 0.0, 1.0)

    def power(self, D):
        if not (self.D_lo <= D <= self.D_hi):
            raise ValueError("D outside the certified table range")
        mi = [self.stage_miss(k, D) for k in range(len(self.model.stages))]
        ncls = max(m.shape[0] for m in mi)
        tot = np.zeros((ncls, self.n))
        for m in mi:
            tot = tot + m
        p = np.clip(1.0 - tot * (1 + POWER_SLACK), 0.0, None)
        return float(np.min(np.mean(p, axis=1))) - POWER_SLACK, mi


def certify_depth(model, p_det=0.9, n=400, D_float=None, step=0.01):
    """Certified D_P floored to the 0.01 grid: largest D = j step with certified power >= p_det."""
    D0 = D_float or model.depth(p_det, n)
    if D0 <= 0:
        raise ValueError("design has no detection power at p_det")
    pc = PowerCertifier(model, D0 * 0.97, D0 * 1.002, n)
    j = int(math.floor(D0 / step + 1e-9))
    while j > 0:
        D = j * step
        if D < pc.D_lo:
            pc = PowerCertifier(model, D * 0.97, D * 1.002, n)
        P, mi = pc.power(D)
        if P >= p_det:
            lo, hi = D, min(D + step, pc.D_hi)          # raw certified depth (meta only): bisection
            while hi - lo > 1e-6 * lo:
                mid = 0.5 * (lo + hi)
                if pc.power(mid)[0] >= p_det:
                    lo = mid
                else:
                    hi = mid
            certify_depth.last_raw = lo
            return D, P, mi
        j -= 1
    raise ValueError("no certified depth")


# ---------------------------------------------------------------------------------------------- size
def size_terms(model, plan, alpha, E=None, Sv=None, surv_bound="correlated"):
    """Size terms (arb balls) and the per-stage tail bounds q_k (floats, upper).

    surv_bound:
      - "correlated" (default): for declaring caps on refinement stages (k >= 1 sharing data with
        stage k - 1), replaces the loose Q14 Sv_k bound in cap_markov with the tighter rigorous arb bound
        from twins_survivor.certify_survivor_bounds_arb (min of Q14, SVD-monotone pair bounds, and Ky Fan chains).
      - "q14": legacy Q14 Sv_k bound for every cap_markov term.
    """
    fl = _flint()
    arb = fl.arb
    stages = model.stages
    q = []
    for st in stages:
        if st.q_override is not None:
            q.append(st.q_override)
        else:
            q.append(chi2_tail_upper(st.x, st.dof, st.fp16_rel_err))
    terms = []
    last = stages[-1]
    pst = plan["stages"]
    wnd = pst[-1].get("wander", {})
    dm, dp = (wnd.get("delta") or [0, 0])
    J, Jc = wnd.get("J", 0), wnd.get("J_cells", 0)
    tail_K = (arb_chi2_sf(x_eff(last.x, last.dof, last.fp16_rel_err), last.dof)
              if last.q_override is None else arb(last.q_override))
    if dm or dp or J:
        N = int(pst[-1]["N"])
        t0, tj = maxplus_track_counts(N, dm, dp, J, Jc)
        tracks = arb(t0)
        v = arb(last.K) * tracks * tail_K
        terms.append({"kind": "delta_tracks", "stage": last.k, "K": dec_up(last.K), "q": dec_up(tail_K),
                      "tracks": str(t0), "value": enclosure(v),
                      "lemma": f"delta-track union bound: union over K x ({dm}+{dp}+1)^(N-1) admissible tracks"})
        if J and tj > 0:
            jt = arb(tj)
            vj = arb(last.K) * jt * tail_K
            terms.append({"kind": "jump_union", "stage": last.k, "K": dec_up(last.K), "q": dec_up(tail_K),
                          "tracks": str(tj), "value": enclosure(vj),
                          "lemma": f"WANDER J = {J}: disjoint jump tracks (N - 1) x w_extra x ({dm}+{dp}+1)^(N-2)"})
    else:
        fu = arb(last.K) * tail_K
        best = ({"kind": "final_union", "stage": last.k, "K": dec_up(last.K), "q": dec_up(arb_hi(tail_K)),
                 "value": enclosure(fu), "lemma": "Q14.size_every_shift (final-bank union)"}, fu, None)
        rule = model.final_rule
        if rule.get("rule") == "theoremF" and getattr(stages[int(rule["stage"])], "stat", "2f") == "2f":
            k = int(rule["stage"])
            sk = stages[k]
            M = sk.dof // 4
            tf, p_pair, use_full = theoremF_parts(sk.K, rule["desc"], M, sk.x, last.x,
                                                  fp16_s=sk.fp16_rel_err, fp16_t=last.fp16_rel_err)
            if arb_hi(tf) < arb_hi(fu):
                tf_meta = {"stage": k, "K": dec_up(sk.K), "desc": dec_up(rule["desc"]),
                           "p_pair": dec_up(arb_hi(p_pair)), "use_full": bool(use_full)}
                best = ({"kind": "theoremF_pairs", "stage": k, "K": dec_up(sk.K), "theoremF": tf_meta,
                         "q": dec_up(arb_hi(arb_chi2_sf(x_eff(sk.x, sk.dof, sk.fp16_rel_err), sk.dof))),
                         "value": enclosure(tf),
                         "lemma": f"R11 Theorem F (Lemma F0), ancestor stage {k}, descendants C = {rule['desc']:.6g}"},
                        tf, tf_meta)
        terms.append(best[0])
        size_terms.last_theoremF = best[2]
    if dm or dp or J:
        size_terms.last_theoremF = None
    size_terms.last_corr_bounds = None
    if Sv is not None:
        corr_bounds = None
        # lmax2 statistic: the correlated pair laws are chi2 laws of 2F sums; with an lmax2 stage use the Q14 recursion
        if (surv_bound == "correlated" and len(plan.get("stages", [])) == len(stages)
                and not any(getattr(st, "stat", "2f") == "lmax2" for st in stages)):
            from . import twins_survivor as _tsurv
            need_corr = any(
                st.k >= 1
                and (st.select.get("cap", {}).get("per_tile") or st.select.get("cap", {}).get("per_cluster"))
                and st.select.get("cap", {}).get("overflow") == "declare"
                and _tsurv.stage_is_refinement(plan, st.k)
                for st in stages
            )
            if need_corr:
                K_fulls = [st.K for st in stages]
                m_maxs = [1.0] + [stages[i - 1].m for i in range(1, len(stages))]
                x_effs = [x_eff(st.x, st.dof, st.fp16_rel_err) for st in stages]
                dofs = [st.dof for st in stages]
                q_arbs = [
                    (arb(st.q_override) if st.q_override is not None else arb_chi2_sf(x_effs[i], st.dof))
                    for i, st in enumerate(stages)
                ]
                corr_bounds = _tsurv.certify_survivor_bounds_arb(plan, K_fulls, m_maxs, x_effs, dofs, q_arbs=q_arbs)
                size_terms.last_corr_bounds = corr_bounds
        for st, sv in zip(stages, Sv):
            cap = st.select.get("cap", {})
            per = cap.get("per_tile") or cap.get("per_cluster")
            if per and cap.get("overflow") == "declare":
                if corr_bounds is not None and st.k >= 1 and _tsurv.stage_is_refinement(plan, st.k):
                    cb = corr_bounds[st.k]
                    if cb["Sv_hi"] < sv:
                        sv_arb = cb["Sv_arb"]
                        v = sv_arb / per
                        terms.append({"kind": "cap_markov", "stage": st.k, "E_surv": dec_up(sv_arb), "cap": int(per),
                                      "value": enclosure(v),
                                      "lemma": f"Markov: P(#surv_k >= cap) <= E#surv_k / cap; E#surv_k via {cb['lemma']}"})
                        continue
                v = arb(sv) / per
                terms.append({"kind": "cap_markov", "stage": st.k, "E_surv": dec_up(sv), "cap": int(per),
                              "value": enclosure(v), "lemma": "Markov: P(#surv_k >= cap) <= E#surv_k / cap"})
    return terms, q


# ---------------------------------------------------------------------------------------------- cost
def model_cost(model, table, tails, key="b"):
    tot, per, E, Sv = model.counted_units(tails)
    c = _prices.cost(tot, table, key)
    per_b = [_prices.cost(p, table, key)["incl"] for p in per]
    fixed = _prices.cost({"units": model.fixed_units,
                          "fft_calls": {str(k): v for k, v in model.fixed_fft.items()}}, table, key)
    return {"total": c, "per_stage_units": per, "per_stage_b": per_b, "fixed": fixed, "E": E, "Sv": Sv,
            "counted": tot}


# ---------------------------------------------------------------------------------------------- the certifier
def layout_sha256(plan, data_layout=None):
    if isinstance(data_layout, str) and len(data_layout) == 64:
        return data_layout
    if isinstance(data_layout, dict):
        return hashlib.sha256(_plan.canonical_bytes(data_layout)).hexdigest()
    if plan["data"].get("layout_sha256"):
        return plan["data"]["layout_sha256"]
    return hashlib.sha256(_plan.canonical_bytes(plan["data"])).hexdigest()


def certify(plan, data_layout=None, alpha=0.01, p_det=0.9, price_set="paper-M2", price_table=None, n_c=400,
            model=None, validate_plan=True, surv_bound="correlated"):
    """Certify a plan before the run (arb). Returns a vernier-cert/1 document (validated).

    price_table: a vernier-prices/1 table (dict); if None it is loaded from the package data by name.
    surv_bound: 'correlated' (default, arb bound for refinement-stage cap terms) or 'q14'."""
    t0 = time.time()
    if validate_plan:
        _plan.validate(plan)
    reasons = _plan.uncertifiable_reasons(plan)
    if reasons:
        raise SchemaError("plan is not certifiable", reasons)
    if any(sp.get("term_weight") for sp in plan.get("spectra", [])):
        # Weighted plans: the twin ladder has no weighted stage law; weighted plans are certified only by the atlas route with
        # the gap-aware weighted certificate (planner_adapters._build_certificate, vernier.weighted_gapcert)
        raise NotImplementedError("weighted plan: no twin certificate (use the atlas route: weighted_gapcert)")
    model = model or _tw.ladder_model(plan, data_layout)
    if price_table is None:
        price_table = _load_price_table(price_set)
    # tails and the expected counts (Q14 recursion), then size
    q_float = [st.q_override if st.q_override is not None else chi2_tail_upper(st.x, st.dof, st.fp16_rel_err)
               for st in model.stages]
    # Certificates use rigorous survivor counts only: the 1-step correlated
    # SVD prediction (surv_rule "correlated") is a price model, not an upper bound; a model built from an unvalidated
    # plan could carry it, so it is mapped to the rigorous arb bound ("correlated_bound").
    _rule = model.surv_rule if model.surv_rule in ("min", "tail", "correlated_bound") else "correlated_bound"
    E, Sv = model.expected_counts(q_float, surv_rule=_rule)
    terms, q = size_terms(model, plan, alpha, E, Sv, surv_bound=surv_bound)
    total_hi = sum(Decimal(t["value"]["hi"]) for t in terms)
    total_lo = sum(Decimal(t["value"]["lo"]) for t in terms)
    if total_hi > Decimal(repr(alpha)):
        raise ValueError(f"size bound {total_hi} exceeds alpha {alpha}")
    # power
    D_float = model.depth(p_det, n_c)
    D_P, P_lo, mi = certify_depth(model, p_det, n_c, D_float=D_float)
    D_raw = certify_depth.last_raw
    miss = []
    for st, m in zip(model.stages, mi):
        avg = np.mean(m, axis=1)
        law_s = f"ncx2({getattr(st, 'dof_power', st.dof)}, {model.snr_rate} L g(c) r / D^2), L = {st.L:.10g} s"
        if getattr(st, "am_psi", None) is not None:
            law_s += (f"; psi-cell mixture: miss averaged over {st.am_psi.N} psi cells with lambda x rho_ij / s"
                      f" (am_capture.PsiCells, s = {st.am_psi.scale:.6f})")
        if getattr(st, "stat", "2f") == "lmax2":
            law_s += (f"; lmax2 projection bound lambda_max(W) >= u^H W u, L = kappa L_stage, kappa = {st.kappa:.6f};"
                      f" null tail S_{st.dof // 4} (complex Wishart CW_2, lmax_law.py)")
        miss.append({"k": st.k, "law": law_s,
                     "offset_law": st.law.offset_law, "capture_lemma": st.law.lemma,
                     "beta_at_D_P": {"lo": "0", "hi": dec_up(float(np.max(avg)))}})
    # cost
    mc = model_cost(model, price_table, q)
    if mc["total"]["missing"]:
        raise ValueError(f"unpriced units in {price_table['name']}: {mc['total']['missing']}")
    incl = mc["total"]["incl"] * (1 + 1e-12)
    excl = mc["total"]["excl"] * (1 + 1e-12)
    pass_b = price_table["units"].get("pass_sample", {}).get("b", 0.0)
    per_stage = []
    for st, u, b in zip(model.stages, mc["per_stage_units"], mc["per_stage_b"]):
        units = {k: dec_up(v) for k, v in u["units"].items()}
        for cls, v in u["fft_calls"].items():
            units[f"fft[{_prices.fft_class_size(int(cls))}]"] = dec_up(v)
        per_stage.append({"k": st.k, "units": units, "b": dec_up(b * (1 + 1e-12))})
    rates = []
    for st in model.stages:
        ra = _prices.cost({"units": st.units_eval, "fft_calls": {str(k): v for k, v in st.fft_eval.items()}},
                          price_table)["incl"]
        rb = _prices.cost({"units": st.units_surv, "fft_calls": {str(k): v for k, v in st.fft_surv.items()}},
                          price_table)["incl"]
        rates.append({"a": dec_up(ra), "b": dec_up(rb)})
    cert = {
        "schema": "vernier-cert/1",
        "meta": {"certifier": "vernier.cert.certify", "seconds": round(time.time() - t0, 3),
                 "sources": model.sources, "D_float": D_float, "D_cert_raw": D_raw,
                 "fixed_b": dec_up(mc["fixed"]["incl"]), "E": [dec_up(e) for e in mc["E"]],
                 "Sv": [dec_up(s) for s in mc["Sv"]], "per_stage_rates": rates, "surv_rule": model.surv_rule},
        "plan_sha256": _plan.sha256(plan),
        "data_layout_sha256": layout_sha256(plan, data_layout),
        "created_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "software": {"version": SOFTWARE_VERSION, "abi": ABI},
        "model": {"noise": "gaussian_stationary_known_floors", "timing": "exact_timing_tables",
                  "population": {"cos_iota": "uniform[-1,1]", "psi": "uniform", "phi0": "uniform"},
                  "guarantee": "per_source" if model.population == "per_source" else "location_averaged",
                  # PASS-1: resampler power-loss bound, already applied to the snr_rate of the miss laws
                  "resampler": plan.get("prep", {}).get("resampler", {}).get("kind", "sinc_ref"),
                  "pass_mismatch": float(getattr(model, "pass_mismatch", 0.0)),
                  # retained-power law of the lattice laws (absent = linear/1, the law of certificates written before cos2/1)
                  **({} if _retained.of_model(model) == _retained.LINEAR
                     else {"retained_power_law": _retained.of_model(model)})},
        "alpha": alpha,
        "p_det": p_det,
        "size": {"terms": terms, "total": {"lo": _fmt(total_lo), "hi": _fmt(total_hi)}},
        "power": {"D_P": D_P, "P_det_lower": dec_down(P_lo), "miss": miss,
                  "c_average": {"rule": "left_riemann", "n": n_c}},
        "cost": {"price_set": price_table["name"], "E0_b_incl": dec_up(incl), "E0_b_excl": dec_up(excl),
                 "pass_b_per_sample": pass_b, "per_stage": per_stage,
                 # Q14 objects a, b, E, Sv, c0 promoted from meta (meta keeps copies for compatibility)
                 "per_stage_rates": rates, "E": [dec_up(e) for e in mc["E"]], "Sv": [dec_up(s) for s in mc["Sv"]],
                 "fixed_b": dec_up(mc["fixed"]["incl"])},
        "q14": {"bank": [dec_up(st.K) for st in model.stages],
                "child": [dec_up(st.m) for st in model.stages[:-1]],
                "tails": [dec_up(arb_chi2_sf(x_eff(st.x, st.dof, st.fp16_rel_err), st.dof))
                          if st.q_override is None else dec_up(st.q_override)
                          for st in model.stages],
                "thresholds": [st.x for st in model.stages],
                "misses": [st.law.lemma for st in model.stages],
                "prices": [price_table["name"]],
                "lineage": [st.lineage for st in model.stages]},
        "numerics": {"engine": "arb (python-flint %s)" % _flint().__version__, "prec_bits": PREC_BITS},
        "lean": None,
    }
    sb = []
    for st, qk, sv in zip(model.stages, q, mc["Sv"]):
        e = {"stage": st.k, "E0_surv_box": dec_up(sv)}
        if st.K_tile is not None:
            e["K_tile"] = dec_up(st.K_tile)
            e["E0_surv_tile"] = dec_up(min(st.K_tile * qk, sv))
        sb.append(e)
    cert["survivor_bounds"] = sb
    if any(st.fp16_rel_err > 0.0 for st in model.stages):
        fp16_rec = {
            "centre": _tw.FP16_CENTRE,
            "clamp_max": _tw.FP16_CLAMP_MAX,
            "stage_rel_err": [st.fp16_rel_err for st in model.stages],
            "bound": "|stat_fp16 - stat_fp32| <= eps_k * (stat_fp32 + dof)",
        }
        cert["model"]["fp16_storage"] = fp16_rec
        cert["meta"]["fp16_storage"] = fp16_rec
    if getattr(model, "antenna_ab", None):
        # Retained non-centrality fraction of the dominant-response (2-dof) stages, applied to L_k
        cert["meta"]["antenna_ab"] = model.antenna_ab
    if getattr(model, "am_capture", None):
        # Certified antenna-pattern (AM) capture fraction of the per-detector power stages, applied to L_k
        cert["meta"]["am_capture"] = model.am_capture
    if getattr(model, "blocktab", None):
        # Certified capture fraction of the block-table stages (cell offset + reference drift), applied to L_k
        cert["meta"]["blocktab"] = model.blocktab
    if getattr(model, "antenna_f", None):
        # Certified window factor of the antenna 'f' (4-dof F-statistic sc_a) stages, applied to L_k
        cert["meta"]["antenna_f"] = model.antenna_f
    if getattr(size_terms, "last_theoremF", None) is not None:
        cert["meta"]["theoremF"] = size_terms.last_theoremF
    if model.pass_samples_convention:
        cert["cost"]["tiling_overhead"] = 1.0
    return validate(cert)


def _load_price_table(name):
    from importlib import resources
    try:
        p = resources.files("vernier") / "data" / "prices" / f"{name}.json"
        return _prices.check_table(json.loads(p.read_text()))
    except (FileNotFoundError, ModuleNotFoundError) as e:
        raise FileNotFoundError(f"built-in price table {name!r} not found; pass price_table=") from e


# ---------------------------------------------------------------------------------------------- validation
def sha256_file_bytes(cert):
    """Hash of a certificate document (the run report's cert_sha256): canonical JSON as for plans."""
    return hashlib.sha256(_plan.canonical_bytes(cert)).hexdigest()


def _enc(e):
    return Decimal(e["lo"]), Decimal(e["hi"])


def check_semantics(cert):
    err = []
    lo, hi = _enc(cert["size"]["total"])
    if lo > hi:
        err.append("size/total: lo > hi")
    if hi > Decimal(repr(cert["alpha"])):
        err.append(f"size/total: upper bound {hi} exceeds alpha {cert['alpha']}")
    s = Decimal(0)
    for i, t in enumerate(cert["size"]["terms"]):
        tlo, thi = _enc(t["value"])
        if tlo > thi:
            err.append(f"size/terms/{i}: lo > hi")
        s += thi
    if s > hi:
        err.append(f"size/total: hi {hi} is below the sum of the term upper bounds {s}")
    if Decimal(cert["power"]["P_det_lower"]) < Decimal(repr(cert["p_det"])):
        err.append("power: P_det_lower < p_det")
    q = cert["q14"]
    n = len(q["bank"])
    for key, want in (("tails", n), ("thresholds", n), ("lineage", n), ("child", max(n - 1, 0))):
        if len(q[key]) != want:
            err.append(f"q14/{key}: length {len(q[key])}, expected {want}")
    if Decimal(cert["cost"]["E0_b_excl"]) > Decimal(cert["cost"]["E0_b_incl"]):
        err.append("cost: E0_b_excl > E0_b_incl")
    return err


def validate(cert):
    errs = schema_errors(cert, "vernier-cert/1")
    if errs:
        raise SchemaError("certificate (schema)", errs)
    errs = check_semantics(cert)
    if errs:
        raise SchemaError("certificate (semantics)", errs)
    return cert


def check_against_plan(cert, plan):
    """Certificate <-> plan consistency (run conformance item 1 and 6 on the Python side)."""
    err = []
    if cert["plan_sha256"] != _plan.sha256(plan):
        err.append("plan_sha256 differs from the plan's hash")
    K = len(plan["stages"])
    if len(cert["q14"]["bank"]) != K:
        err.append(f"q14/bank has {len(cert['q14']['bank'])} stages, plan has {K}")
    for st, x in zip(plan["stages"], cert["q14"]["thresholds"]):
        if float(st["select"]["x"]) != float(x):
            err.append(f"stage {st['k']}: plan threshold {st['select']['x']} != certified {x}")
    for st, m in zip(plan["stages"][1:], cert["q14"]["child"]):
        if "m_max" in st["bank"] and st["bank"]["m_max"] > Decimal(m):
            err.append(f"stage {st['k']}: plan m_max {st['bank']['m_max']} exceeds certified m = {m}")
    if _plan.uncertifiable_reasons(plan):
        err.append("plan is not certifiable: " + "; ".join(_plan.uncertifiable_reasons(plan)))
    return err


def load(path):
    with open(path) as f:
        return json.load(f)
