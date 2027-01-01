# SPDX-License-Identifier: GPL-3.0-or-later
"""Shift-averaged nearest-bin law: sound stage law for providers with a per-segment random
sub-bin shift (`subbin_shift: per_segment`).

Setting. A combiner reads segment s of a provider at the nearest bin of the grid (k + u_s) df, df = 1 / (P T_seg),
u_s = vn_rng_u01(rng, s) i.i.d. U[0, 1) (spectra.c; the rec / INCOH kernels round nu / df - u_s). For EVERY template
frequency the residual eps_s (in bins) is then i.i.d. U[-1/2, 1/2) over the segments (Lean `GwReach.law_subbin`). The
bins are referenced to the segment midpoint (fft_seg / fstat_seg multiply bin k by exp(-2 pi i (k + u) df (t_start -
t_mid))), so eps_s leaves the centred linear phase 2 pi eps_s (t - t_mid) / (P T) on segment s, of mean square
(a |eps_s|)^2 with a = 2 pi / (P sqrt 12). With the fd- and fdd-column residual terms of C-4 (R5 Lemma S2:
quadratic c = pi y / (2 sqrt 180) in quadrature, cubic b = pi z / (6 sqrt 448) added to the linear term) the segment's
mean-square phase error is at most

    Z(eps_s) = (a |eps_s| + b)^2 + c^2,        Z <= (a/2 + b)^2 + c^2 = sigma_e(P, y, z)^2   (the C-4 worst case).

The stage's averaged mismatch is <= (sqrt(mu t) + sqrt(Q))^2 with Q = (1/M) sum_s Z(eps_s) over the M provider segments
the stage combines (Minkowski; Lean `mismatch_split`), so the stage's miss probability is a nondecreasing function
g(Q) in [0, 1] (cos^2 law, ncx2 CDF decreasing in lambda). Averaged over the shift (the certificate's population, as for
the lattice shift):

    E_u g(Q) <= g(q_0) + sum_j (g(q_{j+1}) - g(q_j)) tau_j = sum_j p_j g(q_j),    p_j = tau_{j-1} - tau_j

(layer cake; Lean `layer_cake_mixture`), for levels q_0 < ... < q_J with q_J >= sigma_e^2 (tau_J = 0, tau_{-1} = 1) and
tail bounds tau_j >= P(Q > q_j). The tails come from Chernoff on the product law (Lean `chernoff_pi`):

    P(Q >= q) <= exp(-theta M q) * Mgf(theta)^M,   Mgf(theta) = E exp(theta Z) <= (1/K) sum_{i=1..K} exp(theta Z(i/(2K)))

(upper Riemann sum, Z nondecreasing in |eps|; Lean `mgf_upper_riemann`), evaluated in arb and rounded up. theta is
chosen in floats; any theta >= 0 gives a valid bound. The law therefore replaces the stage's single sigma_e by the
mixture {(sqrt(q_j), p_j)}; sigma_J = sigma_e keeps the worst case with the remaining mass.

Not covered (falls back to the worst case sigma_e): gap layouts (non-uniform segment weights), providers without the
shift, stages whose segment count is unknown. The executor's u_s are pseudo-random (philox4x32-10 counter RNG keyed on
the plan seed and the segment index), modelled as i.i.d. uniform exactly as the lattice shifts are; the 2^-53 grid of
vn_rng_u01 is covered by RNG_GRID_SLACK on the moment generating function. Only fstat_seg providers (SHIFT_KINDS) use
the law.
"""
import math
import os

import numpy as np

K_RIEMANN = 4096
# u_s = vn_rng_u01 takes values on the grid j 2^-53: the residual is uniform on 2^53 equally spaced points, whose average of
# a function nondecreasing in |eps| exceeds the continuous average (and the upper Riemann sum) by a factor <= 1 + 2K/2^53
RNG_GRID_SLACK = 1e-11
SHIFT_KINDS = ("fstat_seg",)     # providers whose bins are midpoint-referenced nearest-bin reads (module doc)
PREC_BITS = 128
_TAU_TARGETS = (0.9, 0.7, 0.5, 0.3, 0.15, 0.06, 0.02, 5e-3, 1e-3, 1e-4, 1e-6, 1e-9)   # 12 levels (22: +0.04 in D)
LAW_TAG = "subbin_avg/1"


def enabled():
    return os.environ.get("VERNIER_SUBBIN_LAW", "on") != "off"


def v2_enabled():
    """subbin_avg/2 (cross-term law) on top of /1; VERNIER_SUBBIN_LAW=v1 keeps /1 only."""
    return os.environ.get("VERNIER_SUBBIN_LAW", "on") not in ("off", "v1")


def v2_ly_enabled():
    """Lee-Yang / GHS tightening of subbin_avg/2 (Lean PruneTree.SubbinCrossLY): certjoint part 'ly'
    (vernier.certjoint, VERNIER_CERT_JOINT); VERNIER_SUBBIN_LAW=v2_cosh / v2_ly force the older cosh(x) <= exp(x^2/2),
    eps^2 <= 1/4 bound / the LY bound."""
    v = os.environ.get("VERNIER_SUBBIN_LAW", "on")
    if v in ("off", "v1", "v2_cosh"):
        return False
    if v == "v2_ly":
        return True
    from . import certjoint as _cj
    return _cj.enabled("ly")


def zparams(P, y, z):
    """(a, b, c) of Z(eps) = (a |eps| + b)^2 + c^2 for provider P and C-4 residuals y, z (same terms as sigma_e)."""
    a = 2.0 * math.pi / (float(P) * math.sqrt(12.0))
    b = math.pi * float(z) / (6.0 * math.sqrt(448.0))
    c = math.pi * float(y) / (2.0 * math.sqrt(180.0))
    return a, b, c


def _zgrid(a, b, c, K=K_RIEMANN):
    r = (np.arange(1, K + 1, dtype=float)) / (2.0 * K)
    return (a * r + b) ** 2 + c ** 2


def _log_tau_float(q, M, zg, theta):
    m = np.max(theta * zg)
    lmgf = m + math.log(float(np.mean(np.exp(theta * zg - m))))
    return M * (lmgf - theta * q)


def _theta_opt(q, M, zg):
    """Float minimiser of the Chernoff exponent over theta >= 0 (golden section on log theta)."""
    zmax = float(zg[-1])
    if q >= zmax:
        return 0.0, -math.inf
    lo, hi = math.log(1e-6), math.log(1e6 / max(zmax, 1e-300))
    f = lambda lt: _log_tau_float(q, M, zg, math.exp(lt))
    gr = (math.sqrt(5.0) - 1.0) / 2.0
    x1, x2 = hi - gr * (hi - lo), lo + gr * (hi - lo)
    f1, f2 = f(x1), f(x2)
    for _ in range(60):
        if f1 < f2:
            hi, x2, f2 = x2, x1, f1
            x1 = hi - gr * (hi - lo)
            f1 = f(x1)
        else:
            lo, x1, f1 = x1, x2, f2
            x2 = lo + gr * (hi - lo)
            f2 = f(x2)
    lt = 0.5 * (lo + hi)
    v = f(lt)
    if v >= 0.0:
        return 0.0, 0.0
    return math.exp(lt), v


def tau_rigorous(q, M, a, b, c, theta, K=K_RIEMANN):
    """Rigorous upper bound (arb, rounded up) of min(1, exp(-theta M q) [(1/K) sum_i exp(theta Z(i/(2K)))]^M), which
    bounds P(Q >= q) for Q = (1/M) sum_s Z(eps_s), eps_s i.i.d. U[-1/2, 1/2)."""
    if theta <= 0.0:
        return 1.0
    from flint import arb, ctx
    old = ctx.prec
    ctx.prec = PREC_BITS
    try:
        A, B, C, TH = arb(a), arb(b), arb(c), arb(theta)
        s = arb(0)
        for i in range(1, K + 1):
            r = arb(i) / (2 * K)
            s += (TH * ((A * r + B) ** 2 + C * C)).exp()
        mgf = s / K * arb(1 + RNG_GRID_SLACK)              # u_s on the 2^-53 grid of vn_rng_u01 (see module doc)
        lt = M * (mgf.log() - TH * arb(q))
        e = lt.exp()
        hi = math.nextafter(float(e.mid() + e.rad()), math.inf)
    finally:
        ctx.prec = old
    return min(1.0, hi)


_MIX = {}


def mixture(P, y, z, M, targets=_TAU_TARGETS):
    """Sound mixture [(sigma_j, p_j)] for a stage combining M segments of a provider with the per-segment shift.

    sum_j p_j = 1, sigma_J = sigma_e(P, y, z) (worst case). E_u g(Q) <= sum_j p_j g(sigma_j^2) for every nondecreasing
    g with values in [0, 1]. Levels are chosen at float tail targets; the tails are re-evaluated rigorously."""
    from .plan_law import sigma_e
    M = int(M)
    key = (float(P), float(y), float(z), M, tuple(targets))
    hit = _MIX.get(key)
    if hit is not None:
        return list(hit)
    a, b, c = zparams(P, y, z)
    sig_max = sigma_e(float(P), float(y), float(z))
    qmax = sig_max * sig_max
    if M < 1:
        return [(sig_max, 1.0)]
    zg = _zgrid(a, b, c, 512)            # float search grid (levels, theta); tails re-evaluated in arb at K_RIEMANN
    mean = a * a / 12.0 + a * b / 2.0 + b * b + c * c
    levels = []
    for tg in targets:
        lt = math.log(tg)
        lo, hi = mean, qmax
        if _theta_opt(hi, M, zg)[1] > lt:
            continue
        for _ in range(42):
            mid = 0.5 * (lo + hi)
            if _theta_opt(mid, M, zg)[1] > lt:
                lo = mid
            else:
                hi = mid
        if hi < qmax * (1.0 - 1e-9):
            levels.append(hi)
    out, prev_tau = [], 1.0
    for qv in sorted(set(levels)):
        sig = math.nextafter(math.sqrt(qv), math.inf)
        q_eval = qv * (1.0 - 1e-12)                      # tail at a slightly lower level: P(Q > sig^2) <= P(Q >= q_eval)
        th, _ = _theta_opt(q_eval, M, zg)
        tau = min(prev_tau, tau_rigorous(q_eval, M, a, b, c, th))
        p = prev_tau - tau
        if p > 0.0:
            out.append((sig, p))
        prev_tau = tau
    out.append((sig_max, prev_tau))
    # renormalise exactly to 1 against float drift: put any deficit on the worst level (conservative)
    tot = sum(p for _, p in out)
    if tot < 1.0:
        out[-1] = (out[-1][0], out[-1][1] + (1.0 - tot))
    if len(_MIX) > 4096:
        _MIX.clear()
    _MIX[key] = tuple(out)
    return list(out)


def stage_segments(stage):
    """Number of provider segments a stage combines: N for INCOH-type combiners, N * G for COH_SEGCOMB."""
    comb = stage.get("combine") or {}
    N = int(stage["N"])
    if comb.get("kind") == "COH_SEGCOMB":
        return N * int(comb.get("G", 1))
    return N


# ------------------------------------------------------------------------------------------------------------------
# subbin_avg/2: the lattice-bin cross term averages out.
#
# Segment s: X_s = A_s + a eps_s l_s + R_s with A_s the lattice phase error (centred), l_s the unit-RMS centred linear
# phase, R_s the column residuals (quadratic, RMS <= c, even; cubic, RMS <= b, odd: ||R_s||^2 <= b^2 + c^2). Minkowski
# on (A + a eps l) and R over the M segments:  m <= (sqrt(||A + a eps l||^2) + r)^2, r = sqrt(b^2 + c^2), and
#     ||A + a eps l||^2 = ||A||^2 + Y,   Y = (1/M) sum_s (a^2 eps_s^2 + 2 a alpha_s eps_s),  alpha_s = <A_s, l_s>,
# with ||A||^2 <= mu t and sum_s alpha_s^2 <= M mu t. eps symmetric: E exp(th (a^2 eps^2 + 2 a alpha eps)) =
# E[exp(th a^2 eps^2) cosh(2 th a alpha eps)] <= M_eps(th a^2) exp(th^2 a^2 alpha^2 / 2) (cosh x <= exp(x^2/2),
# eps^2 <= 1/4), hence (Chernoff)  P(Y >= y) <= exp(M [log M_eps(th a^2) - th y + th^2 a^2 mu t / 2]),
# M_eps(k) = E exp(k eps^2) = sqrt(pi / k) erfi(sqrt(k) / 2) (arb, rounded up). The law is t-dependent: per offset t
# the levels y_j(t) give m <= (sqrt(mu t + y_j) + r)^2 = (sqrt(mu t'_j) + r)^2 with t'_j = t + y_j / mu, i.e. the
# existing retained(mu, t', r); the last level is the C-4 worst case (sqrt(mu t) + sigma_e)^2 with the remaining mass.
# The stage miss is the smaller of the subbin_avg/1 and /2 misses (both bound the same probability per source).
_Z_LEVELS = (0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.75, 4.5, 5.5, 7.0, 9.0)
_Z_LEVELS_LY = (0.0, 0.2, 0.4, 0.6, 0.8, 1.0, 1.25, 1.5, 1.75, 2.0, 2.3, 2.6, 3.0, 3.5, 4.0, 4.6, 5.3, 6.2, 7.2, 8.5, 10.0)
_GL_LY = None


def _gl_ly_nodes():
    global _GL_LY
    if _GL_LY is None:
        gx, gw = np.polynomial.legendre.leggauss(48)
        x = 0.25 * (gx + 1.0)
        w = 0.5 * gw
        xs = np.concatenate([-x, x])
        lws = np.log(np.concatenate([0.5 * w, 0.5 * w]))
        _GL_LY = (xs, lws)
    return _GL_LY


def _lmeps_float(k):
    from scipy.special import erfi
    k = np.asarray(k, dtype=float)
    out = np.zeros_like(k)
    small = k < 1e-8
    ks = np.where(small, 1.0, k)
    with np.errstate(over="ignore"):
        val = np.log(np.sqrt(np.pi / ks) * erfi(np.sqrt(ks) / 2.0))
    out = np.where(small, k / 12.0, val)
    return out


def _cross_theta(y, M, a, mut, n_grid=320):
    """Vectorised float minimiser over th >= 0 of M [lM_eps(th a^2) - th y + th^2 a^2 mu t / 2] on a log grid of th
    (any th >= 0 gives a valid bound; the grid only affects tightness). Returns (th, exponent); th = 0 where no grid th
    gives a negative exponent."""
    y = np.asarray(y, float)
    mut = np.broadcast_to(np.asarray(mut, float), y.shape)
    a2 = a * a
    ths = np.exp(np.linspace(math.log(1e-3 / a2), math.log(3e5 / a2), n_grid))
    lme = _lmeps_float(ths * a2)
    f = M * (lme[None, :] - ths[None, :] * y.reshape(-1, 1) + 0.5 * (ths * ths)[None, :] * a2 * mut.reshape(-1, 1))
    k = np.argmin(f, axis=1)
    v = f[np.arange(f.shape[0]), k].reshape(y.shape)
    th = ths[k].reshape(y.shape)
    return np.where(v < 0.0, th, 0.0), np.where(v < 0.0, v, 0.0)


def _lmgf_ly_grid(a, mut, n_grid=240):
    """Float log equal-split MGF log E[exp(th a^2 eps^2) cosh(2 th a sqrt(mut) eps)] on a log grid of th.
    Used only to pick near-optimal theta; any theta >= 0 is certified rigorously by _cross_tau_rigorous_ly."""
    mut = np.asarray(mut, float).reshape(-1)
    a2 = a * a
    ths = np.exp(np.linspace(math.log(1e-3 / a2), math.log(3e5 / a2), n_grid))
    xs, lws = _gl_ly_nodes()
    k_x2 = (ths[:, None] * a2) * (xs[None, :] ** 2) + lws[None, :]
    th_x = (2.0 * a) * (ths[:, None] * xs[None, :])
    beta = np.sqrt(np.maximum(mut, 0.0))
    out = np.empty((mut.size, ths.size), float)
    for i in range(mut.size):
        ex = k_x2 + beta[i] * th_x
        m = np.max(ex, axis=1)
        out[i] = m + np.log(np.sum(np.exp(ex - m[:, None]), axis=1))
    return ths, out


def _cross_tau_rigorous(y, M, a, mut, th):
    """arb upper bound of min(1, exp(M [log M_eps(th a^2) - th y + th^2 a^2 mu t / 2])) (1 where th = 0)."""
    if th <= 0.0:
        return 1.0
    from flint import arb, ctx
    old = ctx.prec
    ctx.prec = PREC_BITS
    try:
        A2 = arb(a) * arb(a)
        TH = arb(th)
        k = TH * A2
        lme = ((arb.pi() / k).sqrt() * (k.sqrt() / 2).erfi() * arb(1 + RNG_GRID_SLACK)).log()
        e = (M * (lme - TH * arb(y) + TH * TH * A2 * arb(mut) / 2)).exp()
        hi = math.nextafter(float(e.mid() + e.rad()), math.inf)
    finally:
        ctx.prec = old
    return min(1.0, hi)


def _cross_tau_rigorous_ly(y, M, a, mut, th, K_fallback=256):
    """Rigorous arb upper bound of min(1, exp(M [log Mbar_LY - th y])) via the Lee-Yang / GHS equal-split bound
    (Lean PruneTree.SubbinCrossLY.chernoff_cross_uniform_ly), where
        Mbar_LY >= E[exp(th a^2 eps^2) cosh(2 th a sqrt(mut) eps)] + 2^-52 f(1/2)
    covers both the continuous integral (closed-form erfi with monotone upper-Riemann fallback on cancellation)
    and the 2^-53 discrete grid of vn_rng_u01."""
    if th <= 0.0 or a <= 0.0:
        return 1.0
    from flint import arb, ctx
    old = ctx.prec
    ctx.prec = PREC_BITS
    try:
        A = arb(a)
        A2 = A * A
        TH = arb(th)
        MUT = arb(max(float(mut), 0.0))
        BETA = MUT.sqrt()
        if mut <= 0.0:
            k = TH * A2
            I = (arb.pi() / k).sqrt() * (k.sqrt() / 2).erfi()
        else:
            s = TH.sqrt()
            p = s * (A / 2 + BETA)
            q = s * (A / 2 - BETA)
            I = (arb.pi().sqrt() * (-TH * MUT).exp() / (2 * A * s)) * (p.erfi() + q.erfi())
            if not (I > 0) or I.rad() > I.mid() * arb(1e-6):
                # Monotone upper Riemann sum on [0, 1/2] (Lean PruneTree.mgf_cross_ly_upper_riemann): zero cancellation
                acc = arb(0)
                for i in range(1, K_fallback + 1):
                    r = arb(i) / (2 * K_fallback)
                    acc += (TH * A2 * r * r).exp() * (2 * TH * A * BETA * r).cosh()
                I = acc / K_fallback
        # Discrete 2^-53 grid slack: for f(|x|) nondecreasing on [0, 1/2], grid avg <= integral + 2 * 2^-53 * f(1/2)
        f_half = (TH * A2 / 4).exp() * (TH * A * BETA).cosh()
        Mbar = I + f_half * (arb(2) ** (-52))
        e = (M * (Mbar.log() - TH * arb(y))).exp()
        hi = math.nextafter(float(e.mid() + e.rad()), math.inf)
    finally:
        ctx.prec = old
    if not math.isfinite(hi) or hi < 0.0:
        return 1.0
    return min(1.0, hi)


_TMIX = {}


def tmix(P, y, z, M, mu, t, ly=None, z_levels=None):
    """subbin_avg/2 mixture for a stage: list of (t_eff array, sigma, p array) over the offset grid t (the plan law's
    t from offset_law). Items: (t + y_j(t) / mu, r, p_j(t)) for the levels, then (t, sigma_e, tau_last(t)).

    ly=True (default when v2_ly_enabled()) uses the Lee-Yang / GHS equal-split cross-term MGF (Lean
    PruneTree.SubbinCrossLY); ly=False uses the older cosh(x) <= exp(x^2/2), eps^2 <= 1/4 bound."""
    from .plan_law import sigma_e
    t = np.asarray(t, dtype=float)
    M = int(M)
    use_ly = v2_ly_enabled() if ly is None else bool(ly)
    zlv = _Z_LEVELS if z_levels is None else tuple(z_levels)
    key = (float(P), float(y), float(z), M, float(mu), use_ly, zlv, t.tobytes())
    hit = _TMIX.get(key)
    if hit is not None:
        return hit
    a, b, c = zparams(P, y, z)
    r = math.sqrt(b * b + c * c)
    sig_max = sigma_e(float(P), float(y), float(z))
    mut = mu * t
    mean = a * a / 12.0
    sd = np.sqrt((a ** 4 / 180.0 + a * a * mut / 3.0) / max(M, 1))
    ycap = a * a / 4.0 + a * np.sqrt(mut)
    if use_ly:
        ths_grid, lmgf_grid = _lmgf_ly_grid(a, mut)
    items, prev = [], np.ones_like(t)
    for zj in zlv:
        yj = np.minimum(mean + zj * sd, ycap)
        q_eval = yj * (1.0 - 1e-12)
        if use_ly:
            f = M * (lmgf_grid - ths_grid[None, :] * q_eval[:, None])
            idx = np.argmin(f, axis=1)
            vmin = f[np.arange(f.shape[0]), idx]
            th = np.where(vmin < 0.0, ths_grid[idx], 0.0)
            tau = np.array([_cross_tau_rigorous_ly(float(q_eval[i]), M, a, float(mut[i]), float(th[i])) for i in range(t.size)])
        else:
            th, _ = _cross_theta(q_eval, M, a, mut)
            tau = np.array([_cross_tau_rigorous(float(q_eval[i]), M, a, float(mut[i]), float(th[i])) for i in range(t.size)])
        tau = np.minimum(prev, tau)
        p = prev - tau
        if mu > 0.0:
            teff = t + np.nextafter(yj, np.inf) / mu
        else:
            teff = None
        if teff is not None and np.any(p > 0.0):
            items.append((teff, r, p))
        prev = tau
    items.append((t, sig_max, prev))
    if len(_TMIX) > 512:
        _TMIX.clear()
    _TMIX[key] = items
    return items


# ------------------------------------------------------------------------------------------------------------------
# col_avg/1 & col_avg/2 (Lean PruneTree/ColShift.lean): per-segment random fd-column offset
# (`col_shift: per_segment`, n_col_fd >= 2, n_col_fdd == 1, fstat_seg).
#
# With no-clamping spacing dfd = W / (n_col_fd - 1) and per-segment offset v_s - 1/2 (v_s ~ U[0,1) from
# VN_RNG_COLUMN_SHIFT), every fd_s in [fd_min, fd_max] has nearest-column residual eta_s ~ U[-1/2, 1/2) independent
# across segments and independent of eps_s [Lean no_clamping_grid, no_clamping_residual_eq_cellRep].
# Because the linear mode l_s (odd) and quadratic mode q_s (even) are orthonormal (<l_s, q_s> = 0):
# - col_avg/1: Z(eps, eta) = (a |eps| + b)^2 + (2 c eta)^2; MGF factors [col_shift_v1_mgf_factor].
# - col_avg/2: X = A + a eps l + d eta q + R_cub (d = 2c, ||R_cub|| <= b); by Bessel alpha_s^2 + beta_s^2 <= ||A_s||^2
#   [bessel_two], m <= (sqrt(mu t + Y) + b)^2 with P(Y >= y) <= exp(M [log M_eps(th a^2) + log M_eps(th d^2) - th y
#   + th^2 max(a^2, d^2) mu t / 2]) [chernoff_cross_two_uniform, col_shift_averaged_miss_cross_top].
# When subbin_shift is off and only col_shift is on: r_rem = a/2 + b, Y = (1/M) sum (d^2 eta^2 + 2 d beta eta).
_COL_MIX = {}
_COL_TMIX = {}


def _arb_lmeps(k_arb):
    from flint import arb
    if float(k_arb.mid()) < 1e-12:
        return ((arb(1) + k_arb / 12 + k_arb * k_arb / 160 + (k_arb / 4).exp() * (k_arb ** 3) / 6)
                * arb(1 + RNG_GRID_SLACK)).log()
    return ((arb.pi() / k_arb).sqrt() * (k_arb.sqrt() / 2).erfi() * arb(1 + RNG_GRID_SLACK)).log()


def col_mixture(P, y, z, M, has_subbin=True, targets=_TAU_TARGETS):
    """Sound col_avg/1 mixture [(sigma_j, p_j)] for a provider with col_shift='per_segment' (y already includes the
    no-clamping factor n_col_fd / (n_col_fd - 1))."""
    from .plan_law import sigma_e
    M = int(M)
    key = (float(P), float(y), float(z), M, bool(has_subbin), tuple(targets))
    hit = _COL_MIX.get(key)
    if hit is not None:
        return list(hit)
    a, b, c = zparams(P, y, z)
    d = 2.0 * c
    sig_max = sigma_e(float(P), float(y), float(z))
    qmax = sig_max * sig_max
    if M < 1:
        return [(sig_max, 1.0)]
    r_grid = (np.arange(1, 513, dtype=float)) / (2.0 * 512)
    z_odd_g = (a * r_grid + b) ** 2 if has_subbin else np.array([(0.5 * a + b) ** 2])

    def _lmgf_float(th):
        if has_subbin:
            m = float(np.max(th * z_odd_g))
            lo = m + math.log(float(np.mean(np.exp(th * z_odd_g - m))))
        else:
            lo = th * ((0.5 * a + b) ** 2)
        return lo + float(_lmeps_float(th * d * d))

    def _opt_th(q):
        if q >= qmax:
            return 0.0, -math.inf
        lo_t, hi_t = math.log(1e-6), math.log(1e6 / max(qmax, 1e-300))
        f = lambda lt: M * (_lmgf_float(math.exp(lt)) - math.exp(lt) * q)
        gr = (math.sqrt(5.0) - 1.0) / 2.0
        x1, x2 = hi_t - gr * (hi_t - lo_t), lo_t + gr * (hi_t - lo_t)
        f1, f2 = f(x1), f(x2)
        for _ in range(55):
            if f1 < f2:
                hi_t, x2, f2 = x2, x1, f1
                x1 = hi_t - gr * (hi_t - lo_t)
                f1 = f(x1)
            else:
                lo_t, x1, f1 = x1, x2, f2
                x2 = lo_t + gr * (hi_t - lo_t)
                f2 = f(x2)
        lt = 0.5 * (lo_t + hi_t)
        v = f(lt)
        return (math.exp(lt), v) if v < 0.0 else (0.0, 0.0)

    mean = (a * a / 12.0 + a * b / 2.0 + b * b if has_subbin else (0.5 * a + b) ** 2) + c * c / 3.0
    levels = []
    for tg in targets:
        lt = math.log(tg)
        lo, hi = mean, qmax
        if _opt_th(hi)[1] > lt:
            continue
        for _ in range(42):
            mid = 0.5 * (lo + hi)
            if _opt_th(mid)[1] > lt:
                lo = mid
            else:
                hi = mid
        if hi < qmax * (1.0 - 1e-9):
            levels.append(hi)
    from flint import arb, ctx
    out, prev_tau = [], 1.0
    for qv in sorted(set(levels)):
        sig = math.nextafter(math.sqrt(qv), math.inf)
        q_eval = qv * (1.0 - 1e-12)
        th, _ = _opt_th(q_eval)
        if th <= 0.0:
            tau = 1.0
        else:
            old = ctx.prec
            ctx.prec = PREC_BITS
            try:
                TH = arb(th)
                if has_subbin:
                    A, B = arb(a), arb(b)
                    s = arb(0)
                    for i in range(1, K_RIEMANN + 1):
                        r = arb(i) / (2 * K_RIEMANN)
                        s += (TH * ((A * r + B) ** 2)).exp()
                    lo_arb = (s / K_RIEMANN * arb(1 + RNG_GRID_SLACK)).log()
                else:
                    lo_arb = TH * ((arb(a) / 2 + arb(b)) ** 2)
                le_arb = _arb_lmeps(TH * arb(d) * arb(d))
                e = (M * (lo_arb + le_arb - TH * arb(q_eval))).exp()
                tau = min(1.0, math.nextafter(float(e.mid() + e.rad()), math.inf))
            finally:
                ctx.prec = old
        tau = min(prev_tau, tau)
        p = prev_tau - tau
        if p > 0.0:
            out.append((sig, p))
        prev_tau = tau
    out.append((sig_max, prev_tau))
    tot = sum(p for _, p in out)
    if tot < 1.0:
        out[-1] = (out[-1][0], out[-1][1] + (1.0 - tot))
    if len(_COL_MIX) > 4096:
        _COL_MIX.clear()
    _COL_MIX[key] = tuple(out)
    return list(out)


def _col_cross_theta(y, M, a, d, mut, has_subbin=True, n_grid=320):
    y = np.asarray(y, float)
    mut = np.broadcast_to(np.asarray(mut, float), y.shape)
    if has_subbin:
        a2, d2 = a * a, d * d
        w2 = max(a2, d2)
        scale = max(a2, d2, 1e-30)
        ths = np.exp(np.linspace(math.log(1e-3 / scale), math.log(3e5 / scale), n_grid))
        lme = _lmeps_float(ths * a2) + _lmeps_float(ths * d2)
    else:
        d2 = d * d
        w2 = d2
        scale = max(d2, 1e-30)
        ths = np.exp(np.linspace(math.log(1e-3 / scale), math.log(3e5 / scale), n_grid))
        lme = _lmeps_float(ths * d2)
    f = M * (lme[None, :] - ths[None, :] * y.reshape(-1, 1) + 0.5 * (ths * ths)[None, :] * w2 * mut.reshape(-1, 1))
    k = np.argmin(f, axis=1)
    v = f[np.arange(f.shape[0]), k].reshape(y.shape)
    th = ths[k].reshape(y.shape)
    return np.where(v < 0.0, th, 0.0), np.where(v < 0.0, v, 0.0)


def _col_cross_tau_rigorous(y, M, a, d, mut, th, has_subbin=True):
    if th <= 0.0:
        return 1.0
    from flint import arb, ctx
    old = ctx.prec
    ctx.prec = PREC_BITS
    try:
        TH = arb(th)
        D2 = arb(d) * arb(d)
        if has_subbin:
            A2 = arb(a) * arb(a)
            W2 = A2 if a >= d else D2
            lme = _arb_lmeps(TH * A2) + _arb_lmeps(TH * D2)
        else:
            W2 = D2
            lme = _arb_lmeps(TH * D2)
        e = (M * (lme - TH * arb(y) + TH * TH * W2 * arb(mut) / 2)).exp()
        hi = math.nextafter(float(e.mid() + e.rad()), math.inf)
    finally:
        ctx.prec = old
    return min(1.0, hi)


def col_tmix(P, y, z, M, mu, t, has_subbin=True):
    """Sound col_avg/2 t-dependent mixture (Lean PruneTree/ColShift.lean)."""
    from .plan_law import sigma_e
    t = np.asarray(t, dtype=float)
    M = int(M)
    key = (float(P), float(y), float(z), M, float(mu), bool(has_subbin), t.tobytes())
    hit = _COL_TMIX.get(key)
    if hit is not None:
        return hit
    a, b, c = zparams(P, y, z)
    d = 2.0 * c
    sig_max = sigma_e(float(P), float(y), float(z))
    r_rem = b if has_subbin else (0.5 * a + b)
    mut = mu * t
    if has_subbin:
        mean = (a * a + d * d) / 12.0
        w2 = max(a * a, d * d)
        sd = np.sqrt(((a ** 4 + d ** 4) / 180.0 + w2 * mut / 3.0) / max(M, 1))
        ycap = (a * a + d * d) / 4.0 + math.sqrt(a * a + d * d) * np.sqrt(mut)
    else:
        mean = d * d / 12.0
        sd = np.sqrt((d ** 4 / 180.0 + d * d * mut / 3.0) / max(M, 1))
        ycap = d * d / 4.0 + d * np.sqrt(mut)
    items, prev = [], np.ones_like(t)
    for zj in _Z_LEVELS:
        yj = np.minimum(mean + zj * sd, ycap)
        q_eval = yj * (1.0 - 1e-12)
        th, _ = _col_cross_theta(q_eval, M, a, d, mut, has_subbin=has_subbin)
        tau = np.array([_col_cross_tau_rigorous(float(q_eval[i]), M, a, d, float(mut[i]), float(th[i]),
                                                has_subbin=has_subbin) for i in range(t.size)])
        tau = np.minimum(prev, tau)
        p = prev - tau
        teff = (t + np.nextafter(yj, np.inf) / mu) if mu > 0.0 else None
        if teff is not None and np.any(p > 0.0):
            items.append((teff, r_rem, p))
        prev = tau
    items.append((t, sig_max, prev))
    if len(_COL_TMIX) > 512:
        _COL_TMIX.clear()
    _COL_TMIX[key] = items
    return items


def shift_item_sets(shift_geo, mu, t):
    """All valid t-dependent mixtures (items lists) of a stage's shift geometry; the stage miss is the min over them.
    4-tuple (P, y, z, M): subbin_avg/2 (tmix: LY or cosh per v2_ly_enabled).
    6-tuple (P, y, z, M, col_shift, has_subbin): col_avg/2 (col_tmix) and, when the sub-bin shift is also on,
    subbin_avg/2 with the col_shift worst-case y (the column residual of the shifted grid is still <= y / 2, so tmix's
    worst-case treatment of the column term holds): alternatives, both upper bounds of the same miss."""
    if len(shift_geo) == 6 and shift_geo[4]:
        P_, y_, z_, M_, _, has_sb = shift_geo
        out = [col_tmix(P_, y_, z_, M_, mu, t, has_subbin=has_sb)]
        if has_sb:
            out.append(tmix(P_, y_, z_, M_, mu, t))
        return out
    P_, y_, z_, M_ = shift_geo[:4]
    return [tmix(P_, y_, z_, M_, mu, t)]
