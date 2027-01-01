# SPDX-License-Identifier: GPL-3.0-or-later
"""Certified distribution of a weighted sum of independent (noncentral) chi^2 terms (per-segment weights).

A weighted per-detector power stage sums S = sum_l w_l G_l, G_l ~ ncchi2(d_l, lambda_l) independent (one level l per
distinct weight; a level collects all terms with that weight, d_l = 2 x its terms).  For any 0 < beta <= min_l w_l the
moment generating function factorises, with u = 1 / (1 - 2 beta t) and theta_l = 1 - beta / w_l in [0, 1), as

    E e^{tS} = (1 - 2 beta t)^{-D/2} P(u),   P(u) = prod_l (beta / w_l)^{d_l/2} (1 - theta_l u)^{-d_l/2}
                                                     x exp( sum_l (lambda_l / 2) (u - 1) / (1 - theta_l u) ),

D = sum_l d_l.  log P(u) = const + sum_{m>=1} b_m u^m with

    const = sum_l (d_l/2) log(beta / w_l) - sum_l lambda_l / 2,
    b_m   = sum_l [ (d_l/2) theta_l^m / m + (lambda_l/2) (1 - theta_l) theta_l^(m-1) ]  >= 0,

so P(u) = sum_k c_k u^k has c_k >= 0 (exp of a series with non-negative coefficients) and sum_k c_k = P(1) = 1:
S / beta is the mixture sum_k c_k chi^2_{D + 2k} (Ruben 1962 type expansion), and

    P(S <= x) = sum_k c_k F_{D+2k}(x / beta),   F_n = chi^2_n CDF, decreasing in n.

Truncating at K gives two-sided bounds without any tail estimate (cert.ncx2_cdf_table's argument):
    sum_{k<=K} c_k F_{D+2k}  <=  P(S <= x)  <=  sum_{k<=K} c_k F_{D+2k} + (1 - sum_{k<=K} c_k) F_{D+2K+2},
evaluated in arb (python-flint): c_k by an arb power-series exponential, F_{D+2k} by the downward recursion
F_{n+2}(y) = F_n(y) - e^{-y/2} (y/2)^{n/2} / Gamma(n/2 + 1).  With one level (w = 1) this is the ncx2 CDF of
cert.ncx2_cdf_table exactly; with lambda = 0 the null law of the weighted sum.

Used for: the null tail (false alarms: P(S >= x) <= 1 - lower bound), the stage threshold (smallest float x with that
upper bound <= q), and the miss upper bound P(S < x) for given lambda_l (the signal splits over the levels by the
certified capture of each level, antenna_keep-style lambda_min / trace forms).
"""
import math

import numpy as np

PREC = 192


def _fl():
    import flint
    return flint


def _levels(ws, ds, lams=None):
    ws = [float(w) for w in ws]
    ds = [int(d) for d in ds]
    lams = [0.0] * len(ws) if lams is None else [float(v) for v in lams]
    keep = [i for i in range(len(ws)) if ws[i] > 0.0 and ds[i] > 0]
    if not keep:
        raise ValueError("no positive weight")
    ws = [ws[i] for i in keep]
    ds = [ds[i] for i in keep]
    lams = [lams[i] for i in keep]
    if any(d % 2 for d in ds):
        raise ValueError("odd dof (all statistics are sums of chi2_2 terms)")
    if any(v < 0 for v in lams):
        raise ValueError("negative non-centrality")
    return ws, ds, lams


def _mixture(ws, ds, lams, K):
    """arb coefficients c_0..c_K of the mixture (module docstring) and beta."""
    fl = _fl()
    arb = fl.arb
    beta = min(ws)
    if all(float(v) == 0.0 for v in lams):
        # null law (lambda = 0): P(u) = prod_l (beta / w_l)^{d_l/2} (1 - theta_l u)^{-d_l/2} is a product of
        # negative-binomial series with positive coefficients g_k = g_{k-1} theta (k - 1 + d/2) / k; their truncated
        # product (flint arb_poly, ball arithmetic) gives the same c_k as the recursion below in O(L K log K)
        prod = None
        for w, d in zip(ws, ds):
            th = 1 - arb(beta) / arb(w)
            g = [(arb(beta) / arb(w)) ** (arb(d) / 2)]
            if float(w) != float(beta):
                for k in range(1, K + 1):
                    g.append(g[-1] * th * (arb(k - 1) + arb(d) / 2) / k)
            poly = fl.arb_poly(g)
            prod = poly if prod is None else (prod * poly).truncate(K + 1)
        c = list(prod.coeffs()) + [arb(0)] * (K + 1 - prod.length())
        return c[:K + 1], beta
    try:
        b = [arb(0)] * (K + 1)
        const = arb(0)
        for w, d, lam in zip(ws, ds, lams):
            th = 1 - arb(beta) / arb(w)
            const += arb(d) / 2 * (arb(beta) / arb(w)).log() - arb(lam) / 2
            tp = arb(1)                      # theta^(m-1)
            for m in range(1, K + 1):
                b[m] = b[m] + arb(d) / 2 * tp * th / m + arb(lam) / 2 * (1 - th) * tp
                tp = tp * th
        # c_0 = e^const, c_k = (1/k) sum_{m=1}^k m b_m c_{k-m}: every term is non-negative (no cancellation, tight
        # balls; arb's FFT series exponential loses the high orders)
        mb = [arb(m) * b[m] for m in range(K + 1)]
        c = [const.exp()]
        for k in range(1, K + 1):
            acc = arb(0)
            for m in range(1, k + 1):
                acc += mb[m] * c[k - m]
            c.append(acc / k)
    finally:
        pass
    return c, beta


def _K_for(ws, ds, lams, x):
    """Truncation length: the mixture index k concentrates near (E[S] / beta - D) / 2 with spread ~ its sqrt."""
    beta = min(ws)
    D = sum(ds)
    mean = sum(w * (d + l) for w, d, l in zip(ws, ds, lams)) / beta
    var = sum((w / beta) ** 2 * 2 * (d + 2 * l) for w, d, l in zip(ws, ds, lams))
    kc = max(0.0, 0.5 * (max(mean, x / beta) - D))
    return int(kc + 12.0 * math.sqrt(var + kc + 1.0) + 80)


def cdf_bounds(x, ws, ds, lams=None, K=None):
    """(lower, upper) floats bounding P(sum_l w_l ncchi2(d_l, lambda_l) <= x), rigorous (arb)."""
    from . import cert as _cert
    fl = _fl()
    old = fl.ctx.prec
    fl.ctx.prec = PREC
    try:
        ws, ds, lams = _levels(ws, ds, lams)
        K = K or _K_for(ws, ds, lams, float(x))
        c, beta = _mixture(ws, ds, lams, K)
        arb = fl.arb
        D = sum(ds)
        y = arb(float(x)) / arb(beta) / 2           # chi2_n CDF at x/beta = P(Gamma(n/2) <= y)
        n = D // 2
        G = y.gamma_lower(arb(n), regularized=1)
        term = (-y).exp() * y ** n / arb(n + 1).gamma()
        lo = arb(0)
        csum = arb(0)
        for k in range(K + 1):
            lo += c[k] * G
            csum += c[k]
            G = G - term                                 # F_{D + 2(k+1)}
            term = term * y / (n + k + 1)
        rem = 1 - csum
        hi = lo + rem * G
        lo_f = max(0.0, _cert.arb_lo(lo))
        hi_f = min(1.0, _cert.arb_hi(hi))
        if not (hi_f - lo_f < 1e-6 or hi_f < 1e-12):
            raise ArithmeticError(f"weighted chi2 bounds too wide [{lo_f}, {hi_f}] (K = {K})")
        return lo_f, hi_f
    finally:
        fl.ctx.prec = old


def null_sf_upper(x, ws, ds):
    """Upper bound of P(sum_l w_l chi2(d_l) >= x)."""
    lo, _ = cdf_bounds(x, ws, ds)
    return 1.0 - lo


def miss_upper(x, ws, ds, lams):
    """Upper bound of P(sum_l w_l ncchi2(d_l, lambda_l) < x) (the stage miss)."""
    return cdf_bounds(x, ws, ds, lams)[1]


def threshold(q, ws, ds, rel=1e-9):
    """Smallest float32 x (to ~rel) with the certified null tail <= q."""
    from scipy import stats
    ws_, ds_, _ = _levels(ws, ds)
    mean = sum(w * d for w, d in zip(ws_, ds_))
    var = sum(2 * w * w * d for w, d in zip(ws_, ds_))
    # Satterthwaite start
    k = mean * mean / var
    s = var / mean
    x = float(stats.chi2.isf(q, 2 * max(1, round(k / 2))) * s / 2) if k > 1 else mean + 5 * math.sqrt(var)
    hi = x
    while null_sf_upper(hi, ws, ds) > q:
        hi *= 1.05
    lo = hi / 1.05
    while lo > 0 and null_sf_upper(lo, ws, ds) <= q:
        lo /= 1.05
    while hi - lo > rel * hi:
        mid = 0.5 * (lo + hi)
        if null_sf_upper(mid, ws, ds) <= q:
            hi = mid
        else:
            lo = mid
    v = float(np.float32(hi))
    if v < hi:
        v = float(np.nextafter(np.float32(v), np.float32(np.inf)))
    assert null_sf_upper(v, ws, ds) <= q
    return v


def chernoff_miss_upper(x, ws, ds, lams):
    """Sound but loose comparison bound: P(S <= x) <= min_t e^{tx} prod (1 + 2 t w)^{-d/2} e^{-lambda w t / (1 + 2 t w)}
    (float, for reports only)."""
    from scipy import optimize
    ws, ds, lams = _levels(ws, ds, lams)

    def logb(t):
        return t * x + sum(-0.5 * d * math.log1p(2 * t * w) - l * w * t / (1 + 2 * t * w)
                           for w, d, l in zip(ws, ds, lams))
    r = optimize.minimize_scalar(logb, bounds=(0.0, 50.0 / max(1e-9, min(ws))), method="bounded")
    return min(1.0, math.exp(min(0.0, r.fun)))


# ----------------------------------------------------------------------------------------------------------- fast form
# Double-precision evaluation of the same mixture (module docstring) for searches (thresholds, dominance-transfer
# grids).  Every term is non-negative: c_k by the positive recursion with a running log scale, F_n by
# scipy.special.gammainc.  Error budget: the recursion adds <= (k + 2) u relative error per step (positive sums), so
# c_K carries <= K^2 u ~ 1e-9 relative for K <= 3e3 (u = 2^-53) and <= 4e-8 for K <= 2e4; gammainc is accurate to
# ~1e-13 relative.  cdf_lohi_fast widens the result by max(REL_ENV = 1e-6, 25 K^2 u) relative on both sides (>= 25x
# the budget; K > K_FAST_MAX refused), so (lo, hi) are rigorous bounds in the same sense as the arb ones up to the documented
# floating-point budget; the truncation remainder is the exact positive bound lower + rem F_{D+2K+2} of cdf_bounds.
REL_ENV = 1.0e-6
K_FAST_MAX = 60000


def _mixture_fast(ws, ds, lams):
    """(log c_k array, beta, D, rem_upper) of the mixture, K from the index law (mean + 40 sd + 200)."""
    from scipy import special as _sp   # noqa: F401
    beta = min(ws)
    D = int(sum(ds))
    th = np.array([1.0 - beta / w for w in ws])
    d = np.array(ds, dtype=float)
    lam = np.array(lams, dtype=float)
    r = np.array([w / beta for w in ws])
    mean = float(np.sum(0.5 * d * (r - 1.0) + 0.5 * lam * r))
    var = float(np.sum(0.5 * d * (r * r - r) + lam * r * r))
    K = int(mean + 14.0 * math.sqrt(var + 1.0) + 60.0)      # omitted mass is bounded and added below (rigorous)
    if K > K_FAST_MAX:
        raise ArithmeticError(f"weighted chi2 fast form: K = {K} > {K_FAST_MAX}")
    m = np.arange(1, K + 1, dtype=float)
    mb = np.zeros(K + 1)
    for tl, dl, ll in zip(th, d, lam):
        if tl > 0.0:
            tp = np.exp((m - 1.0) * math.log(tl))        # theta^(m-1)
            mb[1:] += 0.5 * dl * tp * tl + m * 0.5 * ll * (1.0 - tl) * tp
        elif ll > 0.0:
            mb[1] += 0.5 * ll                              # theta = 0: only b_1 = lambda / 2
    const = float(np.sum(0.5 * d * np.log(beta / np.array(ws)) - 0.5 * lam))
    c = np.zeros(K + 1)
    c[0] = 1.0
    ls = 0.0
    lc = np.full(K + 1, -np.inf)
    lc[0] = const
    for k in range(1, K + 1):
        v = float(np.dot(mb[1:k + 1], c[k - 1::-1])) / k
        c[k] = v
        if v > 1e250:
            c[:k + 1] *= 1e-250
            ls += 250.0 * math.log(10.0)
        lc[k] = math.log(c[k]) + const + ls if c[k] > 0.0 else -np.inf
    # omitted mass sum_{k>K} c_k: geometric tail of the last ratio (>= theta_max, the asymptotic ratio of c_k), or
    # 1 - partial sum when that is larger or the ratio test is unavailable (as in gapseg.c)
    tot = float(np.exp(lc - lc.max()).sum()) * math.exp(lc.max())
    rem_direct = max(0.0, 1.0 - tot)
    rem = rem_direct
    if c[K] > 0.0:
        rr = max(c[K] / c[K - 1] if c[K - 1] > 0.0 else 1.0, float(th.max()))
        rem = max(rem, math.exp(lc[K]) * rr / (1.0 - rr)) if rr < 1.0 else 1.0
    return lc, beta, D, min(1.0, rem)


def cdf_lohi_fast(x, ws, ds, lams=None):
    """(lower, upper) of P(sum_l w_l ncchi2(d_l, lambda_l) <= x), double precision with the REL_ENV envelope."""
    from scipy import special as _sp
    ws, ds, lams = _levels(ws, ds, lams)
    lc, beta, D, rem = _mixture_fast(ws, ds, lams)
    K = lc.size - 1
    n = 0.5 * (D + 2.0 * np.arange(K + 2))
    F = _sp.gammainc(n, 0.5 * float(x) / beta)
    with np.errstate(under="ignore"):
        lo = float(np.sum(np.exp(lc) * F[:K + 1]))
    hi = lo + rem * float(F[K + 1])
    env = _env(K)
    return max(0.0, lo * (1.0 - env)), min(1.0, hi * (1.0 + env))


def _env(K):
    """Relative envelope: REL_ENV, or 25 x the K^2 u rounding budget of the recursion when that is larger."""
    return max(REL_ENV, 25.0 * K * K * 1.1102230246251565e-16)


def sf_lohi_fast(x, ws, ds, lams=None):
    """(lower, upper) of P(sum_l w_l ncchi2(d_l, lambda_l) >= x) summed directly (relative accuracy in the tail):
    sum_{k<=K} c_k Q_{D+2k}(x / beta) <= P <= that + omitted mass, widened by REL_ENV."""
    from scipy import special as _sp
    ws, ds, lams = _levels(ws, ds, lams)
    lc, beta, D, rem = _mixture_fast(ws, ds, lams)
    K = lc.size - 1
    n = 0.5 * (D + 2.0 * np.arange(K + 1))
    Q = _sp.gammaincc(n, 0.5 * float(x) / beta)
    with np.errstate(under="ignore"):
        lo = float(np.sum(np.exp(lc) * Q))
    env = _env(K)
    return max(0.0, lo * (1.0 - env)), min(1.0, (lo + rem) * (1.0 + env))


def null_sf_fast(x, ws, ds):
    """Double-precision (lower, upper) of P(sum_l w_l chi2(d_l) >= x)."""
    return sf_lohi_fast(x, ws, ds)


def threshold_fast(q, ws, ds, verify=True):
    """Smallest float32 x with the double-precision tail upper bound <= q (bisection on the fast form); with verify the
    arb bound null_sf_upper(x) <= q is checked (one arb evaluation; raises if it fails)."""
    from scipy import stats as _st
    ws_, ds_, _ = _levels(ws, ds)
    mean = sum(w * d for w, d in zip(ws_, ds_))
    var = sum(2 * w * w * d for w, d in zip(ws_, ds_))
    lo, hi = 0.0, mean + 10.0 * math.sqrt(var) + 50.0
    while null_sf_fast(hi, ws, ds)[1] > q:
        lo, hi = hi, hi * 1.5
    lc, beta, D, rem = _mixture_fast(ws_, ds_, [0.0] * len(ws_))
    from scipy import special as _sp
    K = lc.size - 1
    n = 0.5 * (D + 2.0 * np.arange(K + 2))
    wk = np.exp(lc)

    def up(xx):   # tail upper bound (direct sum, sf_lohi_fast)
        Q = _sp.gammaincc(n[:K + 1], 0.5 * xx / beta)
        return (float(np.sum(wk * Q)) + rem) * (1.0 + REL_ENV)
    for _ in range(200):
        if hi - lo <= 1e-12 * hi:
            break
        mid = 0.5 * (lo + hi)
        if up(mid) > q:
            lo = mid
        else:
            hi = mid
    v = float(np.float32(hi))
    if v < hi:
        v = float(np.nextafter(np.float32(v), np.float32(np.inf)))
    while up(v) > q:
        v = float(np.nextafter(np.float32(v), np.float32(np.inf)))
    if verify and not null_sf_upper(v, ws, ds) <= q:
        raise ArithmeticError(f"weighted threshold {v}: arb tail exceeds {q}")
    del _st
    return v
