# SPDX-License-Identifier: GPL-3.0-or-later
"""Shared efficiency-fit library: detection efficiency curves, D90 / D95, bootstrap errors, empirical and Gumbel
thresholds. One implementation for sensitivity curves and acceptance checks.

Depth D = sqrt(S_n) / h0; a signal at depth D is "detected" when the search's final statistic in its neighbourhood
exceeds the threshold. D_q is the depth at which the detection probability equals q (D90: q = 0.9); larger D = weaker.

Efficiency models (both fitted by maximum likelihood over the Bernoulli outcomes of all injections):
  'logistic'  p(D) = 1 / (1 + exp((log D - x50) / s))                          (I40K analyze.py, I100 analyse.py)
  'mixture'   p(D) = mean_c Phi(a g(c) / D^2 - b),  g(c) = ((1 + c^2)^2 / 4 + c^2) / 0.8 on a 100-point cos(iota)
              grid: SNR^2 ~ a g / D^2 with a unit Gaussian spread around the threshold b   (I10 analyse.py)
Thresholds:
  empirical_threshold   (1 - alpha) quantile of the noise-box maxima ('higher', I40K), or the (k+1)-th largest of the
                        per-region maxima at the per-region false alarm (I10, region_threshold)
  gumbel_threshold      Gumbel fit to noise maxima, isf at the per-sample exceedance (as the SHV papers; I10)
  tail_threshold        log-linear fit of the mean exceedance count (I100 Weave toplists)
Errors: nonparametric bootstrap over injections (and noise realisations when the threshold is re-estimated inside the
bootstrap, I40K); `paired_difference` for D90 differences on the same injections (I100 paired.py).

The functions return plain dicts of floats, so the results go straight into run reports, calibration files
(vernier-calibration/1, `calibration_entries`) and the T1 comparisons (tests/t1/*/expected.json).
"""
import math

import numpy as np
from scipy import optimize, stats

LEVELS = (0.9, 0.95)
COSI_GRID = (np.arange(100) + 0.5) / 100
ORIENT_G = ((1 + COSI_GRID ** 2) ** 2 / 4 + COSI_GRID ** 2) / 0.8   # mean 1 over cos(iota) in [0, 1]
_CLIP = 1e-9


# ---- efficiency tables ---------------------------------------------------------------------------------------------
def efficiency_table(D, det):
    """[(D, detected, injected, fraction)] per distinct depth, increasing D."""
    D = np.asarray(D, float)
    det = np.asarray(det, bool)
    out = []
    for d in np.unique(D):
        m = D == d
        k, n = int(det[m].sum()), int(m.sum())
        out.append((float(d), k, n, k / n))
    return out


def wilson_interval(k, n, z=1.0):
    """Wilson score interval (default 68 %) of a binomial fraction k / n."""
    if n == 0:
        return (0.0, 1.0)
    p = k / n
    den = 1 + z * z / n
    c = (p + z * z / (2 * n)) / den
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / den
    return (max(0.0, c - h), min(1.0, c + h))


# ---- models --------------------------------------------------------------------------------------------------------
def _bernoulli_nll(q, y):
    q = np.clip(q, _CLIP, 1 - _CLIP)
    return -np.sum(y * np.log(q) + (1 - y) * np.log(1 - q))


class LogisticFit:
    """p(D) = 1 / (1 + exp((log D - x50) / s)); multi-start Nelder-Mead with tight tolerances (I40K's procedure,
    which also reproduces I100's single-start fits)."""

    model = "logistic"

    def __init__(self, D, det, starts=None):
        D = np.asarray(D, float)
        y = np.asarray(det, float)
        x = np.log(D)

        def nll(p):
            with np.errstate(over="ignore", divide="ignore"):  # exp -> inf gives q = 0, clipped in the NLL
                return _bernoulli_nll(1 / (1 + np.exp((x - p[0]) / abs(p[1]))), y)
        if starts is None:
            starts = np.linspace(x.min(), x.max(), 6)
        best = None
        for x50 in starts:
            r = optimize.minimize(nll, [x50, 0.1], method="Nelder-Mead",
                                  options=dict(xatol=1e-7, fatol=1e-10, maxiter=4000))
            if best is None or r.fun < best.fun:
                best = r
        self.x50, self.s = float(best.x[0]), float(abs(best.x[1]))
        self.nll = float(best.fun)

    def p(self, D):
        return 1 / (1 + np.exp((np.log(np.asarray(D, float)) - self.x50) / self.s))

    def Dq(self, q):
        """Depth of efficiency q. A non-monotone resample (misses only at intermediate depths) can drive the fit to
        x50, s -> infinity, i.e. a flat efficiency above (below) q at every depth: D_q = +inf (0) instead of an
        OverflowError."""
        lg = self.x50 - self.s * math.log(q / (1 - q))
        if lg > 700.0:
            return float("inf")
        if lg < -700.0:
            return 0.0
        return float(math.exp(lg))

    def params(self):
        return {"x50": self.x50, "s": self.s}


class MixtureFit:
    """p(D) = mean_c Phi(a g(c) / D^2 - b) over the cos(iota) grid (I10's model); MLE in (log a, b)."""

    model = "mixture"

    def __init__(self, D, det, start=(math.log(15.0 ** 2 * 3), 3.0)):
        D = np.asarray(D, float)
        y = np.asarray(det, float)
        r = optimize.minimize(lambda p: _bernoulli_nll(self._p(p, D), y), list(start), method="Nelder-Mead")
        self.la, self.b = float(r.x[0]), float(r.x[1])
        self.nll = float(r.fun)

    @staticmethod
    def _p(p, D):
        la, b = p
        return np.clip(np.mean(stats.norm.cdf(np.exp(la) * ORIENT_G[None, :] / D[:, None] ** 2 - b), axis=1),
                       _CLIP, 1 - _CLIP)

    def p(self, D):
        return self._p((self.la, self.b), np.atleast_1d(np.asarray(D, float)))

    def Dq(self, q):
        try:
            return float(optimize.brentq(lambda x: self.p(x)[0] - q, 0.5, 200))
        except ValueError:
            return float("nan")

    def params(self):
        return {"log_a": self.la, "b": self.b}


MODELS = {"logistic": LogisticFit, "mixture": MixtureFit}


def fit(D, det, model="logistic"):
    """Fit an efficiency model; returns the fit object (p(D), Dq(q), params())."""
    det = np.asarray(det, bool)
    if det.all() or not det.any():
        raise ValueError("efficiency fit: all injections detected or none detected")
    return MODELS[model](D, det)


def depth_levels(D, det, model="logistic", levels=LEVELS):
    f = fit(D, det, model)
    return {q: f.Dq(q) for q in levels}


# ---- bootstrap -----------------------------------------------------------------------------------------------------
def bootstrap(fn, sizes, n=200, seed=0, rng=None):
    """Nonparametric bootstrap: fn(*index_arrays) -> {level: value} with one resampled index array per group size in
    `sizes` (e.g. (n_noise, n_inj) to resample noise boxes and injections independently). Returns the list of the
    n bootstrap results. rng: pass a shared numpy Generator to continue a stream (as I40K did over methods)."""
    rng = np.random.default_rng(seed) if rng is None else rng
    out = []
    for _ in range(n):
        idx = [rng.integers(0, s, s) for s in sizes]
        out.append(fn(*idx))
    return out


def _summ(vals):
    """(sd, [q16, q84]) of bootstrap values. NaN (failed fit) is dropped; +inf (efficiency never falls to the level
    within the model) is kept in the quantiles (dropping it would bias the interval low) and left out of the sd."""
    v = np.asarray(vals, float)
    v = v[~np.isnan(v)]
    fin = v[np.isfinite(v)]
    if fin.size == 0:
        return float("nan"), [float("nan"), float("nan")]
    sd = float(np.std(fin))
    if fin.size == v.size:
        return sd, [float(np.quantile(v, 0.16)), float(np.quantile(v, 0.84))]
    big = np.where(np.isfinite(v), v, np.finfo(float).max)
    q = [float(np.quantile(big, x, method="inverted_cdf")) for x in (0.16, 0.84)]
    return sd, [float("inf") if x >= np.finfo(float).max else x for x in q]


def analyse(D, det, model="logistic", levels=LEVELS, nboot=200, seed=0, rng=None):
    """D_q with bootstrap over injections: {'model', 'n', 'table', 'params', 'D90', 'D90_sd', 'D90_ci68', ...}."""
    D = np.asarray(D, float)
    det = np.asarray(det, bool)
    f = fit(D, det, model)
    res = {"model": model, "n": int(D.size), "n_detected": int(det.sum()), "table": efficiency_table(D, det),
           "params": f.params(), "nll": f.nll, "nboot": int(nboot)}
    boots = []
    if nboot:
        def one(i):
            try:
                g = fit(D[i], det[i], model)
                return {q: g.Dq(q) for q in levels}
            except (ValueError, OverflowError):
                return {q: float("nan") for q in levels}
        boots = bootstrap(one, (D.size,), nboot, seed, rng)
    for q in levels:
        key = f"D{round(q * 100)}"
        res[key] = f.Dq(q)
        if boots:
            res[key + "_sd"], res[key + "_ci68"] = _summ([b[q] for b in boots])
            res[key + "_nboot_inf"] = int(sum(1 for b in boots if math.isinf(b[q])))
    return res


def analyse_with_noise(noise, inj, alpha=0.01, model="logistic", levels=LEVELS, nboot=200, seed=0, rng=None,
                       threshold=None):
    """Empirical-threshold analysis (I40K analyze.py): noise = per-box noise maxima; inj = list of (D array, stat
    array) per injection realisation; threshold = empirical (1 - alpha) quantile ('higher') unless given. The
    bootstrap resamples noise boxes and injection realisations independently and re-estimates the threshold."""
    noise = np.asarray(noise, float)
    inj = [(np.asarray(a, float), np.asarray(b, float)) for a, b in inj]

    def evaluate(nz, ij):
        thr = empirical_threshold(nz, alpha) if threshold is None else threshold
        Ds = np.concatenate([a for a, _ in ij])
        det = np.concatenate([b >= thr for _, b in ij])
        return thr, Ds, det
    thr, Ds, det = evaluate(noise, inj)
    f = fit(Ds, det, model)
    res = {"model": model, "threshold": float(thr), "alpha": alpha, "n_noise": int(noise.size), "n_inj": len(inj),
           "table": efficiency_table(Ds, det), "params": f.params(), "nll": f.nll, "nboot": int(nboot)}
    boots = []
    if nboot:
        def one(i_n, i_j):
            _t, d, y = evaluate(noise[i_n], [inj[k] for k in i_j])
            try:
                g = fit(d, y, model)
                return {q: g.Dq(q) for q in levels}
            except (ValueError, OverflowError):  # all / none detected in the resample (as in analyse)
                return {q: float("nan") for q in levels}
        boots = bootstrap(one, (noise.size, len(inj)), nboot, seed, rng)
    for q in levels:
        key = f"D{round(q * 100)}"
        res[key] = f.Dq(q)
        if boots:
            res[key + "_sd"], res[key + "_ci68"] = _summ([b[q] for b in boots])
            res[key + "_nboot_inf"] = int(sum(1 for b in boots if math.isinf(b[q])))
    return res


def paired_difference(D, det_a, det_b, q=0.9, nboot=500, seed=7, mask=None):
    """D_q(a) - D_q(b) on the same injections with a paired bootstrap (I100 paired.py; logistic model)."""
    D = np.asarray(D, float)
    a, b = np.asarray(det_a, bool), np.asarray(det_b, bool)
    m = np.ones(D.size, bool) if mask is None else np.asarray(mask, bool)
    est_a, est_b = fit(D[m], a[m]).Dq(q), fit(D[m], b[m]).Dq(q)
    rng = np.random.default_rng(seed)
    ba, bb = [], []
    for _ in range(nboot):
        i = rng.integers(0, D.size, D.size)
        i = i[m[i]]
        ba.append(fit(D[i], a[i]).Dq(q))
        bb.append(fit(D[i], b[i]).Dq(q))
    ba, bb = np.array(ba), np.array(bb)
    return {"a": est_a, "a_sd": float(ba.std()), "b": est_b, "b_sd": float(bb.std()),
            "diff": est_a - est_b, "diff_sd": float((ba - bb).std())}


# ---- thresholds ----------------------------------------------------------------------------------------------------
def per_region_fa(fa, n_regions):
    """Per-region false alarm so that n_regions independent regions give total false alarm fa."""
    return 1 - (1 - fa) ** (1.0 / n_regions)


def empirical_threshold(noise_max, alpha, method="higher"):
    """(1 - alpha) quantile of per-box noise maxima: a box false alarm <= alpha in the sample."""
    return float(np.quantile(np.asarray(noise_max, float), 1 - alpha, method=method))


def region_threshold(region_max, p, n_regions=None):
    """(k+1)-th largest per-region maximum with k = floor(p n_regions) (I10). region_max may hold only the finite
    values (regions without a surviving chain are -inf) when n_regions gives the total count."""
    v = np.sort(np.asarray(region_max, float))[::-1]
    v = v[np.isfinite(v)]
    n = int(n_regions if n_regions is not None else len(region_max))
    k = int(np.floor(p * n))
    return float(v[k]) if k < len(v) else float("-inf")


def gumbel_threshold(x, p, nboot=200, seed=1):
    """Gumbel (max) fit to noise maxima x; threshold with per-sample exceedance p; bootstrap sd (I10 / SHV)."""
    x = np.asarray(x, float)
    loc, sc = stats.gumbel_r.fit(x)
    thr = stats.gumbel_r.isf(p, loc, sc)
    rng = np.random.default_rng(seed)
    bs = []
    for _ in range(nboot):
        xb = rng.choice(x, len(x))
        lb, sb = stats.gumbel_r.fit(xb)
        bs.append(stats.gumbel_r.isf(p, lb, sb))
    emp = np.quantile(x, 1 - p) if len(x) * p >= 3 else None
    return {"thr": float(thr), "sd": float(np.std(bs)) if bs else float("nan"), "loc": float(loc), "scale": float(sc),
            "n": int(len(x)), "emp": None if emp is None else float(emp)}


def tail_threshold(vals_list, target=0.01, nfit=(3, 300)):
    """Mean exceedance count Nbar(x) = mean_r #{v_r >= x} over realisations; log Nbar fitted linearly in x for Nbar in
    nfit; returns (x with Nbar = target, fit info) or (None, None) (I100 Weave toplists)."""
    allv = np.sort(np.concatenate([np.asarray(v, float) for v in vals_list]))[::-1]
    N = np.arange(1, len(allv) + 1) / len(vals_list)
    m = (N >= nfit[0]) & (N <= nfit[1])
    if m.sum() < 5:
        return None, None
    p = np.polyfit(allv[m], np.log(N[m]), 1)
    return float((math.log(target) - p[1]) / p[0]), {"slope": float(p[0]), "intercept": float(p[1]),
                                                       "npts": int(m.sum())}


def chi2_threshold(dof, q, scale=1.0):
    """x with P(scale chi2_dof >= x) = q (stage thresholds of chi2_tail selectors)."""
    return float(stats.chi2.isf(q, dof) * scale)


# ---- outputs -------------------------------------------------------------------------------------------------------
def calibration_entries(res, method=None):
    """vernier-calibration/1 entries (D90, D95 with bootstrap sd, efficiency curve, threshold) from an analyse*()
    result."""
    method = method or f"{res['model']}_fit+bootstrap"
    out = []
    for key in ("D90", "D95"):
        if key in res and np.isfinite(res[key]):
            e = {"quantity": key, "value": float(res[key]), "method": method, "n": int(res.get("n", res.get("n_inj", 1)))}
            if np.isfinite(res.get(key + "_sd", np.nan)):
                e["error"] = float(res[key + "_sd"])
            out.append(e)
    out.append({"quantity": "efficiency_curve", "value": [list(r) for r in res["table"]], "method": "counts"})
    if "threshold" in res:
        out.append({"quantity": "threshold", "value": float(res["threshold"]),
                    "method": f"empirical (1 - {res['alpha']}) quantile", "n": int(res["n_noise"])})
    return out


def compare(measured, measured_sd, expected, expected_sd, k=1.0):
    """T1 rule: |measured - expected| <= k sqrt(sd_m^2 + sd_e^2) ('within errors'). Returns (ok, z)."""
    s = math.hypot(measured_sd or 0.0, expected_sd or 0.0)
    z = (measured - expected) / s if s > 0 else (0.0 if measured == expected else math.inf)
    return abs(z) <= k, z
