# SPDX-License-Identifier: GPL-3.0-or-later
"""Smooth monotone fits D(log10 t) to a measured (time, D90) envelope, for the money plot.

Variants (x = log10 core-h, y = D90, weights 1/sigma from the 95 % CI):
  A  quadratic in x, softly capped at a plateau Dmax (smooth minimum, sharpness beta): 5 parameters, no wiggles
  B  weighted least-squares cubic spline in x with 3 interior knots, made monotone
  C  monotone I-spline-like fit: D = sum of non-negative logistic steps on a fixed grid (NNLS) + light smoothing
"""
import numpy as np
from scipy.optimize import curve_fit, nnls
from scipy.interpolate import LSQUnivariateSpline


def _sig(lo, hi):
    return np.maximum((np.asarray(hi) - np.asarray(lo)) / 3.92, 0.3)


def richards(x, A, k, x0, nu):
    return A * (1.0 + np.exp(-k * (x - x0))) ** (-1.0 / nu)


def capquad(x, c0, c1, c2, Dmax, beta):
    L = c0 + c1 * x + c2 * x * x
    return -np.logaddexp(-beta * L, -beta * Dmax) / beta


def fit_A(t, D, lo, hi):
    x, s = np.log10(t), _sig(lo, hi)
    p0 = (35.0, 10.0, 0.5, 136.0, 0.2)
    p, _ = curve_fit(capquad, x, D, p0=p0, sigma=s, maxfev=40000,
                     bounds=([-50, 0, 0, 120, 0.02], [100, 50, 5, 150, 0.25]))
    xlo = x.min()

    def f(xx):
        xx = np.asarray(xx, float)
        g = np.linspace(xlo, x.max(), 2001)
        return np.interp(xx, g, np.maximum.accumulate(capquad(g, *p)))
    return f


def fit_B(t, D, lo, hi, knots=(-2.5, 0.5, 3.5)):
    x, s = np.log10(t), _sig(lo, hi)
    sp = LSQUnivariateSpline(x, D, list(knots), w=1.0 / s, k=3)
    xmin, xmax = x.min(), x.max()

    def f(xx):
        xx = np.asarray(xx, float)
        g = np.linspace(xmin, xmax, 2001)
        yg = np.maximum.accumulate(sp(g))
        return np.interp(xx, g, yg)
    return f


def fit_C(t, D, lo, hi, width=1.2, lam=3.0):
    """Non-negative combination of logistic steps (centres every 0.5 dex): monotone by construction; a ridge on the
    second difference of the step weights removes wiggles."""
    x, s = np.log10(t), _sig(lo, hi)
    cen = np.arange(np.floor(x.min()) - 1.0, x.max() - 0.25, 0.5)
    basis = lambda xx: 1.0 / (1.0 + np.exp(-(np.asarray(xx, float)[:, None] - cen[None, :]) / (width / 4.0)))
    Bm = basis(x) / s[:, None]
    n = len(cen)
    D2 = np.diff(np.eye(n), 2, axis=0) * lam
    Aaug = np.vstack([Bm, D2])
    baug = np.r_[D / s, np.zeros(D2.shape[0])]
    w, _ = nnls(Aaug, baug)
    return lambda xx: basis(xx) @ w


FITS = {"A": fit_A, "B": fit_B, "C": fit_C}
LABELS = {"A": "capped quadratic (5 par.)", "B": "cubic spline, 3 knots", "C": "smooth monotone (NNLS steps)"}
