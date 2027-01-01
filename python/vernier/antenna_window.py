# SPDX-License-Identifier: GPL-3.0-or-later
"""Window antenna factor of partial-window stages.

The idealised stage law uses one constant non-centrality rate, lambda_k = SNR_RATE L_k g(c) / D^2: the antenna power of
the source is taken as constant in time (sky average x duty, the reference convention kept for the figures, C-3).  For a
DIRECTED search the antenna power at the box sky varies over the sidereal day, so a stage whose segments see only part
of the design's read window (coherent_prefix stages, the shorter stages of a ladder) can carry much less signal per
second than the read window as a whole (a G347.3 test design, 1-d span, 6-h prefix: H1+L1 <a^2+b^2> 0.51 vs 0.82 over the
day; certificate violated, 71.5 % detected at D_cert).

Convention-preserving fix: the reference rate SNR_RATE g(c) stands for the antenna power averaged over the design's
READ window W (the union of all stages' segments); stage k gets the factor

    r_k = lambda_min( mbar_W^-1 mbar_k ),   mbar_X = (1 / |X|) sum_{t in X} sum_det (a, b)(a, b)^T,

the smallest generalised eigenvalue of the per-second antenna matrices of the stage's segments and of W at the box sky
(exact JKS patterns, vernier._data, as antenna_ab).  For a source with JKS amplitude pair v (cos and sin parts) the
stage's true non-centrality per second is (v_c^T mbar_k v_c + v_s^T mbar_k v_s) and the read window's is the same with
mbar_W; their ratio is >= r_k for EVERY orientation (cos iota, psi, phi0).  So a signal normalised to the reference rate
over W has lambda_k >= SNR_RATE (r_k L_k) g(c) / D^2.  r_k is capped at 1 (no credit above the reference) and is exactly
1 for a stage whose segments cover W.  Gap-free (uniform duty) as the reference convention; the stage's own coverage
enters through L_k as before.  Numerics: midpoint sums on a DT grid (60 s; relative quadrature error <= (4 Omega h)^2/24
~ 1.3e-5 for the degree-4 trigonometric integrands), arb eigenvalue with input radius, minus ABS_MARGIN = 1e-3.
"""
import math

import numpy as np

DT_GRID = 60.0
ABS_MARGIN = 1.0e-3
COVER_TOL = 1.0e-6      # relative: a stage covering W within this is a full-window stage (r_k = 1 exactly)
_CACHE = {}


def _window_matrix(pats, dets, intervals, dt=DT_GRID):
    from .antenna_ab import _eval_ab
    M = np.zeros((2, 2))
    tot = 0.0
    for lo, hi in intervals:
        lo, hi = float(lo), float(hi)
        if not hi > lo:
            continue
        n = max(1, int(math.ceil((hi - lo) / dt)))
        h = (hi - lo) / n
        tau = lo + h * (np.arange(n) + 0.5)
        for X in dets:
            a, b = _eval_ab(pats[X], tau)
            M[0, 0] += h * float(np.dot(a, a))
            M[1, 1] += h * float(np.dot(b, b))
            M[0, 1] += h * float(np.dot(a, b))
        tot += hi - lo
    M[1, 0] = M[0, 1]
    return M / tot if tot > 0 else M, tot


def _merge(iv):
    iv = sorted((float(a), float(b)) for a, b in iv)
    out = []
    for a, b in iv:
        if out and a <= out[-1][1] + 1e-6:
            out[-1] = (out[-1][0], max(out[-1][1], b))
        else:
            out.append((a, b))
    return out


def plan_factors(plan):
    """[(r_k, record)] for every stage of `plan` (1.0 for stages covering the read window)."""
    import json as _json
    from . import gap_law as _gl
    from .antenna_ab import _patterns, retained_lower
    key = _json.dumps([plan["box"]["sky"], plan["data"].get("window_gps"), plan["data"].get("detectors"),
                       plan["box"].get("ref_time_gps"), plan["spectra"],
                       [(s["N"], s["T"], s["spectra"]) for s in plan["stages"]]], sort_keys=True, default=str)
    if key in _CACHE:
        return _CACHE[key]
    segs = [[(a, b) for a, b, _ in _gl.stage_segments(plan, k)] for k in range(len(plan["stages"]))]
    W = _merge([iv for s in segs for iv in s])
    w_len = sum(b - a for a, b in W)
    sky = plan["box"]["sky"]
    dets = list(plan["data"].get("detectors") or ("H1", "L1"))
    out = []
    pats = None
    mW = None
    for k, s in enumerate(segs):
        sk = _merge(s)
        cov = sum(b - a for a, b in sk)
        if cov >= w_len * (1.0 - COVER_TOL):
            out.append((1.0, {"k": k, "r": 1.0, "full_window": True}))
            continue
        if pats is None:
            pats = _patterns(dets, float(sky["ra"]), float(sky["dec"]), W[0][0], W[-1][1])
            mW, _ = _window_matrix(pats, dets, W)
        mk, _ = _window_matrix(pats, dets, sk)
        lam = retained_lower(mW, mk)
        r = max(0.0, min(1.0, lam - ABS_MARGIN))
        out.append((r, {"k": k, "r": r, "lambda_min": lam, "full_window": False, "coverage": cov / w_len,
                        "law": "lambda_k >= lambda_min(mbar_W^-1 mbar_k) x reference rate (antenna_window.py)"}))
    if len(_CACHE) > 512:
        _CACHE.clear()
    _CACHE[key] = out
    return out
