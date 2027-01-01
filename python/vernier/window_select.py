# SPDX-License-Identifier: GPL-3.0-or-later
"""Opt-in choice of the contiguous data window (planner knob window_select).

By default the executor reads a span of length T_bs = read_factor x T_read centred on the box reference time inside
data.window_gps (exec.c vn_x_compute_span_window; gap_law._provider_segments).  On gapped data that centred stretch is
an accident of the calendar.  This module picks instead the stretch of the same length that maximises the weighted
coverage

    W(t0) = sum_X sum_SFT w_{X,i} |[t0, t0 + T_bs] cap SFT_{X,i}|,

with per-SFT weights w = 1 (duty only), the antenna power a^2 + b^2 at the box sky, and/or 1 / S_n of the SFT (the
signal non-centrality of a perfectly matched template is proportional to W; Drill's iterate_span and the Cas A DAG's
FindOptimalSFTStretch use the same quantity).  The choice depends only on the data layout, the noise floors and the
known sky, never on the search statistic, so it does not change the false-alarm accounting.

apply_window(plan, layout) returns a copy of the plan with box.ref_time_gps moved to the centre of the best stretch
and data.window_gps narrowed to it (plus one SFT of margin on each side).
That is a time translation of the search: the box (f, fd, fdd at the reference time), the stage geometry, the
template banks and the thresholds are unchanged, so the template counts are the same.  The certificate's antenna
terms (C-5 window factor, lmax2 kappa) depend on the read times and the narrower window shrinks the tile halo and
the provider residual bound (plan_law tmax), so a moved plan is re-certified: the planner does this by
default for short spans (planner._window_select_winner, knob window_select; it keeps a stretch only when it certifies
at >= the centred depth).  Plans built without an SFT layout are bit-identical.
"""
import copy
import math

import numpy as np

T_SFT_DEFAULT = 1800.0


def _cum(starts, T_sft, w):
    """Knots and values of the cumulative weighted coverage F(t) of one detector (SFTs clipped not to overlap)."""
    starts = np.asarray(starts, dtype=float)
    o = np.argsort(starts)
    s = starts[o]
    w = np.ones_like(s) if w is None else np.asarray(w, dtype=float)[o]
    e = np.minimum(s + T_sft, np.concatenate([s[1:], [np.inf]]))
    inc = w * (e - s)
    cs = np.concatenate([[0.0], np.cumsum(inc)])
    k = np.empty(2 * len(s))
    v = np.empty(2 * len(s))
    k[0::2], k[1::2] = s, e
    v[0::2], v[1::2] = cs[:-1], cs[1:]
    return k, v


def coverage_fn(layout, weights=None):
    """W(t_lo, t_hi) (vectorised) for a gap_law layout {'detectors', 'T_sft', 't_start': {X: starts}}; weights:
    optional {X: per-SFT weight array} in the order of layout['t_start'][X]."""
    T = float(layout.get("T_sft", T_SFT_DEFAULT))
    cums = [_cum(layout["t_start"][X], T, (weights or {}).get(X)) for X in layout["detectors"]]

    def W(t_lo, t_hi):
        t_lo, t_hi = np.asarray(t_lo, dtype=float), np.asarray(t_hi, dtype=float)
        return sum(np.interp(t_hi, k, v, left=0.0, right=v[-1]) - np.interp(t_lo, k, v, left=0.0, right=v[-1])
                   for k, v in cums)
    return W


def antenna_weights(layout, sky, dt=120.0):
    """Per-SFT mean of a^2 + b^2 at sky = {'ra', 'dec'} [rad] (analytic JKS patterns), normalised to mean 1."""
    from ._data import _analytic_timing_table
    T = float(layout.get("T_sft", T_SFT_DEFAULT))
    lo = min(float(np.min(layout["t_start"][X])) for X in layout["detectors"]) - 3600.0
    hi = max(float(np.max(layout["t_start"][X])) for X in layout["detectors"]) + T + 3600.0
    out = {}
    for X in layout["detectors"]:
        tab = _analytic_timing_table(X, float(sky["ra"]), float(sky["dec"]), lo, hi, dt=dt)
        a, b = np.asarray(tab.a), np.asarray(tab.b)
        e2 = a * a + b * b
        t = float(tab.t0_gps) + float(tab.dt) * np.arange(len(a))
        c = np.concatenate([[0.0], np.cumsum(0.5 * (e2[1:] + e2[:-1]) * np.diff(t))])
        s = np.asarray(layout["t_start"][X], dtype=float)
        out[X] = (np.interp(s + T, t, c) - np.interp(s, t, c)) / T
    m = float(np.mean(np.concatenate(list(out.values()))))
    return {X: v / m for X, v in out.items()}


def noise_weights(sqrt_sn):
    """{X: 1 / S_n per SFT} from {X: sqrt(S_n) per SFT}, normalised to mean 1 over all SFTs."""
    w = {X: 1.0 / np.asarray(v, dtype=float) ** 2 for X, v in sqrt_sn.items()}
    m = float(np.mean(np.concatenate(list(w.values()))))
    return {X: v / m for X, v in w.items()}


def combine_weights(*ws):
    ws = [w for w in ws if w]
    if not ws:
        return None
    return {X: np.prod([w[X] for w in ws], axis=0) for X in ws[0]}


def read_span(plan):
    """T_bs of the plan: the longest span any spectra reads (read_factor x T_read), clipped to the data window."""
    T_read = float(plan["data"]["T_read"])
    w0, w1 = (float(x) for x in plan["data"]["window_gps"])
    rf = max([1.0] + [float(s.get("read_factor") or 1.0) for s in plan.get("spectra", [])])
    return min(w1 - w0, T_read * rf)


def best_window(plan, layout, weights=None, step=None, snap=1.0):
    """Best stretch of length read_span(plan) inside data.window_gps.  Returns a dict with t_mid (new reference
    time), t0, W_best, W_centred (the default window) and gain_first_order = sqrt(W_best / W_centred) (the
    perfect-template depth factor at equal stage laws).  Ties keep the earliest start; the centred window wins
    unless another start is strictly better."""
    T_bs = read_span(plan)
    w0, w1 = (float(x) for x in plan["data"]["window_gps"])
    ref = float(plan["box"]["ref_time_gps"])
    W = coverage_fn(layout, weights)
    t0c = min(max(w0, ref - 0.5 * T_bs), w1 - T_bs)
    Wc = float(W(t0c, t0c + T_bs))
    if w1 - w0 - T_bs <= snap:
        return {"t_mid": ref, "t0": t0c, "T_bs": T_bs, "W_best": Wc, "W_centred": Wc, "gain_first_order": 1.0,
                "moved_s": 0.0, "n_starts": 1}
    st = float(step) if step else max(60.0, min(1800.0, T_bs / 50.0))
    t0s = np.arange(w0, w1 - T_bs + 1e-6, st)
    vals = W(t0s, t0s + T_bs)
    i = int(np.argmax(vals))
    if not vals[i] > Wc * (1.0 + 1e-12):
        t0b, Wb = t0c, Wc
    else:
        t0b, Wb = float(t0s[i]), float(vals[i])
    t_mid = t0b + 0.5 * T_bs
    if snap:
        t_mid = round(t_mid / snap) * snap
        t_mid = min(max(t_mid, w0 + 0.5 * T_bs), w1 - 0.5 * T_bs)
    return {"t_mid": float(t_mid), "t0": float(t_mid - 0.5 * T_bs), "T_bs": T_bs, "W_best": float(Wb),
            "W_centred": Wc, "gain_first_order": math.sqrt(Wb / Wc) if Wc > 0 else float("inf"),
            "moved_s": float(t_mid - ref), "n_starts": int(len(t0s))}


def ranked_windows(plan, layout, weights=None, n=4, step=None, snap=1.0):
    """Up to n stretches better than the centred one, best first: the best stretch, then the best start at least
    one read span away from every one already taken (distinct local optima).  Each entry has the best_window keys.
    [] when the centred stretch is already the best (or the window has no room)."""
    first = best_window(plan, layout, weights=weights, step=step, snap=snap)
    if not first["moved_s"]:
        return []
    T_bs, Wc = first["T_bs"], first["W_centred"]
    w0, w1 = (float(x) for x in plan["data"]["window_gps"])
    ref = float(plan["box"]["ref_time_gps"])
    W = coverage_fn(layout, weights)
    st = float(step) if step else max(60.0, min(1800.0, T_bs / 50.0))
    t0s = np.arange(w0, w1 - T_bs + 1e-6, st)
    vals = W(t0s, t0s + T_bs)
    out = [first]
    taken = [first["t0"]]
    while len(out) < int(n):
        ok = np.ones(len(t0s), dtype=bool)
        for t in taken:
            ok &= np.abs(t0s - t) >= T_bs
        ok &= vals > Wc * (1.0 + 1e-12)
        if not ok.any():
            break
        i = int(np.flatnonzero(ok)[np.argmax(vals[ok])])
        t_mid = float(t0s[i]) + 0.5 * T_bs
        if snap:
            t_mid = round(t_mid / snap) * snap
            t_mid = min(max(t_mid, w0 + 0.5 * T_bs), w1 - 0.5 * T_bs)
        Wb = float(vals[i])
        out.append({"t_mid": float(t_mid), "t0": float(t_mid - 0.5 * T_bs), "T_bs": T_bs, "W_best": Wb, "W_centred": Wc,
                    "gain_first_order": math.sqrt(Wb / Wc) if Wc > 0 else float("inf"), "moved_s": float(t_mid - ref),
                    "n_starts": int(len(t0s))})
        taken.append(float(t0s[i]))
    return out


def apply_window(plan, layout, weights=None, narrow=True, info=None, **kw):
    """(plan copy with box.ref_time_gps at the best stretch's centre and, with narrow (default), data.window_gps =
    that stretch; info dict).  info: a stretch from best_window / ranked_windows to use instead of the best one.
    The info is also recorded in plan['meta']['window_select'] so a run report shows that the window was chosen."""
    info = info or best_window(plan, layout, weights=weights, **kw)
    q = copy.deepcopy(plan)
    q["box"]["ref_time_gps"] = float(info["t_mid"])
    if narrow:
        # The data window becomes the chosen stretch (centred on the new reference time).  Needed, not cosmetic:
        # the tile read band is sized for spindown over the whole data window around the reference time, so an
        # off-centre reference time inside a longer window under-covers the prep band (VN_EINVAL in prep,
        # bandseries.c k_c +- n_half outside the data bins).
        # One SFT of margin on both sides (equal, clipped to the old window so the reference time stays centred): an
        # SFT that straddles an end of the read stretch lies partly outside it and would be dropped by a window cut
        # exactly at the stretch (up to 2 SFTs of coverage per detector), while the coverage W counts it.
        w0, w1 = (float(x) for x in plan["data"]["window_gps"])
        lo, hi = float(info["t_mid"] - 0.5 * info["T_bs"]), float(info["t_mid"] + 0.5 * info["T_bs"])
        pad = max(0.0, min(float(plan["data"].get("T_sft") or T_SFT_DEFAULT), lo - w0, w1 - hi))
        q["data"]["window_gps"] = [lo - pad, hi + pad]
    q.setdefault("meta", {})["window_select"] = {
        "rule": "max weighted coverage", "ref_time_gps_default": float(plan["box"]["ref_time_gps"]),
        "moved_s": info["moved_s"],
        "gain_first_order": round(info["gain_first_order"], 6) if math.isfinite(info["gain_first_order"]) else None,
        "weights": "custom" if weights else "duty",
        "window_gps_default": [float(x) for x in plan["data"]["window_gps"]]}
    return q, info
