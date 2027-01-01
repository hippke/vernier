# SPDX-License-Identifier: GPL-3.0-or-later
"""Gap-aware certificate of population-weighted plans.

A weighted plan W (spectra[].term_weight, antenna_keep.mark_weights) differs from its base plan B only in the weights
of some power providers and in the thresholds of the stages that read them.  Both run with the per-tile data-aware
thresholds (gapseg.adapt_plan): B with adapt_dof (chi2 quantile over the tile's active terms), W with the weighted
adapt_dof of the executor (exec.c, gapseg.c vn_x_wchi2_isf: the weighted-chi2 quantile at q_t over the ACTIVE terms'
weight levels, so the per-template false-alarm probability of every tile is <= q_t; mark_weights sets
q_t = Q_{d_B}(x_B) (1 + W_TAIL_SLACK) >= the base stage's planned tail).

Certificate.  On a tile the two plans sum the SAME terms of the same data (activity rule of the executor, gapseg.h); a
weighted stage k sums S_W = sum_l w_l sum_{i in level l} Y_i, the base stage S_B = sum_i Y_i, Y_i ~ ncchi2(2, lambda_i)
(antenna 'f': chi2_4 per segment).  For a source with orientation v the level non-centralities are
lambda_l(v) = s_l(v) mu(v), mu = sum_i lambda_i the base stage's own non-centrality and s_l(v) = v'Q_l v / v'Q v
(Q_l, Q: the 2x2 power forms of the level's / all active terms over their valid samples, am_capture conventions:
per-detector term S S^T / n of the coherent segment sum, antenna 'f' segment the F-statistic form).  For every v,
s_l(v) >= sigma_l = lambda_min(Q^-1 Q_l) (1 - CAP_MARGIN) (2x2 generalised eigenvalue, every orientation).

Dominance transfer (antenna_keep.py dominance-transfer lemma, here between W and B on the same data):
    G_k(mu) = P(sum_l w_l ncchi2(d_l, sigma_l mu) < x_W)  <=  F_k(f^2 mu) + EPS_DT = P(ncchi2(d, f^2 mu) < x_B) + EPS_DT
for every mu >= 0 (d_l, d: active dof on the tile, x_W / x_B the two executors' tile thresholds).  G is an upper bound
of W's stage miss for every source (the weighted miss decreases in every lambda_l).  Then for every source the stage
miss of W at depth f D is <= the stage miss of B at depth D (mu ~ 1 / D^2), so any certificate of B on these data whose
miss bound is a monotone, sup-norm 1-Lipschitz functional of the stage detection functions evaluated at lambda values
that lower-bound the sources' lambda (union / class-mixture bounds of the families, gapseg's data-aware law) certifies
W at f D with P_det lowered by at most n_stages EPS_DT (covered by the families' power slack, as for keep_mask).
Stages that W and B share keep f = 1 exactly: same statistic, and W's tile threshold is <= B's (larger q_t, same
active dof, checked).  f <= 1 always (unchanged stages exist: the final stage), so the certificate never credits the
weights above the base plan on the same data: D_cert(W, gapped) = min_k f_k x D_cert(B, gapped), where
D_cert(B, gapped) is the base plan's gap-aware certificate (planner_adapters: family depth x gapseg.depth_scale of the
adapted base plan, capped at 1 -- the keep_mask certificates' convention).  No approximate credit enters: f is rigorous
relative to B; the gap factor of B is the existing capped (<= 1) factor.

Numerics.  The search for f uses scipy's ncx2; the final f is verified on an adaptive certified mu grid with the
double-precision mixture bounds of weighted_chi2.cdf_lohi_fast (relative envelope REL_ENV, positive sums, documented
rounding budget): cell [mu_a, mu_b] passes if G_hi(mu_a) <= F_lo(f^2 mu_b) + EPS_DT (G, F decreasing).  The executor's
weighted tile threshold is taken from the C library itself (the value the run uses) and its null tail is verified in
arb (weighted_chi2.null_sf_upper <= q_t).
"""
import ctypes
import math

import numpy as np
from scipy import stats as _st

from . import antenna_ab as _ab
from . import gapseg as _gs
from . import weighted_chi2 as _wc

EPS_DT = 1.0e-14
CAP_MARGIN = 1.0e-3     # relative margin on the level shares (midpoint quadrature on DT_GRID, float sums)
DT_GRID = 20.0
VERSION = 1


# ------------------------------------------------------------------------------------------------ executor thresholds
def _clib(lib=None):
    from . import lowlevel as _ll
    L = ctypes.CDLL(str(_ll.library_path(lib)))
    L.vn_x_wchi2_isf.restype = ctypes.c_double
    L.vn_x_wchi2_isf.argtypes = [ctypes.c_double, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_int64),
                                 ctypes.c_int]
    L.vn_x_chi2_isf.restype = ctypes.c_double
    L.vn_x_chi2_isf.argtypes = [ctypes.c_double, ctypes.c_int32]
    return L


def _f32_up(v):
    f = np.float32(v)
    if float(f) < v:
        f = np.nextafter(f, np.float32(np.inf))
    return float(f)


def tile_threshold(plan, k, levels, lib):
    """The executor's threshold of stage k on a tile with active weight levels (ws, ds) (exec.c adapt_dof rule)."""
    sel = plan["stages"][k]["select"]
    x_plan = float(np.float32(sel["x"]))
    dof_plan = int(sel.get("dof", 4 * int(plan["stages"][k]["N"])))
    ws, ds = levels
    dof = int(sum(ds))
    if not sel.get("adapt_dof") or not (1 <= dof < dof_plan):
        return x_plan
    q_t = float(sel["q_t"])
    sp = _gs._provider(plan, plan["stages"][k]["spectra"])
    if sp.get("term_weight"):
        W = (ctypes.c_double * len(ws))(*ws)
        D = (ctypes.c_int64 * len(ds))(*ds)
        xa = lib.vn_x_wchi2_isf(q_t, W, D, len(ws))
    else:
        xa = lib.vn_x_chi2_isf(q_t, dof)
    if not math.isfinite(xa):
        raise ArithmeticError(f"stage {k}: executor threshold not finite")
    return min(_f32_up(xa), x_plan)


# ------------------------------------------------------------------------------------------------ level forms
def stage_levels(plan, k, geom, dt=DT_GRID, forms=True):
    """Active terms of stage k on the executor geometry grouped by weight level (weight 1.0 for an unweighted provider):
    {'ws', 'ds', 'Q': [2x2 per level], 'n_terms'}.  Activity: the executor rule (gapseg._stage_factors_exec /
    gapseg.h): per-detector term with >= max(1, ceil(min_valid_frac n_seg_samp)) valid samples and kept; antenna 'f'
    segment with any valid sample and kept."""
    st = plan["stages"][k]
    sp = _gs._provider(plan, st["spectra"])
    if not _gs.is_power_provider(sp):
        raise ValueError(f"stage {k}: not a power stage")
    is_f = sp.get("antenna", "per_detector") == "f"
    dets = list(plan["data"]["detectors"])
    n_det = len(dets)
    t0, gdt = float(geom["t0"]), float(geom["dt"])
    prov_all = _gs.provider_segments_exec(sp, geom)
    N = int(st["N"])
    s0 = (len(prov_all) - N) // 2
    nss = max(1, int(_gs._llround(np.array(float(sp["T_seg"]) / gdt))))
    frac = float(sp.get("min_valid_frac", 0.0) or 0.0)
    need = max(1, int(math.ceil(frac * nss - 1e-12))) if frac > 0 else 1
    tw = sp.get("term_weight") or []
    sky = plan["box"]["sky"]
    pats = None
    if forms:
        a_lo = t0 + prov_all[s0][0] * gdt
        a_hi = t0 + prov_all[s0 + N - 1][1] * gdt
        pats = _ab._patterns(dets, float(sky["ra"]), float(sky["dec"]), a_lo, a_hi)
    lv = {}

    def add(w, dof, Q):
        e = lv.setdefault(w, [0, np.zeros((2, 2)), 0])
        e[0] += dof
        e[1] += Q
        e[2] += 1

    def fstat_form(X, runs):   # F-statistic form sum_t (a, b)(a, b)^T over the valid runs
        Q = np.zeros((2, 2))
        for (a, b) in runs:
            n = max(1, int(math.ceil((b - a) / dt)))
            h = (b - a) / n
            tau = a + h * (np.arange(n) + 0.5)
            fa, fb = _ab._eval_ab(pats[X], tau)
            Q += h * np.array([[np.dot(fa, fa), np.dot(fa, fb)], [np.dot(fa, fb), np.dot(fb, fb)]])
        return Q

    for j in range(N):
        s = s0 + j
        j0, j1 = prov_all[s]
        if is_f:
            if not _gs._kept(sp, s, 0, 1):
                continue
            if not any(int(geom["valid"][X][j0:j1].sum()) >= 1 for X in dets):
                continue
            w = float(np.float32(tw[s])) if s < len(tw) else 1.0
            Q = np.zeros((2, 2))
            if forms:
                for X in dets:
                    Q += fstat_form(X, _gs._runs(geom["valid"][X], j0, j1, t0, gdt))
            add(w, 4, Q)
            continue
        for di, X in enumerate(dets):
            if not _gs._kept(sp, s, di, n_det):
                continue
            if int(geom["valid"][X][j0:j1].sum()) < need:
                continue
            i = s * n_det + di
            w = float(np.float32(tw[i])) if i < len(tw) else 1.0
            Q = np.zeros((2, 2))
            if forms:
                Sa = Sb = c = 0.0
                for (a, b) in _gs._runs(geom["valid"][X], j0, j1, t0, gdt):
                    n = max(1, int(math.ceil((b - a) / dt)))
                    h = (b - a) / n
                    tau = a + h * (np.arange(n) + 0.5)
                    fa, fb = _ab._eval_ab(pats[X], tau)
                    Sa += h * fa.sum()
                    Sb += h * fb.sum()
                    c += h * n
                if c > 0:
                    Q = np.outer([Sa, Sb], [Sa, Sb]) / c
            add(w, 2, Q)
    ws = sorted(lv, reverse=True)
    return {"ws": ws, "ds": [lv[w][0] for w in ws], "Q": [lv[w][1] for w in ws], "n_terms": [lv[w][2] for w in ws]}


def level_shares(Qs):
    """sigma_l = lambda_min(Q^-1 Q_l) (1 - CAP_MARGIN), Q = sum_l Q_l: s_l(v) >= sigma_l for every orientation."""
    Q = sum(Qs)
    out = []
    for Ql in Qs:
        ev = np.linalg.eigvals(np.linalg.solve(Q, Ql)).real
        out.append(max(0.0, float(ev.min())) * (1.0 - CAP_MARGIN))
    return out


def _cos_range(t0, t1, phi):
    """(min, max) of cos(theta - phi) for theta in [t0, t1] (t1 - t0 < 2 pi), exact."""
    a, b = t0 - phi, t1 - phi
    vals = [math.cos(a), math.cos(b)]
    k0 = math.ceil(a / math.pi)
    for kk in range(k0, int(math.floor(b / math.pi)) + 1):
        vals.append(1.0 if kk % 2 == 0 else -1.0)
    return min(vals), max(vals)


def orientation_cells(Qs, n_eps=8, n_th=32):
    """Per-orientation level shares, rigorous per cell.  For v = (cos iota, psi) the power form gives
    v'Q v = (Ap^2 + Ax^2) [ t + eps (alpha cos theta + c sin theta) ], t = (Q11 + Q22)/2, alpha = (Q11 - Q22)/2,
    c = Q12, theta = 4 psi, eps = (Ap^2 - Ax^2) / (Ap^2 + Ax^2) in [0, 1] (Ap = (1 + cos^2 iota)/2, Ax = cos iota).
    The common factor cancels in s_l = v'Q_l v / v'Q v.  Cells [eps0, eps1] x [th0, th1] cover eps in [0, 1], theta in
    [0, 2 pi); per cell s_l >= (t_l + min_cell eps r_l cos(theta - phi_l)) / (t + max_cell eps r cos(theta - phi))
    (exact interval extrema, linear in eps), times (1 - CAP_MARGIN).  Returns [((eps0, eps1, th0, th1), [s_l lower])]."""
    Q = sum(Qs)

    def par(M):
        a, b, c = float(M[0, 0]), float(M[1, 1]), float(M[0, 1])
        return 0.5 * (a + b), math.hypot(0.5 * (a - b), c), math.atan2(c, 0.5 * (a - b))
    pl = [par(M) for M in Qs]
    t, r, ph = par(Q)
    out = []
    for i in range(n_eps):
        e0, e1 = i / n_eps, (i + 1) / n_eps
        for j in range(n_th):
            t0, t1 = 2 * math.pi * j / n_th, 2 * math.pi * (j + 1) / n_th
            cmn, cmx = _cos_range(t0, t1, ph)
            den = t + max(e0 * r * cmx, e1 * r * cmx)
            sl = []
            for (tl, rl, pll) in pl:
                lmn, _ = _cos_range(t0, t1, pll)
                num = tl + min(e0 * rl * lmn, e1 * rl * lmn)
                sl.append(max(0.0, num / den) * (1.0 - CAP_MARGIN))
            out.append(((e0, e1, t0, t1), sl))
    return out


# ------------------------------------------------------------------------------------------------ dominance transfer
def _miss_lohi(x, ws, ds, lams):
    """(lower, upper) of the miss P(S < x): the CDF form, or 1 - the direct tail sum when the miss is near 1 (the tail
    sum keeps its precision relative to the detection probability; both are rigorous in the REL_ENV sense)."""
    lo, hi = _wc.cdf_lohi_fast(x, ws, ds, lams)
    if lo > 0.5:
        slo, shi = _wc.sf_lohi_fast(x, ws, ds, lams)
        lo, hi = max(lo, 1.0 - shi), min(hi, 1.0 - slo)
    return lo, hi


def _G_hi(mu, x_w, ws, ds, sig):
    return _miss_lohi(x_w, ws, ds, [s * mu for s in sig])[1]


def _F_lo(lam, x_b, d):
    return _miss_lohi(x_b, [1.0], [d], [lam])[0]


def _F_float(lam, x_b, d):
    c = _st.ncx2.cdf(x_b, d, max(lam, 1e-300))
    return 1.0 - _st.ncx2.sf(x_b, d, max(lam, 1e-300)) if c > 0.5 else c


def _mu_hi(x_w, ws, ds, sig):
    """A mu with G_hi(mu) <= EPS_DT: start where the signal mean puts E[S] 9 sd above x_w, grow by 1.1."""
    ws_ = sum(w * s for w, s in zip(ws, sig))
    m0 = sum(w * d for w, d in zip(ws, ds))
    sd = math.sqrt(sum(2.0 * w * w * d for w, d in zip(ws, ds)))
    mu = max(10.0, (x_w - m0 + 9.0 * sd) / max(1e-9, ws_))
    while _G_hi(mu, x_w, ws, ds, sig) > EPS_DT:
        mu *= 1.1
    return mu


def dt_holds(x_w, ws, ds, sig, x_b, d, f, ratio=1.03, max_depth=12):
    """(ok, worst residual) of G(mu) <= F(f^2 mu) + EPS_DT on [0, inf): certified adaptive cells (module docstring)."""
    s2 = f * f
    G0 = _G_hi(0.0, x_w, ws, ds, sig)
    F0 = _F_lo(0.0, x_b, d)
    if G0 > F0 + EPS_DT:
        return False, G0 - F0
    mu_hi = _mu_hi(x_w, ws, ds, sig)
    mu_lo = mu_hi
    while True:
        mu_lo *= 0.25
        if mu_lo < 1e-12 * mu_hi:
            return False, G0 - _F_lo(0.0, x_b, d)
        if _F_lo(s2 * mu_lo, x_b, d) + EPS_DT >= G0:
            break
    n = int(math.ceil(math.log(mu_hi / mu_lo) / math.log(ratio))) + 1
    grid = list(mu_lo * ratio ** np.arange(n))
    gc, fc = {}, {}

    def g(m):
        if m not in gc:
            gc[m] = _G_hi(m, x_w, ws, ds, sig)
        return gc[m]

    def fl(m):
        if m not in fc:
            fc[m] = _F_lo(s2 * m, x_b, d)
        return fc[m]
    worst = -1.0
    stack = [(grid[i], grid[i + 1], 0) for i in range(len(grid) - 1)]
    while stack:
        a, b, dep = stack.pop()
        v = g(a) - (fl(b) + EPS_DT)
        if v <= 0.0:
            worst = max(worst, v)
            continue
        if dep >= max_depth:
            return False, v
        m = 0.5 * (a + b)
        stack += [(a, m, dep + 1), (m, b, dep + 1)]
    return True, worst


def _f_search(x_w, ws, ds, sig, x_b, d, n=160):
    """Float estimate of the largest f: f^2 = min_mu F^-1(G(mu)) / mu (scipy ncx2), mu over the detection range."""
    lam_w = lambda mu: [s * mu for s in sig]   # noqa: E731
    mu_hi = _mu_hi(x_w, ws, ds, sig)
    best = 1.0
    for mu in np.geomspace(mu_hi * 1e-4, mu_hi, n):
        Gm = _miss_lohi(x_w, ws, ds, lam_w(mu))[1]
        if Gm <= 1e-13 or Gm >= 1.0 - 1e-15:
            continue
        # smallest lam with F(lam) <= Gm  (F decreasing)
        lo, hi = 0.0, mu * 4.0 + 50.0
        while _F_float(hi, x_b, d) > Gm:
            hi *= 2.0
        for _ in range(60):
            m = 0.5 * (lo + hi)
            if _F_float(m, x_b, d) > Gm:
                lo = m
            else:
                hi = m
        best = min(best, hi / mu)
    return math.sqrt(max(0.0, best))


def _groups_pass(x_w, ws, ds, cells, idx, x_b, d, f, stats):
    """True if (DT) at f holds on every cell in idx: the componentwise minimum of the cells' share bounds is a valid
    share bound for all of them (G decreases in every share), so a passing group certifies all its cells; a failing
    group is split in two until single cells."""
    smin = [min(cells[i][1][l] for i in idx) for l in range(len(ws))]
    stats["dt"] += 1
    if dt_holds(x_w, ws, ds, smin, x_b, d, f, ratio=1.2)[0]:
        return True
    if len(idx) == 1:
        return False
    h = len(idx) // 2
    return (_groups_pass(x_w, ws, ds, cells, idx[:h], x_b, d, f, stats)
            and _groups_pass(x_w, ws, ds, cells, idx[h:], x_b, d, f, stats))


def cells_factor(x_w, ws, ds, cells, x_b, d, n_th=32, tol=2e-4, f_floor=0.5):
    """Largest certified f <= 1 with (DT) on every orientation cell (shares = the cell's lower bounds).  The float
    estimate is the minimum of _f_search over the theta sectors (componentwise minimum over eps); the certified check
    runs the adaptive group test of _groups_pass on the sectors (cells eps-major within a sector), lowering f in tol
    steps on failure.  Returns (f, record)."""
    n_eps = len(cells) // n_th
    sectors = [[i * n_th + j for i in range(n_eps)] for j in range(n_th)]
    est = []
    for sec in sectors:
        smin = [min(cells[i][1][l] for i in sec) for l in range(len(ws))]
        est.append(min(1.0, _f_search(x_w, ws, ds, smin, x_b, d, n=24)))
    f = min(est) * (1.0 - tol)
    order = np.argsort(est)
    stats = {"dt": 0}
    for _ in range(40):
        if f < f_floor:
            return 0.0, {"est": est, **stats}
        if all(_groups_pass(x_w, ws, ds, cells, sectors[j], x_b, d, f, stats) for j in order):
            return f, {"est": est, **stats}
        f *= (1.0 - 4.0 * tol)
    return 0.0, {"est": est, **stats}


def stage_factor(x_w, ws, ds, sig, x_b, d, tol=2e-4):
    """Largest certified f in (0, 1] for one stage (0.0 if none >= 0.5)."""
    if dt_holds(x_w, ws, ds, sig, x_b, d, 1.0)[0]:
        return 1.0
    f0 = min(1.0, _f_search(x_w, ws, ds, sig, x_b, d))
    f = f0 * (1.0 - tol)
    for _ in range(40):
        if f < 0.5:
            return 0.0
        if dt_holds(x_w, ws, ds, sig, x_b, d, f)[0]:
            return f
        f *= (1.0 - 4.0 * tol)
    return 0.0


# ------------------------------------------------------------------------------------------------ the certificate
def base_plan(plan_w):
    """The base plan of a weighted plan: term_weight removed, thresholds / q_t restored from meta.weightfix."""
    import copy
    wf = (plan_w.get("meta") or {}).get("weightfix")
    if not wf:
        raise ValueError("weighted plan without meta.weightfix (antenna_keep.mark_weights records the base thresholds)")
    p = copy.deepcopy(plan_w)
    for sp in p["spectra"]:
        sp.pop("term_weight", None)
    for k_s, rec in wf["base"].items():
        sel = p["stages"][int(k_s)]["select"]
        sel["x"] = rec["x"]
        for key in ("q_t", "adapt_dof"):
            sel.pop(key, None)
        if rec.get("q_t") is not None:
            sel["q_t"] = rec["q_t"]
    p["meta"] = {kk: vv for kk, vv in (p.get("meta") or {}).items() if kk != "weightfix"}
    return p


def dominance(plan_w, layout, lib=None, plan_b=None, n_eps=8, n_th=32):
    """Per-stage dominance-transfer factors of the adapted weighted plan vs its adapted base plan on the tile geometry
    layout['exec_geom'].  Returns {'factor', 'stages': [...], 'rule'}."""
    geom = layout.get("exec_geom") if isinstance(layout, dict) else None
    if not isinstance(geom, dict):
        raise ValueError("weighted gap certificate needs data_layout['exec_geom'] (gapseg.executor_geometry)")
    L = _clib(lib)
    pw = _gs.adapt_plan(plan_w, frac=0.0)
    pb = _gs.adapt_plan(plan_b if plan_b is not None else base_plan(plan_w), frac=0.0)
    recs = []
    fac = 1.0
    for k, (sw, sb) in enumerate(zip(pw["stages"], pb["stages"])):
        spw = _gs._provider(pw, sw["spectra"])
        weighted = bool(spw.get("term_weight"))
        rec = {"k": k, "weighted": weighted}
        if _gs.is_power_provider(spw):
            lvw = stage_levels(pw, k, geom, forms=weighted)
            d = int(sum(lvw["ds"]))
            x_w = tile_threshold(pw, k, (lvw["ws"], lvw["ds"]), L)
            x_b = tile_threshold(pb, k, ([1.0], [d]), L)
        else:
            d = None
            x_w = float(np.float32(sw["select"]["x"]))
            x_b = float(np.float32(sb["select"]["x"]))
        rec.update({"x_w": x_w, "x_b": x_b, "dof_act": d})
        if not weighted:
            # same statistic on the same data: f = 1 iff W's tile threshold <= B's; else chi2 vs chi2 (r = 1)
            if x_w <= x_b:
                f = 1.0
            else:
                f = stage_factor(x_w, [1.0], [d or int(sw["select"].get("dof", 4 * int(sw["N"])))], [1.0 - 1e-15],
                                 x_b, d or int(sb["select"].get("dof", 4 * int(sb["N"]))))
            rec["f"] = f
        else:
            sig = level_shares(lvw["Q"])
            q_t = float(sw["select"].get("q_t") or 0.0)
            if sw["select"].get("adapt_dof") and d < int(sw["select"].get("dof", 4 * int(sw["N"]))):
                tail = _wc.null_sf_upper(x_w, lvw["ws"], lvw["ds"])
                rec["tail_arb"] = tail
                if not tail <= q_t * (1.0 + 1e-12):
                    raise ArithmeticError(f"stage {k}: executor tile threshold {x_w} has arb tail {tail} > q_t {q_t}")
            # every-orientation shares first (one DT); if that does not certify f = 1, orientation cells
            if dt_holds(x_w, lvw["ws"], lvw["ds"], sig, x_b, d, 1.0)[0]:
                f, n_cells, f_est_min = 1.0, 1, 1.0
            else:
                cells = orientation_cells(lvw["Q"], n_eps=n_eps, n_th=n_th)
                f, crec = cells_factor(x_w, lvw["ws"], lvw["ds"], cells, x_b, d, n_th=n_th)
                n_cells, f_est_min = len(cells), float(min(crec["est"]))
                rec["n_dt"] = crec["dt"]
            rec.update({"ws": lvw["ws"], "ds": lvw["ds"], "n_terms": lvw["n_terms"], "sigma": sig,
                        "sigma_sum": float(sum(sig)), "q_t": q_t, "f": f, "n_cells": n_cells,
                        "f_est_min": f_est_min})
        fac = min(fac, rec["f"])
        recs.append(rec)
    return {"factor": fac, "stages": recs, "version": VERSION,
            "rule": "dominance transfer weighted vs base plan (both adapt_dof) on the same tile data: weighted-chi2 law "
                    "of the active levels, level shares bounded per orientation cell (eps, 4 psi); f <= 1"}
