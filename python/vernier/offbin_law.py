# SPDX-License-Identifier: GPL-3.0-or-later
"""Joint orientation x frequency-offset law of per-detector power stages (off-bin shift law).

Problem.  A per-detector power provider (``fft_seg``, ``sc_a``, ``dib``, ``h4``, ``antenna: per_detector``) sums each
detector's coherent power with no a(t), b(t) demodulation.  For a source with JKS amplitude pair v (complex,
v = R(2 psi) (A+, -i Ax)) the signal in detector X is A_X(t) e^{i Phi(t)} with the complex antenna amplitude
A_X(t) = (a_X(t), b_X(t)) . v.  Unless the source is linearly polarised, arg A_X(t) rotates over the segment (for a
circularly polarised source the polarisation frame turns with the Earth: up to ~2 / sidereal day), which acts like a
frequency shift of up to delta ~ 2 T_seg / T_sid bins.  The certificate's laws charge the PRODUCT
rho(c, psi) x W(x) (am_capture's bin-centre AM ratio times the family's nominal offset capture W of a constant-antenna
signal).  That product is not a bound: at offset x the true stage power is v^H NM(x) v,

    NM(x, y) = sum_{s,X} h h^H / sum_j |w_j|^2,   h = sum_j (a_X, b_X)(tau_j) w_j e^{2 pi i (x u_j + y u_j^2 / 2)},

(window w of the provider, u_j = j/N - 1/2, residual chirp y), and for the worse of the two mirror sources (c, -c)
it is far below rho W(x) off the bin centre (n3-cert-000, sc_a 11.3 ks: 0.66 at x = 1/4 bin).

Identity used below (exact): v^H NM v / (A+^2 + Ax^2) = [tr(Re NM)/2 + eps X_ReNM(4 psi)] + eta(c) Im(NM_12) with
eps^2 + eta^2 = 1; c -> -c flips eta, so the mirror pair (c, psi), (-c, psi) sees Re NM on average and Re NM -+ the
Im term individually (P_{-c}(x, y) = v^H conj(NM(x, y)) v).

Law (SHIFT law, used by the certificate).  Per stage, numbers kappa_1, delta (and kappa_2) such that for EVERY complex
v (a superset of the physical orientations), every |x| <= X_MAX and every |y| <= Y_MAX:

    v^H NM(x, y) v  >=  kappa_1 v^T Q v  W_y(|x| + delta) / sinc^2(delta)               (S1, worse member)
    v^H Re NM(x, y) v  >=  kappa_2 [v^T Q v  W_y(|x|) - eps v^T M v]   for |x| <= r_cut2  (S2, mirror pair mean)

Q = am_capture's bin-centre matrix (rectangular window, x = y = 0); W_y(r) = min over +-r of the provider window's
capture of a constant-antenna signal at offset r and chirp y (|sum_j w_j e^{2 pi i (r u_j + y u_j^2/2)}|^2 /
(N sum |w|^2)); sinc^2(delta) = the rectangular-window capture at delta (the bin-centre loss that rho already charges
for a pure shift).  In the pure-shift model A(t) = A0 e^{2 pi i delta_0 u} (|delta_0| <= delta) S1 holds with
kappa_1 = 1: the true power is |A0|^2 W_y(x + delta_0) and rho = |A0|^2 sinc^2(delta_0).  kappa_1 < 1 absorbs the
non-shift part (amplitude modulation, phase curvature) and is evaluated, not assumed.

A family certifier applies S1 by replacing its per-segment nominal capture table W_fam(r) (r = |offset| in bins) by

    W_1(r) = min( W_fam(r), W_fam(r + delta) ),  0 for r >= r_cut                     (shifted table)

and the stage's psi-cell factors rho_ij by min(1, (kappa_1 rho_ij - eps) / sinc^2(delta)) (psi_scale).  Sound because W_fam(r) <= W_y(r) for the family's chirp
range (the family table is a lower bound of the window-chirp capture) and W_fam is nonincreasing, so the true
per-segment power of the worse member is >= kappa_1 rho W_1(|x|) for every per-segment offset x (equal segment weights:
the stage-average response, the convention under which rho itself is applied).  Optionally (pair-Jensen), a family
that sums stage misses before clipping may charge each PD stage 1/2 [F(lam with S1) + F(lam with S2)] (S2: original
table cut at r_cut2, psi factors kappa_2 rho - eps): for the mirror
pair, min(lam+, lam-) obeys S1 and max(lam+, lam-) >= (lam+ + lam-)/2 obeys S2; F is nonincreasing, and with the
clipped union bound max(0, 1 - sum_k beta_k) (convex) the pair average is >= the value at the averaged misses.

Beyond X_MAX: every family table is a nonincreasing step function of r with W_fam(r) <= W_y(r); X_MAX = 1.25 bins
covers the first null of every provider window used (W_y(1) ~ 0 for the rectangular window; the shifted table is 0
there), so offsets beyond X_MAX get no credit from W_1 (cells whose shifted value is below REF_FLOOR get none).

Numerics: exact JKS patterns (vernier._data), executor segments (gap_law.stage_segments), N_EVAL midpoint samples per
segment, x grid step H_X (1/64 bin), y in {-Y_MAX, 0, +Y_MAX}; generalised eigenvalues in float64; the grid minimum
is lowered by a Lipschitz margin (largest finite-difference slope of the ratio between grid points x h/2) and by
ABS_MARGIN.  Gap layouts: not covered (gap_law falls back); figures and atlas are gap-free.
"""
import math

import numpy as np

X_MAX = 1.25
H_X = 1.0 / 64.0
Y_MAX = 1.0
ABS_MARGIN = 1.0e-3
KAPPA_TARGET = 0.99
PAIR_TARGET = 0.98      # mirror-pair term: largest cut r_cut2 on R_CUT_GRID_WIDE with kappa_2 >= this
DELTA_GRID = tuple(round(0.005 * i, 3) for i in range(0, 121))      # 0 .. 0.6 bin
REF_FLOOR = 1.0e-4      # cells whose shifted credit is below this get none (kappa is not checked there)
LAW_TAG = "offbin_shift/1"
NOT_CERTIFIABLE = ("per-detector power stage: the twins laws charge rho(bin centre) x nominal offset capture, which is "
                   "not a joint orientation x offset bound (offbin_law.py); certify through the family "
                   "certifier with the shift law (atlas row law) or set VERNIER_OFFBIN=off for audits only")


class NotCertifiable(NotImplementedError):
    """A per-detector power stage reached the generic twins path (no shift-law table to apply)."""
_CACHE = {}


def _sinc2(x):
    x = np.asarray(x, dtype=float)
    return np.where(np.abs(x) < 1e-12, 1.0, (np.sin(np.pi * x) / (np.pi * np.where(x == 0, 1, x))) ** 2)


def windows(sp, N):
    """[(name, w, base offset)] of the provider's outputs (sc_a: integer-bin and half-bin SC-A filters at fd = 0)."""
    from .twins_spectra import sc_a_taps, sc_a_windows, sc_a_r_rule
    if sp["kind"] == "sc_a":
        R = int(sp.get("sc_R", 0) or 0) or sc_a_r_rule(0.0, 0, 0.0)
        g, h = sc_a_taps(N, 0.0, R)
        Wb, Wh = sc_a_windows(N, g, h)
        return [("bin", Wb, 0.0), ("half", Wh, 0.5)]
    u = (np.arange(N) + 0.5) / N - 0.5
    if sp["kind"] == "dib":         # DIB_DET: half bin = (X_k + X_k+1) / sqrt 2 of midpoint-referenced bins
        return [("bin", np.ones(N, complex), 0.0), ("half", (math.sqrt(2.0) * np.cos(np.pi * u)).astype(complex), 0.0)]
    if sp["kind"] == "h4":          # H4_DET: (-1, 3, 3, -1) / sqrt 20 on bins k-1 .. k+2
        w = (6.0 * np.cos(np.pi * u) - 2.0 * np.cos(3.0 * np.pi * u)) / math.sqrt(20.0)
        return [("bin", np.ones(N, complex), 0.0), ("half", w.astype(complex), 0.0)]
    return [("rect", np.ones(N, complex), 0.0)]


def _pencil_min(A, B):
    L = np.linalg.cholesky(B)
    Li = np.linalg.inv(L)
    C = Li @ A @ Li.conj().T
    return float(np.linalg.eigvalsh(0.5 * (C + C.conj().T))[0])


def _pencil_min_vec(A, B):
    """smallest generalised eigenvalues of Hermitian A[..., 2, 2] vs one Hermitian B > 0 (2x2), vectorised."""
    L = np.linalg.cholesky(B)
    Li = np.linalg.inv(L)
    C = Li[None] @ A @ Li.conj().T[None]
    C = 0.5 * (C + np.conj(np.swapaxes(C, -1, -2)))
    return np.linalg.eigvalsh(C)[..., 0]


def stage_tables(plan, k, n_eval=None, x_max=X_MAX, h_x=H_X, y_max=Y_MAX):
    """Grid tables of stage k: xs, ys, per window: W[y, x] (constant-antenna capture), Lw[y, x] = lambda_min(NM, Q),
    Lp[y, x] = lambda_min(Re NM, Q); plus segment / N_eval info.  None if the stage is not per-detector power."""
    from . import am_capture as AM, gap_law as GL
    from .antenna_ab import _patterns, _eval_ab
    sp = AM.stage_provider(plan, k)
    if sp is None or not AM.is_per_detector_power(sp):
        return None
    segs = GL.stage_segments(plan, k)
    sky = plan["box"]["sky"]
    dets = list(plan["data"].get("detectors") or ("H1", "L1"))
    T = float(segs[0][1]) - float(segs[0][0])
    N = int(n_eval or min(512, max(128, 2 ** math.ceil(math.log2(max(T, 1.0) / 40.0)))))
    j = np.arange(N, dtype=float)
    u = (j + 0.5) / N - 0.5
    pats = _patterns(dets, float(sky["ra"]), float(sky["dec"]), segs[0][0], segs[-1][1])
    AB = []
    Q = np.zeros((2, 2))
    M = np.zeros((2, 2))
    for seg in segs:
        lo, hi = float(seg[0]), float(seg[1])
        tau = lo + (hi - lo) * (j + 0.5) / N
        abX = [np.stack(_eval_ab(pats[X], tau), 1) for X in dets]
        AB.append(abX)
        for ab in abX:
            S = ab.sum(0)
            Q += np.outer(S, S) / N
            M += ab.T @ ab
    nx = int(round(x_max / h_x))
    xs = np.arange(-nx, nx + 1) * h_x
    ys = np.array([-y_max, 0.0, y_max]) if y_max > 0 else np.array([0.0])
    out = {"kind": sp["kind"], "T_seg": float(sp["T_seg"]), "n_seg": len(segs), "N_eval": N, "xs": xs, "ys": ys,
           "Q": Q, "M": M, "win": {}}
    for name, w, sh in windows(sp, N):
        ns = float(np.sum(np.abs(w) ** 2))
        Wt = np.zeros((ys.size, xs.size))
        NMa = np.zeros((ys.size, xs.size, 2, 2), complex)
        for iy, y in enumerate(ys):
            PH = np.exp(2j * np.pi * (np.outer(xs + sh, u) + 0.5 * y * u[None, :] ** 2)) * w[None, :]
            Wt[iy] = np.abs(PH.sum(1)) ** 2 / (N * ns)
            NM = np.zeros((xs.size, 2, 2), complex)
            for abX in AB:
                for ab in abX:
                    hv = PH @ ab
                    NM += np.einsum("xi,xj->xij", hv, hv.conj()) / ns
            NMa[iy] = NM
        Wsym = np.minimum(Wt, Wt[:, ::-1])          # min over +-r
        pos = xs >= 0
        env = np.minimum.accumulate(Wsym[:, pos], axis=1)   # nonincreasing envelope in r = |x| (family tables are)
        Wenv = np.empty_like(Wsym)
        Wenv[:, pos] = env
        Wenv[:, ~pos] = env[:, 1:][:, ::-1]
        out["win"][name] = {"W": Wenv, "NM": NMa}
    return out


def _interval_min(r, ok):
    """lower bound of a smooth ratio over the grid intervals where both ends are valid: min of the end values minus
    |second difference| / 4 (chord error h^2 |r''| / 8, doubled); +inf where nothing is valid."""
    r = np.asarray(r, dtype=float).copy()
    if not ok.any():
        return math.inf
    idx = np.where(ok)[0]
    r[~ok] = np.interp(np.where(~ok)[0], idx, r[idx])          # edge-pad invalid points (no fake curvature)
    d2 = np.zeros_like(r)
    d2[1:-1] = np.abs(r[2:] - 2.0 * r[1:-1] + r[:-2])
    d2[0], d2[-1] = d2[1], d2[-2]
    lo = np.minimum(r[:-1], r[1:]) - 0.25 * np.maximum(d2[:-1], d2[1:])
    v = ok[:-1] & ok[1:] & np.isfinite(lo)
    return float(lo[v].min()) if v.any() else math.inf


EPS_REG = 1.0e-3        # law: rho_ij -> kappa rho_ij - eps (orientations with rho < eps get no credit)
EPS_GRID = (1.0e-3, 3.0e-3, 1.0e-2, 3.0e-2, 0.1)   # eps searched when kappa_1 >= KAPPA_TARGET is not reachable


def kappa_rows(tab, delta, ref_floor=REF_FLOOR, eps=EPS_REG):
    """per window and y row: (ratio arrays r1, r2 over x, valid masks) for shift delta:
    r1 = lambda_min(NM / ref + eps M, Q) with ref = W_y(|x| + delta) / sinc^2(delta)    (S1 with regularisation)
    r2 = lambda_min(Re NM / W_y(|x|) + eps M, Q)                                        (S2)
    so that true >= ref (r1 Q - eps M) and pair mean >= W (r2 Q - eps M) as quadratic forms (M normalised like Q)."""
    xs = tab["xs"]
    pos = xs >= 0
    s2 = float(_sinc2(delta))
    Q = tab["Q"].astype(complex)
    Me = eps * tab["M"].astype(complex)
    rows = []
    for wv in tab["win"].values():
        W, NM = wv["W"], wv["NM"]
        for iy in range(W.shape[0]):
            ref = np.interp(np.abs(xs) + delta, xs[pos], W[iy][pos], right=0.0) / s2
            ok1 = ref >= ref_floor
            r1 = _pencil_min_vec(NM[iy] / np.where(ok1, ref, 1.0)[:, None, None] + Me[None], Q)
            ok2 = W[iy] >= ref_floor
            r2 = _pencil_min_vec(NM[iy].real.astype(complex) / np.where(ok2, W[iy], 1.0)[:, None, None] + Me[None], Q)
            rows.append((r1, ok1, r2, ok2))
    return rows


def kappas(tab, delta, r_cut, rows=None, eps=EPS_REG):
    """(kappa_1, kappa_2) for offsets |x| <= r_cut (S1 / S2 with the EPS_REG term, margins included)."""
    xs = tab["xs"]
    inside = np.abs(xs) <= r_cut + 1e-12
    rows = rows if rows is not None else kappa_rows(tab, delta, eps=eps)
    k1, k2 = math.inf, math.inf
    for r1, ok1, r2, ok2 in rows:
        k1 = min(k1, _interval_min(r1, inside & ok1))
        k2 = min(k2, _interval_min(r2, inside & ok2))
    return min(1.0, k1 - ABS_MARGIN), min(1.0, k2 - ABS_MARGIN)


R_CUT_GRID = (0.5, 0.625, 0.75, 0.875, 1.0, 1.125, 1.25)
R_CUT_GRID_WIDE = (0.25, 0.375) + R_CUT_GRID
DELTA_GRID_WIDE = DELTA_GRID + tuple(round(0.6 + 0.02 * i, 3) for i in range(1, 21))     # fallback search to 1.0 bin


def _lost_area(tab, delta, r_cut):
    """credit lost by the shifted, cut table relative to the nominal one: integral over r in [0, X_MAX] of
    W(r) - W_1(r) for the y = 0 row of every window (proxy used only to choose (delta, r_cut))."""
    xs = tab["xs"]
    pos = xs >= 0
    r = xs[pos]
    iy = int(np.argmin(np.abs(tab["ys"])))
    tot = 0.0
    for wv in tab["win"].values():
        W = wv["W"][iy][pos]
        W1 = np.minimum(W, np.interp(r + delta, r, W, right=0.0) / float(_sinc2(delta)))
        W1 = np.where(r < r_cut, W1, 0.0)
        tot += float(np.sum(0.5 * ((W - W1)[1:] + (W - W1)[:-1]) * np.diff(r)))
    return tot


def _kept_area(tab, delta, r_cut, r_hi=0.5):
    """fraction of the nominal credit on r in [0, r_hi] (typical lineage offsets) kept by the shifted, cut table
    (y = 0 rows, summed over windows); selection proxy only."""
    xs = tab["xs"]
    pos = xs >= 0
    r = xs[pos]
    iy = int(np.argmin(np.abs(tab["ys"])))
    tot = 0.0
    for wv in tab["win"].values():
        W = wv["W"][iy][pos]
        W1 = np.minimum(W, np.interp(r + delta, r, W, right=0.0))
        W1 = np.where(r < r_cut, W1, 0.0)
        m = r <= r_hi + 1e-12
        a = float(np.sum(0.5 * (W[m][1:] + W[m][:-1]) * np.diff(r[m])))
        b = float(np.sum(0.5 * (W1[m][1:] + W1[m][:-1]) * np.diff(r[m])))
        tot += b / a if a > 0 else 0.0
    return tot


def stage_law(plan, k, target=KAPPA_TARGET, tab=None):
    """Off-bin shift law of stage k: {'delta', 'r_cut', 'kappa_1', 'kappa_2', ...} or None (not per-detector power).
    Among (delta, r_cut) on the grids with kappa_1 >= target (eps = EPS_REG), the pair losing the least nominal credit
    is taken; if none reaches the target (long segments: sidebands; single segments: near-null orientations), the
    (eps, delta, r_cut) on the wide grids maximising (kappa_1 - eps) x kept nominal credit (any choice is sound; it
    only affects depth)."""
    from . import gap_law as GL
    segs = tuple((float(a), float(b)) for a, b, *_ in GL.stage_segments(plan, k))
    sky = plan["box"]["sky"]
    sp = {s["id"]: s for s in plan["spectra"]}.get(plan["stages"][k].get("spectra"))
    key = (segs, float(sky["ra"]), float(sky["dec"]), tuple(plan["data"].get("detectors") or ()),
           None if sp is None else (sp.get("kind"), sp.get("sc_R"), sp.get("antenna"), sp.get("emit")))
    if key in _CACHE:
        return _CACHE[key]
    tab = tab or stage_tables(plan, k)
    if tab is None:
        _CACHE[key] = None
        return None
    best, fb = None, None
    for d in DELTA_GRID:
        rows = kappa_rows(tab, d)
        for rc in R_CUT_GRID:
            k1, k2 = kappas(tab, d, rc, rows)
            if k1 >= target:
                loss = _lost_area(tab, d, rc)
                if best is None or loss < best[4] - 1e-12:
                    best = (d, rc, k1, k2, loss, EPS_REG)
    if best is None:
        # target not reachable (long segments: sidebands; single segments: near-null orientations): maximise
        # (kappa_1 - eps) x kept nominal credit over eps, delta <= 1 bin, r_cut >= 1/4 (every choice is sound)
        for eps in EPS_GRID:
            for d in DELTA_GRID_WIDE:
                rows = kappa_rows(tab, d, eps=eps)
                for rc in R_CUT_GRID_WIDE:
                    k1, k2 = kappas(tab, d, rc, rows)
                    if k1 <= eps:
                        continue
                    score = (k1 - eps) * max(0.0, _kept_area(tab, d, rc))
                    if fb is None or score > fb[6] + 1e-12:
                        fb = (d, rc, k1, k2, _lost_area(tab, d, rc), eps, score)
        if fb is None:
            fb = (0.0, R_CUT_GRID_WIDE[0], 0.0, 0.0, 0.0, EPS_REG, 0.0)
        d, rc, k1, k2, loss, eps, _ = fb
    else:
        d, rc, k1, k2, loss, eps = best
    # mirror-pair term (S2, original table cut at r_cut2): kappa_2 does not depend on delta
    rows0 = kappa_rows(tab, 0.0, eps=eps)
    rc2, kp2 = R_CUT_GRID_WIDE[0], 0.0
    for rc_ in R_CUT_GRID_WIDE:
        k2_ = kappas(tab, 0.0, rc_, rows0)[1]
        if k2_ >= PAIR_TARGET:
            rc2, kp2 = rc_, k2_
    if kp2 == 0.0:
        rc2 = R_CUT_GRID_WIDE[0]
        kp2 = max(0.0, kappas(tab, 0.0, rc2, rows0)[1])
    rec = {"law": LAW_TAG, "k": k, "kind": tab["kind"], "T_seg": tab["T_seg"], "n_seg": tab["n_seg"],
           "delta": d, "r_cut": rc, "kappa_1": max(0.0, k1), "kappa_2_at_r_cut": max(0.0, k2), "lost_area": loss,
           "r_cut2": rc2, "kappa_2": kp2,
           "target_met": best is not None, "eps": eps, "y_max": Y_MAX, "N_eval": tab["N_eval"]}
    if len(_CACHE) > 256:
        _CACHE.clear()
    _CACHE[key] = rec
    return rec


def shift_cells(delta, hx):
    """number of table cells m = ceil(delta / hx) of the shift (cell i covers r in [i hx, (i+1) hx))."""
    return int(math.ceil(float(delta) / float(hx) - 1e-12))


def shifted_table(W_cells, hx, delta, r_cut=math.inf, floor=REF_FLOOR):
    """Step table W_1 of the shift law (UNNORMALISED form): cell i gets min(W[i], W[i + m]), m = shift_cells(delta, hx)
    (W nonincreasing step values: W[i + m] is the minimum of W over [i hx + delta, (i+1) hx + delta)); cells reaching
    past r_cut and cells whose shifted value is below floor x sinc^2(delta) get 0.  Used with psi_scale: the
    1 / sinc^2(delta) of S1 is carried by the psi factor, so W_1 is a plain lower bound of W(r + delta).  Works for
    squared-capture tables; for amplitude tables a (W = (a - zeta)^2) pass amplitudes with floor = 0 (min / shift
    commute with the monotone map a -> (a - zeta)_+^2)."""
    W = np.asarray(W_cells, dtype=float)
    m = shift_cells(delta, hx)
    sh = np.zeros_like(W)
    if m < W.shape[0]:
        sh[: W.shape[0] - m] = W[m:]
    out = np.minimum(W, sh)
    cut = (np.arange(W.shape[0]) + 1) * float(hx) > float(r_cut) + 1e-12
    out[cut] = 0.0
    if floor > 0:
        out[sh < floor * float(_sinc2(delta))] = 0.0
    return out


def psi_scale(rho, kappa_1, delta, eps=EPS_REG):
    """psi-cell factors of the shift law: min(1, (kappa_1 rho - eps) / sinc^2(delta)), clipped at 0 (S1 with the
    unnormalised shifted table: true >= W(|x| + delta) (kappa_1 rho - eps) / sinc^2(delta); capped at 1, no credit
    above the F-statistic)."""
    return np.clip((kappa_1 * np.asarray(rho, dtype=float) - eps) / float(_sinc2(delta)), 0.0, 1.0)


def plan_laws(plan):
    """[record] of every per-detector power stage of a plan."""
    out = []
    for k in range(len(plan["stages"])):
        rec = stage_law(plan, k)
        if rec is not None:
            out.append(rec)
    return out
