# SPDX-License-Identifier: GPL-3.0-or-later
"""Laws of the COH_SEGCOMB block statistic combine.stat = "lmax2" (src/combine/coh_segcomb.c).

Statistic. Per block b the kernel whitens the (Fa, Fb) amplitudes, w_b = sqrt(2) M_b^{-1/2} (Fa, Fb)_b with
M_b = [[A, C], [C, B]] (so |w_b|^2 = 2F_b), and returns lmax2 = lambda_max(W), W = sum_{b < n} w_b w_b^H (2 x 2
Hermitian). It keeps the polarisation shared by all blocks (Cutler's phase-relaxed idea in square-law form, L37).

Null law (exact). Under Gaussian noise w_b ~ CN(0, 2 I_2) independently, so W / 2 ~ CW_2(n, I) and (Khatri 1964)
P(lambda_max(W/2) <= y) = n P(n-1, y) P(n+1, y) - (n-1) P(n, y)^2 (P regularised lower gamma). With Q = 1 - P and
pois(k; y) = e^-y y^k / k!, the survival function in 2F units x = 2 y is

    S_n(x) = 2 Q(n, y) + (y - n) pois(n - 1; y) - n Q(n - 1, y) Q(n + 1, y) + (n - 1) Q(n, y)^2,

evaluated here in arb (`arb_sf`) for the certificate and in floats for the planner. One block (n = 1): lmax2 = 2F.

Detection (projection bound). For any fixed unit u in C^2, lambda_max(W) >= u^H W u = sum_b |u^H w_b|^2, and
u^H w_b ~ CN(u^H mu_b, 2): u^H W u ~ ncx2_{2n}(sum_b |u^H mu_b|^2). The signal mean is mu_b = e^{i phi_b} a_b v_b with
v_b = M_b^{1/2} h (h: the source's complex amplitude vector, a_b >= 0 the block's retained amplitude, phi_b free).
Hence sum_b |u^H mu_b|^2 >= kappa sum_b |mu_b|^2 = kappa lambda_2F with kappa = min_b cos^2(u, v_b), independent of
the a_b and phi_b, i.e. of the template mismatch. So P(lmax2 >= x) >= P(ncx2_{2n}(kappa lambda) >= x): the stage enters
the ladder with dof 2n for the miss, the same non-centrality law scaled by kappa, and the exact tail S_n for the
false alarm. If all M_b are proportional, kappa = 1. `alignment_kappa` bounds kappa for a stage from the plan's
detectors and sky (analytic LAL-geometry antenna patterns, uniform duty, the convention of the ladder model), as
the minimum over the source orientation h and the sidereal phase of the stage start (grid + local refinement,
reduced by a margin).
"""
import math

import numpy as np

KAPPA_MARGIN = 2e-3     # subtracted from the numerical minimum of kappa (grid + refine resolution)


# ---------------------------------------------------------------------------------------------- null law
def sf(x, n):
    """P0(lmax2 >= x) for n blocks (float)."""
    from scipy import special, stats
    n = int(n)
    y = 0.5 * float(x)
    if n == 1:
        return float(special.gammaincc(2, y))           # 2F ~ chi2_4
    Q = lambda a: special.gammaincc(a, y)              # noqa: E731
    v = 2 * Q(n) + (y - n) * stats.poisson.pmf(n - 1, y) - n * Q(n - 1) * Q(n + 1) + (n - 1) * Q(n) ** 2
    return float(min(1.0, max(v, 0.0)))


def isf(q, n):
    """x with sf(x, n) = q (float, planner)."""
    from scipy import optimize
    n = int(n)
    lo, hi = 0.0, 2.0 * n + 20.0
    while sf(hi, n) > q:
        hi *= 1.5
    return float(optimize.brentq(lambda x: math.log(max(sf(x, n), 1e-320)) - math.log(q), lo, hi, xtol=1e-10))


def arb_sf(x, n):
    """S_n(x) as an arb ball (x: float or arb)."""
    from .cert import _flint
    fl = _flint()
    n = int(n)
    xa = x if isinstance(x, fl.arb) else fl.arb(float(x))
    y = xa / 2
    Q = lambda a: y.gamma_upper(fl.arb(a), regularized=1)    # noqa: E731
    if n == 1:
        return Q(2)
    pois = (-y).exp() * y ** (n - 1) / fl.arb(n).gamma()  # e^-y y^(n-1) / (n-1)!, Gamma(n) = (n-1)!
    return 2 * Q(n) + (y - n) * pois - n * Q(n - 1) * Q(n + 1) + (n - 1) * Q(n) * Q(n)


def tail_upper(x, n):
    """Certified upper bound (float) of P0(lmax2 >= x (1 - guard)) (the kernel's compare, prec.h R7)."""
    from .cert import arb_hi, x_eff
    return arb_hi(arb_sf(x_eff(x), n))


def stage_threshold(q, n, rel=1e-9):
    """Smallest float x (up to rel) with S_n(x (1 - guard)) <= q certified in arb."""
    from .cert import _flint, x_eff
    fl = _flint()
    target = fl.arb(float(q))
    x = isf(min(q, 0.5), n)
    while not (arb_sf(x_eff(x), n) < target):
        x *= 1.0 + 1e-6
    lo = x * (1.0 - 1e-3)
    while arb_sf(x_eff(lo), n) < target:
        lo *= 1.0 - 1e-3
    hi = x
    while hi - lo > rel * hi:
        mid = 0.5 * (lo + hi)
        if arb_sf(x_eff(mid), n) < target:
            hi = mid
        else:
            lo = mid
    return hi


def is_lmax2(stage):
    """True if a plan stage uses the lmax2 statistic (COH_SEGCOMB, combine.stat = 'lmax2')."""
    c = stage.get("combine", {})
    return c.get("kind") == "COH_SEGCOMB" and c.get("stat", "2f") == "lmax2"


# ---------------------------------------------------------------------------------------------- alignment
def _ab_series(detectors, ra, dec, t):
    """a(t), b(t) per detector (analytic LAL geometry, IAU 1982 GMST; vernier._data)."""
    from . import _data as dm
    leap = dm._gps_leap_seconds(float(np.mean(t)))
    days_ut = ((t - leap) - 630763200.0) / 86400.0
    tu = days_ut / 36525.0
    gmst = np.deg2rad(np.mod(280.46061837 + 360.98564736629 * days_ut + 0.000387933 * tu * tu
                             - (tu ** 3) / 38710000.0, 360.0))
    gha = gmst - float(ra)
    cg, sg = np.cos(gha), np.sin(gha)
    cd, sd = math.cos(dec), math.sin(dec)
    vx = np.stack([sg, cg, np.zeros_like(gha)], axis=-1)
    vy = np.stack([-sd * cg, sd * sg, np.full_like(gha, cd)], axis=-1)
    out = []
    for det in detectors:
        lat, lon, _el, xaz, yaz, xalt, yalt = dm._ANALYTIC_DETECTORS.get(det, dm._ANALYTIC_DEFAULT_DETECTOR)
        D = dm._detector_response_tensor(lat, lon, xaz, yaz, xalt, yalt)
        xd, yd = vx @ D, vy @ D
        out.append((np.sum(xd * vx, -1) - np.sum(yd * vy, -1), -2.0 * np.sum(xd * vy, -1)))
    return out


def block_matrices(detectors, ra, dec, t0, T, n, dt=600.0):
    """M_b = sum_det sum_{t in block b} [[a^2, ab], [ab, b^2]] dt for n consecutive blocks of length T from t0."""
    t = t0 + dt * (np.arange(int(round(n * T / dt))) + 0.5)
    ab = _ab_series(detectors, ra, dec, t)
    blk = np.minimum((np.arange(t.size) * dt / T).astype(int), n - 1)
    M = np.zeros((n, 2, 2))
    for a, b in ab:
        M[:, 0, 0] += np.bincount(blk, a * a, n)
        M[:, 1, 1] += np.bincount(blk, b * b, n)
        M[:, 0, 1] += np.bincount(blk, a * b, n)
    M[:, 1, 0] = M[:, 0, 1]
    return M * dt


def _sqrtm2(M):
    """Symmetric square roots of 2 x 2 SPD matrices (n, 2, 2)."""
    A, B, C = M[:, 0, 0], M[:, 1, 1], M[:, 0, 1]
    s = np.sqrt(np.maximum(A * B - C * C, 0.0))
    t = np.sqrt(A + B + 2 * s)
    R = np.empty_like(M)
    R[:, 0, 0], R[:, 1, 1] = (A + s) / t, (B + s) / t
    R[:, 0, 1] = R[:, 1, 0] = C / t
    return R


def _kappa_h(R, h):
    """min_b cos^2(u, v_b), v_b = R_b h, u the principal direction of sum_b v_b v_b^H / |v_b|^2."""
    v = R @ h                                            # (n, 2) complex
    v = v / np.linalg.norm(v, axis=1, keepdims=True)
    S = np.einsum("bi,bj->ij", v, v.conj())
    _w, U = np.linalg.eigh(S)
    u = U[:, -1]
    return float(np.min(np.abs(v @ u.conj()) ** 2))


def alignment_kappa(detectors, ra, dec, T, n, t_mid=0.0, n_phase=12, n_theta=19, n_phi=36):
    """Lower bound of kappa for a stage of n blocks of length T (s): minimum over the source orientation h and the
    sidereal phase of the start (n_phase offsets over one sidereal day), grid + Nelder-Mead refinement, minus
    KAPPA_MARGIN. t_mid: GPS time of the span centre (sets the epoch only)."""
    from scipy import optimize
    if n <= 1:
        return 1.0
    sid = 86164.0905
    worst = 1.0
    for ip in range(n_phase):
        t0 = t_mid - 0.5 * n * T + sid * ip / n_phase
        R = _sqrtm2(block_matrices(detectors, ra, dec, t0, T, n))
        f = lambda p: _kappa_h(R, np.array([math.cos(p[0]), math.sin(p[0]) * np.exp(1j * p[1])]))  # noqa: E731
        best = (2.0, None)
        for th in np.linspace(0.0, 0.5 * math.pi, n_theta):
            for ph in np.linspace(0.0, 2 * math.pi, n_phi, endpoint=False):
                v = f((th, ph))
                if v < best[0]:
                    best = (v, (th, ph))
        r = optimize.minimize(f, best[1], method="Nelder-Mead", options={"xatol": 1e-4, "fatol": 1e-7})
        worst = min(worst, best[0], float(r.fun))
    return max(0.0, worst - KAPPA_MARGIN)


_KAPPA_CACHE = {}


def plan_kappas(plan):
    """{k: kappa_k} for the plan's lmax2 stages (detectors from plan.data, sky from plan.box.sky); cached."""
    out = {}
    det = plan.get("data", {}).get("detectors") or ["H1", "L1"]
    det = [d if isinstance(d, str) else d.get("name", "H1") for d in det]
    sky = plan["box"].get("sky", {})
    ra, dec = float(sky.get("ra", 0.0)), float(sky.get("dec", 0.0))
    t_ref = float(plan["box"].get("ref_time_gps", 1.0e9))
    for k, st in enumerate(plan["stages"]):
        if is_lmax2(st):
            key = (tuple(det), ra, dec, float(st["T"]), int(st["N"]), t_ref)
            if key not in _KAPPA_CACHE:
                _KAPPA_CACHE[key] = alignment_kappa(det, ra, dec, float(st["T"]), int(st["N"]), t_mid=t_ref)
            out[k] = _KAPPA_CACHE[key]
    return out


# ---------------------------------------------------------------------------------------------- planner option
def to_lmax2(plan, k, G=None, alpha=None, conform=True):
    """Planner option (statistic per stage): switch COH_SEGCOMB stage k (N > 1, not final) to combine.stat = 'lmax2'
    in place, optionally re-blocked to G fine segments per block (N' = N G0 / G, T' = T G / G0, L unchanged), with
    the certified threshold x = stage_threshold(select.q, N') at the stage's per-template false alarm. fftgrid
    children banks with explicit steps get the metric-matched steps of the new T (planner_shapes); windows, child
    bounds, the final threshold and caps are re-conformed (planner_shapes.conform_plan). Returns the plan."""
    from . import planner_shapes as ps
    st = plan["stages"][k]
    if st["combine"]["kind"] != "COH_SEGCOMB" or k == len(plan["stages"]) - 1:
        raise ValueError(f"stage {k}: lmax2 needs an intermediate COH_SEGCOMB stage")
    if G is not None and int(G) != int(st["combine"]["G"]):
        G0, G1 = int(st["combine"]["G"]), int(G)
        N1 = int(st["N"]) * G0 // G1
        if N1 * G1 != int(st["N"]) * G0:
            raise ValueError(f"stage {k}: N G = {int(st['N']) * G0} fine segments are not a multiple of G = {G1}")
        st["T"] = float(st["T"]) * G1 / G0
        st["N"] = N1
        st["combine"]["G"] = G1
        st["select"]["dof"] = 4 * N1
        b = st["bank"]
        if b.get("enclosure") == "rect_window" and "step" in b:
            sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
            stp, _, _ = ps._coherent_fftgrid_step(st["T"], int(sp.get("P", 2)), plan["box"], L=float(st["L"]), N=N1)
            b["step"] = [float(v) for v in stp]
        for j in (k, k + 1):                     # windows re-sized exactly by conform_windows
            bj = plan["stages"][j]["bank"]
            if bj.get("enclosure") == "rect_window" and bj.get("win") and not any(isinstance(w, (list, tuple)) for w in bj["win"]):
                bj["win"] = [1 if int(w) > 0 else 0 for w in bj["win"]]
            if bj.get("enclosure") in ("minkowski_ellipsoid", "exact_cell"):
                bj["m_max"] = 1                  # conform_children raises it to the twin's bound for every shift
    st["combine"]["stat"] = "lmax2"
    q = float(st["select"].get("q") or sf(float(st["select"]["x"]), int(st["N"])))
    st["select"]["x"] = float(stage_threshold(q, int(st["N"])))
    if conform:
        ps.conform_plan(plan, alpha=alpha, size_final=True)
    return plan
