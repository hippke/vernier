# SPDX-License-Identifier: GPL-3.0-or-later
"""Antenna-weighted executed-geometry mismatch of metric-lattice (A3*) stages: `cross_ant/1` (COH_SEGCOMB, and INCOH_DIRECT
on a provider without per-segment shifts = groups of one segment) and `incoh_ant/1` (INCOH_DIRECT with per-segment random
bin / fd-column shifts, second half of the module).

C-4 bounds the mismatch of a stage by Minkowski, m <= (sqrt(mu t) + sigma_e)^2: lattice phase error A and provider
residual E (nearest bin, nearest fd column, one fdd column) fully aligned, uniform sample weights.  This law evaluates

    m = |A|^2 + 2 <A, E> + |E|^2      in the inner product of the F-statistic itself

on the stage the executor runs, with nothing averaged over E:

* RANDOM: only the per-box lattice shift.  The offset u of ANY fixed source to its nearest lattice point is uniform on the
  Voronoi cell of the executed lattice (bank.shift = uniform_cell; Lean GwReach.map_offset_unif).
* WORST CASE, separately for every u: the residual coordinates (eps_s, eta_s, zeta_s) in [-1/2, 1/2]^3 of every provider
  segment s, and the source polarisation.  The residuals are functions of u (the combiner reads the bin nearest to the
  TEMPLATE, which moves with the shift), so they must not be treated as fixed while u is averaged.

Weights.  A source with JKS amplitude pair v has the antenna-weighted sample power p_i = sum_det |a_i v_1 + b_i v_2|^2.
The coherent 2F of a group is the squared norm of a projection that contains the signal's own direction, hence >=
|sum_i p_i e^{i Phi_i}|^2 / sum_i p_i; with the semicoherent cos^2 law (Lean PruneTree.phase_loss_cos_sqrt, weights
v_g = P_g / P, w_{g,i} = p_i / P_g) the stage keeps >= cos^2(sqrt m), m = (1 / P) sum_i p_i (Phi_i - k_g)^2 for any group
constants k_g.  Normalising p = p(x, y) = (|a|^2 + |b|^2) / 2 + x (|a|^2 - |b|^2) / 2 + y a.b, (x, y) in the closed unit
disc (Stokes parameters of v; circular polarisation is the centre).

Suprema, all attained at vertices (Lean GwReach.CrossAnt):
* over the residual box: <E, E> + 2 <A, E> <= sum_s max over sign corners of <E, E>_s + sum_j sqrt(M sum_s <A, e_j>_s^2);
* over the disc: numerator convex, P linear and positive in (x, y): the ratio is quasiconvex, so it is <= its maximum
  over the vertices of a circumscribed regular polygon (N_POLY);
* over a small cube of offsets: the bound is convex in u, so it is <= its maximum over the 8 cube vertices.
The cubes tile the unit cube, a fundamental domain of the bcc lattice pair Z^3, Z^3 + 1/2; a cube that meets both Voronoi
cells takes the larger value.  Equal-weight cubes sorted by m and grouped (group value = group maximum) give the atoms.

lmax2 stages (lmax_law.py).  The block means are mu_b = M_b^{-1/2} X_b h with X_b = sum (a, b)(a, b)^T e^{i Phi}: along the block
direction v_b = M_b^{1/2} h they are the amplitudes bounded above (sum |.|^2 >= Lambda R, R = cos^2 sqrt m), and the
perpendicular parts obey sum |.|^2 <= Lambda (1 - R) (projections contract).  With kappa = min_b cos^2(u, v_b) the
projection u^H mu_b therefore keeps at least (sqrt(kappa R) - sqrt((1 - kappa)(1 - R)))_+^2 Lambda (Lean
GwReach.CrossAnt.lmax_perp).  plan_ladder_stages already scales L by kappa: `keep_lower` divides by it.

The metric of the atoms is the one of the executed segments (gap_law.stage_segments) while the cell is the one of the
executed lattice (metric at the decoder's t_centre), so a lattice built about another epoch than its segments is
charged its true mismatch (plan.c and the twin build every lattice about its stage's segments, gap_law.stage_centre, so
this factor is 1 up to the antenna weights).  `metric_alpha` is the same factor for the remaining metric-lattice stages
(coherent N = 1 banks): |A|^2 <= alpha mu t, so their laws hold with mu replaced by alpha mu.

Quadrature: Gauss-Legendre per segment (GL_PER_RAD nodes per radian of the 4 Omega antenna harmonic + GL_MIN); antenna
patterns from the 60-s analytic table; M_REL, M_ABS outward margins on m."""
import json
import math
import os

import numpy as np

LAW_TAG = "cross_ant/1"
N_POLY = 24
N_HALF = 20          # cubes per half axis of the unit cell
N_ATOMS = 500
GL_MIN = 24
GL_PER_RAD = 0.75
M_REL = 1.0e-3       # quadrature and the epoch offset of the executed (SSB) band-series grid: <= 300 s, alpha <= 1.0006
M_ABS = 1.0e-5
OMEGA = 2.0 * math.pi / 86164.0905
DEFAULT = LAW_TAG
_CACHE = {}
_CORNERS = np.array([(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)], float)


def enabled():
    """Law switch: VERNIER_CROSS_LAW = "cross_ant/1" | "c4"."""
    v = os.environ.get("VERNIER_CROSS_LAW", DEFAULT)
    if v not in (LAW_TAG, "c4"):
        raise ValueError(f"VERNIER_CROSS_LAW={v!r}: want {LAW_TAG!r} or 'c4'")
    return v == LAW_TAG


def applies(plan, k):
    """Stage k is a children A3* bank with an independent uniform cell shift, combined by COH_SEGCOMB from an
    unshifted complex fstat_seg provider, directed sky: the setting of the law."""
    st = plan["stages"][k]
    b = st["bank"]
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    cmb = st["combine"]["kind"]
    base = (b.get("lattice", b.get("kind")) == "a3star" and b.get("shift") == "uniform_cell" and sp.get("kind") == "fstat_seg"
            and sp.get("subbin_shift", "none") in (None, "none") and sp.get("col_shift", "none") in (None, "none")
            and bool((plan.get("box") or {}).get("sky")))
    if cmb == "INCOH_DIRECT":         # groups of one provider segment; any stage
        return base and sp.get("emit", "power") == "power" and b.get("enclosure") != "pattern"
    return (base and cmb == "COH_SEGCOMB"
            and (b.get("kind") == "a3star" or b.get("enclosure") in ("exact_cell", "minkowski_ellipsoid"))
            and sp.get("emit") == "complex"
            and st["combine"].get("stat", "2f") in ("2f", "lmax2"))


def _samples(plan, k):
    """Quadrature samples of stage k's executed provider segments: dict(t: times after refTime (seg, node), x: in-segment
    time in units of T_seg, w: weights, p: (3, seg, node) antenna power densities p0, px, py, M, G, s: stage half span)."""
    from . import antenna_ab as _ab
    from . import gap_law as _gl
    st = plan["stages"][k]
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    segs = _gl.stage_segments(plan, k)
    G = len(segs[0][2])
    if any(len(s[2]) != G for s in segs):
        raise ValueError("cross_ant: incomplete segment group")
    prov = np.array([q for s in segs for q in s[2]], float)
    ref = float(plan["box"]["ref_time_gps"])
    T = prov[:, 1] - prov[:, 0]
    nq = int(math.ceil(GL_PER_RAD * 4.0 * OMEGA * float(T.max()))) + GL_MIN
    gx, gw = np.polynomial.legendre.leggauss(nq)
    du = 0.5 * T[:, None] * gx
    t = 0.5 * (prov[:, 0] + prov[:, 1])[:, None] - ref + du
    w = 0.5 * T[:, None] * gw
    sky = plan["box"]["sky"]
    dets = list(plan["data"].get("detectors") or ("H1", "L1"))
    pats = _ab._patterns(dets, float(sky["ra"]), float(sky["dec"]), float(prov[0, 0]), float(prov[-1, 1]))
    aa, bb, ab = np.zeros_like(t), np.zeros_like(t), np.zeros_like(t)
    for X in dets:
        a, b = _ab._eval_ab(pats[X], (t + ref).ravel())
        a, b = a.reshape(t.shape), b.reshape(t.shape)
        aa += a * a
        bb += b * b
        ab += a * b
    return {"t": t, "x": du / float(sp["T_seg"]), "w": w, "M": len(prov), "G": G, "s": 0.5 * float(st["L"]), "sp": sp,
            "p": np.stack([0.5 * w * (aa + bb), 0.5 * w * (aa - bb), w * ab])}


def _vertices():
    """(1, x, y) at the vertices of the circumscribed polygon of the polarisation disc."""
    rad = 1.0 / math.cos(math.pi / N_POLY)
    return [np.array([1.0, rad * math.cos(2 * math.pi * i / N_POLY), rad * math.sin(2 * math.pi * i / N_POLY)])
            for i in range(N_POLY)]


def _lattice_basis(S):
    """Lattice phase modes 2 pi (t, t^2 / 2, t^3 / 6) in units of the stage half span, centred per coherent group."""
    t, s, M, G, p0 = S["t"], S["s"], S["M"], S["G"], S["p"][0]
    B = np.stack([2 * math.pi * t / s, math.pi * t ** 2 / s ** 2, math.pi / 3 * t ** 3 / s ** 3])
    grp, i0 = np.arange(M) // G, np.arange(0, M, G)
    return B - (np.add.reduceat((B * p0).sum(-1), i0, axis=-1) / np.add.reduceat(p0.sum(-1), i0))[:, grp, None]


def _whitener(plan, k, s):
    """Ui with xi = Ui v, |v|^2 = xi^T Gm xi: Gm = metric of the EXECUTED lattice (decoder's t_centre), scaled by s."""
    from . import twins_bank as _tb
    st = plan["stages"][k]
    sc = np.array([s, s ** 2, s ** 3])
    Gm = np.array(_tb.stage_metric(st, st["bank"]["metric"], _tb.plan_bank_geom(plan, k)["t_centre"])) / np.outer(sc, sc)
    return np.linalg.inv(np.linalg.cholesky(Gm).T)       # upper factor, as lattice_gen


def _forms(plan, k):
    """Per polygon vertex: quadratic forms in the whitened offset v (|v|^2 = mu t): Q (3, 3), X (3 modes, 3, 3), Z."""
    from . import plan_law as _pl
    S = _samples(plan, k)
    M, pp, x = S["M"], S["p"], S["x"]
    geo = _pl.exec_provider_geom(plan, S["sp"])
    B = _lattice_basis(S)
    e = [2 * math.pi / geo["P"] * x, math.pi * geo["y"] * (x ** 2 - 1.0 / 12.0), math.pi / 3 * geo["z"] * x ** 3]
    e = np.stack(e)
    if S["G"] == 1:            # the group constants k_g may depend on the residuals: centre the modes per segment
        e = e - ((e * pp[0]).sum(-1) / pp[0].sum(-1))[:, :, None]
    Ui = _whitener(plan, k, S["s"])
    BB = np.einsum("ism,jsm,qsm->qij", B, B, pp, optimize=True)
    BE = np.einsum("ism,jsm,qsm->qjis", B, e, pp, optimize=True)
    EE = np.einsum("ism,jsm,qsm->qijs", e, e, pp, optimize=True)
    P = pp.sum((1, 2))
    out = []
    for c in _vertices():
        W = float(c @ P)
        if not W > 0:
            raise ValueError("cross_ant: degenerate antenna power")
        Q = Ui.T @ np.tensordot(c, BB, 1) @ Ui / W
        Xs = np.tensordot(c, BE, 1) / W                     # (mode, coord, seg)
        X = [M * (Ui.T @ (Xs[j] @ Xs[j].T) @ Ui) for j in range(3)]
        Es = np.tensordot(c, EE, 1) / W
        # the vertices lie just outside the disc (1 / cos(pi / N_POLY)): the residual form must still be convex there
        if np.linalg.eigvalsh(np.moveaxis(Es, -1, 0)).min() < -1e-12 * np.abs(Es).max():
            raise ValueError("cross_ant: residual form not convex at a polygon vertex (segments too short)")
        Z = 0.25 * float(np.max(np.einsum("ci,cj,ijs->cs", _CORNERS, _CORNERS, Es), axis=0).sum())
        out.append((0.5 * (Q + Q.T), X, Z))
    return out


def _cell_map(plan, k):
    """R with whitened offset v = a R y, a = 4 sqrt(mu / 5), y uniform on the cell of Z^3 u (Z^3 + 1/2): the nodes of the
    executed bank are gen n, n integer of one parity, so the offset to the node assigned through y is exactly 2 gen y for
    ANY generator (f contraction to an integer bin stride, [111] orientation); R = 1 for the plain lattice."""
    from . import twins_bank as _tb
    st = plan["stages"][k]
    s = 0.5 * float(st["L"])
    g = _tb.plan_bank_geom(plan, k)
    gen = np.array(_tb.lattice_gen(st, "a3star", g["f_bin_hz"], g["t_centre"])[0])
    if _tb.bank_orient(st["bank"]):
        # M111 = rotation x S, S a determinant-1 map of the equal-parity integers onto themselves: index the nodes by S n,
        # so that y runs over the Voronoi cell (a skew index cell would be a valid but larger fundamental domain)
        gen = gen @ np.linalg.inv(np.array([[0.5, 1.0, 1.5], [0.5, 0.0, 0.5], [0.5, 0.0, -1.5]]))
    return (np.linalg.inv(_whitener(plan, k, s)) @ (np.array([s, s ** 2, s ** 3])[:, None] * gen) * 2.0
            / (4.0 * math.sqrt(float(st["bank"]["mu"]) / 5.0)))


def _coef(forms):
    """Coefficients of all quadratic forms on the monomials (v0^2, v1^2, v2^2, v0 v1, v0 v2, v1 v2): (6, 4 n), and Z."""
    c = lambda A: [A[0, 0], A[1, 1], A[2, 2], 2 * A[0, 1], 2 * A[0, 2], 2 * A[1, 2]]  # noqa: E731
    return np.array([c(A) for Q, X, _ in forms for A in (Q, *X)]).T, np.array([Z for _, _, Z in forms])


def _m_of(coef, V):
    """sup over the polygon vertices of the bound at whitened offsets V (n, 3)."""
    C, Z = coef
    F = np.stack([V[:, 0] ** 2, V[:, 1] ** 2, V[:, 2] ** 2, V[:, 0] * V[:, 1], V[:, 0] * V[:, 2], V[:, 1] * V[:, 2]], 1)
    q = np.maximum(F @ C, 0.0).reshape(V.shape[0], -1, 4)
    return (q[:, :, 0] + np.sqrt(q[:, :, 1:]).sum(2) + Z).max(1)


def keep_lower(m, kappa=None):
    """Lower bounds of the retained power at the mismatch atoms m (law in force, vernier.retained); kappa: lmax2 stage
    alignment, the result is relative to kappa Lambda."""
    from . import retained as _rt
    R = _rt.retained(1.0, m, 0.0)
    if kappa is None or kappa >= 1.0:
        return R
    q = float(kappa)
    amp = np.sqrt(q * R) * (1.0 - 1e-14) - np.sqrt((1.0 - q) * (1.0 - R)) * (1.0 + 1e-14) - 1e-15
    return np.maximum(amp, 0.0) ** 2 / q * (1.0 - 1e-14)


def centre_alpha(plan, k):
    """Largest eigenvalue (rounded up by M_REL) of the uniform-weight metric of stage k's executed segments relative to
    the metric its lattice is built from; 1 when the two share one epoch.  Exact polynomial moments (degree 6)."""
    from . import gap_law as _gl
    st = plan["stages"][k]
    b = st["bank"]
    if b.get("lattice", b.get("kind")) != "a3star" or b.get("metric") not in ("semi", "coh"):
        return 1.0
    segs = _gl.stage_segments(plan, k)
    ref, s = float(plan["box"]["ref_time_gps"]), 0.5 * float(st["L"])
    lo = np.array([g[0] for g in segs], float) - ref
    hi = np.array([g[1] for g in segs], float) - ref
    gx, gw = np.polynomial.legendre.leggauss(8)
    w = 0.5 * (hi - lo)[:, None] * gw
    B = _lattice_basis({"t": 0.5 * (lo + hi)[:, None] + 0.5 * (hi - lo)[:, None] * gx, "s": s, "M": len(segs), "G": 1,
                        "p": w[None]})
    Ui = _whitener(plan, k, s)
    a = float(np.linalg.eigvalsh(Ui.T @ (np.einsum("ism,jsm,sm->ij", B, B, w) / w.sum()) @ Ui)[-1])
    return 1.0 if a <= 1.0 + 1e-9 else a * (1.0 + M_REL)


def metric_alpha(plan, k):
    """alpha >= 1 with |A|^2 <= alpha mu t for every source polarisation: largest eigenvalue of the antenna-weighted metric of
    stage k's executed segments relative to the metric its lattice is built from (attained at the polygon vertices).
    Used for the metric-lattice stages without residual modes in their law (coherent N = 1 banks); centre_alpha where no
    F-statistic provider or sky position is given."""
    st = plan["stages"][k]
    b = st["bank"]
    if b.get("lattice", b.get("kind")) != "a3star" or b.get("metric") not in ("semi", "coh"):
        return 1.0
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    if not (plan.get("box") or {}).get("sky") or sp.get("kind") not in ("fstat_seg", "coh_span", "zoom"):
        return centre_alpha(plan, k)
    S = _samples(plan, k)
    B, Ui, P = _lattice_basis(S), _whitener(plan, k, S["s"]), S["p"].sum((1, 2))
    BB = np.einsum("ism,jsm,qsm->qij", B, B, S["p"], optimize=True)
    a = max(float(np.linalg.eigvalsh(Ui.T @ np.tensordot(c, BB, 1) @ Ui)[-1]) / float(c @ P) for c in _vertices())
    return max(1.0, a) * (1.0 + M_REL)


# ------------------------------------------------------------------------------------------------------------------
# incoh_ant/1: INCOH_DIRECT stages on an fstat_seg provider with per-segment random sub-bin (and fd-column) shifts.
#
# The offsets eps_s (bin) and eta_s (fd column) of the template track in segment s are i.i.d. U[-1/2, 1/2) for every
# template (subbin_law.py; Lean GwReach.law_subbin, PruneTree.no_clamping_residual_eq_cellRep), so they are averaged;
# a coordinate without its shift and the fdd residual take the worst case.  With the antenna weights of polarisation c
#     m^(1/2) <= (Y_c)^(1/2) + r,     Y_c = Q_c(v) + sum_s [Z1_s eps_s^2 + 2 X1_s eps_s + Z2_s eta_s^2 + 2 X2_s eta_s],
# X_js = <A, e_j>_s, Z_js = <e_j, e_j>_s + |<e_1, e_2>_s| (Z_1 / Z_2)^(+-1/2) (the l-q product is not zero under unequal
# weights), r^2 = sup of the worst-case residual form.  Y_c, normalised to sum p = 1, is affine in the weights, and the
# normalised weights of the disc lie in the convex hull of the normalised polygon vertices c_i / P_i, so by convexity
#     P(Y_c > q) <= min_th max_i E exp(th (Y_i - q)) ,
#     log E exp(th Y_i) <= th alpha_i mu t + sum_js F(th Z_js, 0) + M sum_j [F(k_j, u_j) - F(k_j, 0)],
# F(k, u) = log E exp(k eps^2) cosh(sqrt(u) eps) (Lean PruneTree.tiltedLogMgf: concave in u -> equal split of
# sum_s X_js^2 <= b_ij mu t; its increments in u grow with k -> k_j = th max_s Z_js), u_j = 4 th^2 b_ij mu t / M.
# Layer cake over levels q_l(t) as in subbin_avg/2; top level: the worst case (sqrt(alpha mu t) + sigma)^2, sigma^2 = the
# antenna-weighted worst residual form.  Lean: GwReach.CrossAnt.tail_le_of_vertices, tiltedLogMgf_incr_mono.
INCOH_TAG = "incoh_ant/1"
_Z_LV = (0.0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0, 2.3, 2.6, 3.0, 3.5, 4.0, 4.6, 5.3, 6.2, 7.2, 8.5, 10.0)
N_TH = 160
E_SLACK = 1.0e-6     # float error of the exponents


def incoh_applies(plan, k):
    """INCOH_DIRECT A3* stage on an fstat_seg power provider with at least one per-segment random shift (`applies` takes
    the stages without any)."""
    from . import subbin_law as _sbl
    st = plan["stages"][k]
    b = st["bank"]
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    return (st["combine"]["kind"] == "INCOH_DIRECT" and b.get("lattice", b.get("kind")) == "a3star"
            and b.get("shift") == "uniform_cell" and sp.get("kind") in _sbl.SHIFT_KINDS
            and sp.get("emit", "power") == "power" and bool((plan.get("box") or {}).get("sky"))
            and (sp.get("subbin_shift") == "per_segment" or sp.get("col_shift") == "per_segment"))


def _tilted(kap, u):
    """F(kap, u) - F(kap, 0) and F(kap, 0) by Gauss-Legendre quadrature (48 nodes on [0, 1/2])."""
    gx, gw = np.polynomial.legendre.leggauss(48)
    e = 0.25 * (gx + 1.0)
    lw = np.log(0.5 * gw)
    a = kap[..., None] * e ** 2 + lw
    y = np.sqrt(u)[..., None] * e
    lc = y + np.log1p(np.exp(-2.0 * y)) - math.log(2.0)
    m0 = a.max(-1)
    f0 = m0 + np.log(np.exp(a - m0[..., None]).sum(-1))
    a = a + lc
    m1 = a.max(-1)
    return m1 + np.log(np.exp(a - m1[..., None]).sum(-1)) - f0, f0


def incoh_forms(plan, k):
    """Per polygon vertex (normalised weights): alpha, Z (2, M), b (2,), worst-case forms; see the block comment."""
    from . import plan_law as _pl
    from . import subbin_law as _sbl
    S = _samples(plan, k)
    M, pp, x, sp = S["M"], S["p"], S["x"], S["sp"]
    geo = _pl.exec_provider_geom(plan, sp)
    avg = _sbl.enabled()
    rnd = [avg and sp.get("subbin_shift") == "per_segment", avg and bool(geo.get("col_shift")), False]
    B, Ui, P = _lattice_basis(S), _whitener(plan, k, S["s"]), pp.sum((1, 2))
    e = np.stack([2 * math.pi / geo["P"] * x, math.pi * geo["y"] * x ** 2, math.pi / 3 * geo["z"] * x ** 3])
    e = e - ((e * pp[0]).sum(-1) / pp[0].sum(-1))[:, :, None]      # any constant per segment is allowed
    BB = np.einsum("ism,jsm,qsm->qij", B, B, pp, optimize=True)
    BE = np.einsum("ism,jsm,qsm->qjis", B, e, pp, optimize=True)
    EE = np.einsum("ism,jsm,qsm->qijs", e, e, pp, optimize=True)
    fix = np.array([not r for r in rnd], float)
    out = []
    for c in _vertices():
        W = float(c @ P)
        if not W > 0:
            raise ValueError("incoh_ant: degenerate antenna power")
        Es = np.tensordot(c, EE, 1) / W
        if np.linalg.eigvalsh(np.moveaxis(Es, -1, 0)).min() < -1e-12 * np.abs(Es).max():
            raise ValueError("incoh_ant: residual form not convex at a polygon vertex (segments too short)")
        Xs = np.tensordot(c, BE, 1) / W
        al = float(np.linalg.eigvalsh(Ui.T @ np.tensordot(c, BB, 1) @ Ui)[-1]) / W
        x12 = np.abs(Es[0, 1]) if rnd[0] and rnd[1] else np.zeros(M)
        rho = np.sqrt(Es[0, 0] / np.maximum(Es[1, 1], 1e-300))
        Z = np.stack([(Es[0, 0] + x12 * rho) * rnd[0], (Es[1, 1] + x12 / rho) * rnd[1]])
        b = [float(np.linalg.eigvalsh(Ui.T @ (Xs[j] @ Xs[j].T) @ Ui)[-1]) * rnd[j] for j in (0, 1)]
        corner = lambda C: 0.25 * float(np.max(np.einsum("ci,cj,ijs->cs", C, C, Es), axis=0).sum())  # noqa: E731
        out.append((al, Z, b, corner(_CORNERS), corner(_CORNERS * fix)))
    return out


def incoh_atoms(plan, k, n_atoms=N_ATOMS, nq=400):
    """(m, w): upper mismatch atoms of an INCOH_DIRECT stage under incoh_ant/1, sum w = 1, plus a record."""
    from . import plan_law as _pl
    from .twins_bank import stride_mu as _smu
    st = plan["stages"][k]
    key = json.dumps(["incoh", plan["box"], plan["data"], plan["spectra"], [st[q] for q in ("N", "T", "L", "spectra")],
                      st["bank"], (plan.get("prep") or {}).get("tile"), n_atoms, nq, N_POLY], sort_keys=True, default=str)
    hit = _CACHE.get(key)
    if hit is not None:
        return hit
    forms = incoh_forms(plan, k)
    t, wt = _pl._law(nq)
    mu = float(_smu(st))
    miss = 0.0
    if st["bank"].get("enclosure") == "pattern":
        # the law needs the offset only through |v|^2 = mu t: the pattern's own certified atoms; missing mass is a miss
        from . import pattern_law as _pt
        sg = _pl.exec_provider_sigma(plan, {s["id"]: s for s in plan["spectra"]}[st["spectra"]])[0]
        t, wt = (np.asarray(v, float) for v in _pt.offset_atoms_from_law(_pt.plan_stage_law(plan, k, sigma=float(sg))[0]))
        miss = max(0.0, 1.0 - float(wt.sum()))
    M = forms[0][1].shape[1]
    al = np.array([f[0] for f in forms])
    Z = np.stack([f[1] for f in forms])                                  # (vertex, mode, seg)
    bb = np.array([f[2] for f in forms])                                 # (vertex, mode)
    sig = math.sqrt(max(f[3] for f in forms) * (1.0 + M_REL))
    r = math.sqrt(max(f[4] for f in forms) * (1.0 + M_REL))
    alm = max(1.0, float(al.max())) * (1.0 + M_REL)
    scale = float(Z.max()) or 1.0
    th = np.exp(np.linspace(math.log(1e-3 / scale), math.log(3e4 / scale), N_TH))
    lin = np.zeros((len(forms), N_TH, t.size))                           # log E exp(th Y_i) (vertex, th, t)
    for j in (0, 1):
        if not Z[:, j].any():
            continue
        f0 = _tilted(th[None, :, None] * Z[:, j][:, None, :], np.zeros(1))[1]
        lin += f0.sum(-1)[:, :, None]
        # the increments grow with k and u: one evaluation at the largest Z and b of all vertices
        u = 4.0 * th[:, None] ** 2 * bb[:, j].max() * mu * t / M
        lin += M * _tilted(np.broadcast_to(th[:, None] * Z[:, j].max(), u.shape), u)[0]
    lin += th[None, :, None] * al[:, None, None] * (1.0 + M_REL) * mu * t
    top = lin.max(0)                                                     # worst vertex (th, t)
    mean = np.max(al[:, None] * mu * t + Z.sum((1, 2))[:, None] / 12.0, axis=0)
    sd = np.sqrt(np.max((Z ** 2).sum((1, 2))[:, None] / 180.0 + bb.sum(1)[:, None] * mu * t / 3.0, axis=0))
    m_top = (np.sqrt(alm * mu * t) + sig) ** 2
    ms, ws, prev = [], [], np.ones_like(t)
    for z in _Z_LV:
        q = mean + z * sd
        ex = (top - th[:, None] * q).min(0) + E_SLACK + 1e-11 * M        # + the 2^-53 grid of the shift generator
        tau = np.minimum(prev, np.exp(np.minimum(ex, 0.0)))
        ms.append(np.minimum((np.sqrt(q) + r) ** 2, m_top))              # the worst case holds for every shift
        ws.append(wt * (prev - tau))
        prev = tau
    ms.append(m_top)
    ws.append(wt * prev)
    if miss > 0.0:
        ms.append(np.array([1e3]))                                       # no retained power
        ws.append(np.array([miss]))
    m, w = np.concatenate(ms) * (1.0 + M_REL) + M_ABS, np.concatenate(ws)
    o = np.argsort(m)
    m, w = m[o], w[o]
    ends = np.unique(np.searchsorted(np.cumsum(w), np.linspace(0.0, 1.0, n_atoms + 1)[1:] * w.sum() * (1 - 1e-12)))
    ends = np.unique(np.append(np.minimum(ends, m.size - 1), m.size - 1))
    cw = np.concatenate([[0.0], np.cumsum(w)[ends]])
    out = (m[ends], np.diff(cw) + (1.0 - cw[-1]) * (np.arange(ends.size) == ends.size - 1),
           {"law": INCOH_TAG, "k": k, "alpha": alm, "sigma": sig, "r": r, "m_max": float(m[-1]), "m_mean": float(m @ w)})
    if len(_CACHE) > 256:
        _CACHE.clear()
    _CACHE[key] = out
    return out


def stage_atoms(plan, k, n_half=N_HALF, n_atoms=N_ATOMS):
    """(m, w): upper mismatch atoms of stage k under the uniform cell shift, sum w = 1, plus a record."""
    st = plan["stages"][k]
    key = json.dumps([plan["box"], plan["data"], plan["spectra"], [st[q] for q in ("N", "T", "L", "combine", "spectra")],
                      st["bank"], st.get("segments"), (plan.get("prep") or {}).get("tile"),
                      n_half, n_atoms, N_POLY], sort_keys=True, default=str)
    hit = _CACHE.get(key)
    if hit is not None:
        return hit
    R = _cell_map(plan, k)
    forms = [(R.T @ Q @ R, [R.T @ A @ R for A in X], z) for Q, X, z in _forms(plan, k)]
    coef = _coef(forms)
    a = 4.0 * math.sqrt(float(st["bank"]["mu"])) / math.sqrt(5.0)
    g = np.linspace(0.0, 0.5, n_half + 1)
    vals = []
    for s1 in (1.0, -1.0):
        for s2 in (1.0, -1.0):                       # u -> -u symmetry: first coordinate >= 0
            sg = np.array([1.0, s1, s2])
            V = np.stack(np.meshgrid(g, g, g, indexing="ij"), -1).reshape(-1, 3) * sg
            Vb = V - 0.5 * sg
            ma, mb = _m_of(coef, a * V), _m_of(coef, a * Vb)
            d = (V * V).sum(1) - (Vb * Vb).sum(1)       # < 0: nearest lattice point is the integer one (linear in V)
            sh = (n_half + 1,) * 3
            ma, mb, d = ma.reshape(sh), mb.reshape(sh), d.reshape(sh)

            def cube(F, op):
                for ax in range(3):
                    F = op(np.take(F, range(n_half), ax), np.take(F, range(1, n_half + 1), ax))
                return F
            ca, cb, lo, hi = cube(ma, np.maximum), cube(mb, np.maximum), cube(d, np.minimum), cube(d, np.maximum)
            vals.append(np.where(hi < -1e-12, ca, np.where(lo > 1e-12, cb, np.maximum(ca, cb))).ravel())
    m = np.sort(np.concatenate(vals)) * (1.0 + M_REL) + M_ABS
    ends = np.unique(np.ceil(np.arange(1, n_atoms + 1) * m.size / n_atoms).astype(int))
    w = np.diff(np.concatenate([[0], ends])) / m.size
    out = (m[ends - 1], w, {"law": LAW_TAG, "k": k, "Z": max(f[2] for f in forms),
                            "alpha": max(float(np.linalg.eigvalsh(f[0])[-1]) for f in forms),
                            "m_max": float(m[-1]), "m_mean": float(m.mean())})
    if len(_CACHE) > 256:
        _CACHE.clear()
    _CACHE[key] = out
    return out
