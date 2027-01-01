# SPDX-License-Identifier: GPL-3.0-or-later
"""Dominant-response (2-dof) power providers: signal-loss analysis of a stage; NOT certifiable.

Certification of antenna 'ab' stages fails closed (stage_retained raises NotCertifiable, see the off-bin analysis
below); the bin-centre law below is kept as a diagnostic (stage_retained_bin_centre) and the off-bin analysis as
stage_offset_grid. The text below describes the bin-centre law, which earlier versions used as a certificate factor.

A power provider with ``antenna: "ab"`` (fft_seg, sc_a) projects the per-detector band series of every segment s
onto the principal axis u_s of the segment's antenna matrix and normalises each sample to unit variance
(src/spectra/spectra.c project_ab):

    w_X(t) = u_s . (a_X(t), b_X(t)),   p(t) = sum_X w_X(t)^2,   y(t) = sum_X w_X(t) z_X(t) / sqrt(p(t)),

so each segment term is chi2_2 under Gaussian noise (dof of the stage: 2 N instead of 4 N).  For a source with JKS
amplitude pair v (cos and sin parts v_c, v_s) the 4-dof F-statistic of the segment has the non-centrality
rho_s^2 = v_c^T M_s v_c + v_s^T M_s v_s with M_s = sum_t P(t), P(t) = sum_X (a_X, b_X)(a_X, b_X)^T; the projected
term has (u_s^T M_g,s v_c)^2 / n_s + (same for v_s) with M_g,s = sum_t P(t) / sqrt(p(t)) and n_s = sum_t 1 (samples
with p > 0).  Both are quadratic forms in v: summed over the stage, the projected statistic keeps

    lambda_AB / lambda_F = (v_c^T Q v_c + v_s^T Q v_s) / (v_c^T M v_c + v_s^T M v_s) >= lambda_min(M^-1 Q),
    Q = sum_s q_s q_s^T / n_s,  q_s = M_g,s u_s,  M = sum_s M_s,

for EVERY source orientation (cos iota, psi, phi0): the ratio of two sums of non-negative quadratic forms is bounded
below by the smallest generalised eigenvalue.  The certificate multiplies the stage's non-centrality span by
retained = lambda_min(M^-1 Q) (lower end of an arb enclosure) minus an absolute numerical margin, i.e. the stage law
lambda_k = SNR_RATE L_k g(c) r_k / D^2 becomes SNR_RATE (retained L_k) g(c) r_k / D^2.  This is a worst case over
the source orientation and over the plan's segments at the box sky position (the antenna patterns depend on the
segment's sidereal phase; all N segments of the stage are evaluated), relative to the exact 4-dof F-statistic
non-centrality; the idealised model's sky-averaged SNR_RATE convention is unchanged.

Segments: executor geometry (gap_law.stage_segments).  Coverage: gap-free (idealised uniform-duty model) unless a
gap layout is given (then the per-detector SFT coverage of every segment; noise weights 1: known floors).
Antenna patterns: the exact JKS (1998) detector-tensor patterns of vernier._data (matches LAL to < 1e-5), evaluated
at the detector time t_det = tau - Delta(tau) of every SSB sample tau.
Numerics: midpoint sums on a DT_GRID = 10 s grid (relative quadrature error <= (4 Omega h)^2 / 24 < 4e-7 for the
degree-4 trigonometric integrands), 2x2 eigenvalue in arb with input radius REL_RAD; margin ABS_MARGIN = 1e-3
absolute on the retained fraction covers the executor's fp32 weights, 64-sample linear a/b interpolation and the
quadrature error by > 100x.
"""
import math

import numpy as np

DT_GRID = 10.0
REL_RAD = 1.0e-6
ABS_MARGIN = 1.0e-3


def _flint():
    import flint
    flint.ctx.prec = 192
    return flint


def is_ab(sp):
    return sp.get("antenna", "per_detector") == "ab"


def _patterns(dets, ra, dec, t0, t1):
    """Per detector: functions a(tau), b(tau) at SSB times tau (array), via the analytic timing table."""
    from ._data import _analytic_timing_table
    out = {}
    for X in dets:
        tab = _analytic_timing_table(X, ra, dec, t0 - 3600.0, t1 + 3600.0, dt=60.0)
        tg = tab.t0_gps + tab.dt * np.arange(tab.delay.size)
        out[X] = (tg, np.asarray(tab.delay), np.asarray(tab.a), np.asarray(tab.b))
    return out


def _eval_ab(pat, tau):
    tg, dl, a, b = pat
    t_det = tau - np.interp(tau, tg, dl)
    t_det = tau - np.interp(t_det, tg, dl)     # one fixed-point step: |error| << 1 s
    return np.interp(t_det, tg, a), np.interp(t_det, tg, b)


def stage_matrices(plan, k, layout=None, dt=DT_GRID):
    """(M, Q, n_seg_used) of stage k (see module docstring); M, Q are 2x2 float64."""
    from . import gap_law as _gl
    sky = plan["box"]["sky"]
    ra, dec = float(sky["ra"]), float(sky["dec"])
    dets = list((layout or {}).get("detectors") or plan["data"].get("detectors") or ("H1", "L1"))
    segs = _gl.stage_segments(plan, k)
    t0 = min(s[0] for s in segs)
    t1 = max(s[1] for s in segs)
    pats = _patterns(dets, ra, dec, t0, t1)
    gaps = layout is not None and _gl.is_gap_layout(layout)
    ivs = {X: _gl._intervals(layout, X) for X in dets} if gaps else None
    M = np.zeros((2, 2))
    Q = np.zeros((2, 2))
    used = 0
    for seg in segs:
        lo, hi = float(seg[0]), float(seg[1])
        n = max(1, int(round((hi - lo) / dt)))
        h = (hi - lo) / n
        tau = lo + h * (np.arange(n) + 0.5)
        P = np.zeros((n, 2, 2))
        for X in dets:
            a, b = _eval_ab(pats[X], tau)
            if gaps:
                _, cov = _gl._covered(ivs[X], lo, hi)
                m = np.zeros(n, dtype=bool)
                for ca, cb in cov:
                    m |= (tau >= ca) & (tau < cb)
                a = np.where(m, a, 0.0)
                b = np.where(m, b, 0.0)
            P[:, 0, 0] += a * a
            P[:, 1, 1] += b * b
            P[:, 0, 1] += a * b
        P[:, 1, 0] = P[:, 0, 1]
        Ms = P.sum(axis=0)
        if not (Ms[0, 0] + Ms[1, 1] > 0.0):
            continue
        th = 0.5 * math.atan2(2.0 * Ms[0, 1], Ms[0, 0] - Ms[1, 1])
        u = np.array([math.cos(th), math.sin(th)])
        p = np.einsum("i,nij,j->n", u, P, u)
        ok = p > 1e-30 * max(1.0, float(p.max()))
        if not ok.any():
            continue
        Mg = (P[ok] / np.sqrt(p[ok])[:, None, None]).sum(axis=0)
        q = Mg @ u
        M += Ms
        Q += np.outer(q, q) / float(ok.sum())
        used += 1
    return M, Q, used


def retained_lower(M, Q, rel_rad=REL_RAD):
    """Lower end of an arb enclosure of lambda_min(M^-1 Q) for 2x2 symmetric M > 0, Q >= 0 (inputs +- rel_rad)."""
    fl = _flint()
    sc = max(abs(float(x)) for x in np.concatenate([M.ravel(), Q.ravel()]))

    def ball(x):
        return fl.arb(float(x), rel_rad * sc)

    m11, m22, m12 = ball(M[0, 0]), ball(M[1, 1]), ball(M[0, 1])
    q11, q22, q12 = ball(Q[0, 0]), ball(Q[1, 1]), ball(Q[0, 1])
    a = m11 * m22 - m12 * m12
    b = -(q11 * m22 + q22 * m11 - 2 * q12 * m12)
    c = q11 * q22 - q12 * q12
    disc = b * b - 4 * a * c
    lo_disc = max(0.0, float(disc.upper()))      # sqrt upper bound -> root lower bound
    lam = (-b - fl.arb(lo_disc).sqrt()) / (2 * a)
    return float(lam.lower())


# ------------------------------------------------------------------------------------------------- off-bin analysis
# The bin-centre factor lambda_min(M^-1 Q) above is exact AT the source template only.  The family laws charge the
# coarse stage the uniform capture |sum_j W_j e^{i phi_j} / n|^2 times the full F-statistic non-centrality at the
# frequency offsets x (bins of 1/T_seg) and residual chirps y (cycles, phase pi y tn^2) they admit.  The executor keeps
# the FIXED flat principal axis u_s of each segment; for an elliptically polarised source the antenna PHASE of that
# channel drifts over the segment (2 Omega term), which acts like a frequency shift of up to ~Omega T / pi bins, so
# off the bin centre the projected statistic can keep much less than lambda_min(M^-1 Q).  stage_offset_grid evaluates,
# on a common-offset grid and for every orientation,
#
#     ratio(x, y) = sum_s |q_s(x, y)^T v|^2 / n_s  /  sum_s cap_W(x, y) v^H M_s v,
#     q_s(x, y) = sum_j W_j e^{i phi_j(x, y)} P_j u_s / sqrt(p_j),   n_s = sum_j |W_j|^2 (samples with p_j > 0),
#
# v = v_c - i v_s the complex JKS amplitude pair (lambda_min of the Hermitian pencil, as antenna_f), W the provider's
# time window (fft_seg: rectangular; sc_a: the SC-A bin and half-bin windows), cap_W(x, y) = |sum_j W_j e^{i phi_j} / N|^2.
# At x = y = 0 this is exactly lambda_min(M^-1 Q).  On the dominant-response test designs: 0.96 -> 0.72 at
# x = 1/2 (fft_seg 3.5 ks), 0.88 -> 0.42 (sc_a 8.5 ks), and -> ~0.07 near x = 0.9 bin (rectangular window); the N2 law
# charges per-segment offsets up to ~1 bin, so no stage-scalar factor is sound and stage_retained fails closed.
# Y default = (FDMAX / (2 J) + FDDMAX t_max) T_seg^2 (J fd columns, t_max from the reference time, box at f_max), >= 1/4.
N_OFF = 256
NX_OFF, NY_OFF = 41, 13


def _chirp_halfwidth(plan, sp, segs):
    """Residual chirp half-width Y (cycles) of the provider's segments after the column / tile-centre de-chirp."""
    box = plan["box"]
    f_hi = float(box["f"][1])
    fd = box.get("fd") or {}
    fdd = box.get("fdd") or {}
    if fd.get("rule") == "age":
        fd_max = f_hi / float(fd["tau_s"])
    elif fd.get("rule") == "range":
        fd_max = abs(float(fd["hi"]) - float(fd["lo"]))
    else:
        raise NotImplementedError(f"antenna 'ab' off-bin law: fd rule {fd!r}")
    if fdd.get("rule") == "age":
        fdd_max = float(fdd.get("k_hi", 5.0)) * f_hi / float(fdd["tau_s"]) ** 2
    elif fdd.get("rule") == "range":
        fdd_max = max(abs(float(fdd["lo"])), abs(float(fdd["hi"])))
    elif not fdd:
        fdd_max = 0.0
    else:
        raise NotImplementedError(f"antenna 'ab' off-bin law: fdd rule {fdd!r}")
    J = max(1, int((sp.get("cols") or {}).get("fd", sp.get("n_col_fd", 1)) or 1))
    ref = float(box["ref_time_gps"])
    t_max = max(max(abs(a - ref), abs(b - ref)) for a, b, *_ in segs)
    T = float(sp["T_seg"])
    return max(0.25, (0.5 * fd_max / J + fdd_max * t_max) * T * T)


def stage_offset_grid(plan, k, layout=None, n_eval=N_OFF, nx=NX_OFF, ny=NY_OFF, y_max=None, x_lim=0.5):
    """(worst [n_win, nx, ny], centre, segments used, Y): every-orientation off-bin ratio of an antenna 'ab' stage
    on the executor's segments (see the off-bin law above); centre = the x = y = 0 value of the bin window."""
    from . import gap_law as _gl
    st = plan["stages"][k]
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    sky = plan["box"]["sky"]
    ra, dec = float(sky["ra"]), float(sky["dec"])
    dets = list((layout or {}).get("detectors") or plan["data"].get("detectors") or ("H1", "L1"))
    segs = _gl.stage_segments(plan, k)
    N = int(n_eval)
    j = np.arange(N, dtype=np.float64)
    if sp["kind"] == "sc_a":
        from .twins_spectra import sc_a_taps, sc_a_windows
        R = int(sp.get("sc_R", 0) or 0)
        J = int((sp.get("cols") or {}).get("fd", sp.get("n_col_fd", 1)) or 1)
        if R > 0 and J > 1:
            raise NotImplementedError("antenna 'ab' off-bin law: sc_a with sc_R > 0 and several fd columns")
        g, h = sc_a_taps(N, 0.0, R)
        Wb, Wh = sc_a_windows(N, g, h)
        wins = [(Wb, 0.0), (Wh, 0.5)]
    elif sp["kind"] == "fft_seg":
        wins = [(np.ones(N, dtype=np.complex128), 0.0)]
    else:
        raise NotImplementedError(f"antenna 'ab' off-bin law: provider kind {sp['kind']!r}")
    Y = float(y_max) if y_max is not None else _chirp_halfwidth(plan, sp, segs)
    t0 = min(s[0] for s in segs)
    t1 = max(s[1] for s in segs)
    pats = _patterns(dets, ra, dec, t0, t1)
    gaps = layout is not None and _gl.is_gap_layout(layout)
    ivs = {X: _gl._intervals(layout, X) for X in dets} if gaps else None
    tn = (j - 0.5 * N) / N
    xs = np.linspace(-x_lim, x_lim, nx)
    ys = np.linspace(-Y, Y, ny)
    PH, CAP = [], []
    for W, sh in wins:     # rows iy * nx + ix
        Ex = np.exp(2j * np.pi * np.outer(xs + sh, j / N))
        ph = np.concatenate([Ex * (np.exp(1j * np.pi * y * tn * tn) * W)[None, :] for y in ys], axis=0)
        PH.append(ph)
        CAP.append(np.abs(ph.sum(1) / N) ** 2)
    G = nx * ny
    nw = len(wins)
    NM = np.zeros((nw, G, 2, 2), complex)
    DM = np.zeros((nw, G, 2, 2))
    Mc = np.zeros((2, 2))
    Qc = np.zeros((2, 2))
    used = 0
    for seg in segs:
        lo, hi = float(seg[0]), float(seg[1])
        tau = lo + (hi - lo) * (j + 0.5) / N
        P = np.zeros((N, 2, 2))
        for X in dets:
            a, b = _eval_ab(pats[X], tau)
            if gaps:
                _, cov = _gl._covered(ivs[X], lo, hi)
                m = np.zeros(N, dtype=bool)
                for ca, cb in cov:
                    m |= (tau >= ca) & (tau < cb)
                a = np.where(m, a, 0.0)
                b = np.where(m, b, 0.0)
            P[:, 0, 0] += a * a
            P[:, 1, 1] += b * b
            P[:, 0, 1] += a * b
        P[:, 1, 0] = P[:, 0, 1]
        Ms = P.sum(axis=0)
        if not (Ms[0, 0] + Ms[1, 1] > 0.0):
            continue
        th = 0.5 * math.atan2(2.0 * Ms[0, 1], Ms[0, 0] - Ms[1, 1])
        u = np.array([math.cos(th), math.sin(th)])
        p = np.einsum("i,nij,j->n", u, P, u)
        ok = p > 1e-30 * max(1.0, float(p.max()))
        if not ok.any():
            continue
        gv = np.zeros((N, 2))
        gv[ok] = (P[ok] @ u) / np.sqrt(p[ok])[:, None]
        used += 1
        q0 = gv.sum(0)
        Mc += Ms
        Qc += np.outer(q0, q0) / float(ok.sum())
        for wi, (W, _) in enumerate(wins):
            ns = float(np.sum(np.abs(W[ok]) ** 2))
            q = PH[wi] @ gv                                   # [G, 2] complex
            NM[wi] += np.einsum("gi,gj->gij", q.conj(), q) / ns
            DM[wi] += CAP[wi][:, None, None] * Ms[None, :, :]
    worst = np.zeros((nw, nx, ny))
    for wi in range(nw):
        L = np.linalg.cholesky(DM[wi])
        Li = np.linalg.inv(L)
        A = Li @ NM[wi] @ np.conj(np.transpose(Li, (0, 2, 1)))
        A = 0.5 * (A + np.conj(np.transpose(A, (0, 2, 1))))
        worst[wi] = np.linalg.eigvalsh(A)[:, 0].reshape(ny, nx).T
    return worst, retained_lower(Mc, Qc), used, Y


class NotCertifiable(NotImplementedError):
    """An antenna 'ab' stage has no sound certificate factor (see the off-bin analysis above)."""


NOT_CERTIFIABLE = (
    "antenna 'ab' (2-dof) stages are not certifiable: the bin-centre retained factor "
    "lambda_min(M^-1 Q) does not bound the projected statistic off the bin centre (fixed channel: the antenna phase "
    "drift acts as a frequency shift; every-orientation ratio 0.42-0.72 at 1/2 bin and -> 0 near 0.9 bin on the "
    "dominant-response test designs), and the family laws charge per-segment offsets up to ~1 bin, so no stage-scalar "
    "factor is sound. Measure 'ab' designs with injections, or certify them with an offset-resolved family law.")


def stage_retained_bin_centre(plan, k, layout=None):
    """The bin-centre factor lambda_min(M^-1 Q) - ABS_MARGIN of stage k (diagnostic only, NOT a
    certificate factor), and its record."""
    st = plan["stages"][k]
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    if not is_ab(sp):
        return 1.0, None
    M, Q, used = stage_matrices(plan, k, layout)
    lam = retained_lower(M, Q)
    ret = max(0.0, min(1.0, lam) - ABS_MARGIN)
    return ret, {"k": k, "spectra": sp["id"], "retained_bin_centre": ret, "lambda_min": lam, "segments": used,
                 "coverage": "layout" if layout is not None else "gap_free", "margin": ABS_MARGIN,
                 "law": "bin centre only (diagnostic; not a certificate factor: off-centre loss)"}


def stage_retained(plan, k, layout=None):
    """Certificate factor of stage k: 1.0 (None) for a stage that does not read an antenna 'ab' provider; an 'ab'
    stage fails closed (NotCertifiable, see NOT_CERTIFIABLE)."""
    st = plan["stages"][k]
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    if not is_ab(sp):
        return 1.0, None
    raise NotCertifiable(f"stage {k}: " + NOT_CERTIFIABLE)


def mark_plan(plan, tmax=None):
    """Switch the plan's power providers (fft_seg, sc_a; T_seg <= tmax if given) to antenna 'ab' in place, with
    dof = 2 N and x = Q^-1_{chi2, 2N}(q) on the stages that read them (same pass fraction q). Returns the ids."""
    from scipy import stats
    ids = []
    for sp in plan["spectra"]:
        if sp["kind"] in ("fft_seg", "sc_a") and sp.get("emit") == "power" and (tmax is None or float(sp["T_seg"]) <= tmax):
            sp["antenna"] = "ab"
            ids.append(sp["id"])
    for st in plan["stages"]:
        if st["spectra"] in ids:
            sel = st["select"]
            N = int(st["N"])
            sel["dof"] = 2 * N
            if sel.get("kind") == "chi2_tail" and "q" in sel:
                sel["x"] = round(float(stats.chi2.isf(float(sel["q"]), 2 * N)), 6)
    return ids


def apply_to_model(model, plan, layout=None):
    """Scale the non-centrality span L of every antenna 'ab' stage by its certified retained fraction."""
    recs = []
    for st in model.stages:
        ret, rec = stage_retained(plan, st.k, layout)
        if rec is None:
            continue
        st.L = st.L * ret
        recs.append(rec)
    model.antenna_ab = recs
    return model
