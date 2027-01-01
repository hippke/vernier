# SPDX-License-Identifier: GPL-3.0-or-later
"""Certified window factor of sc_a antenna 'f' stages.

sc_a with ``antenna: "f"`` (src/spectra/sc_a.c, sc_a_fast_f) forms per segment the two antenna-demodulated channels of
the F-statistic and normalises every output with the exact window-weighted covariance E = sum_j |W(j)|^2 M_j, so the
output is the 4-dof F-statistic of the SC-A window W (null chi2_4 exactly; no antenna-modulation loss at any T_seg).
For a source with JKS amplitude pair v the per-segment non-centrality is

    rho_F^2 = (S v)^H E^-1 (S v),   S = sum_j W(j) e^{i phi_j} M_j,   M_j = sum_X (a~_X, b~_X)(a~_X, b~_X)^T,

with phi_j the template-source phase residual (frequency offset x bins, residual chirp y = fd T^2 cycles). Averaged over
psi and phi0 (isotropic amplitude pairs, the convention of the idealised stage law and of am_capture.py) this is
tr(E^-1 S S^H). The N3 / SC-A certifiers assume the uniform-weight capture |sum_j W(j) e^{i phi_j} / n|^2 tr(M_s).
The certified stage factor is

    kappa_F = min over (x, y) in [-1/2, 1/2] x [-Y, Y], bin and half-bin windows of
              sum_s tr(E_s^-1 S_s S_s^H) / sum_s |sum_j W e^{i phi} / n|^2 tr(M_s)   minus MARGIN,  capped at 1,

on the plan's own segments (gap_law.stage_segments, per-detector coverage of a gap layout) at the box sky, exact JKS
patterns (vernier._data). Grid 41 x 13 (x step 1/40 bin, y step 0.25 cycle); MARGIN = 2e-3 absolute covers the
grid interpolation (the ratio is smooth; a 4x refined grid moved the minimum by < 2e-4 on the N3
rows). Only the column-centre window (sc_a with one fd column, the de-chirped tile centre, fd_c = 0)
is supported: plans with cols.fd > 1 on an antenna 'f' provider fail closed (NotImplementedError). Typical values:
0.996-1.000 (Cas A, all-sky points, T_seg 4.7-25 h).
"""
import math

import numpy as np

N_EVAL = 256
NX, NY, Y_MAX = 41, 13, 1.5
MARGIN = 2.0e-3
LAW = ("every-orientation F-statistic window factor lambda_min((sum_s cap M_s)^-1 sum_s S^H E^-1 S) (antenna_f.py); "
       "psi-averaged tr form recorded")


def is_antenna_f(sp):
    return bool(sp) and sp.get("kind") == "sc_a" and sp.get("antenna", "per_detector") == "f"


def _provider(plan, k):
    st = plan["stages"][k]
    return {s["id"]: s for s in plan["spectra"]}.get(st.get("spectra"))


def stage_ratio_grid(plan, k, layout=None, n_eval=N_EVAL, nx=NX, ny=NY, y_max=Y_MAX, keep=None):
    """(ratio_bin [nx, ny], ratio_half [nx, ny], segments used) of stage k (module docstring).
    keep (keep mask, bool per stage segment): the numerator sums only the kept segments, the denominator all
    of them, so the ratio is the kept segments' F-statistic non-centrality over the uniform capture of ALL segments
    (window factor and dropped-segment loss in one every-orientation bound)."""
    from . import gap_law as _gl
    from .am_capture import _patterns, _eval_ab
    from .twins_spectra import sc_a_taps, sc_a_windows
    sp = _provider(plan, k)
    cols = sp.get("cols", {}) or {}
    if int(cols.get("fd", sp.get("n_col_fd", 1))) != 1 or int(cols.get("fdd", sp.get("n_col_fdd", 1))) != 1:
        raise NotImplementedError("antenna 'f' window factor: only one (fd, fdd) column is certified")
    R = int(sp.get("sc_R", 0)) or 0
    sky = plan["box"]["sky"]
    ra, dec = float(sky["ra"]), float(sky["dec"])
    dets = list((layout or {}).get("detectors") or plan["data"].get("detectors") or ("H1", "L1"))
    segs = _gl.stage_segments(plan, k)
    t0 = min(s[0] for s in segs)
    t1 = max(s[1] for s in segs)
    pats = _patterns(dets, ra, dec, t0, t1)
    gaps = layout is not None and _gl.is_gap_layout(layout)
    ivs = {X: _gl._intervals(layout, X) for X in dets} if gaps else None
    N = int(n_eval)
    g, h = sc_a_taps(N, 0.0, R)
    Wb, Wh = sc_a_windows(N, g, h)
    j = np.arange(N, dtype=np.float64)
    tn = (j - 0.5 * N) / N
    xs = np.linspace(-0.5, 0.5, nx)
    ys = np.linspace(-y_max, y_max, ny)
    PH, CAP = {}, {}
    W2 = {0: np.abs(Wb) ** 2, 1: np.abs(Wh) ** 2}
    for wi, (W, sh) in enumerate(((Wb, 0.0), (Wh, 0.5))):   # rows iy * nx + ix
        Ex = np.exp(2j * np.pi * np.outer(xs + sh, j / N))
        PH[wi] = np.concatenate([Ex * (np.exp(1j * np.pi * y * tn * tn) * W)[None, :] for y in ys], axis=0)
        CAP[wi] = np.abs(PH[wi].sum(1) / N) ** 2
    G = nx * ny
    num = {0: np.zeros(G), 1: np.zeros(G)}                                   # psi-avg: sum_s tr(E^-1 S S^H)
    den = {0: np.zeros(G), 1: np.zeros(G)}                                   # sum_s cap tr M_s
    NM = {0: np.zeros((G, 2, 2), complex), 1: np.zeros((G, 2, 2), complex)}  # sum_s S^H E^-1 S
    DM = {0: np.zeros((G, 2, 2)), 1: np.zeros((G, 2, 2))}                    # sum_s cap M_s
    used = 0
    for i_seg, seg in enumerate(segs):
        kept = keep is None or bool(keep[i_seg])
        lo, hi = float(seg[0]), float(seg[1])
        tau = lo + (hi - lo) * (j + 0.5) / N
        Mj = np.zeros((N, 2, 2))
        for X in dets:
            a, b = _eval_ab(pats[X], tau)
            if gaps:
                _, cov = _gl._covered(ivs[X], lo, hi)
                m = np.zeros(N, dtype=bool)
                for ca, cb in cov:
                    m |= (tau >= ca) & (tau < cb)
                a = np.where(m, a, 0.0)
                b = np.where(m, b, 0.0)
            Mj[:, 0, 0] += a * a
            Mj[:, 0, 1] += a * b
            Mj[:, 1, 1] += b * b
        Mj[:, 1, 0] = Mj[:, 0, 1]
        Ms = Mj.sum(0)
        trM = float(np.trace(Ms))
        if not trM > 0.0:
            continue
        used += 1
        M4 = Mj.reshape(N, 4).astype(np.complex128)
        for wi in (0, 1):
            if not kept:          # dropped segment: denominator only
                den[wi] += CAP[wi] * trM
                DM[wi] += CAP[wi][:, None, None] * Ms[None, :, :]
                continue
            E = np.einsum("n,nij->ij", W2[wi], Mj)
            lam, V = np.linalg.eigh(E)
            if lam[0] <= 1e-10 * lam[1]:
                Ei = np.outer(V[:, 1], V[:, 1]) / lam[1]   # executor keeps channel 1 only (chi2_2): lower bound
            else:
                Ei = np.linalg.inv(E)
            S = (PH[wi] @ M4).reshape(G, 2, 2)
            ES = np.einsum("jk,xkl->xjl", Ei, S)
            NM[wi] += np.einsum("xji,xjl->xil", S.conj(), ES)
            num[wi] += np.real(np.einsum("xjl,xjl->x", S.conj(), ES))
            den[wi] += CAP[wi] * trM
            DM[wi] += CAP[wi][:, None, None] * Ms[None, :, :]
    worst = {}
    for wi in (0, 1):   # lambda_min(DM^-1 NM): ratio for every source orientation (Hermitian generalised eigenvalue)
        L = np.linalg.cholesky(DM[wi])
        Li = np.linalg.inv(L)
        A = Li @ NM[wi] @ np.conj(np.transpose(Li, (0, 2, 1)))
        A = 0.5 * (A + np.conj(np.transpose(A, (0, 2, 1))))
        worst[wi] = np.linalg.eigvalsh(A)[:, 0].reshape(ny, nx).T
    num = {wi: num[wi].reshape(ny, nx).T for wi in num}
    den = {wi: den[wi].reshape(ny, nx).T for wi in den}
    rb = np.where(den[0] > 0, num[0] / np.maximum(den[0], 1e-300), 1.0)
    rh = np.where(den[1] > 0, num[1] / np.maximum(den[1], 1e-300), 1.0)
    return rb, rh, used, worst[0], worst[1]


_CACHE = {}


def stage_factor(plan, k, layout=None):
    """Certified window factor of stage k (1.0, None if the stage does not read an antenna 'f' provider)."""
    sp = _provider(plan, k)
    if not is_antenna_f(sp):
        return 1.0, None
    from . import gap_law as _gl
    segs = tuple((float(a), float(b)) for a, b, *_ in _gl.stage_segments(plan, k))
    sky = plan["box"]["sky"]
    keep = None
    if sp.get("keep_mask"):       # keep mask: kept segments only in the numerator (stage_ratio_grid)
        from . import antenna_keep as _ak
        keep = _ak.stage_keep(plan, k)[1]
    key = (segs, float(sky["ra"]), float(sky["dec"]), tuple(plan["data"].get("detectors") or ()),
           int(sp.get("sc_R", 0)), id(layout) if layout is not None else None)
    if keep is not None:
        key = key + (tuple(bool(v) for v in keep),)
    hit = _CACHE.get(key)
    if hit is None:
        rb, rh, used, wb, wh = stage_ratio_grid(plan, k, layout, keep=keep)
        hit = (float(min(wb.min(), wh.min())), float(rb.min()), float(rh.min()), used, float(min(rb.min(), rh.min())))
        if len(_CACHE) > 256:
            _CACHE.clear()
        _CACHE[key] = hit
    mn, mb, mh, used, mavg = hit
    fac = max(0.0, min(1.0, mn) - MARGIN)
    rec = {"k": k, "spectra": sp["id"], "kind": sp["kind"], "T_seg": float(sp["T_seg"]), "kappa_F": fac,
           "grid_min_worst": mn, "grid_min_psi_avg": mavg, "grid_min_bin": mb, "grid_min_half": mh, "segments": used, "margin": MARGIN, "law": LAW,
           "coverage": "layout" if layout is not None else "gap_free"}
    if keep is not None:
        rec["keep_mask"] = {"segments_kept": int(np.sum(keep)), "segments": int(len(keep)),
                            "law": "numerator over the kept segments, denominator over all (vernier.antenna_keep)"}
    return fac, rec


def apply_to_model(model, plan, layout=None):
    """Scale the non-centrality span L of every antenna 'f' stage by its certified window factor."""
    recs = []
    for st in model.stages:
        if st.k >= len(plan["stages"]):
            continue
        fac, rec = stage_factor(plan, st.k, layout)
        if rec is None:
            continue
        st.L = st.L * fac
        recs.append(rec)
    model.antenna_f = recs
    return model


def plan_factors(plan, layout=None):
    out = []
    for k in range(len(plan["stages"])):
        _, rec = stage_factor(plan, k, layout)
        if rec is not None:
            out.append(rec)
    return out
