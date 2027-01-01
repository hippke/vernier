# SPDX-License-Identifier: GPL-3.0-or-later
"""Antenna keep mask of short-segment power stages (idea from Lu, Palomba, Piccinni & Sun 2026, 2609.12476).

A per-detector power provider (fft_seg / sc_a power, antenna per_detector) sums one chi2_2 term per (segment s,
detector X) with EQUAL weights, although the term's expected signal power is proportional to its covered time times the
antenna power of X at the segment's sidereal phase (for T_seg of hours it varies by a factor > 10 at Cas A).  The plan
key ``spectra[].keep_mask`` (array of 0/1, index s * n_det + d over the provider's resolved segments, executor
src/exec/gapseg.h vn_x_term_kept) drops the weakest terms: a dropped term is treated exactly like a min_valid_frac-masked
term (no FFT, no power, not counted by adapt_dof), so with select.adapt_dof the null law of every tile stays
chi2(2 x kept active terms) exactly and the stage keeps its planned pass fraction q_t.

Mask (``make_mask``): every term's population-mean share of the signal power, at the box sky with Vernier's exact JKS
patterns (antenna_ab._patterns / _eval_ab) on the covered samples of the data layout, averaged over the orientation
prior (cos iota uniform, weight g(c); psi uniform; phi0 drops out); keep the fraction ``phi`` with the largest share.

Retained power (``stage_retained``): for every orientation the kept terms carry at least
    lambda_min(M^-1 Q) of the non-centrality of ALL active terms of the stage,  M = sum_active m_sX m_sX^T / n_sX,
    Q = sum_kept m_sX m_sX^T / n_sX  (per-detector demodulated power of a term: rank-1 form in the JKS amplitudes),
the antenna_ab construction (ratio of two sums of non-negative quadratic forms >= smallest generalised eigenvalue,
worst case over orientation).  The base stage law (family certificate, incl. any AM-capture factor) is kept and its
lambda multiplied by this fraction.
Depth (``depth_factor``): DIAGNOSTIC ONLY (surrogate-ratio estimate; never a certificate: the gap_law cap of 1
applies and masking gets no approximate credit).  D90 of the plan's surrogate ladder
with the kept stages at (L x retained, dof = 2 x kept active terms, x = Q^-1_{chi2, dof}(q_t)) over D90 of the
surrogate with all terms.

Rigorous certificate (section at the end of this module): the kept-term capture in the per-detector AM-capture law
(am_capture over the KEPT terms, arb), stage dof 2 x kept, keep thresholds (null tail >= the base tail), and either
(a) the twin-composed certificate (twins.ladder_model: am_capture / gap_law / gapseg hooks count kept terms only),
(b) the dominance transfer certify_keep for family (atlas) certificates (factor <= 1: the cap), or
(c) the family certifier itself with the per-stage override (credited depth; N2 rows: data/frontier_keep.jsonl).
Antenna 'f' providers take one mask entry per segment (window factor over the kept segments, dof 4 x kept).
"""
import math

import numpy as np
from scipy import stats

from . import antenna_ab as _ab
from . import gap_law as _gl
from . import twins as _tw

DT_GRID = 20.0


def _is_pd_power(sp):
    return sp.get("kind") in ("fft_seg", "sc_a") and sp.get("emit", "power") == "power" and \
        sp.get("antenna", "per_detector") == "per_detector"


def provider_terms(plan, sid, layout, dt=DT_GRID):
    """Per resolved provider segment s and detector d: (MF [2x2], MP [2x2], covered seconds). Arrays (n_seg, n_det)."""
    sp = {s["id"]: s for s in plan["spectra"]}[sid]
    sky = plan["box"]["sky"]
    ra, dec = float(sky["ra"]), float(sky["dec"])
    dets = list(plan["data"]["detectors"])
    prov = _gl._provider_segments(plan, sp)
    t0 = min(a for a, _ in prov)
    t1 = max(b for _, b in prov)
    pats = _ab._patterns(dets, ra, dec, t0, t1)
    gaps = layout is not None and _gl.is_gap_layout(layout)
    ivs = {X: _gl._intervals(layout, X) for X in dets} if gaps else None
    n_seg, n_det = len(prov), len(dets)
    MF = np.zeros((n_seg, n_det, 2, 2))
    MP = np.zeros((n_seg, n_det, 2, 2))
    cov = np.zeros((n_seg, n_det))
    for s, (a0, b0) in enumerate(prov):
        n = max(1, int(round((b0 - a0) / dt)))
        h = (b0 - a0) / n
        tau = a0 + h * (np.arange(n) + 0.5)
        for d, X in enumerate(dets):
            a, b = _ab._eval_ab(pats[X], tau)
            if gaps:
                _, cv = _gl._covered(ivs[X], a0, b0)
                m = np.zeros(n, dtype=bool)
                for ca, cb in cv:
                    m |= (tau >= ca) & (tau < cb)
            else:
                m = np.ones(n, dtype=bool)
            c = float(m.sum()) * h
            a = np.where(m, a, 0.0)
            b = np.where(m, b, 0.0)
            MF[s, d] = h * np.array([[np.sum(a * a), np.sum(a * b)], [np.sum(a * b), np.sum(b * b)]])
            mv = h * np.array([np.sum(a), np.sum(b)])
            MP[s, d] = np.outer(mv, mv) / c if c > 0 else 0.0
            cov[s, d] = c
    return MF, MP, cov


def _orientations(nc=24, npsi=12):
    c = (np.arange(nc) + 0.5) / nc
    psi = (np.arange(npsi) + 0.5) / npsi * (0.5 * math.pi)
    C, P = np.meshgrid(c, psi, indexing="ij")
    C, P = C.ravel(), P.ravel()
    Ap, Ax = 0.5 * (1 + C * C), C
    vc = np.stack([Ap * np.cos(2 * P), Ap * np.sin(2 * P)], 1)
    vs = np.stack([-Ax * np.sin(2 * P), Ax * np.cos(2 * P)], 1)
    return C, vc, vs


def term_shares(MP):
    """Population-mean share of the provider's signal power per term, shape (n_seg, n_det) (sums to 1)."""
    C, vc, vs = _orientations()
    Ms = MP.reshape(-1, 2, 2)
    lam = np.einsum("va,iab,vb->vi", vc, Ms, vc) + np.einsum("va,iab,vb->vi", vs, Ms, vs)
    tot = lam.sum(1, keepdims=True)
    f = np.where(tot > 0, lam / np.where(tot > 0, tot, 1.0), 0.0)
    g = _tw.g_pop(C)
    return ((g[:, None] * f).sum(0) / g.sum()).reshape(MP.shape[:2])


def make_mask(plan, sid, layout, phi):
    """0/1 keep mask (list, index s * n_det + d) keeping the fraction phi of the active terms with the largest share.
    Antenna 'f' providers: one entry per segment, share = tr of the segment's F-statistic form."""
    sp = {s["id"]: s for s in plan["spectra"]}[sid]
    if _is_f(sp):
        MF, MP, cov = provider_terms(plan, sid, layout)
        sh = np.einsum("sdii->s", MF)
        act = cov.sum(1) > 0
        n_keep = max(1, int(round(phi * int(act.sum()))))
        order = np.argsort(-np.where(act, sh, -1.0), kind="stable")
        keep = np.zeros(sh.size, dtype=int)
        keep[order[:n_keep]] = 1
        keep[~act] = 0
        return keep.tolist()
    MF, MP, cov = provider_terms(plan, sid, layout)
    Ef = term_shares(MP)
    act = cov.ravel() > 0
    n_keep = max(1, int(round(phi * int(act.sum()))))
    order = np.argsort(-np.where(act, Ef.ravel(), -1.0), kind="stable")
    keep = np.zeros(Ef.size, dtype=int)
    keep[order[:n_keep]] = 1
    keep[~act] = 0
    return keep.tolist()


def mark_plan(plan, phi, layout, tmax=None, adapt=None, mask_layout="layout", with_f=True):
    """Set keep_mask (fraction phi) on every per-detector power provider (T_seg <= tmax if given) in place, and on the
    stages that read them dof = 2 x kept terms (gap-free count) and the threshold x' of keep_threshold (null tail >= the
    base stage's for chi2_tail stages, <= for the final stage: false-alarm bound kept), q / q_t = Q_{d'}(x').
    adapt (default: True iff layout is a gap layout) adds select.adapt_dof (gapseg.adapt_plan rule) so that on gapped
    data the executor lowers x to Q^-1_{d_act}(q_t).  mask_layout "layout" chooses the mask on `layout`'s coverage,
    "gap_free" on full coverage.  Returns the provider ids."""
    from . import gapseg as _gs
    ids = []
    lay_m = layout if mask_layout == "layout" else None
    for sp in plan["spectra"]:
        if (_is_pd_power(sp) or (with_f and _is_f(sp))) and (tmax is None or float(sp["T_seg"]) <= tmax):
            sp["keep_mask"] = make_mask(plan, sp["id"], lay_m, phi)
            ids.append(sp["id"])
    stages = [k for k, st in enumerate(plan["stages"]) if st["spectra"] in ids]
    K = len(plan["stages"])
    for k in stages:
        st = plan["stages"][k]
        sel = st["select"]
        xb, db = base_stage_threshold(st)
        dk = keep_dof(plan, k, base_dof=db)
        if sel["kind"] == "union_final" or k == K - 1:
            xk = final_keep_threshold(float(sel["x"]), int(sel.get("dof", db)), dk)
        else:
            xk = keep_threshold(xb, db, dk)
        sel["dof"] = dk
        sel["x"] = xk
        q = float(stats.chi2.sf(xk, dk))
        if sel["kind"] == "chi2_tail":
            sel["q"] = q
        if "q_t" in sel:
            sel["q_t"] = q
    if adapt is None:
        adapt = layout is not None and _gl.is_gap_layout(layout)
    if adapt and any(int(plan["stages"][k]["select"]["dof"]) != 2 * kept_terms(plan, k) for k in stages
                     if not _is_f(_sp_of_stage(plan, k))):
        adapt = False      # the executor's adapt_dof counts 2 dof per term: only for 2-dof-per-term stages
    if adapt and stages:
        ad = _gs.adapt_plan(plan, frac=0.0, stages=stages)
        plan["stages"] = ad["stages"]
    return ids


def final_keep_threshold(x_ref, d_ref, d_keep):
    """Smallest float32 x' with Q_{d'}(x') <= Q_d(x_ref) certified (final stage: the false-alarm term does not grow)."""
    from . import cert as _cert
    q_lo = _cert.arb_lo(_cert.arb_chi2_sf(float(x_ref), int(d_ref)))
    x = float(stats.chi2.isf(q_lo, int(d_keep)))

    def ok(v):
        return _cert.arb_hi(_cert.arb_chi2_sf(v, int(d_keep))) <= q_lo

    hi = x * (1 + 1e-6)
    while not ok(hi):
        hi *= 1 + 1e-6
    lo = x * (1 - 1e-6)
    while ok(lo):
        lo *= 1 - 1e-6
    while hi - lo > 1e-10 * hi:
        mid = 0.5 * (lo + hi)
        if ok(mid):
            hi = mid
        else:
            lo = mid
    v = float(np.float32(hi))
    if v < hi:
        v = float(np.nextafter(np.float32(v), np.float32(np.inf)))
    assert ok(v)
    return v


def _stage_term_index(plan, k):
    """Indices (s) of the provider segments stage k reads (central N, as the combiners and adapt_dof)."""
    st = plan["stages"][k]
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    n_prov = len(_gl._provider_segments(plan, sp))
    N = int(st["N"])
    s0 = (n_prov - N) // 2
    return np.arange(s0, s0 + N)


def stage_retained(plan, k, layout):
    """(retained, kept active terms, all active terms) of stage k; (1.0, n, n) for a stage without keep_mask."""
    st = plan["stages"][k]
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    if not _is_pd_power(sp):
        return 1.0, None, None
    MF, MP, cov = provider_terms(plan, sp["id"], layout)
    idx = _stage_term_index(plan, k)
    n_det = MF.shape[1]
    act = cov[idx] > 0
    km = np.asarray(sp.get("keep_mask") or [], dtype=int)
    keep = np.ones((MF.shape[0], n_det), dtype=bool)
    if km.size:
        flat = keep.ravel()
        flat[:min(km.size, flat.size)] = km[:flat.size] != 0
        keep = flat.reshape(keep.shape)
    kept = act & keep[idx]
    M = MP[idx][act].sum(0)      # all active terms' power forms: the base law's lambda (its AM capture stays as is)
    Q = MP[idx][kept].sum(0)
    if not km.size:
        return 1.0, int(act.sum()), int(act.sum())
    lam = _ab.retained_lower(M, Q)
    ret = max(0.0, min(1.0, lam) - _ab.ABS_MARGIN)
    return ret, int(kept.sum()), int(act.sum())


def depth_factor(plan_keep, layout, p_det=0.9):
    """APPROXIMATE surrogate-ratio depth factor of the keep mask (module docstring); dict with per-stage records."""
    from . import plan_law as _pl
    sur = _gl._surrogate_ladder(plan_keep)
    if layout is not None:
        sur, _ = _gl.apply_to_ladder(sur, plan_keep, layout)
    base = [dict(s) for s in sur]
    new = [dict(s) for s in sur]
    recs = []
    for k, st in enumerate(plan_keep["stages"]):
        ret, n_kept, n_all = stage_retained(plan_keep, k, layout)
        if n_kept is None:
            continue
        sel = st["select"]
        dof_full = int(sel.get("dof", 4 * int(st["N"])))
        q = float(sel.get("q_t", sel["q"] if sel["kind"] == "chi2_tail" and "q" in sel else
                          stats.chi2.sf(float(sel["x"]), dof_full)))
        d_all, d_kept = 2 * n_all, 2 * n_kept
        base[k].update(dof=d_all, x=float(stats.chi2.isf(q, d_all)))
        new[k].update(dof=d_kept, x=float(stats.chi2.isf(q, d_kept)), L=base[k]["L"] * ret)
        recs.append({"k": k, "retained": ret, "terms_kept": n_kept, "terms_active": n_all, "q_t": q})
    D0 = _pl.ladder_d90(base, p_det=p_det, tol=1e-5, conservative=False)
    D1 = _pl.ladder_d90(new, p_det=p_det, tol=1e-5, conservative=False)
    return {"factor": D1 / D0 if D0 > 0 else float("nan"), "D_surrogate_all": D0, "D_surrogate_keep": D1,
            "stages": recs, "class": "APPROXIMATE (surrogate-ratio, gap_law.depth_scale rule)"}


# =============================================================================================== keep-mask certificate
# Rigorous certificate of a keep-masked per-detector power stage.  Three pieces:
#
# (1) Capture of the kept terms (``stage_capture`` / ``am_retained``).  The per-detector AM-capture law (am_capture.py) charges a
#     per-detector power stage the fraction eta = tr(Q)/tr(M) (psi_avg) or lambda_min(M^-1 Q) (worst) of the
#     F-statistic non-centrality, Q = sum_{s,X} S_sX S_sX^T / n_sX.  The masked statistic sums only the kept terms, so
#     the same two identities hold with Q_kept = sum over KEPT terms:
#        E_psi,phi0 lambda_kept = tr(Q_kept)/tr(M) E_psi,phi0 lambda_F,   lambda_kept >= lambda_min(M^-1 Q_kept) lambda_F
#     (each term is a non-negative quadratic form in the JKS amplitudes; dropping terms only removes forms).  The
#     factor replaces am_capture's for the masked stage (arb lower end - ABS_MARGIN, mode as am_capture.mode()).
#     psi_cells (the default): the per-orientation law rho_keep(c, psi) = tr(Q_kept W) / tr(M W) with
#     am_capture's psi-cell mixture (dropping terms removes non-negative forms from the numerator only).
#     The null law is chi2(2 x kept active terms) exactly (dropped terms are not summed): stage dof 2 x kept.
#
# (2) Threshold (``keep_threshold``): x' with Q_{d'}(x') >= Q_d(x_ref) certified in arb (x_ref = the base stage's
#     threshold), rounded DOWN to a float32 value (the executor stores x as float), so the keep stage's null tail is
#     never below the base tail; the plan's own size certificate is recomputed from (x', d') anyway.
#
# (3) Dominance transfer (``dominance_factor``): a family certificate (atlas row, family certifier outside Vernier)
#     bounds the miss of stage k by a monotone, 1-Lipschitz (sup norm) functional of the stage's detection function
#     lambda -> 1 - F(x; d, lambda) evaluated at lambda = (law) / D^2 (mixtures over offset / orientation classes,
#     max or min over classes, the union sum and (.)_+ of the power bound are all of this kind).  If the keep stage
#     satisfies, with r = eta_keep / eta_all (its capture relative to the base stage's, same mode),
#        G(mu) := F(x'; d', r mu) <= F(x; d, f^2 mu) + EPS_DT     for every mu >= 0,                       (DT)
#     then at depth D' = f D every masked stage's miss bound is <= the base bound at D plus EPS_DT, every unmasked
#     stage's bound does not grow for f <= 1 (lambda ~ 1/D^2, miss decreasing in lambda), so P_det(D') >= P_det(D) -
#     n_masked EPS_DT.  The family certifiers keep a power slack >= 1e-12 (cert.POWER_SLACK; N2 / N3 round certifiers
#     1e-9) > n EPS_DT, so D_cert' = f D_cert is certified.  f = 1 is the gap_law cap (no credit); f > 1 is only
#     allowed when EVERY stage of the plan reads a masked provider (otherwise the unmasked stages would lose).
#     (DT) is checked in arb on a lambda grid with monotonicity: G is decreasing and F increasing in the threshold
#     and decreasing in lambda, so G(mu_i) <= F(f^2 mu_{i+1}) at consecutive grid points implies (DT) on the cell; at
#     mu >= mu_eps (G(mu_eps) <= EPS_DT) (DT) holds trivially.
# The credited gain (f > 1 with unmasked stages) needs the family certifier itself with the per-stage override
# (dof d', threshold x', lambda x eta_keep); for the N2 family this is done by an offline design tool.
ABS_MARGIN = 1.0e-3
REL_RAD = 1.0e-6
EPS_DT = 1.0e-14
DT_LAM_RATIO = 1.0 + 2.0e-3


def _sp_of_stage(plan, k):
    st = plan["stages"][k]
    return {s["id"]: s for s in plan["spectra"]}.get(st.get("spectra"))


def _is_f(sp):
    return bool(sp) and sp.get("kind") == "sc_a" and sp.get("emit", "power") == "power" and \
        sp.get("antenna", "per_detector") == "f"


def has_keep(sp):
    return bool(sp) and bool(sp.get("keep_mask")) and (_is_pd_power(sp) or _is_f(sp))


def term_dof(sp):
    """dof of one summed term: 2 (per-detector power, chi2_2 per segment and detector) or 4 (antenna 'f': chi2_4 per
    segment)."""
    return 4 if _is_f(sp) else 2


def stage_keep(plan, k):
    """(term indices s of stage k [provider segments, executor's central rule], kept bool (n_s, n_det)) or None."""
    sp = _sp_of_stage(plan, k)
    if not has_keep(sp):
        return None
    st = plan["stages"][k]
    if abs(float(st["T"]) - float(sp["T_seg"])) > 1e-6 * float(sp["T_seg"]):
        raise NotImplementedError(f"stage {k}: keep_mask on a stage with T != T_seg of its power provider")
    idx = _stage_term_index(plan, k)
    n_det = 1 if _is_f(sp) else len(plan["data"]["detectors"])     # 'f': one entry per segment
    if _is_f(sp):
        segs = [tuple(v[:2]) for v in _gl.stage_segments(plan, k)]
        prov = _gl._provider_segments(plan, sp)
        if segs != [tuple(prov[s]) for s in idx]:
            raise NotImplementedError(f"stage {k}: stage segments differ from the executor's central provider segments")
    km = np.asarray(sp["keep_mask"], dtype=int)
    n_prov = len(_gl._provider_segments(plan, sp))
    flat = np.ones(n_prov * n_det, dtype=bool)
    flat[:min(km.size, flat.size)] = km[:flat.size] != 0
    kept = flat.reshape(n_prov, n_det)[idx]
    return idx, (kept[:, 0] if _is_f(sp) else kept)


def term_dof_of(plan, k, base_dof):
    """dof per summed term of stage k in the base stage's own convention: base_dof / (all terms of the stage).
    Per-detector power: 2 (one bin) or 4 (the P2 detection convention of some round designs); antenna 'f': 4."""
    sp = _sp_of_stage(plan, k)
    n_det = 1 if _is_f(sp) else len(plan["data"]["detectors"])
    n_all = int(plan["stages"][k]["N"]) * n_det
    c, r = divmod(int(base_dof), n_all)
    if r or c not in ((4,) if _is_f(sp) else (2, 4)):
        raise NotImplementedError(f"stage {k}: base dof {base_dof} is not 2 or 4 per term ({n_all} terms)")
    return c


def keep_dof(plan, k, base_dof=None):
    """dof of a masked stage on gap-free data: (dof per term) x kept terms (None without a mask).  The dof per term is
    the base stage's (base_dof: its select.dof or model dof); without base_dof it is read from the masked plan's own
    select.dof (= per-term dof x kept, checked)."""
    sk = stage_keep(plan, k)
    if sk is None:
        return None
    nk = int(sk[1].sum())
    if base_dof is not None:
        return term_dof_of(plan, k, base_dof) * nk
    d = int(plan["stages"][k]["select"].get("dof", 0))
    if nk <= 0 or d % nk or d // nk not in ((4,) if _is_f(_sp_of_stage(plan, k)) else (2, 4)):
        raise ValueError(f"stage {k}: select.dof {d} is not 2 or 4 x {nk} kept terms")
    return d


def kept_terms(plan, k):
    """Kept (segment, detector) terms of stage k on gap-free data (all terms active), or None without a mask."""
    sk = stage_keep(plan, k)
    return None if sk is None else int(sk[1].sum())


def stage_capture(plan, k, layout=None, dt=DT_GRID):
    """(M, Q_all, Q_kept, n_active, n_kept) of a masked stage k: M the F-statistic form of all covered samples, Q_* the
    per-detector power forms S S^T / n of the active / kept terms (am_capture conventions: midpoint grid dt, exact JKS
    patterns at the box sky, per-detector SFT coverage when a gap layout is given)."""
    sk = stage_keep(plan, k)
    if sk is None:
        raise ValueError(f"stage {k} has no keep_mask")
    idx, keep = sk
    sp = _sp_of_stage(plan, k)
    sky = plan["box"]["sky"]
    ra, dec = float(sky["ra"]), float(sky["dec"])
    dets = list(plan["data"]["detectors"])
    prov = _gl._provider_segments(plan, sp)
    segs = [prov[s] for s in idx]
    pats = _ab._patterns(dets, ra, dec, min(a for a, _ in segs), max(b for _, b in segs))
    gaps = layout is not None and _gl.is_gap_layout(layout)
    ivs = {X: _gl._intervals(layout, X) for X in dets} if gaps else None
    M = np.zeros((2, 2))
    Qa = np.zeros((2, 2))
    Qk = np.zeros((2, 2))
    n_act = n_kept = 0
    for j, (lo, hi) in enumerate(segs):
        n = max(1, int(round((hi - lo) / dt)))
        h = (hi - lo) / n
        tau = lo + h * (np.arange(n) + 0.5)
        for d, X in enumerate(dets):
            a, b = _ab._eval_ab(pats[X], tau)
            if gaps:
                _, cv = _gl._covered(ivs[X], lo, hi)
                m = np.zeros(n, dtype=bool)
                for ca, cb in cv:
                    m |= (tau >= ca) & (tau < cb)
                if not m.any():
                    continue
                a, b = a[m], b[m]
            S = np.array([a.sum(), b.sum()])
            M += np.array([[np.dot(a, a), np.dot(a, b)], [np.dot(a, b), np.dot(b, b)]])
            P = np.outer(S, S) / float(a.size)
            Qa += P
            n_act += 1
            if keep[j, d]:
                Qk += P
                n_kept += 1
    return M, Qa, Qk, n_act, n_kept


_CAP_CACHE = {}


def _capture_bounds(plan, k, layout):
    sp = _sp_of_stage(plan, k)
    sky = plan["box"]["sky"]
    key = (tuple(sp["keep_mask"]), sp["id"], float(sp["T_seg"]), k, int(plan["stages"][k]["N"]),
           float(sky["ra"]), float(sky["dec"]), tuple(plan["data"]["detectors"]), float(plan["box"]["ref_time_gps"]),
           tuple(float(x) for x in plan["data"]["window_gps"]), float(plan["data"]["T_read"]),
           id(layout) if layout is not None else None)
    hit = _CAP_CACHE.get(key)
    if hit is None:
        from . import am_capture as _am
        M, Qa, Qk, n_act, n_kept = stage_capture(plan, k, layout)
        hit = {"tr_all": _am.trace_ratio_lower(M, Qa), "lam_all": _am.retained_lower(M, Qa),
               "tr_keep": _am.trace_ratio_lower(M, Qk), "lam_keep": _am.retained_lower(M, Qk),
               "tr_all_hi": _trace_ratio_upper(M, Qa), "lam_all_hi": _lam_min_upper(M, Qa),
               "n_active": n_act, "n_kept": n_kept, "M": M, "Q_all": Qa, "Q_keep": Qk}
        if len(_CAP_CACHE) > 256:
            _CAP_CACHE.clear()
        _CAP_CACHE[key] = hit
    return hit


def _trace_ratio_upper(M, Q, rel_rad=REL_RAD):
    import flint as fl
    old = fl.ctx.prec
    fl.ctx.prec = 192
    try:
        sc = max(abs(float(x)) for x in np.concatenate([M.ravel(), Q.ravel()]))
        num = fl.arb(float(Q[0, 0]), rel_rad * sc) + fl.arb(float(Q[1, 1]), rel_rad * sc)
        den = fl.arb(float(M[0, 0]), rel_rad * sc) + fl.arb(float(M[1, 1]), rel_rad * sc)
        return float((num / den).upper())
    finally:
        fl.ctx.prec = old


def _lam_min_upper(M, Q, rel_rad=REL_RAD):
    """Upper end of an arb enclosure of lambda_min(M^-1 Q) (2x2)."""
    import flint as fl
    old = fl.ctx.prec
    fl.ctx.prec = 192
    try:
        sc = max(abs(float(x)) for x in np.concatenate([M.ravel(), Q.ravel()]))

        def ball(x):
            return fl.arb(float(x), rel_rad * sc)

        m11, m22, m12 = ball(M[0, 0]), ball(M[1, 1]), ball(M[0, 1])
        q11, q22, q12 = ball(Q[0, 0]), ball(Q[1, 1]), ball(Q[0, 1])
        a = m11 * m22 - m12 * m12
        b = -(q11 * m22 + q22 * m11 - 2 * q12 * m12)
        c = q11 * q22 - q12 * q12
        disc = b * b - 4 * a * c
        lo_disc = max(0.0, float(disc.lower()))      # sqrt lower bound -> root upper bound
        lam = (-b - fl.arb(lo_disc).sqrt()) / (2 * a)
        return float(lam.upper())
    finally:
        fl.ctx.prec = old


def am_retained(plan, k, layout=None):
    """am_capture.stage_retained for a masked stage: (retained of the kept terms, record)."""
    from . import am_capture as _am
    sp = _sp_of_stage(plan, k)
    c = _capture_bounds(plan, k, layout)
    md = _am.mode()
    psi = None
    if md == "psi_cells":
        # psi-cell law of am_capture over the KEPT terms (rho_keep(c, psi) = tr(Q_keep W) / tr(M W); the same
        # cell / interval minimum, perturbation and margin; L scaled by max rho_ij, mixture factors <= 1 in the miss)
        psi = _am.PsiCells(c["M"], c["Q_keep"], c["lam_keep"])
        ret = float(psi.rho_lower(400).max())
        psi.scale = ret
    else:
        raw = c["tr_keep"] if md == "psi_avg" else c["lam_keep"]
        ret = max(0.0, min(1.0, raw) - ABS_MARGIN)
    rec = {"k": k, "spectra": sp["id"], "kind": sp["kind"], "T_seg": float(sp["T_seg"]), "retained": ret,
           "mode": md, "trace_ratio": c["tr_keep"], "lambda_min": c["lam_keep"], "segments": int(len(_stage_term_index(plan, k))),
           "coverage": "layout" if layout is not None else "gap_free", "margin": ABS_MARGIN,
           "keep_mask": {"terms_kept": c["n_kept"], "terms_active": c["n_active"],
                         "trace_ratio_all": c["tr_all"], "lambda_min_all": c["lam_all"]},
           "law": _am.LAWS[md] + "; kept terms only (vernier.antenna_keep)"}
    if psi is not None:
        rec["psi_cells"] = psi.summary()
        rec["psi_cells"]["L_scale"] = ret
        rec["_psi"] = psi
    return ret, rec


def relative_capture(plan, k, layout=None):
    """r = (certified capture of the kept terms) / (capture of all active terms, upper end), mode of am_capture."""
    from . import am_capture as _am
    c = _capture_bounds(plan, k, layout)
    if _am.mode() == "psi_cells":
        # The base certificate charges the all-terms stage rho_all[j, i] (psi-cell law) or a constant below it;
        # the kept terms keep rho_keep[j, i] >= r rho_all[j, i] on every (interval, cell) with
        # r = min_ij rho_keep / rho_all (same deterministic code, margin included in both; rho_all = 0 cells charge 0)
        rk = _am.PsiCells(c["M"], c["Q_keep"], c["lam_keep"]).rho_lower(400)
        ra = _am.PsiCells(c["M"], c["Q_all"], c["lam_all"]).rho_lower(400)
        pos = ra > 0.0
        if not pos.any():
            return 0.0
        return float(np.min(rk[pos] / ra[pos])) * (1.0 - 1e-12)
    if _am.mode() == "psi_avg":
        lo, hi_all = c["tr_keep"], c["tr_all_hi"]
    else:
        lo, hi_all = c["lam_keep"], c["lam_all_hi"]
    return max(0.0, lo - ABS_MARGIN) / hi_all if hi_all > 0 else 0.0


# ------------------------------------------------------------------------------------------------ threshold (2)
def _f32_down(x):
    v = float(np.float32(x))
    if v > x:
        v = float(np.nextafter(np.float32(v), np.float32(-np.inf)))
    return v


TAIL_SLACK = 1.0e-6    # keep_threshold: Q_{d'}(x') >= (1 + TAIL_SLACK) Q_d(x_ref): a certified gap at lambda = 0 for (DT)


def keep_threshold(x_ref, d_ref, d_keep, slack=TAIL_SLACK):
    """Largest float32 x' (to ~1e-9) with Q_{d'}(x') >= (1 + slack) Q_d(x_ref) certified in arb (lower vs upper ends).
    The slack (relative 1e-6 more survivors of this stage) gives (DT) a certified margin at lambda -> 0."""
    from . import cert as _cert
    q_hi = _cert.arb_hi(_cert.arb_chi2_sf(float(x_ref), int(d_ref))) * (1.0 + slack)
    x = float(stats.chi2.isf(q_hi, int(d_keep)))

    def ok(v):
        return _cert.arb_lo(_cert.arb_chi2_sf(v, int(d_keep))) >= q_hi

    lo = x * (1 - 1e-6)
    while not ok(lo):
        lo *= 1 - 1e-6
    hi = x * (1 + 1e-6)
    while ok(hi):
        hi *= 1 + 1e-6
    while hi - lo > 1e-10 * hi:
        mid = 0.5 * (lo + hi)
        if ok(mid):
            lo = mid
        else:
            hi = mid
    xf = _f32_down(lo)
    assert ok(xf)
    return xf


# ------------------------------------------------------------------------------------------------ dominance (3)
class _Ncx2Cdf:
    """Two-sided arb bounds of F(lam) = P(ncx2_dof(lam) <= x) (cert.ncx2_cdf_table's Poisson-gamma series, cached
    polynomials; lower bound = truncated series, upper bound = series + tail weight x G_{J+1})."""
    _cache = {}

    def __new__(cls, x, dof, lam_max):
        key = (float(x), int(dof))
        obj = cls._cache.get(key)
        if obj is not None and obj.lam_max >= lam_max:
            return obj
        obj = super().__new__(cls)
        obj._build(float(x), int(dof), max(float(lam_max), 1.0))
        if len(cls._cache) > 64:
            cls._cache.clear()
        cls._cache[key] = obj
        return obj

    def _build(self, x, dof, lam_max):
        from . import cert as _cert
        fl = _cert._flint()
        self.fl, self.cert, self.lam_max = fl, _cert, lam_max
        arb, arb_poly = fl.arb, fl.arb_poly
        n = dof // 2
        y = arb(x) / 2
        mmax = lam_max / 2
        J = int(mmax + 20.0 * math.sqrt(mmax + 1.0) + 60)
        G = [y.gamma_lower(arb(n), regularized=1)]
        term = (-y).exp() * y ** n / arb(n + 1).gamma()
        for j in range(J + 1):
            G.append(G[-1] - term)
            term = term * y / (n + j + 1)
        coef_P, coef_Q = [], []
        f = arb(1)
        for j in range(J + 1):
            if j:
                f = f * j
            coef_P.append(G[j] / f)
            coef_Q.append(1 / f)
        self.P, self.Q, self.GJ1 = arb_poly(coef_P), arb_poly(coef_Q), G[J + 1]

    def lohi(self, lam):
        if lam > self.lam_max:
            raise ValueError("lambda above the series range")
        m = self.fl.arb(float(lam)) / 2
        em = (-m).exp()
        body = em * self.P(m)
        v = body + (1 - em * self.Q(m)) * self.GJ1
        return max(0.0, self.cert.arb_lo(body)), min(1.0, self.cert.arb_hi(v))


def _ncx2_cdf_lohi(x, dof, grid):
    """(lower, upper) arb bounds of P(ncx2_dof(lam) <= x) on a lambda grid."""
    F = _Ncx2Cdf(x, dof, float(np.max(grid)) if len(grid) else 1.0)
    out = np.array([F.lohi(l) for l in grid]).reshape(-1, 2)
    return out[:, 0], out[:, 1]


def _dt_holds(x_b, d_b, x_k, d_k, r, f, eps=EPS_DT, max_depth=14):
    """(DT) for one stage at depth factor f (comment (3) above): (True / False, largest residual violation).
    Adaptive certified grid: cell [mu_a, mu_b] passes if G_hi(mu_a) <= F_lo(s mu_b) + eps (G decreasing, F
    decreasing in lambda); failing cells are halved up to max_depth times."""
    s = f * f
    mu_hi = max(10.0, (x_k + 40.0 * math.sqrt(2.0 * x_k + 1.0)) / max(r, 1e-6))
    Gk = _Ncx2Cdf(x_k, d_k, r * mu_hi * 4.0)
    while Gk.lohi(r * mu_hi)[1] > eps:
        mu_hi *= 1.5
        Gk = _Ncx2Cdf(x_k, d_k, r * mu_hi * 4.0)
    Fb = _Ncx2Cdf(x_b, d_b, s * mu_hi * 4.0 + 1.0)
    G0 = Gk.lohi(0.0)[1]
    mu_lo = mu_hi
    while True:                      # first cell [0, mu_lo]: F(s mu_lo) + eps >= G(0) (keep_threshold's slack)
        mu_lo *= 0.25
        if mu_lo < 1e-14 * mu_hi:
            return False, float(G0 - Fb.lohi(0.0)[0])
        if Fb.lohi(s * mu_lo)[0] + eps >= G0:
            break
    n = int(math.ceil(math.log(mu_hi / mu_lo) / math.log(1.05))) + 1
    grid = list(mu_lo * 1.05 ** np.arange(n))
    gcache, fcache = {}, {}

    def g(mu):
        v = gcache.get(mu)
        if v is None:
            v = gcache[mu] = Gk.lohi(r * mu)[1]
        return v

    def fl_(mu):
        v = fcache.get(mu)
        if v is None:
            v = fcache[mu] = Fb.lohi(s * mu)[0]
        return v

    worst = -1.0
    stack = [(grid[i], grid[i + 1], 0) for i in range(len(grid) - 1)]
    while stack:
        a, b, dep = stack.pop()
        v = g(a) - (fl_(b) + eps)
        if v <= 0.0:
            continue
        if dep >= max_depth:
            return False, float(v)
        m = 0.5 * (a + b)
        stack.append((a, m, dep + 1))
        stack.append((m, b, dep + 1))
    return True, worst


def dominance_factor(x_b, d_b, x_k, d_k, r, allow_above_one=False, tol=1e-4):
    """Largest certified f (<= 1 unless allow_above_one) with (DT) for this stage; 0.0 if none in [0.5, 1]."""
    if _dt_holds(x_b, d_b, x_k, d_k, r, 1.0)[0]:
        if not allow_above_one:
            return 1.0
        lo, hi = 1.0, 1.5
        while _dt_holds(x_b, d_b, x_k, d_k, r, hi)[0]:
            lo, hi = hi, hi * 1.5
    else:
        lo, hi = 0.5, 1.0
        if not _dt_holds(x_b, d_b, x_k, d_k, r, lo)[0]:
            return 0.0
    while hi - lo > tol:
        mid = 0.5 * (lo + hi)
        if _dt_holds(x_b, d_b, x_k, d_k, r, mid)[0]:
            lo = mid
        else:
            hi = mid
    return lo


def base_stage_threshold(st_base):
    """(x_ref, d) of the base (unmasked) stage as the family certified it: d = select.dof (4 N), x_ref =
    min(plan x, Q^-1_d(q)) (the smaller threshold: F(x; d, .) increasing in x, so (DT) against it is conservative)."""
    sel = st_base["select"]
    d = int(sel.get("dof", 4 * int(st_base["N"])))
    x = float(sel["x"])
    if sel.get("kind") == "chi2_tail" and "q" in sel:
        x = min(x, float(stats.chi2.isf(float(sel["q"]), d)))
    return x, d


def certify_keep(plan_base, plan_keep, layout=None, unit_only=False, base_capture=True):
    """Dominance-transfer certificate of plan_keep (= plan_base + keep masks, thresholds from keep_threshold) relative to
    plan_base's family certificate: dict(factor f, per-stage records). D_cert(keep) = f x D_cert(base).
    base_capture: the base certificate already charges the masked stages their AM-capture / antenna 'f' window factor (the
    stored atlas does; then r = keep capture / base capture); False: r = the keep capture itself (a base
    certificate without the capture factor, e.g. rows certified before the AM-capture law)."""
    recs = []
    masked = []
    for k, st in enumerate(plan_keep["stages"]):
        if stage_keep(plan_keep, k) is None:
            continue
        masked.append(k)
    all_masked = len(masked) == len(plan_keep["stages"])
    f = 1.0 if not all_masked else float("inf")
    # unmasked stages whose threshold changed (e.g. a final threshold re-sized for the size term): (DT) with r = 1
    # and the same dof (raising x only lowers detection; never certified above the base)
    for k, st in enumerate(plan_keep["stages"]):
        if k in masked:
            continue
        sb, sk_ = plan_base["stages"][k]["select"], st["select"]
        db = int(sb.get("dof", 4 * int(plan_base["stages"][k]["N"])))
        dk = int(sk_.get("dof", 4 * int(st["N"])))
        if dk != db:
            raise ValueError(f"stage {k}: unmasked stage with changed dof {db} -> {dk}")
        xb, xk = float(sb["x"]), float(sk_["x"])
        if xk == xb:
            continue
        fk = 1.0 if xk < xb else (1.0 if unit_only and _dt_holds(xb, db, xk, dk, 1.0, 1.0)[0] else
                                  (0.0 if unit_only else dominance_factor(xb, db, xk, dk, 1.0)))
        recs.append({"k": k, "dof_base": db, "x_base": xb, "dof_keep": dk, "x_keep": xk, "r": 1.0, "f": fk,
                     "unmasked": True})
        f = min(f, fk)
    for k in masked:
        xb, db = base_stage_threshold(plan_base["stages"][k])
        sel = plan_keep["stages"][k]["select"]
        xk, dk = float(sel["x"]), int(sel["dof"])
        if dk != keep_dof(plan_keep, k, base_dof=db):
            raise ValueError(f"stage {k}: keep plan dof {dk} != (base dof per term) x kept terms "
                             f"{keep_dof(plan_keep, k, base_dof=db)}")
        if _is_f(_sp_of_stage(plan_keep, k)):
            from . import antenna_f as _af
            f_all, _ = _af.stage_factor(plan_base, k, layout)
            f_keep, _ = _af.stage_factor(plan_keep, k, layout)
            r = (f_keep / f_all if f_all > 0 else 0.0) if base_capture else f_keep
        elif base_capture:
            r = relative_capture(plan_keep, k, layout)
        else:
            r, _ = am_retained(plan_keep, k, layout)
        if unit_only:          # only "f = 1 certified?" (planner): no bisection
            fk = 1.0 if _dt_holds(xb, db, xk, dk, r, 1.0)[0] else 0.0
        else:
            fk = dominance_factor(xb, db, xk, dk, r, allow_above_one=all_masked)
        recs.append({"k": k, "dof_base": db, "x_base": xb, "dof_keep": dk, "x_keep": xk, "r": r, "f": fk})
        f = min(f, fk)
    if not masked:
        f = 1.0
    return {"factor": f, "all_masked": all_masked, "stages": recs, "eps": EPS_DT, "base_capture": bool(base_capture),
            "rule": "dominance transfer: F(x'; d', r mu) <= F(x; d, f^2 mu) + eps for all mu (vernier.antenna_keep)"}


# ------------------------------------------------------------------------------------------------ weights (step 4)
def make_weights(plan, sid, layout, phi1, w2):
    """2-level term weights (list, index s * n_det + d): 1 for the fraction phi1 of active terms with the largest
    population-mean power share, w2 for the rest (inactive terms: w2; they hold no data)."""
    m = make_mask(plan, sid, layout, phi1)
    return [1.0 if v else float(np.float32(w2)) for v in m]


def make_pop_weights(plan, sid, layout, levels=4):
    """Population term weights quantised to `levels` levels (list, index s * n_det + d): w ~ the population-mean power
    share of the term (term_shares), active terms split into equal-count bins by share, each bin weighted by its mean
    share relative to the top bin's (top level = 1); inactive terms take the lowest level (they hold no data)."""
    MF, MP, cov = provider_terms(plan, sid, layout)
    sp = {s["id"]: s for s in plan["spectra"]}[sid]
    if _is_f(sp):
        # Antenna 'f': one weight per segment, share = the segment's population-mean F-statistic power
        # (every-orientation form MF summed over detectors), the per-detector rule otherwise
        sh = term_shares(MF.sum(1)[:, None]).ravel()
        act = cov.sum(1) > 0
    else:
        sh = term_shares(MP).ravel()
        act = cov.ravel() > 0
    if sp.get("keep_mask"):
        # Weights on top of the keep mask: quantise over the KEPT active terms only (dropped terms are not
        # summed; their entries take the lowest level and never enter a statistic)
        km = np.ones(act.size, dtype=bool)
        kv = np.asarray(sp["keep_mask"], dtype=int)
        km[:min(kv.size, km.size)] = kv[:km.size] != 0
        act = act & km
    a = sh[act]
    edges = np.quantile(a, np.linspace(0, 1, levels + 1)[1:-1])
    lev = np.digitize(sh, edges)
    vals = np.array([a[np.digitize(a, edges) == j].mean() for j in range(levels)])
    vals = vals / vals.max()
    w = vals[lev]
    w[~act] = vals.min()
    return [float(np.float32(v)) for v in w]      # float32-exact: the executor stores term_weight as float


def mark_weights(plan, phi1=None, w2=None, layout=None, tmax=None, levels=None):
    """Set term_weight (2 levels 1 / w2 by share fraction phi1, or with `levels` the quantised population weights) on
    every per-detector power provider (T_seg <= tmax) in place and the weighted-chi2
    thresholds of the stages that read them (weighted_chi2.threshold at the stage's planned tail q; the final stage
    keeps a tail <= its base tail).  Returns [(stage, ws, ds, x, q_up)].  Plans with term_weight are measured-only
    (plan.uncertifiable_reasons): runs never report 'certified'. The N2 family certifier's weighted law assumes gap-free
    data (weighted plans cannot use adapt_dof) and measured below its depth on gapped data, so it is no certificate for
    gapped data until a gap-aware weighted law exists."""
    from . import weighted_chi2 as _wc
    ids = []
    for sp in plan["spectra"]:
        if (_is_pd_power(sp) or _is_f(sp)) and (tmax is None or float(sp["T_seg"]) <= tmax):
            sp["term_weight"] = (make_pop_weights(plan, sp["id"], layout, levels) if levels
                                 else make_weights(plan, sp["id"], layout, phi1, w2))
            ids.append(sp["id"])
    out = []
    base_rec = {}
    n_det = len(plan["data"]["detectors"])
    for k, st in enumerate(plan["stages"]):
        if st["spectra"] not in ids:
            continue
        sp = _sp_of_stage(plan, k)
        nd = 1 if _is_f(sp) else n_det
        idx = _stage_term_index(plan, k)
        tw = np.asarray(sp["term_weight"], dtype=np.float32).astype(float)    # the executor's float weights
        n_prov = len(_gl._provider_segments(plan, sp))
        full = np.ones(n_prov * nd)
        full[:min(tw.size, full.size)] = tw[:full.size]
        wst = full.reshape(n_prov, nd)[idx].ravel()
        sel = st["select"]
        dof_b = int(sel.get("dof", 4 * int(st["N"])))
        skp = stage_keep(plan, k)
        if skp is not None:
            # Keep mask + weights: only the kept terms are summed; dof per term of the provider (the masked
            # stage's select.dof = per-term dof x kept, checked)
            kept = np.asarray(skp[1]).ravel()
            wst = wst[kept]
            c = term_dof(sp)
            if c * int(kept.sum()) != dof_b:
                raise ValueError(f"stage {k}: select.dof {dof_b} != {c} x {int(kept.sum())} kept terms")
        else:
            c = term_dof_of(plan, k, dof_b)      # dof per term of the base stage
        lv = sorted(set(wst.tolist()), reverse=True)
        ws = lv
        ds = [c * int(np.sum(wst == w)) for w in lv]
        # Planned tail q_w = Q_{d_B}(x_B) (1 + W_TAIL_SLACK) of the BASE stage (x_B, d_B), so that the weighted
        # stage's false-alarm probability is certified >= the base stage's (a certified gap at lambda = 0 for the
        # dominance transfer of weighted_gapcert, as keep_threshold) and the per-tile weighted adapt_dof keeps q_w
        q_b = float(stats.chi2.sf(float(sel["x"]), dof_b))
        if sel["kind"] == "chi2_tail":
            q_b = max(q_b, float(sel["q"]))      # >= the base plan's adapt_plan q_t (chi2_tail: q)
        q = q_b * (1.0 + W_TAIL_SLACK)
        base_rec[str(k)] = {"x": float(sel["x"]), "q_t": sel.get("q_t")}
        x = _wc.threshold_fast(q, ws, ds, verify=True)
        sel["x"] = x
        sel["q_t"] = q
        sel.pop("adapt_dof", None)
        out.append((k, ws, ds, x, _wc.null_sf_upper(x, ws, ds)))
    # The other non-final power stages of a weighted plan get the same slack on their planned per-tile tail
    # (used by gapseg.adapt_plan): an adapted tile's threshold then keeps a tail >= the base stage's
    for k, st in enumerate(plan["stages"][:-1]):
        sel = st["select"]
        sp = _sp_of_stage(plan, k)
        if st["spectra"] in ids or "q_t" in sel or not (sp.get("kind") in ("fft_seg", "sc_a")
                                                         and sp.get("emit", "power") == "power"):
            continue
        q_b = float(stats.chi2.sf(float(sel["x"]), int(sel.get("dof", 4 * int(st["N"])))))
        if sel["kind"] == "chi2_tail":
            q_b = max(q_b, float(sel["q"]))
        base_rec[str(k)] = {"x": float(sel["x"]), "q_t": None}
        sel["q_t"] = q_b * (1.0 + W_TAIL_SLACK)
    # base thresholds for weighted_gapcert.base_plan (the certificate compares W with its base plan on the same data)
    plan.setdefault("meta", {})["weightfix"] = {"version": 1, "levels": levels, "phi1": phi1, "w2": w2,
                                                "base": base_rec}
    return out


W_TAIL_SLACK = 1.0e-4   # weighted / adapted stages of weighted plans: q_t = Q_{d_B}(x_B) (1 + W_TAIL_SLACK)
