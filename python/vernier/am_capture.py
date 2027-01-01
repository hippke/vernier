# SPDX-License-Identifier: GPL-3.0-or-later
"""Antenna-pattern (AM) capture factor of per-detector power providers.

Per-detector power providers (``fft_seg``, ``sc_a``, ``dib``, ``h4`` with the default ``antenna: "per_detector"``)
form, per segment s and detector X, the coherent power of the whitened band series with NO a(t), b(t) demodulation.
For a source with JKS amplitude pair v (cos and sin parts v_c, v_s) the detector-X term at the source template has the
non-centrality

    rho_{X,s}^2 = ((S_{X,s} . v_c)^2 + (S_{X,s} . v_s)^2) / n_{X,s},   S_{X,s} = sum_t (a_X(t), b_X(t)),

(n_{X,s} = samples of X in s), while the idealised stage law lambda_k = SNR_RATE L_k g(c) r_k / D^2 charges the full
F-statistic non-centrality v_c^T M v_c + v_s^T M v_s with M = sum_{s,t,X} (a_X, b_X)(a_X, b_X)^T. The ratio of the
two stage sums is bounded below, for EVERY source orientation, by the smallest generalised eigenvalue

    lambda_PD / lambda_F >= lambda_min(M^-1 Q),   Q = sum_{X,s} S_{X,s} S_{X,s}^T / n_{X,s}.

When the segment is short against a sidereal day (T_seg <~ 1 h) the factor is ~0.98; for long segments the antenna
modulation is resolved: the signal splits into a carrier at f and sidereal sidebands at f +- m / day (m = 1, 2), the
carrier keeps only |<F>_seg|^2 / <|F|^2>_seg and the best template of the stage is a SIDEBAND, 1/day away from the
source, outside the child windows of the following demodulated stages (diagnostic of design b1e18: its 25.2 h sc_a
stage keeps 0.00-0.26 on the source with exact patterns at Cas A; the certificate assumed ~0.7).

Averaged over the polarisation angle psi and the initial phase phi0 at fixed cos(iota), the JKS amplitude pairs are
isotropic (E[v_c v_c^T + v_s v_s^T] = kappa(c) I), so the population-averaged ratio is exactly

    E lambda_PD / E lambda_F = tr(Q) / tr(M)      (independent of cos iota),

which is the factor that keeps the idealised stage law (psi-averaged g(c), SNR_RATE) exact for per-detector power
on AVERAGE (MODE "psi_avg", the default before 0.2.0; env VERNIER_AM_MODE=psi_avg for audits; it overstates
depth by Jensen, see MODE "psi_cells" below). MODE "worst" (env VERNIER_AM_MODE=worst) uses lambda_min(M^-1 Q) instead, a bound for
every orientation (strict for single short segments, where H1/L1 make M nearly singular). Both are recorded.

The certificate multiplies the non-centrality span L_k of every stage that reads a per-detector power provider by
retained = factor (lower end of an arb enclosure) minus ABS_MARGIN, at the plan's box sky position, on the
plan's own segments (gap_law.stage_segments; per-detector SFT coverage when a gap layout is given). It is the same
product convention as the dominant-response 'ab' term (antenna_ab.py): exact at the source template; the interplay with the
lattice offset law r_k is the idealised model's (offset loss and AM loss multiply), which is second order for
T_seg << 1 day and irrelevant where the factor is small. Window: rectangular over the covered samples (the sc_a
filter's effective time window is close to rectangular; its capture vs exact demodulation is in r_k).

Antenna patterns: exact JKS (1998) patterns of vernier._data (LAL < 1e-5), at the detector time of every SSB sample.
Numerics: midpoint sums on a DT_GRID = 20 s grid (relative quadrature error < 2e-6 for the degree-2 trigonometric
integrands), arb 2x2 eigenvalue, ABS_MARGIN = 1e-3 absolute.

MODE "psi_cells" (the DEFAULT since 0.2.0; VERNIER_AM_MODE=psi_avg
or worst select the other laws for audits and for reproducing certificates made with the older default). psi_avg puts the psi-averaged ratio into
the non-centrality, but the certificate averages the MISS F(x; lambda) over the population and F is not linear in
lambda (Jensen): sources whose orientation has a small ratio are charged too much non-centrality. Per orientation the
ratio is exactly (cos/sin parts summed, phi0 cancels):

    rho(c, psi) = v_c^T Q v_c + v_s^T Q v_s  /  v_c^T M v_c + v_s^T M v_s
                = (q + eps(c) X_Q(w)) / (m + eps(c) X_M(w)),     w = 4 psi,
    q = tr(Q)/2, X_Q(w) = (Q11 - Q22)/2 cos w + Q12 sin w = R_Q cos(w - theta_Q) (same for M),
    eps(c) = (A+^2 - Ax^2) / (A+^2 + Ax^2) = ((1 - c^2)/2)^2 / ((1 + c^2)^2/4 + c^2)  in [0, 1], decreasing in c,

and lambda_PD(c, psi) = rho(c, psi) lambda_F(c) with the model's lambda_F(c) = SNR_RATE L g(c) / D^2 (the same
convention as "worst": the PD stage keeps the per-orientation fraction rho of what the F-statistic would see;
lambda_min(M^-1 Q) <= rho <= lambda_max(M^-1 Q) <= 1). psi is uniform, so w is uniform on the circle. Law: split w
into N_CELLS equal cells i and the c-range into the certifier's intervals [c_j, c_j+1]; on (cell i, interval j)

    rho >= rho_ij = max( lambda_min_lo, min over eps in {eps(c_j), eps(c_j+1)} min over w in cell i of rho(eps, w) )

rho is a linear-fractional (hence monotone) function of eps at fixed w, so its minimum over the eps-interval is at an
end; at fixed eps the minimum over a cell is the smaller end value or a stationary point, and d rho / dw = 0 is the
degree-1 trigonometric equation (m oQ - q oM) cos w + (q dM - m dQ) sin w + eps (oQ dM - dQ oM) = 0 (closed form,
at most two roots; cell_min_rho). F is decreasing in lambda and g is increasing, so for every c in [c_j, c_j+1]

    E_psi F(x; lambda_F(c) rho(c, psi) r) <= (1 / N_CELLS) sum_i F(x; lambda_F(c_j) rho_ij r)        (stage miss),

a finite psi-mixture evaluated by the existing twins / cert tables (no monotonicity of the PD miss in c is needed;
the other stages keep their left-endpoint argument). The union bound and the clipped power sum use E_psi beta_k per
stage (P(detect | c) = E_psi P(detect | c, psi) >= 1 - sum_k E_psi beta_k). Rigour: the M, Q entries +- REL_RAD sc
move rho by <= 6 d / (lambda_min(M) - 3 d), d = REL_RAD sc (arb lower end of lambda_min(M)), subtracted; float ratio x (1 - 1e-9);
minus ABS_MARGIN; capped to [0, 1]. As N_CELLS grows the law tends to the exact E_psi F (the step gap is
O(amplitude of rho / N_CELLS)). The stage's
L is scaled by s = max_ij rho_ij and the mixture factors rho_ij / s <= 1 are applied in the miss (StageModel.am_psi),
so tables built from L stay valid upper ends.
"""
import math

import numpy as np

DT_GRID = 20.0
REL_RAD = 1.0e-6
ABS_MARGIN = 1.0e-3
PD_KINDS = ("fft_seg", "sc_a", "dib", "h4")
N_CELLS = 32
DEFAULT_MODE = "psi_cells"          # default since 0.2.0 (was "psi_avg")
LAWS = {"psi_avg": "E_psi,phi0 lambda_PD = tr(Q)/tr(M) E_psi,phi0 lambda_F (am_capture.py)",
        "worst": "lambda_PD >= lambda_min(M^-1 Q) lambda_F for every orientation (am_capture.py)",
        "psi_cells": ("lambda_PD(c, psi) = rho(c, psi) lambda_F(c), stage miss <= psi-cell mixture of F at the cell / "
                      "c-interval minimum of rho (vernier.am_capture)")}


def mode():
    import os
    m = os.environ.get("VERNIER_AM_MODE", DEFAULT_MODE)
    if m not in LAWS:
        raise ValueError(f"VERNIER_AM_MODE {m!r} (known: {', '.join(LAWS)})")
    return m


def n_cells():
    import os
    n = int(os.environ.get("VERNIER_AM_PSI_CELLS", N_CELLS))
    if n < 4 or n % 4:
        raise ValueError(f"VERNIER_AM_PSI_CELLS {n} (multiple of 4, >= 4)")
    return n


def eps_pop(c):
    """eps(c) = (A+^2 - Ax^2) / (A+^2 + Ax^2) of the population node c = cos(iota) (module docstring)."""
    c = np.asarray(c, dtype=float)
    c2 = c * c
    return (0.25 * (1.0 - c2) ** 2) / (0.25 * (1.0 + c2) ** 2 + c2)


def rho_exact(M, Q, c, psi):
    """Per-orientation ratio rho(c, psi) (float; for tests and Monte-Carlo checks)."""
    e = eps_pop(c)
    w = 4.0 * np.asarray(psi, dtype=float)
    xq = 0.5 * (Q[0, 0] - Q[1, 1]) * np.cos(w) + Q[0, 1] * np.sin(w)
    xm = 0.5 * (M[0, 0] - M[1, 1]) * np.cos(w) + M[0, 1] * np.sin(w)
    return (0.5 * (Q[0, 0] + Q[1, 1]) + e * xq) / (0.5 * (M[0, 0] + M[1, 1]) + e * xm)


def _rho_parts(X):
    """(half trace, (X11 - X22)/2, X12) of a symmetric 2x2."""
    return 0.5 * (X[0, 0] + X[1, 1]), 0.5 * (X[0, 0] - X[1, 1]), X[0, 1]


def cell_min_rho(M, Q, eps, n_cells):
    """Exact minimum of rho(eps, w) over each cell w in [2 pi i / N, 2 pi (i+1) / N] (float): array [len(eps), N].

    rho = (q + eps X_Q(w)) / (m + eps X_M(w)); d rho / dw = 0 iff N' D - N D' = 0, which for degree-1 trigonometric N, D
    is the degree-1 equation  (m oQ - q oM) cos w + (q dM - m dQ) sin w + eps (oQ dM - dQ oM) = 0  (at most two roots).
    The cell minimum is the smaller of the two end values and the values at the roots inside the cell."""
    q, dq, oq = _rho_parts(Q)
    m, dm, om = _rho_parts(M)
    eps = np.asarray(eps, dtype=float)[:, None]
    N = int(n_cells)

    def rho(w):
        return (q + eps * (dq * np.cos(w) + oq * np.sin(w))) / (m + eps * (dm * np.cos(w) + om * np.sin(w)))

    wb = 2.0 * math.pi * np.arange(N + 1) / N
    vb = rho(wb[None, :])
    out = np.minimum(vb[:, :-1], vb[:, 1:])
    Rc, Ps, K = m * oq - q * om, q * dm - m * dq, oq * dm - dq * om
    H = math.hypot(Rc, Ps)
    if H > 0.0:
        phi = math.atan2(Ps, Rc)
        arg = -eps[:, 0] * K / H
        ok = np.abs(arg) <= 1.0
        a = np.arccos(np.clip(arg, -1.0, 1.0))
        rows = np.arange(eps.shape[0])
        for sgn in (1.0, -1.0):
            w = np.mod(phi + sgn * a, 2.0 * math.pi)
            v = (q + eps[:, 0] * (dq * np.cos(w) + oq * np.sin(w))) / (m + eps[:, 0] * (dm * np.cos(w) + om * np.sin(w)))
            ci = np.minimum((w / (2.0 * math.pi) * N).astype(int), N - 1)
            np.minimum.at(out, (rows[ok], ci[ok]), v[ok])
    return out


class PsiCells:
    """psi-cell law of one per-detector power stage (module docstring, MODE psi_cells).

    factors(n) -> (rel [n, N], w [N]): for population interval j = [j/n, (j+1)/n] and psi cell i the certified
    lower bound rho_ij = scale * rel[j, i] of the per-orientation capture ratio; cell weights w_i = 1/N."""

    def __init__(self, M, Q, lam_lo, n=None, margin=ABS_MARGIN, rel_rad=REL_RAD):
        import flint as fl
        self.M, self.Q = np.array(M, dtype=float), np.array(Q, dtype=float)
        self.N = int(n or n_cells())
        self.lam_lo, self.margin = float(lam_lo), float(margin)
        old = fl.ctx.prec
        fl.ctx.prec = 192
        try:
            sc = max(abs(float(x)) for x in np.concatenate([self.M.ravel(), self.Q.ravel()]))
            delta = rel_rad * sc
            m11, m22, m12 = (fl.arb(float(x), delta) for x in (self.M[0, 0], self.M[1, 1], self.M[0, 1]))
            hm, dm = (m11 + m22) / 2, (m11 - m22) / 2
            lmin_M = float((hm - (dm * dm + m12 * m12).sqrt()).lower())       # lambda_min(M) lower end
        finally:
            fl.ctx.prec = old
        # entries +- delta move q, dQ, oQ (and m, dM, oM) by <= delta each, so N and D by <= 3 delta (eps <= 1) and
        # rho = N / D (0 <= rho <= 1, D >= lambda_min(M)) by <= 6 delta / (lambda_min(M) - 3 delta); float: 1e-9 rel
        self.pert = (6.0 * delta / (lmin_M - 3.0 * delta)) if lmin_M > 3.0 * delta else math.inf
        self._tabs = {}
        self.scale = None

    def rho_lower(self, n):
        """rho_ij lower bounds (minus margin, in [0, 1]) for the n population intervals: array [n, N]."""
        e = eps_pop(np.arange(n + 1, dtype=float) / n)
        if math.isfinite(self.pert):
            v = cell_min_rho(self.M, self.Q, e, self.N)
            out = np.minimum(v[:-1], v[1:]) * (1.0 - 1e-9) - self.pert
        else:
            out = np.full((n, self.N), -np.inf)
        out = np.maximum(out, self.lam_lo)
        return np.clip(np.minimum(out, 1.0) - self.margin, 0.0, 1.0)

    def factors(self, n):
        hit = self._tabs.get(n)
        if hit is None:
            rho = self.rho_lower(n)
            s = self.scale if self.scale is not None else float(rho.max())
            rel = np.zeros_like(rho) if s <= 0.0 else np.minimum(1.0, rho / s * (1.0 - 1e-12))
            hit = (rel, np.full(self.N, 1.0 / self.N))
            self._tabs[n] = hit
        return hit

    def summary(self, n=400):
        rho = self.rho_lower(n)
        return {"N_cells": self.N, "rho_mean": float(rho.mean()), "rho_min": float(rho.min()),
                "rho_max": float(rho.max()), "n_c": n}


def psi_factors(st, n):
    """(rel [n, N], w [N]) of a StageModel with a psi-cell law, else None (used by twins / cert miss evaluators)."""
    law = getattr(st, "am_psi", None)
    return None if law is None else law.factors(n)


def is_per_detector_power(sp):
    """True for a power provider that sums per-detector coherent power without antenna demodulation."""
    return (sp.get("kind") in PD_KINDS and sp.get("emit", "power") == "power"
            and sp.get("antenna", "per_detector") == "per_detector")


def stage_provider(plan, k):
    st = plan["stages"][k]
    return {s["id"]: s for s in plan["spectra"]}.get(st.get("spectra"))


def _patterns(dets, ra, dec, t0, t1):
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
    t_det = tau - np.interp(t_det, tg, dl)
    return np.interp(t_det, tg, a), np.interp(t_det, tg, b)


def stage_matrices(plan, k, layout=None, dt=DT_GRID, sky=None):
    """(M, Q, segments used) of stage k for per-detector power (module docstring); 2x2 float64."""
    from . import gap_law as _gl
    sky = sky or plan["box"]["sky"]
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
        any_X = False
        for X in dets:
            a, b = _eval_ab(pats[X], tau)
            if gaps:
                _, cov = _gl._covered(ivs[X], lo, hi)
                m = np.zeros(n, dtype=bool)
                for ca, cb in cov:
                    m |= (tau >= ca) & (tau < cb)
                if not m.any():
                    continue
                a, b = a[m], b[m]
            nX = a.size
            S = np.array([a.sum(), b.sum()])
            M += np.array([[np.dot(a, a), np.dot(a, b)], [np.dot(a, b), np.dot(b, b)]])
            Q += np.outer(S, S) / float(nX)
            any_X = True
        used += int(any_X)
    return M, Q, used


def trace_ratio_lower(M, Q, rel_rad=REL_RAD):
    """Lower end of an arb enclosure of tr(Q) / tr(M) (inputs +- rel_rad)."""
    import flint as fl
    old = fl.ctx.prec
    fl.ctx.prec = 192
    try:
        sc = max(abs(float(x)) for x in np.concatenate([M.ravel(), Q.ravel()]))
        num = fl.arb(float(Q[0, 0]), rel_rad * sc) + fl.arb(float(Q[1, 1]), rel_rad * sc)
        den = fl.arb(float(M[0, 0]), rel_rad * sc) + fl.arb(float(M[1, 1]), rel_rad * sc)
        return float((num / den).lower())
    finally:
        fl.ctx.prec = old


def retained_lower(M, Q, rel_rad=REL_RAD):
    """Lower end of an arb enclosure of lambda_min(M^-1 Q) for 2x2 symmetric M > 0, Q >= 0 (inputs +- rel_rad)."""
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
        lo_disc = max(0.0, float(disc.upper()))
        lam = (-b - fl.arb(lo_disc).sqrt()) / (2 * a)
        return float(lam.lower())
    finally:
        fl.ctx.prec = old


_CACHE = {}


def stage_retained(plan, k, layout=None):
    """Certified retained fraction of stage k's non-centrality (1.0 if it does not read per-detector power)."""
    sp = stage_provider(plan, k)
    if sp is None or not is_per_detector_power(sp):
        return 1.0, None
    if sp.get("keep_mask"):
        # keep-masked provider: the same law over the KEPT terms only (antenna_keep.am_retained)
        from . import antenna_keep as _ak
        return _ak.am_retained(plan, k, layout)
    from . import gap_law as _gl
    segs = tuple((float(a), float(b)) for a, b, *_ in _gl.stage_segments(plan, k))
    sky = plan["box"]["sky"]
    key = (segs, float(sky["ra"]), float(sky["dec"]), tuple(plan["data"].get("detectors") or ()),
           id(layout) if layout is not None else None)
    hit = _CACHE.get(key)
    if hit is None:
        M, Q, used = stage_matrices(plan, k, layout)
        hit = (trace_ratio_lower(M, Q), retained_lower(M, Q), used, M, Q)
        if len(_CACHE) > 256:
            _CACHE.clear()
        _CACHE[key] = hit
    tr, lam, used, M, Q = hit
    md = mode()
    psi = None
    if md == "psi_cells":
        psi = PsiCells(M, Q, lam)
        ret = float(psi.rho_lower(400).max())
        psi.scale = ret
    else:
        ret = max(0.0, min(1.0, tr if md == "psi_avg" else lam) - ABS_MARGIN)
    rec = {"k": k, "spectra": sp["id"], "kind": sp["kind"], "T_seg": float(sp["T_seg"]), "retained": ret,
           "mode": md, "trace_ratio": tr, "lambda_min": lam, "segments": used,
           "coverage": "layout" if layout is not None else "gap_free", "margin": ABS_MARGIN, "law": LAWS[md]}
    if psi is not None:
        rec["psi_cells"] = psi.summary()
        rec["psi_cells"]["L_scale"] = ret
        rec["_psi"] = psi
    return ret, rec


def apply_to_model(model, plan, layout=None):
    """Scale the non-centrality span L of every per-detector power stage by its certified AM capture fraction.

    Off-bin shift law: the bin-centre factor times the stage's nominal offset law is not a joint bound (offbin_law.py);
    the twins laws have no per-segment capture table to shift, so a per-detector power stage fails closed here
    (offbin_law.NotCertifiable, a NotImplementedError: planner adapters fall back to the family-certified atlas row).
    VERNIER_OFFBIN=off restores the product law for audits and comparisons only (not a certified mode)."""
    import os
    from . import offbin_law as _ob
    recs = []
    for st in model.stages:
        if st.k >= len(plan["stages"]):
            continue
        ret, rec = stage_retained(plan, st.k, layout)
        if rec is None:
            continue
        if os.environ.get("VERNIER_OFFBIN", "on") != "off":
            raise _ob.NotCertifiable(f"stage {st.k}: " + _ob.NOT_CERTIFIABLE)
        st.L = st.L * ret
        psi = rec.pop("_psi", None)
        if psi is not None:
            st.am_psi = psi          # psi-cell mixture factors (<= 1) applied in the miss (twins / cert)
        recs.append(rec)
    model.am_capture = recs
    return model


def stage_psi_table(plan, k, layout=None, n=400, cells=None):
    """psi-cell law of stage k for FAMILY certifiers: (rho [n, N], w [N]) with rho[j, i] the certified lower
    bound of the per-orientation capture on population interval [j/n, (j+1)/n] and psi cell i (margin included), or
    None when the stage does not read per-detector power. A family certifier with an explicit population average over
    c_j = j/n replaces its scalar eta_k g(c_j) by g(c_j) rho[j, i] and averages its stage-k miss over i with weights
    w (sound: E_psi F(lambda rho) <= sum_i w_i F(lambda rho_ij), F decreasing in lambda)."""
    sp = stage_provider(plan, k)
    if sp is None or not is_per_detector_power(sp):
        return None
    M, Q, _ = stage_matrices(plan, k, layout)
    law = PsiCells(M, Q, retained_lower(M, Q), n=cells)
    return law.rho_lower(n), np.full(law.N, 1.0 / law.N)


def plan_factors(plan, layout=None):
    """[(k, retained)] of a plan's per-detector power stages (for reports and the atlas scan)."""
    out = []
    for k in range(len(plan["stages"])):
        ret, rec = stage_retained(plan, k, layout)
        if rec is not None:
            rec.pop("_psi", None)
            out.append(rec)
    return out
