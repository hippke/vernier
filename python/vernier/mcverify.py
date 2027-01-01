# SPDX-License-Identifier: GPL-3.0-or-later
"""Monte Carlo verification of a certificate against its twin model.

Independent of the certifier's numerics (no arb tables, no offset-law atoms):
  * null:   per stage, P0(chi2_dof >= x (1 - guard)) estimated from draws <= certified q_k (+ 4 sigma);
  * offset: offsets drawn uniformly in the A3* (BCC) Voronoi cell by lattice reduction of uniform points, so
            P(|delta|^2 / R^2 <= t) is checked against the certified CDF lower bound (a3star_cdf_lower);
  * power:  at the certified depth D_P, sources with c ~ U[0, 1) and continuous offsets; each stage statistic drawn
            from ncx2_dof(lambda) with the stage's retained power; the empirical miss of every stage must not exceed
            the certified beta_k (+ 4 sigma), and the empirical detection (all stages pass) must reach p_det (- 4 sigma).
A violation is a certified bound that the simulation contradicts beyond 4 sigma. The rounds' `mc_verify_*` scripts
are the model (N1, N3: 0 violations required).
"""
import math

import numpy as np

from . import twins as _tw

R_BCC = math.sqrt(5.0) / 4.0     # covering radius of the BCC lattice Z^3 u (Z^3 + 1/2)


def bcc_offsets(n, rng):
    """|delta|^2 / R^2 for delta uniform on the Voronoi cell of the BCC lattice (= A3*), by lattice reduction."""
    y = rng.random((n, 3))
    d1 = y - np.round(y)
    d2 = (y - 0.5) - np.round(y - 0.5)
    r1 = np.sum(d1 * d1, axis=1)
    r2 = np.sum(d2 * d2, axis=1)
    return np.minimum(r1, r2) / (R_BCC * R_BCC)


def _retained(stage, t, rng, cls=0):
    """Retained power of one stage for offsets t (continuous law for A3* lattice; atoms or worst-case envelope)."""
    lw = stage.law
    desc = lw.describe
    if desc.startswith("lattice a3star"):
        parts = dict(p.split("=") for p in desc.split()[2:])
        mu, sig = float(parts["mu"]), float(parts["sigma"])
        from . import retained as _ret
        return _ret.retained(mu, t, sig, amp=float(parts.get("gap_amp", 1.0)), law=parts.get("law", _ret.LINEAR))
    if lw.mode == "tail_bound":
        r, p, cw = lw.tail_classes()
        ci = cls if r.shape[0] > 1 else 0
        rc, pc, wc = r[ci], p[ci], cw[ci]
        # Draw a cell i ~ wc, then draw from the stochastically smallest distribution satisfying P(R >= r_{i,j}) >= p_{i,j}
        wc_norm = wc / wc.sum()
        cells = rng.choice(len(wc_norm), size=len(t), p=wc_norm)
        u = rng.random(len(t))
        out = np.zeros(len(t), dtype=float)
        for i in range(len(wc_norm)):
            mask = cells == i
            if not np.any(mask):
                continue
            order = np.argsort(rc[i])
            rs = rc[i][order]
            ps = np.maximum.accumulate(pc[i][order][::-1])[::-1]    # S(r_j) = max_{k >= j} p_k (nonincreasing)
            # For u in [0, 1): R = max {r_j : ps[j] >= 1 - u}, else 0 (inverse transform of CDF F(r) = 1 - S(r))
            # Equivalently, R >= r_j iff u >= 1 - ps[j] (so P(R >= r_j) = ps[j] exactly!)
            thr = 1.0 - ps                                          # nondecreasing in j
            idx = np.searchsorted(thr, u[mask], side="right") - 1
            out[mask] = np.where(idx >= 0, rs[np.clip(idx, 0, None)], 0.0)
        return out
    r, w = lw.classes()
    ci = cls if r.shape[0] > 1 else 0
    wsum = float(w[ci].sum())
    if wsum < 1.0 - 1e-12:
        vals = np.concatenate([[0.0], r[ci]])
        probs = np.concatenate([[1.0 - wsum], w[ci]])
    else:
        vals = r[ci]
        probs = w[ci] / wsum
    return vals[rng.choice(len(probs), size=len(t), p=probs)]


def verify(model, cert=None, D=None, p_det=0.9, n_null=400000, n_sig=40000, n_off=400000, seed=1, nsig=4.0):
    """Run the checks; returns {'violations': [...], 'checks': [...]} (violations empty = pass)."""
    rng = np.random.default_rng(seed)
    viol, checks = [], []
    D = D if D is not None else (cert["power"]["D_P"] if cert else model.depth(p_det))
    q_cert = [float(v) for v in cert["q14"]["tails"]] if cert else model.tails()
    # offset law
    t = bcc_offsets(n_off, rng)
    for tt in (0.1, 0.25, 0.5, 0.75, 0.9):
        emp = float(np.mean(t <= tt))
        lb = float(_tw.a3star_cdf_lower(tt))
        tol = nsig * math.sqrt(max(emp * (1 - emp), 1e-12) / n_off)
        checks.append(("offset_cdf", tt, emp, lb))
        if lb > emp + tol:
            viol.append(f"offset law: certified P(t <= {tt}) >= {lb:.6f} but MC {emp:.6f}")
    if t.max() > 1.0 + 1e-9:
        viol.append("offset law: |delta| above the covering radius")
    # null tails (only where the tail is large enough to be resolved)
    for st, q in zip(model.stages, q_cert):
        if q * n_null < 20:
            continue
        x = rng.chisquare(st.dof, size=n_null)
        emp = float(np.mean(x >= st.x * (1 - _tw.THRESH_GUARD)))
        tol = nsig * math.sqrt(q * (1 - q) / n_null)
        checks.append(("null", st.k, emp, q))
        if emp > q + tol:
            viol.append(f"stage {st.k}: null pass rate {emp:.3e} > certified q {q:.3e}")
    # power at D
    c = rng.random(n_sig)
    g = _tw.g_pop(c)
    passed = np.ones(n_sig, dtype=bool)
    beta_cert = None
    if cert:
        beta_cert = [float(m["beta_at_D_P"]["hi"]) for m in cert["power"]["miss"]]
    for i, st in enumerate(model.stages):
        tk = bcc_offsets(n_sig, rng)
        r = _retained(st, tk, rng)
        lam = model.snr_rate * st.L * g * r / (D * D)
        if getattr(st, "am_psi", None) is not None and st.am_psi.scale > 0:   # psi-cell AM law: true per-orientation rho(c, psi)
            from .am_capture import rho_exact
            psi = rng.uniform(0.0, math.pi, n_sig)
            lam = lam * np.clip(rho_exact(st.am_psi.M, st.am_psi.Q, c, psi), 0.0, 1.0) / st.am_psi.scale
        x = rng.noncentral_chisquare(st.dof, np.maximum(lam, 1e-300))
        ok = x >= st.x
        miss = 1.0 - float(np.mean(ok))
        passed &= ok
        if beta_cert is not None:
            tol = nsig * math.sqrt(max(beta_cert[i] * (1 - beta_cert[i]), 1e-12) / n_sig)
            checks.append(("miss", st.k, miss, beta_cert[i]))
            if miss > beta_cert[i] + tol:
                viol.append(f"stage {st.k}: MC miss {miss:.4e} > certified beta {beta_cert[i]:.4e}")
    pd = float(np.mean(passed))
    tol = nsig * math.sqrt(p_det * (1 - p_det) / n_sig)
    checks.append(("p_det", None, pd, p_det))
    if pd < p_det - tol:
        viol.append(f"detection {pd:.4f} < p_det {p_det} at D = {D}")
    return {"violations": viol, "checks": checks, "D": D, "p_det_mc": pd}
