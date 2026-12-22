# SPDX-License-Identifier: GPL-3.0-or-later
"""Stage-law certificate adjustments (plan ladder + executed fine-column spacing).

C-1  The certified depth of a plan built from a closed-form family (N4 SC-BCC law: dof = 4 N_k, L_k, x_k, mu_k,
     sigma_k) is evaluated on the PLAN's own ladder (stage N, L, select.x, bank.mu) and the certificate carries
     min(D_row, D_plan).  A translation drift (extra stage, shifted thresholds, other mu) can then never certify a depth
     the executed plan does not have.
C-2  sigma_e of the fine (complex) segment providers uses the EXECUTED fd-column spacing y (planner_shapes
     FD_COL_SPACING: 1.0 / T^2 for sc_bcc / coherent_prefix, 2.7 / T^2 otherwise) instead of the
     design's y_f; P_f and z_f stay the design's (conservative: measured loss is about half).
C-3  (signal rate from the data layout) is NOT applied (user: keep 0.24 for the figures); `snr_rate` stays an option.

The law (R5 / N4, scbcc.SCBCCDesign.pdet): per source class c (left Riemann grid, n points), stage k misses with
beta_k = E_t[ F_ncx2(x_k; 4 N_k, lambda_k) ], lambda_k = 0.24 YEAR / D^2 g(c) (L_k / YEAR) R((sqrt(mu_k t) +
sigma_k)^2), R the retained-power law in force (vernier.retained: linear/1 R(m) = (1 - m)_+, cos2/1 R(m) = cos^2(sqrt m)), t from the certified A3* (BCC) offset law; P_det = E_c[(1 - sum_k beta_k)_+] (union bound).
Certification mode: 400-point grids, max(chndtr, ncx2.cdf), D floored to 0.01 and re-checked.
"""
import math

import numpy as np
from scipy import special, stats

from . import retained as _retained

YEAR = 365.0 * 86400.0
SNR_RATE = 0.24
VBALL = 4.0 * math.pi / 3.0
VCELL1 = 32.0 / (5.0 * math.sqrt(5.0))      # A3* Voronoi cell volume at covering radius 1
D_HEX = math.sqrt(3.0 / 5.0)
D_SQ = 2.0 / math.sqrt(5.0)
FD_COL_SPACING_EXEC = {"fine_long": 1.0, "fine": 2.7}


def sigma_e(Ps, ys, zs):
    """R5 Lemma S2: RMS piecewise phase error of segment spectra (same as twins.sigma_e / scbcc.sigma_e)."""
    sd = math.pi / (Ps * math.sqrt(12.0))
    se = math.pi * ys / (2.0 * math.sqrt(180.0))
    sz = math.pi * zs / (6.0 * math.sqrt(448.0))
    return math.sqrt((sd + sz) ** 2 + se ** 2)


def _cap(rho, d):
    h = np.maximum(0.0, rho - d)
    return math.pi * h * h * (3.0 * rho - h) / 3.0


def bcc_cdf_lb(t):
    t = np.asarray(t, dtype=float)
    rho = np.sqrt(np.clip(t, 0.0, None))
    v = VBALL * (rho ** 3) - 8.0 * _cap(rho, D_HEX) - 6.0 * _cap(rho, D_SQ)
    out = np.clip(v / VCELL1, 0.0, 1.0)
    return np.where(t >= 1.0, 1.0, out)


def offset_law(nq=400):
    t = np.linspace(0.0, 1.0, nq + 1)
    F = np.maximum.accumulate(bcc_cdf_lb(t))
    F[-1] = 1.0
    w = np.diff(np.concatenate([[0.0], F]))
    keep = w > 0.0
    return t[keep], w[keep]


_LAWS = {}


def _law(nq):
    if nq not in _LAWS:
        _LAWS[nq] = offset_law(nq)
    return _LAWS[nq]


def c_grid_lo(n=400):
    c = np.arange(n, dtype=float) / n
    return ((1.0 + c * c) ** 2 / 4.0 + c * c) / 0.8


_TAB_RATIO = 1.002


def _cdf_table(x, dof, conservative):
    """Non-central chi2 CDF at x on a geometric lambda grid.  Lookups use the grid point at or BELOW lambda (the CDF
    decreases in lambda), so the tabulated miss is an upper bound of the exact miss (conservative)."""
    key = (float(x), int(dof), bool(conservative))
    tab = _TABS.get(key)
    if tab is None:
        lam_hi = max(1e4, 4.0 * max(x, dof) + 400.0 * math.sqrt(max(x, dof)))
        grid = np.exp(np.arange(math.log(1e-6), math.log(lam_hi) + 1e-9, math.log(_TAB_RATIO)))
        v = special.chndtr(x, dof, grid)
        if conservative:
            v = np.maximum(v, stats.ncx2.cdf(x, dof, grid))
        v0 = float(special.chdtr(dof, x))
        tab = (np.log(grid), np.minimum(1.0, v), v0)
        if len(_TABS) > 20000:
            _TABS.clear()
        _TABS[key] = tab
    return tab


_TABS = {}


def ladder_pdet(stages, D, nc=400, nq=400, conservative=True, snr_rate=SNR_RATE):
    """stages: list of dicts {dof, L, x, mu, sigma}.  Lower bound on P_det(D) (union over stages)."""
    g = c_grid_lo(nc)
    lam_yr = snr_rate * YEAR / (D * D) * g / YEAR
    mt, mw = _law(nq)
    miss = np.zeros_like(g)
    for st in stages:
        # gap-aware law (gap_law.apply_to_ladder): mismatch amplification amp >= 1 on the whole loss
        # retained-power law in force (vernier.retained: linear/1 bit-identical to the pre-COS2 formula, cos2/1)
        keep = _retained.retained(st["mu"], mt, st["sigma"], amp=float(st.get("amp", 1.0)))
        lam = (lam_yr * st["L"])[:, None] * keep[None, :]
        lg, tab, v0 = _cdf_table(st["x"], st["dof"], conservative)
        with np.errstate(divide="ignore"):
            idx = np.searchsorted(lg, np.log(np.maximum(lam, 1e-300)), side="right") - 1
        v = np.where(idx < 0, v0, tab[np.clip(idx, 0, len(tab) - 1)])
        v = np.where(lam <= 0.0, v0, v)
        miss += v @ mw
    return float(np.mean(np.maximum(0.0, 1.0 - miss)))


def ladder_d90(stages, p_det=0.9, nc=400, nq=400, conservative=True, tol=1e-4, snr_rate=SNR_RATE):
    if isinstance(p_det, bool) or not isinstance(p_det, (int, float)) or not math.isfinite(float(p_det)) or not (0.0 < float(p_det) < 1.0):
        raise ValueError(f"p_det must be strictly in (0, 1), got {p_det!r}")
    p_det = float(p_det)
    f = lambda D: ladder_pdet(stages, D, nc=nc, nq=nq, conservative=conservative, snr_rate=snr_rate)
    lo, hi = 1.0, 160.0
    if f(lo) < p_det:
        lo = 0.05
        if f(lo) < p_det:
            return 0.0
    while f(hi) >= p_det:
        hi *= 1.5
        if hi >= 1e6:
            raise ValueError(f"ladder_d90 upper bracket exceeded 1e6 for p_det={p_det!r}")
    while hi - lo > tol:
        mid = 0.5 * (lo + hi)
        if f(mid) >= p_det:
            lo = mid
        else:
            hi = mid
    return lo


def certify_ladder(stages, p_det=0.9, snr_rate=SNR_RATE):
    """Certification-mode depth: bisection on the float law (400-point grids), then the floor to 0.01 is re-checked
    with the conservative CDF max(chndtr, ncx2.cdf) and stepped down until it holds."""
    D_raw = ladder_d90(stages, p_det=p_det, tol=1e-4, conservative=False, snr_rate=snr_rate)
    D = math.floor(D_raw * 100.0 + 1e-12) / 100.0
    while D > 0 and ladder_pdet(stages, D, conservative=True, snr_rate=snr_rate) < p_det:
        D = round(D - 0.01, 2)
    return D, D_raw


def plan_has_closed_form_law(plan_doc):
    """True when every stage has an A3* bank with mu and a chi2 selector (N4 / SC-BCC / coherent_prefix-N4 plans)."""
    for st in plan_doc.get("stages", []):
        bank = st.get("bank", {})
        if bank.get("lattice", bank.get("kind")) != "a3star" or not bank.get("mu"):
            return False
        if "x" not in st.get("select", {}):
            return False
        if st["combine"]["kind"] not in ("INCOH_DIRECT", "COH_SEGCOMB", "COH_DIRECT"):
            return False
    return bool(plan_doc.get("stages"))


def plan_ladder_stages(plan_doc, params=None, c2=True):
    """Stage list (dof, L, x, mu, sigma) of the PLAN's ladder (C-1), sigma per C-2.

    params: the N4 design dict (P_f, y_f, z_f, P_ss, y_ss, z_ss, k0_ss, shared_ss) when known; else the N4 defaults.
    Stage 0 with N = 1 (coherent FFT bank) has sigma 0 (exact frequency FFT, as in the N4 law)."""
    from . import planner_shapes as _ps
    shape = (plan_doc.get("meta") or {}).get("shape") or ""
    y_exec = FD_COL_SPACING_EXEC["fine_long"] if _ps.canonical_shape(shape or "sc_bcc") in ("sc_bcc", "coherent_prefix") \
        else FD_COL_SPACING_EXEC["fine"]
    p = dict(params or {})
    specs = {s["id"]: s for s in plan_doc["spectra"]}
    out = []
    for k, st in enumerate(plan_doc["stages"]):
        sp = specs[st["spectra"]]
        sel = st["select"]
        N = int(st["N"])
        dof = int(sel.get("dof", 4 * N))
        fine = sp.get("emit") == "complex"
        if k == 0 and N == 1 and st["combine"]["kind"] != "COH_SEGCOMB":
            sig = 0.0
        elif fine:
            # design P_f: effective oversampling of the design (NF_f / n_s); the executor interpolates to it
            P_f = float(p.get("P_f", 32.0))
            y_f = y_exec if c2 else float(p.get("y_f", 0.1))
            if c2:
                y_f = max(y_f, float(p.get("y_f", 0.0)))
            sig = sigma_e(P_f, y_f, float(p.get("z_f", 0.4)))
        else:
            if p.get("shared_ss"):
                sig = sigma_e(float(p.get("P_f", 32.0)), float(p.get("y_f", 0.1)), float(p.get("z_f", 0.4)))
            else:
                sig = sigma_e(float(p.get("P_ss", 8.0)), float(p.get("y_ss", 0.5)), float(p.get("z_ss", 1.5)))
        out.append({"k": k, "dof": dof, "N": N, "L": float(st["L"]), "x": float(sel["x"]),
                    "mu": float(st["bank"]["mu"]), "sigma": float(sig), "fine": bool(fine)})
    return out


def c1_c2_depth(plan_doc, D_row, params=None, p_det=0.9, tol=0.01, layout=None):
    """C-1 / C-2 certified depth of a plan: min(D_row, D_plan_ladder).

    layout (gap_law layout with per-detector SFT start times): the plan ladder uses the gap-aware stage law
    (gap_law.apply_to_ladder: L_eff, dof of the covered segments, mismatch amplification) instead of uniform duty.

    Returns dict {D_cert, D_row, D_plan, D_plan_raw, applied, reduced, stages}.  `applied` is False for plans without a
    closed-form law (the caller keeps its own certificate)."""
    if not plan_has_closed_form_law(plan_doc):
        return {"D_cert": float(D_row), "D_row": float(D_row), "D_plan": None, "applied": False, "reduced": False}
    stages = plan_ladder_stages(plan_doc, params=params, c2=True)
    if layout is not None:
        from . import gap_law as _gl
        stages, _ = _gl.apply_to_ladder(stages, plan_doc, layout, cap_kappa=_gl.GAP_FACTOR_MAX <= 1.0)
    D_plan, D_raw = certify_ladder(stages, p_det=p_det)
    D_cert = min(float(D_row), D_plan)
    return {"D_cert": D_cert, "D_row": float(D_row), "D_plan": D_plan, "D_plan_raw": D_raw, "applied": True,
            "reduced": D_plan < float(D_row) - tol, "stages": stages}
