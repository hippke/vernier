# SPDX-License-Identifier: GPL-3.0-or-later
"""Stage-law certificate adjustments (plan ladder + executed fine-column spacing).

C-1  The certified depth of a plan built from a closed-form family (N4 SC-BCC law: dof = 4 N_k, L_k, x_k, mu_k,
     sigma_k) is evaluated on the PLAN's own ladder (stage N, L, select.x, bank.mu) and the certificate carries
     min(D_row, D_plan).  A translation drift (extra stage, shifted thresholds, other mu) can then never certify a depth
     the executed plan does not have.
C-2  sigma_e of the fine (complex) segment providers uses the EXECUTED fd-column spacing y (planner_shapes
     FD_COL_SPACING: 1.0 / T^2 for sc_bcc / coherent_prefix, 2.7 / T^2 otherwise) instead of the
     design's y_f; P_f and z_f stay the design's (conservative: measured loss is about half).
C-3  (signal rate from the data layout) is NOT applied (kept at 0.24 for the paper figures); `snr_rate` stays an option.
C-5  stages whose segments see only part of the design's read window scale L_k by the
     worst-orientation window antenna factor r_k = lambda_min(mbar_W^-1 mbar_k) (antenna_window.py; found as a
     violation of the constant-rate law by a 1-d coherent_prefix search). VERNIER_WINDOW_ANTENNA=off reproduces the constant-rate law for audits.
C-4  (supersedes C-2's sigma) sigma_e of EVERY stage comes from the provider the executor runs
     (exec_provider_sigma): its P (the combiners read the nearest bin of spectra at df = 1 / (P T_seg); fine COH_SEGCOMB
     rec and coarse INCOH_DIRECT), its fd-column spacing including the fdd drift that fill_columns adds (spectra.c), and
     its fdd residual (one fdd column per tile unless cols.fdd > 1), all bounded from the plan geometry. The design's P_f,
     y_f, z_f, P_ss, y_ss, z_ss no longer enter: injection runs showed the retained power at constant-residual
     sources follows sinc^2 of the EXECUTED P, below the C-2 law. sigma_mode="design" reproduces C-2 (audit only).

The law (R5 / N4, scbcc.SCBCCDesign.pdet): per source class c (left Riemann grid, n points), stage k misses with
beta_k = E_t[ F_ncx2(x_k; 4 N_k, lambda_k) ], lambda_k = 0.24 YEAR / D^2 g(c) (L_k / YEAR) R((sqrt(mu_k t) +
sigma_k)^2), R the retained-power law in force (vernier.retained: linear/1 R(m) = (1 - m)_+, cos2/1 R(m) = cos^2(sqrt m)), t from the certified A3* (BCC) offset law; P_det = E_c[(1 - sum_k beta_k)_+] (union bound).
C-6  (cross_law.py) the mismatch (sqrt(mu t) + sigma)^2 is replaced by atoms of the antenna-weighted mismatch of the executed
     segments, worst case over the polarisation: cross_ant/1 (COH_SEGCOMB and unshifted INCOH_DIRECT lattice stages: worst
     residuals for every lattice offset), incoh_ant/1 (INCOH_DIRECT with per-segment random shifts: residuals averaged).
Certification mode: 400-point grids, max(chndtr, ncx2.cdf), D floored to 0.01 and re-checked.
"""
import math

import numpy as np
from scipy import special, stats

from . import cross_law as _xl
from . import retained as _retained
from . import subbin_law as _sbl
from .twins_bank import stride_mu as _stride_mu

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
    """Lower bound of the A3* offset CDF P(|x|^2 <= t) (ball volume minus the 8 + 6 caps, over the Voronoi cell volume).
    It is a LOWER BOUND, not itself a CDF: not monotone on [0.93, 1); offset_law takes its running
    maximum, which is still a lower bound because the true CDF is nondecreasing."""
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


def ladder_pdet(stages, D, nc=400, nq=400, conservative=True, snr_rate=SNR_RATE, joint=None):
    """stages: list of dicts {dof, L, x, mu, sigma}.  Lower bound on P_det(D) (union over stages; with joint a
    condy_law.CondY of the same stages, per class the smaller of the union and the condY/1 miss bound)."""
    miss = ladder_miss(stages, D, nc=nc, nq=nq, conservative=conservative, snr_rate=snr_rate)
    if joint is not None:
        miss = np.minimum(miss, joint.miss(D, c_grid_lo(nc), marg_nonquad=_nonquad_miss(stages, D, nc, nq, conservative,
                                                                                       snr_rate)))
    return float(np.mean(np.maximum(0.0, 1.0 - miss)))


def _nonquad_miss(stages, D, nc, nq, conservative, snr_rate):
    nqs = [st for st in stages if st.get("nonquad")]
    if not nqs:
        return None
    return ladder_miss(nqs, D, nc=nc, nq=nq, conservative=conservative, snr_rate=snr_rate)


def ladder_miss(stages, D, nc=400, nq=400, conservative=True, snr_rate=SNR_RATE):
    """(nc,) union-bound miss per class c: sum over stages of the offset-averaged stage miss (upper bounds)."""
    g = c_grid_lo(nc)
    lam_yr = snr_rate * YEAR / (D * D) * g / YEAR
    mt_def, mw_def = _law(nq)
    miss = np.zeros_like(g)
    for st in stages:
        # pattern enclosure: a pattern stage carries its certified offset atoms (missing mass counted as a miss)
        mt, mw = st["law"] if st.get("law") is not None else (mt_def, mw_def)
        lg, tab, v0 = _cdf_table(st["x"], st["dof"], conservative)
        amp = float(st.get("amp", 1.0))

        def _miss_item(t_eff, sig, wts=None, keep=None):
            # retained-power law in force (vernier.retained: linear/1 bit-identical to the earlier linear formula, cos2/1);
            # gap-aware law (gap_law.apply_to_ladder): mismatch amplification amp >= 1 on the whole loss
            if keep is None:
                keep = _retained.retained(st["mu"], t_eff, sig, amp=amp)
            lam = (lam_yr * st["L"])[:, None] * keep[None, :]
            with np.errstate(divide="ignore"):
                idx = np.searchsorted(lg, np.log(np.maximum(lam, 1e-300)), side="right") - 1
            v = np.where(idx < 0, v0, tab[np.clip(idx, 0, len(tab) - 1)])
            v = np.where(lam <= 0.0, v0, v)
            return v if wts is None else v @ wts

        if st.get("cross") is not None:
            # cross_ant/1 (cross_law.py): the stage's own (retained power, weight) atoms replace the Minkowski law
            miss += _miss_item(None, None, st["cross"][1], keep=st["cross"][0])
            continue
        # sub-bin law subbin_avg/1: a stage on a provider with the per-segment random sub-bin shift carries the sound
        # mixture [(sigma_j, p_j)] of subbin_law.mixture; its miss is sum_j p_j miss(sigma_j) (layer cake, Chernoff)
        mix = st.get("sigma_mix") or [(st["sigma"], 1.0)]
        m_st = None
        for sig, pj in mix:
            mi = _miss_item(mt, sig, mw)
            mi = mi if pj == 1.0 else pj * mi
            m_st = mi if m_st is None else m_st + mi
        # subbin_avg/2 and col_avg/2: t-dependent mixture (cross terms averaged); take the smaller bound
        if st.get("shift_geo") is not None and amp == 1.0:
            for items in _sbl.shift_item_sets(st["shift_geo"], st["mu"], mt):
                v_top = _miss_item(items[-1][0], items[-1][1])            # C-4 worst case: holds for every shift
                m2 = v_top @ (mw * items[-1][2])
                for t_eff, sig, pw in items[:-1]:
                    # layer cake needs nondecreasing level values up to the top: the miss never exceeds the C-4 value,
                    # so each level uses min(level miss, top miss) (levels near ycap can exceed the top)
                    m2 = m2 + np.minimum(_miss_item(t_eff, sig), v_top) @ (mw * pw)
                m_st = np.minimum(m_st, m2)
        if st.get("law") is not None:
            m_st = m_st + max(0.0, 1.0 - float(np.sum(mw)))     # pattern law: missing mass is a miss
        miss += m_st
    return miss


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


def certify_ladder(stages, p_det=0.9, snr_rate=SNR_RATE, joint_law=None):
    """Certification-mode depth: bisection on the float law (400-point grids), then the floor to 0.01 is re-checked
    with the conservative CDF max(chndtr, ncx2.cdf) and stepped down until it holds.

    joint_law "condy/1" (opt-in; default from $VERNIER_JOINT_LAW, else "union"): per class the miss is
    min(union, condY/1 conditional union on the signal-direction noise), condy_law.py. Needs the rows' L_raw/nonquad
    (plan_ladder_stages adds them when the law is on)."""
    from . import condy_law as _cy
    if joint_law is None:
        joint_law = _cy.LAW if _cy.enabled() else "union"
    D_raw = ladder_d90(stages, p_det=p_det, tol=1e-4, conservative=False, snr_rate=snr_rate)
    if joint_law == _cy.LAW:
        cy = _cy.CondY(stages, D_lo=max(D_raw, 1e-3) * 0.9, snr_rate=snr_rate)
        f = lambda D: ladder_pdet(stages, D, conservative=True, snr_rate=snr_rate, joint=cy)  # noqa: E731
        lo, hi = D_raw, D_raw * 1.1
        while f(hi) >= p_det:
            lo, hi = hi, hi * 1.05
        while hi - lo > 1e-4 * hi:
            mid = 0.5 * (lo + hi)
            if f(mid) >= p_det:
                lo = mid
            else:
                hi = mid
        D_raw = lo
        D = math.floor(D_raw * 100.0 + 1e-12) / 100.0
        while D > 0 and f(D) < p_det:
            D = round(D - 0.01, 2)
        return D, D_raw
    elif joint_law != "union":
        raise ValueError(f"unknown joint law {joint_law!r}")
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


_HALFBIN_KINDS = ("dib", "h4", "sc_a")   # src/exec/plan.c: eff_P = 2 for the half-bin filter providers


_TWB_CACHE = {}


def tile_width_bounds(plan_doc):
    """Upper bounds on the fd and fdd widths of every tile of the plan's tiling (src/exec/tiles.c).

    rect / per_f boxes: equal slices of the bounding rectangle (twins_bank.plan_tile_size; per_f cuts stay inside the
    slice).  per_tile boxes: fd cell = f-slice's own age range / ncells(range, dfd) <= dfd; fdd cell = the cell's
    range cut into g2 = ncells(global fdd extent, dfdd) equal slices, the range bounded per f slice by its largest-|fd|
    cell (age: k_hi f_e / tau^2; braking: min(cap(f_e), n_hi (f_e / tau)^2 / f_l) - 0, i.e. the n_lo term dropped;
    range rules: the global range), vectorised over the f slices."""
    import json as _json
    import numpy as _np
    from . import twins_bank as _tb
    box = plan_doc["box"]
    tl = (plan_doc.get("prep") or {}).get("tile", {}) or {}
    per_tile = _tb.box_mode(box) == "per_tile"
    delta = _tb.plan_fpad(plan_doc) if per_tile else 0.0      # per-tile pad depends on the stages: part of the key
    key = _json.dumps([box, tl, delta], sort_keys=True, default=str)
    if key in _TWB_CACHE:
        return _TWB_CACHE[key]
    lo, hi = _tb.box_bounds(box)
    if not per_tile:
        sz = _tb.plan_tile_size(plan_doc)
        out = (float(sz[1]), float(sz[2]))
    else:
        dfd, dfdd = float(tl.get("dfd") or 0.0), float(tl.get("dfdd") or 0.0)
        g0 = _tb._ncells(hi[0] - lo[0], float(tl.get("df_hz") or 0.0))
        g1 = _tb._ncells(hi[1] - lo[1], dfd)
        g2 = _tb._ncells(hi[2] - lo[2], dfdd)
        w = (hi[0] - lo[0]) / g0
        i = _np.arange(g0, dtype=float)
        f_lo_t = lo[0] + w * i
        f_hi_t = _np.where(i == g0 - 1, hi[0], lo[0] + w * (i + 1))
        fe = _np.minimum(f_hi_t + delta, box["f"][1])
        fl = _np.maximum(f_lo_t - delta, box["f"][0])
        if box["fd"]["rule"] == "age":
            tau = _tb.box_tau(box)
            ext = fe / tau
            n = _np.where(ext > 0, _np.maximum(_np.ceil(ext / dfd * (1 - 1e-12)), 1.0), 1.0) if dfd > 0 else _np.ones_like(ext)
            wfd = float(_np.max(ext / n))
            qmax = ext * ext
        else:
            wfd = (hi[1] - lo[1]) / g1
            qmax = _np.full_like(fe, max(lo[1] * lo[1], hi[1] * hi[1]))
        rule = box["fdd"]["rule"]
        if rule == "age":
            tf = _tb.box_tau_fdd(box)
            rng = box["fdd"]["k_hi"] * fe / (tf * tf)
        elif rule == "braking":
            rng = box["fdd"]["n_hi"] * qmax / fl
            if box["fdd"].get("k_hi"):
                tf = _tb.box_tau_fdd(box)
                rng = _np.minimum(rng, box["fdd"]["k_hi"] * fe / (tf * tf))
        else:
            rng = _np.full_like(fe, hi[2] - lo[2])
        out = (wfd, float(_np.max(rng)) / g2)
    if len(_TWB_CACHE) > 256:
        _TWB_CACHE.clear()
    _TWB_CACHE[key] = out
    return out


def uncovered_cell_reasons(plan_doc):
    """SOUNDNESS (fail closed): stages whose EXECUTED rectangular cell has a corner beyond the reach of the stage's response.
    For each of f, fd, fdd the source-node offset reaches h = step / 2, or half the tile width when the dimension has a
    single node; with G the stage metric (fdd: after re-fitting f) a mismatch G_dd h^2 > (pi / 2)^2 has retained-power
    bound cos^2(sqrt m) = 0. A family law that resolves the dimension then certifies a lattice the executor does not run:
    the R17 'h' plans evaluate one fdd node per tile (fd provider columns anchor the grid, cols.fdd = 1) where the family
    has 10^3 - 10^4 fdd cells (mismatch 10^4 - 10^6). MAXPLUS_TRACK (drift followed by the track) is exempt."""
    from . import twins_bank as _tb
    w_fd, w_fdd = tile_width_bounds(plan_doc)
    out = []
    for k, st in enumerate(plan_doc["stages"]):
        b = st["bank"]
        if (b.get("lattice", b["kind"]) if b["kind"] == "children" else b["kind"]) not in ("fftgrid", "rect_fmean") \
                or st["combine"]["kind"] == "MAXPLUS_TRACK":
            continue
        g = _tb.plan_bank_geom(plan_doc, k)
        s = g["step"]
        h = [0.5 * (s[0] if s[0] > 0 else g["f_bin_hz"])] + [0.5 * (min(x, w) if x > 0 else w)
                                                             for x, w in ((s[1], w_fd), (s[2], w_fdd))]
        G = _tb.stage_metric(st, "semi", 0.0)
        G22 = G[2][2] - G[0][2] ** 2 / G[0][0]
        for d, v in (("f", G[0][0] * h[0] ** 2), ("fd", G[1][1] * h[1] ** 2), ("fdd", G22 * h[2] ** 2)):
            if v > (0.5 * math.pi) ** 2:
                out.append(f"stage {k}: executed {d} cell has mismatch {v:.3g} > (pi/2)^2 at its edge: most sources lie outside "
                           "every template's response (the lattice does not resolve this dimension)")
    return out


def exec_provider_geom(plan_doc, sp):
    """Sound bounds on the residuals the executor leaves for provider `sp` of plan_doc (C-4).

    - P: the provider's P (2 for dib / h4 / sc_a); nearest-bin residual <= 1 / (2 P T_seg).
    - y: fd-column spacing x T_seg^2.  fill_columns (spectra.c) spreads n_col_fd columns over the tile's fd range widened
      by max|fdd - fdd_c| max_s|t_mid| on each side; one column sits at the centre with the same residual bound. Tile
      widths from tile_width_bounds; |t_mid| <= max(|w0 - ref|, |w1 - ref|) - T/2.
    - z: fdd-column spacing x T_seg^3 (cols.fdd columns over the tile's fdd width).
    Templates of padded banks outside the tile are clamped to the edge column (not covered here; see REPORT)."""
    w_fd, w_fdd = tile_width_bounds(plan_doc)
    T = float(sp["T_seg"])
    w0, w1 = plan_doc["data"]["window_gps"]
    ref = float(plan_doc["box"]["ref_time_gps"])
    tmax = max(0.0, max(abs(w0 - ref), abs(w1 - ref)) - 0.5 * T)
    cols = sp.get("cols") or {}
    nfd, nfdd = max(1, int(cols.get("fd", 1))), max(1, int(cols.get("fdd", 1)))
    P = 2 if sp.get("kind") in _HALFBIN_KINDS else int(sp["P"])
    col_sh = sp.get("col_shift") == "per_segment" and nfd >= 2 and nfdd == 1 and sp.get("kind") in _sbl.SHIFT_KINDS
    y = (w_fd + w_fdd * tmax) * T * T / (nfd - 1 if col_sh else nfd)
    z = w_fdd * T ** 3 / nfdd
    return {"P": P, "y": y, "z": z, "w_fd": w_fd, "w_fdd": w_fdd, "tmax": tmax, "n_col_fd": nfd, "n_col_fdd": nfdd,
            "col_shift": bool(col_sh)}


def exec_provider_sigma(plan_doc, sp):
    g = exec_provider_geom(plan_doc, sp)
    return sigma_e(float(g["P"]), g["y"], g["z"]), g


def _sbl_condy_enabled():
    from . import condy_law as _cy
    return _cy.enabled()


def _union_span(plan_doc):
    """Length (s) of the union of the stage segment spans (gap_law.stage_segments, executor rule)."""
    from . import gap_law as _gl
    iv = sorted((float(a), float(b)) for k in range(len(plan_doc["stages"])) for a, b, _ in _gl.stage_segments(plan_doc, k))
    tot, cur = 0.0, None
    for a, b in iv:
        if cur is None or a > cur[1]:
            if cur is not None:
                tot += cur[1] - cur[0]
            cur = [a, b]
        else:
            cur[1] = max(cur[1], b)
    if cur is not None:
        tot += cur[1] - cur[0]
    return tot


def plan_ladder_stages(plan_doc, params=None, c2=True, sigma_mode="exec", cross=False):
    """Stage list (dof, L, x, mu, sigma) of the PLAN's ladder (C-1), sigma per C-4 (executed providers; default) or,
    with sigma_mode="design", per C-2 (design P_f / P_ss; audit reproduction only, not sound for nearest-bin reads).

    params: the N4 design dict (P_f, y_f, z_f, P_ss, y_ss, z_ss, k0_ss, shared_ss) when known; else the N4 defaults.
    Stage 0 with N = 1 (coherent FFT bank) has sigma 0 (exact frequency FFT, as in the N4 law).

    cross=True (the certificate, c1_c2_depth): cross_ant/1 and incoh_ant/1 when enabled (cross_law.py): COH_SEGCOMB and
    INCOH_DIRECT stages carry their antenna-weighted mismatch atoms (row["cross"]), other metric lattices mu x metric_alpha."""
    from . import planner_shapes as _ps
    shape = (plan_doc.get("meta") or {}).get("shape") or ""
    y_exec = FD_COL_SPACING_EXEC["fine_long"] if _ps.canonical_shape(shape or "sc_bcc") in ("sc_bcc", "coherent_prefix") \
        else FD_COL_SPACING_EXEC["fine"]
    p = dict(params or {})
    specs = {s["id"]: s for s in plan_doc["spectra"]}
    win = None
    import os as _os
    if _os.environ.get("VERNIER_WINDOW_ANTENNA", "on") != "off" and (plan_doc.get("box") or {}).get("sky"):
        from . import antenna_window as _aw          # C-5: partial-window stages (coherent_prefix, short stages)
        win = [r for r, _ in _aw.plan_factors(plan_doc)]
    out = []
    for k, st in enumerate(plan_doc["stages"]):
        sp = specs[st["spectra"]]
        sel = st["select"]
        N = int(st["N"])
        dof = int(sel.get("dof", 4 * N))
        fine = sp.get("emit") == "complex"
        mix = None
        shift_geo = None
        xfn = None                       # cross_ant/1 | incoh_ant/1 atoms replace the uniform-weight mixtures
        if cross and sigma_mode == "exec" and _xl.enabled():
            xfn = _xl.stage_atoms if _xl.applies(plan_doc, k) else _xl.incoh_atoms if _xl.incoh_applies(plan_doc, k) else None
        if k == 0 and N == 1 and st["combine"]["kind"] != "COH_SEGCOMB":
            sig = 0.0
        elif sigma_mode == "exec":
            sig, geo = exec_provider_sigma(plan_doc, sp)
            has_sb = sp.get("subbin_shift") == "per_segment" and sp.get("kind") in _sbl.SHIFT_KINDS
            has_col = bool(geo.get("col_shift"))
            if xfn is not None:
                pass
            elif has_col and _sbl.enabled():
                mix = _sbl.col_mixture(geo["P"], geo["y"], geo["z"], _sbl.stage_segments(st), has_subbin=has_sb)
                if _sbl.v2_enabled():
                    shift_geo = (geo["P"], geo["y"], geo["z"], _sbl.stage_segments(st), True, has_sb)
            elif has_sb and _sbl.enabled():
                mix = _sbl.mixture(geo["P"], geo["y"], geo["z"], _sbl.stage_segments(st))
                if _sbl.v2_enabled():
                    shift_geo = (geo["P"], geo["y"], geo["z"], _sbl.stage_segments(st))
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
        L_k = float(st["L"])
        if win is not None and win[k] < 1.0:
            L_k *= win[k]
        kappa = None
        if (st.get("combine") or {}).get("stat", "2f") == "lmax2":
            # projection bound: lmax2 >= u^H W u ~ ncx2_{2N}(kappa lambda) (lmax_law.py); x is the lmax2 threshold
            from . import lmax_law as _lm
            dof = 2 * N
            kappa = float(_lm.plan_kappas(plan_doc)[k])
            L_k *= kappa
        from . import twins as _twins
        eps_fp16 = _twins.stage_fp16_rel_err(plan_doc, k)
        x_val = float(sel["x"])
        if eps_fp16 > 0.0:
            # Conservative upper bound matching cert.x_power_eff: S_fp16 < x => S < (x + eps * dof) / (1 - eps)
            x_val = ((x_val + eps_fp16 * dof) / (1.0 - eps_fp16)) * (1.0 + 1e-12)
        row = {"k": k, "dof": dof, "N": N, "L": L_k, "x": x_val,
               "mu": float(_stride_mu(st)), "sigma": float(sig), "fine": bool(fine)}
        if eps_fp16 > 0.0:
            row["fp16_rel_err"] = float(eps_fp16)
        if st["bank"].get("enclosure") == "pattern":
            from . import pattern_law as _pl
            law, _ = _pl.plan_stage_law(plan_doc, k, sigma=float(sig))
            row["law"] = (np.asarray(_pl.offset_atoms_from_law(law)[0]), np.asarray(_pl.offset_atoms_from_law(law)[1]))
        if mix is not None:
            row["sigma_mix"] = mix
        if _sbl_condy_enabled():
            # condY/1 (opt-in): span before window / lmax2 factors (signal energy of the data) and projection flag
            row["L_raw"] = float(st["L"])
            row["nonquad"] = (st.get("combine") or {}).get("stat", "2f") == "lmax2"
            # joint law: the decomposition n = Y u + n' needs Lam = ||s||^2 over ALL data the plan reads, i.e. the union
            # of the stage spans (the largest single span under-counts it when stage windows are not nested)
            row["L_union"] = _union_span(plan_doc)
        if shift_geo is not None:
            row["shift_geo"] = shift_geo
        if cross and sigma_mode == "exec" and _xl.enabled():
            if xfn is not None:
                m, w, rec = xfn(plan_doc, k)
                row["cross"] = (_xl.keep_lower(m, kappa), w)
                row["cross_rec"] = rec
            else:
                a = _xl.metric_alpha(plan_doc, k)
                if a > 1.0:
                    row["mu"], row["centre_alpha"] = row["mu"] * a, a
        out.append(row)
    return out


def window_cap(plan_doc):
    """C-5 generic cap for plans certified by a family law without window factors: {"r_min", "r"} when some stage
    sees only part of the read window (r_min < 1), else None (also when VERNIER_WINDOW_ANTENNA=off or no sky)."""
    import os as _os
    if _os.environ.get("VERNIER_WINDOW_ANTENNA", "on") == "off" or not (plan_doc.get("box") or {}).get("sky"):
        return None
    from . import antenna_window as _aw
    r = [x for x, _ in _aw.plan_factors(plan_doc)]
    if min(r) >= 1.0:
        return None
    return {"r_min": float(min(r)), "r": r, "rule": "D_row x sqrt(min_k r_k) (antenna_window.py, C-5 generic)"}


def c1_c2_depth(plan_doc, D_row, params=None, p_det=0.9, tol=0.01, layout=None):
    """C-1 / C-2 certified depth of a plan: min(D_row, D_plan_ladder).

    layout (gap_law layout with per-detector SFT start times): the plan ladder uses the gap-aware stage law
    (gap_law.apply_to_ladder: L_eff, dof of the covered segments, mismatch amplification) instead of uniform duty.

    Returns dict {D_cert, D_row, D_plan, D_plan_raw, applied, reduced, stages}.  `applied` is False for plans without a
    closed-form law (the caller keeps its own certificate)."""
    from . import gap_law as _gl0
    _gl0.assert_no_list_selection(plan_doc)        # soundness: fail closed on non-central 'list' plans (the laws assume a centred span)
    if not plan_has_closed_form_law(plan_doc):
        w = window_cap(plan_doc)
        if w is not None:
            # C-5 generic: a family law without per-stage window factors -> every stage's lambda scaled by
            # r_min = min_k r_k <= r_k, i.e. exactly D -> D sqrt(r_min) (sound: P_det is monotone in each lambda_k)
            D_c = math.floor(float(D_row) * math.sqrt(w["r_min"]) * 100.0) / 100.0
            return {"D_cert": D_c, "D_row": float(D_row), "D_plan": None, "applied": False, "reduced": D_c < float(D_row) - tol,
                    "window": w}
        return {"D_cert": float(D_row), "D_row": float(D_row), "D_plan": None, "applied": False, "reduced": False}
    # cross_ant/1 assumes uniform duty like the shift-averaged laws: gap layouts keep C-4
    stages = plan_ladder_stages(plan_doc, params=params, c2=True, cross=layout is None)
    if layout is not None:
        from . import gap_law as _gl
        # the shift-averaged law assumes uniform segment weights: gap layouts keep the worst case sigma_e
        stages = [{k: v for k, v in st.items() if k not in ("sigma_mix", "shift_geo")} for st in stages]
        stages, _ = _gl.apply_to_ladder(stages, plan_doc, layout, cap_kappa=_gl.GAP_FACTOR_MAX <= 1.0)
    # condY/1 (opt-in) only on the uniform-duty ladder: the gap-aware law keeps the union bound
    D_plan, D_raw = certify_ladder(stages, p_det=p_det, joint_law="union" if layout is not None else None)
    D_cert = min(float(D_row), D_plan)
    return {"D_cert": D_cert, "D_row": float(D_row), "D_plan": D_plan, "D_plan_raw": D_raw, "applied": True,
            "reduced": D_plan < float(D_row) - tol, "stages": stages,
            "cross_law": f"{_xl.LAW_TAG}+{_xl.INCOH_TAG}" if layout is None and _xl.enabled() else None}
