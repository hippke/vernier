# SPDX-License-Identifier: GPL-3.0-or-later
"""Executor-resolution knobs for SC-BCC plans (planner knob ``exec_res``).

Under C-4 the stage law takes sigma_e from the EXECUTED providers (plan_law.exec_provider_geom: P, fd-column spacing,
fdd residual), and under subbin_avg/1 (subbin_law) a provider with the per-segment random sub-bin shift certifies the
shift-averaged mixture. The executor's resolution is therefore a design choice with a price:

* ``shift``: per-segment random sub-bin shift on the coarse (power) providers (``coarse``) or on all providers
  (``all``);
* ``pc`` / ``pf``: coarse / fine provider P multiplied by an integer (stage-0 ``f_stride_q0`` and ``pad_bins`` follow,
  so the lattice and the exact integer f-stride of INCOH_DIRECT's fast path are unchanged);
* ``cc`` / ``cf``: coarse / fine fd-column counts multiplied by an integer (finer y).

``apply`` builds the variant plan (banks, thresholds and caps unchanged: same lattices, same template counts), the
caller re-fits the tile to RAM, re-certifies (plan_law C-1/C-4/C-5 + subbin_avg/1) and prices it.
Pricing: the kernel tables resolve the spectra cost of P and columns but not the combiners' dependence on them nor the
shift (INCOH_DIRECT is keyed without them); ``price_factor`` multiplies the table price of the variant by measured
interleaved A/B factors (reference machine + desk). Variants outside the measured grid are not offered.
The knob is opt-in (knobs={"exec_res": True} or a dict grid); without it plans are bit-identical.
"""
import copy
import itertools
import json

# Default search grid (each a multiplier / flag). The A/B-measured price factors below cover exactly this grid.
DEFAULT_GRID = {"shift": ("none", "coarse"), "pc": (1, 2), "cc": (1, 2, 4), "pf": (1, 2), "cf": (1,)}

# Measured whole-plan wall-time factors relative to the same plan without knobs (interleaved A/B, hp55 slices;
# per-mHz extrapolation to a full tile). Keys: (shift, pc, cc, pf, cf). Filled by calibrate.
PRICE_FACTORS = {
    ("none", 1, 1, 1, 1): 1.0,
    # interleaved A/B on 3.2-mHz slices of the native tile (reference machine), 3 pairs each:
    # fr_pt_hp55 (coarse P 2, 50 cols; fine 107 cols) and fr_pt_ab_hp75 (coarse P 4, 198 cols; fine 25 cols). The cost
    # depends on the providers' footprints (cc2: 1.04 on hp55, 1.16 on hp75; pf2: 1.29 on hp55, 1.03 on hp75), so each
    # factor is the MAXIMUM over the measured designs, rounded up (conservative pricing); per-pick A/B checks follow.
    ("coarse", 1, 1, 1, 1): 1.07,      # hp55 noisy (0.86 / 1.02 / 1.01): the earlier audit's 1.07 +- 0.03 kept
    ("coarse", 1, 2, 1, 1): 1.17,      # hp55 1.036, hp75 1.159
    ("coarse", 2, 1, 1, 1): 1.13,      # hp55 1.107 (hp75 sc+pc2+cc2 1.118 bounds it)
    ("coarse", 2, 2, 1, 1): 1.19,      # hp55 1.156, hp75 1.118 (pair 0)
    ("coarse", 1, 1, 2, 1): 1.32,      # hp55 1.287, hp75 1.031
    ("coarse", 2, 2, 2, 1): 1.51,      # hp75 1.165 (pair 0); hp55 not measured: 1.19 + 0.32 (increments added)
}
PRICE_SOURCE = "reference-machine interleaved A/B, hp55 + hp75, 3 pairs; max over designs"
PRICE_PROVISIONAL = False


def grid_variants(grid=None):
    g = dict(DEFAULT_GRID)
    if isinstance(grid, dict):
        g.update({k: tuple(v) for k, v in grid.items() if k in DEFAULT_GRID})
    out = []
    for sh, pc, cc, pf, cf in itertools.product(g["shift"], g["pc"], g["cc"], g["pf"], g["cf"]):
        out.append({"shift": sh, "pc": int(pc), "cc": int(cc), "pf": int(pf), "cf": int(cf)})
    return out


def key(v):
    return (v["shift"], int(v["pc"]), int(v["cc"]), int(v["pf"]), int(v["cf"]))


def price_factor(v):
    """Measured factor of variant v, or None when it was not measured (the variant is then not offered)."""
    return PRICE_FACTORS.get(key(v))


def is_identity(v):
    return key(v) == ("none", 1, 1, 1, 1)


def applicable(plan_doc):
    """SC-BCC / coherent_prefix plans with the closed-form law and fstat_seg providers."""
    from . import plan_law as _pl
    if not _pl.plan_has_closed_form_law(plan_doc):
        return False
    return all(sp.get("kind") == "fstat_seg" for sp in plan_doc.get("spectra", []))


ROWS_PRICE_SOURCE = "production rows (per kernel: q0 stride class, (P/4)^p_exp, cc^cc_exp; rows rows-ref-r77)"


def rows_priced(plan_doc, table):
    """True when `table` prices `plan_doc` with production rows that resolve the exec_res knobs per kernel (rows r77 or
    newer: a combine row with cc_exp); the variant's own plan price is then its price (factor 1)."""
    from . import price_rows as _pr
    if not isinstance(table, dict) or not table.get("price_rows"):
        return False
    if not _pr.rows_apply(plan_doc, table.get("rows_scope", "all")):
        return False
    return any("cc_exp" in (r.get("model") or {}) for r in table["price_rows"].get("rows", []))


def apply(plan_doc, v, factor=None, source=None):
    """Variant plan (deep copy) with executor resolution v; meta.exec_res records v (and the price factor used:
    the measured whole-plan factor by default, `factor` / `source` when the caller prices per kernel)."""
    q = copy.deepcopy(plan_doc)
    scale = {}
    for sp in q["spectra"]:
        fine = sp.get("emit") == "complex"
        if v["shift"] == "all" or (v["shift"] == "coarse" and not fine):
            sp["subbin_shift"] = "per_segment"
        mp, mc = (int(v["pf"]), int(v["cf"])) if fine else (int(v["pc"]), int(v["cc"]))
        scale[sp["id"]] = mp
        if mp != 1:
            sp["P"] = int(sp["P"]) * mp
            sp["pad_bins"] = int(sp.get("pad_bins", 0)) * mp
        if mc != 1:
            cols = sp.setdefault("cols", {"fd": 1, "fdd": 1})
            cols["fd"] = int(cols.get("fd", 1)) * mc
    for st in q["stages"]:
        b = st["bank"]
        m = scale.get(st["spectra"], 1)
        if m != 1 and b.get("f_stride_q0"):
            b["f_stride_q0"] = int(b["f_stride_q0"]) * m
    if not is_identity(v):
        q.setdefault("meta", {})["exec_res"] = dict(
            v, price_factor=price_factor(v) if factor is None else float(factor),
            price_source=PRICE_SOURCE if source is None else source, price_provisional=bool(PRICE_PROVISIONAL))
    return q


def plan_P_ok(plan_doc):
    """The executor accepts the variant's P values (plan.c: powers of two <= 64 unless 5-smooth P is enabled)."""
    from . import plan as _plan
    try:
        _plan.validate(plan_doc)
    except Exception:  # noqa: BLE001
        return False
    return True


def search(plan_doc, evaluate, budget, grid=None, per_kernel=False):
    """Best variant of plan_doc under `evaluate(variant_plan) -> (D_cert, cost_obj, extra) or None`.

    Returns (D_cert, cost, plan, extra, v) of the variant with the highest D_cert whose cost (table price x measured
    factor) fits the budget; the identity variant is always evaluated. None if nothing fits.
    per_kernel=True (per-kernel production price rows on the table): `evaluate` already prices the variant per kernel, so
    the factor is 1 for every grid variant (the measured whole-plan factors were design-dependent, 1.03-1.29)."""
    best = None
    for v in grid_variants(grid):
        f = 1.0 if per_kernel else price_factor(v)
        if f is None:
            continue
        if is_identity(v):
            q = plan_doc
        elif per_kernel:
            q = apply(plan_doc, v, factor=1.0, source=ROWS_PRICE_SOURCE)
        else:
            q = apply(plan_doc, v)
        if not is_identity(v) and not plan_P_ok(q):
            continue
        r = evaluate(q)
        if r is None:
            continue
        D, c, extra = r
        c = float(c) * float(f)
        if c > float(budget) * (1.0 + 1e-9):
            continue
        if best is None or (D, -c) > (best[0], -best[1]):
            best = (float(D), c, q, extra, v)
    return best


def prescreen_depth(plan_doc, params=None, p_det=0.9):
    """Fast pure-float depth estimate of a closed-form-law plan (no arb calls) for exec_res candidate ranking.

    For providers with subbin_shift='per_segment', approximates subbin_avg/1+2 using the quadrature-averaged RMS
    nearest-bin residual (a^2 / 12) + column residuals (b, c) with a mild finite-M tail term. Used only to rank
    candidates before exact arb certification (plan_law.certify_ladder); never enters any certificate."""
    import math as _math
    from . import plan_law as _pl, subbin_law as _sbl
    if not _pl.plan_has_closed_form_law(plan_doc):
        return 0.0
    specs = {s["id"]: s for s in plan_doc["spectra"]}
    stages = []
    for k, st in enumerate(plan_doc["stages"]):
        sp = specs[st["spectra"]]
        sel = st["select"]
        N = int(st["N"])
        dof = int(sel.get("dof", 4 * N))
        fine = sp.get("emit") == "complex"
        if k == 0 and N == 1 and st["combine"]["kind"] != "COH_SEGCOMB":
            sig = 0.0
        else:
            sig, geo = _pl.exec_provider_sigma(plan_doc, sp)
            if sp.get("subbin_shift") == "per_segment" and sp.get("kind") in _sbl.SHIFT_KINDS and _sbl.enabled():
                a, b, c = _sbl.zparams(geo["P"], geo["y"], geo["z"])
                M = max(1, _sbl.stage_segments(st))
                # subbin_avg/2 averages the lattice-bin cross term (a^2/12 in quadrature with mu*t); a slight
                # discount on the linear-a contribution mirrors that quadrature without arb
                sig_mean = _math.sqrt(0.55 * (a * a / 12.0) + a * b / 2.0 + b * b + c * c)
                sig = min(sig, sig_mean * (1.0 + 0.45 / _math.sqrt(M)))
        stages.append({
            "k": k, "dof": dof, "N": N, "L": float(st["L"]), "x": float(sel["x"]),
            "mu": float(_pl._stride_mu(st)), "sigma": float(sig), "fine": bool(fine),
        })
    return float(_pl.ladder_d90(stages, p_det=p_det, nc=80, nq=80, conservative=False, tol=1.5e-2))


def prescreen_candidates(entries, budget, table, objective, max_ram_bytes=None, grid=None, p_det=0.9, top_k=10):
    """Rank (atlas_row, base_plan) entries by their best feasible exec_res variant's fast float depth.

    `entries`: sequence of dicts with keys `row`, `plan`, `shape` (and optional `D_fam`). Returns the top `top_k`
    entries sorted by descending projected exec_res depth (and ascending cost) whose best variant fits `budget`
    and `max_ram_bytes`. Pure-float pre-screen: exact arb certification runs on the returned shortlist."""
    from . import planner_adapters as _pa, planner_shapes as _ps
    per_k_all = None
    variants = grid_variants(grid)
    # When priced per kernel, coarse shift has cost factor 1 and dominates shift="none" for any (pc, cc, pf, cf) > 1
    scored = []
    for ent in entries:
        p0 = ent["plan"]
        if not applicable(p0):
            continue
        per_k = rows_priced(p0, table)
        r = ent["row"]
        D_fam = float(ent.get("D_fam") or (r.get("recert") or {}).get("D_fam") or 1e9)
        best_d, best_c = -1.0, float("inf")
        for v in variants:
            if per_k and v["shift"] == "none" and not is_identity(v):
                continue
            f = 1.0 if per_k else price_factor(v)
            if f is None:
                continue
            q = p0 if is_identity(v) else apply(p0, v, factor=1.0 if per_k else f,
                                                source=ROWS_PRICE_SOURCE if per_k else PRICE_SOURCE)
            if not is_identity(v) and not plan_P_ok(q):
                continue
            if max_ram_bytes is not None and _ps.estimate_ram_bytes(q) > max_ram_bytes:
                _ps.fit_tile_to_ram(q, max_ram_bytes, rank_only=True)
            if max_ram_bytes is not None and _ps.estimate_ram_bytes(q) > max_ram_bytes:
                continue
            try:
                c_q = float(_pa._table_cost_of_plan(q, table, objective)[0]) * float(f)
            except (ValueError, KeyError, ZeroDivisionError):
                continue
            if c_q > float(budget) * (1.0 + 1e-9):
                continue
            D_q = min(D_fam, prescreen_depth(q, params=r.get("params"), p_det=p_det))
            if (D_q, -c_q) > (best_d, -best_c):
                best_d, best_c = D_q, c_q
        if best_d > 0.0:
            scored.append((best_d, -best_c, ent))
    scored.sort(key=lambda t: (-t[0], -t[1]))
    return [t[2] for t in scored[:top_k]]


def dumps_grid(grid=None):
    return json.dumps(grid_variants(grid))
