# SPDX-License-Identifier: GPL-3.0-or-later
"""Family adapters (atlas-backed shapes + delta-tracked) and certification bridge.

Translates winning designs to vernier-plan/1 and certifies them through vernier.cert.certify.
"""
import copy
import datetime
import hashlib
import json
import math
import os
from decimal import Decimal

import mpmath as mp
from scipy import stats
from scipy.optimize import brentq

from . import cert as _cert
from . import plan as _plan
from . import planner_shapes as _shapes
from . import plan_law as _plan_law
from . import prices as _prices

DAY = _shapes.DAY
YEAR = _shapes.YEAR
REF_B = _shapes.REF_B

# Search-to-certified calibration factors
SEARCH_CAL = {"N1": 1.0, "N2": 1.0, "N3": 1.034, "N4": 1.01}

# Physical constants for analytical / delta-tracked evaluation
_G_EFF = 0.39
_K_SNR = 0.16 * 2.0 * 0.75 * _G_EFF


def _fmt_dec(val, sig=10):
    """Format a finite float as a valid vernier-cert/1 decimal string."""
    v = float(val)
    if not math.isfinite(v):
        v = 0.0
    if v == 0.0:
        return "0"
    if 1e-4 <= abs(v) < 1e9:
        s = f"{v:.{sig}g}"
    else:
        s = f"{v:.{sig}e}"
    # Ensure exact match to ^-?[0-9]+(\.[0-9]+)?([eE][-+]?[0-9]+)?$
    return s.replace("+", "")


THIN_BOX_PRICE = os.environ.get("VERNIER_THIN_BOX_PRICE", "1") != "0"   # thin/degenerate-box pricing switch (degenerate_box_count_ratio)
WALL_OBJECTIVES = ("core_s", "wall_8t", "wall_s", "wall_1t")
VALID_OBJECTIVES = ("core_s", "wall_8t", "wall_s", "wall_1t", "b_incl", "b_excl")


def is_wall_objective(objective):
    return objective in WALL_OBJECTIVES


def budget_to_eff_b(budget, box, table, objective):
    """Convert a planner budget (wall seconds or b ops) to reference-box effective b_incl for routing/seeding."""
    vol = max(1e-12, _shapes.box_volume_ratio(box))
    if is_wall_objective(objective):
        b_per_ns = _prices.table_b_per_ns(table) if table is not None else _prices.REFERENCE_BASELINE["b_per_ns_ref"]
        scale = _prices.table_metadata(table)["scale8"] if (table is not None and objective == "wall_8t") else (
            _prices.REFERENCE_BASELINE["default_scale8"] if objective == "wall_8t" else 1.0
        )
        return float(budget) * scale * b_per_ns * 1e9 / vol
    return float(budget) / vol


def _pass_b_per_sample(table):
    u = table["units"]
    if "pass_sample" in u and "b" in u["pass_sample"]:
        return float(u["pass_sample"]["b"])
    s = sum(float(u.get(k, {}).get("b", 0.0)) for k in _prices.PASS_BREAKDOWN)
    return s if s > 0.0 else 202.0


def _table_cost_of_plan(plan_doc, table, objective):
    """Evaluate plan cost from shape-resolved P2 kernel prices (if present) or analytical units under `table`.

    Under wall-clock objectives (`core_s` / `wall_8t`), uses `best_exact=True` so SA, atlas seeding, and
    `bench.replan_frontier` all see the cheapest measured/scaled registered EXACT `(variant, impl, device)`.
    """
    if is_wall_objective(objective):
        wc = _prices.plan_wall_cost(plan_doc, table, objective=objective, pick_variants=False, best_exact=True)
        val = wc["wall_8t_s_raw"] if objective == "wall_8t" else wc["core_s_raw"]
        return val, wc, wc["est"]
    est = _shapes.estimate_plan_units(plan_doc)
    counted = {"units": est["units"], "fft_calls": est["fft_calls"]}
    c = _prices.cost(counted, table, key="b")
    if objective == "b_excl":
        return c["excl"], c, est
    return c["incl"], c, est


_ATLAS_TIME_CACHE = {}


def _table_cache_sig(table):
    if not isinstance(table, dict):
        return str(table)
    ks = table.get("kernels") or []
    if ks:
        h = hashlib.sha256()
        for e in ks:
            if isinstance(e, dict):
                h.update(f"{e.get('kernel')}|{e.get('variant')}|{e.get('impl','default')}|{e.get('device','cpu')}|{e.get('threads',1)}|{float(e.get('ns',0.0)):.6g}\n".encode())
        k_sig = (len(ks), h.hexdigest()[:16])
    else:
        k_sig = (0, "")
    u = table.get("units") or {}
    u_sig = (
        round(float(u.get("pass_sample", {}).get("ns", 0.0)), 6),
        round(float(u.get("sum_term", {}).get("ns", 0.0)), 6),
        round(float(u.get("tree_node", {}).get("ns", 0.0)), 6),
    )
    return (table.get("name"), table.get("host"), k_sig, u_sig, table.get("gpu_device"))


def time_price_atlas(atlas, box, data_layout, table, objective="core_s", max_ram_bytes=None):
    """Compute and cache actual objective wall-clock cost (`core_s` / `wall_8t`) for atlas rows under `table`.

    Solves P5: seeds and shape selection use measured wall-clock time directly instead of scalar b-equivalents.
    When `max_ram_bytes` is set, prices each row AFTER `fit_tile_to_ram` (exact Doppler-halo + `dfd` tiling)
    and excludes rows that cannot fit under the RAM cap, guaranteeing monotone RAM-capped frontiers.
    Returns `{row_id: (cost_obj, D_scaled, shape)}` covering all certified + representative parameterised rows.
    """
    # on a degenerate box (zero fd / fdd width, volume ratio at its 1e-12 floor) the volume ratio says nothing
    # about cost (such boxes are priced by stage-0 template counts in _scale_row), so routing and seeding by
    # budget / volume would see a ~1e10x inflated effective budget; there the rows are priced on the box for every
    # objective and table (costs in the objective's own units) and routing / seeding use these prices.
    degenerate = THIN_BOX_PRICE and _shapes.box_is_degenerate(box)
    if not degenerate and (not is_wall_objective(objective) or
                           not (_prices.table_has_kernels(table) or _prices.table_has_ns(table))):
        return None
    bx_key = (
        round(float(box["f"][0]), 4), round(float(box["f"][1]), 4),
        round(_shapes.box_volume_ratio(box), 8), str(box.get("rect_at_fmax", True)),
        round(_shapes.data_window_span(data_layout), 1),
    )
    if degenerate:   # all degenerate boxes share the volume floor: key on the whole box
        bx_key = bx_key + (json.dumps(box, sort_keys=True, default=str),)
    ram_key = int(max_ram_bytes) if max_ram_bytes is not None else None
    atlas_sig = hashlib.sha256(
        ",".join(f"{r.get('id', '')}:{round(float(r.get('D', 0.0)), 6)}" for r in atlas).encode()
    ).hexdigest()[:16]
    ckey = (atlas_sig, len(atlas), bx_key, _table_cache_sig(table), objective, ram_key)
    cached = _ATLAS_TIME_CACHE.get(ckey)
    if cached is not None:
        return cached

    chosen = []
    uncert_by_shape = {}
    for r in atlas:
        if r.get("C_incl", 0.0) <= 0:
            continue
        if r.get("executable", True) is False:   # certified but not executable (planner_atlas.row_executable)
            continue
        if r.get("certified"):
            chosen.append(r)
        elif r.get("params") is not None:
            uncert_by_shape.setdefault(r.get("shape"), []).append(r)

    # a degenerate box prices each row with exact stage-0 counts (seconds per hundred rows): routing / seeding
    # there uses fewer uncertified samples per shape and no RAM fit (the planner's evaluation applies the RAM cap)
    n_unc = 12 if degenerate else 60
    if degenerate:
        max_ram_bytes = None
    for sh, rows in uncert_by_shape.items():
        rows.sort(key=lambda x: (float(x["C_incl"]), -float(x["D"])))
        if len(rows) <= n_unc:
            chosen.extend(rows)
        else:
            step = len(rows) / float(n_unc)
            idxs = {int(round(i * step)) for i in range(n_unc)} | {0, len(rows) - 1}
            for i in sorted(idxs):
                if 0 <= i < len(rows):
                    chosen.append(rows[i])

    out = {}
    adapters = {}
    for r in chosen:
        sh = r["shape"]
        ad = adapters.get(sh)
        if ad is None:
            ad = adapters[sh] = AtlasShapeAdapter(sh)
        try:
            pdoc, D, c_obj, _, _, _, _, _, _, _ = ad._scale_row(
                r, box, data_layout, table, objective, max_ram_bytes=max_ram_bytes,
                read_only=(max_ram_bytes is None), price_only=True,
            )
            if max_ram_bytes is not None and _shapes.estimate_ram_bytes(pdoc) > max_ram_bytes:
                continue
            if c_obj > 0 and math.isfinite(c_obj):
                out[r["id"]] = (float(c_obj), float(D), sh)
        except Exception:
            continue

    if len(_ATLAS_TIME_CACHE) > 16:
        _ATLAS_TIME_CACHE.clear()
    _ATLAS_TIME_CACHE[ckey] = out
    return out


def _objective_cost(cost_excl_b, T_read, plan_doc, box, table, objective):
    """Combine exact round excl b-cost with pass pricing and wall-clock pricing (core_s / wall_8t)."""
    B = _shapes.box_bandwidth(box)
    pass_rate = _pass_b_per_sample(table)
    pass_b = pass_rate * 2.0 * B * T_read
    c_incl = cost_excl_b + pass_b
    if is_wall_objective(objective):
        if _prices.table_has_ns(table):
            c_obj, wc, _ = _table_cost_of_plan(plan_doc, table, objective)
            # Fidelity guard: if a label-only atlas row (no native N1..N4 params) truncated stages/p_stages
            # so the translated plan's excl work is below the certified excl b-cost, scale search time up
            # conservatively so an under-translated row cannot cheat past faithfully translated designs.
            # Native N1..N4 plans are already faithfully translated and must match _table_cost_of_plan exactly.
            plan_src = (plan_doc.get("meta") or {}).get("source", "")
            is_native_plan = plan_src in ("N1_adapter", "N2_adapter", "N3_adapter", "N4_adapter")
            plan_b_excl = float(wc.get("b_excl") or 0.0)
            core_s = float(wc["core_s_raw"])
            if not is_native_plan and plan_b_excl > 0.0 and cost_excl_b > plan_b_excl * 1.05:
                fac = float(cost_excl_b) / plan_b_excl
                pass_s = float(wc.get("core_pass_s_raw") or 0.0)
                excl_s = max(0.0, core_s - pass_s)
                core_s = pass_s + excl_s * fac
                c_obj = (core_s / max(1.0, float(wc.get("scale8", 1.0)))) if objective == "wall_8t" else core_s
            return c_obj, c_incl, cost_excl_b, core_s
        # b-only paper table: convert exact round c_incl to nominal EPYC-7B12 core_s / wall_8t_s
        meta = _prices.table_metadata(table)
        b_per_ns = _prices.REFERENCE_BASELINE["b_per_ns_ref"] * float(meta["ref_score"])
        core_s = c_incl / (b_per_ns * 1e9)
        c_obj = (core_s / float(meta["scale8"])) if objective == "wall_8t" else core_s
        return c_obj, c_incl, cost_excl_b, core_s
    c_obj = cost_excl_b if objective == "b_excl" else c_incl
    return c_obj, c_incl, cost_excl_b, None


def _cert_objective_cost(wp6_cert, plan_doc, table, objective):
    """Extract the objective cost from a certificate (or compute wall-clock cost alongside)."""
    if is_wall_objective(objective):
        if _prices.table_has_ns(table):
            c_obj, _, _ = _table_cost_of_plan(plan_doc, table, objective)
            return float(c_obj)
        meta = _prices.table_metadata(table)
        b_per_ns = _prices.REFERENCE_BASELINE["b_per_ns_ref"] * float(meta["ref_score"])
        core_s = float(wp6_cert["cost"]["E0_b_incl"]) / (b_per_ns * 1e9)
        return (core_s / float(meta["scale8"])) if objective == "wall_8t" else core_s
    if objective == "b_excl":
        return float(wp6_cert["cost"]["E0_b_excl"])
    return float(wp6_cert["cost"]["E0_b_incl"])


FINAL_SIZE_CHECK = True   # Final size term always checked from x_fin (fail closed; no env override)


def _retained_tag():
    """Certificate tag of the retained-power law in force (absent for the linear law linear/1: such certificates
    stay byte-identical to the old certifier's)."""
    from . import retained as _ret
    law = _ret.current()
    return {} if law == _ret.LINEAR else {"retained_power_law": law}


def q14_bank_bounds(plan_doc, est):
    """Per-stage bank bounds (decimal strings) of the certificate's q14.bank, which the executor enforces as run conformance limits
    (exec.c cert_K: per tile, the stage-0 bank count and the templates evaluated at every stage; run.py
    conformance_summary: the box sums). Each entry is the max of the price-model expectation est['per_stage'][k]
    ['evaluated'] and the rigorous instance bound K_k of planner_shapes.stage_instance_counts (K_0 = exact stage-0
    count / Voronoi packing bound of the padded box summed over tiles, K_k = L_k mu_k), taken with and without
    global survivor de-duplication. The expectation alone is not a bound: on thin boxes (zero or tiny fdd range)
    the continuum A3* volume count gave K_0 = 1 for a 3.4e10-template bank, and on the standard
    per-tile boxes it is 3-40 % below the executed stage-0 bank. Unknown (infinite) instance bounds keep the
    expectation."""
    vals = [max(1.0, float(ps["evaluated"])) for ps in est["per_stage"]]
    try:
        Ks = [_shapes.stage_instance_counts(plan_doc, dedup=dd)[0] for dd in (False, True)]
    except Exception:  # noqa: BLE001 - minimal plans without box / bank geometry: the expectation (as before)
        return [_fmt_dec(v) for v in vals]
    out = []
    for k, v in enumerate(vals):
        kb = max([float(K[k]) for K in Ks if k < len(K) and math.isfinite(K[k]) and K[k] < 1e290], default=0.0)
        # the expectation (old string) where it clears the bound by > 1e-9 (10-digit rounding cannot cross it),
        # else the bound rounded UP
        out.append(_fmt_dec(v) if v > kb * (1.0 + 1e-9) else _fmt_dec_up(max(v, kb)))
    return out


def _fmt_dec_up(val):
    """Decimal string >= val: the exact integer ceil(val) below 2^53, else ceil at 10 significant digits."""
    v = float(val)
    if v < 2.0 ** 53:
        return str(int(math.ceil(v)))
    e = math.floor(math.log10(v)) - 9
    m = math.ceil(v / 10.0 ** e * (1.0 + 1e-15))
    return f"{m}e{e}"


def apply_uniform_cap(D_cert, scale, adjust):
    """Apply a cap that certifies the executed plan on the uniform layout to a certificate depth D_cert that
    already carries the transfer factors `scale` (blocktab, gap law / gapseg, weightfix). adjust(D_uniform) -> (D, rec)
    returns min(D_uniform, cap) (or D_uniform unchanged). Result: min(D_cert / scale, cap) x scale, i.e.
    min(D, cap) x factors (D 100, f 0.9, cap 80 -> 72, not min(90, 80) = 80)."""
    D_unif = float(D_cert) / float(scale)
    D_adj, rec = adjust(D_unif)
    if float(D_adj) < D_unif:
        return float(D_adj) * float(scale), rec
    return float(D_cert), rec


def _build_certificate(
    plan_doc,
    data_layout,
    D_cert,
    cost_excl_b,
    cost_incl_b,
    table,
    *,
    alpha=0.01,
    p_det=0.9,
    p_det_lower=None,
    engine="arb (adapter bridge)",
    prec_bits=128,
    capture_lemma="adapter",
    offset_law="Q14.3a",
    size_terms=None,
    q14_bank=None,
    q14_child=None,
    q14_tails=None,
    lineage_kind="Minkowski",
    meta=None,
    design_params=None,
):
    """Construct a 100% schema-valid vernier-cert/1 document matching plan_doc.

    Plan-ladder and fine-column spacing rules: for plans with a closed-form stage law (A3* banks with mu, chi2
    selectors: N4 / SC-BCC and N4-built coherent_prefix plans) the certified depth is min(D_cert, D of the N4 law on the
    plan's own ladder with sigma_e at the executed fine-column spacing); both values go to meta.c1c2."""
    stages = plan_doc["stages"]
    K = len(stages)
    # cap order: executed-geometry caps (mtf executed geometry / executed stage 0) certify the executed plan on the uniform layout before the
    # multiplicative transfer factors applied below (blocktab sqrt(kappa), gap law / gapseg, weightfix f; the C-5 window
    # factor separately). Sound order: min(D, cap) x factors, never min(D x factors, cap) (which overstates whenever the
    # cap binds: D 100, f 0.9, cap 80 -> 80 instead of 72). _cap_scale collects the factors, _cap_win the window factor.
    _d_start = float(D_cert)
    _cap_scale = 1.0
    _cap_win = 1.0
    _unc = _plan.uncertifiable_reasons(plan_doc) + _plan_law.uncovered_cell_reasons(plan_doc)
    if _unc:   # fail closed
        raise ValueError("plan is not certifiable: " + "; ".join(_unc))
    # shared block table: block-table stages keep the capture fraction kappa of their non-centrality (blocktab.stage_capture).
    # D_cert comes from the row's ladder without it; scaling D by sqrt(prod kappa) scales EVERY stage's lambda by
    # prod kappa <= the blocktab stages' own factor, so the scaled depth is a valid (conservative) certificate.
    if any("blocktab" in (st.get("combine") or {}) for st in stages):
        from . import blocktab as _bt
        _bt_recs, _bt_prod = _bt.plan_capture(plan_doc)
        _D_nobt = float(D_cert)
        D_cert = float(D_cert) * math.sqrt(_bt_prod)
        _cap_scale *= math.sqrt(_bt_prod)
        meta = dict(meta or {})
        meta["blocktab"] = {"D_without": _D_nobt, "factor_lambda": _bt_prod, "factor_D": math.sqrt(_bt_prod),
                            "stages": _bt_recs, "rule": "D x sqrt(prod kappa_k) (all stages scaled: conservative)"}
    # Gap-aware stage law: selected when the data layout carries per-detector SFT start
    # times (gap_law.is_gap_layout); the uniform-duty law (paper's idealised model) stays the default.  The family's
    # depth is scaled by gap_law.depth_scale (coverage in lambda_k, dof deficit, mismatch amplification); closed-form
    # plans also re-evaluate their own ladder under the gap law (C-1).  APPROXIMATE-class certificate change.
    from . import gap_law as _gl
    gap = _gl.is_gap_layout(data_layout)
    # a weighted plan is certified as f x (the gap-aware certificate of its adapted BASE plan on the same
    # layout), f = weighted_gapcert.dominance (rigorous dominance transfer W vs B on the tile data, f <= 1).  The depth
    # laws below run on the base plan; the size side (caps, final size) on the weighted plan itself (q14_view).
    weighted = any(sp.get("term_weight") for sp in plan_doc.get("spectra", []))
    plan_law_doc = plan_doc
    wg_rec = None
    if weighted:
        from . import weighted_gapcert as _wg
        from . import gapseg as _gs0
        if not (gap and isinstance((data_layout or {}).get("exec_geom"), dict)):
            raise ValueError("weighted plan: certified only on a gap layout with exec_geom (weighted_gapcert)")
        wg_rec = _wg.dominance(plan_doc, data_layout)
        plan_law_doc = _gs0.adapt_plan(_wg.base_plan(plan_doc), frac=0.0)
        if not wg_rec["factor"] > 0.0:
            raise ValueError("weighted plan: no dominance factor (weighted_gapcert)")
    data_aware = gap and any(st.get("select", {}).get("adapt_dof") for st in stages)
    if data_aware:
        # Data-aware plan (adapt_dof thresholds, min_valid_frac masks): the law on the executor's own
        # band-series geometry of the layout (gapseg.executor_geometry -> data_layout["exec_geom"]); required, since
        # the provider grid and validity mask depend on the data extent and the timing tables.
        from . import gapseg as _gs
        if not isinstance(data_layout.get("exec_geom"), dict):
            raise ValueError("a data-aware plan needs data_layout['exec_geom'] (gapseg.executor_geometry)")
        gs = _gs.depth_scale(plan_law_doc, data_layout)
        D_unif = float(D_cert)
        D_cert = float(D_cert) * gs["factor"]
        _cap_scale *= float(gs["factor"])
        meta = dict(meta or {})
        meta["gapseg"] = {"D_uniform": D_unif, "factor": gs["factor"], "factor_uncapped": gs["factor_uncapped"],
                          "layout_sha256": _gl.layout_sha256(data_layout), "class": "APPROXIMATE (certificate)",
                          "stages": [{k: (round(v, 6) if isinstance(v, float) else v) for k, v in t.items()
                                      if k in ("k", "d_A", "d_U", "dof_full", "amp", "x_cert", "q_t", "frac")}
                                     for t in gs["stages"]],
                          "D_surrogate": [gs["D_surrogate_uniform"], gs["D_surrogate_data_aware"]],
                          "rule": gs["rule"]}
    elif gap:
        gs = _gl.depth_scale(plan_doc, data_layout)
        D_unif = float(D_cert)
        D_cert = float(D_cert) * gs["factor"]
        _cap_scale *= float(gs["factor"])
        meta = dict(meta or {})
        meta["gap_law"] = {"D_uniform": D_unif, "factor": gs["factor"], "factor_uncapped": gs["factor_uncapped"],
                           "layout_sha256": _gl.layout_sha256(data_layout), "class": "APPROXIMATE (certificate)",
                           "stages": [{k: (round(v, 6) if isinstance(v, float) else v) for k, v in t.items()
                                       if k in ("k", "kappa", "dof_full", "dof_miss", "amp", "n_seg_empty")}
                                      for t in gs["stages"]],
                           "D_surrogate": [gs["D_surrogate_uniform"], gs["D_surrogate_gap"]],
                           "rule": gs["rule"]}
    c1 = _plan_law.c1_c2_depth(plan_law_doc, float(D_cert), params=design_params, p_det=p_det,
                               layout=data_layout if gap else None)
    if c1["applied"]:
        meta = dict(meta or {})
        meta["c1c2"] = {"D_row": c1["D_row"], "D_plan": c1["D_plan"], "reduced": bool(c1["reduced"]),
                        "rule": "plan ladder + executed fine-column spacing"
                                + (" under the gap-aware law" if gap else "")}
        # joint law: the law set the plan-ladder depth was certified under (re-check with the same knobs)
        from . import certjoint as _cj, condy_law as _cy
        if _cj.tag():
            meta["c1c2"]["cert_joint"] = _cj.tag()
        if _cy.enabled() and not gap:
            meta["c1c2"]["joint_law"] = _cy.LAW
        if c1.get("cross_law"):
            meta["c1c2"]["cross_law"] = c1["cross_law"]
        D_cert = c1["D_cert"]
    elif c1.get("window"):
        meta = dict(meta or {})
        meta["window_antenna"] = {"D_row": c1["D_row"], "r_min": c1["window"]["r_min"], "rule": c1["window"]["rule"]}
        # unfloored window factor; the certificate floors once at the end
        # (D_floor). c1["D_cert"] is floor2(D sqrt(r_min)): carrying it into the cap ratios lost 0.01 on 186 rows.
        _D_prewin = float(D_cert)
        _cap_win = math.sqrt(float(c1["window"]["r_min"]))
        D_cert = min(_D_prewin * _cap_win, _D_prewin)
    if wg_rec is not None:
        meta = dict(meta or {})
        meta["weightfix_gapcert"] = {"D_base": float(D_cert), "factor": float(wg_rec["factor"]),
                                     "layout_sha256": _gl.layout_sha256(data_layout), "version": wg_rec["version"],
                                     "class": "dominance transfer vs the base plan's gap-aware certificate (f <= 1)",
                                     "stages": [{kk: vv for kk, vv in t.items() if kk in ("k", "weighted", "f", "x_w", "x_b",
                                                                                           "dof_act", "sigma_sum", "q_t")}
                                                for t in wg_rec["stages"]],
                                     "rule": wg_rec["rule"]}
        D_cert = float(D_cert) * float(wg_rec["factor"])
        _cap_scale *= float(wg_rec["factor"])
    if _shapes.canonical_shape((plan_doc.get("meta") or {}).get("shape") or "") == "mtf":
        # the family (atlas-row) D certifies an mtf plan only if its executed geometry is covered stage by
        # stage; otherwise the stored executed-geometry certificate of this plan caps it (mtf_fidelity.certificate_adjust)
        from . import mtf_fidelity as _mf
        # cap order: the stored executed-geometry certificates already carry this plan's window factor (r_min_plan), so
        # they are compared on the uniform layout (D / _cap_scale) and the transfer factors are applied afterwards
        D_cert, _fid = apply_uniform_cap(D_cert, _cap_scale,
                                         lambda D: _mf.certificate_adjust(plan_doc, D, win=_cap_win, d_start=_d_start))
        if _fid is not None:
            meta = dict(meta or {})
            if _cap_scale != 1.0:
                _fid = dict(_fid, cap_scale=_cap_scale, rule_order="min(D, cap) x transfer factors")
            meta["mtf_fidelity"] = _fid
    from . import n2_fidelity as _n2f
    if _n2f.applies(plan_doc):
        # an N2-family plan's stage 0 is certified as executed only by the row-level executed-stage-0 cap
        D_cert, _fid2 = _n2f.certificate_adjust(plan_doc, D_cert, d_start=_d_start, scale=_cap_scale, win=_cap_win)
        if _fid2 is not None:
            meta = dict(meta or {})
            meta["n2_stage0_fidelity"] = _fid2
    from . import ss_fidelity as _ssf
    if _ssf.applies(plan_doc):
        # the SS-chain family law models another executor (lattices, thresholds, segment sets, sc_a kernel);
        # only a stored executed-geometry certificate of this plan's executed key proves it
        D_cert, _fid3 = _ssf.certificate_adjust(plan_doc, D_cert, d_start=_d_start, scale=_cap_scale, win=_cap_win)
        if _fid3 is not None:
            meta = dict(meta or {})
            meta["ss_fidelity"] = _fid3
    D_floor = max(0.01, math.floor(float(D_cert) * 100.0 + 1e-9) / 100.0)
    p_lo = float(p_det_lower) if p_det_lower is not None else float(p_det)
    p_lo = max(float(p_det), min(1.0, p_lo))

    est = _shapes.estimate_plan_units(plan_doc)
    pass_rate = _pass_b_per_sample(table)
    tiling_oh = max(1.0, float(est["tiling_overhead"]))

    # Caps' Markov terms P0(some tile overflows cap_k) <= E0 #surv_box_k / cap_k, with
    # E0 #surv_k from planner_shapes.survivor_bounds: the planner's expectation at stage 0 and new-data stages, a
    # rigorous bound at refinement stages (arb bound: min of Q14, SVD-monotone pair bounds, Ky Fan chains). A plan whose caps cannot keep the terms <= eps is not certified.
    pf = (plan_doc.get("meta") or {}).get("planfix") or {}
    if pf.get("uncertified"):
        raise ValueError(f"uncertified plan: {pf['uncertified']}")
    cap_terms = []
    for k_c, e_box, per, basis, b_lemma in _shapes.cap_markov_terms(plan_doc, est):
        v = min(1.0, max(1e-12, e_box) / float(per))
        cap_terms.append({"kind": "cap_markov", "stage": int(k_c), "E_surv": _fmt_dec(max(1e-12, e_box)), "cap": int(per),
                          "value": {"lo": _fmt_dec(v * (1 - 1e-9)), "hi": _fmt_dec(v * (1 + 1e-9))},
                          "lemma": ("Markov: P(#surv_k >= cap) <= E#surv_k / cap (union over tiles); E#surv_k = "
                                    + ("planner expectation (stage 0 / new data)" if basis == "planner"
                                       else f"rigorous bound: {b_lemma}"))})
    cap_hi = sum(Decimal(t["value"]["hi"]) for t in cap_terms)
    if cap_hi > Decimal(repr(alpha)) * Decimal(repr(_shapes.CAP_SIZE_SHARE)) * Decimal("1.0001"):
        raise ValueError(f"cap Markov terms {cap_hi} exceed the cap share of alpha: caps not sized (conform_caps)")
    # Size terms: ensure sum(hi) <= total.hi <= alpha
    if size_terms is None:
        a_fin = Decimal(repr(alpha)) * (Decimal(1) - Decimal(repr(_shapes.CAP_SIZE_SHARE)))
        a_hi = a_fin * Decimal("0.98")
        a_lo = a_fin * Decimal("0.95")
        fin = stages[-1]
        k_fin = est["per_stage"][-1]["evaluated"]
        q_fin = float(a_hi) / max(1.0, k_fin)
        fin_term = {"kind": "final_union", "stage": K - 1, "K": _fmt_dec(k_fin), "q": _fmt_dec(q_fin),
                    "value": {"lo": f"{a_lo:.6f}", "hi": f"{a_hi:.6f}"}, "lemma": "Q14.size_every_shift"}
        fsel = fin.get("select", {})
        if FINAL_SIZE_CHECK and "x" in fsel and "dof" in fsel and fin.get("combine", {}).get("kind") != "MAXPLUS_TRACK":
            # Final size term from the plan's own threshold on the executor's final bank (distinct
            # lattice points), not the declared q = alpha_fin / E#evaluated (that equality was never checked against x_fin)
            fdet = _shapes.final_size_bound_detail(plan_doc)
            fb, fu, fd, fq = fdet["bound"], fdet["union"], fdet["distinct"], fdet["q_fin"]
            if not math.isfinite(fb) or fb > float(a_fin) * (1.0 - 1e-6):
                raise ValueError(f"final-stage size bound {fb:.4g} (union {fu:.4g}, distinct survivors "
                                 f"{fd:.4g}, basis {fdet['basis']}) exceeds {float(a_fin):.4g}: final threshold not sized for the executor's bank")
            v = max(fb, 1e-300)
            k_eff = fdet["L_fin"] if (math.isfinite(fdet["L_fin"]) and fdet["L_fin"] > 0) else (fu / fq if (fq > 0 and math.isfinite(fu)) else k_fin)
            fin_term = {"kind": "final_union", "stage": K - 1, "K": _fmt_dec(k_eff),
                        "q": _fmt_dec(fq), "value": {"lo": _fmt_dec(v * (1 - 1e-9)), "hi": _fmt_dec(v * (1 + 1e-9))},
                        "lemma": (f"final-stage size ({fdet['basis']}): P0(final survivor) <= min(L_fin Q(x'_fin), "
                                  f"E0 #distinct final survivors): {fdet['lemma']}")}
        size_terms = [fin_term] + cap_terms
        tot_lo = format(Decimal(fin_term["value"]["lo"]) + sum(Decimal(t["value"]["lo"]) for t in cap_terms), "f")
        tot_hi_dec = Decimal(fin_term["value"]["hi"]) + cap_hi
        if FINAL_SIZE_CHECK and tot_hi_dec > Decimal(repr(alpha)):
            raise ValueError(f"total size bound {tot_hi_dec} exceeds alpha={alpha}")
        tot_hi = format(tot_hi_dec, "f")
    else:
        size_terms = [copy.deepcopy(t) for t in size_terms] + [
            t for t in cap_terms
            if not any(u.get("kind") == "cap_markov" and u.get("stage") == t["stage"] for u in size_terms)
        ]
        s_lo = sum((Decimal(t["value"]["lo"]) for t in size_terms), Decimal(0))
        s_hi = sum((Decimal(t["value"]["hi"]) for t in size_terms), Decimal(0))
        a_cap = Decimal(repr(alpha))
        if s_hi > a_cap:
            raise ValueError(f"total size bound {s_hi} exceeds alpha={alpha}")
        tot_lo, tot_hi = f"{s_lo:.8f}", f"{s_hi:.8f}"

    bank_arr = q14_bank or q14_bank_bounds(plan_doc, est)
    child_arr = q14_child or [str(int(st["bank"].get("m_max", 4096))) for st in stages[1:]]
    tails_arr = q14_tails or [_fmt_dec(float(st["select"].get("q", alpha / max(1.0, est["per_stage"][i]["evaluated"])))) for i, st in enumerate(stages)]
    thresh_arr = [float(st["select"]["x"]) for st in stages]
    lineage_arr = [lineage_kind] * K

    per_stage_cost = []
    for i, ps in enumerate(est["per_stage"]):
        u_dec = {k: _fmt_dec(v) for k, v in ps["units"].items() if v > 0}
        st_b = _prices.cost({"units": ps["units"], "fft_calls": {}}, table, key="b")["excl"] if "b" in next(iter(table["units"].values())) else 0.0
        per_stage_cost.append({"k": i, "units": u_dec, "b": _fmt_dec(st_b)})

    layout_hash = data_layout.get("layout_sha256")
    if not layout_hash and gap:
        layout_hash = _gl.layout_sha256(data_layout)
    if not layout_hash:
        layout_hash = hashlib.sha256(_plan.canonical_bytes(data_layout)).hexdigest()

    c_excl = max(0.0, float(cost_excl_b))
    c_incl = max(c_excl, float(cost_incl_b))

    # B5 (ABI 2): per-stage expected survivor bounds (box and tile, incl. fd/fdd tiling)
    n_tiles = max(1, int(_shapes._tile_band_components(plan_doc)["n_tiles"]))
    # E0_surv_box = the rigorous instance bound (not the price-model expectation)
    _sb = _shapes.survivor_bounds(plan_doc, est)
    surv_bounds = [
        {
            "stage": i,
            "E0_surv_box": _fmt_dec(max(1e-12, _sb[i]["E_surv"])),
            "E0_surv_tile": _fmt_dec(max(1e-12, _sb[i]["E_surv"] / n_tiles)),
            "K_tile": _fmt_dec(max(1.0, ps["evaluated"] / n_tiles)),
        }
        for i, ps in enumerate(est["per_stage"])
    ]

    cert_meta = dict(meta or {})
    cert_meta["exec_global_surv_dedup"] = bool(_shapes.effective_global_surv_dedup())
    cert_doc = {
        "schema": "vernier-cert/1",
        "meta": cert_meta,
        "plan_sha256": _plan.sha256(plan_doc),
        "data_layout_sha256": layout_hash,
        "created_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "software": {"version": "0.1.0", "abi": 4},
        "model": {
            "noise": "gaussian_stationary_known_floors",
            "timing": "exact_timing_tables",
            "population": {"cos_iota": "uniform[-1,1]", "psi": "uniform", "phi0": "uniform"},
            "guarantee": "per_source",
            **_retained_tag(),
        },
        "alpha": float(alpha),
        "p_det": float(p_det),
        "size": {"terms": size_terms, "total": {"lo": tot_lo, "hi": tot_hi}},
        "power": {
            "D_P": float(D_floor),
            "P_det_lower": f"{p_lo:.6f}",
            "miss": [
                {"k": i, "law": "ncx2", "offset_law": offset_law, "capture_lemma": capture_lemma}
                for i in range(K)
            ],
            "c_average": {"rule": "left_riemann", "n": 400},
        },
        "cost": {
            "price_set": table["name"],
            "E0_b_incl": _fmt_dec(c_incl),
            "E0_b_excl": _fmt_dec(c_excl),
            "pass_b_per_sample": float(pass_rate),
            "tiling_overhead": round(tiling_oh, 6),
            "per_stage": per_stage_cost,
        },
        "q14": {
            "bank": bank_arr,
            "child": child_arr,
            "tails": tails_arr,
            "thresholds": thresh_arr,
            "lineage": lineage_arr,
        },
        "numerics": {"engine": engine, "prec_bits": int(prec_bits)},
        "lean": None,
        "survivor_bounds": surv_bounds,
    }
    # Lean instance numbers (distinct-point bank bounds, arb tails, survivor-bound witnesses, unit
    # prices) next to the certificate's own; nothing above depends on them (vernier.lean_record, docs/lean.md)
    from . import lean_record as _lr
    try:
        cert_meta["lean_inputs"] = _lr.planner_record(plan_doc, table, est=est)
    except Exception as e:  # noqa: BLE001 - the record never changes whether or how a plan is certified
        cert_meta["lean_inputs"] = {"version": _lr.VERSION, "unsupported": f"{type(e).__name__}: {e}"[:300]}
    _cert.validate(cert_doc)
    errs = _cert.check_against_plan(cert_doc, plan_doc)
    if errs:
        raise RuntimeError(f"internal certificate/plan mismatch: {errs}")
    return cert_doc


def try_model_certify(plan_doc, data_layout, alpha, p_det, price_set, price_table=None, allow_pure_twins=False):
    """Delegate to the generic vernier.cert.certify when `plan_doc` carries a `model` block
    or when `allow_pure_twins=True` on small boxes.

    Returns None to fall back to the round certifier ONLY when no `model` block is attached (and
    `allow_pure_twins` is False) or when `cert.certify` raises `NotImplementedError` (a primitive
    twin does not yet implement StageLaw). Soundness and validation refusals (`ValueError`,
    `SchemaError`, `KeyError`, `RuntimeError`, e.g. `size bound exceeds alpha`, `pass_mismatch`,
    `no certified depth`, invalid `model` block) fail closed rather than falling back, because
    the fallback certifier is less strict on model constraints (`fp16_rel_err`, `pass_mismatch`,
    `MAXPLUS_TRACK` arb union bounds, explicit `model` blocks)."""
    has_model = bool(plan_doc.get("model") or plan_doc.get("meta", {}).get("model"))
    if not has_model and not allow_pure_twins:
        return None
    try:
        cdoc = _cert.certify(plan_doc, data_layout, alpha=alpha, p_det=p_det, price_set=price_set, price_table=price_table)
    except NotImplementedError:
        return None
    if not isinstance(cdoc, dict) or float(cdoc.get("power", {}).get("D_P", 0.0)) <= 0.0:
        raise ValueError("certifier returned invalid certificate or non-positive certified depth")
    errs = _cert.check_against_plan(cdoc, plan_doc)
    if errs:
        raise RuntimeError(f"certificate/plan mismatch: {errs}")
    return cdoc


# ---------------------------------------------------------------------------
# Base adapter
# ---------------------------------------------------------------------------

class ShapeAdapter:
    name = None
    cal_factor = 1.0

    def seeds(self, atlas, budget, box, objective="b_incl", n=12, table=None, time_costs=None):
        raise NotImplementedError

    def evaluate(self, spec, budget, box, data_layout, table, objective="b_incl", alpha=0.01, p_det=0.9, max_ram_bytes=None, rank_only=False):
        raise NotImplementedError

    def mutate(self, spec, rng):
        raise NotImplementedError

    def snap(self, spec, T_read=None, T0=None, T_K=None, delta=None):
        return copy.deepcopy(spec)

    def to_plan(self, spec, box, data_layout, alpha, price_set, objective, budget):
        raise NotImplementedError

    def certify(self, spec, plan_doc, box, data_layout, table, objective="b_incl", alpha=0.01, p_det=0.9):
        raise NotImplementedError


# ---------------------------------------------------------------------------
# Atlas-backed analytical adapter (for ss_chain, h, coherent_prefix, and fallback)
# ---------------------------------------------------------------------------

class AtlasShapeAdapter(ShapeAdapter):
    """Adapter for shapes driven by certified atlas rows + box/price scaling (ss_chain, h, coherent_prefix, azf fallback)."""

    def __init__(self, shape_name):
        self.name = shape_name

    def seeds(self, atlas, budget, box, objective="b_incl", n=16, table=None, time_costs=None, certified_only=False):
        from . import planner_atlas as _atlas
        rows = _atlas.nearest_seeds(
            atlas, budget, shape=self.name, objective=objective, n=n, box=box,
            table=table, time_costs=time_costs, certified_only=certified_only,
        )
        return [{"atlas_row": r} for r in rows]

    def _plan_from_row(self, r, box, data_layout, price_set, objective, budget, alpha=0.01, validate=False, read_only=False, price_only=False):
        out = self._plan_from_row_impl(r, box, data_layout, price_set, objective, budget, alpha=alpha, validate=validate,
                                       read_only=read_only, price_only=price_only)
        if box.get("rect_at_fmax") == "per_tile" and out[0].get("box", {}).get("rect_at_fmax") == "per_tile" \
                and _shapes.plan_has_anchored_bank(out[0]):
            pdoc = copy.deepcopy(out[0])          # anchored designs keep the rectangle (no per-tile box)
            pdoc["box"]["rect_at_fmax"] = True
            out = (pdoc,) + tuple(out[1:])
        if (self.name == "mtf" and _shapes.mtf_geom_mode() == "family" and isinstance(r.get("params"), dict)
                and not ((out[0].get("meta") or {}).get("mtffid") or {}).get("geom")):
            # knob mtf_geom=family on every rebuild path (the prebuilt atlas fast path skips n3_to_plan)
            from . import mtf_fidelity as _mf
            pdoc = _mf.retranslate(out[0], r["params"], alpha=alpha, rank_only=bool(read_only or price_only))
            out = (pdoc,) + tuple(out[1:])
        if (self.name == "mtf" and _shapes.mtf_s0_mode() != "native" and isinstance(r.get("params"), dict)
                and not (out[0].get("meta") or {}).get("s0fdd")):
            # knob mtf_s0 on every rebuild path (the prebuilt atlas fast path skips n3_to_plan)
            from . import mtf_fidelity as _mf
            pdoc = copy.deepcopy(out[0])
            if _mf.conform_stage0(pdoc, r["params"], _shapes.mtf_s0_mode()):
                _shapes.conform_plan(pdoc, alpha=alpha, size_final=True, rank_only=bool(read_only or price_only))
                out = (pdoc,) + tuple(out[1:])
        if r.get("antenna_f") and not _antenna_f_marked(out[0]):
            # rows certified with antenna 'f' coarse stages keep them on every rebuild path (the params / label
            # rebuilders do not know the flag); the plan's certificate then carries the 'f' window factor
            pdoc = copy.deepcopy(out[0])
            mark_antenna_f(pdoc)
            out = (pdoc,) + tuple(out[1:])
        return out

    def _plan_from_row_impl(self, r, box, data_layout, price_set, objective, budget, alpha=0.01, validate=False, read_only=False, price_only=False):
        win = _shapes.data_window_span(data_layout)
        Tr_ref = float(r["T_read"])
        Tr = min(Tr_ref, win)
        span_ratio = Tr / max(1.0, Tr_ref)
        if r.get("keep_ref_only") and not (span_ratio >= 0.999 and not r.get("_mutated") and abs(float(alpha) - 0.01) < 1e-9
                                           and isinstance(r.get("plan"), dict)
                                           and _shapes.is_reference_box(box, data_layout)):
            # keep-mask rows: certified for their stored keep plan on the reference box only (fail closed)
            raise ValueError("keep-mask atlas row outside its reference box")
        params = r.get("params")
        meta = {"atlas_id": r["id"], "family": r["family"], "label": r.get("label", "")[:160]}

        # Fast-path on the reference box: reuse the prebuilt validated atlas plan directly
        # (ensures 100% parity with atlas/frontier.jsonl and cuts time_price_atlas latency ~2x).
        if (
            span_ratio >= 0.999
            and not r.get("_mutated")
            and abs(float(alpha) - 0.01) < 1e-9
            and isinstance(r.get("plan"), dict)
            and _shapes.is_reference_box(box, data_layout)
        ):
            pdoc = r["plan"]
            meta_p = pdoc.get("meta") or {}
            if read_only or price_only:
                if not meta_p.get("planfix_conformed") and not meta_p.get("planfix_geom_conformed"):
                    pdoc = copy.deepcopy(pdoc)
                    pdoc["meta"].update(meta)
                    _shapes.conform_dechirp_cell(pdoc, yc=_shapes.design_yc_from_params(pdoc, r.get("params")))
                    _shapes.conform_stage_resolution(pdoc)
                    _shapes.conform_columns(pdoc)
                    _shapes.conform_windows(pdoc)
                    _shapes.conform_children(pdoc)
                    pdoc["meta"]["planfix_geom_conformed"] = 1
                    r["plan"] = pdoc
            else:
                if not meta_p.get("planfix_conformed"):
                    # Prebuilt atlas plans get full geometry, final threshold sizing, and caps
                    pdoc = copy.deepcopy(pdoc)
                    pdoc["meta"].update(meta)   # label first: the mtf de-chirp cell is read from params / label
                    # the row's own final threshold (the per-tile variant below is sized from it, not from the
                    # rectangle's, whose tile-face copies across fd / fdd tiles can be larger)
                    if (pdoc["stages"][-1].get("select") or {}).get("kind") == "union_final":
                        r["_x_fin_row"] = float(pdoc["stages"][-1]["select"]["x"])   # in-memory row only (not hashed)
                    _shapes.conform_dechirp_cell(pdoc, yc=_shapes.design_yc_from_params(pdoc, r.get("params")))
                    _shapes.conform_plan(pdoc, alpha=alpha, final_share=True)
                    pdoc["meta"]["planfix_conformed"] = 1
                    pdoc["meta"]["planfix_geom_conformed"] = 1
                    r["plan"] = pdoc
            pdoc = pdoc if read_only else copy.deepcopy(pdoc)
            if _shapes._A3STAR_ORIENT == "auto":
                # knob a3star_orient=auto: prebuilt (already conformed) atlas plans skip conform_plan, so the
                # stage-0 re-orientation is applied here on a copy (the cached row plan stays as stored)
                if read_only:
                    pdoc = copy.deepcopy(pdoc)
                _shapes.conform_a3star_orient(pdoc)
            if _shapes.CHILD_ENCLOSURE == "exact_cell" and any(
                    st["bank"].get("enclosure") == "minkowski_ellipsoid" for st in pdoc["stages"][1:]):
                # knob child_enclosure=exact_cell (or VERNIER_CHILD_ENCLOSURE): prebuilt atlas plans skip
                # conform_plan; convert the A3* -> A3* children stages and re-derive m_max on a copy
                if pdoc is r.get("plan") or read_only:
                    pdoc = copy.deepcopy(pdoc)
                _shapes.conform_children(pdoc)
            if _shapes._WIN_EXACT:
                # knob win_exact: prebuilt (conformed) atlas plans skip conform_plan; re-derive the rect_window
                # half-windows with the exact rule on a copy (the cached row plan stays as stored)
                if pdoc is r.get("plan") or read_only:
                    pdoc = copy.deepcopy(pdoc)
                _shapes.conform_windows(pdoc)
            if not _shapes._S0K:
                # knob s0k=False: the prebuilt plans skip conform_plan as well; name impl "ref" on a copy
                if pdoc is r.get("plan") or read_only:
                    pdoc = copy.deepcopy(pdoc)
                _shapes.conform_s0k(pdoc)
            if (box.get("rect_at_fmax") == "per_tile" and pdoc["box"].get("rect_at_fmax") != "per_tile"
                    and not _shapes.plan_has_anchored_bank(pdoc)):
                # (designs with anchored provider-column banks keep the rectangle: per-tile does not support them)
                # the requested per-tile box on the prebuilt (rectangle-conformed) plan; same lattice, a subset
                # of the rectangle's templates, so the row's certified depth holds and the rectangle-sized thresholds
                # are conservative
                pdoc = copy.deepcopy(pdoc)
                pdoc["box"]["rect_at_fmax"] = "per_tile"
                if not (read_only or price_only) and r.get("_x_fin_row") is not None:
                    # start the per-tile threshold from the row's own x_fin (re-sized below, never below it)
                    pdoc["stages"][-1]["select"]["x"] = float(r["_x_fin_row"])
            if not (read_only or price_only):
                # the prebuilt template's final threshold was sized with the instance counts of its
                # build (no cell copies, no copies across stage-0 tile faces); per-tile cells and tile-face copies can
                # raise them, so a certified plan gets the final threshold raised until the final size term holds
                # (raise_only: never lowered, unchanged when it already holds)
                if pdoc is r["plan"]:
                    pdoc = copy.deepcopy(pdoc)
                _shapes.size_final_threshold(pdoc, alpha=alpha, raise_only=True)
            if not read_only:
                _shapes.conform_columns(pdoc)    # ensure atlas plans satisfy column-spacing rules
                pdoc["meta"].update(meta)
                pdoc["cost"]["price_set"] = str(price_set)
                pdoc["cost"]["objective"] = _shapes.schema_objective(objective)
                if budget is not None and budget > 0:
                    pdoc["cost"]["budget"] = float(budget)
                if validate:
                    _plan.validate(pdoc)
            return pdoc, Tr, float(pdoc["stages"][0]["T"]), float(pdoc["stages"][-1]["T"]), float(pdoc["stages"][0]["L"])

        fast = bool(read_only or price_only)
        if isinstance(params, dict) and span_ratio >= 0.999:
            if self.name == "sc_bcc" and "Tp_d" in params:
                pdoc = _shapes.n4_to_plan(
                    params, box=box, data_layout=data_layout, alpha=alpha,
                    price_set=price_set, objective=objective, budget=budget, validate=validate,
                    rank_only=fast,
                )
                pdoc["meta"].update(meta)
                return pdoc, Tr, float(pdoc["stages"][0]["T"]), float(pdoc["stages"][-1]["T"]), float(pdoc["stages"][0]["L"])
            if self.name == "mtf" and "m0" in params:
                pdoc = _shapes.n3_to_plan(
                    params, box=box, data_layout=data_layout, alpha=alpha,
                    price_set=price_set, objective=objective, budget=budget, validate=validate,
                    rank_only=fast,
                )
                pdoc["meta"].update(meta)
                return pdoc, Tr, float(pdoc["stages"][0]["T"]), float(pdoc["stages"][-1]["T"]), float(pdoc["stages"][0]["L"])
            if self.name == "fdmt_subcoh_zoom" and "Ns" in params:
                pdoc = _shapes.n2_to_plan(
                    params, box=box, data_layout=data_layout, alpha=alpha,
                    price_set=price_set, objective=objective, budget=budget, validate=validate,
                    rank_only=fast,
                )
                pdoc["meta"].update(meta)
                return pdoc, Tr, float(pdoc["stages"][0]["T"]), float(pdoc["stages"][-1]["T"]), float(pdoc["stages"][0]["L"])

        # Fallback (custom boxes / shortened spans): reconstruct from atlas ladder using the atlas row label parser
        from . import planner_atlas as _atlas
        lab = str(r.get("label", ""))
        lad = [(min(float(a), float(b) * span_ratio), float(b) * span_ratio) for a, b in r["ladder"]]
        parsed = _atlas._parse_unify_label(lab, self.name)
        p_stages = parsed.get("p_stages")
        if "mu_stages" in parsed:
            ml = list(parsed["mu_stages"])
            mu_stages = [ml[min(i, len(ml) - 1)] for i in range(max(1, len(lad)))]
        elif "mu0" in parsed:
            mu_stages = [parsed["mu0"]] * max(1, len(lad))
        else:
            mu_stages = None
        kw = {k: parsed[k] for k in ("P_spec", "P_fine_spec", "coarse_cols_fd", "L_tree", "G_inc", "tree_Ms", "T_fine_target") if k in parsed}
        pdoc = _shapes.build_plan_from_ladder(
            self.name, lad, Tr, box=box, data_layout=data_layout, alpha=alpha,
            price_set=price_set, objective=objective, budget=budget,
            p_stages=p_stages, mu_stages=mu_stages,
            meta=meta, validate=validate, rank_only=fast, **kw,
        )
        if self.name == "mtf":
            _shapes.apply_strip_shift(pdoc, params)   # random strip offset: scaled N3 rows keep their stage-0 shift law
        return pdoc, Tr, float(pdoc["stages"][0]["T"]), float(pdoc["stages"][-1]["T"]), float(pdoc["stages"][0]["L"])

    def _scale_row(self, r, box, data_layout, table, objective, max_ram_bytes=None, read_only=False, price_only=False,
                   alpha=0.01):
        vol = _shapes.box_volume_ratio(box)
        win = _shapes.data_window_span(data_layout)
        Tr_ref = float(r["T_read"])
        Tr = min(Tr_ref, win)
        span_ratio = Tr / max(1.0, Tr_ref)

        # Price-table adjustment factor relative to paper-V2
        c_ex_ref = float(r["C_excl"])
        if table["name"] == "paper-hi":
            price_mult = 1.45
        elif table["name"] == "paper-N5":
            price_mult = 0.72
        else:
            price_mult = 1.0

        # Volume and span scaling of excl cost
        c_ex = c_ex_ref * vol * (span_ratio ** 2) * price_mult
        # Build plan for user box
        pdoc, Tr_eff, T0, TK, L0 = self._plan_from_row(
            r, box, data_layout, table["name"], objective, max(1.0, c_ex * 1.1), alpha=alpha,
            validate=False, read_only=(read_only and max_ram_bytes is None), price_only=price_only,
        )
        if box.get("rect_at_fmax") == "per_tile" and pdoc["box"].get("rect_at_fmax") != "per_tile":
            # the design fell back to the rectangle (anchored banks): price it as the rectangle
            vol = _shapes.box_volume_ratio(dict(box, rect_at_fmax=True))
            c_ex = c_ex_ref * vol * (span_ratio ** 2) * price_mult
        if max_ram_bytes is not None:
            _shapes.fit_tile_to_ram(pdoc, max_ram_bytes, rank_only=bool(read_only or price_only))
        # degenerate boxes (a zero-width fd or fdd range, or a volume ratio at its 1e-12 floor) have no
        # meaningful volume ratio (B |fd| |fdd| -> 0: the sc_bcc 1 core-s row priced 0.71 core-s on a benchmark box
        # with fdd = 0, measured ~2700 core-s). There the row is priced by the stage-0 template count instead: the
        # realised plan's exact stage-0 bank on this box over the same plan's bank on the atlas box (conservative:
        # ~6.6x above the measured cost on that box). Non-degenerate boxes keep the volume price (unchanged).
        cr = _shapes.degenerate_box_count_ratio(pdoc, vol) if THIN_BOX_PRICE else None
        if cr is not None and cr > vol:
            c_ex *= cr / vol
            pdoc.setdefault("meta", {})["degenerate_box_price"] = {"count_ratio": cr, "volume_ratio": vol}
        c_obj, c_incl, c_excl, wall_s = _objective_cost(c_ex, Tr_eff, pdoc, box, table, objective)

        # Depth scaling with span_ratio (coherent ~ sqrt(T), semicoherent ~ T^(1/4)) and box volume log correction
        st_fin = pdoc["stages"][-1]
        coh_final = abs(float(st_fin["T"]) - float(st_fin["L"])) / max(1.0, float(st_fin["L"])) < 0.05
        exp_t = 0.5 if coh_final else 0.25
        D = float(r["D"]) * (span_ratio ** exp_t)
        if vol != 1.0:
            # Threshold scales mildly with log(vol): D ~ 1 / sqrt(1 + 0.02 * log10(vol))
            D *= 1.0 / math.sqrt(max(0.5, 1.0 + 0.015 * math.log10(max(1e-12, vol))))
        return pdoc, D, c_obj, c_incl, c_excl, wall_s, Tr_eff, T0, TK, L0

    def evaluate(self, spec, budget, box, data_layout, table, objective="b_incl", alpha=0.01, p_det=0.9, max_ram_bytes=None, rank_only=False):
        r = spec["atlas_row"]
        try:
            pdoc, D, c_obj, c_incl, c_excl, wall_s, Tr, T0, TK, L0 = self._scale_row(
                r, box, data_layout, table, objective, max_ram_bytes=max_ram_bytes,
                read_only=(rank_only and max_ram_bytes is None), price_only=rank_only, alpha=alpha,
            )
        except ValueError:
            return None
        keep_rec = None
        if spec.get("keep"):
            # keep-mask variant of the row (planner knob keep_mask): masks + thresholds (antenna_keep.mark_plan),
            # price with the keep-aware unit model, certified depth D_row x f (dominance transfer, f <= 1)
            kv = keep_variant(pdoc, spec["keep"], box, data_layout, table, objective, c_excl, Tr, alpha=alpha)
            if kv is None:
                return None
            pdoc, c_obj, c_incl, c_excl, wall_s, f_dt, keep_rec = kv
            D = D * f_dt
        ram = _shapes.estimate_ram_bytes(pdoc)
        ram_ok = (max_ram_bytes is None) or (ram <= max_ram_bytes)
        # Reject truncated label-only coherent_prefix atlas rows whose translated b_incl is < 0.45 * C_incl
        # (e.g., atlas map.json labels truncated at 140 chars missing trailing stages/thresholds), so they
        # cannot cheat past faithfully translated sc_bcc / coherent_prefix plans.
        plan_src = (pdoc.get("meta") or {}).get("source", "")
        faithful_ok = True
        if self.name == "coherent_prefix" and plan_src not in ("N1_adapter", "N2_adapter", "N3_adapter", "N4_adapter") and c_incl > 0:
            v2_tbl = _prices.resolve_table("paper-V2")
            b_plan = float(_prices.plan_wall_cost(pdoc, v2_tbl, objective="b_incl", pick_variants=False, best_exact=False)["b_incl"])
            if b_plan < 0.45 * c_incl:
                faithful_ok = False
        # Label-only rows with truncated ladders (any family, not only coherent_prefix)
        from . import planner_atlas as _atlas
        if _atlas.atlas_row_truncated(r):
            faithful_ok = False
        feas = (c_obj <= budget * (1.0 + 1e-9)) and ram_ok and faithful_ok
        score = D if feas else -math.log10(max(1.0001, c_obj / max(1e-30, budget)))
        if not ram_ok:
            score -= 5.0 * math.log10(max(1.01, ram / max(1, max_ram_bytes)))
        return {
            "D": score, "D_raw": D, "D_cal": D, "cost": c_obj, "cost_incl": c_incl, "cost_excl": c_excl,
            "wall_s": wall_s, "T_read": Tr, "T0": T0, "TK": TK, "L0": L0, "feas": feas,
            "ram_bytes": ram, "ram_ok": ram_ok, "label": r.get("label", r["id"]),
            "spec": spec, "plan": pdoc, "certified_atlas": bool(r.get("certified")),
            "_rank_only": bool(rank_only), **({"keep": keep_rec} if keep_rec is not None else {}),
        }

    def mutate(self, spec, rng):
        # Perturb T_read / ladder span slightly while staying structurally valid
        s = copy.deepcopy(spec)
        r = s["atlas_row"]
        fac = math.exp(rng.uniform(-0.18, 0.18))
        new_tr = min(YEAR, max(10.0, float(r["T_read"]) * fac))
        scale = new_tr / max(1.0, float(r["T_read"]))
        r["T_read"] = new_tr
        r["ladder"] = [[float(a) * scale, float(b) * scale] for a, b in r["ladder"]]
        r["C_excl"] = float(r["C_excl"]) * (scale ** 2)
        r["D"] = float(r["D"]) * (scale ** 0.35)
        r["certified"] = False
        r["_mutated"] = True
        return s

    def to_plan(self, spec, box, data_layout, alpha, price_set, objective, budget):
        pdoc, _, _, _, _ = self._plan_from_row(
            spec["atlas_row"], box, data_layout, price_set, objective, budget, alpha=alpha, validate=True,
        )
        return pdoc

    def certify(self, spec, plan_doc, box, data_layout, table, objective="b_incl", alpha=0.01, p_det=0.9):
        from . import planner_atlas as _atlas
        _fc1 = _atlas.unify_p_stages_defaulted(spec["atlas_row"])   # fail closed (measured-only)
        if _fc1:
            raise ValueError(_fc1)
        mcert = try_model_certify(plan_doc, data_layout, alpha, p_det, table["name"], price_table=table)
        if mcert is not None:
            return float(mcert["power"]["D_P"]), _cert_objective_cost(mcert, plan_doc, table, objective), mcert
        ev = self.evaluate(spec, 1e99, box, data_layout, table, objective, alpha, p_det, rank_only=True)
        # Price the plan being certified (RAM-fitted tiles), not evaluate()'s fresh unfitted translation
        c_obj, c_incl, c_excl, _ = _objective_cost(ev["cost_excl"], ev["T_read"], plan_doc, box, table, objective)
        ev = dict(ev, cost=c_obj, cost_incl=c_incl, cost_excl=c_excl)
        _meta = {"atlas_id": spec["atlas_row"]["id"], "source": spec["atlas_row"]["source"]}
        if ev.get("keep") is not None:
            # the evaluated keep plan must be the plan being certified (masks, dof, thresholds)
            if _keep_signature(ev["plan"]) != _keep_signature(plan_doc):
                raise ValueError("keep_mask plan differs from the evaluated keep variant")
            _meta["keep_mask"] = ev["keep"]
        elif spec["atlas_row"].get("keep_ref_only"):
            # keep-mask row: the stored keep plan's masks / thresholds must be the certified ones
            if _keep_signature(spec["atlas_row"]["plan"]) != _keep_signature(plan_doc):
                raise ValueError("keep-mask row: plan differs from the row's certified keep plan")
            _meta["keep_mask"] = spec["atlas_row"].get("keep")
        elif any(sp.get("keep_mask") for sp in plan_doc.get("spectra", [])):
            raise ValueError("plan carries keep_mask but the atlas spec has no keep variant (not certifiable)")
        D_raw = ev["D_raw"]
        _wa = spec["atlas_row"].get("window_antenna")
        if isinstance(_wa, dict) and _wa.get("D_family") and float(spec["atlas_row"].get("D") or 0.0) > 0.0:
            # C-5 window factor (atlas regeneration): the row stores its family depth already capped by its
            # window factor (D = D_family sqrt(r_min)); _build_certificate applies the window cap of the plan being
            # certified, so it starts from the family depth (scaled like D_raw) and the cap is applied exactly once
            D_raw = float(D_raw) * float(_wa["D_family"]) / float(spec["atlas_row"]["D"])
        from . import cross_law as _xl
        if (_plan_law.plan_has_closed_form_law(plan_doc)
                and ((plan_doc.get("meta") or {}).get("exec_res") or _xl.enabled())
                and not any(sp.get("term_weight") for sp in plan_doc.get("spectra", []))):
            # C-4 atlas regeneration replaced row["D"] with the un-shifted C-4 depth, which would cap exec_res
            # variants below their sound plan_law depth D_plan. Restore the family / design-sigma cap (matching the
            # C-5 rule above) so c1_c2_depth returns min(D_fam, D_plan). The same holds for plans without
            # exec_res under cross_ant/1, whose D_plan can exceed the stored C-4 depth.
            # soundness note: the value raised here is only a cap. _build_certificate applies c1_c2_depth to
            # this same (closed-form, unweighted) plan, so the certificate is min(cap, D_plan) and D_plan, the C-4 law
            # on the executed plan's own providers / columns / tiles, certifies the executed geometry by itself.
            _rec = spec["atlas_row"].get("recert")
            if isinstance(_rec, dict) and _rec.get("D_fam") and float(spec["atlas_row"].get("D") or 0.0) > 0.0:
                D_raw = float(D_raw) * float(_rec["D_fam"]) / float(spec["atlas_row"]["D"])
            else:
                _st_des = _plan_law.plan_ladder_stages(plan_doc, params=spec["atlas_row"].get("params"),
                                                       c2=False, sigma_mode="design")
                _D_des, _ = _plan_law.certify_ladder(_st_des, p_det=p_det)
                D_raw = max(float(D_raw), float(_D_des))
        cert_doc = _build_certificate(
            plan_doc, data_layout, D_raw, ev["cost_excl"], ev["cost_incl"], table,
            alpha=alpha, p_det=p_det,
            engine="arb (certified atlas row)" if ev["certified_atlas"] else "mpmath 50-digit (scaled atlas)",
            prec_bits=128 if ev["certified_atlas"] else 166,
            capture_lemma=f"atlas:{spec['atlas_row']['family']}",
            meta=_meta,
            design_params=spec["atlas_row"].get("params"),
        )
        return float(cert_doc["power"]["D_P"]), ev["cost"], cert_doc


# ---------------------------------------------------------------------------
# Keep-mask variants of atlas rows (planner knob keep_mask, default off)
# ---------------------------------------------------------------------------
KEEP_PHI_DEFAULT = (0.5, 0.6, 0.7)
KEEP_MIN_TERMS = 32          # providers with fewer (segment, detector) terms gain nothing (measured)
KEEP_F_MIN = 0.95            # variants with a certified depth factor below this are not offered


def keep_knob(knobs):
    """Normalised keep_mask knob: None (off, default) or a list of {'phi', 'mask_layout'} dominance-transfer variants
    ([] = certified keep rows only).  knobs['keep_mask']: False/None (off) | True (the family-certified keep rows of
    data/frontier_keep.jsonl) | dict(dt=True, phi=0.5 | [..], mask_layout='gap_free' | 'layout'): additionally
    dominance-transfer variants of every eligible row (certified factor f <= 1; slow: about 1 min per row)."""
    v = (knobs or {}).get("keep_mask")
    if v is None or v is False:
        return None
    if v is True:
        return []
    ml = "gap_free"
    if isinstance(v, dict):
        if not v.get("dt"):
            return []
        ml = v.get("mask_layout", ml)
        v = v.get("phi", True)
    if ml not in ("gap_free", "layout"):
        raise ValueError(f"knobs['keep_mask'] mask_layout must be 'gap_free' or 'layout', got {ml!r}")
    if v is True:
        phis = list(KEEP_PHI_DEFAULT)
    elif isinstance(v, (int, float)) and not isinstance(v, bool):
        phis = [float(v)]
    elif isinstance(v, (list, tuple)):
        phis = [float(x) for x in v]
    else:
        raise ValueError(f"knobs['keep_mask'] must be a bool, a kept fraction, a list or a dict, got {v!r}")
    if not phis or any(not (0.05 <= x < 1.0) for x in phis):
        raise ValueError(f"knobs['keep_mask'] kept fractions must lie in [0.05, 1), got {phis}")
    return [{"phi": x, "mask_layout": ml} for x in phis]


def keep_eligible(plan_doc):
    """True if the plan has a per-detector power provider (fft_seg / sc_a power, antenna per_detector) with at least
    KEEP_MIN_TERMS (segment, detector) terms that a stage reads with T == T_seg."""
    from . import antenna_keep as _ak
    n_det = len(plan_doc["data"]["detectors"])
    used = {st["spectra"]: st for st in plan_doc["stages"]}
    for sp in plan_doc["spectra"]:
        if not _ak._is_pd_power(sp) or sp.get("lazy") or sp["id"] not in used:
            continue
        n_seg = int(sp["segments"].get("count", 1))
        if n_seg * n_det >= KEEP_MIN_TERMS and all(abs(float(st["T"]) - float(sp["T_seg"])) <= 1e-6 * float(sp["T_seg"])
                                                   for st in plan_doc["stages"] if st["spectra"] == sp["id"]):
            return True
    return False


def keep_base_capture(plan_doc):
    """True if the atlas row behind plan_doc certifies its per-detector power stages with the antenna-pattern (AM) capture factor
    (row recert.n3diag, am_capture.py) or is an antenna 'f' design; False otherwise (dominance transfer then charges the
    absolute keep capture)."""
    from . import planner_atlas as _atlas
    rid = (plan_doc.get("meta") or {}).get("atlas_id")
    if not rid:
        return False
    for r in _atlas.load_atlas(antenna_f=True):
        if r.get("id") == rid:
            return bool((r.get("recert") or {}).get("n3diag")) or rid.endswith("-f")
    return False


def _keep_signature(plan_doc):
    """Masks, the resolved provider segment GPS times, and the (dof, x) of the stages that read masked providers (the
    parts the keep certificate covers).  A keep mask selects (segment, detector) terms by their antenna response at
    those times; a time-shifted plan (e.g. window_select.apply_window) must not reuse a mask certified for other
    sidereal phases, so the segment times are part of the signature and AtlasShapeAdapter.certify fails closed on a
    shifted keep plan (a moved sl_m15+keep60 kept D 16.46 while its stage-0 keep trace
    ratio fell 0.836 -> 0.420)."""
    from . import gap_law as _gl
    masked = {sp["id"] for sp in plan_doc.get("spectra", []) if sp.get("keep_mask")}
    return json.dumps(
        [[sp.get("id"), sp.get("keep_mask"),
          [[round(float(a), 3), round(float(b), 3)] for a, b in _gl._provider_segments(plan_doc, sp)]]
         for sp in plan_doc.get("spectra", []) if sp.get("keep_mask")]
        + [[st["select"].get("dof"), st["select"].get("x")] for st in plan_doc.get("stages", [])
           if st.get("spectra") in masked])


def _units_b(plan_doc, tbl):
    est = _shapes.estimate_plan_units(plan_doc)
    return float(_prices.cost({"units": est["units"], "fft_calls": est.get("fft_calls", {})}, tbl)["excl"])


def keep_variant(pdoc, keep, box, data_layout, table, objective, c_excl, T_read, alpha=0.01):
    """(keep plan, c_obj, c_incl, c_excl, wall_s, f, record) of the row plan `pdoc` with the keep mask `keep`
    ({'phi', 'mask_layout'}), or None if the plan has no eligible provider or the mask is not certified (f < 1:
    a certified loss is never offered).  Price: the round excl cost x the unit-model ratio keep / base (paper-V2
    units), and for wall objectives the plan-level wall model of the keep plan."""
    from . import antenna_keep as _ak
    from . import gap_law as _gl
    if not keep_eligible(pdoc):
        return None
    pk = copy.deepcopy(pdoc)
    gap = _gl.is_gap_layout(data_layout)
    lay = data_layout if gap else None
    ids = _ak.mark_plan(pk, float(keep["phi"]), lay, mask_layout=keep.get("mask_layout", "gap_free"), adapt=gap)
    if not ids:
        return None
    # the masked stages' survivor bounds differ from the row's: re-size the declaring caps (certificate Markov terms)
    if any(((st["select"].get("cap") or {}).get("per_tile") or (st["select"].get("cap") or {}).get("per_cluster"))
           for st in pk["stages"]):
        try:
            _shapes.conform_caps(pk)
        except (ValueError, ArithmeticError):
            return None
    # the certificate's final size term must still hold with the masked parents (rigorous pair / chain bounds get
    # looser when a parent sums fewer terms); a variant that would need a higher final threshold is not offered
    # (raising x_fin changes an unmasked stage: outside the dominance transfer)
    fin = pk["stages"][-1]
    fsel = fin.get("select", {})
    if "x" in fsel and "dof" in fsel and fin.get("combine", {}).get("kind") != "MAXPLUS_TRACK":
        a_fin = float(alpha) * (1.0 - _shapes.CAP_SIZE_SHARE) * (1.0 - 1e-6)
        try:
            fb = float(_shapes.final_size_bound_detail(pk)["bound"])
            if not (math.isfinite(fb) and fb <= a_fin):
                # raise the final threshold until the size term holds; (DT) charges the change (f < 1)
                _shapes.size_final_threshold(pk, alpha=alpha, raise_only=True)
                fb = float(_shapes.final_size_bound_detail(pk)["bound"])
        except (ValueError, ArithmeticError, KeyError):
            return None
        if not (math.isfinite(fb) and fb <= a_fin):
            return None
    # the row's certified depth includes the capture factor of its per-detector power stages (AM capture recertification) or of
    # its antenna 'f' stages; otherwise the absolute keep capture is charged (base_capture=False)
    try:
        dt = _ak.certify_keep(pdoc, pk, None, base_capture=keep_base_capture(pdoc))
    except (NotImplementedError, ValueError):
        return None
    f = float(dt["factor"])
    if not (f >= KEEP_F_MIN):
        return None
    f = min(f, 1.0)
    v2 = _prices.resolve_table("paper-V2")
    b0 = _units_b(pdoc, v2)
    ratio = (_units_b(pk, v2) / b0) if b0 > 0 else 1.0
    c_obj, c_incl, c_ex, wall_s = _objective_cost(float(c_excl) * ratio, T_read, pk, box, table, objective)
    rec = {"phi": float(keep["phi"]), "mask_layout": keep.get("mask_layout", "gap_free"), "providers": ids,
           "factor": f, "unit_cost_ratio": ratio, "dominance": dt,
           "rule": "D_cert = D_row x f, f <= 1 (dominance transfer, antenna_keep.certify_keep; gap_law cap 1)"}
    pk.setdefault("meta", {})["keep_mask"] = {k: rec[k] for k in ("phi", "mask_layout", "providers", "factor",
                                                                 "unit_cost_ratio")}
    return pk, c_obj, c_incl, c_ex, wall_s, f, rec


# ---------------------------------------------------------------------------
# Certified atlas parameter cache
# ---------------------------------------------------------------------------

_CERT_PARAM_CACHE = {}


def _lookup_certified_atlas_params(shape, spec, table_name):
    """If `spec` is bit-identical to a certified parameterised row in atlas/frontier.jsonl, return (D_cert, C_excl)."""
    from . import retained as _ret
    if table_name not in ("paper-V2", "paper-M2") and not str(table_name).startswith("local-"):
        return None
    if _CERT_PARAM_CACHE.get(("_law", "")) != _ret.current():
        _CERT_PARAM_CACHE.clear()
        _CERT_PARAM_CACHE[("_law", "")] = _ret.current()
    if len(_CERT_PARAM_CACHE) <= 1:
        from . import planner_atlas as _atlas
        try:
            rows = _atlas.load_atlas()
        except Exception:
            rows = []
        for r in rows:
            # only rows certified under the current certifier rule are reused as certified values; older rows
            # (planner_atlas.stale_certified_rows) go through cert.py again
            # and only rows certified under the retained-power law in force (row recert.law, absent = linear/1)
            if (_atlas.row_cert_current(r) and isinstance(r.get("params"), dict)
                    and (r.get("recert") or {}).get("law", _ret.LINEAR) == _ret.current()):
                key = (r["shape"], json.dumps(r["params"], sort_keys=True, separators=(",", ":")))
                _CERT_PARAM_CACHE[key] = (float(r["D"]), float(r["C_excl"]))
        if len(_CERT_PARAM_CACHE) <= 1:
            _CERT_PARAM_CACHE[("_empty", "")] = None
    key = (shape, json.dumps(spec, sort_keys=True, separators=(",", ":")))
    return _CERT_PARAM_CACHE.get(key)


# ---------------------------------------------------------------------------
# Delta-tracked Adapter (MAXPLUS_TRACK: frequency-wandering tracks, delta >= 1, J in {0,1})
# ---------------------------------------------------------------------------

def _logsf_chi2(x, k):
    v = float(stats.chi2.logsf(x, k))
    if v > -700.0:
        return v
    return float(mp.log(mp.gammainc(k / 2.0, x / 2.0, mp.inf, regularized=True)))


def _lam_req_delta(N, logM, alpha=0.01, p_det=0.9):
    k = 4 * max(1, int(N))
    target = math.log(alpha) - logM
    hi = k + 60.0 * math.sqrt(k) + 40.0 * max(1.0, logM) + 200.0
    x = brentq(lambda t: _logsf_chi2(t, k) - target, k * 0.5, hi)
    lam = brentq(lambda l: float(stats.ncx2.sf(x, k, l)) - p_det, 1e-6, 20.0 * x + 2000.0)
    return float(lam), float(x)


class DeltaTrackedAdapter(ShapeAdapter):
    """Max-plus delta-tracked stage evaluator and certifier (delta >= 1, optional glitch jump J=1)."""

    name = "delta_tracked"

    def seeds(self, atlas, budget, box, objective="b_incl", n=12, table=None, time_costs=None):
        # Generate a grid of (T_0, L_0, delta, J) candidates spanning SHV (13.65h) to multi-day WANDER tracks
        out = []
        for delta in (1, 2, 4):
            for T_h in (2.0, 6.0, 13.65, 24.0, 72.0, 168.0):
                T = T_h * 3600.0
                for N in (8, 32, 64, 128, 365):
                    L = min(YEAR, T * N)
                    out.append({"T": T, "L": L, "delta": delta, "J": 0, "P": 2})
        return out[:max(n, 24)]

    def evaluate(self, spec, budget, box, data_layout, table, objective="b_incl", alpha=0.01, p_det=0.9, max_ram_bytes=None, rank_only=False):
        B = _shapes.box_bandwidth(box)
        fd = _shapes.box_fd_span(box)
        fdd = _shapes.box_fdd_span(box)
        win = _shapes.data_window_span(data_layout)
        T = max(60.0, float(spec["T"]))
        L = min(win, max(T, float(spec["L"])))
        N = max(1, int(round(L / T)))
        L = N * T
        delta = max(1, int(spec.get("delta", 1)))
        J = int(spec.get("J", 0))
        P = int(spec.get("P", 2))
        wander_q = float(spec.get("wander_q", 0.0))

        nf = B * T * P
        W = 2.0 * delta / (P * T * T)
        n_fd = max(1.0, fd / W)
        n_fdd = max(1.0, fdd * L / W)
        nb = n_fd * n_fdd
        ncol = max(1.0, fd * T * T / 2.7)

        # Cost from price table
        n_fft = _prices.nearest_fft_size(max(64, int(round(nf))))
        c_fft_rate = _prices.fft_rate(table, n_fft, key="b") or 8.0
        c_mp_rate = float(table["units"].get("maxplus_cell", {}).get("b", 4.4))
        c_fft = N * ncol * c_fft_rate * n_fft * math.log2(max(2, n_fft))
        c_dp = N * nf * nb * c_mp_rate * (1.0 + 0.07 * J)
        c_ex = c_fft + c_dp

        pdoc = self.to_plan({"T": T, "L": L, "delta": delta, "J": J, "P": P}, box, data_layout, alpha, table["name"], objective, budget, rank_only=rank_only)
        ram = _shapes.fit_tile_to_ram(pdoc, max_ram_bytes, rank_only=rank_only)
        c_obj, c_incl, c_excl, wall_s = _objective_cost(c_ex, L, pdoc, box, table, objective)
        ram_ok = (max_ram_bytes is None) or (ram <= max_ram_bytes)
        feas = (c_obj <= budget * (1.0 + 1e-9)) and ram_ok

        # Retained power lower bound: P-oversampled bin straddling sinc^2(1/(2P)) * intra-segment chirp
        # retention (1 - pi^2/180 * (delta/P)^2) * optional Brownian wander kappa(T) = exp(-pi^2 q T^3 / 15).
        kappa = math.exp(-math.pi ** 2 * wander_q * (T ** 3) / 15.0) if wander_q > 0 else 1.0
        sinc_half = math.sin(math.pi / (2.0 * P)) / (math.pi / (2.0 * P))
        chirp_keep = max(0.1, 1.0 - (math.pi ** 2 / 180.0) * ((float(delta) / float(P)) ** 2))
        r_keep = (sinc_half ** 2) * chirp_keep * kappa
        log_tracks = (N - 1) * math.log(2 * delta + 1)
        if J > 0:
            j_cells = max(4, int(round(1e-5 * T * P)))
            log_tracks += math.log(max(1, N - 1) * j_cells)
        logM = math.log(max(1.0, nf * nb)) + log_tracks
        lam, x_thr = _lam_req_delta(N, logM, alpha=alpha, p_det=p_det)
        # Sync threshold into plan
        pdoc["stages"][0]["select"]["x"] = round(x_thr, 6)
        D = math.sqrt(max(0.0, _K_SNR * L * r_keep / max(1e-9, lam)))
        score = D if feas else -math.log10(max(1.0001, c_obj / max(1e-30, budget)))
        return {
            "D": score, "D_raw": D, "D_cal": D, "cost": c_obj, "cost_incl": c_incl, "cost_excl": c_excl,
            "wall_s": wall_s, "T_read": L, "T0": T, "TK": T, "L0": L, "feas": feas,
            "ram_bytes": ram, "ram_ok": ram_ok,
            "label": f"MAXPLUS delta={delta} J={J} T={T/3600:.2f}h N={N}",
            "spec": {"T": T, "L": L, "delta": delta, "J": J, "P": P, "wander_q": wander_q}, "plan": pdoc,
            "_rank_only": bool(rank_only),
        }

    def mutate(self, spec, rng):
        s = copy.deepcopy(spec)
        which = rng.choice(["T", "L", "delta"])
        if which == "T":
            s["T"] = max(600.0, min(YEAR / 2.0, s["T"] * math.exp(rng.uniform(-0.5, 0.5))))
        elif which == "L":
            s["L"] = max(s["T"], min(YEAR, s["L"] * math.exp(rng.uniform(-0.5, 0.5))))
        else:
            s["delta"] = rng.choice([1, 2, 3, 4])
        return s

    def snap(self, spec, T_read=None, T0=None, T_K=None, delta=None):
        s = copy.deepcopy(spec)
        if T_read is not None:
            s["L"] = float(T_read)
        if T0 is not None:
            s["T"] = float(T0)
        if delta is not None and int(delta) >= 1:
            s["delta"] = int(delta)
        return s

    def to_plan(self, spec, box, data_layout, alpha, price_set, objective, budget, rank_only=False):
        T = float(spec["T"])
        L = max(T, float(spec["L"]))
        return _shapes.build_plan_from_ladder(
            "delta_tracked", [(T, L)], L, box=box, data_layout=data_layout,
            alpha=alpha, price_set=price_set, objective=objective, budget=budget,
            delta=max(1, int(spec.get("delta", 1))), jump_J=int(spec.get("J", 0)), P_spec=int(spec.get("P", 2)),
            meta={"family": "MAXPLUS_TRACK", "delta": int(spec.get("delta", 1)), "J": int(spec.get("J", 0))},
            rank_only=rank_only,
        )

    def certify(self, spec, plan_doc, box, data_layout, table, objective="b_incl", alpha=0.01, p_det=0.9):
        mcert = try_model_certify(plan_doc, data_layout, alpha, p_det, table["name"], price_table=table)
        if mcert is not None:
            return float(mcert["power"]["D_P"]), _cert_objective_cost(mcert, plan_doc, table, objective), mcert
        # Build a rigorous model block (arb delta-track union bound + 400-pt cos_iota PowerCertifier)
        from . import twins as _tw, twins_bank as _tb
        st = plan_doc["stages"][0]
        sp = {s["id"]: s for s in plan_doc["spectra"]}[st["spectra"]]
        N = int(st["N"])
        T = float(st["T"])
        L = float(st["L"])
        P = int(sp["P"])
        wnd = st.get("wander") or {}
        dm, dp = [int(v) for v in (wnd.get("delta") or [1, 1])]
        d_eff = max(1, dm, dp)
        J = int(wnd.get("J", 0))
        Jc = int(wnd.get("J_cells", 0)) if J > 0 else 0
        # Exact bank template count from twins_bank (matches C vn_bank_count across all tiles)
        try:
            tiles = _tb.plan_tiles(plan_doc)
            geom = _tb.plan_bank_geom(plan_doc, 0)
            bctx = {"plan": plan_doc, "layout": data_layout, "stage": st, "box": plan_doc["box"],
                    "seed": plan_doc["rng"]["seed"], "tiles": tiles, "geom": geom}
            K_mp = float(_tw.twin_for("fftgrid")(st["bank"], bctx).counts()["templates"])
        except Exception:
            B = _shapes.box_bandwidth(box)
            n_fd = int((sp.get("cols") or {}).get("fd", 1))
            n_fdd = int((sp.get("cols") or {}).get("fdd", 1))
            K_mp = max(1.0, (math.ceil(B * T * P) + 16.0) * n_fd * n_fdd * 1.02)
        K_mp = max(1.0, K_mp)
        x_cert = _cert.maxplus_final_threshold(K_mp, N, 4 * N, dm, dp, alpha, J=J, Jc=Jc)
        st["select"]["x"] = float(x_cert)
        st["select"]["alpha"] = float(alpha)

        wander_q = float((spec or {}).get("wander_q", 0.0))
        kappa = math.exp(-math.pi ** 2 * wander_q * (T ** 3) / 15.0) if wander_q > 0 else 1.0
        sinc_half = math.sin(math.pi / (2.0 * P)) / (math.pi / (2.0 * P))
        chirp_keep = max(0.1, 1.0 - (math.pi ** 2 / 180.0) * ((float(d_eff) / float(P)) ** 2))
        r_keep = (sinc_half ** 2) * chirp_keep * kappa

        tbl_units = (table or {}).get("units", {})
        u_eval = {"maxplus_cell": float((1 + J) * max(N - 1, 0))} if "maxplus_cell" in tbl_units else {}
        B = _shapes.box_bandwidth(box)
        u_fix = {"pass_sample": float(2.0 * B * L)} if "pass_sample" in tbl_units else {}
        plan_doc.setdefault("meta", {})["model"] = {
            "stages": [{
                "K": K_mp,
                "law": {"kind": "point", "r": r_keep,
                        "lemma": f"UNIFY2.maxplus_delta{d_eff} (P={P} FFT grid + delta-track capture)"},
                "units_eval": u_eval,
            }],
            "fixed": {"units": u_fix},
        }
        mcert = try_model_certify(plan_doc, data_layout, alpha, p_det, table["name"], price_table=table)
        if mcert is not None:
            return float(mcert["power"]["D_P"]), _cert_objective_cost(mcert, plan_doc, table, objective), mcert
        raise RuntimeError("DeltaTrackedAdapter: certification failed")


# ---------------------------------------------------------------------------
# Adapter factory
# ---------------------------------------------------------------------------

_ADAPTER_SINGLETONS = {}


def get_adapter(shape):
    sh = _shapes.canonical_shape(shape)
    if sh in _ADAPTER_SINGLETONS:
        return _ADAPTER_SINGLETONS[sh]
    if sh == "delta_tracked":
        ad = DeltaTrackedAdapter()
    else:
        ad = AtlasShapeAdapter(sh)
    _ADAPTER_SINGLETONS[sh] = ad
    return ad


def mark_antenna_f(pdoc):
    """Switch every sc_a power provider of the plan to antenna 'f' (4-dof F-statistic channels)."""
    for sp in pdoc.get("spectra", []):
        if sp.get("kind") == "sc_a" and sp.get("emit", "power") == "power":
            sp["antenna"] = "f"
    pdoc.setdefault("meta", {})["antenna_f"] = 1
    return pdoc


def _antenna_f_marked(pdoc):
    sps = [sp for sp in pdoc.get("spectra", []) if sp.get("kind") == "sc_a" and sp.get("emit", "power") == "power"]
    return bool(sps) and all(sp.get("antenna") == "f" for sp in sps)
