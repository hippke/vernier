# SPDX-License-Identifier: GPL-3.0-or-later
"""Family adapters (atlas-backed shapes + delta-tracked) and certification bridge.

Translates winning designs to vernier-plan/1 and certifies them through vernier.cert.certify.
"""
import copy
import datetime
import hashlib
import json
import math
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
    return (table.get("name"), table.get("host"), k_sig, u_sig)


def time_price_atlas(atlas, box, data_layout, table, objective="core_s", max_ram_bytes=None):
    """Compute and cache actual objective wall-clock cost (`core_s` / `wall_8t`) for atlas rows under `table`.

    Solves P5: seeds and shape selection use measured wall-clock time directly instead of scalar b-equivalents.
    When `max_ram_bytes` is set, prices each row AFTER `fit_tile_to_ram` (exact Doppler-halo + `dfd` tiling)
    and excludes rows that cannot fit under the RAM cap, guaranteeing monotone RAM-capped frontiers.
    Returns `{row_id: (cost_obj, D_scaled, shape)}` covering all certified + representative parameterised rows.
    """
    if not is_wall_objective(objective) or not (_prices.table_has_kernels(table) or _prices.table_has_ns(table)):
        return None
    bx_key = (
        round(float(box["f"][0]), 4), round(float(box["f"][1]), 4),
        round(_shapes.box_volume_ratio(box), 8),
        round(_shapes.data_window_span(data_layout), 1),
    )
    ram_key = int(max_ram_bytes) if max_ram_bytes is not None else None
    ckey = (id(atlas), len(atlas), bx_key, _table_cache_sig(table), objective, ram_key)
    cached = _ATLAS_TIME_CACHE.get(ckey)
    if cached is not None:
        return cached

    chosen = []
    uncert_by_shape = {}
    for r in atlas:
        if r.get("C_incl", 0.0) <= 0:
            continue
        if r.get("certified"):
            chosen.append(r)
        elif r.get("params") is not None:
            uncert_by_shape.setdefault(r.get("shape"), []).append(r)

    for sh, rows in uncert_by_shape.items():
        rows.sort(key=lambda x: (float(x["C_incl"]), -float(x["D"])))
        if len(rows) <= 60:
            chosen.extend(rows)
        else:
            step = len(rows) / 60.0
            idxs = {int(round(i * step)) for i in range(60)} | {0, len(rows) - 1}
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
    """Certificate tag of the retained-power law in force (absent for the pre-COS2 linear law: such certificates
    stay byte-identical to the old certifier's)."""
    from . import retained as _ret
    law = _ret.current()
    return {} if law == _ret.LINEAR else {"retained_power_law": law}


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
    # Gap-aware stage law: selected when the data layout carries per-detector SFT start
    # times (gap_law.is_gap_layout); the uniform-duty law (paper's idealised model) stays the default.  The family's
    # depth is scaled by gap_law.depth_scale (coverage in lambda_k, dof deficit, mismatch amplification); closed-form
    # plans also re-evaluate their own ladder under the gap law (C-1).  APPROXIMATE-class certificate change.
    from . import gap_law as _gl
    gap = _gl.is_gap_layout(data_layout)
    data_aware = gap and any(st.get("select", {}).get("adapt_dof") for st in stages)
    if data_aware:
        # Data-aware plan (adapt_dof thresholds, min_valid_frac masks): the law on the executor's own
        # band-series geometry of the layout (gapseg.executor_geometry -> data_layout["exec_geom"]); required, since
        # the provider grid and validity mask depend on the data extent and the timing tables.
        from . import gapseg as _gs
        if not isinstance(data_layout.get("exec_geom"), dict):
            raise ValueError("a data-aware plan needs data_layout['exec_geom'] (gapseg.executor_geometry)")
        gs = _gs.depth_scale(plan_doc, data_layout)
        D_unif = float(D_cert)
        D_cert = float(D_cert) * gs["factor"]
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
        meta = dict(meta or {})
        meta["gap_law"] = {"D_uniform": D_unif, "factor": gs["factor"], "factor_uncapped": gs["factor_uncapped"],
                           "layout_sha256": _gl.layout_sha256(data_layout), "class": "APPROXIMATE (certificate)",
                           "stages": [{k: (round(v, 6) if isinstance(v, float) else v) for k, v in t.items()
                                       if k in ("k", "kappa", "dof_full", "dof_miss", "amp", "n_seg_empty")}
                                      for t in gs["stages"]],
                           "D_surrogate": [gs["D_surrogate_uniform"], gs["D_surrogate_gap"]],
                           "rule": gs["rule"]}
    c1 = _plan_law.c1_c2_depth(plan_doc, float(D_cert), params=design_params, p_det=p_det,
                               layout=data_layout if gap else None)
    if c1["applied"]:
        meta = dict(meta or {})
        meta["c1c2"] = {"D_row": c1["D_row"], "D_plan": c1["D_plan"], "reduced": bool(c1["reduced"]),
                        "rule": "plan ladder + executed fine-column spacing"
                                + (" under the gap-aware law" if gap else "")}
        D_cert = c1["D_cert"]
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

    bank_arr = q14_bank or [_fmt_dec(max(1.0, ps["evaluated"])) for ps in est["per_stage"]]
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
        win = _shapes.data_window_span(data_layout)
        Tr_ref = float(r["T_read"])
        Tr = min(Tr_ref, win)
        span_ratio = Tr / max(1.0, Tr_ref)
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
                    _shapes.conform_dechirp_cell(pdoc, yc=_shapes.design_yc_from_params(pdoc, r.get("params")))
                    _shapes.conform_plan(pdoc, alpha=alpha, final_share=True)
                    pdoc["meta"]["planfix_conformed"] = 1
                    pdoc["meta"]["planfix_geom_conformed"] = 1
                    r["plan"] = pdoc
            pdoc = pdoc if read_only else copy.deepcopy(pdoc)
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

        # Fallback (custom boxes / shortened spans): reconstruct from atlas ladder using unified UNIFY label parser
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
        return pdoc, Tr, float(pdoc["stages"][0]["T"]), float(pdoc["stages"][-1]["T"]), float(pdoc["stages"][0]["L"])

    def _scale_row(self, r, box, data_layout, table, objective, max_ram_bytes=None, read_only=False, price_only=False):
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
            r, box, data_layout, table["name"], objective, max(1.0, c_ex * 1.1),
            validate=False, read_only=(read_only and max_ram_bytes is None), price_only=price_only,
        )
        if max_ram_bytes is not None:
            _shapes.fit_tile_to_ram(pdoc, max_ram_bytes, rank_only=bool(read_only or price_only))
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
                read_only=(rank_only and max_ram_bytes is None), price_only=rank_only,
            )
        except ValueError:
            return None
        ram = _shapes.estimate_ram_bytes(pdoc)
        ram_ok = (max_ram_bytes is None) or (ram <= max_ram_bytes)
        # Reject truncated label-only coherent_prefix atlas rows whose translated b_incl is < 0.45 * C_incl
        # (e.g., UNIFY map.json labels truncated at 140 chars missing trailing stages/thresholds), so they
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
            "_rank_only": bool(rank_only),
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
        cert_doc = _build_certificate(
            plan_doc, data_layout, ev["D_raw"], ev["cost_excl"], ev["cost_incl"], table,
            alpha=alpha, p_det=p_det,
            engine="arb (certified atlas row)" if ev["certified_atlas"] else "mpmath 50-digit (scaled atlas)",
            prec_bits=128 if ev["certified_atlas"] else 166,
            capture_lemma=f"atlas:{spec['atlas_row']['family']}",
            meta={"atlas_id": spec["atlas_row"]["id"], "source": spec["atlas_row"]["source"]},
            design_params=spec["atlas_row"].get("params"),
        )
        return float(cert_doc["power"]["D_P"]), ev["cost"], cert_doc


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
            # COS2: and only rows certified under the retained-power law in force (row recert.law, absent = linear/1)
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
