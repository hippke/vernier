# SPDX-License-Identifier: GPL-3.0-or-later
"""Planner: multi-stage search optimiser for Vernier.

plan(box, data_layout, budget) -> (plan dict, certificate dict, plan report dict). Ladder shapes x knobs
(T_read, T_0, T_K, delta), simulated annealing warm-started from the certified atlas,
top designs certified by vernier.cert.certify; objectives b_incl (paper convention) or wall_s (calibrated host).
"""
import argparse
import concurrent.futures
import copy
import json
import logging
import functools
import inspect
import math
import time
from collections.abc import Mapping, Sequence

from . import price_rows as _PR_s0k
from . import cert as _cert
from . import depth_model as _depth
from . import plan as _plan
from . import planner_adapters as _adapters
from . import planner_atlas as _atlas
from . import planner_sa as _sa
from . import planner_shapes as _shapes
from . import prices as _prices
from . import twins_bank as _tb

_LOG = logging.getLogger(__name__)
SHAPES = _shapes.SHAPES
KNOWN_DETECTORS = frozenset({"H1", "L1", "V1", "K1", "G1", "I1"})


def _is_real_number(val):
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(float(val))


def _resolve_shape_strict(name):
    """Resolve a user-supplied shape name or known alias; reject unknown strings with ValueError."""
    if not isinstance(name, str) or not name.strip():
        raise ValueError(f"shape name must be a non-empty string, got {name!r}")
    s = name.strip()
    sl = s.lower()
    if sl in SHAPES:
        return sl
    if "azf" in sl or s in ("G-ib", "R3ps") or sl == "n1":
        return "azf_zoom"
    if "mtf" in sl or sl.startswith("n3"):
        return "mtf"
    if "sc-bcc" in sl or "sc_bcc" in sl or sl.startswith("n4"):
        return "sc_bcc"
    if "ss-chain" in sl or "stackslide" in sl or sl in ("ss", "s2", "s3", "s4"):
        return "ss_chain"
    if sl == "h" or sl.startswith("h:"):
        return "h"
    if sl in ("c", "b") or sl.startswith("c:") or sl.startswith("b:") or "coherent_prefix" in sl:
        return "coherent_prefix"
    if any(k in sl for k in ("shv", "viterbi", "wander", "delta", "maxplus")):
        return "delta_tracked"
    if any(k in sl for k in ("fdmt", "subcoh", "n2")):
        return "fdmt_subcoh_zoom"
    raise ValueError(f"unknown ladder shape {name!r}; expected one of {SHAPES}")


def _validate_plan_inputs(box, data_layout, budget, alpha, p_det, time_limit_s, shapes):
    """Validate planner.plan() inputs and raise ValueError with clear messages on bad values."""
    if not _is_real_number(budget) or float(budget) <= 0.0:
        raise ValueError(f"budget must be a positive finite number, got {budget!r}")
    if not _is_real_number(alpha) or not (0.0 < float(alpha) < 1.0):
        raise ValueError(f"alpha must be strictly in (0, 1), got {alpha!r}")
    if not _is_real_number(p_det) or not (0.0 < float(p_det) < 1.0):
        raise ValueError(f"p_det must be strictly in (0, 1), got {p_det!r}")
    if not _is_real_number(time_limit_s) or float(time_limit_s) <= 0.0:
        raise ValueError(f"time_limit_s must be a positive finite number, got {time_limit_s!r}")

    if not isinstance(box, Mapping):
        raise ValueError(f"box must be a mapping, got {type(box).__name__}")
    for req in ("f", "sky", "fd", "fdd"):
        if req not in box:
            raise ValueError(f"box is missing required key {req!r}")
    f_band = box["f"]
    if not isinstance(f_band, Sequence) or isinstance(f_band, (str, bytes)) or len(f_band) != 2:
        raise ValueError(f"box['f'] must be a 2-element [f_lo, f_hi] sequence, got {f_band!r}")
    f_lo, f_hi = f_band[0], f_band[1]
    if not (_is_real_number(f_lo) and _is_real_number(f_hi)) or not (0.0 < float(f_lo) < float(f_hi)):
        raise ValueError(f"box['f'] must satisfy 0 < f_lo < f_hi with finite numbers, got {f_band!r}")

    sky = box["sky"]
    if not isinstance(sky, Mapping) or "ra" not in sky or "dec" not in sky:
        raise ValueError(f"box['sky'] must be a mapping with 'ra' and 'dec', got {sky!r}")
    ra, dec = sky["ra"], sky["dec"]
    if not (_is_real_number(ra) and _is_real_number(dec)):
        raise ValueError(f"box['sky'] ra/dec must be finite numbers, got {sky!r}")
    if abs(float(dec)) > 0.5 * math.pi + 1e-12:
        raise ValueError(f"box['sky']['dec'] must be in [-pi/2, pi/2] radians, got {dec!r}")
    if "ref_time_gps" in box and box["ref_time_gps"] is not None:
        if not _is_real_number(box["ref_time_gps"]):
            raise ValueError(f"box['ref_time_gps'] must be finite, got {box['ref_time_gps']!r}")

    for key in ("fd", "fdd"):
        spec = box[key]
        if not isinstance(spec, Mapping) or "rule" not in spec:
            raise ValueError(f"box[{key!r}] must be a mapping with a 'rule' key, got {spec!r}")
        rule = spec["rule"]
        if rule == "age":
            tau_s = spec.get("tau_s")
            if not _is_real_number(tau_s) or float(tau_s) <= 0.0:
                raise ValueError(f"box[{key!r}]['tau_s'] must be positive and finite, got {tau_s!r}")
            if key == "fdd" and "k_hi" in spec:
                if not _is_real_number(spec["k_hi"]) or float(spec["k_hi"]) < 0.0:
                    raise ValueError(f"box['fdd']['k_hi'] must be non-negative and finite, got {spec['k_hi']!r}")
        elif rule == "range":
            lo, hi = spec.get("lo"), spec.get("hi")
            if not (_is_real_number(lo) and _is_real_number(hi)) or float(lo) > float(hi):
                raise ValueError(f"box[{key!r}] range must satisfy finite lo <= hi, got {spec!r}")
        elif key == "fdd" and rule == "braking":
            for kk in ("k_hi", "tau_s", "age_tau_s"):   # optional age cap (tau_s); age-consistent cap (age_tau_s)
                if kk in spec and (not _is_real_number(spec[kk]) or not float(spec[kk]) > 0.0):
                    raise ValueError(f"box['fdd'][{kk!r}] must be positive and finite, got {spec[kk]!r}")
            if "tau_s" in spec and "k_hi" not in spec:
                raise ValueError("box['fdd']: a braking rule's tau_s needs k_hi (the age cap)")
        else:
            raise ValueError(f"box[{key!r}] has unknown rule {rule!r}")

    if not isinstance(data_layout, Mapping):
        raise ValueError(f"data_layout must be a mapping, got {type(data_layout).__name__}")
    dets = data_layout.get("detectors")
    if not isinstance(dets, Sequence) or isinstance(dets, (str, bytes)) or len(dets) == 0:
        raise ValueError(f"data_layout['detectors'] must be a non-empty sequence of detector codes, got {dets!r}")
    for d in dets:
        if not isinstance(d, str) or d not in KNOWN_DETECTORS:
            raise ValueError(f"unknown detector {d!r} in data_layout['detectors']; expected one of {sorted(KNOWN_DETECTORS)}")
    if "window_gps" not in data_layout:
        raise ValueError("data_layout is missing required key 'window_gps'")
    win = data_layout["window_gps"]
    if not isinstance(win, Sequence) or isinstance(win, (str, bytes)) or len(win) != 2:
        raise ValueError(f"data_layout['window_gps'] must be a 2-element [t0, t1] sequence, got {win!r}")
    if not (_is_real_number(win[0]) and _is_real_number(win[1])) or float(win[1]) <= float(win[0]):
        raise ValueError(f"data_layout['window_gps'] must satisfy finite t0 < t1, got {win!r}")
    win_span = float(win[1]) - float(win[0])
    if "T_read" in data_layout and data_layout["T_read"] is not None:
        t_read = data_layout["T_read"]
        if not _is_real_number(t_read) or float(t_read) <= 0.0:
            raise ValueError(f"data_layout['T_read'] must be positive and finite, got {t_read!r}")
        if float(t_read) > win_span * (1.0 + 1e-6):
            raise ValueError(
                f"data_layout['T_read'] ({float(t_read):.3g} s) exceeds window_gps span ({win_span:.3g} s)"
            )
    if "T_sft" in data_layout and data_layout["T_sft"] is not None:
        t_sft = data_layout["T_sft"]
        if not _is_real_number(t_sft) or float(t_sft) <= 0.0:
            raise ValueError(f"data_layout['T_sft'] must be positive and finite, got {t_sft!r}")
    if "noise" in data_layout and data_layout["noise"] is not None:
        if data_layout["noise"] not in ("known", "running_median"):
            raise ValueError(f"data_layout['noise'] must be 'known' or 'running_median', got {data_layout['noise']!r}")

    if shapes != "auto":
        sel = [shapes] if isinstance(shapes, str) else list(shapes)
        if not sel:
            raise ValueError("shapes must be 'auto' or a non-empty sequence of shape names")
        for s in sel:
            _resolve_shape_strict(s)


def _select_shapes(shapes_arg, budget, box, objective, knobs, table=None, time_costs=None):
    """Choose active ladder shapes for the target budget and knobs."""
    if shapes_arg != "auto":
        if isinstance(shapes_arg, str):
            sel = [shapes_arg]
        else:
            sel = list(shapes_arg)
        out = []
        for s in sel:
            cs = _resolve_shape_strict(s)
            if cs not in out:
                out.append(cs)
        return out

    if knobs and (knobs.get("delta", 0) > 0 or knobs.get("J", 0) > 0 or knobs.get("wander_q", 0) > 0):
        return ["delta_tracked"]

    # P5: under wall-clock objectives with measured prices, route shapes directly by time-priced atlas!
    # also on degenerate boxes (time_price_atlas prices the rows there for every objective)
    if time_costs and (_adapters.is_wall_objective(objective) or _shapes.box_is_degenerate(box)):
        bud = float(budget)
        best_feas = {}   # shape -> best D among feasible rows
        nearest_sh = {}  # shape -> smallest |log(cost / bud)|
        for _, (c_s, d_val, sh) in time_costs.items():
            if sh == "delta_tracked":
                continue
            dist = abs(math.log(max(1e-12, c_s) / max(1e-12, bud)))
            if sh not in nearest_sh or dist < nearest_sh[sh]:
                nearest_sh[sh] = dist
            if c_s <= bud * (1.0 + 1e-9):
                if sh not in best_feas or d_val > best_feas[sh]:
                    best_feas[sh] = d_val
        picked = []
        if best_feas:
            top_d = max(best_feas.values())
            # Keep every shape within 50% of the best feasible depth (ranked highest D first)
            for sh, dv in sorted(best_feas.items(), key=lambda kv: -kv[1]):
                if dv >= top_d * 0.50 or len(picked) < 3:
                    picked.append(sh)
        # Also include up to 2 shapes closest in log-time (so SA can mutate near-budget designs into feasibility)
        for sh, dist in sorted(nearest_sh.items(), key=lambda kv: kv[1]):
            if sh not in picked and (dist <= math.log(10.0) or not picked):
                picked.append(sh)
            if len(picked) >= 5:
                break
        if picked:
            return picked

    eff_b = _adapters.budget_to_eff_b(budget, box, table, objective)
    out = _shapes_for_eff_b(eff_b)
    if box.get("rect_at_fmax") == "per_tile":
        # the per-tile box maps the budget to ~3x the rectangle's effective budget; keep the shapes of the
        # rectangle's regime too (the regime boundaries are rectangle costs)
        rect_b = _adapters.budget_to_eff_b(budget, dict(box, rect_at_fmax=True), table, objective)
        out = out + [s for s in _shapes_for_eff_b(rect_b) if s not in out]
    return out


def _shapes_for_eff_b(eff_b):
    if eff_b <= 8.0e10:
        return ["azf_zoom", "fdmt_subcoh_zoom", "ss_chain"]
    if eff_b <= 3.0e11:
        return ["azf_zoom", "fdmt_subcoh_zoom", "ss_chain"]
    if eff_b <= 2.0e14:
        return ["fdmt_subcoh_zoom", "ss_chain"] + (["mtf"] if eff_b >= 1.0e14 else [])
    if eff_b <= 3.0e18:
        return ["mtf", "h"] + (["sc_bcc"] if eff_b >= 3.0e17 else [])
    return ["sc_bcc", "coherent_prefix", "h"]


def _search_shape_worker(args):
    """Phase-1 worker: run SA for one shape and return top feasible candidates."""
    (shape, atlas_path, budget, box, data_layout, table, objective, alpha, p_det, knobs,
     max_ram_bytes, steps, seed, top_k, time_limit_s, time_costs) = args
    atlas = _atlas.load_atlas(atlas_path, antenna_ab=bool((knobs or {}).get("antenna_ab")), antenna_f=(knobs or {}).get("antenna_f"),
                              keep_mask=_adapters.keep_knob(knobs) is not None)
    cands = _sa.search_shape(
        shape, atlas, budget, box, data_layout, table,
        objective=objective, alpha=alpha, p_det=p_det, knobs=knobs,
        max_ram_bytes=max_ram_bytes, steps=steps, seed=seed, top_k=top_k, time_limit_s=time_limit_s,
        time_costs=time_costs,
    )
    return [(shape, ev) for ev, _ in cands]


def _certify_candidate(shape, ev, budget, box, data_layout, table, objective, alpha, p_det, max_ram_bytes):
    """Phase-2: certify one candidate via its adapter (or vernier.cert.certify)."""
    ad_obj = _adapters.get_adapter(shape)
    if ev.get("_rank_only"):
        # Promote rank-only candidate to full proven conformance (arb x_fin bisection + caps) before certification
        ev_full = ad_obj.evaluate(
            ev["spec"], budget, box, data_layout, table,
            objective=objective, alpha=alpha, p_det=p_det, max_ram_bytes=max_ram_bytes,
            rank_only=False,
        )
        if not ev_full or not ev_full["feas"]:
            return None
        if ((ev_full.get("plan") or {}).get("meta") or {}).get("planfix", {}).get("uncertified"):
            return None
        ev = ev_full
    plan_doc = ev["plan"]
    _plan.validate(plan_doc)
    D_cert, cost_cert, cert_doc = ad_obj.certify(
        ev["spec"], plan_doc, box, data_layout, table,
        objective=objective, alpha=alpha, p_det=p_det,
    )
    ram = _shapes.estimate_ram_bytes(plan_doc)
    # The executor must run the bank the certificate prices (stage-0 (fd, fdd) rows >= RESOLUTION_MIN x twin)
    res0 = _shapes.stage0_resolution(plan_doc)
    if res0 is not None and res0 < _shapes.RESOLUTION_MIN:
        return None
    # ... and must be able to run it: children banks inside the int32 reach of vn_bank_tile (bank.c region_cbox)
    if not _tb.children_reach_ok(plan_doc):
        return None
    if cost_cert <= float(budget) * (1.0 + 1e-9) and (max_ram_bytes is None or ram <= max_ram_bytes):
        return {
            "shape": shape,
            "D_cert": float(D_cert),
            "D_search_cal": float(ev["D_cal"]),
            "cost_cert": float(cost_cert),
            "ram_bytes": int(ram),
            "T_read": float(ev["T_read"]),
            "T_0": float(ev["T0"]),
            "T_K": float(ev["TK"]),
            "label": ev.get("label", shape),
            "ev": ev,
            "plan": plan_doc,
            "cert": cert_doc,
        }
    return None


KEEP_MAX_SEEDS = 6


def _keep_candidates(atlas_ad, pool, feas_cands, keep_vars, budget, box, data_layout, table, objective, alpha, p_det,
                     max_ram_bytes, knobs):
    """Knob keep_mask: keep-mask variants of the shape's deepest rows that are feasible or at most 30 % over
    budget (the mask lowers the cost at the same certified depth, f = 1, antenna_keep.certify_keep). Returns the
    candidate list with (D_raw, idx, seed, cost) entries for the base rows and the feasible variants."""
    best_feas = max((c[0] for c in feas_cands), default=0.0)
    cost_of = {idx: cost for _, cost, idx, _, _ in pool}
    out = [(d, i, s, cost_of.get(i, 0.0)) for d, i, s in feas_cands]
    pool = sorted(pool, key=lambda t: (-t[0], t[2]))
    tried = 0
    for D_raw, cost, idx, s, ev in pool:
        if tried >= KEEP_MAX_SEEDS:
            break
        if D_raw < best_feas or cost > float(budget) * 1.3:
            continue
        if not _adapters.keep_eligible(ev["plan"]):
            continue
        tried += 1
        for j, kv in enumerate(keep_vars):
            s2 = dict(s, keep=dict(kv))
            try:
                ev2 = atlas_ad.evaluate(s2, budget, box, data_layout, table, objective=objective, alpha=alpha,
                                        p_det=p_det, max_ram_bytes=max_ram_bytes, rank_only=True)
            except Exception:  # noqa: BLE001  (a variant that cannot be built is simply not offered)
                continue
            if ev2 and ev2["feas"] and not (knobs and _sa._knob_penalty(ev2, knobs) > 0):
                out.append((ev2["D_raw"], idx + (j + 1) / (len(keep_vars) + 1.0), s2, ev2["cost"]))
    return out


def _rebalance_enabled(knobs, objective, table):
    """knobs["rebalance"] (default True): re-balance SC-BCC winners under wall-clock objectives (core_s, wall_8t),
    priced with the table's production rows when it carries them, else the newest shipped rows
    (price_rows.default_rows). Never under operation-count objectives (b_incl / b_excl plans are unchanged)."""
    if not _adapters.is_wall_objective(objective):
        return False
    if isinstance(table, dict) and table.get("gpu_device") and "rebalance" not in (knobs or {}):
        return False    # device planning: the re-balance balances CPU rows; device planning keeps the atlas thresholds unless asked
    return bool((knobs or {}).get("rebalance", True))


def _joint_tg_enabled(knobs, objective):
    """knobs["joint_tg"] (default False, opt-in): joint intermediate (T_k/G_k + q_k) ladder re-optimisation."""
    if not _adapters.is_wall_objective(objective):
        return False
    return bool((knobs or {}).get("joint_tg", False))


# ---------------------------------------------------------------------------
# Device-aware planning with measured GPU prices
# ---------------------------------------------------------------------------
# knobs["gpu_device"] = "a100" | "l4" | "rtx5060" (gpu_price model keys / aliases): the wall objective becomes the
# predicted whole-search GPU wall time on that device (prices.with_gpu_device; budget in device seconds). Every
# pricing path (atlas time prices and seeds, the conform path incl. the prebuilt atlas-template fast path, certify
# costs, SA) sees device seconds because they all price through prices.plan_wall_cost, and each price is taken at the
# plan's cheapest tiling that fits the device VRAM. The winner is re-tiled to that tiling (_gpu_device_tiling);
# certificates are unchanged (planning only). Off by default (no knob: bit-identical plans).
GPU_BASE_TABLE = "local-epyc4565p-s3"   # kernels table the device model's features are priced with


def gpu_device_knob(knobs):
    v = (knobs or {}).get("gpu_device")
    return None if v in (None, False, "", "cpu") else str(v)


def gpu_device_table(table, knobs, objective, device):
    """The device price table for knobs['gpu_device'] (a kernels base table is substituted for scalar tables)."""
    if not _adapters.is_wall_objective(objective):
        raise ValueError(f"knobs['gpu_device'] needs a wall-clock objective (core_s / wall_8t), got {objective!r}")
    if not _prices.table_has_kernels(table):
        table = _price_rows_table(_prices.resolve_table(GPU_BASE_TABLE), knobs, objective)
    return _prices.with_gpu_device(table, device)


GPU_RETILE_D_TOL = 0.995   # a re-tiled winner whose re-certified depth falls below this x D_cert keeps its tiling


def _gpu_device_tiling(plan_doc, cert_doc, device, recertify=None):
    """Re-tile the winner to its cheapest device tiling (gpu_price.plan_gpu_cost). fit_tile_to_ram only narrows tiles
    and keeps thresholds and the certified depth (EXACT, as _optimize_wall_tile_width); rectangle boxes keep the
    certificate with the plan hash and per-tile survivor bounds re-stamped when the fit leaves every stage unchanged;
    when it re-conforms a stage (raise-only final threshold, caps) the plan is re-certified with `recertify(plan)` ->
    (D, cert) and kept only if D >= GPU_RETILE_D_TOL x the certified depth. Per-tile boxes keep their certified tiling
    (their tile width changes the searched templates) and only report the device prediction."""
    from . import gpu_price as _gp
    g = _gp.plan_gpu_cost(plan_doc, device, keep_plan=False)
    info = {k: g.get(k) for k in ("device", "gpu_s", "mode", "n_tiles", "tile_s", "host_share", "cpu_core_s", "tilings")}
    info["applied"] = False
    if g.get("mode") in (None, "raw"):
        info["applied"] = g.get("mode") == "raw"
        return plan_doc, cert_doc, info
    if (plan_doc.get("box") or {}).get("rect_at_fmax") == "per_tile":
        info["note"] = "per-tile box: certified tiling kept"
        return plan_doc, cert_doc, info
    try:
        new_p = _gp.apply_tiling(plan_doc, g["mode"], device)
        _plan.validate(new_p)
        if not _tb.children_reach_ok(new_p):
            raise ValueError("children reach")
        if new_p["stages"] != plan_doc["stages"]:
            if recertify is None:
                raise ValueError("fit re-conformed a stage and no re-certification is available")
            d0 = float(cert_doc["power"]["D_P"])
            d1, c1 = recertify(new_p)
            info["recertified"] = {"D_before": d0, "D_after": float(d1)}
            if float(d1) < GPU_RETILE_D_TOL * d0:
                raise ValueError(f"re-certified depth {float(d1):.4g} < {GPU_RETILE_D_TOL} x {d0:.4g}")
            info["applied"] = True
            return new_p, c1, info
    except Exception as ex:  # noqa: BLE001  (keep the certified tiling)
        info["note"] = f"tiling {g['mode']} not applied: {type(ex).__name__}: {ex}"
        return plan_doc, cert_doc, info
    new_cert = copy.deepcopy(cert_doc)
    new_cert["plan_sha256"] = _plan.sha256(new_p)
    if "survivor_bounds" in new_cert:
        est = _shapes.estimate_plan_units(new_p)
        n_tiles = max(1, int(_shapes._tile_band_components(new_p)["n_tiles"]))
        sb_proven = _shapes.survivor_bounds(new_p, est)
        for i, (sb, ps) in enumerate(zip(new_cert["survivor_bounds"], est["per_stage"])):
            e_box = max(1e-12, float(sb_proven[i]["E_surv"]))
            sb["E0_surv_box"] = _adapters._fmt_dec(e_box)
            sb["E0_surv_tile"] = _adapters._fmt_dec(max(1e-12, e_box / n_tiles))
            sb["K_tile"] = _adapters._fmt_dec(max(1.0, ps["evaluated"] / n_tiles))
    info["applied"] = True
    return new_p, new_cert, info


PHASE2A_FALLBACK = 2   # Phase 2a rows tried after a refused (resolution / certificate) best row of a shape
PHASE2A_EXTRA = 3      # further Phase 2a rows certified while their D_raw >= 0.992 x the shape's certified best


def _rebalance_maxfev(time_limit_s, maxfev=None):
    """Joint-rebalance evaluation budget for short planner time limits (< 60 s): JOINT_MAXFEV scaled by
    time_limit_s / 60, at least 100; deterministic (no wall clock). The default time limit (600 s) keeps maxfev."""
    from . import planner_rebalance as _rb
    if time_limit_s is None or float(time_limit_s) >= 60.0:
        return maxfev
    m = max(100, int(_rb.JOINT_MAXFEV * float(time_limit_s) / 60.0))
    return min(int(maxfev), m) if maxfev is not None else m


def _rebalance_mode(knobs, box=None):
    """knobs["rebalance"]: True / absent -> planner_rebalance.DEFAULT_MODE ("joint") on rectangle boxes and "q01" on
    per-tile boxes (joint re-conforms ~1000 candidates and per-tile boxes count templates per tile: 5-15 min per plan;
    a joint search that evaluates candidates with rectangle counts is planned); "joint" (all q_k, mu_k) or
    "q01" ((q0, q1, mu0) grid) select the search explicitly."""
    from . import planner_rebalance as _rb
    v = (knobs or {}).get("rebalance", True)
    if isinstance(v, str):
        if v not in _rb.REBALANCE_MODES:
            raise ValueError(f"knobs['rebalance'] must be a bool or one of {_rb.REBALANCE_MODES}, got {v!r}")
        return v
    if box is not None and box.get("rect_at_fmax") == "per_tile":
        return "q01"
    return _rb.DEFAULT_MODE


def _rebalance_winner(winner, box, data_layout, table, objective, alpha, p_det, max_ram_bytes, budget, mode="q01",
                      rect_search=False, maxfev=None):
    """Re-balance an SC-BCC winner built from an atlas row with N4 parameters; returns None when nothing cheaper
    certifies at the winner's depth, the plan does not fit the RAM limit, or the certificate path refuses it."""
    from . import planner_rebalance as _rb
    from . import price_rows as _pr
    spec = (winner.get("ev") or {}).get("spec") or {}
    row = spec.get("atlas_row")
    if not isinstance(row, dict) or not isinstance(row.get("params"), dict) or "Tp_d" not in row["params"]:
        return None
    rows_doc = table.get("price_rows") if isinstance(table, dict) and table.get("price_rows") else _pr.default_rows()
    plan0 = winner["plan"]
    D_target = float(winner["cert"]["power"]["D_P"])
    try:
        if mode == "joint":
            kw_j = {"rect_search": bool(rect_search)}
            if maxfev is not None:
                kw_j["maxfev"] = int(maxfev)
            res = _rb.rebalance_joint(row["params"], D_target, table, rows_doc, box=box, data_layout=data_layout,
                                      alpha=alpha, p_det=p_det, tile=plan0["prep"].get("tile"), ref_plan=plan0,
                                      max_ram_bytes=max_ram_bytes, **kw_j)
        else:
            res = _rb.rebalance(row["params"], D_target, table, rows_doc, box=box, data_layout=data_layout, alpha=alpha,
                                p_det=p_det, tile=plan0["prep"].get("tile"), ref_plan=plan0)
    except (ValueError, KeyError, RuntimeError, ZeroDivisionError):
        return None
    if res is None:
        return None
    new_plan = res["plan"]
    if max_ram_bytes is not None and _shapes.estimate_ram_bytes(new_plan) > max_ram_bytes:
        return None
    row2 = copy.deepcopy(row)
    row2.pop("plan", None)
    row2.pop("cert", None)
    # the row's round operation counts scale with the plan's own excl operation count (thresholds move the survivor
    # counts of the stages behind them)
    try:
        b_old = float(_adapters._table_cost_of_plan(plan0, table, "b_excl")[0])
        b_new = float(_adapters._table_cost_of_plan(new_plan, table, "b_excl")[0])
        f_b = b_new / b_old if b_old > 0.0 else 1.0
    except (ValueError, KeyError, TypeError, ZeroDivisionError):
        f_b = 1.0
    c_ex = float(row["C_excl"]) * f_b
    row2.update(params=res["params"], D=float(res["D_row"]), _mutated=True, C_excl=c_ex,
                C_incl=float(row.get("C_incl", row["C_excl"])) - float(row["C_excl"]) + c_ex,
                id=f"{row['id']}+rebalance", label=(row.get("label") or "")[:120] + " [rebalanced]")
    new_plan.setdefault("meta", {})["rebalance"] = {
        "atlas_id": row["id"], "rows": res.get("rows_fingerprint"), "q_ref": res["q_ref"], "q": res["q"],
        "mu0_ref": res["mu0_ref"], "mu0": res["mu0"], "D_target": D_target, "gain_pred": res["gain_pred"]}
    if mode == "joint":
        new_plan["meta"]["rebalance"].update(mode=res.get("mode", "joint"), mu_ref=res["mu_ref"], mu=res["mu"])
    ad = _adapters.get_adapter("sc_bcc")
    try:
        D_c, cost_c, cert_doc = ad.certify({"atlas_row": row2}, new_plan, box, data_layout, table,
                                           objective=objective, alpha=alpha, p_det=p_det)
    except (ValueError, KeyError, RuntimeError):
        return None
    xr_f = float(((new_plan.get("meta") or {}).get("exec_res") or {}).get("price_factor") or 1.0)
    cost_c_eff = float(cost_c) * xr_f
    if float(D_c) < D_target - 1e-9 or cost_c_eff > float(budget) * (1.0 + 1e-9):
        return None
    return {"plan": new_plan, "cert": cert_doc, "cost_cert": cost_c_eff, "spec": {"atlas_row": row2}}


def _rebalance_over_budget(atlas, time_costs, budget, box, data_layout, table, objective, alpha, p_det,
                           max_ram_bytes, knobs, mode, d_floor, use_exec_res, deadline, max_over=3):
    """Re-balance top over-budget SC-BCC atlas rows (cost in (budget, 4*budget]) that can beat `d_floor`.

    Atlas rows were optimised under operation counts; under wall-clock price rows ("r77") an SC-BCC row can cost
    1.2-3.5x more before rebalancing than after. Pre-screens in milliseconds via stage-0 cost (<= 1.15 * budget)
    and downstream share (>= 0.18), then rebalances the top `max_over` candidates and returns certified plans
    that now fit `budget` and `max_ram_bytes`."""
    from . import price_rows as _pr
    if not time_costs or not _adapters.is_wall_objective(objective):
        return []
    rows_doc = table.get("price_rows") if isinstance(table, dict) and table.get("price_rows") else _pr.default_rows()
    ad = _adapters.get_adapter("sc_bcc")
    bud = float(budget)
    pool = []
    for r in atlas:
        if r.get("shape") != "sc_bcc" or not r.get("certified") or not _atlas.row_executable(r):
            continue
        par = r.get("params")
        if not isinstance(par, dict) or "Tp_d" not in par:
            continue
        tc_e = time_costs.get(r["id"])
        if not tc_e:
            continue
        c_tc = float(tc_e[0])
        if not (bud * (1.0 + 1e-9) < c_tc <= bud * 4.5):
            continue
        d_pot = float((r.get("recert") or {}).get("D_fam") or r["D"]) if use_exec_res else float(r["D"])
        if d_pot <= float(d_floor) - (0.5 if use_exec_res else 0.05):
            continue
        pool.append((d_pot, c_tc, r))
    if not pool:
        return []
    pool.sort(key=lambda t: (-t[0], t[1]))
    # Pre-screen by stage-0 cost (rebalancing moves mu0 by at most [0.86, 1.05], so stage-0 cost alone bounds floor)
    shortlist = []
    for d_pot, c_tc, r in pool:
        if len(shortlist) >= max_over:
            break
        if time.time() > deadline:
            break
        ev = ad.evaluate({"atlas_row": r}, 1e99, box, data_layout, table, objective=objective, alpha=alpha,
                         p_det=p_det, max_ram_bytes=max_ram_bytes, rank_only=True)
        if not ev or not ev.get("ram_ok"):
            continue
        if knobs and _sa._knob_penalty(ev, knobs) > 0:
            continue
        try:
            pc = _pr.plan_cost(ev["plan"], table, rows_doc)
            tot_s = float(pc["core_s_raw"])
            s0_s = float(pc["per_stage"][0]["s"]) if pc.get("per_stage") else tot_s
        except (ValueError, KeyError, ZeroDivisionError, IndexError):
            continue
        if s0_s > bud * 1.15 or (tot_s > 0.0 and s0_s / tot_s > 0.82):
            continue
        shortlist.append((d_pot, c_tc, r))
    out = []
    rect_s = bool(isinstance(box, dict) and box.get("rect_at_fmax") == "per_tile")
    for _, _, r in shortlist:
        if time.time() > deadline:
            break
        ev = ad.evaluate({"atlas_row": r}, 1e99, box, data_layout, table, objective=objective, alpha=alpha,
                         p_det=p_det, max_ram_bytes=max_ram_bytes, rank_only=False)
        if not ev or not ev.get("ram_ok"):
            continue
        if ((ev.get("plan") or {}).get("meta") or {}).get("planfix", {}).get("uncertified"):
            continue
        if not _tb.children_reach_ok(ev["plan"]):
            continue
        res0 = _shapes.stage0_resolution(ev["plan"])
        if res0 is not None and res0 < _shapes.RESOLUTION_MIN:
            continue
        try:
            D_c, cost_c, cert_c = ad.certify({"atlas_row": r}, ev["plan"], box, data_layout, table,
                                             objective=objective, alpha=alpha, p_det=p_det)
        except Exception:  # noqa: BLE001
            continue
        cand = {
            "shape": "sc_bcc", "D_cert": float(D_c), "D_search_cal": float(ev["D_cal"]),
            "cost_cert": float(cost_c), "ram_bytes": int(ev["ram_bytes"]),
            "T_read": float(ev["T_read"]), "T_0": float(ev["T0"]), "T_K": float(ev["TK"]),
            "label": f"atlas:{ev['label']}", "ev": ev, "plan": ev["plan"], "cert": cert_c,
        }
        rb = _rebalance_winner(cand, box, data_layout, table, objective, alpha, p_det, max_ram_bytes, bud,
                               mode=mode, rect_search=rect_s, maxfev=250 if (mode == "joint" and rect_s) else None)
        if rb is not None and float(rb["cost_cert"]) <= bud * (1.0 + 1e-9):
            cand2 = dict(cand, plan=rb["plan"], cert=rb["cert"], cost_cert=rb["cost_cert"],
                         D_cert=float(rb["cert"]["power"]["D_P"]),
                         ram_bytes=int(_shapes.estimate_ram_bytes(rb["plan"])),
                         ev=dict(ev, spec=rb["spec"]),
                         label=(cand["label"] + " [over-budget rebalance]")[:240])
            out.append(cand2)
    return out


def _optimize_wall_tile_width(plan_doc, cert_doc, table, objective, max_ram_bytes=None):
    """EXACT post-selection tile-width polish under wall-clock objectives with P2 kernel prices.

    `tile.df_hz` and `dechirp` do not alter certified depth `D_cert` or thresholds; choosing L2/L3-cache-friendly
    tiles (accounting for the true Doppler/spin-down `band_hz` halo) avoids single-tile DRAM thrashing (~2.5x).
    Rectangle boxes only: in a per-tile box each f tile searches the box at its own f_hi, so the tile width changes the
    searched templates (and the certificate's size and cap terms); such plans keep their certified tiling.
    """
    box = plan_doc["box"]
    B = _shapes.box_bandwidth(box)
    if B <= 2.0 or box.get("rect_at_fmax") == "per_tile":
        return plan_doc, cert_doc

    def _phys_cost(pdoc):
        wc = _prices.plan_wall_cost(pdoc, table, objective=objective, pick_variants=False, best_exact=True)
        tc = _shapes._tile_band_components(pdoc)
        real_oh = max(1.0, tc["read_bw"] / max(1e-9, tc["tile_df"]))
        est_oh = max(1.0, float(wc["est"]["tiling_overhead"]))
        pass_s = float(wc["families"].get("pass", 0.0))
        extra_pass = pass_s * max(0.0, real_oh / est_oh - 1.0)
        base_s = float(wc["wall_8t_s_raw"] if objective == "wall_8t" else wc["core_s_raw"])
        scale = float(wc.get("scale8", 1.0)) if objective == "wall_8t" else 1.0
        return base_s + extra_pass / max(1.0, scale), base_s

    cur_phys, _ = _phys_cost(plan_doc)
    cur_df = float(plan_doc["prep"]["tile"]["df_hz"])
    cands = []
    for df in (2.0, 5.0, 10.0, 20.0, 50.0, 200.0, B):
        d = min(B, float(df))
        if abs(d - cur_df) / max(1e-9, cur_df) < 1e-3:
            continue
        n_tiles = max(1, int(math.ceil(B / d)))
        if n_tiles > 2000:
            continue
        if d not in cands:
            cands.append(d)

    best_p, best_phys = None, cur_phys * 0.98
    ll = None
    try:
        from . import lowlevel
        ll = lowlevel.load()
    except Exception:
        ll = None

    orig_dechirp = plan_doc["prep"].get("dechirp", "tile_centre")
    for df in cands:
        cand = copy.deepcopy(plan_doc)
        cand["prep"]["tile"]["df_hz"] = float(df)
        cand["prep"]["dechirp"] = "tile_centre" if df < B * 0.999 else "none"
        if cand["prep"]["dechirp"] != orig_dechirp:
            # Guard dechirp toggle (tile_centre <-> none): switching off tile_centre sets fd_c = fdd_c = 0
            # in tiles.c, which invalidates fd/fdd tiling, widens fill_columns' fdd extent, and doubles
            # residual intra-segment spindown for single-column DECHIRP_SHAPES. Re-run de-chirp /
            # column-spacing guards and reject any non-conforming candidate.
            tc_c = _shapes._tile_band_components(cand)
            if cand["prep"]["dechirp"] == "none":
                if tc_c["n_fd"] > 1 or tc_c["n_fdd"] > 1 or (cand.get("meta") or {}).get("dechirp_cell_fd"):
                    continue
                if tc_c["fdd_s"] > 0.0 and any(int((sp.get("cols") or {}).get("fd", 1)) > 1 for sp in cand.get("spectra", [])):
                    continue
                if (cand.get("meta") or {}).get("shape") in _shapes.DECHIRP_SHAPES:
                    st0 = cand["stages"][0]
                    sp0 = {s["id"]: s for s in cand["spectra"]}[st0["spectra"]]
                    eff_cols = _shapes._dechirp_eff_cols_fd(sp0)
                    y_d = _shapes.mtf_design_yc(cand)
                    if not y_d:
                        continue
                    if eff_cols == 1:
                        fd_spec = cand["box"]["fd"]
                        if fd_spec.get("rule") == "range":
                            fd_abs = max(abs(float(fd_spec["lo"])), abs(float(fd_spec["hi"])))
                        else:
                            fd_abs = _shapes.box_fd_span(cand["box"])
                        h0 = float(sp0["T_seg"])
                        if fd_abs * h0 * h0 > float(y_d) * (1.0 + 1e-6):
                            continue
            if _shapes.conform_dechirp_guard(cand) is not None:
                continue
            if _shapes.conform_columns(cand):
                continue
        if max_ram_bytes is not None and _shapes.estimate_ram_bytes(cand) > max_ram_bytes:
            continue
        phys, _ = _phys_cost(cand)
        if phys >= best_phys:
            continue
        if not _tb.children_reach_ok(cand):     # wider tiles can exceed the int32 children reach (bank.c)
            continue
        try:
            _plan.validate(cand)
            if ll is not None:
                from . import lowlevel
                lowlevel.Plan(ll, _plan.canonical_bytes(cand))
        except Exception:
            continue
        best_p, best_phys = cand, phys

    if best_p is None:
        return plan_doc, cert_doc

    new_cert = copy.deepcopy(cert_doc)
    new_cert["plan_sha256"] = _plan.sha256(best_p)
    if "survivor_bounds" in new_cert:
        est = _shapes.estimate_plan_units(best_p)
        n_tiles = max(1, int(_shapes._tile_band_components(best_p)["n_tiles"]))
        sb_proven = _shapes.survivor_bounds(best_p, est)
        for i, (sb, ps) in enumerate(zip(new_cert["survivor_bounds"], est["per_stage"])):
            e_box = max(1e-12, float(sb_proven[i]["E_surv"]))
            sb["E0_surv_box"] = _adapters._fmt_dec(e_box)
            sb["E0_surv_tile"] = _adapters._fmt_dec(max(1e-12, e_box / n_tiles))
            sb["K_tile"] = _adapters._fmt_dec(max(1.0, ps["evaluated"] / n_tiles))
    return best_p, new_cert


def _apply_variant_choice(plan_doc, cert_doc, wc_var, data_layout, alpha, p_det, table):
    """Apply variant/impl selection from `wc_var` atomically.

    Never mutates `plan_doc` or `cert_doc` until validation and (for APPROXIMATE `*_fp16` / `f16c`
    variants) full re-certification succeed. On validation/certification failure, logs the
    reason and returns the original `(plan_doc, cert_doc, {}, False)`.
    """
    cand_choice = wc_var.get("variant_choice") or {}
    if not cand_choice:
        return plan_doc, cert_doc, {}, False
    cand_plan = wc_var["plan"]
    picked_approx = any(
        str(v.get("impl", "")).endswith("_fp16") for v in cand_choice.values()
    ) or any(sp.get("storage") == "f16c" for sp in cand_plan.get("spectra", []))
    try:
        _plan.validate(cand_plan)
        if picked_approx:
            cand_cert = _cert.certify(
                cand_plan,
                data_layout,
                alpha=alpha,
                p_det=p_det,
                price_set=table["name"],
                price_table=table,
            )
        else:
            cand_cert = copy.deepcopy(cert_doc)
            cand_cert["plan_sha256"] = _plan.sha256(cand_plan)
        _cert.validate(cand_cert)
        errs = _cert.check_against_plan(cand_cert, cand_plan)
        if errs:
            raise ValueError(f"variant certificate/plan mismatch: {errs}")
    except (ValueError, KeyError, NotImplementedError, RuntimeError) as exc:
        _LOG.warning(
            "rejecting variant choice (approx=%s, variants=%s): %s",
            picked_approx,
            sorted(cand_choice.keys()),
            exc,
        )
        return plan_doc, cert_doc, {}, False
    return cand_plan, cand_cert, cand_choice, True


# ---------------------------------------------------------------------------
# Short observation spans (days; e.g. the Joshi & Prix 1 d / 10 d directed benchmarks)
# ---------------------------------------------------------------------------
# The atlas is built for months-long spans. On a span of a few days three things went wrong:
#  1. no single fully coherent stage was ever priced (it is not an atlas row): 0.71-0.84x its depth at 1 d;
#  2. the scaled atlas rows' certificates count stage 0 with the continuum A3* volume, far below the discrete bank the
#     executor runs on a narrow box (10 d sc_bcc: 23 593 vs 3 788 183 templates), so plan_search's stage-0 conformance
#     guard dropped them and fell back to fdmt/mtf (D_cert 4-13 instead of 22-31);
#  3. the time limit could stop Phase 2a before a shape (sc_bcc) was certified.
# For data windows <= SHORT_SPAN_S the planner therefore (a) always searches sc_bcc and certifies it first in Phase 2a
# (the first shape is never cut by the time limit), (b) prices and certifies single-stage coherent designs at COHERENT_MUS, and (c) re-certifies every candidate
# whose certificate undercounts stage 0 with the generic certifier (vernier.cert.certify: exact stage-0 count, size
# proven <= alpha), keeping the smaller of the two certified depths. Longer spans (every 1-year plan) are untouched.
SHORT_SPAN_S = 30.0 * _shapes.DAY
COHERENT_MUS = (0.1, 0.2, 0.3, 0.5)


def is_short_span(data_layout):
    """True when the data window is short enough for the short-span rules (<= SHORT_SPAN_S)."""
    return _shapes.data_window_span(data_layout) <= SHORT_SPAN_S * (1.0 + 1e-9)


def stage0_conforms(plan_doc, cert_doc):
    """The certificate counts at least the templates the executor evaluates at stage 0 (stage0_exact_count)."""
    try:
        return float(_shapes.stage0_exact_count(plan_doc)) <= float(cert_doc["q14"]["bank"][0]) * (1.0 + 1e-9)
    except Exception:  # noqa: BLE001 - same rule as plan_search: no count, no verdict
        return True


def _planner_cost_block(plan_doc, table):
    """The certificate cost block from the planner's price model (estimate_plan_units under `table`, as
    planner_adapters._build_certificate writes it). The generic certifier's own model prices one spectrum per template,
    ~1e8x the planner's (and the measured) cost of a coherent fstat_seg stage."""
    _, c_b, est = _adapters._table_cost_of_plan(plan_doc, table, "b_incl")
    per_stage = []
    unit_b = "b" in next(iter(table["units"].values()))
    for i, ps in enumerate(est["per_stage"]):
        st_b = _prices.cost({"units": ps["units"], "fft_calls": {}}, table, key="b")["excl"] if unit_b else 0.0
        per_stage.append({"k": i, "units": {k: _adapters._fmt_dec(v) for k, v in ps["units"].items() if v > 0},
                          "b": _adapters._fmt_dec(st_b)})
    c_excl = max(0.0, float(c_b["excl"]))
    return {"price_set": table["name"], "E0_b_incl": _adapters._fmt_dec(max(c_excl, float(c_b["incl"]))),
            "E0_b_excl": _adapters._fmt_dec(c_excl), "pass_b_per_sample": float(_adapters._pass_b_per_sample(table)),
            "tiling_overhead": round(max(1.0, float(est["tiling_overhead"])), 6), "per_stage": per_stage}


def _layout_hash(data_layout):
    """data_layout_sha256 as planner_adapters._build_certificate writes it."""
    import hashlib
    from . import gap_law as _gl
    h = data_layout.get("layout_sha256")
    if not h and _gl.is_gap_layout(data_layout):
        h = _gl.layout_sha256(data_layout)
    return h or hashlib.sha256(_plan.canonical_bytes(data_layout)).hexdigest()


def _generic_certificate(plan_doc, data_layout, table, alpha, p_det, D_cap=None, note=None, cost_block=None):
    """vernier.cert.certify on `plan_doc` (exact stage-0 count, rigorous survivor bounds, size <= alpha or refusal).
    With D_cap the certified depth is lowered to min(D_P, D_cap): a smaller D_P is a weaker claim (louder sources),
    so the certificate stays valid. The cost block is `cost_block` (the adapter certificate's, for a re-certified
    candidate) or the planner's price model. Returns the certificate, None when the certifier refuses the plan, or
    "n/a" when it has no stage law for the plan (NotImplementedError)."""
    from .schema import SchemaError
    try:
        cdoc = _cert.certify(plan_doc, data_layout, alpha=alpha, p_det=p_det, price_set=table["name"], price_table=table)
    except NotImplementedError:
        return "n/a"     # no stage law for this plan in the generic certifier (e.g. fftgrid banks without mu)
    except (ValueError, KeyError, RuntimeError, ZeroDivisionError, SchemaError):
        return None
    d_gen = float(cdoc["power"]["D_P"])
    if not (d_gen > 0.0):
        return None
    rec = {"rule": note or "generic certifier", "D_generic": d_gen}
    if D_cap is not None and float(D_cap) < d_gen:
        cdoc["power"]["D_P"] = float(D_cap)
        rec["D_cap"] = float(D_cap)
    rec["cost_generic_E0_b_incl"] = cdoc["cost"]["E0_b_incl"]
    if cost_block is not None:
        rec["cost"] = "the adapter certificate's cost block"
        cdoc["cost"] = copy.deepcopy(cost_block)
    else:
        rec["cost"] = "planner price model (estimate_plan_units)"
        cdoc["cost"] = _planner_cost_block(plan_doc, table)
    cdoc.setdefault("meta", {})["planshort"] = rec
    cdoc["data_layout_sha256"] = _layout_hash(data_layout)   # the adapter certificates' rule (run-time layout check)
    try:
        _cert.validate(cdoc)
    except Exception:  # noqa: BLE001 - fail closed
        return None
    if _cert.check_against_plan(cdoc, plan_doc):
        return None
    return cdoc


def _short_recertify(c, data_layout, table, objective, alpha, p_det, budget):
    """Candidate `c` with a conforming certificate: unchanged when its stage-0 count already conforms, else re-certified
    by the generic certifier with D = min(adapter D, generic D), at the planner's price of the plan; None when
    the generic certifier refuses it."""
    if stage0_conforms(c["plan"], c["cert"]):
        return c
    d_ad = float(c["cert"]["power"]["D_P"])
    cdoc = _generic_certificate(c["plan"], data_layout, table, alpha, p_det, D_cap=d_ad,
                                note="stage-0 exact-count re-certification (adapter certificate undercounted stage 0)",
                                cost_block=c["cert"]["cost"])
    if cdoc == "n/a":
        return c          # outside the generic certifier's scope: the adapter certificate stays
    if cdoc is None:
        return None
    cost = float(c["cost_cert"])   # the planner's price of the same plan (the certificate keeps the planner cost block)
    cdoc["meta"]["planshort"]["D_adapter"] = d_ad
    out = dict(c, D_cert=float(cdoc["power"]["D_P"]), cert=cdoc, cost_cert=cost)
    out["label"] = (c["label"] + " [exact-count recert]")[:200]
    return out


def _coherent_candidates(box, data_layout, budget, table, objective, alpha, p_det, max_ram_bytes):
    """Single fully coherent stage over the whole window (fstat_seg T_seg = T_read, A3* bank of mismatch mu on the
    coherent metric, union-bound final threshold), one per mu in COHERENT_MUS: built with the planner's own ladder
    builder (an SC-BCC ladder with one stage and one segment), pre-screened by analytic price and RAM, then certified
    with the generic certifier. Returns (candidates, log)."""
    T = _shapes.data_window_span(data_layout)
    out, log = [], []
    for mu in COHERENT_MUS:
        rec = {"mu": mu}
        log.append(rec)
        label = f"coherent: 1 stage, T = {T / _shapes.DAY:.6g} d, mu = {mu:g}"
        try:
            pdoc = _shapes.build_plan_from_ladder(
                "sc_bcc", [(T, T)], T, box=box, data_layout=data_layout, alpha=alpha, price_set=table["name"],
                objective=objective, budget=float(budget), p_stages=[1e-12], mu_stages=[float(mu)],
                T_fine_target=T, meta={"family": "coherent1", "source": "planshort_coherent", "label": label},
            )
            if max_ram_bytes is not None:
                _shapes.fit_tile_to_ram(pdoc, max_ram_bytes)
        except (ValueError, KeyError, RuntimeError, ZeroDivisionError) as exc:
            rec["skip"] = f"build: {type(exc).__name__}: {exc}"[:200]
            continue
        ram = int(_shapes.estimate_ram_bytes(pdoc))
        if max_ram_bytes is not None and ram > max_ram_bytes:
            rec["skip"] = f"ram {ram}"
            continue
        try:
            c_pre = float(_adapters._table_cost_of_plan(pdoc, table, objective)[0])
        except (ValueError, KeyError, ZeroDivisionError) as exc:
            rec["skip"] = f"price: {type(exc).__name__}"
            continue
        rec["cost_pre"] = c_pre
        if not (c_pre <= float(budget) * (1.0 + 1e-9)):
            rec["skip"] = "over budget (analytic price)"
            continue
        res0 = _shapes.stage0_resolution(pdoc)
        if (res0 is not None and res0 < _shapes.RESOLUTION_MIN) or not _tb.children_reach_ok(pdoc):
            rec["skip"] = "stage-0 resolution / children reach"
            continue
        cdoc = _generic_certificate(pdoc, data_layout, table, alpha, p_det, note="single-stage coherent (short read)")
        if not isinstance(cdoc, dict):
            rec["skip"] = "certifier refused"
            continue
        # The builder sizes x_fin on its estimated count with alpha shares (size ~0.44 alpha on 50 mHz benchmark boxes); with one
        # stage and the union bound as the only size term, re-size x_fin to the certifier's exact count at 0.995 alpha
        # and certify again (the certifier proves size <= alpha or refuses: then the first certificate stays)
        terms = cdoc["size"]["terms"]
        if len(terms) == 1 and terms[0].get("kind") == "final_union" and pdoc["stages"][0]["select"].get("kind") == "union_final":
            K_ex = float(terms[0]["K"])
            sel = pdoc["stages"][0]["select"]
            x_new = _shapes._chi2_threshold(int(sel.get("dof", 4)), 0.995 * float(alpha) / max(1.0, K_ex)) + 1e-6
            if x_new < float(sel["x"]):
                p2 = copy.deepcopy(pdoc)
                p2["stages"][0]["select"]["x"] = float(x_new)
                c2 = _generic_certificate(p2, data_layout, table, alpha, p_det,
                                          note="single-stage coherent (short read), x_fin sized on the exact count")
                if isinstance(c2, dict) and float(c2["power"]["D_P"]) >= float(cdoc["power"]["D_P"]):
                    rec["x_fin"] = [float(sel["x"]), float(x_new)]
                    pdoc, cdoc = p2, c2
        cost = max(c_pre, float(_adapters._cert_objective_cost(cdoc, pdoc, table, objective)))
        rec.update(D_cert=float(cdoc["power"]["D_P"]), cost=cost)
        if cost > float(budget) * (1.0 + 1e-9):
            rec["skip"] = "over budget"
            continue
        D = float(cdoc["power"]["D_P"])
        out.append({
            "shape": "sc_bcc", "D_cert": D, "D_search_cal": D, "cost_cert": cost, "ram_bytes": ram,
            "T_read": T, "T_0": T, "T_K": T, "label": label,
            "ev": {"spec": {"coherent_mu": float(mu)}, "label": label, "D_cal": D},
            "plan": pdoc, "cert": cdoc,
        })
    return out, log


# Default RAM limit used when plan() gets no max_ram_bytes, so no caller silently receives a
# plan that cannot run (e.g. 565 TB at 1e21 without a limit). 59 GiB matches the reference host.
# VERNIER_PLAN_MAX_RAM_GB overrides it ("none" or "0": no limit); an explicit max_ram_bytes argument always wins.
REF_RAM_BYTES = 59 * (1 << 30)


def default_max_ram_bytes():
    """max_ram_bytes used when plan() is called without one: VERNIER_PLAN_MAX_RAM_GB or REF_RAM_BYTES (None = no limit)."""
    import os
    env = os.environ.get("VERNIER_PLAN_MAX_RAM_GB")
    if env is not None and env.strip():
        if env.strip().lower() in ("none", "0", "inf", "unlimited"):
            return None
        return int(float(env) * (1 << 30))
    return REF_RAM_BYTES


_RAM_DEFAULT = object()


PRICE_ROWS_KNOB_TABLE = "s3"    # rows the price_rows knob attaches: re-fit of the production SC-BCC rows ("r77") x measured
                                # B/A on their slices and the N2 rows ("rc21") x B/A on the N2 figure cells; "r77" restores the previous rows
PRICE_ROWS_DEFAULT = True       # default of knobs["price_rows"] (on: no paper number moves); False = probe prices


def _price_rows_table(table, knobs, objective):
    """Knob "price_rows" (default PRICE_ROWS_DEFAULT = on; False restores the probe-table prices): price SC-BCC candidates with the production rows (PRICE_ROWS_KNOB_TABLE, s3)
    (price-count-model counts; PRICE_ROWS_KNOB_TABLE) on top of the kernels table, under wall-clock objectives; exec_res variants
    are then priced per kernel (planner_execres.rows_priced) instead of by the whole-plan A/B factors. True /
    "sc_bcc": rows for the SC-BCC family only (price_rows.rows_apply), "all": every plan; a rows path or
    vernier-price-rows/1 document may be given as {"rows": ..., "scope": ...}. A table that already carries rows is
    kept as it is. The probe table alone prices list stages, children and survivors 3-60x low on SC-BCC designs whose
    stage 0 passes many survivors into a list stage (8-12x under-priced); certificates do not depend on prices."""
    v = (knobs or {}).get("price_rows", PRICE_ROWS_DEFAULT)
    if not v or not _adapters.is_wall_objective(objective) or not _prices.table_has_kernels(table) \
            or table.get("price_rows"):
        return table
    from . import price_rows as _pr
    rows, scope = _pr.load_named(PRICE_ROWS_KNOB_TABLE), "sc_bcc"
    if isinstance(v, str):
        scope = v
        if scope in ("n2", "sc_bcc+n2"):
            rows = _pr.load_named(PRICE_ROWS_KNOB_TABLE if PRICE_ROWS_KNOB_TABLE != "r77" else "rc21")
    elif isinstance(v, dict):
        rows = v.get("rows") or rows
        scope = v.get("scope", scope)
    return _prices.attach_price_rows(table, rows, rows_scope=scope)


# ---------------------------------------------------------------------------
# Choice of the read window (best-window rule) as the planner default for short spans
# ---------------------------------------------------------------------------
# The executor reads the stretch of length T_bs = read_factor x T_read centred on box.ref_time_gps.  On gapped data
# that stretch is an accident of the calendar; window_select.best_window picks the stretch of the same length with the
# most covered SFT seconds.  Injection studies measured +2.7 .. +9.8 % D90 for the
# designs with T_read 0.36 .. 50 d and 1.1 .. 1.8 % at 118 .. 202 d (0 for 1-yr designs); paired injections confirmed
# x1.054 and x1.078.  The default is therefore on for winners with WINDOW_SELECT_MIN_T_READ_S <= T_read <=
# WINDOW_SELECT_MAX_T_READ_S.  Lower edge 1 d (from a paired injection A/B): designs of
# hours are prep-dominated (85-96 % fixed per-tile cost), the better-covered stretch holds more SFTs, and they paid +11-15 %
# time for +2-6 % depth (fr_pt_hm35, sl_m30); from 2 d up the move gained depth at equal or lower cost.  Below 1 d the window
# choice stays available with knobs['window_select'] = 'on' (e.g. real data, where antenna weighting matters).  Upper edge: (no benchmark
# design lies between 50.4 d and 118 d, so any threshold there gives the same picks; 60 d).
# The SFT layout comes from data_layout['t_start'] (gap layout: the certificate's gap-aware law sees the moved
# window) or from data_layout['window_layout'] = {'T_sft', 't_start': {X: [...]}} (window choice only; the
# certificate law is unchanged, e.g. the uniform-duty convention of the paper's figures with the harness gap pattern).
# Without either there is nothing to choose and every plan is bit-identical.  knobs['window_select']: 'auto'
# (default: 1 d <= T_read <= 60 d), 'off' / False (centred window, the earlier behaviour), 'on' / True (any T_read).
WINDOW_SELECT_MAX_T_READ_S = 60.0 * _shapes.DAY
WINDOW_SELECT_MIN_T_READ_S = 1.0 * _shapes.DAY
WINDOW_SELECT_TRIES = 4           # ranked stretches tried before the centred window is kept
_WINDOW_SELECT_OFF = (False, None, "off", "centred", "centered")
_WINDOW_SELECT_ON = (True, "on", "always")


def window_select_mode(knobs):
    """'auto' (default) | 'off' | 'on' from knobs['window_select']."""
    v = (knobs or {}).get("window_select", "auto")
    if v == "auto":
        return "auto"
    if v in _WINDOW_SELECT_OFF:
        return "off"
    if v in _WINDOW_SELECT_ON:
        return "on"
    raise ValueError(f"knobs['window_select'] must be 'auto', 'off' or 'on', got {v!r}")


def split_window_layout(data_layout):
    """(data_layout without 'window_layout', window-choice layout or None, kind).  kind: 'gap' (data_layout carries
    t_start), 'window_only' (data_layout['window_layout']) or None.  The returned data_layout is the caller's object
    when it has no 'window_layout' key, so the rest of the planner sees exactly the old input."""
    from . import gap_law as _gl
    if not isinstance(data_layout, Mapping):
        return data_layout, None, None
    wl = data_layout.get("window_layout")
    base = data_layout
    if "window_layout" in data_layout:
        base = {k: v for k, v in data_layout.items() if k != "window_layout"}
    if _gl.is_gap_layout(base):
        return base, {"detectors": list(base["detectors"]), "T_sft": float(base.get("T_sft") or 1800.0),
                      "t_start": base["t_start"]}, "gap"
    if isinstance(wl, Mapping) and isinstance(wl.get("t_start"), Mapping) and wl["t_start"]:
        dets = [X for X in base["detectors"] if X in wl["t_start"]]
        if dets:
            return base, {"detectors": dets, "T_sft": float(wl.get("T_sft") or base.get("T_sft") or 1800.0),
                          "t_start": {X: wl["t_start"][X] for X in dets}}, "window_only"
    return base, None, None


def _window_select_winner(winner, plan_doc, cert_doc, wlay, wkind, mode, box, data_layout, table, objective, alpha,
                          p_det, max_ram_bytes, budget, n_try=WINDOW_SELECT_TRIES):
    """(plan, cert, cost_cert or None, log) with the winner moved to its best read window, or the inputs unchanged.

    Candidate stretches (window_select.ranked_windows: the most covered stretch, then distinct runners-up) are tried in
    order of coverage.  Each moved plan is re-certified by the winner's own adapter (the route of the exec_res knob;
    vernier.cert.certify when the winner has no adapter spec) next to the unmoved plan; the first stretch whose route
    depth D(q) is not below D(p) is taken (the antenna terms of the certificate depend on the read times, so the most
    covered stretch can certify slightly lower on hours-to-days spans).  The moved plan's certified depth is
    min(D(q), D_winner D(q) / D(p)): a lower D_P is a weaker claim, so its certificate stays valid.  The price must fit
    the budget and the executor must be able to run the plan.  Fail closed: any error keeps the centred plan."""
    from . import window_select as _ws
    log = {"mode": mode, "layout": wkind, "applied": False}
    if mode == "off" or wlay is None:
        log["reason"] = "off" if mode == "off" else "no SFT layout"
        return plan_doc, cert_doc, None, log
    if any(sp.get("keep_mask") for sp in plan_doc.get("spectra", [])):
        # keep masks select (segment, detector) terms by their antenna response at the centred segment times; a moved
        # window would need the masks recomputed and re-certified: keep the centred plan
        log["reason"] = "keep_mask plan: masks are tied to the centred segment times (not moved)"
        return plan_doc, cert_doc, None, log
    T_read = float(plan_doc["data"]["T_read"])
    log["T_read_d"] = round(T_read / _shapes.DAY, 6)
    if mode == "auto" and T_read > WINDOW_SELECT_MAX_T_READ_S * (1.0 + 1e-9):
        log["reason"] = f"T_read > {WINDOW_SELECT_MAX_T_READ_S / _shapes.DAY:g} d"
        return plan_doc, cert_doc, None, log
    if mode == "auto" and T_read < WINDOW_SELECT_MIN_T_READ_S * (1.0 - 1e-9):
        log["reason"] = f"T_read < {WINDOW_SELECT_MIN_T_READ_S / _shapes.DAY:g} d"
        return plan_doc, cert_doc, None, log
    try:
        cands = _ws.ranked_windows(plan_doc, wlay, n=n_try)
    except Exception as exc:  # noqa: BLE001 - fail closed
        log["reason"] = f"best_window failed: {type(exc).__name__}: {str(exc)[:160]}"
        return plan_doc, cert_doc, None, log
    if not cands:
        log.update(moved_s=0.0, gain_first_order=1.0, reason="centred window is already the best")
        return plan_doc, cert_doc, None, log
    spec = (winner.get("ev") or {}).get("spec")
    D_old = float(cert_doc["power"]["D_P"])
    tries = []
    D_p = c_p = None
    route = f"adapter {winner['shape']}" if spec is not None else "vernier.cert.certify"

    def _route(pl):
        if spec is not None:
            D, c, cd = _adapters.get_adapter(winner["shape"]).certify(spec, pl, box, data_layout, table,
                                                                      objective=objective, alpha=alpha, p_det=p_det)
            return float(D), (float(c) if c is not None else None), cd
        cd = _cert.certify(pl, data_layout, alpha=alpha, p_det=p_det, price_set=table["name"], price_table=table)
        return float(cd["power"]["D_P"]), None, cd

    for info in cands:
        g = float(info["gain_first_order"])
        rec = {"moved_s": float(info["moved_s"]), "gain_first_order": round(g, 6) if math.isfinite(g) else None,
               "W_best": float(info["W_best"]), "W_centred": float(info["W_centred"])}
        tries.append(rec)
        try:
            q, _ = _ws.apply_window(plan_doc, wlay, info=info)
            q["meta"]["window_select"]["layout"] = wkind
            _plan.validate(q)
            if max_ram_bytes is not None and _shapes.estimate_ram_bytes(q) > max_ram_bytes:
                raise ValueError("moved plan exceeds the RAM limit")
            if not _tb.children_reach_ok(q):
                raise ValueError("moved plan exceeds the children-bank reach")
            if D_p is None:
                D_p, c_p, _ = _route(plan_doc)
                if not D_p > 0.0:
                    raise ValueError(f"route depth of the centred plan {D_p}")
            D_q, c_q, cq = _route(q)
            rec.update(D_route=D_q, cost_route=c_q)
            if D_q < D_p - 1e-9:
                raise ValueError(f"certifies lower ({D_q:.4f} < {D_p:.4f})")
            D_new = min(D_q, D_old * D_q / D_p)
            cost_new = None
            if c_p and c_q and c_p > 0.0:
                cost_new = float(winner["cost_cert"]) * c_q / c_p
                if cost_new > float(budget) * (1.0 + 1e-9):
                    raise ValueError(f"over budget ({cost_new:.4g} > {float(budget):.4g})")
            cq = copy.deepcopy(cq)
            cq["power"]["D_P"] = float(D_new)
            cq["plan_sha256"] = _plan.sha256(q)
            cq.setdefault("meta", {})["window_select"] = {"route": route, "D_route_centred": D_p, "D_route_moved": D_q,
                                                          "D_winner": D_old, "D_moved": D_new}
            _cert.validate(cq)
            errs = _cert.check_against_plan(cq, q)
            if errs:
                raise ValueError(f"moved certificate/plan mismatch: {errs}")
        except Exception as exc:  # noqa: BLE001 - fail closed: next stretch / keep the centred winner
            rec["refused"] = f"{type(exc).__name__}: {str(exc)[:200]}"
            continue
        log.update(rec, applied=True, route=route, D_route_centred=D_p, D_winner=D_old, D_moved=D_new,
                   cost_route_centred=c_p, rank=len(tries), tries=tries)
        return q, cq, cost_new, log
    log.update(reason="kept centred: no stretch certifies at the centred depth", route=route, D_route_centred=D_p,
               tries=tries, moved_s=0.0)
    return plan_doc, cert_doc, None, log

def _with_a3star_p_set(fn):
    """Knob a3star_p ("pow2" default | "5smooth"): run plan() under planner_shapes.a3star_p_set; the default
    leaves every plan unchanged.  functools.wraps keeps plan's signature (inspect follows __wrapped__)."""
    sig = inspect.signature(fn)

    @functools.wraps(fn)
    def wrapper(*args, **kwargs):
        knobs = sig.bind_partial(*args, **kwargs).arguments.get("knobs")
        with _shapes.a3star_p_set((knobs or {}).get("a3star_p", "pow2")), \
                _shapes.a3star_orient_set((knobs or {}).get("a3star_orient", "100")), \
                _shapes.win_exact_set((knobs or {}).get("win_exact")), \
                _shapes.child_enclosure_set((knobs or {}).get("child_enclosure")), \
                _shapes.s0k_set((knobs or {}).get("s0k", True)), \
                _PR_s0k.s0k_price_set((knobs or {}).get("s0k_price", False)):
            return fn(*args, **kwargs)
    return wrapper


@_with_a3star_p_set
def cert_proven(cert):
    """False when a fidelity record of the certificate (meta.*_fidelity: mtf / N2 incl. stages >= 1 / SS-chain / R15-R9)
    marks it best effort: a record with a transfer verdict is proven only if that verdict starts with 'proven'; a record
    without one is unproven if its verdict starts with 'unproven' or 'gap'; an N2 stages >= 1 verdict 'unproven ...'
    makes it unproven. Certificates without fidelity records (closed-form ladders) are proven."""
    meta = (cert or {}).get("meta") or {}
    for key, rec in meta.items():
        if not key.endswith("_fidelity") or not isinstance(rec, dict):
            continue
        t = rec.get("transfer")
        if t is not None:
            if not str(t).startswith("proven"):
                return False
        elif str(rec.get("verdict") or "").startswith(("unproven", "gap")):
            return False
        g = rec.get("stages_ge1")
        if isinstance(g, dict) and str(g.get("verdict") or "").startswith("unproven"):
            return False
    return True


def plan(
    box,
    data_layout,
    budget,
    alpha=0.01,
    p_det=0.9,
    prices="paper-M2",
    objective="core_s",
    shapes="auto",
    knobs=None,
    max_ram_bytes=_RAM_DEFAULT,
    time_limit_s=600,
    *,
    atlas_path=None,
    n_workers=1,
    sa_steps=None,
    compute_profiles=False,
    allow_approximate=None,
    seed=4711,
    rank="certified",
):
    """Optimise and certify a Vernier search ladder for `(box, data_layout, budget)`.

    Default objective is measured single-thread wall-clock time (`core_s`, alias `wall_s`/`wall_1t`),
    with 8-thread wall-clock time (`wall_8t`) as the second wall-clock objective, and `b_incl` / `b_excl`
    retained for the RAM-model operation count (`b` is always computed alongside with a >2x consistency check).

    `rank` chooses how candidates are compared: "certified" (default) picks the highest certified depth D_cert;
    "measured" picks the highest predicted injection-measured depth D90_pred = D_cert * exp(a_f + b ln D_cert)
    from the versioned family calibration (vernier.depth_model). With "measured" the certificate still states
    D_cert; plan meta, certificate meta and report carry D90_pred and the calibration version under
    "measured_depth". Extrapolated or missing calibrations raise a depth_model.MeasuredDepthWarning.

    Returns `(plan_dict, cert_dict, report_dict)` where `plan_dict` validates against `vernier-plan/1`
    and `cert_dict` validates against `vernier-cert/1` and `cert.check_against_plan`.
    """
    t_start = time.time()
    data_layout, win_layout, win_kind = split_window_layout(data_layout)   # read-window choice
    win_mode = window_select_mode(knobs)
    if max_ram_bytes is _RAM_DEFAULT:   # Default to reference RAM limit unless the caller passes a value (None = no limit)
        max_ram_bytes = default_max_ram_bytes()
    _validate_plan_inputs(box, data_layout, budget, alpha, p_det, time_limit_s, shapes)
    _depth.check_rank(rank)
    depth_cal = _depth.load_calibration() if rank == "measured" else None

    def _score(sh, d):   # ranking key: D_cert (certified) or calibrated D90_pred (measured)
        return float(d) if rank == "certified" else _depth.score(rank, sh, d, depth_cal)
    if objective not in _adapters.VALID_OBJECTIVES:
        raise ValueError(
            f"unsupported objective {objective!r}; expected one of {_adapters.VALID_OBJECTIVES}"
        )

    table = _prices.resolve_table(prices)
    table = _price_rows_table(table, knobs, objective)
    gpu_dev = gpu_device_knob(knobs)
    if gpu_dev:
        table = gpu_device_table(table, knobs, objective, gpu_dev)
    # fp16 default for the GPU planner:
    # with a price table that prices cuda kernels the planner may pick
    # APPROXIMATE cuda_*_fp16 impls (re-certified with twins.stage_fp16_rel_err); CPU-only tables stay EXACT.
    # An explicit allow_approximate=True / False overrides.
    if allow_approximate is None:
        allow_approximate = _prices.table_has_cuda(table)
    # knob: knobs={"antenna_ab": True} admits designs with dominant-response (2-dof) coarse stages (CPU only)
    atlas = _atlas.load_atlas(atlas_path, antenna_ab=bool((knobs or {}).get("antenna_ab")), antenna_f=(knobs or {}).get("antenna_f"),
                              keep_mask=_adapters.keep_knob(knobs) is not None)
    time_costs = _adapters.time_price_atlas(
        atlas, box, data_layout, table, objective=objective, max_ram_bytes=max_ram_bytes,
    )
    active_shapes = _select_shapes(shapes, budget, box, objective, knobs, table=table, time_costs=time_costs)
    # short spans: sc_bcc is always searched, and certified first in Phase 2a (never cut by the time limit)
    no_delta = not knobs or knobs.get("delta", 0) == 0
    short = is_short_span(data_layout)
    if short and shapes == "auto" and no_delta and "sc_bcc" not in active_shapes and "delta_tracked" not in active_shapes:
        active_shapes = active_shapes + ["sc_bcc"]

    # Scale SA budget cleanly to time_limit_s; only SA-capable shapes consume search time,
    # and cap Phase-1 SA to <=30% of time_limit_s so >=80s remains at time_limit_s=120 for
    # N2 (L_tree=5, 70s) and N3 (L_tree=8, 75s) live certification!
    if sa_steps is None:
        sa_steps = 50 if time_limit_s <= 15 else (240 if time_limit_s <= 60 else 540)
    _SA_SHAPES = ("fdmt_subcoh_zoom", "mtf", "sc_bcc", "delta_tracked")
    n_sa = sum(1 for sh in active_shapes if sh in _SA_SHAPES)
    per_shape_time = max(2.0, float(time_limit_s) * 0.30 / max(1, n_sa if n_workers <= 1 else 1))

    top_k = 1 if time_limit_s <= 30 else 3
    run_phase2a = not knobs or knobs.get("delta", 0) == 0
    phase1_shapes = [
        (i, sh) for i, sh in enumerate(active_shapes)
        if not (run_phase2a and type(_adapters.get_adapter(sh)) is _adapters.AtlasShapeAdapter)
    ]
    tasks = [
        (sh, atlas_path, float(budget), box, data_layout, table, objective, float(alpha), float(p_det), knobs,
         max_ram_bytes, int(sa_steps), int(seed) + 37 * i, top_k, per_shape_time, time_costs)
        for i, sh in phase1_shapes
    ]

    # Phase 1: fast search across all active shapes
    raw_cands = []
    if n_workers > 1 and len(tasks) > 1:
        with concurrent.futures.ProcessPoolExecutor(max_workers=min(int(n_workers), len(tasks))) as ex:
            for res in ex.map(_search_shape_worker, tasks):
                raw_cands.extend(res)
    else:
        for task in tasks:
            raw_cands.extend(_search_shape_worker(task))

    # Phase 2a: evaluate certified atlas baseline across active shapes first (fast geometry-only ranking across
    # all seeds, then full proven conformance + certification only for the winning candidate per shape; establishes
    # best_cert_d so Phase 2b only spends arb/mpmath certification time on SA candidates that can beat the atlas).
    cert_deadline = t_start + float(time_limit_s) * 0.90
    all_cert = []
    xr_extra = []   # further certified atlas rows (exec_res_topk), candidates of the exec_res knob only
    xr_topk = int((knobs or {}).get("exec_res_topk", 1) or 1) if (knobs or {}).get("exec_res") else 1
    best_cert_d = 0.0
    keep_vars = _adapters.keep_knob(knobs)     # None unless knobs["keep_mask"] (default off)
    if not knobs or knobs.get("delta", 0) == 0:
        shape_ranked = []
        for sh in active_shapes:
            if sh == "delta_tracked":
                continue
            atlas_ad = _adapters.AtlasShapeAdapter(sh)
            seeds = atlas_ad.seeds(
                atlas, budget, box, objective=objective, n=12, table=table, time_costs=time_costs, certified_only=True,
            )
            seen = {s["atlas_row"]["id"] for s in seeds}
            # When the 12 nearest rows are all over budget or measured-only, widen the window once
            seeds = seeds + [s for s in atlas_ad.seeds(atlas, budget, box, objective=objective, n=48, table=table,
                                                       time_costs=time_costs, certified_only=True)
                             if s["atlas_row"]["id"] not in seen]
            feas_cands = []
            keep_pool = []      # knob keep_mask: (D_raw, cost, idx, seed) of rows a keep variant could improve
            for idx_s, s in enumerate(seeds):
                if not s["atlas_row"].get("certified"):
                    continue
                # Label-only fdmt rows with defaulted intermediate p_k are measured-only: certify() refuses
                # them, so skip them rather than dropping the whole shape:
                # unify-0622 at b_incl 4e13 lost fdmt_subcoh_zoom, 24.77 instead of n2-cert-074's 26.53); skip them here
                if _atlas.unify_p_stages_defaulted(s["atlas_row"]):
                    continue
                ev = atlas_ad.evaluate(
                    s, budget, box, data_layout, table,
                    objective=objective, alpha=alpha, p_det=p_det, max_ram_bytes=max_ram_bytes,
                    rank_only=True,
                )
                if keep_vars and ev and ev.get("ram_ok", True):      # DT variants requested (keep_mask dt=True)
                    keep_pool.append((ev["D_raw"], ev["cost"], idx_s, s, ev))
                if ev and ev["feas"]:
                    if knobs and _sa._knob_penalty(ev, knobs) > 0:
                        continue
                    feas_cands.append((ev["D_raw"], idx_s, s))
            if keep_vars and keep_pool:
                feas_cands = _keep_candidates(atlas_ad, keep_pool, feas_cands, keep_vars, budget, box, data_layout,
                                              table, objective, alpha, p_det, max_ram_bytes, knobs)
            if feas_cands:
                # Descending D_raw; preserve seed order on ties (identical to strict `>` scan)
                if keep_vars is not None:      # knob keep_mask: the cheaper of equal certified depths first
                    feas_cands.sort(key=lambda item: (-item[0], item[3] if len(item) > 3 else 0.0, item[1]))
                    feas_cands = [c[:3] for c in feas_cands]
                else:
                    feas_cands.sort(key=lambda item: (-item[0], item[1]))
                shape_ranked.append((_score(sh, feas_cands[0][0]), sh, atlas_ad, feas_cands))

        # Certify highest-D shapes first so time_limit_s always covers the strongest shapes first
        shape_ranked.sort(key=lambda item: -item[0])
        if short:
            # short spans: sc_bcc is certified first (the first shape is never cut by the time limit)
            shape_ranked.sort(key=lambda item: item[1] != "sc_bcc")
        for _, sh, atlas_ad, feas_cands in shape_ranked:
            if all_cert and time.time() > cert_deadline:
                break
            best_atlas_cert = None
            n_refused = 0   # fallback budget (refused feasible rows of this shape)
            n_extra = 0     # further rows certified after the shape's first certified row
            # extra rows only for the closed-form shapes (their certificate is the plan's own ladder on this box); the
            # family-certified shapes (N2 / mtf / ss / azf) keep main's first-certified-row rule (budget picks unchanged)
            extra_mode = xr_topk <= 1 and sh in ("sc_bcc", "coherent_prefix")
            first_only = xr_topk <= 1 and not extra_mode
            for d_raw_c, _, s in feas_cands:
                if all_cert and time.time() > cert_deadline:
                    break
                if best_atlas_cert is not None and extra_mode:
                    # budget monotonicity: the row order is D_raw (family / row depth), not the certified depth on
                    # this box; certify the next rows while they could still beat the certified best (Phase 2b's 0.992
                    # rule), at most PHASE2A_EXTRA of them (test_p2_p5: rw_h30 41.47 ranked above rw_h25 41.58 at 5e6)
                    if n_extra >= PHASE2A_EXTRA or float(d_raw_c) < float(best_atlas_cert["D_cert"]) * 0.992:
                        break
                    n_extra += 1
                if n_refused and (n_refused > PHASE2A_FALLBACK or time.time() > cert_deadline):
                    break   # the fallback after refused rows is bounded: at most PHASE2A_FALLBACK further rows, never past the deadline
                ev = atlas_ad.evaluate(
                    s, budget, box, data_layout, table,
                    objective=objective, alpha=alpha, p_det=p_det, max_ram_bytes=max_ram_bytes,
                    rank_only=False,
                )
                # A measured-only plan (uncertified caps) cannot be certified below; choosing it as the shape's
                # best row dropped the whole shape (1e21: n4-cert-116 refused, n4-cert-044 never tried -> mtf D 75)
                if ev and ev["feas"] and ((ev.get("plan") or {}).get("meta") or {}).get("planfix", {}).get("uncertified"):
                    continue
                if ev and ev["feas"] and not _tb.children_reach_ok(ev["plan"]):
                    continue    # not executable (int32 children reach, bank.c region_cbox): next row of the shape
                if not (ev and ev["feas"]):
                    continue
                res0 = _shapes.stage0_resolution(ev["plan"])   # unresolved stage-0 bank -> not certified
                if res0 is not None and res0 < _shapes.RESOLUTION_MIN:
                    n_refused += 1
                    continue
                try:
                    D_c, cost_c, cert_doc = atlas_ad.certify(s, ev["plan"], box, data_layout, table,
                                                             objective=objective, alpha=alpha, p_det=p_det)
                except Exception:  # noqa: BLE001  (a refused candidate falls through to the next row of the shape)
                    n_refused += 1
                    continue
                if cost_c > float(budget) * (1.0 + 1e-9):
                    if best_atlas_cert is None:
                        break   # as main: the shape's best feasible row does not fit -> next shape (no row walk)
                    continue
                cand_c = {
                    "shape": sh, "D_cert": float(D_c), "D_search_cal": float(ev["D_cal"]),
                    "cost_cert": float(cost_c), "ram_bytes": int(ev["ram_bytes"]),
                    "T_read": float(ev["T_read"]), "T_0": float(ev["T0"]), "T_K": float(ev["TK"]),
                    "label": f"atlas:{ev['label']}", "ev": ev, "plan": ev["plan"], "cert": cert_doc,
                }
                if best_atlas_cert is None:
                    best_atlas_cert = cand_c
                    all_cert.append(cand_c)
                    best_cert_d = max(best_cert_d, _score(sh, D_c))
                    if first_only or (xr_topk > 1 and sh not in ("sc_bcc", "coherent_prefix")):
                        break
                    continue
                if extra_mode:
                    if (cand_c["D_cert"], -cand_c["cost_cert"]) > (best_atlas_cert["D_cert"], -best_atlas_cert["cost_cert"]):
                        all_cert[all_cert.index(best_atlas_cert)] = cand_c
                        best_atlas_cert = cand_c
                        best_cert_d = max(best_cert_d, _score(sh, D_c))
                    continue
                # knob exec_res_topk: the next feasible rows of the shape become exec_res candidates (a
                # lower-D row can certify deeper with an executor-resolution variant than the winner does)
                xr_extra.append(cand_c)
                if sum(1 for c in xr_extra if c["shape"] == sh) >= xr_topk - 1:
                    break

    # Phase 2b: certify top global SA candidates in descending D_cal order (skipping dominated shapes)
    raw_cands.sort(key=lambda item: (-_score(item[0], item[1]["D_cal"]), float(item[1]["cost"])))
    max_cert_evals = 1 if time_limit_s <= 20 else 3
    cert_tries = 0
    uncached_slow = 0
    live_slow_shapes = set()
    for sh, ev in raw_cands:
        if all_cert and (cert_tries >= max_cert_evals or time.time() > cert_deadline or _score(sh, ev["D_cal"]) < best_cert_d * 0.992):
            break
        # Avoid starting a slow uncached N2/N3/N4 arb/mpmath certification unless SA found a candidate
        # projected to genuinely beat best_cert_d and enough time budget remains for that certifier.
        # (N1 live/rec candidates on fdmt_subcoh_zoom certify in <0.5 s and must never be treated as slow N2.)
        spec_ev = ev.get("spec")
        is_n1_spec = isinstance(spec_ev, dict) and ("n1_live" in spec_ev or "n1_rec" in spec_ev)
        is_uncached_slow = False
        if all_cert and sh in ("fdmt_subcoh_zoom", "mtf", "sc_bcc") and not is_n1_spec:
            rem_s = (t_start + float(time_limit_s)) - time.time()
            cached_hit = (
                _shapes.is_reference_box(box, data_layout)
                and _adapters._lookup_certified_atlas_params(sh, spec_ev, table["name"]) is not None
            )
            if not cached_hit:
                if sh in live_slow_shapes:
                    # raw_cands is descending in D_cal: once a shape's #1 SA winner has live-certified,
                    # skip redundant lower-D_cal live certifications for the same shape.
                    continue
                is_uncached_slow = True
                if sh == "mtf":
                    # Empirical N3 cert times: L<=7: 10-20s, L=8: 13-30s, L=9: 47s (cs_R==0) / ~95s (cs_R>0), L>=10: 120s+
                    lt = int((spec_ev or {}).get("L_tree", 8))
                    cs_r = int((spec_ev or {}).get("cs_R", 0))
                    if lt <= 7:
                        est_cert_s, slow_w = 22.0, 0.5
                    elif lt == 8:
                        est_cert_s, slow_w = 35.0, 0.75
                    elif lt == 9:
                        est_cert_s, slow_w = (65.0 if cs_r == 0 else 110.0), 1.0
                    else:
                        est_cert_s, slow_w = 120.0, 1.0
                    min_gain = 1.003
                elif sh == "fdmt_subcoh_zoom":
                    # Empirical N2 cert times (n2_design.py exact_conv for M0<=128, fast bound for 256..512):
                    # M0<=32: 8-11s; M0==64: 24s (L_fdd=1, Js>=3) up to 139s (L_fdd>1 or Js<=2);
                    # M0==128: ~104s; M0 in (256,512): 5-11s; M0>=1024: ~140s
                    lt = int((spec_ev or {}).get("L_tree", 6))
                    m0_n2 = int((spec_ev or {}).get("G_inc", 1)) * (1 << max(0, lt))
                    lfdd = int((spec_ev or {}).get("L_fdd", 1))
                    js_n2 = int((spec_ev or {}).get("Js", 3))
                    if m0_n2 <= 32:
                        est_cert_s, slow_w = 16.0 * max(1, lfdd), 0.5
                    elif m0_n2 <= 64:
                        est_cert_s = (35.0 if (lfdd <= 1 and js_n2 >= 3) else 110.0)
                        slow_w = 0.75 if est_cert_s <= 40.0 else 1.0
                    elif m0_n2 <= 128:
                        est_cert_s, slow_w = 125.0, 1.0
                    elif m0_n2 <= 512:
                        est_cert_s, slow_w = 20.0, 0.5
                    else:
                        est_cert_s, slow_w = 150.0, 1.0
                    min_gain = 1.004
                else:  # sc_bcc (N4 400-pt Riemann + 50-digit mpmath: ~10-35s; certify often exceeds D_cal by +0.2-0.5%)
                    est_cert_s = 35.0
                    min_gain = 0.996
                    slow_w = 0.5
                if _score(sh, ev["D_cal"]) <= best_cert_d * min_gain:
                    continue
                if rem_s < est_cert_s or (time_limit_s <= 120 and uncached_slow + slow_w > 1.5 + 1e-9):
                    continue
        try:
            res_c = _certify_candidate(sh, ev, budget, box, data_layout, table, objective, alpha, p_det, max_ram_bytes)
            cert_tries += 1
            if is_uncached_slow:
                uncached_slow += slow_w
            if res_c is not None:
                if is_uncached_slow:
                    live_slow_shapes.add(sh)
                all_cert.append(res_c)
                best_cert_d = max(best_cert_d, _score(sh, res_c["D_cert"]))
        except Exception:
            continue

    short_log = None
    if short:
        # short spans, (b) + (c): conforming certificates for every candidate, plus single-stage coherent designs
        kept, recert = [], []
        for c in all_cert:
            c2 = _short_recertify(c, data_layout, table, objective, alpha, p_det, budget)
            if c2 is not c or not stage0_conforms(c["plan"], c["cert"]):
                recert.append({"label": c["label"][:80], "D_adapter": float(c["D_cert"]),
                               "D_recert": None if c2 is None else float(c2["D_cert"]),
                               **({"kept": "no generic stage law (adapter certificate kept)"} if c2 is c else {})})
            if c2 is not None:
                kept.append(c2)
        all_cert = kept
        coh_log = []
        if no_delta and (shapes == "auto" or "sc_bcc" in active_shapes):
            coh, coh_log = _coherent_candidates(box, data_layout, budget, table, objective, alpha, p_det, max_ram_bytes)
            all_cert.extend(coh)
        short_log = {"span_s": _shapes.data_window_span(data_layout), "short_span_s": SHORT_SPAN_S,
                     "recertified": recert, "coherent": coh_log}

    if not all_cert:
        raise RuntimeError(
            f"no feasible certified plan found for budget={budget:.3e} ({objective}), "
            f"shapes={active_shapes}, max_ram_bytes={max_ram_bytes}"
        )

    # Winner: highest certified depth D_P (rank="measured": highest calibrated D90_pred), tie-break by lowest cost.
    # Proven certificates first: a best-effort value (a fidelity record marks the certificate unproven; report mode keeps
    # such values, enforce mode refuses them) never outranks a proven candidate; it wins only when no proven candidate
    # fits the budget, and the report then flags it (certificate_proven False).
    for c in all_cert:
        c["proven"] = cert_proven(c.get("cert"))
    cert_pick = min(all_cert, key=lambda x: (not x["proven"], -x["D_cert"], x["cost_cert"]))
    if rank == "measured":
        for c in all_cert:
            c["depth_pred"] = _depth.predict(c["shape"], c["D_cert"], depth_cal)
        all_cert.sort(key=lambda x: (not x["proven"], -x["depth_pred"]["D90_pred"], x["cost_cert"]))
    else:
        all_cert.sort(key=lambda x: (not x["proven"], -x["D_cert"], x["cost_cert"]))
    winner = all_cert[0]
    plan_doc = winner["plan"]
    cert_doc = winner["cert"]

    # Stage-threshold re-balancing (knob "rebalance", planner_rebalance): an SC-BCC winner keeps its certified depth
    # and moves (q0, q1, mu0) (mode "q01") or all q_k, mu_k (mode "joint") to the cheapest wall-clock balance under
    # the price rows
    # on short spans the default re-balance is skipped (designs of < 1 core-s, 25-30 s of planning, and none of the
    # Joshi & Prix benchmark winners was re-balanced); an explicit knobs["rebalance"] still runs it
    rb_short_ok = not short or "rebalance" in (knobs or {})
    rb_over_cands = []
    if _rebalance_enabled(knobs, objective, table) and rb_short_ok:
        rb_mode = _rebalance_mode(knobs, (winner.get("plan") or {}).get("box"))
        if winner["shape"] == "sc_bcc":
            rect_s = bool(isinstance(box, dict) and box.get("rect_at_fmax") == "per_tile" and rb_mode == "joint")
            rb = _rebalance_winner(winner, box, data_layout, table, objective, alpha, p_det, max_ram_bytes, budget,
                                   mode=rb_mode, rect_search=rect_s,
                                   maxfev=_rebalance_maxfev(time_limit_s, 250 if rect_s else None))
            if rb is not None and short:
                # short spans: the re-balanced plan keeps the winner only with a conforming certificate at its depth
                c_rb = _short_recertify(dict(winner, plan=rb["plan"], cert=rb["cert"], cost_cert=rb["cost_cert"]),
                                        data_layout, table, objective, alpha, p_det, budget)
                if c_rb is None or float(c_rb["cert"]["power"]["D_P"]) < float(winner["D_cert"]) - 1e-9:
                    rb = None
                else:
                    rb = {"plan": c_rb["plan"], "cert": c_rb["cert"], "cost_cert": c_rb["cost_cert"], "spec": rb["spec"]}
            if rb is not None:
                plan_doc, cert_doc = rb["plan"], rb["cert"]
                winner.update(plan=plan_doc, cert=cert_doc, cost_cert=rb["cost_cert"],
                              D_cert=float(cert_doc["power"]["D_P"]),
                              ev=dict(winner["ev"], spec=rb["spec"]))
        # Over-budget SC-BCC candidate rebalancing (when sufficient time remains, or explicitly requested)
        # opt-in (knobs["rebalance_over"]); default off keeps the default planner path unchanged
        rebal_over_on = bool((knobs or {}).get("rebalance_over", False)) and not short
        if rebal_over_on and "sc_bcc" in active_shapes and time.time() < cert_deadline:
            use_xr = bool((knobs or {}).get("exec_res"))
            rb_bud = float((knobs or {}).get("exec_res_budget") or budget) if use_xr else float(budget)
            sc_best = max((c["D_cert"] for c in all_cert if c.get("shape") == "sc_bcc"), default=0.0)
            over_k = int((knobs or {}).get("rebalance_over_k", 3) or 3)
            rb_over_cands = _rebalance_over_budget(
                atlas, time_costs, rb_bud, box, data_layout, table, objective, alpha, p_det, max_ram_bytes,
                knobs, rb_mode, sc_best if not use_xr else max(sc_best, float(winner["D_cert"])),
                use_exec_res=use_xr, deadline=cert_deadline, max_over=over_k,
            )
            for oc in rb_over_cands:
                all_cert.append(oc)
                if not use_xr and (oc["D_cert"] > float(winner["D_cert"]) + 1e-9 or
                                   (abs(oc["D_cert"] - float(winner["D_cert"])) <= 1e-9 and
                                    oc["cost_cert"] < float(winner["cost_cert"]))):
                    winner = oc
                    plan_doc, cert_doc = winner["plan"], winner["cert"]

    # opt-in knob "joint_tg" (default False): intermediate (T_k/G_k + q_k) ladder re-optimisation
    if _joint_tg_enabled(knobs, objective) and winner["shape"] == "sc_bcc" and not short:
        from . import planner_rebalance_tg as _rtg
        from . import price_rows as _pr_tg
        _spec_tg = (winner.get("ev") or {}).get("spec") or {}
        _row_tg = _spec_tg.get("atlas_row")
        if isinstance(_row_tg, dict) and isinstance(_row_tg.get("params"), dict) and "Tp_d" in _row_tg["params"]:
            _rows_tg = table.get("price_rows") if isinstance(table, dict) and table.get("price_rows") else _pr_tg.load_named("r77")
            _D_tg = float(winner["cert"]["power"]["D_P"])
            _res_tg = _rtg.rebalance_scbcc_tg(
                _row_tg["params"], _D_tg, table, _rows_tg, box=box, data_layout=data_layout,
                alpha=alpha, p_det=p_det, tile=plan_doc["prep"].get("tile"),
                max_ram_bytes=max_ram_bytes, ref_plan=plan_doc,
            )
            if _res_tg is not None:
                _row2 = copy.deepcopy(_row_tg)
                _row2.pop("plan", None); _row2.pop("cert", None)
                _row2.update(params=_res_tg["params"], D=float(_res_tg["D_row"]), _mutated=True,
                             id=f"{_row_tg['id']}+joint_tg")
                _np = _res_tg["plan"]
                _np.setdefault("meta", {})["joint_tg"] = {
                    "atlas_id": _row_tg["id"], "tg_tag": _res_tg["tg_tag"], "gain_pred": _res_tg["gain_pred"]}
                _ad_tg = _adapters.get_adapter("sc_bcc")
                try:
                    _Dc, _cc, _cd = _ad_tg.certify({"atlas_row": _row2}, _np, box, data_layout, table,
                                                   objective=objective, alpha=alpha, p_det=p_det)
                    if float(_Dc) >= _D_tg - 1e-9 and float(_cc) <= float(budget) * (1.0 + 1e-9):
                        plan_doc, cert_doc = _np, _cd
                        winner.update(plan=plan_doc, cert=cert_doc, cost_cert=float(_cc), D_cert=float(_Dc))
                except (ValueError, KeyError, RuntimeError):
                    pass

    # knob "exec_res": executor-resolution variants of SC-BCC / coherent_prefix candidates (coarse sub-bin
    # shift, coarse / fine P and fd-column multipliers), re-certified under C-4 + subbin_avg/1+2 and priced per kernel
    # (price rows "r77") or with measured A/B factors (planner_execres), within knobs["exec_res_budget"] (default: the budget).
    # Candidate-loop pre-screen (pure float, 0 arb calls) ranks all feasible rows by projected exec_res depth so low-P
    # rows with large exec_res upside are never buried behind higher-P base rows. Off by default (bit-identical).
    xr_factor = 1.0
    if (knobs or {}).get("exec_res"):
        from . import planner_execres as _xr
        xr_budget = float((knobs or {}).get("exec_res_budget") or budget)
        xr_grid = (knobs or {}).get("exec_res")
        # Collect candidate pool: winner, best sc_bcc, over-budget rebalanced candidates, xr_extra, PLUS fast
        # float-prescreened top feasible atlas rows across sc_bcc / coherent_prefix
        cands = []
        seen_ids = set()

        def _add_xr_cand(c_obj):
            cid = ((c_obj.get("ev") or {}).get("spec") or {}).get("atlas_row", {}).get("id") or id(c_obj)
            if cid not in seen_ids:
                seen_ids.add(cid)
                cands.append(c_obj)

        if winner["shape"] in ("sc_bcc", "coherent_prefix"):
            _add_xr_cand(winner)
        for oc in rb_over_cands:
            _add_xr_cand(oc)
        alt = [c for c in all_cert if c is not winner and c.get("shape") == "sc_bcc"]
        if winner["shape"] != "sc_bcc" and alt:
            _add_xr_cand(max(alt, key=lambda c: (c["D_cert"], -c["cost_cert"])))
        # Fast float pre-screen across all feasible certified sc_bcc / coherent_prefix atlas rows
        prescreen_k = max(8, int(xr_topk))
        pre_entries = []
        for sh_x in ("sc_bcc", "coherent_prefix"):
            if sh_x not in active_shapes:
                continue
            ad_x = _adapters.AtlasShapeAdapter(sh_x)
            sh_rows = [r for r in atlas if r.get("shape") == sh_x and r.get("certified")
                       and _atlas.row_executable(r) and r["id"] not in seen_ids]
            # Filter quickly using time_costs when available
            if time_costs:
                feas_r = [(float((r.get("recert") or {}).get("D_fam") or r["D"]), float(time_costs[r["id"]][0]), r)
                          for r in sh_rows if r["id"] in time_costs and float(time_costs[r["id"]][0]) <= xr_budget * 1.02]
            else:
                feas_r = [(float((r.get("recert") or {}).get("D_fam") or r["D"]), float(r.get("C_incl", 0.0)), r)
                          for r in sh_rows]
            if not feas_r:
                continue
            max_df = max(t[0] for t in feas_r)
            # Keep rows whose D_fam could realistically compete (within 15% of the deepest feasible row)
            feas_r = [t for t in feas_r if t[0] >= max_df * 0.85]
            feas_r.sort(key=lambda t: (-t[0], t[1]))
            for df, _, r in feas_r[:60]:
                ev_r = ad_x.evaluate({"atlas_row": r}, xr_budget, box, data_layout, table, objective=objective,
                                     alpha=alpha, p_det=p_det, max_ram_bytes=max_ram_bytes, rank_only=True)
                if not ev_r or not ev_r.get("feas"):
                    continue
                if knobs and _sa._knob_penalty(ev_r, knobs) > 0:
                    continue
                pre_entries.append({"shape": sh_x, "row": r, "plan": ev_r["plan"], "D_fam": df, "ad": ad_x})
        if pre_entries:
            shortlisted = _xr.prescreen_candidates(
                pre_entries, xr_budget, table, objective, max_ram_bytes=max_ram_bytes,
                grid=xr_grid if isinstance(xr_grid, dict) else None, p_det=p_det, top_k=prescreen_k,
            )
            for ent in shortlisted:
                if time.time() > cert_deadline and cands:
                    break
                r, ad_x, sh_x = ent["row"], ent["ad"], ent["shape"]
                ev_f = ad_x.evaluate({"atlas_row": r}, xr_budget, box, data_layout, table, objective=objective,
                                     alpha=alpha, p_det=p_det, max_ram_bytes=max_ram_bytes, rank_only=False)
                if not ev_f or not ev_f.get("feas"):
                    continue
                if ((ev_f.get("plan") or {}).get("meta") or {}).get("planfix", {}).get("uncertified"):
                    continue
                if not _tb.children_reach_ok(ev_f["plan"]):
                    continue
                res0 = _shapes.stage0_resolution(ev_f["plan"])
                if res0 is not None and res0 < _shapes.RESOLUTION_MIN:
                    continue
                try:
                    D_x, cost_x, cert_x = ad_x.certify({"atlas_row": r}, ev_f["plan"], box, data_layout, table,
                                                       objective=objective, alpha=alpha, p_det=p_det)
                except Exception:  # noqa: BLE001
                    continue
                if cost_x <= xr_budget * (1.0 + 1e-9):
                    _add_xr_cand({
                        "shape": sh_x, "D_cert": float(D_x), "D_search_cal": float(ev_f["D_cal"]),
                        "cost_cert": float(cost_x), "ram_bytes": int(ev_f["ram_bytes"]),
                        "T_read": float(ev_f["T_read"]), "T_0": float(ev_f["T0"]), "T_K": float(ev_f["TK"]),
                        "label": f"atlas:{ev_f['label']}", "ev": ev_f, "plan": ev_f["plan"], "cert": cert_x,
                    })
        if xr_extra:
            for c_ex in sorted(xr_extra, key=lambda c: (-c["D_cert"], c["cost_cert"]))[:2 * (xr_topk - 1)]:
                _add_xr_cand(c_ex)
        best_xr = None
        d_best_so_far = float(winner["D_cert"])
        for c in cands:
            xr = _exec_res_winner(c, xr_grid, xr_budget, box, data_layout, table, objective,
                                  alpha, p_det, max_ram_bytes, d_floor=d_best_so_far)
            if xr is not None and xr["D_cert"] > float(winner["D_cert"]) + 1e-9 and \
                    (best_xr is None or (xr["D_cert"], -xr["cost_cert"]) > (best_xr[1]["D_cert"], -best_xr[1]["cost_cert"])):
                best_xr = (c, xr)
                d_best_so_far = max(d_best_so_far, xr["D_cert"])
        if best_xr is not None:
            c, xr = best_xr
            if c is not winner:
                winner = dict(c)
            winner.update(xr)
            plan_doc, cert_doc = winner["plan"], winner["cert"]
            xr_factor = float(((plan_doc.get("meta") or {}).get("exec_res") or {}).get("price_factor") or 1.0)
            budget = xr_budget
            # Post-exec_res rebalance: the exec_res variant changes stage sigma_e and per-kernel costs (P, cols,
            # q0 stride class), and alt / exec_res_topk rows were never rebalanced. Rebalance while keeping the
            # exec_res provider fields at the variant's certified depth.
            if _rebalance_enabled(knobs, objective, table) and winner["shape"] == "sc_bcc" and rb_short_ok:
                rb_xr = _rebalance_winner(winner, box, data_layout, table, objective, alpha, p_det, max_ram_bytes,
                                          budget, mode=_rebalance_mode(knobs, (winner.get("plan") or {}).get("box")))
                if rb_xr is not None and short:
                    c_rb = _short_recertify(dict(winner, plan=rb_xr["plan"], cert=rb_xr["cert"], cost_cert=rb_xr["cost_cert"]),
                                            data_layout, table, objective, alpha, p_det, budget)
                    if c_rb is None or float(c_rb["cert"]["power"]["D_P"]) < float(winner["D_cert"]) - 1e-9:
                        rb_xr = None
                    else:
                        rb_xr = {"plan": c_rb["plan"], "cert": c_rb["cert"], "cost_cert": c_rb["cost_cert"]}
                if rb_xr is not None:
                    plan_doc, cert_doc = rb_xr["plan"], rb_xr["cert"]
                    winner.update(plan=plan_doc, cert=cert_doc, cost_cert=rb_xr["cost_cert"],
                                  D_cert=float(cert_doc["power"]["D_P"]))

    # P2 EXACT tile-width polish + variant/impl selection: pick L2/L3-cache-optimal tile width (wall objectives)
    # and cheapest registered EXACT (variant, impl, device) per pass/spectra/stage
    if _adapters.is_wall_objective(objective) and _prices.table_has_kernels(table) and not gpu_dev:
        plan_doc, cert_doc = _optimize_wall_tile_width(plan_doc, cert_doc, table, objective, max_ram_bytes=max_ram_bytes)
        wc_t = _prices.plan_wall_cost(plan_doc, table, objective=objective, pick_variants=False, best_exact=True)
        new_t_cost = (wc_t["wall_8t_s_raw"] if objective == "wall_8t" else wc_t["core_s_raw"]) * xr_factor
        if new_t_cost <= float(budget) * (1.0 + 1e-9):
            winner["cost_cert"] = float(new_t_cost)

    variant_choice = {}
    if _prices.table_has_kernels(table):
        wc_var = _prices.plan_wall_cost(plan_doc, table, objective=objective, pick_variants=True,
                                        allow_approximate=bool(allow_approximate))
        if wc_var.get("variant_choice"):
            plan_doc, cert_doc, variant_choice, applied = _apply_variant_choice(
                plan_doc, cert_doc, wc_var, data_layout, alpha, p_det, table
            )
            if applied and _adapters.is_wall_objective(objective):
                new_cost = (wc_var["wall_8t_s_raw"] if objective == "wall_8t" else wc_var["core_s_raw"]) * xr_factor
                if new_cost <= float(budget) * (1.0 + 1e-9):
                    winner["cost_cert"] = float(new_cost)

    # the winner reads its best window (window_select) when the data layout gives the SFT times
    plan_doc, cert_doc, ws_cost, ws_log = _window_select_winner(
        winner, plan_doc, cert_doc, win_layout, win_kind, win_mode, box, data_layout, table, objective, alpha, p_det,
        max_ram_bytes, budget)
    if ws_cost is not None:
        winner["cost_cert"] = float(ws_cost)

    gpu_block = None
    if gpu_dev:   # device planning: the winner runs at its cheapest device tiling
        _spec_g = (winner.get("ev") or {}).get("spec")

        def _recert_g(p_new):
            if not isinstance(_spec_g, dict):
                raise ValueError("winner has no adapter spec")
            ad_g = _adapters.get_adapter(winner["shape"]) if "atlas_row" not in _spec_g else \
                _adapters.AtlasShapeAdapter(winner["shape"])
            d_g, _c, cd_g = ad_g.certify(_spec_g, p_new, box, data_layout, table, objective=objective, alpha=alpha,
                                         p_det=p_det)
            return float(d_g), cd_g
        plan_doc, cert_doc, gpu_block = _gpu_device_tiling(plan_doc, cert_doc, gpu_dev, recertify=_recert_g)

    measured_block = None
    if rank == "measured":
        pred = _depth.predict(winner["shape"], float(cert_doc["power"]["D_P"]), depth_cal)
        pick_pred = cert_pick.get("depth_pred") or _depth.predict(cert_pick["shape"], cert_pick["D_cert"], depth_cal)
        measured_block = {
            "rank": "measured", "calibration": pred["calibration"], "family": pred["family"],
            "D_cert": pred["D_cert"], "D90_pred": round(pred["D90_pred"], 6), "ratio": round(pred["ratio"], 6),
            "sigma_ln": pred["sigma_ln"], "calibrated": pred["calibrated"], "extrapolated": pred["extrapolated"],
            "certified_pick": {"shape": cert_pick["shape"], "label": cert_pick["label"][:120],
                               "D_cert": float(cert_pick["D_cert"]), "cost_cert": float(cert_pick["cost_cert"]),
                               "D90_pred": round(pick_pred["D90_pred"], 6)},
            "same_as_certified_pick": cert_pick is winner,
        }
        measured_block["warnings"] = _depth.warn_if_unreliable(pred, [c["depth_pred"] for c in all_cert])
        doc_block = {k: v for k, v in measured_block.items() if k not in ("certified_pick", "warnings")}
        plan_doc = copy.deepcopy(plan_doc)
        plan_doc.setdefault("meta", {})["measured_depth"] = doc_block
        cert_doc = copy.deepcopy(cert_doc)
        cert_doc.setdefault("meta", {})["measured_depth"] = doc_block
        cert_doc["plan_sha256"] = _plan.sha256(plan_doc)

    # Final validation gate
    _plan.validate(plan_doc)
    _cert.validate(cert_doc)
    errs = _cert.check_against_plan(cert_doc, plan_doc)
    if errs:
        raise RuntimeError(f"winner failed cert.check_against_plan: {errs}")
    if not _tb.children_reach_ok(plan_doc):
        raise RuntimeError("winner exceeds the executor's int32 children-bank reach (twins_bank.children_reach)")

    # Build PlanReport
    wc = _prices.plan_wall_cost(plan_doc, table, objective=objective, pick_variants=False)
    est = wc["est"]
    arch_meta = _prices.table_metadata(table)
    cost_incl_b = float(cert_doc["cost"]["E0_b_incl"])
    cost_excl_b = float(cert_doc["cost"]["E0_b_excl"])
    if _prices.table_has_ns(table):
        core_s_raw = float(wc["core_s_raw"])
    else:
        b_per_ns = _prices.REFERENCE_BASELINE["b_per_ns_ref"] * float(arch_meta["ref_score"])
        core_s_raw = cost_incl_b / (b_per_ns * 1e9)
    scale8 = max(1.0, float(arch_meta["scale8"]))
    ref_score = max(1e-9, float(arch_meta["ref_score"]))
    core_s_norm = core_s_raw * ref_score
    wall_8t_s_raw = float(wc["wall_8t_s_raw"]) if _prices.table_has_ns(table) else (core_s_raw / scale8)
    wall_8t_s_norm = wall_8t_s_raw * ref_score
    b_time_consistency = _prices.check_b_time_consistency(cost_incl_b, core_s_raw, table)

    profiles = {}
    if compute_profiles and (time.time() - t_start) < float(time_limit_s) * 0.85:
        profiles = _sa.profile_knobs(
            winner["shape"], winner["ev"], atlas, budget, box, data_layout, table,
            objective=objective, alpha=alpha, p_det=p_det, max_ram_bytes=max_ram_bytes,
            steps=min(40, max(10, sa_steps // 4)),
        )

    leaderboard = [
        {
            "shape": c["shape"], "D_cert": c["D_cert"], "cost_cert": c["cost_cert"],
            "T_read_d": round(c["T_read"] / _shapes.DAY, 4),
            "T_0_h": round(c["T_0"] / 3600.0, 4),
            "ram_bytes": c["ram_bytes"], "label": c["label"][:120], "proven": bool(c.get("proven", True)),
            **({"D90_pred": round(c["depth_pred"]["D90_pred"], 6)} if "depth_pred" in c else {}),
        }
        for c in all_cert[:10]
    ]

    report_doc = {
        "shape": winner["shape"],
        "budget": float(budget),
        "objective": objective,
        "price_set": table["name"],
        "pricing_mode": wc.get("pricing_mode", "scalar"),
        "variant_choice": variant_choice,
        "architecture": arch_meta,
        "D_cert": float(cert_doc["power"]["D_P"]),
        "certificate_proven": cert_proven(cert_doc),
        "cost_cert": float(winner["cost_cert"]),
        "cost_core_s": core_s_raw,
        "cost_core_s_norm": core_s_norm,
        "cost_wall_8t_s": wall_8t_s_raw,
        "cost_wall_8t_s_norm": wall_8t_s_norm,
        "cost_incl_b": cost_incl_b,
        "cost_excl_b": cost_excl_b,
        "b_time_consistency": b_time_consistency,
        "pass_b_per_sample": float(cert_doc["cost"]["pass_b_per_sample"]),
        "tiling_overhead": float(cert_doc["cost"].get("tiling_overhead", est["tiling_overhead"])),
        "wall_s_est": core_s_raw,
        "ram_bytes": int(_shapes.estimate_ram_bytes(plan_doc)),
        "max_ram_bytes": max_ram_bytes,
        "knobs": {
            "T_read": float(winner["T_read"]),
            "T_0": float(winner["T_0"]),
            "T_K": float(winner["T_K"]),
            "delta": int(plan_doc["stages"][0].get("wander", {}).get("delta", [0, 0])[0]),
        },
        "per_stage": est["per_stage"],
        "shapes_searched": active_shapes,
        "leaderboard": leaderboard,
        "knob_profiles": profiles,
        "cert_engine": cert_doc["numerics"]["engine"],
        "elapsed_s": round(time.time() - t_start, 3),
    }
    if short_log is not None:
        report_doc["short_span"] = short_log
    if ws_log.get("layout") is not None or win_mode != "auto":
        report_doc["window_select"] = ws_log
    if measured_block is not None:
        report_doc["rank"] = "measured"
        report_doc["measured_depth"] = measured_block
    if gpu_block is not None:
        report_doc["gpu"] = gpu_block
        report_doc["cost_cpu_core_s"] = float(wc.get("cpu_core_s_raw", float("nan")))
    return plan_doc, cert_doc, report_doc


def cli_plan(argv=None):
    """CLI handler for `vernier plan`."""
    ap = argparse.ArgumentParser(prog="vernier plan", description="Optimise and certify a Vernier search plan")
    ap.add_argument("--budget", type=float, required=True, help="Target budget (core_s, wall_8t seconds, or b ops)")
    ap.add_argument("--prices", default="paper-M2", help="Price table name or calibrated local JSON path (default: paper-M2)")
    ap.add_argument("--objective", default="core_s", choices=["core_s", "wall_8t", "wall_s", "b_incl", "b_excl"])
    ap.add_argument("--shapes", default="auto", help="Comma-separated shapes or 'auto'")
    ap.add_argument("--alpha", type=float, default=0.01)
    ap.add_argument("--p-det", type=float, default=0.9)
    ap.add_argument("--max-ram-gb", type=float, default=None,
                    help="RAM limit per process (default: VERNIER_PLAN_MAX_RAM_GB or the 59 GiB reference; 0 = no limit)")
    ap.add_argument("--time-limit", type=float, default=120.0)
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--rank", default="certified", choices=list(_depth.RANKS),
                    help="Rank candidates by certified depth (default) or by calibrated measured depth D90_pred")
    ap.add_argument("--out-plan", default=None)
    ap.add_argument("--out-cert", default=None)
    ap.add_argument("--out-report", default=None)
    a = ap.parse_args(argv)

    sh = "auto" if a.shapes == "auto" else [x.strip() for x in a.shapes.split(",") if x.strip()]
    max_ram = (default_max_ram_bytes() if a.max_ram_gb is None else
               (None if a.max_ram_gb <= 0 else int(a.max_ram_gb * (1024 ** 3))))
    pdoc, cdoc, rdoc = plan(
        _shapes.REF_BOX, _shapes.REF_DATA_LAYOUT, a.budget,
        alpha=a.alpha, p_det=a.p_det, prices=a.prices, objective=a.objective,
        shapes=sh, max_ram_bytes=max_ram, time_limit_s=a.time_limit, n_workers=a.workers, rank=a.rank,
    )
    if a.out_plan:
        _plan.dump(pdoc, a.out_plan)
    if a.out_cert:
        with open(a.out_cert, "w") as f:
            json.dump(cdoc, f, indent=1)
            f.write("\n")
    if a.out_report:
        with open(a.out_report, "w") as f:
            json.dump(rdoc, f, indent=1)
            f.write("\n")
    print(json.dumps({
        "shape": rdoc["shape"],
        "objective": rdoc["objective"],
        "D_cert": rdoc["D_cert"],
        "cost_cert": rdoc["cost_cert"],
        "cost_core_s": rdoc["cost_core_s"],
        "cost_core_s_norm": rdoc["cost_core_s_norm"],
        "cost_wall_8t_s": rdoc["cost_wall_8t_s"],
        "cost_wall_8t_s_norm": rdoc["cost_wall_8t_s_norm"],
        "cost_incl_b": rdoc["cost_incl_b"],
        "b_time_flagged": rdoc["b_time_consistency"]["flagged"],
        "ref_cpu": rdoc["architecture"]["ref_cpu"],
        "ref_score": rdoc["architecture"]["ref_score"],
        "plan_sha256": _plan.sha256(pdoc),
        "elapsed_s": rdoc["elapsed_s"],
        **({"D90_pred": rdoc["measured_depth"]["D90_pred"],
            "calibration": rdoc["measured_depth"]["calibration"]} if "measured_depth" in rdoc else {}),
    }, indent=1))
    return 0


def _exec_res_winner(winner, grid, budget, box, data_layout, table, objective, alpha, p_det, max_ram_bytes, d_floor=0.0):
    """Best executor-resolution variant of the winner (planner_execres.search) within `budget`; None = keep it."""
    from . import planner_execres as _xr
    plan0 = winner["plan"]
    if not _xr.applicable(plan0):
        return None
    ad_obj = _adapters.get_adapter(winner["shape"])
    spec = (winner.get("ev") or {}).get("spec")
    per_k = _xr.rows_priced(plan0, table)
    row_rec = (spec or {}).get("atlas_row") or {}
    d_fam_cap = float((row_rec.get("recert") or {}).get("D_fam") or 0.0)
    if d_fam_cap > 0.0 and d_fam_cap < float(d_floor) - 0.5:
        return None

    def _ev(q):
        try:
            if q is plan0:
                return float(winner["D_cert"]), float(winner["cost_cert"]), (winner["cert"], _shapes.estimate_ram_bytes(q))
            v_m = (q.get("meta") or {}).get("exec_res") or {}
            # Under per-kernel row pricing, shift="none" with (pc,cc,pf)>1 is dominated by shift="coarse" at equal cost
            if per_k and v_m.get("shift") == "none":
                return None
            if max_ram_bytes is not None and _shapes.estimate_ram_bytes(q) > max_ram_bytes:
                _shapes.fit_tile_to_ram(q, max_ram_bytes)
            ram = _shapes.estimate_ram_bytes(q)
            if max_ram_bytes is not None and ram > max_ram_bytes:
                return None
            # Fast pre-check of cost before expensive arb certification
            c_pre = float(_adapters._table_cost_of_plan(q, table, objective)[0])
            f_pre = 1.0 if per_k else float(v_m.get("price_factor") or 1.0)
            if c_pre * f_pre > float(budget) * (1.0 + 1e-9):
                return None
            # Fast float depth pre-check when we already have a strong floor to beat
            if d_floor > 0.0 and _xr.prescreen_depth(q, params=row_rec.get("params"), p_det=p_det) < float(d_floor) - 2.0:
                return None
            _plan.validate(q)
            D_c, cost_c, cert_c = ad_obj.certify(spec, q, box, data_layout, table, objective=objective, alpha=alpha,
                                                  p_det=p_det)
            return float(D_c), float(cost_c), (cert_c, ram)
        except Exception:  # noqa: BLE001  (a variant that does not certify is not offered)
            return None

    best = _xr.search(plan0, _ev, budget, grid=grid if isinstance(grid, dict) else None, per_kernel=per_k)
    if best is None or _xr.is_identity(best[4]):
        return None
    D_b, cost_b, q_b, (cert_b, ram_b), v_b = best
    if D_b <= float(winner["D_cert"]) + 1e-9:
        return None
    return {"plan": q_b, "cert": cert_b, "D_cert": D_b, "cost_cert": cost_b, "ram_bytes": int(ram_b),
            "label": (winner.get("label", "") + f" | exec_res {_xr.key(v_b)}")[:240]}
