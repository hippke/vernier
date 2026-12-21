# SPDX-License-Identifier: GPL-3.0-or-later
"""Planner: multi-stage search optimiser for Vernier.

plan(box, data_layout, budget) -> (plan dict, certificate dict, plan report dict). Ladder shapes x knobs
(T_read, T_0, T_K, delta), simulated annealing warm-started from the atlas (733 certified rows),
top designs certified by vernier.cert.certify; objectives b_incl (paper convention) or wall_s (calibrated host).
"""
import argparse
import concurrent.futures
import copy
import json
import logging
import math
import time
from collections.abc import Mapping, Sequence

from . import cert as _cert
from . import plan as _plan
from . import planner_adapters as _adapters
from . import planner_atlas as _atlas
from . import planner_sa as _sa
from . import planner_shapes as _shapes
from . import prices as _prices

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
            pass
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
    if time_costs and _adapters.is_wall_objective(objective):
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
    atlas = _atlas.load_atlas(atlas_path)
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


def _optimize_wall_tile_width(plan_doc, cert_doc, table, objective, max_ram_bytes=None):
    """EXACT post-selection tile-width polish under wall-clock objectives with P2 kernel prices.

    `tile.df_hz` and `dechirp` do not alter certified depth `D_cert` or thresholds; choosing L2/L3-cache-friendly
    tiles (accounting for the true Doppler/spin-down `band_hz` halo) avoids single-tile DRAM thrashing (~2.5x).
    """
    box = plan_doc["box"]
    B = _shapes.box_bandwidth(box)
    if B <= 2.0:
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
):
    """Optimise and certify a Vernier search ladder for `(box, data_layout, budget)`.

    Default objective is measured single-thread wall-clock time (`core_s`, alias `wall_s`/`wall_1t`),
    with 8-thread wall-clock time (`wall_8t`) as the second wall-clock objective, and `b_incl` / `b_excl`
    retained for the RAM-model operation count (`b` is always computed alongside with a >2x consistency check).

    Returns `(plan_dict, cert_dict, report_dict)` where `plan_dict` validates against `vernier-plan/1`
    and `cert_dict` validates against `vernier-cert/1` and `cert.check_against_plan`.
    """
    t_start = time.time()
    if max_ram_bytes is _RAM_DEFAULT:   # Default to reference RAM limit unless the caller passes a value (None = no limit)
        max_ram_bytes = default_max_ram_bytes()
    _validate_plan_inputs(box, data_layout, budget, alpha, p_det, time_limit_s, shapes)
    if objective not in _adapters.VALID_OBJECTIVES:
        raise ValueError(
            f"unsupported objective {objective!r}; expected one of {_adapters.VALID_OBJECTIVES}"
        )

    table = _prices.resolve_table(prices)
    # fp16 default for the GPU planner:
    # with a price table that prices cuda kernels the planner may pick
    # APPROXIMATE cuda_*_fp16 impls (re-certified with twins.stage_fp16_rel_err); CPU-only tables stay EXACT.
    # An explicit allow_approximate=True / False overrides.
    if allow_approximate is None:
        allow_approximate = _prices.table_has_cuda(table)
    atlas = _atlas.load_atlas(atlas_path)
    time_costs = _adapters.time_price_atlas(
        atlas, box, data_layout, table, objective=objective, max_ram_bytes=max_ram_bytes,
    )
    active_shapes = _select_shapes(shapes, budget, box, objective, knobs, table=table, time_costs=time_costs)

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
    best_cert_d = 0.0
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
                if ev and ev["feas"]:
                    if knobs and _sa._knob_penalty(ev, knobs) > 0:
                        continue
                    feas_cands.append((ev["D_raw"], idx_s, s))
            if feas_cands:
                # Descending D_raw; preserve seed order on ties (identical to strict `>` scan)
                feas_cands.sort(key=lambda item: (-item[0], item[1]))
                shape_ranked.append((feas_cands[0][0], sh, atlas_ad, feas_cands))

        # Certify highest-D shapes first so time_limit_s always covers the strongest shapes first
        shape_ranked.sort(key=lambda item: -item[0])
        for _, sh, atlas_ad, feas_cands in shape_ranked:
            if all_cert and time.time() > cert_deadline:
                break
            best_atlas = None
            for _, _, s in feas_cands:
                if all_cert and time.time() > cert_deadline:
                    break
                ev = atlas_ad.evaluate(
                    s, budget, box, data_layout, table,
                    objective=objective, alpha=alpha, p_det=p_det, max_ram_bytes=max_ram_bytes,
                    rank_only=False,
                )
                # A measured-only plan (uncertified caps) cannot be certified below; choosing it as the shape's
                # best row dropped the whole shape (1e21: n4-cert-116 refused, n4-cert-044 never tried -> mtf D 75)
                if ev and ev["feas"] and ((ev.get("plan") or {}).get("meta") or {}).get("planfix", {}).get("uncertified"):
                    continue
                if ev and ev["feas"]:
                    best_atlas = (ev, s)
                    break
            if best_atlas is not None:
                ev, s = best_atlas
                res0 = _shapes.stage0_resolution(ev["plan"])   # unresolved stage-0 bank -> not certified
                if res0 is not None and res0 < _shapes.RESOLUTION_MIN:
                    continue
                try:
                    D_c, cost_c, cert_doc = atlas_ad.certify(s, ev["plan"], box, data_layout, table, objective=objective, alpha=alpha, p_det=p_det)
                    if cost_c <= float(budget) * (1.0 + 1e-9):
                        all_cert.append({
                            "shape": sh, "D_cert": float(D_c), "D_search_cal": float(ev["D_cal"]),
                            "cost_cert": float(cost_c), "ram_bytes": int(ev["ram_bytes"]),
                            "T_read": float(ev["T_read"]), "T_0": float(ev["T0"]), "T_K": float(ev["TK"]),
                            "label": f"atlas:{ev['label']}", "ev": ev, "plan": ev["plan"], "cert": cert_doc,
                        })
                        best_cert_d = max(best_cert_d, float(D_c))
                except Exception:
                    pass

    # Phase 2b: certify top global SA candidates in descending D_cal order (skipping dominated shapes)
    raw_cands.sort(key=lambda item: (-float(item[1]["D_cal"]), float(item[1]["cost"])))
    max_cert_evals = 1 if time_limit_s <= 20 else 3
    cert_tries = 0
    uncached_slow = 0
    live_slow_shapes = set()
    for sh, ev in raw_cands:
        if all_cert and (cert_tries >= max_cert_evals or time.time() > cert_deadline or float(ev["D_cal"]) < best_cert_d * 0.992):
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
                if float(ev["D_cal"]) <= best_cert_d * min_gain:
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
                best_cert_d = max(best_cert_d, res_c["D_cert"])
        except Exception:
            continue

    if not all_cert:
        raise RuntimeError(
            f"no feasible certified plan found for budget={budget:.3e} ({objective}), "
            f"shapes={active_shapes}, max_ram_bytes={max_ram_bytes}"
        )

    # Winner: highest certified depth D_P, tie-break by lowest cost
    all_cert.sort(key=lambda x: (-x["D_cert"], x["cost_cert"]))
    winner = all_cert[0]
    plan_doc = winner["plan"]
    cert_doc = winner["cert"]

    # P2 EXACT tile-width polish + variant/impl selection: pick L2/L3-cache-optimal tile width (wall objectives)
    # and cheapest registered EXACT (variant, impl, device) per pass/spectra/stage
    if _adapters.is_wall_objective(objective) and _prices.table_has_kernels(table):
        plan_doc, cert_doc = _optimize_wall_tile_width(plan_doc, cert_doc, table, objective, max_ram_bytes=max_ram_bytes)
        wc_t = _prices.plan_wall_cost(plan_doc, table, objective=objective, pick_variants=False, best_exact=True)
        new_t_cost = wc_t["wall_8t_s_raw"] if objective == "wall_8t" else wc_t["core_s_raw"]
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
                new_cost = wc_var["wall_8t_s_raw"] if objective == "wall_8t" else wc_var["core_s_raw"]
                if new_cost <= float(budget) * (1.0 + 1e-9):
                    winner["cost_cert"] = float(new_cost)

    # Final validation gate
    _plan.validate(plan_doc)
    _cert.validate(cert_doc)
    errs = _cert.check_against_plan(cert_doc, plan_doc)
    if errs:
        raise RuntimeError(f"winner failed cert.check_against_plan: {errs}")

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
            "ram_bytes": c["ram_bytes"], "label": c["label"][:120],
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
        shapes=sh, max_ram_bytes=max_ram, time_limit_s=a.time_limit, n_workers=a.workers,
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
    }, indent=1))
    return 0
