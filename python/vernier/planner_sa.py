# SPDX-License-Identifier: GPL-3.0-or-later
"""Simulated annealing optimizer and knob-sensitivity profiler for Vernier planner.

Penalized band-pinned simulated annealing, extended with
hard RAM feasibility, top-K candidate tracking for pre-run certification, and +-41% knob profiling.
"""
import math
import random
import time

from . import planner_adapters as _adapters


def _knob_penalty(ev, knobs):
    """Compute soft-band penalty for pinned knobs (T_read, T_0, T_K, delta, r2)."""
    if not knobs:
        return 0.0
    pen = 0.0
    band = float(knobs.get("band", 1.25))
    lb = math.log(max(1.0001, band))
    if knobs.get("T_read") is not None and ev["T_read"] > 0:
        pen += max(0.0, abs(math.log(ev["T_read"] / float(knobs["T_read"]))) - lb)
    if knobs.get("T_0") is not None and ev["T0"] > 0:
        pen += max(0.0, abs(math.log(ev["T0"] / float(knobs["T_0"]))) - lb)
    if knobs.get("T_K") is not None and ev.get("TK", 0) > 0:
        pen += max(0.0, abs(math.log(ev["TK"] / float(knobs["T_K"]))) - lb)
    if knobs.get("delta") is not None:
        ev_delta = int(ev.get("plan", {}).get("stages", [{}])[0].get("wander", {}).get("delta", [0, 0])[0])
        if ev_delta != int(knobs["delta"]):
            pen += 10.0 * abs(ev_delta - int(knobs["delta"]))
    if knobs.get("r2") and ev.get("L0") is not None and ev["L0"] < 0.5 * ev["T_read"] * 0.999:
        pen += math.log(0.5 * ev["T_read"] / max(1.0, ev["L0"])) + 0.05
    return pen


def _sa_objective(ev, knobs, budget=None):
    if ev is None:
        return None
    pen = _knob_penalty(ev, knobs)
    if ev["feas"]:
        base = ev["D_cal"]
    elif (
        budget is not None
        and ev.get("ram_ok", True)
        and ev.get("D_cal", 0.0) > 0.0
        and float(ev.get("cost", 0.0)) > float(budget)
        and float(ev.get("cost", 0.0)) <= float(budget) * 1.5
    ):
        # Soft-ridge penalty for slight (<=1.5x) over-budget moves so SA can cross discrete ridges
        # (L_tree, nseg, stages) while remaining strictly maximized at cost == budget (feas=False
        # still prevents infeasible designs from ever entering best_pool).
        slope = max(35.0, 0.8 * float(ev["D_cal"]))
        base = float(ev["D_cal"]) - slope * math.log10(float(ev["cost"]) / float(budget))
    else:
        base = 10.0 * ev["D"]
    return base - 25.0 * pen, pen


def _spec_fingerprint(ev):
    return (
        round(float(ev["T_read"]), 1),
        round(float(ev["T0"]), 2),
        round(float(ev["cost"]), -2) if ev["cost"] > 1e4 else round(float(ev["cost"]), 4),
        ev.get("label", "")[:80],
    )


def search_shape(
    shape,
    atlas,
    budget,
    box,
    data_layout,
    table,
    *,
    objective="b_incl",
    alpha=0.01,
    p_det=0.9,
    knobs=None,
    max_ram_bytes=None,
    steps=180,
    seed=4711,
    top_k=3,
    time_limit_s=120.0,
    time_costs=None,
):
    """Run warm-started simulated annealing for a single ladder shape and return top_k feasible candidates."""
    t0 = time.time()
    deadline = t0 + max(1.0, float(time_limit_s))
    ad = _adapters.get_adapter(shape)
    pool = ad.seeds(atlas, budget, box, objective=objective, n=12, table=table, time_costs=time_costs)
    if knobs and (knobs.get("T_read") is not None or knobs.get("T_0") is not None or knobs.get("delta") is not None):
        snapped = [
            ad.snap(p, T_read=knobs.get("T_read"), T0=knobs.get("T_0"), T_K=knobs.get("T_K"), delta=knobs.get("delta"))
            for p in pool[:8]
        ]
        pool = pool + snapped

    # Inject wandering parameters if requested for delta_tracked
    if shape == "delta_tracked" and knobs:
        wq = float(knobs.get("wander_q", 0.0))
        jj = int(knobs.get("J", 0))
        dd = knobs.get("delta")
        for p in pool:
            if wq > 0:
                p["wander_q"] = wq
            if jj > 0:
                p["J"] = jj
            if dd is not None and int(dd) >= 1:
                p["delta"] = int(dd)

    scored = []
    best_pool = {}  # fingerprint -> (D_cal, ev, adapter)

    def record(ev, pen, adapter_obj):
        if ev is not None and ev["feas"] and pen == 0.0:
            fp = _spec_fingerprint(ev)
            prev = best_pool.get(fp)
            if prev is None or ev["D_cal"] > prev[0]:
                best_pool[fp] = (ev["D_cal"], ev, adapter_obj)

    for p in pool:
        if time.time() > deadline:
            break
        ev = ad.evaluate(p, budget, box, data_layout, table, objective=objective, alpha=alpha, p_det=p_det, max_ram_bytes=max_ram_bytes, rank_only=True)
        o = _sa_objective(ev, knobs, budget)
        if o is not None:
            scored.append((o[0], ev["spec"], ev, o[1]))
            record(ev, o[1], ad)

    # Run SA chains only for shapes with native parametric mutations in their feasible budget domain
    do_sa = (
        steps > 0
        and scored
        and isinstance(ad, _adapters.DeltaTrackedAdapter)
    )
    if do_sa:
        scored.sort(key=lambda x: -x[0])
        # Pick up to 3 basin-diverse starts in (log T_read, log T0) so SA explores distinct regimes
        starts = [scored[0]]
        for item in scored[1:]:
            if len(starts) >= 3:
                break
            ev_i = item[2]
            tr_i, t0_i = max(1.0, float(ev_i["T_read"])), max(1.0, float(ev_i["T0"]))
            if all(
                abs(math.log(tr_i / max(1.0, float(s[2]["T_read"])))) + abs(math.log(t0_i / max(1.0, float(s[2]["T0"])))) > 0.35
                for s in starts
            ):
                starts.append(item)
        for item in scored[1:]:
            if len(starts) >= 3:
                break
            if item not in starts:
                starts.append(item)
        nper = max(1, int(steps) // len(starts))
        polish_it = max(1, int(0.85 * nper))
        best_global = None
        t_sa_start = time.time()
        sa_rem = max(0.5, deadline - t_sa_start)
        for ci, (o0, p0, ev0, pen0) in enumerate(starts):
            chain_rng = random.Random(int(seed) + 1009 * ci)
            chain_deadline = min(deadline, t_sa_start + sa_rem * (ci + 1) / len(starts))
            cur_o, cur_p = o0, p0
            if ev0["feas"] and pen0 == 0.0 and (best_global is None or o0 > best_global[0]):
                best_global = (o0, p0)
            base_d = max(10.0, float(best_global[0]) if best_global is not None else float(ev0.get("D_cal", 10.0)))
            temp0 = max(0.35, min(2.0, 0.015 * base_d))
            temp_min = max(0.02, min(0.15, 0.001 * base_d))
            cool = (temp_min / temp0) ** (1.0 / max(1, polish_it))
            temp = temp0
            for it in range(nper):
                if time.time() > chain_deadline:
                    break
                if it == polish_it and best_global is not None:
                    cur_o, cur_p = best_global
                    temp = 0.0
                q = ad.mutate(cur_p, chain_rng)
                if it < polish_it and chain_rng.random() < 0.3:
                    q = ad.mutate(q, chain_rng)
                ev = ad.evaluate(q, budget, box, data_layout, table, objective=objective, alpha=alpha, p_det=p_det, max_ram_bytes=max_ram_bytes, rank_only=True)
                o = _sa_objective(ev, knobs, budget)
                if o is None:
                    continue
                record(ev, o[1], ad)
                if ev["feas"] and o[1] == 0.0 and (best_global is None or o[0] > best_global[0]):
                    best_global = (o[0], ev["spec"])
                if o[0] > cur_o or (temp > 0.0 and chain_rng.random() < math.exp(max(-50.0, (o[0] - cur_o) / temp))):
                    cur_o, cur_p = o[0], ev["spec"]
                if it < polish_it:
                    temp = max(temp_min, temp * cool)
                    if it % 50 == 49 and best_global is not None and chain_rng.random() < 0.5:
                        cur_o, cur_p = best_global

    # Rank distinct feasible candidates
    ranked = sorted(best_pool.values(), key=lambda x: (-x[0], x[1]["cost"]))
    return [(ev, ad_obj) for _, ev, ad_obj in ranked[:top_k]]


def profile_knobs(
    shape,
    best_ev,
    atlas,
    budget,
    box,
    data_layout,
    table,
    *,
    objective="b_incl",
    alpha=0.01,
    p_det=0.9,
    max_ram_bytes=None,
    steps=40,
):
    """Evaluate +-41% (x0.71, x1.41) sensitivity of D to T_read and T_0 around the winning design."""
    base_D = float(best_ev["D_cal"])
    base_Tr = float(best_ev["T_read"])
    base_T0 = float(best_ev["T0"])
    if base_D <= 0 or base_Tr <= 0 or base_T0 <= 0:
        return {}
    out = {"T_read": {}, "T_0": {}}
    for knob_name, base_val in (("T_read", base_Tr), ("T_0", base_T0)):
        for fac_label, fac in (("x0.71", 0.7071), ("x1.41", 1.4142)):
            pin = {knob_name: base_val * fac, "band": 1.15}
            cands = search_shape(
                shape, atlas, budget, box, data_layout, table,
                objective=objective, alpha=alpha, p_det=p_det, knobs=pin,
                max_ram_bytes=max_ram_bytes, steps=steps, seed=4717, top_k=1, time_limit_s=5.0,
            )
            if cands:
                d_val = float(cands[0][0]["D_cal"])
                out[knob_name][fac_label] = {
                    "D": round(d_val, 3),
                    "rel_change_pct": round(100.0 * (d_val / base_D - 1.0), 2),
                }
            else:
                out[knob_name][fac_label] = None
    return out
