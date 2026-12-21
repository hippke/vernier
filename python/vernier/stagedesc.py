# SPDX-License-Identifier: GPL-3.0-or-later
"""Derived, read-only stage description of a vernier-plan/1 document (STRUCT-PHI, ADVICE_STRUCTURE sect. 3 and 6.2).

Every stage is one of two merges on a tree of time intervals, evaluated in one of two ways, plus detection and
selection:

- merge: "coherent" (complex amplitudes of the halves are added, phase kept), "incoherent" (powers are added) or
  "tolerant" (incoherent with a max over +-delta cells, MAXPLUS_TRACK);
- evaluation: "shared" (all templates of the node's grid at once, reusing the halves: FFT, FDMT tree, van Herk running
  max, xfft over the frequency children of a parent) or "per_template" (terms gathered per template: direct sums);
- scope: "full" (the stage's whole bank in the tile) or "list" (children of the previous stage's survivors);
- T_from -> T_to: coherence time of the input (provider segment) and of the detection at this stage;
  L_from -> L_to: span before and after the stage;
- filter: the interpolation filter of the coherent merge (none, per-segment sub-bin shift, dib, h4, sc_a, d4,
  demodulation);
- detection: "provider" (spectra emit power) or "combiner" (spectra emit complex amplitudes);
- fill phi = n_k / M_k: templates actually evaluated at stage k (executor counter "template" = evaluated, after
  duplicate removal) over the cells M_k of the stage's grid in the tile. phi needs executor counters; without them it
  is None.

Nothing here changes a plan, the ABI or a price: the description is computed from existing plan fields (and optional
counters). Classification as in ADVICE_STRUCTURE.md "Mapping of today's names".
"""
import json

MERGE = {
    "INCOH_DIRECT": "incoherent",
    "INCOH_TREE": "incoherent",
    "MAXPLUS_TRACK": "tolerant",
    "COH_SEGCOMB": "coherent",
    "COH_DIRECT": "coherent",
}

# (kind, variant) -> evaluation. "auto" resolves in the C dispatcher; reported as "auto" (not classified).
_SHARED = {
    ("INCOH_TREE", "fdmt"), ("INCOH_TREE", "mc_fdmt"), ("INCOH_TREE", "cs_fdmt"),
    ("MAXPLUS_TRACK", "vanherk"),
    ("COH_SEGCOMB", "xfft"),
    ("COH_DIRECT", "span_fft"), ("COH_DIRECT", "zoom"),
}
_PER_TEMPLATE = {
    ("INCOH_DIRECT", "row"), ("INCOH_DIRECT", "blk64"), ("INCOH_DIRECT", "bcc"), ("INCOH_DIRECT", "child_batch"),
    ("MAXPLUS_TRACK", "naive"),
    ("COH_SEGCOMB", "rec"), ("COH_SEGCOMB", "sincos"), ("COH_SEGCOMB", "d4"),
    ("COH_DIRECT", "dft"),
}
# what is shared, for the shared variants
_SHARED_OVER = {
    "INCOH_TREE": "drift grid (FDMT tree)",
    "MAXPLUS_TRACK": "frequency cells (running max)",
    "COH_SEGCOMB": "frequency children of one parent (FFT across segments)",
    "COH_DIRECT": "frequency band (FFT / zoom)",
}
LEGEND = {
    ("incoherent", "shared"): "incoherent, shared (FDMT tree)",
    ("incoherent", "per_template"): "incoherent, per template (StackSlide sums)",
    ("coherent", "shared"): "coherent, shared (FFT, zoom)",
    ("coherent", "per_template"): "coherent, per template (segment merge)",
    ("tolerant", "shared"): "tolerant incoherent, shared (running max)",
    ("tolerant", "per_template"): "tolerant incoherent, per template",
}


def evaluation(kind, variant):
    v = variant or "auto"
    if (kind, v) in _SHARED:
        return "shared"
    if (kind, v) in _PER_TEMPLATE:
        return "per_template"
    return "auto"


def _filter(spec, comb):
    if comb.get("variant") == "d4":
        return "d4"
    k = spec["kind"]
    if k in ("dib", "h4"):
        return k
    if k == "sc_a":
        return "sc_a(R=%s)" % spec.get("sc_R", "auto")
    if k in ("fstat_seg", "coh_span"):
        return "demod"
    if k == "zoom":
        return "zoom"
    sh = spec.get("subbin_shift", "none")
    return "none" if sh in (None, "none") else "shift:%s" % sh


def _tile_extent(plan):
    from . import twins_bank as tb
    return tb.plan_tile_size(plan)


def grid_cells(plan, k, est=None, n_tiles=None):
    """Cells M_k of stage k's grid in one tile.

    fftgrid / rect_fmean: tile extent over the executor's bank steps (twins_bank.plan_bank_geom = plan.c derive),
    one cell in a dimension without a step. a3star and other lattices: the planner's full-bank count
    (planner_shapes.estimate_plan_units K_full) divided by the number of tiles. Returns (M_k, method)."""
    from . import twins_bank as tb
    from . import planner_shapes as ps
    st = plan["stages"][k]
    b = st["bank"]
    lk = b.get("lattice", b["kind"]) if b["kind"] == "children" else b["kind"]
    if lk in ("fftgrid", "rect_fmean"):
        g = tb.plan_bank_geom(plan, k)
        step = list(g["step"])
        if not step[0] > 0:
            step[0] = g["f_bin_hz"]
        ext = _tile_extent(plan)
        M = 1.0
        for d in range(3):
            if step[d] > 0 and ext[d] > 0:
                M *= max(1.0, ext[d] / step[d])
        return M, "geom"
    if est is None:
        est = ps.estimate_plan_units(plan)
    if n_tiles is None:
        n_tiles = ps._tile_band_components(plan)["n_tiles"]
    return float(est["per_stage"][k]["K_full"]) / max(1.0, float(n_tiles)), "planner_K_full"


def describe(plan, counters=None, with_cells=True):
    """Per-stage description (list of dicts). counters: optional executor counters of ONE tile of this plan, either the
    vernier.run tile 'counters' dict ({'stages': [{'units': {...}}, ...]}) or a list of per-stage evaluated counts."""
    specs = {s["id"]: s for s in plan["spectra"]}
    est = None
    n_tiles = None
    if with_cells:
        from . import planner_shapes as ps
        est = ps.estimate_plan_units(plan)
        n_tiles = ps._tile_band_components(plan)["n_tiles"]
    ev = None
    if counters is not None:
        if isinstance(counters, dict) and "stages" in counters:
            ev = [float(s["units"].get("template", 0.0)) for s in counters["stages"]]
        else:
            ev = [float(x) for x in counters]
    out = []
    prev_L = None
    for k, st in enumerate(plan["stages"]):
        c = st["combine"]
        sp = specs[st["spectra"]]
        b = st["bank"]
        kind, var = c["kind"], c.get("variant", "auto")
        merge = MERGE.get(kind, "unknown")
        if kind == "MAXPLUS_TRACK" and not (st.get("wander", {}).get("delta")):
            merge = "tolerant"
        evl = evaluation(kind, var)
        scope = "list" if (k > 0 and b["kind"] == "children") else "full"
        d = {
            "k": k,
            "kind": kind,
            "variant": var,
            "merge": merge,
            "evaluation": evl,
            "shared_over": _SHARED_OVER.get(kind) if evl == "shared" else None,
            "scope": scope,
            "T_from": float(sp["T_seg"]),
            "T_to": float(st["T"]),
            "L_from": float(prev_L) if prev_L is not None else float(sp["T_seg"]),
            "L_to": float(st["L"]),
            "N": int(st["N"]),
            "G": int(c.get("G", 1)) if kind == "COH_SEGCOMB" else None,
            "filter": _filter(sp, c),
            "detection": "provider" if sp.get("emit") == "power" else "combiner",
            "spectra": sp["id"],
            "bank": {x: b[x] for x in ("kind", "lattice", "enclosure", "win", "m_max", "mu") if x in b},
            "legend": LEGEND.get((merge, evl)),
            "cells_per_tile": None,
            "cells_method": None,
            "evaluated": None,
            "phi": None,
        }
        if with_cells:
            M, how = grid_cells(plan, k, est=est, n_tiles=n_tiles)
            d["cells_per_tile"], d["cells_method"] = M, how
            if ev is not None and k < len(ev):
                d["evaluated"] = ev[k]
                d["phi"] = ev[k] / M if M > 0 else None
        out.append(d)
        prev_L = st["L"]
    return out


def share_table(desc, stage_cost):
    """2 x 2 (+ tolerant) cost-share table: {(merge, evaluation, scope): share}. stage_cost: per-stage cost (any unit,
    same length as desc); prep/pass and spectra are left out (they are not merges of the tree)."""
    tot = float(sum(stage_cost)) or 1.0
    t = {}
    for d, c in zip(desc, stage_cost):
        key = "%s|%s|%s" % (d["merge"], d["evaluation"], d["scope"])
        t[key] = t.get(key, 0.0) + float(c) / tot
    return t


def format_table(desc):
    hdr = "k  merge       eval          scope  T_from->T_to [s]       L_from->L_to [s]       filter        det.      bank                    phi"
    rows = [hdr]
    for d in desc:
        bank = d["bank"].get("lattice", d["bank"]["kind"]) + ("/" + d["bank"]["kind"] if d["bank"]["kind"] == "children" else "")
        phi = "-" if d["phi"] is None else "%.3g" % d["phi"]
        rows.append("%-2d %-11s %-13s %-6s %9.0f->%-11.0f %10.0f->%-11.0f %-13s %-9s %-23s %s" % (
            d["k"], d["merge"], d["evaluation"], d["scope"], d["T_from"], d["T_to"], d["L_from"], d["L_to"],
            d["filter"], d["detection"], bank, phi))
    return "\n".join(rows)


def main(argv=None):
    import argparse
    ap = argparse.ArgumentParser(description="Derived read-only stage description of a vernier plan")
    ap.add_argument("plan")
    ap.add_argument("--counters", help="vernier.run result JSON with 'counters' (one tile) or a list of evaluated counts")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    plan = json.load(open(a.plan))
    cnt = None
    if a.counters:
        r = json.load(open(a.counters))
        cnt = r.get("counters", r) if isinstance(r, dict) else r
    desc = describe(plan, counters=cnt)
    if a.json:
        print(json.dumps(desc, indent=1))
    else:
        print(format_table(desc))


if __name__ == "__main__":
    main()
