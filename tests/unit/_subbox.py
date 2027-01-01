#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Sub-box end-to-end runs: one real-executor run of a small piece of a plan's box.

A sub-box keeps the plan unchanged (stages, spectra, resampler, data span, sky) and only replaces the
search box by a piece of the plan's (rect_at_fmax) bounding box:
    f   in [f0, f0 + W']                       (one tile: prep.tile.df_hz = W')
    fd  in phi_fd  x  the plan's fd extent,  centred on the extent's centre   (explicit "range" rule)
    fdd in phi_fdd x  the plan's fdd extent, centred likewise
With phi_fd = phi_fdd = 1 the template density per Hz, the tile's de-chirp band term (dfd tau) and therefore the
per-tile spectra/pass edge costs are those of the real tile; only the tile width changes (an "f-slice").
The volume fraction of the full box is v = (W'/W_box) phi_fd phi_fdd.
"""
import copy


def box_extent(plan):
    """(lo, hi) of f, fd, fdd of the plan's bounding box (same rules as src/exec/tiles.c for rect boxes)."""
    b = plan["box"]
    f_lo, f_hi = float(b["f"][0]), float(b["f"][1])
    fd = b["fd"]
    if fd["rule"] == "range":
        fd_lo, fd_hi = float(fd["lo"]), float(fd["hi"])
    elif fd["rule"] == "age":
        fd_lo, fd_hi = -f_hi / float(fd["tau_s"]), 0.0
    else:
        raise ValueError(f"fd rule {fd['rule']}")
    fdd = b["fdd"]
    if fdd["rule"] == "range":
        fdd_lo, fdd_hi = float(fdd["lo"]), float(fdd["hi"])
    elif fdd["rule"] == "age":
        fdd_lo, fdd_hi = 0.0, float(fdd["k_hi"]) * f_hi / float(fdd["tau_s"]) ** 2
    else:
        raise ValueError(f"fdd rule {fdd['rule']}")
    if not b.get("rect_at_fmax", False) and (fd["rule"] == "age" or fdd["rule"] == "age"):
        raise ValueError("sub-boxes need a rect_at_fmax box (template density uniform in f)")
    return (f_lo, f_hi), (fd_lo, fd_hi), (fdd_lo, fdd_hi)


def derive(plan, f0, width_hz, phi_fd=1.0, phi_fdd=1.0):
    """Return (sub-box plan, volume fraction v)."""
    (f_lo, f_hi), (fd_lo, fd_hi), (fdd_lo, fdd_hi) = box_extent(plan)
    if not (f_lo <= f0 and f0 + width_hz <= f_hi + 1e-9):
        raise ValueError(f"slice [{f0}, {f0 + width_hz}] outside box f [{f_lo}, {f_hi}]")
    q = copy.deepcopy(plan)
    b = q["box"]
    b["f"] = [float(f0), float(f0 + width_hz)]
    if phi_fd >= 1.0:
        b["fd"] = {"rule": "range", "lo": fd_lo, "hi": fd_hi}
    else:
        c, h = 0.5 * (fd_lo + fd_hi), 0.5 * (fd_hi - fd_lo) * phi_fd
        b["fd"] = {"rule": "range", "lo": c - h, "hi": c + h}
    if phi_fdd >= 1.0:
        b["fdd"] = {"rule": "range", "lo": fdd_lo, "hi": fdd_hi}
    else:
        c, h = 0.5 * (fdd_lo + fdd_hi), 0.5 * (fdd_hi - fdd_lo) * phi_fdd
        b["fdd"] = {"rule": "range", "lo": c - h, "hi": c + h}
    q["prep"]["tile"] = dict(q["prep"]["tile"])
    # tile width a hair above the slice so that ceil(W'/df) = 1 despite float rounding of f1 - f0
    q["prep"]["tile"]["df_hz"] = float(b["f"][1] - b["f"][0]) * (1.0 + 1e-9)
    q.setdefault("meta", {})["subbox"] = {"f0": float(f0), "width_hz": float(width_hz), "phi_fd": float(min(1.0, phi_fd)),
                                          "phi_fdd": float(min(1.0, phi_fdd))}
    v = (width_hz / (f_hi - f_lo)) * min(1.0, phi_fd) * min(1.0, phi_fdd)
    return q, v


def stratified_f0(plan, width_hz, k, seed):
    """k slice start frequencies, one uniform draw per equal stratum of [f_lo, f_hi - W']."""
    import numpy as np
    (f_lo, f_hi), _, _ = box_extent(plan)
    rng = np.random.default_rng(int(seed))
    span = (f_hi - width_hz) - f_lo
    edges = [f_lo + span * i / k for i in range(k + 1)]
    return [float(rng.uniform(edges[i], edges[i + 1])) for i in range(k)]


def derive_tile_slice(plan, tile, f0, width_hz):
    """f-slice of one REAL tile: f in [f0, f0 + W'] inside the tile, fd / fdd = the tile's own ranges (plans with
    fd / fdd tiling keep their tile extent, so anchored steps = tile size / columns stay those of the real tile).
    Returns the one-tile sub-box plan; its volume is (W' / W_tile) of the real tile."""
    q = copy.deepcopy(plan)
    b = q["box"]
    b["f"] = [float(f0), float(f0 + width_hz)]
    b["fd"] = {"rule": "range", "lo": float(tile["fd"][0]), "hi": float(tile["fd"][1])}
    b["fdd"] = {"rule": "range", "lo": float(tile["fdd"][0]), "hi": float(tile["fdd"][1])}
    t = dict(q["prep"]["tile"])
    t["df_hz"] = float(b["f"][1] - b["f"][0]) * (1.0 + 1e-9)
    if "dfd" in t:
        t["dfd"] = float(tile["fd"][1] - tile["fd"][0]) * (1.0 + 1e-9)
    if "dfdd" in t:
        t["dfdd"] = float(tile["fdd"][1] - tile["fdd"][0]) * (1.0 + 1e-9)
    q["prep"]["tile"] = t
    q.setdefault("meta", {})["subbox"] = {"f0": float(f0), "width_hz": float(width_hz), "real_tile": int(tile["id"])}
    return q


def raise_m_max(plan):
    """Set m_max of minkowski_ellipsoid children stages to max(m_max, twins_bank.children_bound) in place; returns
    [(k, old, new)] for the stages changed. The planner (planner_shapes.py: 1.5 m_est + 32) can set m_max below the
    twin's expected child count, which makes every parent fail VN_ECONFORM; m_max is a conformance guard only."""
    from vernier import twins_bank as tb
    out = []
    tile = tb.plan_tiles(plan, [0])[0]
    for k in range(1, len(plan["stages"])):
        st = plan["stages"][k]
        if st["bank"].get("enclosure") != "minkowski_ellipsoid":
            continue
        bt = tb.BankTile(st, plan["box"], tile, **tb.plan_bank_geom(plan, k))
        bnd = int(tb.children_bound(bt, plan["stages"][k - 1]))
        if bnd > int(st["bank"].get("m_max", 0)):
            out.append((k, int(st["bank"]["m_max"]), bnd))
            st["bank"]["m_max"] = bnd
    return out


def lift_tile_caps(plan, value=1_000_000_000_000):
    """Lift select.cap.per_tile (planner default 200000) so that no noise survivor is declared: with overflow
    'declare', declared clusters (largest first, i.e. a loud signal's cluster first) get no children, and the realised
    stage-0 survivors per real tile of the D >= 25 plans are 35-930 x the static cap. Models a plan whose cap is
    sized by E#surv per tile (the certificate's Markov term E#surv / cap stays small). Returns [(k, old)]."""
    out = []
    for st in plan["stages"]:
        cap = st["select"].get("cap")
        if cap and cap.get("per_tile") and cap["per_tile"] < value:
            out.append((st["k"], cap["per_tile"]))
            cap["per_tile"] = int(value)
    return out


def lift_cluster_caps(plan, value=1_000_000_000):
    """Lift select.cap.per_cluster (planner default 512). Before declare-follow a declared cluster was only
    reported (flagged candidate), never followed to the final stage; lifting the caps keeps injection studies on the
    plan's final statistic.
    Used for injection studies of the plan's search without that implementation gap. Returns [(k, old)]."""
    out = []
    for st in plan["stages"]:
        cap = st["select"].get("cap")
        if cap and cap.get("per_cluster") and cap["per_cluster"] < value:
            out.append((st["k"], cap["per_cluster"]))
            cap["per_cluster"] = int(value)
    return out
