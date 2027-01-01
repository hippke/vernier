# SPDX-License-Identifier: GPL-3.0-or-later
"""Kernel call lists of a plan: the (kernel, variant, shape, units) groups a design executes.

A design's wall time is modelled as sum over groups of units(group) x ns_per_unit(kernel, variant, impl, shape).
Units are those of the planner's analytical twin (planner_shapes.estimate_plan_units, the same counts the planner's
wall-clock objective prices), attributed to kernels; spectra are counted per executor tile (segment x column calls at
the tile's FFT shape), which is how the C executor runs them. Shapes hold only per-call dimensions (what changes the
price of one unit); count dimensions (tiles, columns, templates) are in `units`.

Kernel families (time-share map columns): pass, spectra, INCOH_DIRECT, INCOH_TREE, COH_SEGCOMB, COH_DIRECT (incl. the
lazy zoom / coh_span spectra it pulls), MAXPLUS_TRACK, children.
"""
import hashlib
import json
import math

from . import planner_shapes as _shapes

FAMILIES = ("pass", "spectra", "INCOH_DIRECT", "INCOH_TREE", "COH_SEGCOMB", "COH_DIRECT", "MAXPLUS_TRACK", "children")

# primary unit priced per kernel (ns per unit)
PRIMARY = {
    "pass": "pass_sample",
    "spectra": "seg_col",          # one segment x drift column of one provider on one tile (all detectors)
    # combiners: ns per evaluated template at the stage's shape (N, G, tree levels, delta are shape keys). The
    # template count is the one unit the planner twin and every kernel count the same way (the twin's tree_node /
    # maxplus_cell conventions differ from the kernels' counters by large factors).
    "INCOH_DIRECT": "template",
    "INCOH_TREE": "template",
    "COH_SEGCOMB": "template",
    "COH_DIRECT": "template",      # zoom / coh_span: ns per template incl. its lazy spectra
    "MAXPLUS_TRACK": "template",
    "children": "child",
}

DEFAULT_IMPL = "default"
DEFAULT_DEVICE = "cpu"
DEVICES = ("cpu", "cuda")     # GPU workstream G: a kernel variant runs on one device; prices are per device fingerprint


def _r(x, sig=4):
    """Round a float for a shape key (shape keys are compared as JSON)."""
    if x == 0 or not math.isfinite(x):
        return 0.0
    return float(f"{x:.{sig}g}")


def shape_id(kernel, variant, shape, impl=DEFAULT_IMPL, device=DEFAULT_DEVICE):
    """Stable short id of a (kernel, variant, impl, device, shape) key (device cpu: the pre-GPU id, unchanged)."""
    key = [kernel, variant, impl, shape] if device == DEFAULT_DEVICE else [kernel, variant, impl, device, shape]
    s = json.dumps(key, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(s.encode()).hexdigest()[:12]


def _tile_counts(plan):
    """(n_tiles, tile_band_hz) of the executor's tiling (f x fd x fdd tiles; twin of the C tiler when available)."""
    box, prep = plan["box"], plan["prep"]
    B = _shapes.box_bandwidth(box)
    df = min(B, float(prep["tile"]["df_hz"]))
    n_f = max(1, int(math.ceil(B / df - 1e-9)))
    n = n_f
    try:  # the exact tiler twin (fd/fdd tiles too)
        from . import twins_bank as _tb
        if n_f <= 4096:
            n = len(_tb.plan_tiles(plan))
    except Exception:  # noqa: BLE001  (fall back to f tiles only)
        n = n_f
    return n, df


def tile_band_hz(plan):
    """band_hz of the plan's middle tile as the C decoder computes it (tile width + Doppler / de-chirp halo: the band
    the pass resamples and the spectra transform); None if the library or the plan is not available."""
    try:
        from . import lowlevel, plan as planmod
        cp = lowlevel.Plan(lowlevel.load(), planmod.canonical_bytes(plan))
        return float(cp.tile(cp.n_tiles() // 2)["band_hz"])
    except Exception:  # noqa: BLE001
        return None


def _keep_share(sp, n_seg, n_det):
    """Share of a provider's (segment, detector) terms that a keep_mask keeps (1 without a mask, exactly)."""
    if not sp.get("keep_mask"):
        return 1
    return _shapes.keep_terms(sp, n_seg, n_det) / float(n_seg * n_det)


def kernel_calls(plan, ref=None, device=DEFAULT_DEVICE, band_hz=None):
    """Groups of kernel work of a vernier-plan/1 design (ref: the plan file, recorded as the probes' source for
    stages whose bank the probe realises from the plan itself, e.g. A3* lattices).

    Returns a list of dicts {kernel, variant, impl, shape, units: {primary: n}, stage, provider, id} and a summary.
    """
    est = _shapes.estimate_plan_units(plan)
    prep, data = plan["prep"], plan["data"]
    n_det = len(data["detectors"])
    fs_ratio = float(prep["fs_over_band"])
    n_tiles, tile_df = _tile_counts(plan)
    band = float(band_hz) if band_hz else tile_df   # the band the executor actually processes per tile
    fs = band * fs_ratio
    groups = []

    def add(kernel, variant, shape, units, **kw):
        g = {"kernel": kernel, "variant": variant, "impl": kw.pop("impl", DEFAULT_IMPL),
             "device": kw.pop("device", device), "shape": shape, "units": units}
        g.update(kw)
        g["id"] = shape_id(kernel, variant, shape, g["impl"], g["device"])
        groups.append(g)

    # barycentring pass: pass_sample (B T per detector, x tiling overhead), shape = output rate of a tile
    add("pass", prep["resampler"]["kind"],
        {"tile_df_hz": _r(band), "fs_over_band": _r(fs_ratio), "taps": int(prep["resampler"].get("taps", 12)),
         "merge": bool(prep.get("merge_detectors", True)), "n_det": n_det},
        {"pass_sample": float(est["units"]["pass_sample"])},
        impl=prep["resampler"].get("impl", DEFAULT_IMPL))  # P1 (PLAN-2)

    specs = {s["id"]: s for s in plan["spectra"]}
    lazy_users = {}
    for st in plan["stages"]:
        lazy_users.setdefault(st["spectra"], []).append(st["k"])

    # precomputed spectra: per tile, segments x columns of the provider
    for sp in plan["spectra"]:
        if sp.get("lazy", False):
            continue
        cols = sp.get("cols", {})
        n_col = int(cols.get("fd", 1)) * int(cols.get("fdd", 1))
        n_seg = int(sp["segments"].get("count", len(sp["segments"].get("list", [1]))))
        add("spectra", sp["kind"],
            {"emit": sp["emit"], "T_seg": _r(sp["T_seg"]), "P": int(sp["P"]), "tile_df_hz": _r(band),
             "fs_over_band": _r(fs_ratio), "n_col_fd": int(cols.get("fd", 1)), "n_col_fdd": int(cols.get("fdd", 1)),
             "subbin": sp.get("subbin_shift", "none"), "sc_R": int(sp.get("sc_R", 0)), "n_det": n_det},
            {"seg_col": float(n_tiles) * n_seg * n_col * _keep_share(sp, n_seg, n_det)}, provider=sp["id"],
            impl=sp.get("impl", DEFAULT_IMPL))

    # stages
    for st, ps in zip(plan["stages"], est["per_stage"]):
        k = int(st["k"])
        comb = st["combine"]
        kind = comb["kind"]
        var = comb.get("variant", "auto")
        cimpl = comb.get("impl", DEFAULT_IMPL)  # P1 (PLAN-2)
        sp = specs[st["spectra"]]
        P = int(sp["P"])
        n_bins = max(1, int(round(tile_df * float(sp["T_seg"]) * P)))
        u = dict(ps["units"])
        u["template"] = float(ps["evaluated"])
        base = {"N": int(st["N"]), "list": k > 0, "emit": sp["emit"], "P": P, "T_seg": _r(sp["T_seg"])}
        if kind == "INCOH_DIRECT":
            shape = dict(base, n_bins=n_bins, n_col=int(sp.get("cols", {}).get("fd", 1)),
                         bank=st["bank"].get("lattice", st["bank"]["kind"]))
            extra = {"src": {"plan": ref, "stage": k}} if (ref and k == 0 and shape["bank"] != "fftgrid") else {}
            add(kind, var, shape, {"template": u["template"], "sum_term": float(u.get("sum_term", 0.0))}, stage=k, impl=cimpl,
                **extra)
        elif kind == "INCOH_TREE":
            tr = comb.get("tree", {})
            # drift templates per f bin (the tree computes all slopes of a row at once: per-template price needs it)
            n_fd = max(1.0, _shapes.box_fd_span(plan["box"]) * float(st["T"]) * float(st["L"]))
            shape = dict(base, n_bins=n_bins, L=int(tr.get("L", max(1, round(math.log2(max(2, st["N"])))))),
                         G_inc=int(tr.get("G_inc", 1)), Ms=int(tr.get("Ms", 0)), TF=int(tr.get("TF", 4096)),
                         n_fd=int(round(n_fd)))
            add(kind, var, shape, {"template": u["template"], "tree_node": float(u.get("tree_node", 0.0))}, stage=k, impl=cimpl)
        elif kind == "COH_SEGCOMB":
            shape = dict(base, G=int(comb.get("G", 1)), n_col=int(sp.get("cols", {}).get("fd", 1)))
            add(kind, var, shape, {"template": u["template"], "child_term": float(u.get("child_term", 0.0))}, stage=k, impl=cimpl)
        elif kind == "COH_DIRECT":
            n_eval = u["template"]
            shape = dict(base, spectra_kind=sp["kind"], span_T=_r(float(st["L"])),
                         read_factor=_r(float(sp.get("read_factor", 1.0))), fs_hz=_r(fs), lazy=bool(sp.get("lazy")))
            add(kind, var, shape, {"template": n_eval, "zoom_sample": float(u.get("zoom_sample", 0.0))}, stage=k, impl=cimpl)
        elif kind == "MAXPLUS_TRACK":
            w = st.get("wander", {})
            d = w.get("delta", [1, 1])
            shape = dict(base, n_bins=n_bins, delta=[int(d[0]), int(d[-1])], J=int(w.get("J", 0)))
            add(kind, var, shape, {"template": u["template"], "maxplus_cell": float(u.get("maxplus_cell", 0.0))}, stage=k, impl=cimpl)
        if k > 0 and u.get("child", 0.0) > 0:
            b = st["bank"]
            add("children", b.get("lattice", b["kind"]),
                {"enclosure": b.get("enclosure", "none"), "m_max": int(b.get("m_max", 0))},
                {"child": float(u["child"])}, stage=k)
    summary = {"n_tiles": n_tiles, "tile_df_hz": tile_df, "band_hz": band, "fs_hz": fs, "n_det": n_det,
               "units_total": est["units"], "fft_calls": est["fft_calls"]}
    return groups, summary


def family(kernel):
    return kernel if kernel in FAMILIES else "other"


def shape_set(call_lists):
    """Union of (kernel, variant, impl, shape) keys over several call lists -> {id: key dict}."""
    out = {}
    for groups in call_lists:
        for g in groups:
            out.setdefault(g["id"], {k: g[k] for k in ("kernel", "variant", "impl", "device", "shape", "src")
                                     if k in g})
    return out
