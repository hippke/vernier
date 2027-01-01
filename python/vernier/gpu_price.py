# SPDX-License-Identifier: GPL-3.0-or-later
"""Device-aware GPU prices: whole-tile wall-time model per GPU device.

The planner's CPU objective prices a plan with measured kernel prices on the reference CPU. GPU designs used to be
chosen with those CPU prices divided by a fixed factor (``DEFAULT_GPU_CORE_EQUIV`` = 25), although the measured
CPU/GPU ratio of the Fig. 1 designs runs from 1 to 62: the GPU speeds up stage-0 screens and coherent segment
combinations far more than tree stages, host-side survivor handling and fixed per-tile costs. This module predicts the
whole-tile GPU wall time of a plan (one host thread, the executor's whole-tile GPU path) from per-tile features that
the planner already computes:

- CPU kernel-price families of the tiled plan per tile (``prices.plan_wall_cost`` on the reference kernels table,
  probe prices only, no production rows): pass, spectra, INCOH_DIRECT, INCOH_TREE, coherent combiners, children;
- expected noise survivors per tile at stage 0 and at the later stages (``planner_shapes.estimate_plan_units``),
  which carry the host-side survivor handling (merge, sort, copies, select) that dominates deep plans on fast GPUs;
- a constant per-tile term (launches, H2D of the tile's SFT slice, prep).

The coefficients per device are fitted (non-negative, relative error) on whole-tile timings of the executor on that
device (``data/gpu_prices.json``, built by ``tools/gpuplan/fit_gpu_prices.py``); the host-bound share is part of the
measured wall, so no per-kernel GPU probe prices are needed. Tile size matters on the GPU (VRAM fit; host costs grow
with the survivors of a tile; tiny tiles pay the fixed term): ``plan_gpu_cost`` evaluates the plan as given plus the
``planner_shapes.fit_tile_to_ram`` tilings at fractions of the device's VRAM budget and returns the cheapest.

Planning only: the GPU price chooses between certified designs and tilings; certificates do not depend on prices,
and ``fit_tile_to_ram`` is exact (thresholds and certified depth unchanged).
"""
from __future__ import annotations

import copy
import json
import math
import os
from typing import Any

SCHEMA = "vernier-gpu-prices/1"
_DATA = os.path.join(os.path.dirname(__file__), "data", "gpu_prices.json")

# Feature order of the model (coefficients in data/gpu_prices.json use these names)
FEATURES = ("const", "stages", "pass", "spectra", "incoh_direct", "incoh_tree", "coh", "children", "surv0", "surv1")
# CPU price families -> model features
_FAMILY_FEATURE = {
    "pass": "pass", "spectra": "spectra", "INCOH_DIRECT": "incoh_direct", "INCOH_TREE": "incoh_tree",
    "COH_SEGCOMB": "coh", "COH_DIRECT": "coh", "MAXPLUS_TRACK": "coh", "children": "children", "other": "children",
}
SURV_UNIT = 1e6           # survivors are counted in millions per tile
FEATURE_TABLE = "local-epyc4565p-s3"    # reference kernels table the features are priced with (probe prices)
# VRAM fractions offered to fit_tile_to_ram besides the plan's own tiling (the timing harnesses' fit_XX modes)
TILING_FRACS = (0.90, 0.80, 0.70, 0.60, 0.50, 0.40, 0.30, 0.25, 0.15, 0.10, 0.06)

_MODEL_CACHE: dict[str, Any] = {}
_FEAT_TABLE: dict[str, Any] = {}


def load_model(path: str | None = None) -> dict[str, Any]:
    """Load the device price document (``vernier-gpu-prices/1``)."""
    p = path or os.environ.get("VERNIER_GPU_PRICES") or _DATA
    doc = _MODEL_CACHE.get(p)
    if doc is None:
        with open(p, encoding="utf-8") as fh:
            doc = json.load(fh)
        if doc.get("schema") != SCHEMA:
            raise ValueError(f"{p}: schema {doc.get('schema')!r}, expected {SCHEMA!r}")
        _MODEL_CACHE[p] = doc
    return doc


def devices(path: str | None = None) -> tuple[str, ...]:
    """Device keys with a price model (e.g. 'a100', 'l4', 'rtx5060')."""
    return tuple(sorted(load_model(path)["devices"]))


def resolve_device(device: str, path: str | None = None) -> dict[str, Any]:
    """Return the device entry for a key or alias ('a100', 'A100-40GB', 'rtx5060', 'rtx', 'l4')."""
    doc = load_model(path)
    key = str(device).strip().lower().replace("-", "").replace("_", "").replace(" ", "")
    for k, e in doc["devices"].items():
        names = {k} | {str(a).lower().replace("-", "").replace("_", "").replace(" ", "") for a in e.get("aliases", ())}
        if key in names:
            out = dict(e)
            out["key"] = k
            return out
    raise ValueError(f"no GPU price model for device {device!r}; known: {sorted(doc['devices'])}")


def _feature_table():
    t = _FEAT_TABLE.get("t")
    if t is None:
        from . import prices as _prices
        t = _FEAT_TABLE["t"] = _prices.resolve_table(FEATURE_TABLE)
    return t


def plan_features(plan_doc: dict[str, Any]) -> dict[str, Any]:
    """Per-tile model features of a (tiled) plan: CPU price families [core-s per tile], expected survivors
    [millions per tile], tile count and the RAM estimate of the tile."""
    from . import planner_shapes as _shapes
    from . import prices as _prices
    wc = _prices.plan_wall_cost(plan_doc, _feature_table(), objective="core_s", pick_variants=False, best_exact=True)
    est = wc["est"]
    nt = max(1, int(_shapes._tile_band_components(plan_doc)["n_tiles"]))
    x = {f: 0.0 for f in FEATURES}
    x["const"] = 1.0
    x["stages"] = float(len(plan_doc.get("stages") or ()) + len(plan_doc.get("spectra") or ()))   # per-stage fixed costs
    for fam, s in (wc.get("families") or {}).items():
        x[_FAMILY_FEATURE.get(fam, "children")] += float(s) / nt
    ps = est.get("per_stage") or []
    if ps:
        x["surv0"] = float(ps[0].get("expected_survivors", 0.0)) / nt / SURV_UNIT
        x["surv1"] = sum(float(s.get("expected_survivors", 0.0)) for s in ps[1:-1]) / nt / SURV_UNIT
    return {"x": x, "n_tiles": nt, "cpu_core_s": float(wc["core_s_raw"]), "ram_bytes": int(_shapes.estimate_ram_bytes(plan_doc))}


def predict_tile_s(x: dict[str, float], coef: dict[str, float], shape: str | None = None) -> float:
    """Predicted wall seconds of one tile from features ``x``, device coefficients and the plan's ladder shape
    (per-shape scale ``coef['shape_scale']``; shapes without one, e.g. sc_bcc, scale 1)."""
    lin = sum(float(coef.get(f, 0.0)) * float(x.get(f, 0.0)) for f in FEATURES)
    return float(lin * float((coef.get("shape_scale") or {}).get(shape, 1.0)))


def host_share(x: dict[str, float], coef: dict[str, float]) -> float:
    """Share of the predicted tile wall carried by the host-side survivor terms."""
    t = predict_tile_s(x, coef)    # unscaled: the share is a ratio of linear terms
    return (float(coef.get("surv0", 0.0)) * x.get("surv0", 0.0) + float(coef.get("surv1", 0.0)) * x.get("surv1", 0.0)) / t \
        if t > 0 else 0.0


_LL: dict[str, Any] = {}


def _gpu_lib():
    """The loaded libvernier if it carries the CUDA VRAM estimator (a GPU=1 build), else None (cached)."""
    if "ll" not in _LL:
        _LL["ll"] = None
        if os.environ.get("VERNIER_GPU_PRICE_VRAM", "auto") != "python":
            try:
                from . import lowlevel as _low
                ll = _low.load()
                _LL["ll"] = ll if hasattr(ll.lib, "vn_gpu_plan_tile_vram_est") else None
            except Exception:   # noqa: BLE001  (no library: Python estimate)
                _LL["ll"] = None
    return _LL["ll"]


def _c_vram_bytes(plan_doc):
    """Executor's own static VRAM estimate (peak over the first and last tile, as the timing harnesses check), or None
    when the loaded library is a CPU-only build (the estimator is a stub there)."""
    ll = _gpu_lib()
    if ll is None:
        return None
    from . import lowlevel as _low
    from . import plan as _plan
    try:
        cp = _low.Plan(ll, _plan.canonical_bytes(plan_doc))
        nt = int(cp.n_tiles())
        return float(max(_low.gpu_tile_vram_est(ll, cp, None, t)["total_peak_bytes"] for t in {0, nt - 1}))
    except Exception:   # noqa: BLE001
        if not _LL.get("probed"):
            _LL["ll"] = None    # VN_EBACKEND on the first call: CPU-only build
        return None
    finally:
        _LL["probed"] = True


def vram_bytes(plan_doc: dict[str, Any], dev: dict[str, Any]) -> tuple[float, str]:
    """Predicted peak VRAM of one tile and its source: the executor's static estimate when a GPU build of libvernier
    is loaded ('c'), else the planner's RAM estimate x the device factor ('python'; conservative for all but the
    smallest plans, whose C estimate carries ~250 MB of fixed buffers)."""
    c = _c_vram_bytes(plan_doc)
    if c is not None:
        return c, "c"
    from . import planner_shapes as _shapes
    return float(_shapes.estimate_ram_bytes(plan_doc)) * float(dev.get("vram_per_ram_est", 1.0)), "python"


def tilings(plan_doc: dict[str, Any], dev: dict[str, Any], fracs=TILING_FRACS):
    """Yield ``(mode, tiled_plan)`` for the plan's own tiling (``raw``, if it fits the device budget) and the
    ``fit_tile_to_ram`` tilings at fractions of the VRAM budget (distinct (df_hz, dfd) configurations only)."""
    from . import planner_shapes as _shapes
    budget = float(dev["vram_budget_mb"]) * (1 << 20)
    seen = set()
    p0 = plan_doc
    if vram_bytes(p0, dev)[0] <= budget:
        seen.add((round(float(p0["prep"]["tile"]["df_hz"]), 6), p0["prep"]["tile"].get("dfd")))
        yield "raw", p0
    for frac in fracs:
        pt = copy.deepcopy(plan_doc)
        pt.get("cost", {}).pop("max_ram_bytes", None)
        try:
            _shapes.fit_tile_to_ram(pt, int(budget * frac), rank_only=True)   # as the timing harnesses
        except Exception:   # noqa: BLE001  (a fraction the fit cannot reach is skipped)
            continue
        cfg = (round(float(pt["prep"]["tile"]["df_hz"]), 6), pt["prep"]["tile"].get("dfd"))
        if cfg in seen or vram_bytes(pt, dev)[0] > budget:
            continue
        seen.add(cfg)
        yield f"fit_{int(round(frac * 100)):02d}", pt


_COST_MEMO: dict[tuple, dict[str, Any]] = {}


def plan_gpu_cost(plan_doc: dict[str, Any], device: str, *, path: str | None = None, choose_tiling: bool = True,
                  keep_plan: bool = False) -> dict[str, Any]:
    """Memoised :func:`plan_gpu_cost_uncached` (key: plan content, device, options; the planner prices the same plan
    several times per run)."""
    import hashlib
    key = (hashlib.sha1(json.dumps(plan_doc, sort_keys=True, default=str).encode()).hexdigest(), str(device), path,
           bool(choose_tiling), bool(keep_plan))
    r = _COST_MEMO.get(key)
    if r is None:
        if len(_COST_MEMO) > 4096:
            _COST_MEMO.clear()
        r = _COST_MEMO[key] = plan_gpu_cost_uncached(plan_doc, device, path=path, choose_tiling=choose_tiling,
                                                     keep_plan=keep_plan)
    return copy.deepcopy(r) if keep_plan else dict(r)


def plan_gpu_cost_uncached(plan_doc: dict[str, Any], device: str, *, path: str | None = None, choose_tiling: bool = True,
                           keep_plan: bool = False) -> dict[str, Any]:
    """Predicted whole-search GPU wall time of ``plan_doc`` on ``device`` at its cheapest tiling.

    Returns ``{"gpu_s", "tile_s", "n_tiles", "mode", "host_share", "cpu_core_s", "device", "tilings": [...],
    "plan" (tiled plan, only with keep_plan)}``; ``gpu_s`` is ``inf`` when no tiling fits the device's VRAM.
    """
    dev = resolve_device(device, path)
    coef = dev["coef"]
    best = None
    rows = []
    cands = tilings(plan_doc, dev) if choose_tiling else iter([("raw", plan_doc)])
    for mode, pt in cands:
        f = plan_features(pt)
        ts = predict_tile_s(f["x"], coef, (pt.get("meta") or {}).get("shape"))
        g = ts * f["n_tiles"]
        vb, vsrc = vram_bytes(pt, dev)
        rows.append({"mode": mode, "n_tiles": f["n_tiles"], "tile_s": ts, "gpu_s": g, "vram_mb": vb / (1 << 20),
                     "vram_src": vsrc})
        if best is None or g < best[0] * (1.0 - 1e-9):
            best = (g, mode, pt, f, ts)
    if best is None:
        return {"gpu_s": math.inf, "device": dev["key"], "mode": None, "tilings": rows}
    g, mode, pt, f, ts = best
    out = {"gpu_s": g, "tile_s": ts, "n_tiles": f["n_tiles"], "mode": mode, "host_share": host_share(f["x"], coef),
           "cpu_core_s": f["cpu_core_s"], "device": dev["key"], "tilings": rows, "features": f["x"]}
    if keep_plan:
        out["plan"] = pt
    return out


def apply_tiling(plan_doc: dict[str, Any], mode: str, device: str, *, path: str | None = None) -> dict[str, Any]:
    """Return a copy of ``plan_doc`` re-tiled to ``mode`` ('raw' or 'fit_XX' of the device's VRAM budget), with
    the full (non rank-only) ``fit_tile_to_ram`` so the plan is executable and certifiable as tiled."""
    from . import planner_shapes as _shapes
    p = copy.deepcopy(plan_doc)
    if mode in (None, "raw"):
        return p
    dev = resolve_device(device, path)
    frac = int(str(mode).split("_")[1]) / 100.0
    p.get("cost", {}).pop("max_ram_bytes", None)
    _shapes.fit_tile_to_ram(p, int(float(dev["vram_budget_mb"]) * (1 << 20) * frac))
    return p
