# SPDX-License-Identifier: GPL-3.0-or-later
"""Kernel variants (PANEL): add a faster kernel as a VARIANT next to the old one; the planner picks per shape.

Two levels:
  * variant (exists today): the plan's `combine.variant` enum (row / blk64 / bcc / child_batch, fdmt / mc_fdmt /
    cs_fdmt, rec / sincos / d4 / xfft, span_fft / zoom / dft, vanherk / naive). Variants of one EXACT class compute
    the same statistic (to fp tolerance), so the planner may swap them freely; the certificate's depth is unchanged
    (the plan hash changes, so the certificate is re-issued for the new plan).
  * impl: a second implementation of the SAME variant (e.g.
    INCOH_TREE/fdmt impl "tree_v2"), named in the plan stage as `combine.impl` (spectra[].impl, prep.resampler.impl),
    dispatched by the executor, priced per (kernel, variant, impl, shape). Until the header and schema carry it,
    register_impl() records it here and the bench measures it only when the library exposes the field.

choose(plan, prices, devices) -> per stage the cheapest registered (variant, impl, device) of the stage's EXACT class
at its shape; apply(plan, choice) -> a new plan dict with those variants (`meta.impl` / `meta.device` until P1 lands).
Device (GPU workstream G): every impl runs on one device ("cpu" or "cuda"); GPU impls are named cuda_* and priced from
runs on the GPU's device fingerprint (vernier bench --device cuda).
"""
import copy

from . import bench_calls as _bc

# EXACT classes: variants computing the same statistic on the same bank (to fp tolerance). Conservative: only pairs
# the kernel owners document as equivalent; others (fdmt vs cs_fdmt, rec vs xfft) change the grid or the statistic.
EXACT_CLASSES = {
    "INCOH_DIRECT": [{"row", "blk64"}],
    "COH_SEGCOMB": [{"rec", "sincos"}],
    "MAXPLUS_TRACK": [{"vanherk", "naive"}],
}

# registered implementations per (kernel, variant); "default" is the code on main
IMPLS = {}


_DEFAULT = {"default": {"exact": True, "owner": "main", "device": _bc.DEFAULT_DEVICE}}


def register_impl(kernel, variant, impl, exact=True, owner=None, note="", device=_bc.DEFAULT_DEVICE):
    """Register an additional implementation of (kernel, variant) on `device` ("cpu" or "cuda"; GPU impls are named
    cuda_*, workstream G). exact=False marks an APPROXIMATE impl (statistic changes: certificate update + injection
    panel before merge). For CPU-vs-GPU, EXACT means equal to fp32 tolerance (Tier-0 suite)."""
    if device not in _bc.DEVICES:
        raise ValueError(f"device must be one of {_bc.DEVICES}")
    IMPLS.setdefault((kernel, variant), dict(_DEFAULT))[impl] = {
        "exact": bool(exact), "owner": owner, "note": note, "device": device}


def _seed_from_registry():
    """The implementations registered in the library (python/vernier/impls.py mirror of src/core/impl.c, P1).
    APPROXIMATE variants (e.g. *_fp16 centred fp16 storage) are registered with exact=False so the EXACT
    variant chooser never silently swaps them in without an explicit certificate error term."""
    from . import impls as _reg
    for k, v, i, d, _ in _reg.REGISTRY:
        is_exact = not i.endswith("_fp16")
        register_impl(k, v, i, exact=is_exact, owner="registry", device=d)


def impls(kernel, variant):
    return IMPLS.get((kernel, variant), _DEFAULT)


def impl_is_exact(kernel, variant, impl):
    """EXACT class of one registered impl: the registered metadata, else the registry rule of _seed_from_registry
    (*_fp16 = APPROXIMATE). Used where a choice must never fall back to an APPROXIMATE impl silently."""
    meta = IMPLS.get((kernel, variant), {}).get(impl)
    if meta is not None:
        return bool(meta["exact"])
    return not str(impl).endswith("_fp16")


def exact_class(kernel, variant):
    for cls in EXACT_CLASSES.get(kernel, []):
        if variant in cls:
            return sorted(cls)
    return [variant]


def candidates(group, devices=(_bc.DEFAULT_DEVICE,), allow_approximate=False):
    """All (variant, impl, device) a stage group may switch to on the given devices.
    By default (`allow_approximate=False`), returns EXACT impls only. When `allow_approximate=True`
    (explicit opt-in), also includes APPROXIMATE impls (e.g. `cuda_*_fp16`
    for power-mode spectra/combiners where `twins.stage_fp16_rel_err` accounts for their certificate error term)."""
    is_complex = (group.get("shape") or {}).get("emit") == "complex"
    out = []
    for v in exact_class(group["kernel"], group["variant"]):
        for i, meta in impls(group["kernel"], v).items():
            if meta.get("device", _bc.DEFAULT_DEVICE) not in devices:
                continue
            if meta["exact"]:
                out.append((v, i, meta.get("device", _bc.DEFAULT_DEVICE)))
            elif allow_approximate and not (is_complex and str(i).endswith("_fp16")):
                out.append((v, i, meta.get("device", _bc.DEFAULT_DEVICE)))
    return out


def variant_keys(shapes, devices=(_bc.DEFAULT_DEVICE,)):
    """Extra shape keys to measure: every EXACT alternative of every panel key on the given devices."""
    out = {}
    for key in shapes.values():
        g = dict(key)
        for v, i, d in candidates(g, devices):
            k = {"kernel": key["kernel"], "variant": v, "impl": i, "device": d, "shape": key["shape"]}
            if key.get("src"):
                k["src"] = key["src"]
            out[_bc.shape_id(k["kernel"], v, k["shape"], i, d)] = k
    return out


def choose(plan, prices_t, devices=(_bc.DEFAULT_DEVICE,)):
    """Cheapest measured EXACT (variant, impl, device) per stage at the stage's shape. prices_t: one thread block of
    a vernier-bench-prices/1 document per device, merged ({id: entry}; ids carry the device). Per-device prices come
    from runs on that device's fingerprint; mixing devices in one plan is allowed only once G1 defines transfers."""
    groups, _ = _bc.kernel_calls(plan)
    choice = {}
    for g in groups:
        if g.get("stage") is None or g["kernel"] not in _bc.PRIMARY or g["kernel"] in ("children", "pass", "spectra"):
            continue
        best = None
        for v, i, d in candidates(g, devices):
            e = prices_t.get(_bc.shape_id(g["kernel"], v, g["shape"], i, d))
            if e and "ns" in e and (best is None or e["ns"] < best[0]):
                best = (e["ns"], v, i, d)
        if best and (best[1], best[2], best[3]) != (g["variant"], g["impl"], g["device"]):
            choice[g["stage"]] = {"variant": best[1], "impl": best[2], "device": best[3], "ns": best[0],
                                  "was": g["variant"]}
    return choice


def apply(plan, choice):
    """Plan with the chosen variants; registered impls go to combine.impl (P1), unregistered ones to meta.impl."""
    p = copy.deepcopy(plan)
    for k, c in choice.items():
        st = p["stages"][int(k)]
        st["combine"]["variant"] = c["variant"]
        if c["impl"] != _bc.DEFAULT_IMPL:
            from . import impls as _reg
            if _reg.impl_id(st["combine"]["kind"], c["variant"], c["impl"]) is not None:
                st["combine"]["impl"] = c["impl"]   # P1 (PLAN-2): registered impls go into the plan itself
            else:
                p.setdefault("meta", {}).setdefault("impl", {})[str(k)] = c["impl"]
        if c.get("device", _bc.DEFAULT_DEVICE) != _bc.DEFAULT_DEVICE:
            p.setdefault("meta", {}).setdefault("device", {})[str(k)] = c["device"]
    return p


_seed_from_registry()
