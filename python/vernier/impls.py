# SPDX-License-Identifier: GPL-3.0-or-later
"""Kernel implementation registry, Python mirror of src/core/impl.c (ABI 3).

A plan may name an implementation of a (kernel, variant) by `impl`: `stages[].combine.impl` (kernel = combiner kind,
variant = combine.variant or "auto"), `spectra[].impl` (kernel "spectra", variant = spectra kind) and
`prep.resampler.impl` (kernel "pass", variant = resampler kind). "default" (id 0, the code on main) exists for every
pair. Owners add one line to REGISTRY here AND in src/core/impl.c (tests/unit/test_impls.py checks they are equal).
Device: "cpu" or "cuda" (GPU impls are named cuda_*; the decoder sets the combiner's backend to GPU).
"""

DEFAULT = "default"
DEVICES = ("cpu", "cuda")

# (kernel, variant, impl, device, id >= 1)
REGISTRY = (
    ("spectra", "zoom", "ref", "cpu", 1),       # SPECTRA MR-1: the pre-AVX2 fp64 zoom (old default)
    ("spectra", "fstat_seg", "ref", "cpu", 1),  # SPECTRA MR-2: unpruned P x M FFTs (old default)
    ("spectra", "fft_seg", "ref", "cpu", 1),    # SPECTRA MR-2: unpruned P x M FFTs (old default)
    ("COH_SEGCOMB", "rec", "ref_fp64", "cpu", 1),         # reference: scalar fp64 eval_one_rec
    ("COH_SEGCOMB", "xfft", "ref_scalar", "cpu", 1),      # reference: scalar fp64 eval_list_xfft
    ("MAXPLUS_TRACK", "vanherk", "ref_untiled", "cpu", 1),  # reference: untiled runmax_vanherk
    ("COH_DIRECT", "zoom", "ref_chunked", "cpu", 1),      # reference: chunked vn_coh_direct_list loop
    ("spectra", "sc_a", "ref", "cpu", 1),       # SPECTRA MR-4: per-column tap build (old default)
    ("spectra", "dib", "ref", "cpu", 1),        # SPECTRA MR-4: direct window energies (old default)
    ("spectra", "h4", "ref", "cpu", 1),         # SPECTRA MR-4: direct window energies (old default)
    ("spectra", "coh_span", "ref", "cpu", 1),   # SPECTRA MR-4: scalar coh_span (old default)
    ("pass", "wls", "ref", "cpu", 1),           # PASS MR-PASS-2: unfused WLS resampler (old default)
    ("INCOH_DIRECT", "bcc", "ref", "cpu", 1),   # the older sc_bcc stage-0 kernels (old default)
    ("INCOH_DIRECT", "bcc", "s0k", "cpu", 2),   # s0k: uint16 screen + shared pair / quad sums (EXACT; = default)
    ("spectra", "fstat_seg", "cuda_fstat_seg", "cuda", 10),
    ("COH_SEGCOMB", "rec", "cuda_segcomb", "cuda", 10),
    ("COH_SEGCOMB", "sincos", "cuda_segcomb", "cuda", 10),
    ("COH_SEGCOMB", "d4", "cuda_segcomb", "cuda", 10),
    ("COH_SEGCOMB", "xfft", "cuda_segcomb", "cuda", 10),
    ("COH_SEGCOMB", "auto", "cuda_segcomb", "cuda", 10),
    ("INCOH_DIRECT", "row", "cuda_slide4", "cuda", 10),
    ("INCOH_DIRECT", "blk64", "cuda_slide4", "cuda", 10),
    ("INCOH_DIRECT", "bcc", "cuda_slide4", "cuda", 10),
    ("INCOH_DIRECT", "auto", "cuda_slide4", "cuda", 10),
    ("INCOH_DIRECT", "child_batch", "cuda_child_sorted", "cuda", 10),
    ("pass", "wls", "cuda_wls", "cuda", 10),
    ("spectra", "fft_seg", "cuda_fft_seg", "cuda", 10),
    ("spectra", "dib", "cuda_dib", "cuda", 10),
    ("spectra", "h4", "cuda_h4", "cuda", 10),
    ("spectra", "sc_a", "cuda_sc_a", "cuda", 10),
    ("INCOH_TREE", "fdmt", "cuda_fdmt", "cuda", 10),
    ("INCOH_TREE", "mc_fdmt", "cuda_fdmt", "cuda", 10),
    ("INCOH_TREE", "cs_fdmt", "cuda_cs_fdmt", "cuda", 10),
    ("INCOH_TREE", "auto", "cuda_fdmt", "cuda", 10),
    ("INCOH_TREE", "child_batch", "cuda_child_sorted", "cuda", 10),
    ("spectra", "zoom", "cuda_zoom", "cuda", 10),
    ("COH_DIRECT", "zoom", "cuda_zoom", "cuda", 10),
    ("MAXPLUS_TRACK", "vanherk", "cuda_maxplus", "cuda", 10),
    ("MAXPLUS_TRACK", "naive", "cuda_maxplus", "cuda", 10),
    ("MAXPLUS_TRACK", "auto", "cuda_maxplus", "cuda", 10),
    ("MAXPLUS_TRACK", "child_batch", "cuda_child_sorted", "cuda", 10),
    ("select", "apply", "cuda_select", "cuda", 10),
    ("select", "compact", "cuda_compact", "cuda", 10),
    ("select", "topk", "cuda_hist_topk", "cuda", 10),
    ("children", "fftgrid", "cuda_children_sorted", "cuda", 10),
    ("children", "rect_fmean", "cuda_children_sorted", "cuda", 10),
    ("children", "a2star", "cuda_children_sorted", "cuda", 10),
    ("children", "a3star", "cuda_children_sorted", "cuda", 10),
    # APPROXIMATE centred fp16 storage + fp32 accumulator variants (prec.h R4/R5, id 11).
    ("spectra", "fstat_seg", "cuda_fstat_seg_fp16", "cuda", 11),
    ("spectra", "fft_seg", "cuda_fft_seg_fp16", "cuda", 11),
    ("spectra", "dib", "cuda_dib_fp16", "cuda", 11),
    ("spectra", "h4", "cuda_h4_fp16", "cuda", 11),
    ("spectra", "sc_a", "cuda_sc_a_fp16", "cuda", 11),
    ("INCOH_DIRECT", "row", "cuda_slide4_fp16", "cuda", 11),
    ("INCOH_DIRECT", "blk64", "cuda_slide4_fp16", "cuda", 11),
    ("INCOH_DIRECT", "bcc", "cuda_slide4_fp16", "cuda", 11),
    ("INCOH_DIRECT", "auto", "cuda_slide4_fp16", "cuda", 11),
    ("INCOH_DIRECT", "child_batch", "cuda_child_sorted_fp16", "cuda", 11),
    ("INCOH_TREE", "fdmt", "cuda_fdmt_fp16", "cuda", 11),
    ("INCOH_TREE", "mc_fdmt", "cuda_fdmt_fp16", "cuda", 11),
    ("INCOH_TREE", "cs_fdmt", "cuda_cs_fdmt_fp16", "cuda", 11),
    ("INCOH_TREE", "auto", "cuda_fdmt_fp16", "cuda", 11),
    ("INCOH_TREE", "child_batch", "cuda_child_sorted_fp16", "cuda", 11),
    ("MAXPLUS_TRACK", "vanherk", "cuda_maxplus_fp16", "cuda", 11),
    ("MAXPLUS_TRACK", "naive", "cuda_maxplus_fp16", "cuda", 11),
    ("MAXPLUS_TRACK", "auto", "cuda_maxplus_fp16", "cuda", 11),
    ("MAXPLUS_TRACK", "child_batch", "cuda_child_sorted_fp16", "cuda", 11),
)


def impl_id(kernel, variant, impl):
    """Id of an implementation name (0 = default), None if it is not registered."""
    if impl == DEFAULT:
        return 0
    for k, v, i, _, n in REGISTRY:
        if (k, v, i) == (kernel, variant, impl):
            return n
    return None


def impl_device(kernel, variant, impl):
    """'cpu' or 'cuda' of a registered implementation, None if unknown."""
    if impl == DEFAULT:
        return "cpu"
    for k, v, i, d, _ in REGISTRY:
        if (k, v, i) == (kernel, variant, impl):
            return d
    return None


def impls_of(kernel, variant):
    """{name: device} of all implementations of (kernel, variant), default included."""
    out = {DEFAULT: "cpu"}
    for k, v, i, d, _ in REGISTRY:
        if (k, v) == (kernel, variant):
            out[i] = d
    return out


def plan_impls(plan):
    """[(path, kernel, variant, impl)] of every impl named in a plan dict (for the semantic check and the bench)."""
    out = []
    r = plan.get("prep", {}).get("resampler", {})
    if "impl" in r:
        out.append(("prep/resampler", "pass", r.get("kind"), r["impl"]))
    for i, s in enumerate(plan.get("spectra", [])):
        if "impl" in s:
            out.append((f"spectra/{i}", "spectra", s.get("kind"), s["impl"]))
    for i, st in enumerate(plan.get("stages", [])):
        c = st.get("combine", {})
        if "impl" in c:
            out.append((f"stages/{i}/combine", c.get("kind"), c.get("variant", "auto"), c["impl"]))
    return out


def s0k_stage_q0(stage):
    """q0 when this stage runs the s0k stage-0 kernel: by default the full-bank INCOH_DIRECT bcc stage at integer
    stride q0 = 1 with N >= 16; with impl "s0k" also q0 = 2, 3 (N > 4). 0 otherwise (impl "ref", other kernels; the
    run-time VERNIER_S0K=0 / =1 is not seen here)."""
    c = stage.get("combine") or {}
    b = stage.get("bank") or {}
    if c.get("kind") != "INCOH_DIRECT" or b.get("kind") == "children" or c.get("variant") != "bcc":
        return 0
    impl = c.get("impl", DEFAULT)
    if impl not in (None, DEFAULT, "s0k"):
        return 0
    q0 = int(b.get("f_stride_q0") or 0)
    n = int(stage.get("N", 0))
    if q0 == 1 and n >= 16:
        return 1
    if impl == "s0k" and q0 in (2, 3) and n > 4:
        return q0
    return 0
