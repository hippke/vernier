/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Kernel implementation registry (ABI 3): a plan names an implementation of a
 * (kernel, variant) by `impl`; id 0 = "default" (the code on main) exists for every (kernel, variant). Owners add one
 * line per new implementation to REGISTRY (one-line merges); the Python mirror is python/vernier/impls.py (a test
 * checks both are equal). Kernel names: the combiner kinds ("INCOH_DIRECT", ...), "spectra" (variant = spectra kind),
 * "pass" (variant = resampler kind). Device 0 = cpu, 1 = cuda (GPU impls are named cuda_*). */
#include <string.h>

#include "vernier.h"

typedef struct {
    const char *kernel, *variant, *impl;
    int32_t device, id;
} vn_impl_entry;

/* (kernel, variant, impl, device, id >= 1). Keep ids unique per (kernel, variant). */
static const vn_impl_entry REGISTRY[] = {
    {"spectra", "zoom", "ref", 0, 1},      /* SPECTRA MR-1: the pre-AVX2 fp64 zoom (old default) */
    {"spectra", "fstat_seg", "ref", 0, 1}, /* SPECTRA MR-2: unpruned P x M FFTs (old default) */
    {"spectra", "fft_seg", "ref", 0, 1},   /* reference: unpruned P x M FFTs */
    {"COH_SEGCOMB", "rec", "ref_fp64", 0, 1},       /* reference: scalar fp64 eval_one_rec */
    {"COH_SEGCOMB", "xfft", "ref_scalar", 0, 1},    /* reference: scalar fp64 eval_list_xfft */
    {"MAXPLUS_TRACK", "vanherk", "ref_untiled", 0, 1}, /* reference: untiled runmax_vanherk */
    {"COH_DIRECT", "zoom", "ref_chunked", 0, 1},    /* reference: chunked vn_coh_direct_list loop */
    {"spectra", "sc_a", "ref", 0, 1},     /* reference: per-column tap build */
    {"spectra", "dib", "ref", 0, 1},      /* SPECTRA MR-4: direct window energies (old default) */
    {"spectra", "h4", "ref", 0, 1},       /* SPECTRA MR-4: direct window energies (old default) */
    {"spectra", "coh_span", "ref", 0, 1}, /* SPECTRA MR-4: scalar coh_span (old default) */
    {"pass", "wls", "ref", 0, 1},         /* PASS MR-PASS-2: unfused WLS resampler (old default) */
    {"INCOH_DIRECT", "bcc", "ref", 0, 1},  /* the sc_bcc stage-0 kernels before s0k (old default) */
    {"INCOH_DIRECT", "bcc", "s0k", 0, 2},  /* s0k: uint16 screen + shared pair / quad sums (EXACT; = default) */
    {"spectra", "fstat_seg", "cuda_fstat_seg", 1, 10},
    {"COH_SEGCOMB", "rec", "cuda_segcomb", 1, 10},
    {"COH_SEGCOMB", "sincos", "cuda_segcomb", 1, 10},
    {"COH_SEGCOMB", "d4", "cuda_segcomb", 1, 10},
    {"COH_SEGCOMB", "xfft", "cuda_segcomb", 1, 10},
    {"COH_SEGCOMB", "auto", "cuda_segcomb", 1, 10},
    {"INCOH_DIRECT", "row", "cuda_slide4", 1, 10},
    {"INCOH_DIRECT", "blk64", "cuda_slide4", 1, 10},
    {"INCOH_DIRECT", "bcc", "cuda_slide4", 1, 10},
    {"INCOH_DIRECT", "auto", "cuda_slide4", 1, 10},
    {"INCOH_DIRECT", "child_batch", "cuda_child_sorted", 1, 10},
    {"pass", "wls", "cuda_wls", 1, 10},
    {"spectra", "fft_seg", "cuda_fft_seg", 1, 10},
    {"spectra", "dib", "cuda_dib", 1, 10},
    {"spectra", "h4", "cuda_h4", 1, 10},
    {"spectra", "sc_a", "cuda_sc_a", 1, 10},
    {"INCOH_TREE", "fdmt", "cuda_fdmt", 1, 10},
    {"INCOH_TREE", "mc_fdmt", "cuda_fdmt", 1, 10},
    {"INCOH_TREE", "cs_fdmt", "cuda_cs_fdmt", 1, 10},
    {"INCOH_TREE", "auto", "cuda_fdmt", 1, 10},
    {"INCOH_TREE", "child_batch", "cuda_child_sorted", 1, 10},
    {"spectra", "zoom", "cuda_zoom", 1, 10},
    {"COH_DIRECT", "zoom", "cuda_zoom", 1, 10},
    {"MAXPLUS_TRACK", "vanherk", "cuda_maxplus", 1, 10},
    {"MAXPLUS_TRACK", "naive", "cuda_maxplus", 1, 10},
    {"MAXPLUS_TRACK", "auto", "cuda_maxplus", 1, 10},
    {"MAXPLUS_TRACK", "child_batch", "cuda_child_sorted", 1, 10},
    {"select", "apply", "cuda_select", 1, 10},
    {"select", "compact", "cuda_compact", 1, 10},
    {"select", "topk", "cuda_hist_topk", 1, 10},
    {"children", "fftgrid", "cuda_children_sorted", 1, 10},
    {"children", "rect_fmean", "cuda_children_sorted", 1, 10},
    {"children", "a2star", "cuda_children_sorted", 1, 10},
    {"children", "a3star", "cuda_children_sorted", 1, 10},
    /* APPROXIMATE centred fp16 storage + fp32 accumulator CUDA variants (prec.h R4/R5, id 11). */
    {"spectra", "fstat_seg", "cuda_fstat_seg_fp16", 1, 11},
    {"spectra", "fft_seg", "cuda_fft_seg_fp16", 1, 11},
    {"spectra", "dib", "cuda_dib_fp16", 1, 11},
    {"spectra", "h4", "cuda_h4_fp16", 1, 11},
    {"spectra", "sc_a", "cuda_sc_a_fp16", 1, 11},
    {"INCOH_DIRECT", "row", "cuda_slide4_fp16", 1, 11},
    {"INCOH_DIRECT", "blk64", "cuda_slide4_fp16", 1, 11},
    {"INCOH_DIRECT", "bcc", "cuda_slide4_fp16", 1, 11},
    {"INCOH_DIRECT", "auto", "cuda_slide4_fp16", 1, 11},
    {"INCOH_DIRECT", "child_batch", "cuda_child_sorted_fp16", 1, 11},
    {"INCOH_TREE", "fdmt", "cuda_fdmt_fp16", 1, 11},
    {"INCOH_TREE", "mc_fdmt", "cuda_fdmt_fp16", 1, 11},
    {"INCOH_TREE", "cs_fdmt", "cuda_cs_fdmt_fp16", 1, 11},
    {"INCOH_TREE", "auto", "cuda_fdmt_fp16", 1, 11},
    {"INCOH_TREE", "child_batch", "cuda_child_sorted_fp16", 1, 11},
    {"MAXPLUS_TRACK", "vanherk", "cuda_maxplus_fp16", 1, 11},
    {"MAXPLUS_TRACK", "naive", "cuda_maxplus_fp16", 1, 11},
    {"MAXPLUS_TRACK", "auto", "cuda_maxplus_fp16", 1, 11},
    {"MAXPLUS_TRACK", "child_batch", "cuda_child_sorted_fp16", 1, 11},
    {NULL, NULL, NULL, 0, 0} /* sentinel; add entries above this line */
};

static int same(const char *a, const char *b) { return a && b && strcmp(a, b) == 0; }

int32_t vn_impl_id(const char *kernel, const char *variant, const char *impl) {
    if (!kernel || !variant || !impl) return -1;
    if (strcmp(impl, "default") == 0) return 0;
    for (const vn_impl_entry *e = REGISTRY; e->kernel; e++)
        if (same(e->kernel, kernel) && same(e->variant, variant) && same(e->impl, impl)) return e->id;
    return -1;
}

int32_t vn_impl_count(const char *kernel, const char *variant) {
    if (!kernel || !variant) return 0;
    int32_t n = 1; /* default */
    for (const vn_impl_entry *e = REGISTRY; e->kernel; e++)
        if (same(e->kernel, kernel) && same(e->variant, variant)) n++;
    return n;
}

const char *vn_impl_name(const char *kernel, const char *variant, int32_t id) {
    if (!kernel || !variant || id < 0) return NULL;
    if (id == 0) return "default";
    for (const vn_impl_entry *e = REGISTRY; e->kernel; e++)
        if (same(e->kernel, kernel) && same(e->variant, variant) && e->id == id) return e->impl;
    return NULL;
}

int32_t vn_impl_device(const char *kernel, const char *variant, int32_t id) {
    if (!kernel || !variant || id < 0) return -1;
    if (id == 0) return 0;
    for (const vn_impl_entry *e = REGISTRY; e->kernel; e++)
        if (same(e->kernel, kernel) && same(e->variant, variant) && e->id == id) return e->device;
    return -1;
}

/* All registered (non-default) entries, for the Python mirror test: entry i -> fields; returns the count. */
int32_t vn_impl_registry(int32_t i, const char **kernel, const char **variant, const char **impl, int32_t *device,
                         int32_t *id) {
    int32_t n = (int32_t)(sizeof REGISTRY / sizeof REGISTRY[0]) - 1;
    if (i >= 0 && i < n) {
        if (kernel) *kernel = REGISTRY[i].kernel;
        if (variant) *variant = REGISTRY[i].variant;
        if (impl) *impl = REGISTRY[i].impl;
        if (device) *device = REGISTRY[i].device;
        if (id) *id = REGISTRY[i].id;
    }
    return n;
}
