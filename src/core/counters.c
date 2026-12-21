/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Cost counters and FFT size classes. Names must match python/vernier/schemas/units.json. */
#include <string.h>

#include "vernier.h"

static const char *const vn_unit_names[VN_NUNITS] = {
    "pass_sample", "sft_bin_read", "series_in", "resample_out", "dechirp_sample",
    "fft_call", "sc_tap", "demod_sample", "fstat_bin", "zoom_sample",
    "sum_term", "tree_node", "segcomb_flop", "child_term", "maxplus_cell",
    "template", "child", "survivor", "cap_overflow",
};

static const char *const vn_prim_names[VN_NPRIM] = {
    "sft_read", "series", "resample", "dechirp", "spectra",
    "combine_full", "combine_list", "children", "select", "exec",
};

static const int64_t vn_fft_radix[VN_FFT_NRADIX] = {1, 3, 5, 9};

void vn_counters_zero(vn_counters *c) {
    if (c) memset(c, 0, sizeof *c);
}

void vn_counters_add(vn_counters *dst, const vn_counters *src) {
    if (!dst || !src) return;
    for (int i = 0; i < VN_NUNITS; i++) dst->u[i] += src->u[i];
    for (int i = 0; i < VN_FFT_NCLASS; i++) dst->fft_calls[i] += src->fft_calls[i];
    for (int i = 0; i < VN_NPRIM; i++) dst->ns[i] += src->ns[i];
}

const char *vn_unit_name(vn_unit u) {
    return ((int)u >= 0 && u < VN_NUNITS) ? vn_unit_names[u] : NULL;
}

const char *vn_prim_name(vn_prim p) {
    return ((int)p >= 0 && p < VN_NPRIM) ? vn_prim_names[p] : NULL;
}

int32_t vn_fft_class(int64_t n) {
    if (n < 1) return -1;
    int m = 0;
    while ((n & 1) == 0) { n >>= 1; m++; }
    if (m >= VN_FFT_MAXLOG2) return -1;
    for (int r = 0; r < VN_FFT_NRADIX; r++)
        if (n == vn_fft_radix[r]) return (int32_t)(r * VN_FFT_MAXLOG2 + m);
    return -1;
}

int64_t vn_fft_class_size(int32_t cls) {
    if (cls < 0 || cls >= VN_FFT_NCLASS) return -1;
    return vn_fft_radix[cls / VN_FFT_MAXLOG2] << (cls % VN_FFT_MAXLOG2);
}

vn_status vn_count_fft(vn_counters *c, int64_t n, uint64_t n_calls) {
    int32_t cls = vn_fft_class(n);
    if (cls < 0) return VN_EINVAL;
    if (c) {
        c->fft_calls[cls] += n_calls;
        c->u[VN_U_FFT_CALL] += n_calls;
    }
    return VN_OK;
}
