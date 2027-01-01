/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Internal shared helpers for combiners (src/combine/ only; not part of the public ABI). */
#ifndef VN_COMBINE_INTERNAL_H
#define VN_COMBINE_INTERNAL_H

#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef _OPENMP
#include <omp.h>
#endif

#include "vernier.h" /* ABI 3: vn_bank_column, vn_combine_full_bank_x */

/* Unified column enumerator for all full-bank combiners:
 * uses vn_bank_column(bank, box, tile, ...) when box && tile are given, or parity-aware bank->lo..hi otherwise. */
static inline vn_status vn_comb_column(const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                                       const int32_t c_rest[3], int32_t *c0_lo, int32_t *c0_hi, int32_t *c0_step) {
    if (box && tile) {
        return vn_bank_column(bank, box, tile, c_rest, c0_lo, c0_hi, c0_step);
    }
    int32_t step = (bank->kind == VN_BANK_A3STAR || bank->kind == VN_BANK_A2STAR) ? 2 : 1;
    *c0_step = step;
    int32_t lo = bank->lo[0];
    int32_t hi = bank->hi[0] - 1;
    if (bank->kind == VN_BANK_A3STAR && ((c_rest[0] & 1) != (c_rest[1] & 1))) {
        *c0_lo = 1;
        *c0_hi = 0;
        return VN_OK;
    }
    if (step == 2) {
        int p = c_rest[0] & 1;
        if ((lo & 1) != p) lo++;
        if ((hi & 1) != p) hi--;
    }
    *c0_lo = lo;
    *c0_hi = hi;
    return VN_OK;
}

#if !defined(VN_SCALAR) && defined(__AVX2__) && defined(__FMA__)
#include <immintrin.h>
#define VN_COMB_AVX2 1
#else
#define VN_COMB_AVX2 0
#endif

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* Monotonic wall clock in nanoseconds. */
static inline double vn_comb_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1.0e9 + (double)ts.tv_nsec;
}

/* Backend validation and AVX2 selection. */
static inline vn_status vn_comb_check_backend(vn_backend backend) {
#ifndef VN_HAVE_CUDA
    if (backend == VN_BACKEND_GPU) return VN_EBACKEND;
#endif
    if (backend == VN_BACKEND_AVX2 && !VN_COMB_AVX2) return VN_EBACKEND;
    if (backend != VN_BACKEND_AUTO && backend != VN_BACKEND_SCALAR && backend != VN_BACKEND_AVX2 &&
        backend != VN_BACKEND_GPU)
        return VN_EINVAL;
    return VN_OK;
}

static inline int vn_comb_use_avx2(vn_backend backend) {
    return VN_COMB_AVX2 && (backend != VN_BACKEND_SCALAR);
}

/* Effective guarded threshold matching prec.h R7: VN_PASSES(stat, x). */
static inline float vn_comb_thresh(const vn_select_spec *sel) {
    return sel->x * (1.0f - VN_THRESH_GUARD);
}

/* Floor division with non-negative remainder r in [0, b - 1], for b > 0. */
static inline void vn_floor_divmod(int32_t a, int32_t b, int32_t *q_out, int32_t *r_out) {
    int32_t q = a / b;
    int32_t r = a % b;
    if (r < 0) {
        r += b;
        q -= 1;
    }
    *q_out = q;
    *r_out = r;
}

/* Nearest-column lookup in vn_segspectra: O(1) for uniform 1D col_fd grids, general fallback otherwise. */
typedef struct {
    int32_t n_col;
    int32_t uniform_1d;
    double fd0;
    double inv_dfd;
    const double *col_fd;
    const double *col_fdd;
    const double *col_fd_u;
    double col_dfd;
    double inv_scale_fd;
    double inv_scale_fdd;
} vn_col_lookup;

static inline void vn_col_lookup_init(vn_col_lookup *lk, const vn_segspectra *sp) {
    memset(lk, 0, sizeof *lk);
    lk->n_col = sp->n_col;
    lk->col_fd = sp->col_fd;
    lk->col_fdd = sp->col_fdd;
    lk->col_fd_u = sp->col_fd_u;
    lk->col_dfd = sp->col_dfd;
    if (sp->n_col <= 1 || !sp->col_fd) {
        lk->uniform_1d = 1;
        return;
    }
    int has_fdd = 0;
    if (sp->col_fdd) {
        double fdd0 = sp->col_fdd[0];
        for (int32_t c = 1; c < sp->n_col; c++) {
            if (sp->col_fdd[c] != fdd0) {
                has_fdd = 1;
                break;
            }
        }
    }
    if (!has_fdd) {
        double d0 = sp->col_fd[1] - sp->col_fd[0];
        if (d0 != 0.0) {
            int ok = 1;
            double tol = fabs(d0) * 1.0e-6 + 1.0e-30;
            for (int32_t c = 2; c < sp->n_col; c++) {
                double expected = sp->col_fd[0] + (double)c * d0;
                if (fabs(sp->col_fd[c] - expected) > tol) {
                    ok = 0;
                    break;
                }
            }
            if (ok) {
                lk->uniform_1d = 1;
                lk->fd0 = sp->col_fd[0];
                lk->inv_dfd = 1.0 / d0;
                return;
            }
        }
    }
    double fd_lo = sp->col_fd[0], fd_hi = sp->col_fd[0];
    double fdd_lo = sp->col_fdd ? sp->col_fdd[0] : 0.0;
    double fdd_hi = fdd_lo;
    for (int32_t c = 1; c < sp->n_col; c++) {
        if (sp->col_fd[c] < fd_lo) fd_lo = sp->col_fd[c];
        if (sp->col_fd[c] > fd_hi) fd_hi = sp->col_fd[c];
        if (sp->col_fdd) {
            if (sp->col_fdd[c] < fdd_lo) fdd_lo = sp->col_fdd[c];
            if (sp->col_fdd[c] > fdd_hi) fdd_hi = sp->col_fdd[c];
        }
    }
    double span_fd = fd_hi - fd_lo;
    double span_fdd = fdd_hi - fdd_lo;
    lk->inv_scale_fd = (span_fd > 0.0) ? (1.0 / span_fd) : 1.0;
    lk->inv_scale_fdd = (span_fdd > 0.0) ? (1.0 / span_fdd) : 1.0;
}

static inline int32_t vn_col_lookup_find(const vn_col_lookup *lk, double fd_loc, double fdd) {
    if (lk->n_col <= 1 || !lk->col_fd) return 0;
    if (lk->uniform_1d) {
        int32_t ci = (int32_t)floor((fd_loc - lk->fd0) * lk->inv_dfd + 0.5);
        if (ci < 0) ci = 0;
        if (ci >= lk->n_col) ci = lk->n_col - 1;
        return ci;
    }
    int32_t best = 0;
    double best_d2 = DBL_MAX;
    for (int32_t c = 0; c < lk->n_col; c++) {
        double d1 = (fd_loc - lk->col_fd[c]) * lk->inv_scale_fd;
        double d2 = lk->col_fdd ? ((fdd - lk->col_fdd[c]) * lk->inv_scale_fdd) : 0.0;
        double dist2 = d1 * d1 + d2 * d2;
        if (dist2 < best_d2) {
            best_d2 = dist2;
            best = c;
        }
    }
    return best;
}

static inline int32_t vn_col_lookup_find_seg(const vn_col_lookup *lk, int32_t s, double fd_loc, double fdd) {
    if (lk->n_col <= 1 || !lk->col_fd) return 0;
    if (!lk->col_fd_u) return vn_col_lookup_find(lk, fd_loc, fdd);
    if (lk->uniform_1d) {
        int32_t ci = (int32_t)floor((fd_loc - lk->fd0) * lk->inv_dfd - lk->col_fd_u[s] + 0.5);
        if (ci < 0) ci = 0;
        if (ci >= lk->n_col) ci = lk->n_col - 1;
        return ci;
    }
    return vn_col_lookup_find(lk, fd_loc - lk->col_fd_u[s] * lk->col_dfd, fdd);
}

/* Bank coordinate bounds [lo, hi) across all 4 dimensions; returns 0 if the bank is empty. */
typedef struct {
    int32_t lo[VN_NDIM];
    int32_t hi[VN_NDIM];
    int64_t n[VN_NDIM];
    int64_t total;
    int f_only_col0; /* 1 iff gen[1][0] == 0 && gen[2][0] == 0 */
} vn_bank_bounds;

static inline int vn_bank_bounds_init(const vn_bank_tile *bank, vn_bank_bounds *b) {
    b->total = 1;
    int nd = bank->ndim;
    if (nd < 1) nd = 1;
    if (nd > VN_NDIM) nd = VN_NDIM;
    for (int d = 0; d < VN_NDIM; d++) {
        if (d < nd) {
            b->lo[d] = bank->lo[d];
            b->hi[d] = bank->hi[d];
            if (b->hi[d] <= b->lo[d]) {
                b->n[d] = 0;
                b->total = 0;
            } else {
                b->n[d] = (int64_t)b->hi[d] - (int64_t)b->lo[d];
                b->total *= b->n[d];
            }
        } else {
            if (bank->hi[d] > bank->lo[d]) {
                b->lo[d] = bank->lo[d];
                b->hi[d] = bank->hi[d];
                b->n[d] = (int64_t)b->hi[d] - (int64_t)b->lo[d];
                b->total *= b->n[d];
            } else {
                b->lo[d] = bank->lo[d];
                b->hi[d] = bank->lo[d] + 1;
                b->n[d] = 1;
            }
        }
    }
    b->f_only_col0 = (bank->gen[1][0] == 0.0 && bank->gen[2][0] == 0.0);
    return b->total > 0;
}

static inline void vn_bank_eval_lam(const vn_bank_tile *bank, int32_t c0, int32_t c1, int32_t c2,
                                    double lam[VN_NPHYS]) {
    double x0 = (double)c0 + bank->shift[0];
    double x1 = (double)c1 + bank->shift[1];
    double x2 = (double)c2 + bank->shift[2];
    for (int d = 0; d < VN_NPHYS; d++) {
        lam[d] = bank->origin[d] + bank->gen[d][0] * x0 + bank->gen[d][1] * x1 + bank->gen[d][2] * x2;
    }
}

/* Compact survivor staging record (for deterministic thread-safe collection). */
typedef struct {
    int32_t c[VN_NDIM];
    double lam[VN_NPHYS];
    float stat;
    int32_t aux;
} vn_surv_rec;

/* Growable temporary array of vn_surv_rec (uses malloc/realloc, freed before returning). */
typedef struct {
    vn_surv_rec *data;
    int64_t n;
    int64_t cap;
} vn_surv_vec;

static inline void vn_surv_vec_init(vn_surv_vec *v) {
    v->data = NULL;
    v->n = 0;
    v->cap = 0;
}

static inline void vn_surv_vec_free(vn_surv_vec *v) {
    free(v->data);
    v->data = NULL;
    v->n = 0;
    v->cap = 0;
}

static inline int vn_surv_vec_push(vn_surv_vec *v, const vn_surv_rec *r) {
    if (v->n == v->cap) {
        int64_t ncap = v->cap ? v->cap * 2 : 256;
        vn_surv_rec *nd = (vn_surv_rec *)realloc(v->data, (size_t)ncap * sizeof *nd);
        if (!nd) return 0;
        v->data = nd;
        v->cap = ncap;
    }
    v->data[v->n++] = *r;
    return 1;
}

/* Write sorted survivors into `out` (allocating/growing from `arena` if needed). Implemented in combine_dispatch.c. */
vn_status vn_comb_finalize_survivors(vn_survivors *out, vn_arena *arena, vn_surv_rec *recs, int64_t n_recs,
                                     uint32_t shift_id);

/* Common validation for vn_segspectra. */
vn_status vn_comb_validate_spectra(const vn_segspectra *sp, vn_emission req_emit, int32_t min_seg);

/* Per-combiner internal entry points. */
vn_status vn_incoh_direct_full(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                               const vn_box *box, const vn_tile_geom *tile, const vn_select_spec *sel,
                               vn_arena *arena, vn_survivors *out, vn_counters *cnt);
vn_status vn_incoh_direct_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl,
                               float *stat, vn_counters *cnt);

vn_status vn_incoh_tree_full(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                             const vn_box *box, const vn_tile_geom *tile, const vn_select_spec *sel,
                             vn_arena *arena, vn_survivors *out, vn_counters *cnt);
vn_status vn_incoh_tree_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl,
                             float *stat, vn_counters *cnt);

vn_status vn_coh_segcomb_full(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                              const vn_box *box, const vn_tile_geom *tile, const vn_select_spec *sel,
                              vn_arena *arena, vn_survivors *out, vn_counters *cnt);
vn_status vn_coh_segcomb_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl,
                              float *stat, vn_counters *cnt);

/* F-stat stream: group-streamed COH_SEGCOMB/rec list evaluator (0-ULP bit-identical to vn_coh_segcomb_list).
 * fill_fn fills segments [s_lo, s_hi) into blk_data (segment s at offset (s - s_lo) * seg_stride).
 * Returns VN_ENOTIMPL if the stage/template batch does not use a streaming-capable fast path (caller falls back). */
typedef vn_status (*vn_seg_stream_fill_fn)(void *fill_ctx, int32_t s_lo, int32_t s_hi,
                                           const uint8_t *col_mask, const int64_t *slot_lo, const int64_t *slot_hi,
                                           const uint64_t *bin_mask_all, int64_t bin_mask_words,
                                           float *blk_data, vn_counters *cnt);

vn_status vn_x_coh_segcomb_list_stream(const vn_combine_spec *spec, const vn_segspectra *sp_meta,
                                       const vn_templates *tpl, const int64_t *batch_offs, int64_t n_batches,
                                       float *stat, vn_seg_stream_fill_fn fill_fn, void *fill_ctx,
                                       float *blk_data, int32_t blk_seg_cap, int prune_en,
                                       vn_counters *cnt, double *sp_ns_out, double *cb_ns_out);

vn_status vn_coh_direct_full(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                             const vn_box *box, const vn_tile_geom *tile, const vn_select_spec *sel,
                             vn_arena *arena, vn_survivors *out, vn_counters *cnt);
vn_status vn_coh_direct_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl,
                             float *stat, vn_counters *cnt);

vn_status vn_maxplus_full(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                          const vn_box *box, const vn_tile_geom *tile, const vn_select_spec *sel,
                          vn_arena *arena, vn_survivors *out, vn_counters *cnt);
vn_status vn_maxplus_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl,
                          float *stat, vn_counters *cnt);
vn_status vn_maxplus_trace_impl(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_survivors *s,
                                int64_t i, int32_t *path, vn_counters *cnt);

/* Shared coherent single-block evaluator (implemented in coh_segcomb.c, used by maxplus.c for COH-HMM). */
typedef struct {
    const vn_segspectra *sp;
    vn_col_lookup col_lk;
    double *col_cr;
    double *col_sr;
    int *blk_unif;
    double *blk_h;
    int32_t s_start;
    int32_t N;
    int32_t G;
    int32_t M_act;
    double m2;
    double inv_df_seg;
} vn_coh_block_ctx;

vn_status vn_coh_block_ctx_init(vn_coh_block_ctx *ctx, const vn_segspectra *sp, int32_t N, int32_t G);
void vn_coh_block_ctx_free(vn_coh_block_ctx *ctx);
void vn_coh_block_row_eval(const vn_coh_block_ctx *ctx, int32_t g, double f0, double fd, double fdd,
                           double f_step, int32_t Nf, int use_avx2, float *out);

/* Multi-harmonic emission for MAXPLUS_TRACK (internal). out = power spectra on sp[0]'s bins with
 * out[s][c][j] = sum_h sp[h][s][c][bin of harm[h] f_j] (bin-exact mapping required, harm[0] = 1, segment midpoints
 * equal to 1e-5 T_seg); metadata alias sp[0].
 * *n_uncovered (may be NULL): interior fundamental bins whose harmonic bin lies outside some sp[h]. EXACT. */
vn_status vn_segspectra_harmonic_sum(const vn_segspectra *const *sp, const int32_t *harm, int32_t n_h,
                                     vn_arena *arena, vn_segspectra *out, int64_t *n_uncovered, vn_counters *cnt);

/* Executed-track frequency: the frequency an INCOH_TREE survivor reports. The executed track of template (c0, c1, c2)
 * is offset from the bank point lam(c0, c1, c2) by a constant: the root-scan pointer shift msh = floor(d mid_slope + 0.5)
 * against the Brady path's own d mid_slope (odd d: +1/2 bin at mid_slope 1/2), and, on a CS sub-layer m = c2 - mid, the
 * integer mean-parabola shift fdd_sh = floor(m fdd_sh_scale + 0.5) against the true mean of the sub-layer's parabola
 * increment (1/2 m s <t^2> + m gen02). All other parts of the executed track (centred Brady residual, V shape, leaf
 * collapse) have zero mean over the segments. The certifiers centre the frequency offset on the executed track, and
 * the next stage's children (rect_window around the reported frequency) must too: report lam0 + shift. */
typedef struct {
    int active;
    int32_t mod_t;           /* M_tree - 1 (0: one leaf, no strips) */
    int32_t L_tree;
    int32_t lo1, hi1;        /* bank c1 range (strip partition) */
    int32_t lo2, hi2, R_cs;  /* bank c2 range and CS layer width (2 M_s + 1) */
    double mid_slope;        /* bins per unit d (incoh_tree.c) */
    double fdd_sh_scale;     /* bins per unit m (incoh_tree.c) */
    double df;               /* bin width (Hz) */
    double par_m_hz;         /* 1/2 s <t^2> + gen02: true mean shift per unit m (Hz) */
} vn_tree_fexec;

/* Context of an INCOH_TREE call (incoh_tree.c; used by the CPU tree, the GPU tree and tests). VN_OK and active = 0 when
 * the call has no fexec shift (empty bank); VN_EINVAL on an invalid spec. */
vn_status vn_incoh_tree_fexec_init(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                                   vn_tree_fexec *out);

static inline double vn_tree_fexec_shift(const vn_tree_fexec *x, int32_t c1, int32_t c2) {
    if (!x || !x->active) return 0.0;
    double sh = 0.0;
    if (x->L_tree >= 1 && x->mod_t > 0) {
        int32_t q, d;
        vn_floor_divmod(c1, x->mod_t, &q, &d);
        if (d == 0 && c1 == x->hi1 - 1 && c1 > x->lo1) d = x->mod_t; /* trailing endpoint merged into the last strip */
        double msh = floor((double)d * x->mid_slope + 0.5);
        sh += (msh - (double)d * x->mid_slope) * x->df;
    }
    if (x->R_cs > 1) {
        int32_t li, r;
        vn_floor_divmod(c2 - x->lo2, x->R_cs, &li, &r);
        int32_t c2_start = x->lo2 + li * x->R_cs;
        int32_t rem = x->hi2 - c2_start;
        int32_t nsub = rem < x->R_cs ? rem : x->R_cs;
        int32_t m = c2 - (c2_start + nsub / 2);
        if (m != 0) {
            double fsh = floor((double)m * x->fdd_sh_scale + 0.5);
            sh += fsh * x->df - (double)m * x->par_m_hz;
        }
    }
    return sh;
}

#endif /* VN_COMBINE_INTERNAL_H */
