/* SPDX-License-Identifier: GPL-3.0-or-later */
/* COH_SEGCOMB fftgrid edge-case unit tests:
 *   1. COH_SEGCOMB/rec fftgrid path: G = 35, 52, 54, 128 (single & multi-strip), n_col = 1 & 4 with
 *      col_rot transitions, tight sub-groups straddling 0/1/2 bin edges, sorted & shuffled inputs,
 *      gapped blocks, OOB fringes, inactive segments, AVX2 vs scalar reference & 1T vs 4T bit-exactness.
 *   2. COH_SEGCOMB/xfft fftgrid path: multi-(fd, fdd) O(n) hash grouping, fused zero-padded AVX2 DIF FFT
 *      (G=8->16, G=16->32) + general (G=64->128, G=40->80 FFTW), Mode 1 & Mode 2, n_col = 1 & 4 (both
 *      constant-ci phase-invariance skip and changing-ci col_rot), varying k0[s], OOB fringe blocks +
 *      exact fft_calls counter, shuffled inputs, AVX2 vs scalar reference & 1T vs 4T bit-exactness.
 *   3. vn_children_box fftgrid (VN_ENCL_RECT_WINDOW) path: 1D bitmap (nd=2), 2D single-word bitmap
 *      (len2<=64), 2D multi-word bitmap (len2>64), generation-stamped hash table (area>65536), single-parent
 *      c0 fast path, tiny-bucket path, axis-aligned & tilted-face boxes, asymmetric win_lo/win_hi,
 *      flagged parents, VN_ECONFORM, bit-exact (c0,c1,c2,lam,parent,VN_U_CHILD) vs reference union. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#include "vernier.h"

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static int n_fail = 0, n_check = 0;
#define CHECK(cond)                                                                    \
    do {                                                                               \
        n_check++;                                                                     \
        if (!(cond)) {                                                                 \
            n_fail++;                                                                  \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);            \
        }                                                                              \
    } while (0)

static int f32_bits_eq(float a, float b) {
    uint32_t ua = 0, ub = 0;
    memcpy(&ua, &a, 4);
    memcpy(&ub, &b, 4);
    return ua == ub;
}

static int f64_bits_eq(double a, double b) {
    uint64_t ua = 0, ub = 0;
    memcpy(&ua, &a, 8);
    memcpy(&ub, &b, 8);
    return ua == ub;
}

static void rng_gauss2(const vn_rng_stream *rng, uint64_t idx, float *g0, float *g1) {
    double u1 = vn_rng_u01(rng, 2 * idx) + 1.0e-12;
    double u2 = vn_rng_u01(rng, 2 * idx + 1);
    double r = sqrt(-2.0 * log(u1));
    *g0 = (float)(r * cos(2.0 * M_PI * u2));
    *g1 = (float)(r * sin(2.0 * M_PI * u2));
}

static vn_segspectra make_complex_sp(vn_arena *a, int32_t n_seg, int32_t n_col, int32_t n_bins, int32_t pad_bins,
                                     int32_t P, double T_seg, double cfd0, double cdfd, int gapped,
                                     int vary_k0, int has_inactive, uint64_t seed) {
    vn_segspectra sp;
    memset(&sp, 0, sizeof sp);
    sp.emit = VN_EMIT_COMPLEX;
    sp.n_seg = n_seg;
    sp.n_col = n_col;
    sp.n_bins = n_bins;
    sp.pad_bins = pad_bins;
    sp.P = P;
    sp.n_det_out = 1;
    sp.stride = VN_ROUND_UP((int64_t)n_bins + 2 * (int64_t)pad_bins, VN_ROW_PAD_FLOATS);
    sp.T_seg = T_seg;
    sp.f_het = 200.0;
    sp.t_mid = (double *)vn_arena_alloc(a, (size_t)n_seg * sizeof(double), 0);
    sp.col_fd = (double *)vn_arena_alloc(a, (size_t)n_col * sizeof(double), 0);
    sp.col_fdd = (double *)vn_arena_alloc(a, (size_t)n_col * sizeof(double), 0);
    sp.subbin_u = (double *)vn_arena_alloc(a, (size_t)n_seg * sizeof(double), 0);
    sp.abc = (double *)vn_arena_alloc(a, (size_t)n_seg * 3u * sizeof(double), 0);
    sp.k0 = (int64_t *)vn_arena_alloc(a, (size_t)n_seg * sizeof(int64_t), 0);
    sp.seg_active = (uint8_t *)vn_arena_alloc(a, (size_t)n_seg * sizeof(uint8_t), 0);
    size_t ntot = (size_t)n_seg * (size_t)n_col * (size_t)sp.stride * 4u;
    sp.data = (float *)vn_arena_alloc(a, ntot * sizeof(float), 0);

    vn_rng_stream rng = vn_rng_stream_make(seed, 0, 0, VN_RNG_TEST, 9);
    for (int32_t s = 0; s < n_seg; s++) {
        double gap = (gapped && (s % 7 == 4)) ? 0.41 * T_seg : 0.0;
        sp.t_mid[s] = ((double)s - 0.5 * (double)(n_seg - 1)) * T_seg + gap;
        sp.subbin_u[s] = 0.0;
        sp.k0[s] = vary_k0 ? (int64_t)((s % 5) - 2) : 0;
        sp.seg_active[s] = (has_inactive && (s % 13 == 6)) ? 0u : 1u;
        sp.abc[3 * s + 0] = 1.15 + 0.12 * sin(0.3 * (double)s);
        sp.abc[3 * s + 1] = 0.92 + 0.08 * cos(0.4 * (double)s);
        sp.abc[3 * s + 2] = 0.14 * sin(0.2 * (double)s);
    }
    for (int32_t c = 0; c < n_col; c++) {
        sp.col_fd[c] = cfd0 + (double)c * cdfd;
        sp.col_fdd[c] = 0.0;
    }
    for (int32_t s = 0; s < n_seg; s++) {
        double A = sp.abc[3 * s + 0], B = sp.abc[3 * s + 1], C = sp.abc[3 * s + 2];
        double l00 = sqrt(0.5 * A);
        double l10 = (0.5 * C) / l00;
        double l11 = sqrt(0.5 * B - l10 * l10);
        for (int32_t c = 0; c < n_col; c++) {
            for (int64_t b = 0; b < sp.stride; b++) {
                uint64_t idx = ((uint64_t)s * (uint64_t)n_col + (uint64_t)c) * (uint64_t)sp.stride + (uint64_t)b;
                float z0r, z1r, z0i, z1i;
                rng_gauss2(&rng, 2 * idx, &z0r, &z1r);
                rng_gauss2(&rng, 2 * idx + 1, &z0i, &z1i);
                float *p = sp.data + idx * 4u;
                p[0] = (float)(l00 * z0r);
                p[1] = (float)(l00 * z0i);
                p[2] = (float)(l10 * z0r + l11 * z1r);
                p[3] = (float)(l10 * z0i + l11 * z1i);
            }
        }
    }
    return sp;
}

/* 1. COH_SEGCOMB/rec fftgrid path: G = 35, 52, 54, 128, n_col = 1 & 4, bin-edge straddling, 1T vs 4T. */
static void test_fg_rec_edges(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);

    const int32_t G_cases[4] = {35, 52, 54, 128};
    const int32_t N_cases[4] = {3, 2, 2, 2};
    const double T_seg = 120.0;
    const int32_t P = 2;
    const double df = 1.0 / ((double)P * T_seg);

    for (int gi = 0; gi < 4; gi++) {
        int32_t G = G_cases[gi];
        int32_t N = N_cases[gi];
        int32_t n_seg = N * G;
        for (int mode = 0; mode < 4; mode++) {
            /* mode 0: n_col=1, uniform, sorted ascending f, tight fftgrid spacing (n_bins_sg = 1..3)
             * mode 1: n_col=4, uniform, col_rot transitions across G, shuffled input
             * mode 2: n_col=4, gapped (is_unif=0), OOB fringe templates
             * mode 3: n_col=2, uniform, inactive segments (all_active=0) */
            int32_t n_col = (mode == 0) ? 1 : ((mode == 3) ? 2 : 4);
            int gapped = (mode == 2);
            int has_inactive = (mode == 3);
            size_t mk = vn_arena_mark(a);
            vn_segspectra sp = make_complex_sp(a, n_seg, n_col, 192, 12, P, T_seg, -1.5e-7, 1.0e-7,
                                               gapped, (mode == 1), has_inactive,
                                               9100u + (uint64_t)gi * 10u + (uint64_t)mode);

            const int32_t clens[7] = {1, 7, 17, 37, 65, 95, 29};
            const int32_t n_cls = 42;
            int64_t n_tpl = 0;
            for (int32_t c = 0; c < n_cls; c++) n_tpl += clens[c % 7];

            vn_templates tpl;
            memset(&tpl, 0, sizeof tpl);
            tpl.n = n_tpl;
            tpl.cap = n_tpl;
            for (int d = 0; d < VN_NDIM; d++) tpl.c[d] = (int32_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(int32_t), 0);
            for (int d = 0; d < VN_NPHYS; d++) tpl.lam[d] = (double *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(double), 0);
            tpl.parent = (int64_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(int64_t), 0);
            tpl.shift_id = (uint32_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(uint32_t), 0);

            int64_t idx = 0;
            for (int32_t c = 0; c < n_cls; c++) {
                double fd = -2.1863e-7 + 4.3711e-7 * ((double)c / (double)(n_cls - 1));
                /* Include strong enough fdd in mode 1 so fd + fdd*t crosses col_fd boundaries within G segments. */
                double fdd = (mode == 1) ? (2.517e-11 * ((c & 1) ? 1.0 : -1.0)) : (-5.0e-12 + 1.0e-11 * ((double)(c % 9) / 8.0));
                int32_t L = clens[c % 7];
                double f_step = ((c % 3 == 0) ? 0.015 : ((c % 3 == 1) ? 0.028 : 0.06)) * df;
                double f0 = (mode == 2 && c == 0) ? (-15.0 * df) : ((40.0 + (double)(c % 60) + 0.48) * df);
                for (int32_t j = 0; j < L; j++) {
                    tpl.c[0][idx] = (int32_t)idx;
                    tpl.c[1][idx] = c;
                    tpl.c[2][idx] = j;
                    tpl.c[3][idx] = 0;
                    tpl.lam[0][idx] = f0 + (double)j * f_step;
                    tpl.lam[1][idx] = fd;
                    tpl.lam[2][idx] = fdd;
                    tpl.parent[idx] = c;
                    tpl.shift_id[idx] = 0;
                    idx++;
                }
            }
            if (mode == 1) {
                /* Deterministically shuffle to test non-monotonic input handling inside fg_rec hash grouper. */
                vn_rng_stream rng = vn_rng_stream_make(9200u + (uint64_t)gi, 0, 0, VN_RNG_TEST, 0);
                for (int64_t i = n_tpl - 1; i > 0; i--) {
                    int64_t j = (int64_t)(vn_rng_u01(&rng, (uint64_t)i) * (double)(i + 1));
                    if (j >= i) j = i - 1;
                    for (int d = 0; d < 3; d++) {
                        double td = tpl.lam[d][i]; tpl.lam[d][i] = tpl.lam[d][j]; tpl.lam[d][j] = td;
                    }
                }
            }

            float *st_a = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
            float *st_a4 = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
            float *st_s = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
            vn_combine_spec csp_a = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO,
                                     N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec csp_s = csp_a;
            csp_s.backend = VN_BACKEND_SCALAR;

#ifdef _OPENMP
            omp_set_num_threads(1);
#endif
            CHECK(vn_combine_list(&csp_a, &sp, &tpl, st_a, NULL) == VN_OK);
            CHECK(vn_combine_list(&csp_s, &sp, &tpl, st_s, NULL) == VN_OK);
#ifdef _OPENMP
            omp_set_num_threads(4);
            CHECK(vn_combine_list(&csp_a, &sp, &tpl, st_a4, NULL) == VN_OK);
            omp_set_num_threads(1);
#else
            memcpy(st_a4, st_a, (size_t)n_tpl * sizeof(float));
#endif
            double max_rel = 0.0;
            int thr_eq = 1;
            for (int64_t i = 0; i < n_tpl; i++) {
                double diff = fabs((double)st_a[i] - (double)st_s[i]);
                double rel = diff / (fabs((double)st_s[i]) + 1.0);
                if (rel > max_rel) max_rel = rel;
                if (!f32_bits_eq(st_a[i], st_a4[i])) thr_eq = 0;
            }
            CHECK(max_rel <= 5.0e-4);
            CHECK(thr_eq);
            vn_arena_release(a, mk);
        }
    }
    vn_arena_destroy(a);
}

/* 2. COH_SEGCOMB/xfft fftgrid path: G=8->16, G=16->32 (fused), G=64->128, G=40->80 (FFTW), Mode 1 & 2,
 *    n_col = 1 & 4 (constant-ci skip + changing-ci col_rot), varying k0[s], OOB fringe + exact fft_calls. */
static void test_fg_xfft_edges(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);

    const struct { int32_t G, N, N_fft; } cases[4] = {
        {8, 6, 16},
        {16, 4, 32},
        {64, 2, 128},
        {40, 2, 80},
    };
    const double T_seg = 100.0;
    const int32_t P = 2;
    const double df = 1.0 / ((double)P * T_seg);

    for (int ci = 0; ci < 4; ci++) {
        int32_t G = cases[ci].G, N = cases[ci].N, N_fft = cases[ci].N_fft;
        int32_t n_seg = N * G;
        double df_grid = 1.0 / ((double)N_fft * T_seg);
        for (int mode = 0; mode < 4; mode++) {
            /* mode 0: Mode 1 (fdd==0), n_col=1, in-bounds, sorted
             * mode 1: Mode 2 (fdd!=0), n_col=4, constant-ci across G (phase-invariance skip), vary_k0=1
             * mode 2: Mode 2 (fdd!=0), n_col=4, strong fdd forcing ci transitions inside G (do_col_rot=1), shuffled
             * mode 3: Mode 2 (fdd!=0), n_col=2, OOB fringe blocks mixed with in-bounds blocks */
            int32_t n_col = (mode == 0) ? 1 : ((mode == 3) ? 2 : 4);
            int vary_k0 = (mode == 1);
            size_t mk = vn_arena_mark(a);
            vn_segspectra sp = make_complex_sp(a, n_seg, n_col, 160, 8, P, T_seg, -1.5e-7, 1.0e-7,
                                               0, vary_k0, 0, 9300u + (uint64_t)ci * 10u + (uint64_t)mode);

            const int32_t n_cls = 28;
            const int32_t n_blk_per_cls = 3;
            const int32_t ch_per_blk = (N_fft >= 32) ? 9 : 7;
            int64_t n_tpl = (int64_t)n_cls * (int64_t)n_blk_per_cls * (int64_t)ch_per_blk;

            vn_templates tpl;
            memset(&tpl, 0, sizeof tpl);
            tpl.n = n_tpl;
            tpl.cap = n_tpl;
            for (int d = 0; d < VN_NDIM; d++) tpl.c[d] = (int32_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(int32_t), 0);
            for (int d = 0; d < VN_NPHYS; d++) tpl.lam[d] = (double *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(double), 0);
            tpl.parent = (int64_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(int64_t), 0);
            tpl.shift_id = (uint32_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(uint32_t), 0);

            int64_t idx = 0;
            for (int32_t c = 0; c < n_cls; c++) {
                double fd = -1.8e-7 + 3.6e-7 * ((double)c / (double)(n_cls - 1));
                double fdd = (mode == 0) ? 0.0
                           : (mode == 2) ? (1.2e-10 * ((c & 1) ? 1.0 : -1.0))
                           : (-1.0e-12 + 2.0e-12 * ((double)(c % 7) / 6.0));
                for (int32_t b = 0; b < n_blk_per_cls; b++) {
                    /* Keep all children inside one half-bin w_blk = df / 2 so they form a single on-grid FFT block. */
                    double f_base = (mode == 3 && c < 3 && b == 0)
                        ? (-10.0 * df) /* guaranteed OOB */
                        : ((30.0 + (double)((c * 3 + b) % 70) + 0.01) * df);
                    for (int32_t m = 0; m < ch_per_blk; m++) {
                        tpl.c[0][idx] = (int32_t)idx;
                        tpl.c[1][idx] = c;
                        tpl.c[2][idx] = m;
                        tpl.c[3][idx] = 0;
                        tpl.lam[0][idx] = f_base + (double)m * df_grid;
                        tpl.lam[1][idx] = fd;
                        tpl.lam[2][idx] = fdd;
                        tpl.parent[idx] = c;
                        tpl.shift_id[idx] = 0;
                        idx++;
                    }
                }
            }
            if (mode == 2) {
                vn_rng_stream rng = vn_rng_stream_make(9400u + (uint64_t)ci, 0, 0, VN_RNG_TEST, 0);
                for (int64_t i = n_tpl - 1; i > 0; i--) {
                    int64_t j = (int64_t)(vn_rng_u01(&rng, (uint64_t)i) * (double)(i + 1));
                    if (j >= i) j = i - 1;
                    for (int d = 0; d < 3; d++) {
                        double td = tpl.lam[d][i]; tpl.lam[d][i] = tpl.lam[d][j]; tpl.lam[d][j] = td;
                    }
                }
            }

            float *st_a = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
            float *st_a4 = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
            float *st_s = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
            vn_combine_spec csp_a = {VN_COMB_COH_SEGCOMB, VN_VAR_XFFT, VN_BACKEND_AUTO,
                                     N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec csp_s = csp_a;
            csp_s.backend = VN_BACKEND_SCALAR;
            vn_counters cnt_a, cnt_s;
            vn_counters_zero(&cnt_a);
            vn_counters_zero(&cnt_s);

#ifdef _OPENMP
            omp_set_num_threads(1);
#endif
            CHECK(vn_combine_list(&csp_a, &sp, &tpl, st_a, &cnt_a) == VN_OK);
            CHECK(vn_combine_list(&csp_s, &sp, &tpl, st_s, &cnt_s) == VN_OK);
#ifdef _OPENMP
            omp_set_num_threads(4);
            CHECK(vn_combine_list(&csp_a, &sp, &tpl, st_a4, NULL) == VN_OK);
            omp_set_num_threads(1);
#else
            memcpy(st_a4, st_a, (size_t)n_tpl * sizeof(float));
#endif
            double max_rel = 0.0;
            int thr_eq = 1;
            for (int64_t i = 0; i < n_tpl; i++) {
                double diff = fabs((double)st_a[i] - (double)st_s[i]);
                double rel = diff / (fabs((double)st_s[i]) + 1.0);
                if (rel > max_rel) max_rel = rel;
                if (!f32_bits_eq(st_a[i], st_a4[i])) thr_eq = 0;
            }
            CHECK(max_rel <= 5.0e-4);
            CHECK(thr_eq);
            /* Verify exact FFT call count & unit counters match scalar even with OOB fringe blocks. */
            CHECK(cnt_a.u[VN_U_TEMPLATE] == cnt_s.u[VN_U_TEMPLATE]);
            CHECK(cnt_a.u[VN_U_CHILD_TERM] == cnt_s.u[VN_U_CHILD_TERM]);
            for (int fc = 0; fc < VN_FFT_NCLASS; fc++) {
                CHECK(cnt_a.fft_calls[fc] == cnt_s.fft_calls[fc]);
            }
            vn_arena_release(a, mk);
        }
    }
    vn_arena_destroy(a);
}

/* Reference oracle for vn_children_box on fftgrid: builds the exact deduplicated (first-parent-wins)
 * sorted union of single-parent children from independent per-parent calls + vn_bank_contains. */
typedef struct {
    int32_t c0, c1, c2;
    int64_t parent;
    double l0, l1, l2;
} ref_child;

static int cmp_ref_child(const void *pa, const void *pb) {
    const ref_child *a = (const ref_child *)pa, *b = (const ref_child *)pb;
    if (a->c0 != b->c0) return (a->c0 < b->c0) ? -1 : 1;
    if (a->c1 != b->c1) return (a->c1 < b->c1) ? -1 : 1;
    if (a->c2 != b->c2) return (a->c2 < b->c2) ? -1 : 1;
    if (a->parent != b->parent) return (a->parent < b->parent) ? -1 : 1;
    return 0;
}

static void verify_children_rect_case(vn_arena *a, const vn_stage_spec *s_ch, const vn_bank_tile *bt_ch,
                                      const vn_stage_spec *s_par, const vn_survivors *sv,
                                      const vn_box *box, const vn_tile_geom *tile) {
    size_t mk = vn_arena_mark(a);
    vn_templates ch_all = {0};
    vn_counters cnt_all;
    vn_counters_zero(&cnt_all);
    int64_t mx_all = -1;
    CHECK(vn_children_box(s_ch, bt_ch, s_par, sv, 0, sv->t.n, box, tile, a, &ch_all, &cnt_all, &mx_all) == VN_OK);

    /* Independent oracle: enumerate each active parent via exact box formula + vn_bank_contains. */
    int nd = bt_ch->ndim;
    int expl = 0;
    for (int d = 0; d < 3; d++) expl |= (s_ch->bank.win_lo[d] != 0 || s_ch->bank.win_hi[d] != 0);
    int32_t wlo[3], whi[3];
    for (int d = 0; d < 3; d++) {
        wlo[d] = expl ? s_ch->bank.win_lo[d] : -s_ch->bank.win[d];
        whi[d] = expl ? s_ch->bank.win_hi[d] : s_ch->bank.win[d];
    }

    size_t cap = 4096u, n_raw = 0;
    ref_child *raw = (ref_child *)malloc(cap * sizeof(ref_child));
    CHECK(raw != NULL);
    int64_t mx_ref = 0;

    for (int64_t p = 0; p < sv->t.n; p++) {
        if (sv->flags && (sv->flags[p] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) continue;
        double y[3] = {0.0, 0.0, 0.0};
        for (int d = 0; d < nd; d++) {
            y[d] = (sv->t.lam[d][p] - bt_ch->origin[d]) / bt_ch->gen[d][d] - bt_ch->shift[d];
        }
        int64_t lo[3] = {0, 0, 0}, hi[3] = {0, 0, 0};
        int64_t na = 1;
        for (int d = 0; d < nd; d++) {
            int64_t r = (int64_t)floor(y[d] + 0.5);
            lo[d] = r + wlo[d];
            hi[d] = r + whi[d];
            na *= (hi[d] - lo[d] + 1);
        }
        if (na > mx_ref) mx_ref = na;
        for (int64_t c0 = lo[0]; c0 <= hi[0]; c0++) {
            if (c0 < bt_ch->lo[0] || c0 >= bt_ch->hi[0]) continue;
            for (int64_t c1 = lo[1]; c1 <= hi[1]; c1++) {
                if (c1 < bt_ch->lo[1] || c1 >= bt_ch->hi[1]) continue;
                for (int64_t c2 = lo[2]; c2 <= hi[2]; c2++) {
                    if (c2 < bt_ch->lo[2] || c2 >= bt_ch->hi[2]) continue;
                    int32_t cc[4] = {(int32_t)c0, (int32_t)c1, (int32_t)c2, 0};
                    if (!vn_bank_contains(bt_ch, box, tile, cc, 0)) continue;
                    if (n_raw == cap) {
                        cap *= 2u;
                        raw = (ref_child *)realloc(raw, cap * sizeof(ref_child));
                        CHECK(raw != NULL);
                    }
                    raw[n_raw].c0 = (int32_t)c0;
                    raw[n_raw].c1 = (int32_t)c1;
                    raw[n_raw].c2 = (int32_t)c2;
                    raw[n_raw].parent = p;
                    raw[n_raw].l0 = bt_ch->origin[0] + bt_ch->gen[0][0] * ((double)c0 + bt_ch->shift[0]);
                    raw[n_raw].l1 = bt_ch->origin[1] + bt_ch->gen[1][1] * ((double)c1 + bt_ch->shift[1]);
                    raw[n_raw].l2 = bt_ch->origin[2] + bt_ch->gen[2][2] * ((double)c2 + bt_ch->shift[2]);
                    n_raw++;
                }
            }
        }
    }

    CHECK(mx_all == mx_ref);
    CHECK(cnt_all.u[VN_U_CHILD] == (uint64_t)n_raw);
    qsort(raw, n_raw, sizeof(ref_child), cmp_ref_child);
    size_t n_uniq = 0;
    for (size_t i = 0; i < n_raw; i++) {
        if (i == 0 || raw[i].c0 != raw[i - 1].c0 || raw[i].c1 != raw[i - 1].c1 || raw[i].c2 != raw[i - 1].c2) {
            raw[n_uniq++] = raw[i];
        }
    }
    CHECK((size_t)ch_all.n == n_uniq);
    if ((size_t)ch_all.n == n_uniq) {
        int exact_ok = 1;
        for (size_t i = 0; i < n_uniq; i++) {
            if (ch_all.c[0][i] != raw[i].c0 || ch_all.c[1][i] != raw[i].c1 ||
                ch_all.c[2][i] != raw[i].c2 || ch_all.c[3][i] != 0 ||
                ch_all.parent[i] != raw[i].parent ||
                !f64_bits_eq(ch_all.lam[0][i], raw[i].l0) ||
                !f64_bits_eq(ch_all.lam[1][i], raw[i].l1) ||
                !f64_bits_eq(ch_all.lam[2][i], raw[i].l2)) {
                exact_ok = 0;
                break;
            }
        }
        CHECK(exact_ok);
    }
    free(raw);
    vn_arena_release(a, mk);
}

/* 3. vn_children_box fftgrid (VN_ENCL_RECT_WINDOW) across all dedup regimes + edge cases. */
static void test_fg_children_rect_edges(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);

    /* Test 5 distinct fftgrid geometries exercising:
     *   case 0: 2D (nd=2, len2==1) -> 1D packed bitmap fast path + single-parent c0 path
     *   case 1: 3D (nd=3, len2<=64, area<=65536) -> 2D single-word bitmap fast path + overlapping parents + flags
     *   case 2: 3D (nd=3, len2>64, area<=65536) -> 2D multi-word bitmap fast path + asymmetric win_lo/win_hi
     *   case 3: 3D (nd=3, area>65536) -> generation-stamped hash table fast path
     *   case 4: 3D tilted age box (rect_at_fmax=0) -> clean fallback to general path */
    for (int tc = 0; tc < 5; tc++) {
        vn_box box;
        memset(&box, 0, sizeof box);
        box.ref_time_gps = 1384743618.0;
        box.f[0] = 200.0;
        box.f[1] = (tc == 4) ? 200.01 : 200.002;
        box.fd_rule = VN_FD_AGE;
        box.tau_s = 10414008000.0;
        box.fdd_rule = (tc == 0) ? VN_FDD_RANGE : VN_FDD_AGE;
        box.fdd[0] = 0.0;
        box.fdd[1] = 0.0;
        box.fdd_k_hi = 5.0;
        box.rect_at_fmax = (tc == 4) ? 0 : 1;
        box.pad_r2 = 1;

        vn_tile_geom tile;
        memset(&tile, 0, sizeof tile);
        tile.f[0] = box.f[0];
        tile.f[1] = box.f[1];
        tile.fd[0] = -box.f[1] / box.tau_s;
        tile.fd[1] = 0.0;
        tile.fdd[0] = 0.0;
        tile.fdd[1] = (tc == 0) ? 0.0 : (box.fdd_k_hi * box.f[1] / (box.tau_s * box.tau_s));
        tile.f_c = 0.5 * (tile.f[0] + tile.f[1]);
        tile.fd_c = 0.5 * (tile.fd[0] + tile.fd[1]);
        tile.fdd_c = 0.5 * (tile.fdd[0] + tile.fdd[1]);

        vn_stage_spec s_par, s_ch;
        memset(&s_par, 0, sizeof s_par);
        memset(&s_ch, 0, sizeof s_ch);
        s_par.k = 0; s_par.T = 4000.0; s_par.L = 400000.0; s_par.N = 100;
        s_par.bank.kind = VN_BANK_FFTGRID; s_par.bank.lattice = VN_BANK_FFTGRID;
        s_par.bank.metric = VN_METRIC_SEMI; s_par.bank.mu = 0.30;

        s_ch.k = 1; s_ch.T = 4000.0; s_ch.L = 400000.0; s_ch.N = 100;
        s_ch.bank.kind = VN_BANK_CHILDREN; s_ch.bank.lattice = VN_BANK_FFTGRID;
        s_ch.bank.metric = VN_METRIC_SEMI; s_ch.bank.mu = 0.30;
        s_ch.bank.enclosure = VN_ENCL_RECT_WINDOW;
        s_ch.bank.m_max = 16384;
        if (tc == 0) {
            s_ch.bank.step[0] = 5.0e-5;
            s_ch.bank.step[1] = 2.0e-11;
            s_ch.bank.step[2] = 0.0;
            s_ch.bank.win[0] = 2; s_ch.bank.win[1] = 3; s_ch.bank.win[2] = 0;
        } else if (tc == 1) {
            s_ch.bank.step[0] = 5.0e-5;
            s_ch.bank.step[1] = 4.0e-10;
            s_ch.bank.step[2] = 5.0e-19;
            s_ch.bank.win[0] = 2; s_ch.bank.win[1] = 2; s_ch.bank.win[2] = 2;
        } else if (tc == 2) {
            /* len2 > 64 (~92), len1 ~48 -> area ~4400 <= 65536 (2D multi-word bitmap!) + asymmetric window */
            s_ch.bank.step[0] = 5.0e-5;
            s_ch.bank.step[1] = 4.0e-10;
            s_ch.bank.step[2] = 1.0e-19;
            s_ch.bank.win_lo[0] = -1; s_ch.bank.win_hi[0] = 2;
            s_ch.bank.win_lo[1] = -2; s_ch.bank.win_hi[1] = 1;
            s_ch.bank.win_lo[2] = -3; s_ch.bank.win_hi[2] = 2;
        } else if (tc == 3) {
            /* area > 65536 (~400 x 300 = 120,000) -> generation-stamped hash table! */
            s_ch.bank.step[0] = 5.0e-5;
            s_ch.bank.step[1] = 5.0e-11;
            s_ch.bank.step[2] = 3.0e-20;
            s_ch.bank.win[0] = 1; s_ch.bank.win[1] = 2; s_ch.bank.win[2] = 2;
        } else {
            s_ch.bank.step[0] = 1.0e-4;
            s_ch.bank.step[1] = 5.0e-10;
            s_ch.bank.step[2] = 5.0e-19;
            s_ch.bank.win[0] = 2; s_ch.bank.win[1] = 2; s_ch.bank.win[2] = 2;
        }

        vn_bank_tile bt_ch;
        vn_rng_stream r1 = vn_rng_stream_make(9500u + (uint64_t)tc, 1, VN_RNG_TILE_BOX, VN_RNG_CHILD_SHIFT, 1);
        CHECK(vn_bank_realise(&s_ch, &box, &tile, &r1, &bt_ch) == VN_OK);

        /* Place 48 parents including exact corners, interior overlapping clusters, and out-of-box edges. */
        const int64_t n_par = 48;
        size_t mk = vn_arena_mark(a);
        vn_survivors sv;
        CHECK(vn_survivors_alloc(a, n_par, 0, &sv) == VN_OK);
        sv.t.n = n_par;
        vn_rng_stream prng = vn_rng_stream_make(9600u + (uint64_t)tc, 0, 0, VN_RNG_TEST, 0);
        for (int64_t p = 0; p < n_par; p++) {
            double u0, u1, u2;
            if (p < 8) {
                /* Exact corners & edges of the tile box */
                u0 = (p & 1) ? 1.0 : 0.0;
                u1 = (p & 2) ? 1.0 : 0.0;
                u2 = (p & 4) ? 1.0 : 0.0;
            } else if (p < 28) {
                /* Tightly overlapping cluster around center c0 so multiple parents collide in the same c0 bucket */
                u0 = 0.5 + 0.005 * (double)((p % 3) - 1);
                u1 = (p == 8) ? 0.0 : ((p == 9) ? 1.0 : vn_rng_u01(&prng, (uint64_t)p * 3u + 1u));
                u2 = (p == 8) ? 0.0 : ((p == 9) ? 1.0 : vn_rng_u01(&prng, (uint64_t)p * 3u + 2u));
            } else {
                u0 = -0.05 + 1.10 * vn_rng_u01(&prng, (uint64_t)p * 3u + 0u);
                u1 = -0.05 + 1.10 * vn_rng_u01(&prng, (uint64_t)p * 3u + 1u);
                u2 = -0.05 + 1.10 * vn_rng_u01(&prng, (uint64_t)p * 3u + 2u);
            }
            sv.t.lam[0][p] = (tile.f[0] - tile.f_c) + u0 * (tile.f[1] - tile.f[0]);
            sv.t.lam[1][p] = (tile.fd[0] - tile.fd_c) + u1 * (tile.fd[1] - tile.fd[0]);
            sv.t.lam[2][p] = (tc == 0) ? 0.0 : ((tile.fdd[0] - tile.fdd_c) + u2 * (tile.fdd[1] - tile.fdd[0]));
            sv.t.c[0][p] = (int32_t)p;
            sv.t.c[1][p] = 0;
            sv.t.c[2][p] = 0;
            sv.t.c[3][p] = 0;
            sv.t.parent[p] = p;
            sv.t.shift_id[p] = 0;
            sv.stat[p] = 100.0f - (float)p;
            /* Flag every 11th parent as CAP_DECLARED or FOLLOWUP to verify skipping. */
            sv.flags[p] = (p == 11) ? VN_SF_CAP_DECLARED : ((p == 22) ? VN_SF_FOLLOWUP : 0u);
        }

        verify_children_rect_case(a, &s_ch, &bt_ch, &s_par, &sv, &box, &tile);

        /* Also verify VN_ECONFORM when m_max is smaller than unclipped window volume. */
        if (tc == 1) {
            vn_stage_spec s_bad = s_ch;
            s_bad.bank.m_max = 10; /* unclipped volume is 5*5*5 = 125 > 10 */
            vn_templates dummy = {0};
            int64_t mx_bad = 0;
            CHECK(vn_children_box(&s_bad, &bt_ch, &s_par, &sv, 0, n_par, &box, &tile, a, &dummy, NULL, &mx_bad) == VN_ECONFORM);
            CHECK(mx_bad == 125);
        }
        vn_arena_release(a, mk);
    }

    vn_arena_destroy(a);
}

int main(void) {
    test_fg_rec_edges();
    test_fg_xfft_edges();
    test_fg_children_rect_edges();
    printf("test_segcomb_fftgrid_edges: %d checks, %d failed\n", n_check, n_fail);
    return n_fail ? 1 : 0;
}
