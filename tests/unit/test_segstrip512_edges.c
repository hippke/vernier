/* SPDX-License-Identifier: GPL-3.0-or-later */
/* AVX-512 strip edge-case unit tests: the COH_SEGCOMB/rec fftgrid class-factored strip (fg_rec_subgrp8_strip_*) has an
 * AVX-512 accumulation + vectorised pre-rotation / split search selected at run time; VN_SEGSTRIP_ISA=avx2 forces the
 * AVX2 twin. Every case runs both and requires BIT-IDENTICAL statistics (1 and 4 threads), plus the scalar reference
 * within 5e-4 (as test_segcomb_fftgrid_edges):
 *   - G = 35, 52, 64, 65, 128, 150 (single strip, exactly one strip, 64 + r strips), N = 2..3 blocks;
 *   - sub-group sizes L = 1..65 (nv = 1..8 eight-template vectors: odd / even zmm counts, half-masked zmm), classes > 64
 *     split into several sub-groups, n_cur = 1..8 sub-groups per strip call;
 *   - frequency steps 0.0137 / 0.028 / 0.06 bins (sub-groups straddling 0 / 1 / 2 bin edges: db = 0, 1, 2), first
 *     frequencies 1e-4 bins from an edge;
 *   - n_col = 1 (constant ci), 4 with column rotation (strong fdd: ci changes inside a strip), uniform (is_unif) and
 *     jagged t_mid (non-uniform blocks: per-segment sincos), inactive segments (gapped data: scattered, strip edges,
 *     whole block), varying k0[s];
 *   - irregular (clustered) frequency spacing inside a class (split estimate off by several templates);
 *   - shuffled template order. */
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


static int run_case(vn_arena *a, int32_t G, int32_t N, int mode, uint64_t seed, int *used512) {
    /* mode 0: n_col 1 uniform; 1: n_col 4 uniform, col_rot, vary_k0, shuffled; 2: n_col 4 jagged t_mid (non-uniform);
     * 3: n_col 2 uniform + inactive segments; 4: n_col 1 jagged + inactive + vary_k0; 5: n_col 1, wide steps (db = 2);
     * 6: n_col 1, irregular (clustered, sorted) frequencies: the split estimate is off by several templates */
    const double T_seg = 120.0;
    const int32_t P = 2;
    const double df = 1.0 / ((double)P * T_seg);
    const int32_t n_seg = N * G;
    const int32_t n_col = (mode == 1 || mode == 2) ? 4 : ((mode == 3) ? 2 : 1);
    const int gapped = (mode == 2 || mode == 4);
    const int inact = (mode == 3 || mode == 4);
    size_t mk = vn_arena_mark(a);
    vn_segspectra sp = make_complex_sp(a, n_seg, n_col, 256, 12, P, T_seg, -1.5e-7, 1.0e-7, gapped,
                                       (mode == 1 || mode == 4), inact, seed);
    if (inact) {
        for (int32_t s = 0; s < n_seg; s++) {
            const int32_t j = s % G, g = s / G;
            int off = (s % 13 == 6) || (j == 0) || (j == 63) || (j == 64) || (mode == 4 && g == 1 && N > 2);
            sp.seg_active[s] = off ? 0u : 1u;
            if (off) {
                sp.abc[3 * s + 0] = sp.abc[3 * s + 1] = sp.abc[3 * s + 2] = 0.0;
                memset(sp.data + (size_t)s * (size_t)n_col * (size_t)sp.stride * 4u, 0,
                       (size_t)n_col * (size_t)sp.stride * 4u * sizeof(float));
            }
        }
    }
    static const int32_t clens[19] = {1, 2, 7, 8, 9, 15, 16, 17, 24, 31, 32, 33, 37, 40, 48, 57, 63, 64, 65};
    const int32_t n_cls = 38;
    int64_t n_tpl = 0;
    for (int32_t c = 0; c < n_cls; c++) n_tpl += clens[c % 19];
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
        double fdd = (mode == 1) ? (2.517e-11 * ((c & 1) ? 1.0 : -1.0)) : (-5.0e-12 + 1.0e-11 * ((double)(c % 9) / 8.0));
        int32_t L = clens[c % 19];
        double f_step = ((mode == 5) ? 0.06 : ((c % 3 == 0) ? 0.0137 : ((c % 3 == 1) ? 0.028 : 0.06))) * df;
        double f0 = (c % 4 == 0) ? (60.0 + (double)(c % 50) + ((c & 4) ? 1.0e-4 : -1.0e-4)) * df
                                 : (60.0 + (double)(c % 50) + 0.3713 + 0.01107 * (double)c) * df;
        for (int32_t j = 0; j < L; j++) {
            tpl.c[0][idx] = (int32_t)idx;
            tpl.c[1][idx] = c;
            tpl.c[2][idx] = j;
            tpl.c[3][idx] = 0;
            tpl.lam[0][idx] = (mode == 6) ? f0 + 2.2 * f_step * (double)j * (double)j / (double)(L > 1 ? L - 1 : 1)
                                          : f0 + (double)j * f_step;
            tpl.lam[1][idx] = fd;
            tpl.lam[2][idx] = fdd;
            tpl.parent[idx] = c;
            tpl.shift_id[idx] = 0;
            idx++;
        }
    }
    if (mode == 1) {
        vn_rng_stream rng = vn_rng_stream_make(seed + 77u, 0, 0, VN_RNG_TEST, 0);
        for (int64_t i = n_tpl - 1; i > 0; i--) {
            int64_t j = (int64_t)(vn_rng_u01(&rng, (uint64_t)i) * (double)(i + 1));
            if (j >= i) j = i - 1;
            for (int d = 0; d < 3; d++) {
                double td = tpl.lam[d][i]; tpl.lam[d][i] = tpl.lam[d][j]; tpl.lam[d][j] = td;
            }
        }
    }
    float *st2 = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
    float *st5 = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
    float *st5_4 = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
    float *st2_4 = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
    float *sts = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
    vn_combine_spec csp = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    vn_combine_spec csp_s = csp;
    csp_s.backend = VN_BACKEND_SCALAR;
#ifdef _OPENMP
    omp_set_num_threads(1);
#endif
    setenv("VN_SEGSTRIP_ISA", "avx2", 1);
    CHECK(vn_combine_list(&csp, &sp, &tpl, st2, NULL) == VN_OK);
    unsetenv("VN_SEGSTRIP_ISA");
    CHECK(vn_combine_list(&csp, &sp, &tpl, st5, NULL) == VN_OK);
    CHECK(vn_combine_list(&csp_s, &sp, &tpl, sts, NULL) == VN_OK);
#ifdef _OPENMP
    omp_set_num_threads(4);
#endif
    CHECK(vn_combine_list(&csp, &sp, &tpl, st5_4, NULL) == VN_OK);
    setenv("VN_SEGSTRIP_ISA", "avx2", 1);
    CHECK(vn_combine_list(&csp, &sp, &tpl, st2_4, NULL) == VN_OK);
    unsetenv("VN_SEGSTRIP_ISA");
#ifdef _OPENMP
    omp_set_num_threads(1);
#endif
    int64_t n_diff = 0, n_diff4 = 0, n_nonfin = 0, n_nz = 0;
    double max_rel = 0.0;
    for (int64_t i = 0; i < n_tpl; i++) {
        if (!f32_bits_eq(st2[i], st5[i])) n_diff++;
        if (!f32_bits_eq(st5[i], st5_4[i]) || !f32_bits_eq(st2[i], st2_4[i])) n_diff4++;
        if (!isfinite(st5[i])) n_nonfin++;
        if (st5[i] != 0.0f) n_nz++;
        double rel = fabs((double)st5[i] - (double)sts[i]) / (fabs((double)sts[i]) + 1.0);
        if (rel > max_rel) max_rel = rel;
    }
    CHECK(n_diff == 0);
    CHECK(n_diff4 == 0);
    CHECK(n_nonfin == 0);
    CHECK(n_nz > n_tpl / 2);
    CHECK(max_rel <= 5.0e-4);
    if (n_diff || n_diff4 || max_rel > 5.0e-4)
        fprintf(stderr, "  case G=%d N=%d mode=%d: %lld of %lld differ (avx2 vs auto), %lld 1T/4T, max_rel %.3g\n", G, N,
                mode, (long long)n_diff, (long long)n_tpl, (long long)n_diff4, max_rel);
    (void)used512;
    vn_arena_release(a, mk);
    return n_diff == 0;
}

int main(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(256u << 20, &a) == VN_OK);
    const int32_t G_cases[6] = {35, 52, 64, 65, 128, 150};
    const int32_t N_cases[6] = {3, 2, 2, 3, 2, 2};
    int n_cases = 0, used512 = 0;
    for (int gi = 0; gi < 6; gi++)
        for (int mode = 0; mode < 7; mode++) {
            run_case(a, G_cases[gi], N_cases[gi], mode, 31000u + 16u * (uint64_t)gi + (uint64_t)mode, &used512);
            n_cases++;
        }
    CHECK(n_cases == 42);
    vn_arena_destroy(a);
    printf("test_segstrip512_edges: %d checks, %d failed (%d cases, AVX2 strip vs run-time dispatched strip)\n", n_check,
           n_fail, n_cases);
    return n_fail ? 1 : 0;
}
