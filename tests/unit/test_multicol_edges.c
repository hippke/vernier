/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Multi-column lattice edge-case unit tests:
 *   1. Stage-0 INCOH_DIRECT/bcc padded-tail & threshold-edge exactness (q0 = 1, 2, 3; AVX2 vs scalar bit-exact).
 *   2. Refinement INCOH_DIRECT/child_batch multi-class split/carry bin-edge exactness (K=1..4, dfm=0/1, col_inb,
 *      out-of-bounds fringes, AVX2 vs scalar bit-exact).
 *   3. Refinement COH_SEGCOMB/rec class-grouped exactness across G = 2, 3, 4, 6, 16 (paired g+=2 odd K,
 *      all_b_nonneg = 0/1, column rotation transitions, non-uniform gapped blocks, AVX2 vs scalar).
 *   4. vn_children exactness on interior + boundary overlapping parents (active_hs, packed-u64 sort/dedup,
 *      exact (c0,c1,c2) lexicographical order & lam bit-exactness vs single-parent union). */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

static float rng_chi2_4(const vn_rng_stream *rng, uint64_t idx) {
    double u1 = vn_rng_u01(rng, 2 * idx) + 1.0e-12;
    double u2 = vn_rng_u01(rng, 2 * idx + 1) + 1.0e-12;
    return (float)(-2.0 * (log(u1) + log(u2)));
}

static void rng_gauss2(const vn_rng_stream *rng, uint64_t idx, float *g0, float *g1) {
    double u1 = vn_rng_u01(rng, 2 * idx) + 1.0e-12;
    double u2 = vn_rng_u01(rng, 2 * idx + 1);
    double r = sqrt(-2.0 * log(u1));
    *g0 = (float)(r * cos(2.0 * M_PI * u2));
    *g1 = (float)(r * sin(2.0 * M_PI * u2));
}

static vn_segspectra make_power_sp(vn_arena *a, int32_t n_seg, int32_t n_col, int32_t n_bins, int32_t pad_bins,
                                   int32_t P, double T_seg, double cfd0, double cdfd, int use_subbin, uint64_t seed) {
    vn_segspectra sp;
    memset(&sp, 0, sizeof sp);
    sp.emit = VN_EMIT_POWER;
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
    sp.k0 = (int64_t *)vn_arena_alloc(a, (size_t)n_seg * sizeof(int64_t), 0);
    sp.seg_active = (uint8_t *)vn_arena_alloc(a, (size_t)n_seg * sizeof(uint8_t), 0);
    size_t ntot = (size_t)n_seg * (size_t)n_col * (size_t)sp.stride;
    sp.data = (float *)vn_arena_alloc(a, ntot * sizeof(float), 0);

    vn_rng_stream rng = vn_rng_stream_make(seed, 0, 0, VN_RNG_TEST, 0);
    for (int32_t s = 0; s < n_seg; s++) {
        sp.t_mid[s] = ((double)s - 0.5 * (double)(n_seg - 1)) * T_seg;
        sp.subbin_u[s] = use_subbin ? vn_rng_u01(&rng, (uint64_t)s + 1000000ull) : 0.0;
        sp.k0[s] = 0;
        sp.seg_active[s] = 1;
    }
    for (int32_t c = 0; c < n_col; c++) {
        sp.col_fd[c] = cfd0 + (double)c * cdfd;
        sp.col_fdd[c] = 0.0;
    }
    for (size_t i = 0; i < ntot; i++) sp.data[i] = rng_chi2_4(&rng, (uint64_t)i);
    return sp;
}

static vn_segspectra make_complex_sp(vn_arena *a, int32_t n_seg, int32_t n_col, int32_t n_bins, int32_t pad_bins,
                                     int32_t P, double T_seg, double cfd0, double cdfd, int gapped, uint64_t seed) {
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

    vn_rng_stream rng = vn_rng_stream_make(seed, 0, 0, VN_RNG_TEST, 1);
    for (int32_t s = 0; s < n_seg; s++) {
        double gap = (gapped && (s % 5 == 3)) ? 0.37 * T_seg : 0.0;
        sp.t_mid[s] = ((double)s - 0.5 * (double)(n_seg - 1)) * T_seg + gap;
        sp.subbin_u[s] = 0.0;
        sp.k0[s] = 0;
        sp.seg_active[s] = 1;
        sp.abc[3 * s + 0] = 1.2 + 0.1 * sin((double)s);
        sp.abc[3 * s + 1] = 0.9 + 0.1 * cos((double)s);
        sp.abc[3 * s + 2] = 0.15 * sin(0.5 * (double)s);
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

/* 1. Stage-0 INCOH_DIRECT/bcc padded-tail & threshold-edge exactness (q0 = 1, 2, 3). */
static void test_st0_bcc_padded_tails_and_thresholds(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(32u << 20, &a) == VN_OK);

    const int32_t n_seg = 19; /* > 8, odd, exercises 8-segment batches + remainder */
    const double T_seg = 100.0;
    const int32_t P = 2;
    const double df = 1.0 / ((double)P * T_seg);
    const int32_t q0_cases[3] = {1, 2, 3};
    const int32_t nk_cases[8] = {1, 7, 8, 9, 15, 17, 33, 65};
    const float thr_cases[3] = {-1.0f, 0.0f, 65.0f}; /* negative/zero catch any padded-lane survivor leak */

    for (int qi = 0; qi < 3; qi++) {
        int32_t q0 = q0_cases[qi];
        for (int uflag = 0; uflag <= 1; uflag++) {
            size_t mk = vn_arena_mark(a);
            vn_segspectra sp = make_power_sp(a, n_seg, 5, 240, 16, P, T_seg, -2.0e-7, 1.0e-7, uflag,
                                             1000u + (uint64_t)qi * 10u + (uint64_t)uflag);
            for (int ni = 0; ni < 8; ni++) {
                int32_t nk = nk_cases[ni];
                vn_bank_tile bank;
                memset(&bank, 0, sizeof bank);
                bank.kind = VN_BANK_A3STAR;
                bank.ndim = 3;
                /* A3* BCC-like generator with integer frequency stride q0 * df along c0 step=2. */
                bank.gen[0][0] = 0.5 * (double)q0 * df;
                bank.gen[0][1] = 0.5 * (double)q0 * df;
                bank.gen[1][1] = 0.25e-7;
                bank.gen[2][2] = 1.0e-12;
                bank.origin[0] = 10.0 * df;
                bank.origin[1] = -1.2e-7;
                bank.origin[2] = -2.0e-12;
                /* Tight box so c0_lo..c0_hi spans ~nk templates per c1 line, multiple c1 lines (nb >= 2). */
                bank.lo[0] = -4;
                bank.hi[0] = 2 * nk + 4;
                bank.lo[1] = 0;
                bank.hi[1] = 18;
                bank.lo[2] = 0;
                bank.hi[2] = 2;
                bank.lo[3] = 0;
                bank.hi[3] = 1;

                for (int ti = 0; ti < 3; ti++) {
                    vn_combine_spec csp_a = {VN_COMB_INCOH_DIRECT, VN_VAR_BCC, VN_BACKEND_AUTO,
                                             n_seg, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
                    vn_combine_spec csp_s = csp_a;
                    csp_s.backend = VN_BACKEND_SCALAR;
                    vn_select_spec sel = {VN_SEL_FIXED, thr_cases[ti], 0, 0, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
                    vn_survivors sv_a = {0}, sv_s = {0};
                    size_t mk2 = vn_arena_mark(a);
                    CHECK(vn_combine_full_bank(&csp_a, &sp, &bank, &sel, a, &sv_a, NULL) == VN_OK);
                    CHECK(vn_combine_full_bank(&csp_s, &sp, &bank, &sel, a, &sv_s, NULL) == VN_OK);
                    CHECK(vn_survivors_sort(&sv_a) == VN_OK);
                    CHECK(vn_survivors_sort(&sv_s) == VN_OK);
                    CHECK(sv_a.t.n == sv_s.t.n);
                    if (sv_a.t.n == sv_s.t.n) {
                        for (int64_t i = 0; i < sv_a.t.n; i++) {
                            CHECK(sv_a.t.c[0][i] == sv_s.t.c[0][i]);
                            CHECK(sv_a.t.c[1][i] == sv_s.t.c[1][i]);
                            CHECK(sv_a.t.c[2][i] == sv_s.t.c[2][i]);
                            CHECK(f32_bits_eq(sv_a.stat[i], sv_s.stat[i]));
                        }
                    }
                    vn_arena_release(a, mk2);
                }
            }
            vn_arena_release(a, mk);
        }
    }
    vn_arena_destroy(a);
}

/* 2. Refinement INCOH_DIRECT/child_batch multi-class exact-carry & bin-edge torture test. */
static void test_incoh_child_batch_multiclass_edges(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(32u << 20, &a) == VN_OK);

    const int32_t n_seg = 35; /* > MC_STRIP=16, exercises multiple strips + remainder */
    const double T_seg = 200.0;
    const int32_t P = 2;
    const double df = 1.0 / ((double)P * T_seg);

    for (int cfg = 0; cfg < 4; cfg++) {
        int32_t n_col = (cfg & 1) ? 7 : 1;
        int use_subbin = (cfg >> 1) & 1;
        size_t mk = vn_arena_mark(a);
        vn_segspectra sp = make_power_sp(a, n_seg, n_col, 160, 12, P, T_seg, -3.0e-7, 1.0e-7, use_subbin,
                                         2000u + (uint64_t)cfg);
        /* Build >= 300 templates with class lengths 1, 2, 3, 4, 5, 7, 9, hitting all 4 pools K=1..4 + tails,
         * plus bin-edge / carry-edge values (dfm == 0, dfm == 1 - eps, db == -1e-16, out-of-bounds fringes). */
        const int32_t clens[11] = {1, 2, 3, 4, 5, 7, 9, 2, 3, 4, 1};
        const int32_t n_cls_total = 110; /* > 64 -> exercises class-grouped path + 2D bucketing */
        int64_t n_tpl = 0;
        for (int32_t c = 0; c < n_cls_total; c++) n_tpl += clens[c % 11];

        vn_templates tpl;
        memset(&tpl, 0, sizeof tpl);
        tpl.n = n_tpl;
        tpl.cap = n_tpl;
        for (int d = 0; d < VN_NDIM; d++) tpl.c[d] = (int32_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(int32_t), 0);
        for (int d = 0; d < VN_NPHYS; d++) tpl.lam[d] = (double *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(double), 0);
        tpl.parent = (int64_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(int64_t), 0);
        tpl.shift_id = (uint32_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(uint32_t), 0);

        int64_t idx = 0;
        for (int32_t c = 0; c < n_cls_total; c++) {
            /* Spread fd across [-4.5e-7, +4.5e-7] so some classes clamp outside [0, n_col-1] and some stay inside. */
            double fd = -4.5e-7 + 9.0e-7 * ((double)c / (double)(n_cls_total - 1));
            double fdd = -2.0e-12 + 4.0e-12 * ((double)(c % 13) / 12.0);
            if (c == 0) { fd = 0.0; fdd = 0.0; } /* exact dfm = 0.5 / 0.0 edge */
            if (c == 1) { fd = -1.0e-22; fdd = 0.0; } /* db = -eps near 0 (dfm -> 1.0 edge!) */
            int32_t L = clens[c % 11];
            for (int32_t j = 0; j < L; j++) {
                double f;
                if (c == 0 && j == 0) f = 40.0 * df; /* exact integer bin */
                else if (c == 1 && j == 0) f = 40.5 * df; /* exact half-bin tie */
                else if (c == 2 && j == 0) f = (40.5 - 1.0e-14) * df; /* just below carry */
                else if (c == 2 && j == 1) f = (40.5 + 1.0e-14) * df; /* just above carry */
                else if (c == 3 && j == 0) f = -14.0 * df; /* out-of-bounds left fringe */
                else if (c == 4 && j == 0) f = 175.0 * df; /* out-of-bounds right fringe */
                else f = (20.0 + (double)(c % 80) + 0.17 * (double)j + (double)(j % 3) * 0.3333333333333333) * df;
                tpl.c[0][idx] = (int32_t)idx;
                tpl.c[1][idx] = c;
                tpl.c[2][idx] = j;
                tpl.c[3][idx] = 0;
                tpl.lam[0][idx] = f;
                tpl.lam[1][idx] = fd;
                tpl.lam[2][idx] = fdd;
                tpl.parent[idx] = c;
                tpl.shift_id[idx] = 0;
                idx++;
            }
        }
        /* Shuffle template order deterministically so same-class templates are non-contiguous (tests hash table!). */
        vn_rng_stream rng = vn_rng_stream_make(2500u + (uint64_t)cfg, 0, 0, VN_RNG_TEST, 0);
        for (int64_t i = n_tpl - 1; i > 0; i--) {
            int64_t j = (int64_t)(vn_rng_u01(&rng, (uint64_t)i) * (double)(i + 1));
            if (j >= i) j = i - 1;
            for (int d = 0; d < 3; d++) {
                double td = tpl.lam[d][i]; tpl.lam[d][i] = tpl.lam[d][j]; tpl.lam[d][j] = td;
                int32_t tc = tpl.c[d][i]; tpl.c[d][i] = tpl.c[d][j]; tpl.c[d][j] = tc;
            }
        }

        float *st_a = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
        float *st_s = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
        vn_combine_spec csp_a = {VN_COMB_INCOH_DIRECT, VN_VAR_CHILD_BATCH, VN_BACKEND_AUTO,
                                 n_seg, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        vn_combine_spec csp_s = csp_a;
        csp_s.backend = VN_BACKEND_SCALAR;
        CHECK(vn_combine_list(&csp_a, &sp, &tpl, st_a, NULL) == VN_OK);
        CHECK(vn_combine_list(&csp_s, &sp, &tpl, st_s, NULL) == VN_OK);
        int bit_diffs = 0;
        for (int64_t i = 0; i < n_tpl; i++) {
            if (!f32_bits_eq(st_a[i], st_s[i])) bit_diffs++;
        }
        CHECK(bit_diffs == 0);
        vn_arena_release(a, mk);
    }
    vn_arena_destroy(a);
}

/* 3. Refinement COH_SEGCOMB/rec class-grouped exactness across G = 2, 3, 4, 6, 16. */
static void test_coh_segcomb_cls_edges(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(32u << 20, &a) == VN_OK);

    const int32_t G_cases[5] = {2, 3, 4, 6, 16};
    const double T_seg = 100.0;
    const int32_t P = 2;
    const double df = 1.0 / ((double)P * T_seg);

    for (int gi = 0; gi < 5; gi++) {
        int32_t G = G_cases[gi];
        int32_t n_seg = (G == 16) ? 32 : (G * 3);
        for (int mode = 0; mode < 3; mode++) {
            /* mode 0: multi-col + uniform + positive bins (all_b_nonneg=1, col_rot active)
             * mode 1: multi-col + low/negative f (all_b_nonneg=0, col clamping boundary)
             * mode 2: multi-col + gapped non-uniform blocks (is_unif=0) */
            int gapped = (mode == 2);
            int32_t n_col = 5;
            size_t mk = vn_arena_mark(a);
            vn_segspectra sp = make_complex_sp(a, n_seg, n_col, 160, 16, P, T_seg, -2.0e-7, 1.0e-7, gapped,
                                               3000u + (uint64_t)gi * 10u + (uint64_t)mode);
            /* Use 130 classes with lengths 1..9 -> exercises K=4,3,2,1 AND odd/even group counts (g+=2 paired loop). */
            const int32_t clens[9] = {1, 3, 2, 4, 5, 7, 1, 3, 9};
            const int32_t n_cls_total = 130;
            int64_t n_tpl = 0;
            for (int32_t c = 0; c < n_cls_total; c++) n_tpl += clens[c % 9];

            vn_templates tpl;
            memset(&tpl, 0, sizeof tpl);
            tpl.n = n_tpl;
            tpl.cap = n_tpl;
            for (int d = 0; d < VN_NDIM; d++) tpl.c[d] = (int32_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(int32_t), 0);
            for (int d = 0; d < VN_NPHYS; d++) tpl.lam[d] = (double *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(double), 0);
            tpl.parent = (int64_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(int64_t), 0);
            tpl.shift_id = (uint32_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(uint32_t), 0);

            int64_t idx = 0;
            for (int32_t c = 0; c < n_cls_total; c++) {
                double fd = -3.0e-7 + 6.0e-7 * ((double)c / (double)(n_cls_total - 1));
                double fdd = -1.5e-11 + 3.0e-11 * ((double)(c % 11) / 10.0);
                int32_t L = clens[c % 9];
                for (int32_t j = 0; j < L; j++) {
                    double f_base = (mode == 1 && c == 0 && j == 0) ? (-16.0 * df)
                                  : (mode == 1) ? ((2.0 + (double)(c % 30) + 0.13 * (double)j) * df)
                                  : ((30.0 + (double)(c % 70) + 0.19 * (double)j) * df);
                    tpl.c[0][idx] = (int32_t)idx;
                    tpl.c[1][idx] = c;
                    tpl.c[2][idx] = j;
                    tpl.c[3][idx] = 0;
                    tpl.lam[0][idx] = f_base;
                    tpl.lam[1][idx] = fd;
                    tpl.lam[2][idx] = fdd;
                    tpl.parent[idx] = c;
                    tpl.shift_id[idx] = 0;
                    idx++;
                }
            }
            /* Shuffle templates deterministically so classes are non-contiguous. */
            vn_rng_stream rng = vn_rng_stream_make(3500u + (uint64_t)gi * 10u + (uint64_t)mode, 0, 0, VN_RNG_TEST, 0);
            for (int64_t i = n_tpl - 1; i > 0; i--) {
                int64_t j = (int64_t)(vn_rng_u01(&rng, (uint64_t)i) * (double)(i + 1));
                if (j >= i) j = i - 1;
                for (int d = 0; d < 3; d++) {
                    double td = tpl.lam[d][i]; tpl.lam[d][i] = tpl.lam[d][j]; tpl.lam[d][j] = td;
                    int32_t tc = tpl.c[d][i]; tpl.c[d][i] = tpl.c[d][j]; tpl.c[d][j] = tc;
                }
            }

            float *st_a = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
            float *st_s = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
            vn_combine_spec csp_a = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO,
                                     n_seg / G, G, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec csp_s = csp_a;
            csp_s.backend = VN_BACKEND_SCALAR;
            CHECK(vn_combine_list(&csp_a, &sp, &tpl, st_a, NULL) == VN_OK);
            CHECK(vn_combine_list(&csp_s, &sp, &tpl, st_s, NULL) == VN_OK);
            double max_rel = 0.0;
            for (int64_t i = 0; i < n_tpl; i++) {
                double diff = fabs((double)st_a[i] - (double)st_s[i]);
                double rel = diff / (fabs((double)st_s[i]) + 1.0);
                if (rel > max_rel) max_rel = rel;
            }
            CHECK(max_rel <= 5.0e-4);
            vn_arena_release(a, mk);
        }
    }
    vn_arena_destroy(a);
}

/* 4. vn_children_box exactness: interior + boundary overlapping parents, active_hs, packed-u64 sort/dedup. */
static void test_children_exact_order_and_dedup(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(32u << 20, &a) == VN_OK);

    vn_box box;
    memset(&box, 0, sizeof box);
    box.ref_time_gps = 1371567618.0;
    box.f[0] = 200.0;
    box.f[1] = 200.0006;
    box.fd_rule = VN_FD_AGE;
    box.tau_s = 10414000000.0;
    box.fdd_rule = VN_FDD_AGE;
    box.fdd_k_hi = 5.0;
    box.rect_at_fmax = 1;
    box.pad_r2 = 1;

    vn_tile_geom tile;
    memset(&tile, 0, sizeof tile);
    tile.f[0] = box.f[0];
    tile.f[1] = box.f[1];
    tile.fd[0] = -box.f[1] / box.tau_s;
    tile.fd[1] = 0.0;
    tile.fdd[0] = 0.0;
    tile.fdd[1] = box.fdd_k_hi * box.f[1] / (box.tau_s * box.tau_s);
    tile.f_c = 0.5 * (tile.f[0] + tile.f[1]);
    tile.fd_c = 0.5 * (tile.fd[0] + tile.fd[1]);
    tile.fdd_c = 0.5 * (tile.fdd[0] + tile.fdd[1]);

    vn_stage_spec s_par, s_ch;
    memset(&s_par, 0, sizeof s_par);
    memset(&s_ch, 0, sizeof s_ch);
    s_par.k = 0; s_par.T = 129600.0; s_par.L = 3110400.0; s_par.N = 24;
    s_par.bank.kind = VN_BANK_A3STAR; s_par.bank.lattice = VN_BANK_A3STAR;
    s_par.bank.metric = VN_METRIC_SEMI; s_par.bank.mu = 0.30; s_par.bank.contraction = 0.915;

    s_ch.k = 1; s_ch.T = 648000.0; s_ch.L = 5184000.0; s_ch.N = 8;
    s_ch.bank.kind = VN_BANK_CHILDREN; s_ch.bank.lattice = VN_BANK_A3STAR;
    s_ch.bank.metric = VN_METRIC_SEMI; s_ch.bank.mu = 0.45;
    s_ch.bank.enclosure = VN_ENCL_MINKOWSKI_ELLIPSOID; s_ch.bank.m_max = 16384;

    vn_bank_tile bt_par, bt_ch;
    vn_rng_stream r0 = vn_rng_stream_make(11, 0, VN_RNG_TILE_BOX, VN_RNG_BANK_SHIFT, 0);
    vn_rng_stream r1 = vn_rng_stream_make(11, 1, VN_RNG_TILE_BOX, VN_RNG_CHILD_SHIFT, 1);
    CHECK(vn_bank_realise(&s_par, &box, &tile, &r0, &bt_par) == VN_OK);
    CHECK(vn_bank_realise(&s_ch, &box, &tile, &r1, &bt_ch) == VN_OK);

    /* Build 25 overlapping parents spanning interior AND box boundaries. */
    const int64_t n_par = 25;
    vn_survivors sv;
    CHECK(vn_survivors_alloc(a, n_par, 0, &sv) == VN_OK);
    sv.t.n = n_par;
    for (int64_t p = 0; p < n_par; p++) {
        double frac0 = (p < 5) ? 0.0 : ((p >= 20) ? 1.0 : ((double)p / (double)(n_par - 1)));
        double frac1 = (double)(p % 5) / 4.0;
        double frac2 = (double)((p / 5) % 5) / 4.0;
        sv.t.lam[0][p] = (tile.f[0] - tile.f_c) + frac0 * (tile.f[1] - tile.f[0]);
        sv.t.lam[1][p] = (tile.fd[0] - tile.fd_c) + frac1 * (tile.fd[1] - tile.fd[0]);
        sv.t.lam[2][p] = (tile.fdd[0] - tile.fdd_c) + frac2 * (tile.fdd[1] - tile.fdd[0]);
        sv.t.c[0][p] = (int32_t)p;
        sv.t.c[1][p] = (int32_t)(p % 5);
        sv.t.c[2][p] = (int32_t)(p / 5);
        sv.t.c[3][p] = 0;
        sv.t.parent[p] = p;
        sv.t.shift_id[p] = 0;
        sv.stat[p] = 50.0f + (float)p;
        sv.flags[p] = 0;
    }

    vn_templates ch_all = {0};
    int64_t max_ch = 0;
    CHECK(vn_children_box(&s_ch, &bt_ch, &s_par, &sv, 0, n_par, &box, &tile, a, &ch_all, NULL, &max_ch) == VN_OK);
    CHECK(ch_all.n > 0);

    /* Verify strict lexicographical (c0, c1, c2) ordering and no duplicates. */
    int lex_ok = 1;
    for (int64_t i = 1; i < ch_all.n; i++) {
        int32_t a0 = ch_all.c[0][i - 1], b0 = ch_all.c[0][i];
        int32_t a1 = ch_all.c[1][i - 1], b1 = ch_all.c[1][i];
        int32_t a2 = ch_all.c[2][i - 1], b2 = ch_all.c[2][i];
        if (a0 > b0 || (a0 == b0 && (a1 > b1 || (a1 == b1 && a2 >= b2)))) {
            lex_ok = 0;
            break;
        }
    }
    CHECK(lex_ok);

    /* Verify exact lam evaluation (bit-identical to scalar reference formula). */
    int lam_ok = 1;
    for (int64_t i = 0; i < ch_all.n; i++) {
        double cc0 = (double)ch_all.c[0][i] + bt_ch.shift[0];
        double cc1 = (double)ch_all.c[1][i] + bt_ch.shift[1];
        double cc2 = (double)ch_all.c[2][i] + bt_ch.shift[2];
        for (int d = 0; d < VN_NPHYS; d++) {
            double ref_lam = bt_ch.origin[d] + bt_ch.gen[d][0] * cc0 + bt_ch.gen[d][1] * cc1 + bt_ch.gen[d][2] * cc2;
            uint64_t u1 = 0, u2 = 0;
            memcpy(&u1, &ch_all.lam[d][i], 8);
            memcpy(&u2, &ref_lam, 8);
            if (u1 != u2) lam_ok = 0;
        }
        CHECK(ch_all.parent[i] >= 0 && ch_all.parent[i] < n_par);
    }
    CHECK(lam_ok);

    /* Single-parent subset check: every child of parent p must appear in ch_all with parent <= p. */
    for (int64_t p = 0; p < n_par; p += 3) {
        size_t mk2 = vn_arena_mark(a);
        vn_templates ch1 = {0};
        CHECK(vn_children_box(&s_ch, &bt_ch, &s_par, &sv, p, p + 1, &box, &tile, a, &ch1, NULL, NULL) == VN_OK);
        for (int64_t j = 0; j < ch1.n; j++) {
            int64_t lo = 0, hi = ch_all.n - 1, found = -1;
            int32_t t0 = ch1.c[0][j], t1 = ch1.c[1][j], t2 = ch1.c[2][j];
            while (lo <= hi) {
                int64_t mid = lo + ((hi - lo) >> 1);
                int32_t m0 = ch_all.c[0][mid], m1 = ch_all.c[1][mid], m2 = ch_all.c[2][mid];
                if (m0 < t0 || (m0 == t0 && (m1 < t1 || (m1 == t1 && m2 < t2)))) lo = mid + 1;
                else if (m0 > t0 || (m0 == t0 && (m1 > t1 || (m1 == t1 && m2 > t2)))) hi = mid - 1;
                else { found = mid; break; }
            }
            CHECK(found >= 0 && ch_all.parent[found] <= p);
        }
        vn_arena_release(a, mk2);
    }

    vn_arena_destroy(a);
}

int main(void) {
    test_st0_bcc_padded_tails_and_thresholds();
    test_incoh_child_batch_multiclass_edges();
    test_coh_segcomb_cls_edges();
    test_children_exact_order_and_dedup();
    printf("test_multicol_edges: %d checks, %d failed\n", n_check, n_fail);
    return n_fail ? 1 : 0;
}
