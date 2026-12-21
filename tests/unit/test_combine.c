/* SPDX-License-Identifier: GPL-3.0-or-later */
/* C unit tests for all five combiners:
 *   - exactness vs naive references across R, L, G, delta, J, wraps
 *   - AVX2 vs scalar agreement (and built against both libvernier.so and libvernier_scalar.so)
 *   - 1 vs 4 threads bit-identical outputs
 *   - max-plus traceback verification (J = 0 symmetric/asymmetric, J = 1 glitch recovery)
 *   - counter accounting and invalid-argument safety */
#include <unistd.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _OPENMP
#include <omp.h>
#endif

#include "vernier.h"
#include "../src/bank/vn_bank_x.h"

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

/* Deterministic synthetic noise from Philox4x32-10. */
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

static void floor_divmod_i(int a, int b, int *q, int *r) {
    int qq = a / b, rr = a % b;
    if (rr < 0) { rr += b; qq -= 1; }
    *q = qq;
    *r = rr;
}

static void brady_path(int L, int d, int *out_p) {
    int M = 1 << L;
    if (L == 0) {
        out_p[0] = 0;
        return;
    }
    int half = M >> 1;
    int q = d >> 1, r = d & 1;
    brady_path(L - 1, q, out_p);
    for (int i = 0; i < half; i++) out_p[half + i] = (q + r) + out_p[i];
}

/* Helper: allocate a synthetic POWER vn_segspectra. */
static vn_segspectra make_power_spectra(vn_arena *a, int32_t n_seg, int32_t n_col, int32_t n_bins, int32_t pad_bins,
                                        int32_t P, double T_seg, double cfd0, double cdfd, int use_subbin,
                                        uint64_t seed) {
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

/* Helper: allocate a synthetic COMPLEX vn_segspectra with unit-variance complex Gaussian noise. */
static vn_segspectra make_complex_spectra(vn_arena *a, int32_t n_seg, int32_t n_col, int32_t n_bins, int32_t pad_bins,
                                          int32_t P, double T_seg, double cfd0, double cdfd, uint64_t seed) {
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
        sp.t_mid[s] = ((double)s - 0.5 * (double)(n_seg - 1)) * T_seg;
        sp.subbin_u[s] = 0.0;
        sp.k0[s] = 0;
        sp.seg_active[s] = 1;
        /* Realistic per-segment antenna matrix A, B, C (symmetric positive definite). */
        sp.abc[3 * s + 0] = 1.2 + 0.1 * sin((double)s);
        sp.abc[3 * s + 1] = 0.9 + 0.1 * cos((double)s);
        sp.abc[3 * s + 2] = 0.15 * sin(0.5 * (double)s);
    }
    for (int32_t c = 0; c < n_col; c++) {
        sp.col_fd[c] = cfd0 + (double)c * cdfd;
        sp.col_fdd[c] = 0.0;
    }
    /* Generate correlated (Fa, Fb) with cov = [[A/2, C/2], [C/2, B/2]] per Re/Im so 2F ~ chi2_4! */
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

/* Helper: check exact bit-identity of two vn_survivors outputs. */
static void check_survivors_equal(const vn_survivors *a, const vn_survivors *b, float tol) {
    CHECK(a->t.n == b->t.n);
    if (a->t.n != b->t.n) return;
    for (int64_t i = 0; i < a->t.n; i++) {
        for (int d = 0; d < VN_NDIM; d++) CHECK(a->t.c[d][i] == b->t.c[d][i]);
        if (tol == 0.0f) {
            CHECK(a->stat[i] == b->stat[i]);
        } else {
            CHECK(fabsf(a->stat[i] - b->stat[i]) <= tol);
        }
        if (a->aux && b->aux) CHECK(a->aux[i] == b->aux[i]);
    }
}

/* ============================================================================
 * 1. INCOH_DIRECT: row, blk64, bcc (q0=1 and q0=2), child_batch vs naive ref
 * ============================================================================ */
static void test_incoh_direct(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);

    const int32_t N = 28, n_col = 7, n_bins = 400, pad = 64, P = 2;
    const double T_seg = 1000.0;
    const double df = 1.0 / ((double)P * T_seg);
    vn_segspectra sp = make_power_spectra(a, N, n_col, n_bins, pad, P, T_seg, -3.0e-8, 1.0e-8, 1, 101);
    /* Mark one segment inactive to verify gap handling. */
    sp.seg_active[5] = 0;

    for (int q0 = 1; q0 <= 2; q0++) {
        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = (q0 == 1) ? VN_BANK_FFTGRID : VN_BANK_A3STAR;
        bank.ndim = 3;
        /* A3* convention: c0 == c1 == c2 (mod 2), c0_step = 2, physical f-step = 2 * gen[0][0] = q0 * df. */
        int32_t c0_step = (bank.kind == VN_BANK_A3STAR) ? 2 : 1;
        bank.gen[0][0] = (q0 == 1) ? df : (0.5 * (double)q0 * df);
        bank.gen[1][1] = -2.0e-9;
        bank.gen[2][2] = 5.0e-14;
        bank.origin[0] = 50.0 * df;
        bank.origin[1] = -2.0e-8;
        bank.origin[2] = 0.0;
        bank.shift[0] = 0.25;
        bank.lo[0] = 0; bank.hi[0] = 140 * c0_step;
        bank.lo[1] = 0; bank.hi[1] = 6;
        bank.lo[2] = 0; bank.hi[2] = 3;
        bank.shift_id = 77;

        /* Naive reference respecting A3* parity when bank.kind == VN_BANK_A3STAR. */
        vn_select_spec sel;
        memset(&sel, 0, sizeof sel);
        sel.x = 4.0f * (float)(N - 1) + 2.5f * sqrtf(8.0f * (float)(N - 1));
        float thr = sel.x * (1.0f - VN_THRESH_GUARD);
        int64_t ref_n = 0;
        uint64_t ref_tpl = 0;
        double ref_sum = 0.0;
        int64_t row_len = (int64_t)n_bins + 2 * (int64_t)pad;
        for (int32_t c2 = bank.lo[2]; c2 < bank.hi[2]; c2++) {
            for (int32_t c1 = bank.lo[1]; c1 < bank.hi[1]; c1++) {
                if (bank.kind == VN_BANK_A3STAR && ((c1 & 1) != (c2 & 1))) continue;
                int32_t c0_lo = bank.lo[0], c0_hi = bank.hi[0] - 1;
                if (c0_step == 2) {
                    if ((c0_lo & 1) != (c1 & 1)) c0_lo++;
                    if ((c0_hi & 1) != (c1 & 1)) c0_hi--;
                }
                for (int32_t c0 = c0_lo; c0 <= c0_hi; c0 += c0_step) {
                    ref_tpl++;
                    double f = bank.origin[0] + bank.gen[0][0] * (c0 + bank.shift[0]);
                    double fd = bank.origin[1] + bank.gen[1][1] * c1;
                    double fdd = bank.origin[2] + bank.gen[2][2] * c2;
                    float sum = 0.0f;
                    for (int32_t s = 0; s < N; s++) {
                        if (!sp.seg_active[s]) continue;
                        double t = sp.t_mid[s];
                        int32_t ci = (int32_t)floor(((fd + fdd * t) - sp.col_fd[0]) / 1.0e-8 + 0.5);
                        if (ci < 0) ci = 0;
                        if (ci >= n_col) ci = n_col - 1;
                        double nu = f + fd * t + 0.5 * fdd * t * t;
                        int64_t idx = (int64_t)floor(nu / df - sp.subbin_u[s] + 0.5) + pad;
                        if (idx >= 0 && idx < row_len)
                            sum += sp.data[((size_t)s * (size_t)n_col + (size_t)ci) * (size_t)sp.stride + (size_t)idx];
                    }
                    if (sum >= thr) {
                        ref_n++;
                        ref_sum += (double)sum;
                    }
                }
            }
        }
        CHECK(ref_n > 0);

        vn_combiner_variant vars[4] = {VN_VAR_AUTO, VN_VAR_ROW, VN_VAR_BLK64, VN_VAR_BCC};
        vn_survivors s_ref;
        memset(&s_ref, 0, sizeof s_ref);
        for (int vi = 0; vi < 4; vi++) {
            for (int bi = 0; bi < 2; bi++) {
                vn_combine_spec spec;
                memset(&spec, 0, sizeof spec);
                spec.kind = VN_COMB_INCOH_DIRECT;
                spec.variant = vars[vi];
                spec.backend = (bi == 0) ? VN_BACKEND_AUTO : VN_BACKEND_SCALAR;
                spec.N = N;
                vn_survivors out;
                memset(&out, 0, sizeof out);
                vn_counters cnt;
                vn_counters_zero(&cnt);
                CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &out, &cnt) == VN_OK);
                CHECK(out.t.n == ref_n);
                CHECK(cnt.u[VN_U_TEMPLATE] == ref_tpl);
                CHECK(cnt.u[VN_U_SUM_TERM] == ref_tpl * (uint64_t)(N - 1));
                double got_sum = 0.0;
                for (int64_t i = 0; i < out.t.n; i++) got_sum += (double)out.stat[i];
                CHECK(fabs(got_sum - ref_sum) <= 1.0e-3 * ref_n);
                if (vi == 0 && bi == 0) {
                    s_ref = out;
                } else {
                    check_survivors_equal(&s_ref, &out, 1.0e-5f);
                }
            }
        }

        /* 1 vs 4 threads bit-identical check. */
#ifdef _OPENMP
        vn_combine_spec spec;
        memset(&spec, 0, sizeof spec);
        spec.kind = VN_COMB_INCOH_DIRECT;
        spec.variant = (q0 == 1) ? VN_VAR_ROW : VN_VAR_BCC;
        spec.N = N;
        vn_survivors s1, s4;
        memset(&s1, 0, sizeof s1);
        memset(&s4, 0, sizeof s4);
        omp_set_num_threads(1);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s1, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s4, NULL) == VN_OK);
        check_survivors_equal(&s1, &s4, 0.0f);
#endif
    }

    /* Test vn_combine_list with CHILD_BATCH (integer classes + fractional frequencies). */
    vn_templates tpl;
    CHECK(vn_templates_alloc(a, 120, &tpl) == VN_OK);
    tpl.n = 120;
    for (int64_t i = 0; i < 120; i++) {
        int cls = (int)(i / 20);
        double frac = (cls % 2 == 0) ? 0.0 : 0.37;
        tpl.lam[0][i] = (60.0 + (double)(i % 20) + frac) * df;
        tpl.lam[1][i] = -2.0e-8 + (double)cls * 4.0e-9;
        tpl.lam[2][i] = (double)(cls % 3) * 2.0e-14;
    }
    float stat_batch[120], stat_row[120], stat_scal[120];
    vn_combine_spec sp_b = {VN_COMB_INCOH_DIRECT, VN_VAR_CHILD_BATCH, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    vn_combine_spec sp_r = {VN_COMB_INCOH_DIRECT, VN_VAR_ROW, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    vn_combine_spec sp_s = {VN_COMB_INCOH_DIRECT, VN_VAR_CHILD_BATCH, VN_BACKEND_SCALAR, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    vn_counters c_list;
    vn_counters_zero(&c_list);
    CHECK(vn_combine_list(&sp_b, &sp, &tpl, stat_batch, &c_list) == VN_OK);
    CHECK(vn_combine_list(&sp_r, &sp, &tpl, stat_row, NULL) == VN_OK);
    CHECK(vn_combine_list(&sp_s, &sp, &tpl, stat_scal, NULL) == VN_OK);
    CHECK(c_list.u[VN_U_TEMPLATE] == 120);
    CHECK(c_list.u[VN_U_SUM_TERM] == 120u * (uint64_t)(N - 1));
    for (int64_t i = 0; i < 120; i++) {
        CHECK(fabsf(stat_batch[i] - stat_row[i]) <= 1.0e-4f);
        CHECK(fabsf(stat_batch[i] - stat_scal[i]) <= 1.0e-5f);
    }

    /* Multi-class child_batch bin-edge tie regression test (many distinct (fd, fdd) classes,
     * f on exact half-integer and integer bin edges): multi-class AVX2 and scalar paths MUST match
     * the single-class split/carry path bit-for-bit (catches direct-floor vs split/carry drift). */
    {
        const int64_t n_mc = 200;
        vn_templates tmc;
        CHECK(vn_templates_alloc(a, n_mc, &tmc) == VN_OK);
        tmc.n = n_mc;
        for (int64_t i = 0; i < n_mc; i++) {
            int cls = (int)(i / 4); /* 50 distinct classes -> mean_clen = 4 -> triggers multi-class path */
            double edge = (i % 4 == 0) ? 0.0 : (i % 4 == 1) ? 0.5 : (i % 4 == 2) ? -0.5 : 0.25;
            tmc.lam[0][i] = (60.0 + (double)(i % 32) + edge) * df;
            tmc.lam[1][i] = (cls == 15) ? 1.25e-7 : (-2.5e-8 + (double)cls * 1.25e-9);
            tmc.lam[2][i] = (double)(cls % 5) * 1.25e-14;
        }
        float st_mc_auto[200], st_mc_scal[200], st_cls_ref[200];
        CHECK(vn_combine_list(&sp_b, &sp, &tmc, st_mc_auto, NULL) == VN_OK);
        CHECK(vn_combine_list(&sp_s, &sp, &tmc, st_mc_scal, NULL) == VN_OK);
        /* Reference: evaluate each (fd, fdd) class alone (single_class = 1 -> class-batched split/carry path). */
        vn_templates tone;
        CHECK(vn_templates_alloc(a, 4, &tone) == VN_OK);
        tone.n = 4;
        for (int64_t c0 = 0; c0 < n_mc; c0 += 4) {
            for (int j = 0; j < 4; j++) {
                tone.lam[0][j] = tmc.lam[0][c0 + j];
                tone.lam[1][j] = tmc.lam[1][c0 + j];
                tone.lam[2][j] = tmc.lam[2][c0 + j];
            }
            CHECK(vn_combine_list(&sp_b, &sp, &tone, st_cls_ref + c0, NULL) == VN_OK);
        }
        for (int64_t i = 0; i < n_mc; i++) {
            CHECK(st_mc_auto[i] == st_cls_ref[i]);
            CHECK(st_mc_scal[i] == st_cls_ref[i]);
        }
    }

    vn_arena_destroy(a);
}

/* ============================================================================
 * 2. INCOH_TREE: FDMT, MC-FDMT, CS-FDMT across L, G_inc, M_s, negative drifts, wraps
 * ============================================================================ */
static void test_incoh_tree(void) {
    struct {
        int L, G_inc, M_s, Nf, c1_lo, c1_hi, c2_lo, c2_hi, TF, pad;
        int mid_center;
    } cases[] = {
        /* Plain / MC-FDMT: L=3,4,5, G=1,2,3, single & multi-strip, negative drifts, edge pad=0 */
        {3, 1, 0, 180, 0, 8, 0, 1, 64, 40, 0},
        {4, 1, 0, 260, -8, 20, 0, 1, 128, 64, 0},
        {4, 2, 0, 200, 0, 16, 0, 2, 64, 48, 1},
        {3, 3, 0, 150, 2, 7, 0, 1, 64, 32, 0},
        /* CS-FDMT: R = 3, 5, 7 (M_s = 1, 2, 3), including boundary wraps qL, qR in {-1, 0, +1} and wide wraps */
        {4, 1, 1, 220, 0, 16, 0, 3, 128, 64, 0},
        {5, 1, 2, 300, 0, 32, 0, 5, 128, 80, 0},
        {4, 2, 2, 180, 4, 14, 0, 5, 64, 64, 1},
        {5, 1, 3, 250, -10, 25, 0, 7, 128, 96, 0},
        /* Small L=2 with M_s=1 (forces qH in {-2, -1, 0, 1, 2}!) */
        {2, 1, 1, 120, 0, 4, 0, 3, 64, 32, 0},
        /* Safe edge clamping with pad_bins = 0 */
        {4, 1, 1, 160, 0, 16, 0, 3, 64, 0, 0},
    };
    const int ncases = (int)(sizeof cases / sizeof cases[0]);

    for (int ci = 0; ci < ncases; ci++) {
        vn_arena *a = NULL;
        CHECK(vn_arena_create(64u << 20, &a) == VN_OK);
        int L = cases[ci].L, G_inc = cases[ci].G_inc, M_s = cases[ci].M_s;
        int M_tree = 1 << L, M_seg = M_tree * G_inc;
        int Nf = cases[ci].Nf, pad = cases[ci].pad;
        int n_bins = Nf + 2 * M_tree + 4 * M_s + 32;
        double T_seg = 100.0;
        double df = 1.0 / (2.0 * T_seg);

        vn_segspectra sp = make_power_spectra(a, M_seg, 1, n_bins, pad, 2, T_seg, 0.0, 0.0, 0, 200 + (uint64_t)ci);
        /* Set t_mid starting at 0 (if !mid_center) or centered at 0 (if mid_center). */
        double dt_leaf = (double)G_inc * T_seg;
        double dt_span = (M_tree > 1) ? ((double)(M_tree - 1) * dt_leaf) : dt_leaf;
        for (int s = 0; s < M_seg; s++) {
            int b = s / G_inc;
            sp.t_mid[s] = cases[ci].mid_center ? ((double)b - 0.5 * (double)(M_tree - 1)) * dt_leaf : (double)b * dt_leaf;
        }

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_RECT_FMEAN;
        bank.ndim = 3;
        bank.gen[0][0] = df;
        bank.gen[1][1] = -df / dt_span;
        bank.gen[2][2] = 0.0;
        bank.origin[0] = (double)(M_tree + 2 * M_s + 10) * df;
        bank.lo[0] = 0; bank.hi[0] = Nf;
        bank.lo[1] = cases[ci].c1_lo; bank.hi[1] = cases[ci].c1_hi;
        bank.lo[2] = cases[ci].c2_lo; bank.hi[2] = cases[ci].c2_hi;

        vn_combine_spec spec;
        memset(&spec, 0, sizeof spec);
        spec.kind = VN_COMB_INCOH_TREE;
        spec.variant = (M_s > 0) ? VN_VAR_CS_FDMT : VN_VAR_MC_FDMT;
        spec.backend = VN_BACKEND_AUTO;
        spec.N = M_seg;
        spec.tree_L = L;
        spec.tree_G_inc = G_inc;
        spec.tree_Ms = M_s;
        spec.tree_TF = cases[ci].TF;

        vn_select_spec sel;
        memset(&sel, 0, sizeof sel);
        sel.x = 4.0f * (float)M_seg + 2.8f * sqrtf(8.0f * (float)M_seg);
        float thr = sel.x * (1.0f - VN_THRESH_GUARD);

        vn_survivors out_avx, out_scal;
        memset(&out_avx, 0, sizeof out_avx);
        memset(&out_scal, 0, sizeof out_scal);
        vn_counters cnt;
        vn_counters_zero(&cnt);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &out_avx, &cnt) == VN_OK);
        spec.backend = VN_BACKEND_SCALAR;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &out_scal, NULL) == VN_OK);
        check_survivors_equal(&out_avx, &out_scal, 1.0e-5f);

        int64_t expect_tpl = (int64_t)Nf * (bank.hi[1] - bank.lo[1]) * (bank.hi[2] - bank.lo[2]);
        CHECK(cnt.u[VN_U_TEMPLATE] == (uint64_t)expect_tpl);
        CHECK(cnt.u[VN_U_TREE_NODE] > (uint64_t)expect_tpl);

        /* Independent naive Brady / CS-FDMT path reference for EVERY survivor AND total survivor count! */
        double t_leaf0 = sp.t_mid[0];
        double mid_slope = bank.gen[1][1] * t_leaf0 / df;
        int64_t row_len = (int64_t)n_bins + 2 * (int64_t)pad;
        int p_full[64], p_h[32];
        int R_cs = 2 * M_s + 1;
        int M_half = M_tree >> 1;
        int mod_h = M_half - 1;
        int64_t ref_count = 0;
        double max_err = 0.0;
        int64_t surv_idx = 0;

        /* Iterate in the EXACT sorted order (c0, c1, c2) or match per-coordinate. */
        int n2 = bank.hi[2] - bank.lo[2];
        int n1 = bank.hi[1] - bank.lo[1];
        float *ref_grid = (float *)calloc((size_t)Nf * (size_t)n1 * (size_t)n2, sizeof(float));

        for (int c2_st = bank.lo[2]; c2_st < bank.hi[2]; c2_st += R_cs) {
            int nsub = bank.hi[2] - c2_st;
            if (nsub > R_cs) nsub = R_cs;
            int c2_mid = c2_st + nsub / 2;
            int c1 = bank.lo[1];
            while (c1 < bank.hi[1]) {
                int q_s, d_lo;
                floor_divmod_i(c1, M_tree - 1, &q_s, &d_lo);
                int c1_base = q_s * (M_tree - 1);
                int c1_end = c1_base + (M_tree - 1);
                if (c1_end > bank.hi[1]) c1_end = bank.hi[1];
                int d_hi = (c1_end - 1) - c1_base;
                if (c1_end == bank.hi[1] - 1 && (c1_end - c1_base) == (M_tree - 1)) {
                    d_hi = M_tree - 1;
                    c1_end = bank.hi[1];
                }
                double f0_b = bank.origin[0];
                double fd_b = bank.origin[1] + bank.gen[1][1] * c1_base;
                int64_t seg_off[256];
                for (int s = 0; s < M_seg; s++) {
                    double nu = f0_b + fd_b * sp.t_mid[s];
                    seg_off[s] = (int64_t)floor(nu / df + 0.5) + pad;
                }
                for (int im = 0; im < nsub; im++) {
                    int m_int = (c2_st + im) - c2_mid;
                    int c2 = c2_st + im;
                    for (int d = d_lo; d <= d_hi; d++) {
                        int msh = (int)floor((double)d * mid_slope + 0.5);
                        if (nsub == 1 && m_int == 0) {
                            brady_path(L, d, p_full);
                        } else {
                            int q0 = d >> 1, r0 = d & 1;
                            int qL, dL, qR, dR;
                            floor_divmod_i(q0 + 2 * m_int, mod_h, &qL, &dL);
                            floor_divmod_i(q0 - 2 * m_int, mod_h, &qR, &dR);
                            brady_path(L - 1, dL, p_h);
                            for (int bh = 0; bh < M_half; bh++) p_full[bh] = -m_int + qL * bh + p_h[bh];
                            brady_path(L - 1, dR, p_h);
                            for (int bh = 0; bh < M_half; bh++)
                                p_full[M_half + bh] = (q0 + r0) + m_int + qR * bh + p_h[bh];
                        }
                        for (int k = 0; k < Nf; k++) {
                            double acc = 0.0;
                            for (int b = 0; b < M_tree; b++) {
                                for (int g = 0; g < G_inc; g++) {
                                    int s = b * G_inc + g;
                                    int64_t idx = seg_off[s] + k + msh - p_full[b];
                                    if (idx >= 0 && idx < row_len) acc += sp.data[(size_t)s * (size_t)sp.stride + (size_t)idx];
                                }
                            }
                            float vf = (float)acc;
                            ref_grid[((size_t)k * (size_t)n1 + (size_t)(c1_base + d - bank.lo[1])) * (size_t)n2 +
                                     (size_t)(c2 - bank.lo[2])] = vf;
                            if (vf >= thr) ref_count++;
                        }
                    }
                }
                c1 = c1_end;
            }
        }

        CHECK(out_avx.t.n == ref_count);
        for (surv_idx = 0; surv_idx < out_avx.t.n; surv_idx++) {
            int k = out_avx.t.c[0][surv_idx] - bank.lo[0];
            int i1 = out_avx.t.c[1][surv_idx] - bank.lo[1];
            int i2 = out_avx.t.c[2][surv_idx] - bank.lo[2];
            float rv = ref_grid[((size_t)k * (size_t)n1 + (size_t)i1) * (size_t)n2 + (size_t)i2];
            double err = fabs((double)out_avx.stat[surv_idx] - (double)rv);
            if (err > max_err) max_err = err;
        }
        CHECK(max_err < 1.0e-3);
        free(ref_grid);

#ifdef _OPENMP
        if (ci == 5) {
            spec.backend = VN_BACKEND_AUTO;
            vn_survivors s1, s4;
            memset(&s1, 0, sizeof s1);
            memset(&s4, 0, sizeof s4);
            omp_set_num_threads(1);
            CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s1, NULL) == VN_OK);
            omp_set_num_threads(4);
            CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s4, NULL) == VN_OK);
            check_survivors_equal(&s1, &s4, 0.0f);
        }
#endif
        vn_arena_destroy(a);
    }
}

/* ============================================================================
 * 3. COH_SEGCOMB (rec, sincos, d4, xfft) and COH_DIRECT (span_fft, zoom, dft)
 * ============================================================================ */
static void test_coh_segcomb_and_direct(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);

    /* Test N = 2 blocks x G = 300 fine segments (> 256 to exercise recurrence re-anchoring!). */
    const int32_t N = 2, G = 300, M_tot = N * G;
    const int32_t n_col = 5, n_bins = 64, pad = 16, P = 4;
    const double T_seg = 100.0;
    const double df = 1.0 / ((double)P * T_seg);
    vn_segspectra sp = make_complex_spectra(a, M_tot, n_col, n_bins, pad, P, T_seg, -2.0e-8, 1.0e-8, 303);

    vn_templates tpl;
    CHECK(vn_templates_alloc(a, 16, &tpl) == VN_OK);
    tpl.n = 16;
    for (int64_t i = 0; i < 16; i++) {
        tpl.lam[0][i] = (20.0 + 0.25 * (double)i) * df;
        tpl.lam[1][i] = -1.5e-8 + (double)(i % 4) * 7.0e-9;
        tpl.lam[2][i] = (double)(i / 4) * 1.0e-14;
    }

    float s_dft[16], s_rec[16], s_sc_avx[16], s_sc_scal[16];
    vn_combine_spec sp_dft = {VN_COMB_COH_DIRECT, VN_VAR_SPAN_DFT, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    vn_combine_spec sp_rec = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    vn_combine_spec sp_sca = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_SINCOS, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    vn_combine_spec sp_scs = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_SINCOS, VN_BACKEND_SCALAR, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};

    vn_counters c_dft, c_rec;
    vn_counters_zero(&c_dft);
    vn_counters_zero(&c_rec);
    CHECK(vn_combine_list(&sp_dft, &sp, &tpl, s_dft, &c_dft) == VN_OK);
    CHECK(vn_combine_list(&sp_rec, &sp, &tpl, s_rec, &c_rec) == VN_OK);
    CHECK(vn_combine_list(&sp_sca, &sp, &tpl, s_sc_avx, NULL) == VN_OK);
    CHECK(vn_combine_list(&sp_scs, &sp, &tpl, s_sc_scal, NULL) == VN_OK);

    CHECK(c_dft.u[VN_U_TEMPLATE] == 16 && c_dft.u[VN_U_CHILD_TERM] == (uint64_t)(16 * M_tot));
    CHECK(c_rec.u[VN_U_TEMPLATE] == 16 && c_rec.u[VN_U_CHILD_TERM] == (uint64_t)(16 * M_tot));
    CHECK(c_rec.u[VN_U_SEGCOMB_FLOP] == (uint64_t)(16 * (52 * M_tot + 300)));

    for (int64_t i = 0; i < 16; i++) {
        CHECK(fabsf(s_rec[i] - s_dft[i]) <= 1.0e-4f * (fabsf(s_dft[i]) + 1.0f));
        CHECK(fabsf(s_sc_avx[i] - s_dft[i]) <= 1.0e-4f * (fabsf(s_dft[i]) + 1.0f));
        CHECK(fabsf(s_sc_avx[i] - s_sc_scal[i]) <= 1.0e-5f * (fabsf(s_sc_avx[i]) + 1.0f));
    }

    /* Test VN_VAR_SEG_D4 on P=1 spectra: pure noiseless half-bin signal -> exact capture 80/(9*pi^2) = 0.90063! */
    vn_segspectra sp1 = make_complex_spectra(a, 16, 1, 64, 8, 1, 100.0, 0.0, 0.0, 304);
    memset(sp1.data, 0, (size_t)sp1.n_seg * (size_t)sp1.n_col * (size_t)sp1.stride * 4u * sizeof(float));
    double f_sig = 24.5 / 100.0; /* exact half-bin */
    for (int32_t s = 0; s < 16; s++) {
        double t = sp1.t_mid[s];
        double ph = 2.0 * M_PI * f_sig * t;
        double cr = cos(ph), si = sin(ph);
        sp1.abc[3 * s + 0] = 1.0;
        sp1.abc[3 * s + 1] = 1.0;
        sp1.abc[3 * s + 2] = 0.0;
        for (int32_t b = 0; b < sp1.n_bins + 2 * sp1.pad_bins; b++) {
            double k_bin = (double)(b - sp1.pad_bins);
            double dl = 24.5 - k_bin;
            double amp = (fabs(dl) < 1e-12) ? 1.0 : sin(M_PI * dl) / (M_PI * dl);
            float *p = sp1.data + ((size_t)s * (size_t)sp1.stride + (size_t)b) * 4u;
            p[0] = (float)(amp * cr);
            p[1] = (float)(amp * si);
            p[2] = 0.0f;
            p[3] = 0.0f;
        }
    }
    vn_templates t_d4;
    CHECK(vn_templates_alloc(a, 1, &t_d4) == VN_OK);
    t_d4.n = 1;
    t_d4.lam[0][0] = f_sig;
    t_d4.lam[1][0] = 0.0;
    t_d4.lam[2][0] = 0.0;
    float s_d4 = 0.0f;
    vn_combine_spec sp_d4 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_D4, VN_BACKEND_AUTO, 1, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    CHECK(vn_combine_list(&sp_d4, &sp1, &t_d4, &s_d4, NULL) == VN_OK);
    /* Expected 2F = 2 * 16 * (80 / (9 * pi^2)) = 28.82026... */
    double expect_d4 = 2.0 * 16.0 * (80.0 / (9.0 * M_PI * M_PI));
    CHECK(fabs((double)s_d4 - expect_d4) < 1.0e-3);

    /* Test VN_VAR_XFFT on a grid-aligned block of 16 frequency children (G = 16, N = 2, N_fft = 64). */
    vn_segspectra spx = make_complex_spectra(a, 32, 3, 64, 16, 8, 100.0, -1.0e-8, 1.0e-8, 305);
    vn_templates tx;
    CHECK(vn_templates_alloc(a, 16, &tx) == VN_OK);
    tx.n = 16;
    double df_x = 1.0 / (64.0 * 100.0); /* exact N_fft = 64 grid! */
    double f_base_x = 20.0 / (8.0 * 100.0);
    for (int64_t i = 0; i < 16; i++) {
        tx.lam[0][i] = f_base_x + (double)i * df_x;
        tx.lam[1][i] = 0.0;
        tx.lam[2][i] = 0.0;
    }
    float s_xfft[16], s_ref_x[16];
    vn_combine_spec sp_xf = {VN_COMB_COH_SEGCOMB, VN_VAR_XFFT, VN_BACKEND_AUTO, 2, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    vn_combine_spec sp_rx = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, 2, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    vn_counters c_xf;
    vn_counters_zero(&c_xf);
    CHECK(vn_combine_list(&sp_xf, &spx, &tx, s_xfft, &c_xf) == VN_OK);
    CHECK(vn_combine_list(&sp_rx, &spx, &tx, s_ref_x, NULL) == VN_OK);
    {
        /* Regression: a tile pool calls the xfft list path while holding the planner mutex (exec.c
         * lock_xfft); the FFTW-planned path (scalar impl, or N_fft > 256 on AVX2) must not take it again.
         * A regression self-deadlocks here: SIGALRM after 60 s fails the test instead of hanging make test. */
        extern void vn_x_fftw_lock(void);
        extern void vn_x_fftw_unlock(void);
        vn_combine_spec sp_xs = sp_xf;
        sp_xs.impl = 1;
        float s_xs[16];
        alarm(60);
        vn_x_fftw_lock();
        CHECK(vn_combine_list(&sp_xs, &spx, &tx, s_xs, NULL) == VN_OK);
        vn_x_fftw_unlock();
        alarm(0);
        for (int64_t i = 0; i < 16; i++) CHECK(fabsf(s_xs[i] - s_xfft[i]) <= 1.0e-3f * (fabsf(s_xfft[i]) + 1.0f));
    }
    /* All 16 children span 16 / (64 * 100) = 0.0025 Hz > w_blk = 1 / (16 * 100) = 0.000625 Hz -> multiple blocks,
     * and FFT calls of size 64 must be recorded! */
    int32_t cls64 = vn_fft_class(64);
    CHECK(c_xf.u[VN_U_FFT_CALL] > 0 && c_xf.fft_calls[cls64] == c_xf.u[VN_U_FFT_CALL]);
    /* Inside a single narrow block (span < 1/(4*P*T_seg)), every child maps to the EXACT same bin as f_b,
     * so xFFT must equal rec to float32 precision! */
    vn_templates tx1;
    CHECK(vn_templates_alloc(a, 4, &tx1) == VN_OK);
    tx1.n = 4;
    for (int64_t i = 0; i < 4; i++) {
        tx1.lam[0][i] = f_base_x + (double)i * df_x; /* max offset 3/6400 = 0.375 * bin_width < 0.5 bin */
        tx1.lam[1][i] = 0.0;
        tx1.lam[2][i] = 0.0;
    }
    float s_xf1[4], s_rc1[4];
    vn_counters c_xf1;
    vn_counters_zero(&c_xf1);
    CHECK(vn_combine_list(&sp_xf, &spx, &tx1, s_xf1, &c_xf1) == VN_OK);
    CHECK(vn_combine_list(&sp_rx, &spx, &tx1, s_rc1, NULL) == VN_OK);
    CHECK(c_xf1.fft_calls[cls64] == 4); /* 1 block x 2 groups x 2 (Fa, Fb) */
    for (int i = 0; i < 4; i++) CHECK(fabsf(s_xf1[i] - s_rc1[i]) <= 1.0e-3f * (fabsf(s_rc1[i]) + 1.0f));

    /* Test COH_DIRECT span_fft & zoom on full bank (POWER and COMPLEX). */
    vn_segspectra sp_p1 = make_power_spectra(a, 1, 3, 128, 16, 2, 1000.0, -1.0e-8, 1.0e-8, 0, 306);
    vn_bank_tile bk;
    memset(&bk, 0, sizeof bk);
    bk.kind = VN_BANK_FFTGRID;
    bk.ndim = 2;
    bk.gen[0][0] = 1.0 / (2.0 * 1000.0);
    bk.gen[1][1] = 1.0e-8;
    bk.origin[1] = -1.0e-8;
    bk.lo[0] = 0; bk.hi[0] = 128;
    bk.lo[1] = 0; bk.hi[1] = 3;
    vn_select_spec sel = {VN_SEL_FIXED, 10.0f, 0, 4, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
    vn_combine_spec sp_sf = {VN_COMB_COH_DIRECT, VN_VAR_SPAN_FFT, VN_BACKEND_AUTO, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    vn_combine_spec sp_zm = {VN_COMB_COH_DIRECT, VN_VAR_ZOOM, VN_BACKEND_SCALAR, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    vn_survivors o_sf, o_zm;
    memset(&o_sf, 0, sizeof o_sf);
    memset(&o_zm, 0, sizeof o_zm);
    CHECK(vn_combine_full_bank(&sp_sf, &sp_p1, &bk, &sel, a, &o_sf, NULL) == VN_OK);
    CHECK(vn_combine_full_bank(&sp_zm, &sp_p1, &bk, &sel, a, &o_zm, NULL) == VN_OK);
    check_survivors_equal(&o_sf, &o_zm, 0.0f);

    /* Test COH_SEGCOMB full-bank streaming & irregular t_mid. */
    {
        vn_segspectra sp_ir = make_complex_spectra(a, 16, 1, 64, 8, 4, 100.0, 0.0, 0.0, 307);
        for (int32_t s = 0; s < 16; s++) sp_ir.t_mid[s] += (s % 3 == 0 ? 12.5 : -7.25); /* non-uniform gaps */
        vn_bank_tile bk_ir;
        memset(&bk_ir, 0, sizeof bk_ir);
        bk_ir.ndim = 1;
        bk_ir.gen[0][0] = 1.0 / 400.0;
        bk_ir.origin[0] = 10.0 / 400.0;
        bk_ir.lo[0] = 0; bk_ir.hi[0] = 24;
        vn_select_spec sel_ir = {VN_SEL_FIXED, 6.0f, 0, 8, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
        vn_combine_spec sc_ir1 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
        vn_combine_spec sc_ir2 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_SINCOS, VN_BACKEND_AUTO, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
        vn_combine_spec sc_ir3 = {VN_COMB_COH_DIRECT, VN_VAR_SPAN_DFT, VN_BACKEND_AUTO, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
        vn_survivors o1, o2, o3;
        memset(&o1, 0, sizeof o1); memset(&o2, 0, sizeof o2); memset(&o3, 0, sizeof o3);
        CHECK(vn_combine_full_bank(&sc_ir1, &sp_ir, &bk_ir, &sel_ir, a, &o1, NULL) == VN_OK);
        CHECK(vn_combine_full_bank(&sc_ir2, &sp_ir, &bk_ir, &sel_ir, a, &o2, NULL) == VN_OK);
        CHECK(vn_combine_full_bank(&sc_ir3, &sp_ir, &bk_ir, &sel_ir, a, &o3, NULL) == VN_OK);
        check_survivors_equal(&o1, &o2, 1.0e-4f);
        check_survivors_equal(&o1, &o3, 1.0e-4f);
    }

    /* Stress test COH_SEGCOMB/rec AVX2 blocked fp32-phasor path vs SCALAR reference across:
     * Mode 0 (fd=fdd=0), Mode 1 (fd!=0), Mode 2 (fdd!=0), G={1,2,3,15,70}, n_col={1,5},
     * subbin_u/k0/inactive segments/partial OOB, n_det_out=2, and 1-vs-4 thread bit-identity. */
    {
        struct { int N, G, n_col, mode, use_gaps, use_sub_k0, use_oob; } scases[] = {
            {4, 1, 1, 0, 0, 0, 0},
            {4, 2, 1, 0, 0, 0, 0},
            {6, 3, 1, 0, 0, 0, 0},
            {3, 15, 1, 0, 1, 0, 0},
            {1, 70, 1, 0, 1, 1, 1},
            {3, 15, 5, 1, 1, 1, 1},
            {2, 40, 5, 2, 1, 1, 1},
            {2, 3, 5, 2, 0, 0, 0},
        };
        const int nsc = (int)(sizeof scases / sizeof scases[0]);
        for (int ci = 0; ci < nsc; ci++) {
            int32_t cN = scases[ci].N, cG = scases[ci].G, cM = cN * cG;
            int32_t cnc = scases[ci].n_col;
            vn_segspectra spt = make_complex_spectra(a, cM, cnc, 64, 8, 4, 120.0, -2.0e-8, 1.0e-8, 320 + (uint64_t)ci);
            double dft = 1.0 / (4.0 * 120.0);
            if (scases[ci].use_gaps) {
                for (int32_t s = 0; s < cM; s += 7) spt.seg_active[s] = 0;
            }
            if (scases[ci].use_sub_k0) {
                for (int32_t s = 0; s < cM; s++) {
                    spt.subbin_u[s] = 0.13 * (double)(s % 5);
                    spt.k0[s] = (s % 3) - 1;
                }
            }
            int64_t nt = 37; /* non-multiple of 8 */
            vn_templates tt;
            CHECK(vn_templates_alloc(a, nt, &tt) == VN_OK);
            tt.n = nt;
            for (int64_t i = 0; i < nt; i++) {
                double fb = (scases[ci].use_oob && (i % 9 == 0)) ? -12.0 : (16.0 + 0.7 * (double)i);
                tt.lam[0][i] = fb * dft;
                tt.lam[1][i] = (scases[ci].mode >= 1) ? (-1.5e-8 + (double)(i % 7) * 5.0e-9) : 0.0;
                tt.lam[2][i] = (scases[ci].mode >= 2) ? ((double)((i % 5) - 2) * 2.0e-14) : 0.0;
            }
            float sa[37], sb[37];
            vn_combine_spec sp_a = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, cN, cG, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
            vn_combine_spec sp_b = sp_a;
            sp_b.backend = VN_BACKEND_SCALAR;
            CHECK(vn_combine_list(&sp_a, &spt, &tt, sa, NULL) == VN_OK);
            CHECK(vn_combine_list(&sp_b, &spt, &tt, sb, NULL) == VN_OK);
            for (int64_t i = 0; i < nt; i++) {
                CHECK(fabsf(sa[i] - sb[i]) <= 1.0e-4f * (fabsf(sb[i]) + 1.0f));
            }
#ifdef _OPENMP
            if (ci == 6) {
                float s1[37], s4[37];
                omp_set_num_threads(1);
                CHECK(vn_combine_list(&sp_a, &spt, &tt, s1, NULL) == VN_OK);
                omp_set_num_threads(4);
                CHECK(vn_combine_list(&sp_a, &spt, &tt, s4, NULL) == VN_OK);
                for (int64_t i = 0; i < nt; i++) CHECK(s1[i] == s4[i]);
            }
#endif
        }

        /* Multi-detector (n_det_out = 2) check. */
        vn_segspectra sp2 = make_complex_spectra(a, 16, 3, 48, 8, 4, 100.0, -1.0e-8, 1.0e-8, 340);
        size_t det_floats = (size_t)sp2.n_seg * (size_t)sp2.n_col * (size_t)sp2.stride * 4u;
        float *data2 = (float *)vn_arena_alloc(a, 2u * det_floats * sizeof(float), VN_ALIGN);
        CHECK(data2 != NULL);
        memcpy(data2, sp2.data, det_floats * sizeof(float));
        for (size_t k = 0; k < det_floats; k++) data2[det_floats + k] = 0.7f * sp2.data[k] - 0.1f;
        sp2.data = data2;
        sp2.n_det_out = 2;
        vn_templates tt2;
        CHECK(vn_templates_alloc(a, 19, &tt2) == VN_OK);
        tt2.n = 19;
        for (int64_t i = 0; i < 19; i++) {
            tt2.lam[0][i] = (12.0 + 0.8 * (double)i) / 400.0;
            tt2.lam[1][i] = -5.0e-9 + (double)(i % 3) * 5.0e-9;
            tt2.lam[2][i] = (double)(i % 2) * 1.0e-14;
        }
        float sm_a[19], sm_s[19];
        vn_combine_spec sp_ma = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
        vn_combine_spec sp_ms = sp_ma;
        sp_ms.backend = VN_BACKEND_SCALAR;
        CHECK(vn_combine_list(&sp_ma, &sp2, &tt2, sm_a, NULL) == VN_OK);
        CHECK(vn_combine_list(&sp_ms, &sp2, &tt2, sm_s, NULL) == VN_OK);
        for (int64_t i = 0; i < 19; i++) {
            CHECK(fabsf(sm_a[i] - sm_s[i]) <= 1.0e-4f * (fabsf(sm_s[i]) + 1.0f));
        }
    }

    vn_arena_destroy(a);
}

/* ============================================================================
 * 3b. Lever 3: COH_SEGCOMB/xfft AVX2 (off-grid + on-grid FFTW), COH_DIRECT
 *     complex full-bank streaming, and COH-HMM AVX2 vs scalar/ref checks
 * ============================================================================ */
static void test_xfft_and_coh_direct_avx2(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(0, &a) == VN_OK);

    /* (a) COH_SEGCOMB/xfft: off-grid random-f, off-grid dense 3D+gaps+2det, on-grid FFTW. */
    {
        const double T_seg = 100.0;
        const int32_t P = 4;
        const double df = 1.0 / ((double)P * T_seg);

        /* (a1) On-grid FFTW (N=4, G=16, N_fft=32, 8 blocks x 12 children = 96 templates). */
        vn_segspectra sp = make_complex_spectra(a, 64, 1, 96, 8, P, T_seg, 0.0, 0.0, 8101);
        const int32_t N_fft = 32;
        const double df_c = 1.0 / ((double)N_fft * T_seg);
        vn_templates t_on;
        CHECK(vn_templates_alloc(a, 96, &t_on) == VN_OK);
        t_on.n = 96;
        for (int b = 0; b < 8; b++) {
            double f0 = (12.0 + (double)(b * 5)) * df;
            for (int k = 0; k < 12; k++) {
                int idx = b * 12 + k;
                t_on.lam[0][idx] = f0 + (double)k * df_c;
                t_on.lam[1][idx] = 0.0;
                t_on.lam[2][idx] = 0.0;
            }
        }
        float sa[96], sr[96];
        vn_counters ca, cr;
        memset(&ca, 0, sizeof ca);
        memset(&cr, 0, sizeof cr);
        vn_combine_spec s_on = {VN_COMB_COH_SEGCOMB, VN_VAR_XFFT, VN_BACKEND_AUTO, 4, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        vn_combine_spec s_on_ref = s_on;
        s_on_ref.impl = 1;
        CHECK(vn_combine_list(&s_on, &sp, &t_on, sa, &ca) == VN_OK);
        CHECK(vn_combine_list(&s_on_ref, &sp, &t_on, sr, &cr) == VN_OK);
        CHECK(ca.u[VN_U_TEMPLATE] == cr.u[VN_U_TEMPLATE]);
        CHECK(ca.u[VN_U_CHILD_TERM] == cr.u[VN_U_CHILD_TERM]);
        for (int i = 0; i < 96; i++) {
            CHECK(fabsf(sa[i] - sr[i]) <= 1.0e-4f * (fabsf(sr[i]) + 1.0f));
        }

        /* (a2) Off-grid dense 3D + gaps + OOB + n_det=2 (N=4, G=12). */
        vn_segspectra sp2 = make_complex_spectra(a, 48, 5, 64, 8, P, T_seg, -1.0e-8, 1.0e-8, 8102);
        sp2.seg_active[0] = 0;
        sp2.seg_active[17] = 0;
        size_t det_f = (size_t)sp2.n_seg * (size_t)sp2.n_col * (size_t)sp2.stride * 4u;
        float *d2 = (float *)vn_arena_alloc(a, 2u * det_f * sizeof(float), VN_ALIGN);
        CHECK(d2 != NULL);
        memcpy(d2, sp2.data, det_f * sizeof(float));
        for (size_t k = 0; k < det_f; k++) d2[det_f + k] = 0.6f * sp2.data[k] + 0.05f;
        sp2.data = d2;
        sp2.n_det_out = 2;

        vn_templates t_off;
        CHECK(vn_templates_alloc(a, 72, &t_off) == VN_OK);
        t_off.n = 72;
        for (int b = 0; b < 12; b++) {
            double f0 = (b == 11 ? 75.0 : (10.0 + (double)(b * 4))) * df; /* b=11 tests OOB */
            double fd_v = -6.0e-9 + (double)(b % 5) * 3.0e-9;
            double fdd_v = (b % 3 == 0) ? 1.5e-14 : 0.0;
            for (int k = 0; k < 6; k++) {
                int idx = b * 6 + k;
                t_off.lam[0][idx] = f0 + ((double)k + 0.17 * (double)(k % 3)) * (df * 0.04);
                t_off.lam[1][idx] = fd_v;
                t_off.lam[2][idx] = fdd_v;
            }
        }
        float oa[72], orf[72];
        memset(&ca, 0, sizeof ca);
        memset(&cr, 0, sizeof cr);
        vn_combine_spec s_off = {VN_COMB_COH_SEGCOMB, VN_VAR_XFFT, VN_BACKEND_AUTO, 4, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        vn_combine_spec s_off_ref = s_off;
        s_off_ref.impl = 1;
        CHECK(vn_combine_list(&s_off, &sp2, &t_off, oa, &ca) == VN_OK);
        CHECK(vn_combine_list(&s_off_ref, &sp2, &t_off, orf, &cr) == VN_OK);
        CHECK(ca.u[VN_U_TEMPLATE] == cr.u[VN_U_TEMPLATE]);
        CHECK(ca.u[VN_U_CHILD_TERM] == cr.u[VN_U_CHILD_TERM]);
        for (int i = 0; i < 72; i++) {
            CHECK(fabsf(oa[i] - orf[i]) <= 1.0e-4f * (fabsf(orf[i]) + 1.0f));
        }
#ifdef _OPENMP
        float o1[72], o4[72];
        omp_set_num_threads(1);
        CHECK(vn_combine_list(&s_off, &sp2, &t_off, o1, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_list(&s_off, &sp2, &t_off, o4, NULL) == VN_OK);
        for (int i = 0; i < 72; i++) CHECK(o1[i] == o4[i]);
#endif
    }

    /* (b) COH_DIRECT/zoom complex full-bank AVX2 streaming vs impl=1 chunked ref (N=1 and N=8, n_det=1,2). */
    {
        const double T_seg = 100.0;
        const int32_t P = 2;
        const double df = 1.0 / ((double)P * T_seg);
        const int32_t Nf = 4200;
        const int32_t n_bins = Nf + 32;
        const int32_t pad = 8;

        for (int ci = 0; ci < 3; ci++) {
            size_t mk = vn_arena_mark(a);
            int32_t cN = (ci == 2) ? 8 : 1;
            int32_t nd = (ci >= 1) ? 2 : 1;
            vn_segspectra sp = make_complex_spectra(a, cN, 1, n_bins, pad, P, T_seg, 0.0, 0.0, 8200u + (uint64_t)ci);
            if (ci == 2) sp.seg_active[3] = 0;
            if (nd == 2) {
                size_t det_f = (size_t)sp.n_seg * (size_t)sp.n_col * (size_t)sp.stride * 4u;
                float *d2 = (float *)vn_arena_alloc(a, 2u * det_f * sizeof(float), VN_ALIGN);
                CHECK(d2 != NULL);
                memcpy(d2, sp.data, det_f * sizeof(float));
                for (size_t k = 0; k < det_f; k++) d2[det_f + k] = 0.5f * sp.data[k] - 0.03f;
                sp.data = d2;
                sp.n_det_out = 2;
            }
            vn_bank_tile bank;
            memset(&bank, 0, sizeof bank);
            bank.kind = VN_BANK_FFTGRID;
            bank.ndim = 1;
            bank.origin[0] = (ci == 2 ? -4.0 : 8.0) * df; /* ci==2 tests left-edge OOB */
            bank.gen[0][0] = df;
            bank.lo[0] = 0;
            bank.hi[0] = Nf;

            float thr = (ci == 1) ? -1.0f : (8.0f * (float)cN);
            vn_select_spec sel = {VN_SEL_FIXED, thr, 0, 4 * cN, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
            vn_combine_spec sd = {VN_COMB_COH_DIRECT, VN_VAR_ZOOM, VN_BACKEND_AUTO, cN, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec sr = sd;
            sr.impl = 1;
            vn_survivors od, oref;
            vn_counters cd, cr;
            memset(&od, 0, sizeof od);
            memset(&oref, 0, sizeof oref);
            memset(&cd, 0, sizeof cd);
            memset(&cr, 0, sizeof cr);
            CHECK(vn_combine_full_bank(&sd, &sp, &bank, &sel, a, &od, &cd) == VN_OK);
            CHECK(vn_combine_full_bank(&sr, &sp, &bank, &sel, a, &oref, &cr) == VN_OK);
            check_survivors_equal(&od, &oref, 1.0e-4f);
            CHECK(cd.u[VN_U_TEMPLATE] == cr.u[VN_U_TEMPLATE]);
            CHECK(cd.u[VN_U_FSTAT_BIN] == cr.u[VN_U_FSTAT_BIN]);
            vn_arena_release(a, mk);
        }
    }

    /* (c) COH_SEGCOMB/d4 sin-free algebraic AVX2 vs impl=1 scalar fp64 (single-strip, multi-strip, del=0, edge). */
    {
        const double T_seg = 100.0;
        const int32_t P = 1;
        const double df = 1.0 / ((double)P * T_seg);
        int32_t d4_cases[2][2] = {{4, 15}, {1, 70}};
        for (int ci = 0; ci < 2; ci++) {
            size_t mk = vn_arena_mark(a);
            int32_t cN = d4_cases[ci][0], cG = d4_cases[ci][1];
            vn_segspectra sp = make_complex_spectra(a, cN * cG, 1, 96, 8, P, T_seg, 0.0, 0.0, 8300u + (uint64_t)ci);
            vn_templates td;
            CHECK(vn_templates_alloc(a, 64, &td) == VN_OK);
            td.n = 64;
            for (int i = 0; i < 64; i++) {
                /* Mix del==0 exact bins, half-bins, and random fractional bins in unsorted order. */
                int idx = (i * 19) % 64;
                double frac = (i % 8 == 0) ? 0.0 : ((i % 8 == 4) ? 0.5 : (0.11 * (double)(i % 9)));
                td.lam[0][i] = (12.0 + (double)idx + frac) * df;
                td.lam[1][i] = 0.0;
                td.lam[2][i] = 0.0;
            }
            float sa[64], sr[64];
            vn_combine_spec sd = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_D4, VN_BACKEND_AUTO, cN, cG, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec sref = sd;
            sref.impl = 1;
            CHECK(vn_combine_list(&sd, &sp, &td, sa, NULL) == VN_OK);
            CHECK(vn_combine_list(&sref, &sp, &td, sr, NULL) == VN_OK);
            for (int i = 0; i < 64; i++) {
                CHECK(fabsf(sa[i] - sr[i]) <= 1.0e-4f * (fabsf(sr[i]) + 1.0f));
            }
#ifdef _OPENMP
            if (ci == 1) {
                float s1[64], s4[64];
                omp_set_num_threads(1);
                CHECK(vn_combine_list(&sd, &sp, &td, s1, NULL) == VN_OK);
                omp_set_num_threads(4);
                CHECK(vn_combine_list(&sd, &sp, &td, s4, NULL) == VN_OK);
                for (int i = 0; i < 64; i++) CHECK(s1[i] == s4[i]);
            }
#endif
            vn_arena_release(a, mk);
        }
    }

    vn_arena_destroy(a);
}

/* ============================================================================
 * 4. MAXPLUS_TRACK: vanherk vs naive, asymmetric delta, J=1 + J_cells, traceback
 * ============================================================================ */
static void test_maxplus(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);

    const int32_t N = 24, Nf = 160, pad = 16, P = 1;
    const double T_seg = 1000.0;
    const double df = 1.0 / T_seg;
    vn_segspectra sp = make_power_spectra(a, N, 1, Nf, pad, P, T_seg, 0.0, 0.0, 0, 404);

    /* Inject a strong wandering + glitching track into sp so traceback has an unambiguous loud winner! */
    int32_t inj_path[24];
    int32_t cur = 40;
    for (int32_t g = 0; g < N; g++) {
        if (g == 12) cur += 18; /* +18 cell glitch jump at boundary 12! */
        else if (g > 0 && (g % 3 == 0)) cur += 1;
        else if (g > 0 && (g % 5 == 0)) cur -= 1;
        inj_path[g] = cur;
        sp.data[(size_t)g * (size_t)sp.stride + (size_t)(pad + cur)] += 25.0f;
    }

    vn_bank_tile bank;
    memset(&bank, 0, sizeof bank);
    bank.kind = VN_BANK_FFTGRID;
    bank.ndim = 2;
    bank.gen[0][0] = df;
    bank.gen[1][1] = 0.0;
    bank.lo[0] = 0; bank.hi[0] = Nf;
    bank.lo[1] = 0; bank.hi[1] = 2;

    struct { int dm, dp, J, Jc; } mcases[] = {
        {0, 0, 0, 0},
        {1, 1, 0, 0},
        {1, 0, 0, 0},
        {0, 2, 0, 0},
        {3, 1, 0, 0},
        {5, 5, 0, 0},
        {17, 4, 0, 0},
        {0, 0, 1, 20},
        {1, 1, 1, 20},
        {2, 1, 1, 25},
        {1, 1, 1, 300}, /* J_cells > Nf clamp test! */
    };
    const int nm = (int)(sizeof mcases / sizeof mcases[0]);

    for (int ci = 0; ci < nm; ci++) {
        vn_combine_spec s_vh, s_nv, s_sc;
        memset(&s_vh, 0, sizeof s_vh);
        s_vh.kind = VN_COMB_MAXPLUS_TRACK;
        s_vh.variant = VN_VAR_VANHERK;
        s_vh.backend = VN_BACKEND_AUTO;
        s_vh.N = N;
        s_vh.delta_minus = mcases[ci].dm;
        s_vh.delta_plus = mcases[ci].dp;
        s_vh.J = mcases[ci].J;
        s_vh.J_cells = mcases[ci].Jc;
        s_nv = s_vh; s_nv.variant = VN_VAR_MAXPLUS_NAIVE;
        s_sc = s_vh; s_sc.backend = VN_BACKEND_SCALAR;

        vn_select_spec sel;
        memset(&sel, 0, sizeof sel);
        sel.x = 120.0f;

        vn_survivors o_vh, o_nv, o_sc;
        memset(&o_vh, 0, sizeof o_vh);
        memset(&o_nv, 0, sizeof o_nv);
        memset(&o_sc, 0, sizeof o_sc);
        vn_counters cnt;
        vn_counters_zero(&cnt);

        CHECK(vn_combine_full_bank(&s_vh, &sp, &bank, &sel, a, &o_vh, &cnt) == VN_OK);
        CHECK(vn_combine_full_bank(&s_nv, &sp, &bank, &sel, a, &o_nv, NULL) == VN_OK);
        CHECK(vn_combine_full_bank(&s_sc, &sp, &bank, &sel, a, &o_sc, NULL) == VN_OK);

        /* van Herk and naive must be BIT-IDENTICAL! */
        check_survivors_equal(&o_vh, &o_nv, 0.0f);
        check_survivors_equal(&o_vh, &o_sc, 0.0f);
        CHECK(cnt.u[VN_U_TEMPLATE] == (uint64_t)(Nf * 2));
        CHECK(cnt.u[VN_U_MAXPLUS_CELL] == (uint64_t)((1 + mcases[ci].J) * Nf * 2 * (N - 1)));
        CHECK(o_vh.t.n > 0);

        /* Verify traceback on up to 5 survivors (including the loudest one!). */
        int64_t best_i = 0;
        for (int64_t i = 1; i < o_vh.t.n; i++) {
            if (o_vh.stat[i] > o_vh.stat[best_i]) best_i = i;
        }
        int64_t check_ids[2] = {0, best_i};
        for (int k = 0; k < 2; k++) {
            int64_t idx = check_ids[k];
            int32_t path[24];
            CHECK(vn_maxplus_traceback(&s_vh, &sp, &o_vh, idx, path, NULL) == VN_OK);
            CHECK(path[N - 1] == o_vh.aux[idx]);
            double path_sum = 0.0;
            int n_jumps = 0;
            for (int32_t g = 0; g < N; g++) {
                CHECK(path[g] >= 0 && path[g] < Nf);
                path_sum += (double)sp.data[(size_t)g * (size_t)sp.stride + (size_t)(pad + path[g])];
                if (g > 0) {
                    int32_t step = path[g] - path[g - 1];
                    if (step < -mcases[ci].dm || step > mcases[ci].dp) {
                        n_jumps++;
                        CHECK(abs(step) <= mcases[ci].Jc);
                    }
                }
            }
            CHECK(n_jumps <= mcases[ci].J);
            CHECK(fabs(path_sum - (double)o_vh.stat[idx]) <= 1.0e-3);
        }

        /* For J=1, delta=(1,1), J_cells=20, the loudest survivor MUST recover the injected glitch path! */
        if (mcases[ci].dm == 1 && mcases[ci].dp == 1 && mcases[ci].J == 1 && mcases[ci].Jc == 20) {
            int32_t path[24];
            CHECK(vn_maxplus_traceback(&s_vh, &sp, &o_vh, best_i, path, NULL) == VN_OK);
            CHECK(path[N - 1] == inj_path[N - 1]);
            int exact_matches = 0;
            for (int32_t g = 0; g < N; g++) if (path[g] == inj_path[g]) exact_matches++;
            CHECK(exact_matches == N);
        }

        /* For delta=(0,0), J=0, must equal INCOH_DIRECT bit-for-bit! */
        if (mcases[ci].dm == 0 && mcases[ci].dp == 0 && mcases[ci].J == 0) {
            vn_combine_spec s_dir = {VN_COMB_INCOH_DIRECT, VN_VAR_ROW, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
            vn_survivors o_dir;
            memset(&o_dir, 0, sizeof o_dir);
            CHECK(vn_combine_full_bank(&s_dir, &sp, &bank, &sel, a, &o_dir, NULL) == VN_OK);
            CHECK(o_vh.t.n == o_dir.t.n);
            for (int64_t i = 0; i < o_vh.t.n && i < o_dir.t.n; i++) {
                CHECK(o_vh.t.c[0][i] == o_dir.t.c[0][i]);
                CHECK(fabsf(o_vh.stat[i] - o_dir.stat[i]) <= 1.0e-5f);
            }
        }
    }

    /* 1 vs 4 threads bit-identical on MAXPLUS_TRACK J=1. */
#ifdef _OPENMP
    {
        vn_combine_spec s_mp = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0, 1, 1, 1, 20, 0 /* impl */};
        vn_select_spec sel = {VN_SEL_FIXED, 140.0f, 0, 4 * N, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
        vn_survivors s1, s4;
        memset(&s1, 0, sizeof s1);
        memset(&s4, 0, sizeof s4);
        omp_set_num_threads(1);
        CHECK(vn_combine_full_bank(&s_mp, &sp, &bank, &sel, a, &s1, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_full_bank(&s_mp, &sp, &bank, &sel, a, &s4, NULL) == VN_OK);
        check_survivors_equal(&s1, &s4, 0.0f);
    }
#endif

    /* Test vn_combine_list for MAXPLUS_TRACK against full_bank end-cell score in interior. */
    {
        vn_combine_spec s_mp = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0, 1, 1, 1, 20, 0 /* impl */};
        vn_select_spec sel0 = {VN_SEL_FIXED, 0.0f, 0, 4 * N, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
        vn_survivors o_all;
        memset(&o_all, 0, sizeof o_all);
        CHECK(vn_combine_full_bank(&s_mp, &sp, &bank, &sel0, a, &o_all, NULL) == VN_OK);
        /* Pick an interior cell k = 80 (far from [0, Nf) boundaries so cone stays inside [0, Nf)). */
        vn_templates t_mp;
        CHECK(vn_templates_alloc(a, 1, &t_mp) == VN_OK);
        t_mp.n = 1;
        t_mp.lam[0][0] = 80.0 * df;
        t_mp.lam[1][0] = 0.0;
        t_mp.lam[2][0] = 0.0;
        float st_list = 0.0f;
        CHECK(vn_combine_list(&s_mp, &sp, &t_mp, &st_list, NULL) == VN_OK);
        int found = 0;
        for (int64_t i = 0; i < o_all.t.n; i++) {
            if (o_all.t.c[0][i] == 80 && o_all.t.c[1][i] == 0) {
                CHECK(fabsf(st_list - o_all.stat[i]) <= 1.0e-4f);
                found = 1;
                break;
            }
        }
        CHECK(found == 1);
    }

    vn_arena_destroy(a);
}

/* ============================================================================
 * 4c. MAXPLUS_TRACK tiled, multi-slab, binary-lifting, gaps & 1-vs-4t bit-exactness
 * ============================================================================ */
static void test_maxplus_tiled_and_multislab(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(0, &a) == VN_OK);

    const int32_t Nf = 5000;
    const int32_t n_bins = Nf + 64;
    const int32_t pad = 16;
    const double T_seg = 1000.0;
    const double df = 1.0 / T_seg;

    struct {
        int32_t N;
        int32_t dm;
        int32_t dp;
        int32_t J;
        int32_t Jc;
        float thr;
        int with_gaps;
    } cases[] = {
        {1,   1, 1, 0, 0,  6.0f,  0},
        {2,   1, 1, 0, 0, 12.0f,  0},
        {15,  1, 1, 0, 0, 85.0f,  0}, /* high-survivor single-slab */
        {15,  1, 1, 0, 0, 45.0f,  0}, /* ~95% survivor LUT compress-store */
        {15,  1, 1, 0, 0, 140.0f, 0}, /* low-survivor single-slab */
        {300, 1, 1, 0, 0, 2200.0f,0}, /* multi-slab (3 slabs) */
        {24,  2, 1, 0, 0, 175.0f, 0}, /* asymmetric small window */
        {24,  5, 5, 0, 0, 220.0f, 0}, /* binary-lifting + multi-slab */
        {16,  1, 1, 1, 8, 125.0f, 0}, /* J=1 glitch single-slab */
        {16,  1, 1, 1, 8,  65.0f, 0}, /* J=1 glitch high-survivor */
        {150, 1, 1, 1,16,1350.0f, 0}, /* J=1 glitch multi-slab */
        {20,  1, 2, 1,12, 180.0f, 0}, /* J=1 glitch asymmetric */
        {16,  1, 1, 1, 8, 110.0f, 1}, /* J=1 glitch with inactive segments */
        {16,  1, 1, 0, 0, 75.0f,  1}, /* inactive segments at g=0, mid, N-1 */
    };

    for (size_t ci = 0; ci < sizeof(cases) / sizeof(cases[0]); ci++) {
        size_t mark = vn_arena_mark(a);
        const int32_t N = cases[ci].N;
        vn_segspectra sp = make_power_spectra(a, N, 1, n_bins, pad, 1, T_seg, 0.0, 0.0, 0, 7000u + (uint64_t)ci);
        if (cases[ci].with_gaps) {
            sp.seg_active[0] = 0;
            sp.seg_active[N / 2] = 0;
            sp.seg_active[N - 1] = 0;
        }
        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_FFTGRID;
        bank.ndim = 1;
        bank.origin[0] = 16.0 * df;
        bank.gen[0][0] = df;
        bank.lo[0] = 0;
        bank.hi[0] = Nf;

        vn_select_spec sel = {VN_SEL_FIXED, cases[ci].thr, 0, 4 * N, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
        vn_combine_spec s_def = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0,
                                 cases[ci].dm, cases[ci].dp, cases[ci].J, cases[ci].Jc, 0 /* impl */};
        vn_combine_spec s_ref = s_def;
        s_ref.impl = 1; /* legacy untiled ref */

        vn_survivors o_def, o_ref;
        vn_counters c_def, c_ref;
        memset(&o_def, 0, sizeof o_def);
        memset(&o_ref, 0, sizeof o_ref);
        memset(&c_def, 0, sizeof c_def);
        memset(&c_ref, 0, sizeof c_ref);

        CHECK(vn_combine_full_bank(&s_def, &sp, &bank, &sel, a, &o_def, &c_def) == VN_OK);
        CHECK(vn_combine_full_bank(&s_ref, &sp, &bank, &sel, a, &o_ref, &c_ref) == VN_OK);
        check_survivors_equal(&o_def, &o_ref, 0.0f);
        CHECK(c_def.u[VN_U_TEMPLATE] == (uint64_t)Nf);
        CHECK(c_def.u[VN_U_TEMPLATE] == c_ref.u[VN_U_TEMPLATE]);
        CHECK(c_def.u[VN_U_MAXPLUS_CELL] == c_ref.u[VN_U_MAXPLUS_CELL]);

        /* Check against NAIVE on smaller N cases. */
        if (N <= 24) {
            vn_combine_spec s_nv = s_def;
            s_nv.variant = VN_VAR_MAXPLUS_NAIVE;
            vn_survivors o_nv;
            memset(&o_nv, 0, sizeof o_nv);
            CHECK(vn_combine_full_bank(&s_nv, &sp, &bank, &sel, a, &o_nv, NULL) == VN_OK);
            check_survivors_equal(&o_def, &o_nv, 0.0f);
        }

#ifdef _OPENMP
        /* 1 vs 4 threads bit-identical on tiled/multi-slab single-baseline path. */
        if (ci == 2 || ci == 4 || ci == 6) {
            vn_survivors o1, o4;
            memset(&o1, 0, sizeof o1);
            memset(&o4, 0, sizeof o4);
            omp_set_num_threads(1);
            CHECK(vn_combine_full_bank(&s_def, &sp, &bank, &sel, a, &o1, NULL) == VN_OK);
            omp_set_num_threads(4);
            CHECK(vn_combine_full_bank(&s_def, &sp, &bank, &sel, a, &o4, NULL) == VN_OK);
            check_survivors_equal(&o1, &o4, 0.0f);
        }
#endif
        vn_arena_release(a, mark);
    }

    /* Large Nf >= 20000 test: exercises F3 3-step wavefront fusion (W3 >= 4096),
     * multi-chunk mp_ks_tls_pool, and non-temporal streaming stores (total_surv >= 8192)
     * across both single-threaded and 4-thread OpenMP (unaligned per-thread chunk boundaries). */
    {
        size_t mark = vn_arena_mark(a);
        const int32_t Nf_big = 20003;
        const int32_t n_bins_big = Nf_big + 64;
        const int32_t big_Ns[3] = {15, 16, 40};
        const float big_thrs[3] = {55.0f, 60.0f, 160.0f};
        for (int bi = 0; bi < 3; bi++) {
            const int32_t N = big_Ns[bi];
            vn_segspectra sp = make_power_spectra(a, N, 1, n_bins_big, pad, 1, T_seg, 0.0, 0.0, 0,
                                                  7900u + (uint64_t)bi);
            vn_bank_tile bank;
            memset(&bank, 0, sizeof bank);
            bank.kind = VN_BANK_FFTGRID;
            bank.ndim = 1;
            bank.origin[0] = 16.0 * df;
            bank.gen[0][0] = df;
            bank.lo[0] = 0;
            bank.hi[0] = Nf_big;

            vn_select_spec sel = {VN_SEL_FIXED, big_thrs[bi], 0, 4 * N, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
            vn_combine_spec s_def = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0,
                                     1, 1, 0, 0, 0};
            vn_combine_spec s_ref = s_def;
            s_ref.impl = 1;

            vn_survivors o_def, o_ref;
            memset(&o_def, 0, sizeof o_def);
            memset(&o_ref, 0, sizeof o_ref);
            CHECK(vn_combine_full_bank(&s_def, &sp, &bank, &sel, a, &o_def, NULL) == VN_OK);
            CHECK(vn_combine_full_bank(&s_ref, &sp, &bank, &sel, a, &o_ref, NULL) == VN_OK);
            CHECK(o_def.t.n >= 8192);
            check_survivors_equal(&o_def, &o_ref, 0.0f);
            for (int64_t i = 0; i < o_def.t.n; i++) {
                CHECK(fabs(o_def.t.lam[0][i] - o_ref.t.lam[0][i]) <= 1e-14 * (1.0 + fabs(o_ref.t.lam[0][i])));
                CHECK(o_def.t.lam[1][i] == o_ref.t.lam[1][i]);
                CHECK(o_def.t.lam[2][i] == o_ref.t.lam[2][i]);
                CHECK(o_def.t.parent[i] == o_ref.t.parent[i]);
                CHECK(o_def.t.shift_id[i] == o_ref.t.shift_id[i]);
                CHECK(o_def.flags[i] == o_ref.flags[i]);
                CHECK(o_def.cluster[i] == o_ref.cluster[i]);
            }

#ifdef _OPENMP
            vn_survivors o1, o4;
            memset(&o1, 0, sizeof o1);
            memset(&o4, 0, sizeof o4);
            omp_set_num_threads(1);
            CHECK(vn_combine_full_bank(&s_def, &sp, &bank, &sel, a, &o1, NULL) == VN_OK);
            omp_set_num_threads(4);
            CHECK(vn_combine_full_bank(&s_def, &sp, &bank, &sel, a, &o4, NULL) == VN_OK);
            check_survivors_equal(&o1, &o4, 0.0f);
#endif
            vn_arena_release(a, mark);
        }
    }

    vn_arena_destroy(a);
}

/* ============================================================================
 * 4b. Reference tests: COH-HMM (G=4 over COH_SEGCOMB blocks) & VIT_S0
 * ============================================================================ */
static void test_maxplus_cohhmm_g4(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);

    /* (a) Exact identity: MAXPLUS_TRACK(COMPLEX, N=8, G=4, delta=(0,0), J=0) == COH_SEGCOMB(AUTO, N=8, G=4)
     *     tested on both P=2 (AVX2/scalar sincos) and P=1 (D4 matched Dirichlet). */
    const int32_t Ps[2] = {2, 1};
    for (int ip = 0; ip < 2; ip++) {
        int32_t P = Ps[ip];
        int32_t N = 8, G = 4, M = N * G;
        double T_seg = 3600.0;
        double df_blk = 1.0 / ((double)P * (double)G * T_seg);
        vn_segspectra sp = make_complex_spectra(a, M, 1, 32, 8, P, T_seg, 0.0, 0.0, 910 + (uint64_t)ip);

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_FFTGRID;
        bank.ndim = 2;
        bank.origin[0] = 6.0 / ((double)P * T_seg);
        bank.gen[0][0] = df_blk;
        bank.gen[1][1] = -2.0e-10;
        bank.lo[0] = 0; bank.hi[0] = 48;
        bank.lo[1] = 0; bank.hi[1] = 2;

        vn_select_spec sel0 = {VN_SEL_FIXED, 0.0f, 0, 4 * N, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
        vn_combine_spec s_coh = {VN_COMB_COH_SEGCOMB, VN_VAR_AUTO, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
        vn_combine_spec s_mp0 = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
        vn_survivors o_coh, o_mp0;
        memset(&o_coh, 0, sizeof o_coh);
        memset(&o_mp0, 0, sizeof o_mp0);
        vn_counters cnt_mp;
        vn_counters_zero(&cnt_mp);
        CHECK(vn_combine_full_bank(&s_coh, &sp, &bank, &sel0, a, &o_coh, NULL) == VN_OK);
        CHECK(vn_combine_full_bank(&s_mp0, &sp, &bank, &sel0, a, &o_mp0, &cnt_mp) == VN_OK);
        CHECK(o_coh.t.n == o_mp0.t.n && o_coh.t.n == 96);
        for (int64_t i = 0; i < o_coh.t.n; i++) {
            float ref = o_coh.stat[i];
            float got = o_mp0.stat[i];
            CHECK(fabsf(got - ref) <= 1.0e-3f * (1.0f + fabsf(ref)));
        }
        CHECK(cnt_mp.u[VN_U_TEMPLATE] == 96u);
        CHECK(cnt_mp.u[VN_U_MAXPLUS_CELL] == 96u * (uint64_t)(N - 1));
        CHECK(cnt_mp.u[VN_U_CHILD_TERM] == 96u * (uint64_t)M);
        CHECK(cnt_mp.u[VN_U_SEGCOMB_FLOP] == 96u * (52u * (uint64_t)M + 300u));

        /* (b) COH-HMM G=4 vanherk vs naive bit-identity (J=0 and J=1) + list match. */
        vn_combine_spec s_vh = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 3, 2, 1, 10, 0 /* impl */};
        vn_combine_spec s_nv = {VN_COMB_MAXPLUS_TRACK, VN_VAR_MAXPLUS_NAIVE, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 3, 2, 1, 10, 0 /* impl */};
        vn_survivors o_vh, o_nv;
        memset(&o_vh, 0, sizeof o_vh);
        memset(&o_nv, 0, sizeof o_nv);
        CHECK(vn_combine_full_bank(&s_vh, &sp, &bank, &sel0, a, &o_vh, NULL) == VN_OK);
        CHECK(vn_combine_full_bank(&s_nv, &sp, &bank, &sel0, a, &o_nv, NULL) == VN_OK);
        check_survivors_equal(&o_vh, &o_nv, 0.0f);

        /* AVX2 vs scalar agreement on COH-HMM G=4. */
        vn_combine_spec s_sc = s_vh;
        s_sc.backend = VN_BACKEND_SCALAR;
        vn_survivors o_sc;
        memset(&o_sc, 0, sizeof o_sc);
        CHECK(vn_combine_full_bank(&s_sc, &sp, &bank, &sel0, a, &o_sc, NULL) == VN_OK);
        check_survivors_equal(&o_vh, &o_sc, 1.0e-4f);

#ifdef _OPENMP
        vn_survivors o_t1, o_t4;
        memset(&o_t1, 0, sizeof o_t1);
        memset(&o_t4, 0, sizeof o_t4);
        omp_set_num_threads(1);
        CHECK(vn_combine_full_bank(&s_vh, &sp, &bank, &sel0, a, &o_t1, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_full_bank(&s_vh, &sp, &bank, &sel0, a, &o_t4, NULL) == VN_OK);
        check_survivors_equal(&o_t1, &o_t4, 0.0f);
#endif
    }

    /* (c) Fast spin-wandering regime (4e-4 Hz per 6 h):
     *     M = 64 1-h complex segments (T_seg = 3600 s, P = 2), G = 4 (4-h coherent blocks, N = 16).
     *     Frequency jumps +/-3.8e-4 Hz every 6 h; rigid COH_SEGCOMB loses power while COH-HMM G=4 recovers the track. */
    {
        const int32_t N = 16, G = 4, M = N * G, P = 2;
        const double T_seg = 3600.0;
        const double df_seg = 1.0 / ((double)P * T_seg);
        const double df_blk = df_seg / (double)G;
        const int32_t n_bins = 64;
        const int32_t Nf = n_bins * G; /* 256 coherent 4-h cells */
        vn_segspectra sp = make_complex_spectra(a, M, 1, n_bins, 16, P, T_seg, 0.0, 0.0, 9901);

        /* Piecewise-constant frequency trajectory jumping +/-11 coherent cells (+/-3.82e-4 Hz) every 6 h. */
        const int32_t jumps[12] = {0, +11, -10, +11, -11, +10, -11, +11, -10, +11, -10, +9};
        double f_seg[64];
        double phi_seg[64];
        int32_t true_k_blk[16];
        int32_t cur_k = 128;
        double phi_edge = 0.0;
        for (int32_t s = 0; s < M; s++) {
            if (s > 0 && (s % 6) == 0) cur_k += jumps[s / 6];
            f_seg[s] = (double)cur_k * df_blk;
            /* Phase-continuous midpoint phase: integrate piecewise constant f_seg(t). */
            phi_seg[s] = phi_edge + f_seg[s] * (0.5 * T_seg);
            phi_edge += f_seg[s] * T_seg;
        }
        for (int32_t g = 0; g < N; g++) {
            double f_avg = 0.0;
            for (int32_t j = 0; j < G; j++) f_avg += f_seg[g * G + j];
            true_k_blk[g] = (int32_t)floor((f_avg / (double)G) / df_blk + 0.5);
        }

        /* Add exact coherent midpoint-referenced segment signal to Fa across nearby bins. */
        const double amp = 2.2;
        const int64_t row_len = (int64_t)sp.n_bins + 2 * (int64_t)sp.pad_bins;
        for (int32_t s = 0; s < M; s++) {
            double As = sp.abc[3 * s + 0];
            double ph = phi_seg[s] - floor(phi_seg[s] + 0.5);
            double sig_r = amp * sqrt(As) * cos(2.0 * M_PI * ph);
            double sig_i = amp * sqrt(As) * sin(2.0 * M_PI * ph);
            for (int64_t b = 0; b < row_len; b++) {
                double f_bin = (double)(b - sp.pad_bins) * df_seg;
                double x = (f_bin - f_seg[s]) * T_seg;
                if (fabs(x) > 6.0) continue;
                double w = (fabs(x) < 1.0e-12) ? 1.0 : (sin(M_PI * x) / (M_PI * x));
                float *p = sp.data + ((size_t)s * (size_t)sp.stride + (size_t)b) * 4u;
                p[0] += (float)(sig_r * w);
                p[1] += (float)(sig_i * w);
            }
        }

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_FFTGRID;
        bank.ndim = 1;
        bank.gen[0][0] = df_blk;
        bank.lo[0] = 0; bank.hi[0] = Nf;

        vn_select_spec sel0 = {VN_SEL_FIXED, 0.0f, 0, 4 * N, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
        vn_combine_spec s_rigid = {VN_COMB_COH_SEGCOMB, VN_VAR_AUTO, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
        vn_combine_spec s_hmm   = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 12, 12, 0, 0, 0 /* impl */};

        vn_survivors o_rigid, o_hmm;
        memset(&o_rigid, 0, sizeof o_rigid);
        memset(&o_hmm, 0, sizeof o_hmm);
        CHECK(vn_combine_full_bank(&s_rigid, &sp, &bank, &sel0, a, &o_rigid, NULL) == VN_OK);
        CHECK(vn_combine_full_bank(&s_hmm, &sp, &bank, &sel0, a, &o_hmm, NULL) == VN_OK);

        float max_rigid = 0.0f, max_hmm = 0.0f;
        int64_t best_i = 0;
        for (int64_t i = 0; i < o_rigid.t.n; i++) {
            if (o_rigid.stat[i] > max_rigid) max_rigid = o_rigid.stat[i];
        }
        for (int64_t i = 0; i < o_hmm.t.n; i++) {
            if (o_hmm.stat[i] > max_hmm) { max_hmm = o_hmm.stat[i]; best_i = i; }
        }
        /* Fast 4e-4 Hz / 6 h wandering suppresses rigid COH_SEGCOMB while COH-HMM G=4 retains high SNR^2. */
        CHECK(max_hmm > 1.8f * max_rigid);
        CHECK(max_hmm > 300.0f);

        /* Traceback recovers the wandering track and its block-power sum matches stat. */
        int32_t path[16];
        CHECK(vn_maxplus_traceback(&s_hmm, &sp, &o_hmm, best_i, path, NULL) == VN_OK);
        CHECK(path[N - 1] == o_hmm.aux[best_i]);
        int32_t err_sum = 0;
        for (int32_t g = 0; g < N; g++) {
            if (g > 0) CHECK(abs(path[g] - path[g - 1]) <= 12);
            err_sum += abs(path[g] - true_k_blk[g]);
        }
        CHECK(err_sum <= 2 * N);

        /* Also verify vn_combine_list matches vn_combine_full_bank at an interior cell on COH-HMM G=4. */
        vn_templates t_one;
        CHECK(vn_templates_alloc(a, 1, &t_one) == VN_OK);
        t_one.n = 1;
        t_one.lam[0][0] = o_hmm.t.lam[0][best_i];
        t_one.lam[1][0] = 0.0;
        t_one.lam[2][0] = 0.0;
        float st_list = 0.0f;
        /* With N=16, delta=(12,12), cone width <= 180; check valid evaluation and close match. */
        vn_combine_spec s_hmm_narrow = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 4, 4, 0, 0, 0 /* impl */};
        vn_survivors o_nar;
        memset(&o_nar, 0, sizeof o_nar);
        CHECK(vn_combine_full_bank(&s_hmm_narrow, &sp, &bank, &sel0, a, &o_nar, NULL) == VN_OK);
        t_one.lam[0][0] = 128.0 * df_blk;
        CHECK(vn_combine_list(&s_hmm_narrow, &sp, &t_one, &st_list, NULL) == VN_OK);
        CHECK(fabsf(st_list - o_nar.stat[128]) <= 1.0e-3f);
    }

    vn_arena_destroy(a);
}

static void test_maxplus_vit_s0(void) {
    /* VIT_S0 reference: 1-h half-bin power spectra (P=2, T_seg=3600 s),
     * asymmetric transition set dj in {-2, -1, 0, +1} => delta_minus = 2, delta_plus = 1, J = 0. */
    vn_arena *a = NULL;
    CHECK(vn_arena_create(16u << 20, &a) == VN_OK);

    const int32_t M = 64, Nf = 192, pad = 16, P = 2;
    const double T_seg = 3600.0;
    const double df = 1.0 / ((double)P * T_seg);
    vn_segspectra sp = make_power_spectra(a, M, 1, Nf, pad, P, T_seg, 0.0, 0.0, 0, 9955);

    /* Inject a strong spindown + wandering trajectory with steps in {-2, -1, 0, +1}. */
    int32_t inj[64];
    int32_t cur = 150;
    for (int32_t s = 0; s < M; s++) {
        if (s > 0) {
            int32_t step = (s % 5 == 0) ? -2 : ((s % 3 == 0) ? -1 : ((s % 7 == 0) ? +1 : 0));
            cur += step;
        }
        inj[s] = cur;
        sp.data[(size_t)s * (size_t)sp.stride + (size_t)(pad + cur)] += 30.0f;
    }

    /* Reference unpenalized cwi10n.c Stage-0 Viterbi DP: j_prev in {j+2, j+1, j, j-1}. */
    float dl[192], dn[192];
    for (int32_t j = 0; j < Nf; j++) dl[j] = sp.data[pad + j];
    for (int32_t s = 1; s < M; s++) {
        const float *Ss = sp.data + (size_t)s * (size_t)sp.stride + pad;
        for (int32_t j = 0; j < Nf; j++) {
            float best = dl[j];
            if (j + 1 < Nf && dl[j + 1] > best) best = dl[j + 1];
            if (j - 1 >= 0 && dl[j - 1] > best) best = dl[j - 1];
            if (j + 2 < Nf && dl[j + 2] > best) best = dl[j + 2];
            dn[j] = Ss[j] + best;
        }
        memcpy(dl, dn, sizeof dl);
    }

    vn_bank_tile bank;
    memset(&bank, 0, sizeof bank);
    bank.kind = VN_BANK_FFTGRID;
    bank.ndim = 1;
    bank.gen[0][0] = df;
    bank.lo[0] = 0; bank.hi[0] = Nf;

    vn_select_spec sel0 = {VN_SEL_FIXED, 0.0f, 0, 4 * M, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
    vn_combine_spec s_vit = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, M, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0 /* impl */};
    vn_survivors out;
    memset(&out, 0, sizeof out);
    CHECK(vn_combine_full_bank(&s_vit, &sp, &bank, &sel0, a, &out, NULL) == VN_OK);
    CHECK(out.t.n == Nf);

    int64_t best_i = 0;
    for (int32_t j = 0; j < Nf; j++) {
        CHECK(out.stat[j] == dl[j]); /* bit-identical to cwi10n.c Stage-0 DP */
        if (out.stat[j] > out.stat[best_i]) best_i = j;
    }

    int32_t path[64];
    CHECK(vn_maxplus_traceback(&s_vit, &sp, &out, best_i, path, NULL) == VN_OK);
    for (int32_t s = 0; s < M; s++) {
        CHECK(path[s] == inj[s]);
    }

    vn_arena_destroy(a);
}

/* ============================================================================
 * 5. ABI 3 vn_bank_column integration (A3*, RECT_FMEAN, multi-tile partition)
 * ============================================================================ */
static void test_abi3_bank_column(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);

    /* Non-rectangular age box split into two f-tiles (no duplicate or missing templates across tiles!). */
    vn_box box;
    memset(&box, 0, sizeof box);
    box.f[0] = 100.0;
    box.f[1] = 100.04;
    box.fd_rule = VN_FD_AGE;
    box.tau_s = 3.0e10;
    box.fdd_rule = VN_FDD_AGE;
    box.fdd_k_hi = 5.0;
    box.rect_at_fmax = 0;
    box.pad_r2 = 1;

    double fd_lo = -box.f[1] / box.tau_s;
    double fdd_hi = box.fdd_k_hi * box.f[1] / (box.tau_s * box.tau_s);

    vn_tile_geom whole, t0, t1;
    memset(&whole, 0, sizeof whole);
    whole.f[0] = box.f[0]; whole.f[1] = box.f[1];
    whole.fd[0] = fd_lo;   whole.fd[1] = 0.0;
    whole.fdd[0] = 0.0;    whole.fdd[1] = fdd_hi;
    whole.f_c = 0.5 * (box.f[0] + box.f[1]);
    whole.fd_c = 0.5 * fd_lo;
    whole.fdd_c = 0.5 * fdd_hi;

    t0 = whole; t0.id = 0; t0.f[1] = 100.02; t0.f_c = 100.01;
    t1 = whole; t1.id = 1; t1.f[0] = 100.02; t1.f_c = 100.03;

    /* (a) A3* lattice (c0_step = 2, integer f stride q0 = 2) with INCOH_DIRECT, COH_SEGCOMB, COH_DIRECT. */
    {
        vn_stage_spec stg;
        memset(&stg, 0, sizeof stg);
        stg.T = 1800.0;
        stg.N = 8;
        stg.L = stg.T * (double)stg.N;
        stg.bank.kind = VN_BANK_A3STAR;
        stg.bank.lattice = VN_BANK_A3STAR;
        stg.bank.metric = VN_METRIC_SEMI;
        stg.bank.mu = 0.25;
        stg.bank.shift = VN_SHIFT_UNIFORM_CELL;
        stg.bank.f_stride_q0 = 2;

        double df = 1.0 / (8.0 * stg.T);
        stg.bank.f_bin_hz = df; /* ABI 3 R1: geometry in the stage's bank spec */

        vn_rng_stream rng = vn_rng_stream_make(12345, 0, VN_RNG_TILE_BOX, VN_RNG_BANK_SHIFT, 0);
        vn_bank_tile bw, b0, b1;
        CHECK(vn_bank_realise(&stg, &box, &whole, &rng, &bw) == VN_OK);
        CHECK(vn_bank_realise(&stg, &box, &t0, &rng, &b0) == VN_OK);
        CHECK(vn_bank_realise(&stg, &box, &t1, &rng, &b1) == VN_OK);

        int64_t nw = 0, n0 = 0, n1 = 0;
        CHECK(vn_bank_count(&bw, &box, &whole, &nw) == VN_OK);
        CHECK(vn_bank_count(&b0, &box, &t0, &n0) == VN_OK);
        CHECK(vn_bank_count(&b1, &box, &t1, &n1) == VN_OK);
        CHECK(nw > 0 && n0 > 0 && n1 > 0 && n0 + n1 == nw);

        vn_segspectra sp_p = make_power_spectra(a, 8, 1, 512, 32, 8, stg.T, 0.0, 0.0, 0, 7701);
        vn_select_spec sel = {VN_SEL_FIXED, 0.0f, 0, 32, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};

        /* INCOH_DIRECT (BCC q0=2) on A3* tiles: evaluated template count == vn_bank_count exactly! */
        vn_combine_spec s_id = {VN_COMB_INCOH_DIRECT, VN_VAR_BCC, VN_BACKEND_AUTO, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
        vn_survivors o0, o1;
        memset(&o0, 0, sizeof o0);
        memset(&o1, 0, sizeof o1);
        vn_counters c0, c1;
        vn_counters_zero(&c0);
        vn_counters_zero(&c1);
        CHECK(vn_combine_full_bank_x(&s_id, &sp_p, &b0, &box, &t0, &sel, a, &o0, &c0) == VN_OK);
        CHECK(vn_combine_full_bank_x(&s_id, &sp_p, &b1, &box, &t1, &sel, a, &o1, &c1) == VN_OK);
        CHECK(c0.u[VN_U_TEMPLATE] == (uint64_t)n0);
        CHECK(c1.u[VN_U_TEMPLATE] == (uint64_t)n1);
        CHECK(o0.t.n == n0 && o1.t.n == n1);
        CHECK(o0.t.n + o1.t.n == nw);
        for (int64_t i = 0; i < o0.t.n; i++) {
            int32_t cc[4] = {o0.t.c[0][i], o0.t.c[1][i], o0.t.c[2][i], o0.t.c[3][i]};
            CHECK(vn_bank_contains(&b0, &box, &t0, cc, 1) == 1);
        }

        /* COH_SEGCOMB and COH_DIRECT on A3* tile 0: exact count == n0. */
        vn_segspectra sp_c = make_complex_spectra(a, 16, 1, 512, 32, 8, stg.T, 0.0, 0.0, 7702);
        vn_combine_spec s_cs = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
        vn_combine_spec s_cd = {VN_COMB_COH_DIRECT, VN_VAR_SPAN_FFT, VN_BACKEND_AUTO, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
        vn_survivors o_cs, o_cd;
        memset(&o_cs, 0, sizeof o_cs);
        memset(&o_cd, 0, sizeof o_cd);
        vn_counters c_cs, c_cd;
        vn_counters_zero(&c_cs);
        vn_counters_zero(&c_cd);
        CHECK(vn_combine_full_bank_x(&s_cs, &sp_c, &b0, &box, &t0, &sel, a, &o_cs, &c_cs) == VN_OK);
        CHECK(vn_combine_full_bank_x(&s_cd, &sp_p, &b0, &box, &t0, &sel, a, &o_cd, &c_cd) == VN_OK);
        CHECK(c_cs.u[VN_U_TEMPLATE] == (uint64_t)n0 && o_cs.t.n == n0);
        CHECK(c_cd.u[VN_U_TEMPLATE] == (uint64_t)n0 && o_cd.t.n == n0);
    }

    /* (b) RECT_FMEAN on non-rectangular age box with INCOH_TREE and MAXPLUS_TRACK across 2 tiles. */
    {
        vn_stage_spec stg;
        memset(&stg, 0, sizeof stg);
        stg.T = 1800.0;
        stg.N = 16;
        stg.L = stg.T * (double)stg.N;
        stg.bank.kind = VN_BANK_RECT_FMEAN;
        stg.bank.lattice = VN_BANK_RECT_FMEAN;
        stg.bank.shift = VN_SHIFT_NONE;

        double df = 1.0 / (2.0 * stg.T);
        stg.bank.f_bin_hz = df; /* ABI 3 R1: geometry in the stage's bank spec */
        stg.bank.step[0] = df;
        stg.bank.step[1] = df / (15.0 * stg.T);
        stg.bank.step[2] = 0.0;

        vn_rng_stream rng = vn_rng_stream_make(12345, 0, VN_RNG_TILE_BOX, VN_RNG_BANK_SHIFT, 0);
        vn_bank_tile bw, b0, b1;
        CHECK(vn_bank_realise(&stg, &box, &whole, &rng, &bw) == VN_OK);
        CHECK(vn_bank_realise(&stg, &box, &t0, &rng, &b0) == VN_OK);
        CHECK(vn_bank_realise(&stg, &box, &t1, &rng, &b1) == VN_OK);

        int64_t nw = 0, n0 = 0, n1 = 0;
        CHECK(vn_bank_count(&bw, &box, &whole, &nw) == VN_OK);
        CHECK(vn_bank_count(&b0, &box, &t0, &n0) == VN_OK);
        CHECK(vn_bank_count(&b1, &box, &t1, &n1) == VN_OK);
        CHECK(nw > 0 && n0 > 0 && n1 > 0 && n0 + n1 == nw);

        vn_segspectra sp_p = make_power_spectra(a, 16, 1, 256, 32, 2, stg.T, 0.0, 0.0, 0, 7703);
        vn_select_spec sel = {VN_SEL_FIXED, 0.0f, 0, 64, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};

        vn_combine_spec s_tr = {VN_COMB_INCOH_TREE, VN_VAR_MC_FDMT, VN_BACKEND_AUTO, 16, 1, 4, 1, 0, 64, 0, 0, 0, 0, 0 /* impl */};
        vn_combine_spec s_mp = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, 16, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0 /* impl */};
        vn_survivors tr0, tr1, mp0, mp1;
        memset(&tr0, 0, sizeof tr0); memset(&tr1, 0, sizeof tr1);
        memset(&mp0, 0, sizeof mp0); memset(&mp1, 0, sizeof mp1);
        vn_counters ct0, ct1, cm0, cm1;
        vn_counters_zero(&ct0); vn_counters_zero(&ct1);
        vn_counters_zero(&cm0); vn_counters_zero(&cm1);

        CHECK(vn_combine_full_bank_x(&s_tr, &sp_p, &b0, &box, &t0, &sel, a, &tr0, &ct0) == VN_OK);
        CHECK(vn_combine_full_bank_x(&s_tr, &sp_p, &b1, &box, &t1, &sel, a, &tr1, &ct1) == VN_OK);
        CHECK(ct0.u[VN_U_TEMPLATE] == (uint64_t)n0 && tr0.t.n == n0);
        CHECK(ct1.u[VN_U_TEMPLATE] == (uint64_t)n1 && tr1.t.n == n1);
        CHECK(ct0.u[VN_U_TEMPLATE] + ct1.u[VN_U_TEMPLATE] == (uint64_t)nw);

        CHECK(vn_combine_full_bank_x(&s_mp, &sp_p, &b0, &box, &t0, &sel, a, &mp0, &cm0) == VN_OK);
        CHECK(vn_combine_full_bank_x(&s_mp, &sp_p, &b1, &box, &t1, &sel, a, &mp1, &cm1) == VN_OK);
        CHECK(cm0.u[VN_U_TEMPLATE] == (uint64_t)n0 && mp0.t.n == n0);
        CHECK(cm1.u[VN_U_TEMPLATE] == (uint64_t)n1 && mp1.t.n == n1);
    }

    vn_arena_destroy(a);
}

/* ============================================================================
 * 5b. Lever 5: non-zero k0/subbin_u fast paths (rec Mode 0/1/2, d4, xfft) & COH_DIRECT N=8 OOB/gaps
 * ============================================================================ */
static void test_lever5_k0_and_3d_modes(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(32u << 20, &a) == VN_OK);

    const int32_t N = 4, G = 16, n_seg = N * G, n_col = 5, n_bins = 256, pad = 16, P = 4;
    const double T_seg = 1800.0;
    const double df = 1.0 / ((double)P * T_seg);
    const int64_t k0_const = 720000; /* ~100 Hz band */
    const double u_const = 0.25;

    vn_segspectra sp = make_complex_spectra(a, n_seg, n_col, n_bins, pad, P, T_seg, -1.0e-10, 5.0e-11, 9101);
    for (int32_t s = 0; s < n_seg; s++) { sp.k0[s] = k0_const; sp.subbin_u[s] = u_const; }

    const int64_t nt = 128;
    vn_templates tpl;
    CHECK(vn_templates_alloc(a, nt, &tpl) == VN_OK);
    tpl.n = nt;
    float *st0 = (float *)vn_arena_alloc(a, (size_t)nt * sizeof(float), VN_ALIGN);
    float *st1 = (float *)vn_arena_alloc(a, (size_t)nt * sizeof(float), VN_ALIGN);
    CHECK(st0 && st1);

    /* Test Mode 0, Mode 1 (4-seg Fast Path B), Mode 2 uniform col_fd (Fast Path C), and Mode 2 const col_fd. */
    for (int mode = 0; mode < 4; mode++) {
        if (mode == 3) {
            for (int32_t c = 0; c < n_col; c++) sp.col_fd[c] = 0.0;
        } else {
            for (int32_t c = 0; c < n_col; c++) sp.col_fd[c] = (double)(c - 2) * 5.0e-11;
        }
        uint64_t rng = 0x55AA1234ULL + (uint64_t)mode;
        for (int64_t i = 0; i < nt; i++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            double u1 = (double)((rng >> 32) & 0xFFFFu) / 65536.0;
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            double u2 = (double)((rng >> 32) & 0xFFFFu) / 65536.0 - 0.5;
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            double u3 = (double)((rng >> 32) & 0xFFFFu) / 65536.0 - 0.5;
            tpl.lam[0][i] = ((double)k0_const + 60.0 + 100.0 * u1) * df;
            tpl.lam[1][i] = (mode >= 1) ? (1.0e-10 * u2) : 0.0;
            tpl.lam[2][i] = (mode >= 2) ? (1.0e-18 * u3) : 0.0;
        }
        vn_combine_spec s_opt = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        vn_combine_spec s_ref = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 1};
        CHECK(vn_combine_list(&s_opt, &sp, &tpl, st0, NULL) == VN_OK);
        CHECK(vn_combine_list(&s_ref, &sp, &tpl, st1, NULL) == VN_OK);
        for (int64_t i = 0; i < nt; i++) {
            double denom = (fabs((double)st1[i]) > 1.0) ? fabs((double)st1[i]) : 1.0;
            CHECK(fabs((double)st0[i] - (double)st1[i]) / denom < 3.0e-5);
        }
    }

    /* Test d4 with P=1, non-zero k0 and u_const. */
    {
        vn_segspectra sp1 = make_complex_spectra(a, n_seg, 1, n_bins, pad, 1, T_seg, 0.0, 0.0, 9102);
        for (int32_t s = 0; s < n_seg; s++) { sp1.k0[s] = k0_const; sp1.subbin_u[s] = u_const; }
        const double df1 = 1.0 / T_seg;
        uint64_t rng = 0x77BB4321ULL;
        for (int64_t i = 0; i < nt; i++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            double u1 = (double)((rng >> 32) & 0xFFFFu) / 65536.0;
            tpl.lam[0][i] = ((double)k0_const + 30.0 + 180.0 * u1) * df1;
            tpl.lam[1][i] = 0.0;
            tpl.lam[2][i] = 0.0;
        }
        vn_combine_spec s_opt = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_D4, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        vn_combine_spec s_ref = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_D4, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 1};
        CHECK(vn_combine_list(&s_opt, &sp1, &tpl, st0, NULL) == VN_OK);
        CHECK(vn_combine_list(&s_ref, &sp1, &tpl, st1, NULL) == VN_OK);
        for (int64_t i = 0; i < nt; i++) {
            double denom = (fabs((double)st1[i]) > 1.0) ? fabs((double)st1[i]) : 1.0;
            CHECK(fabs((double)st0[i] - (double)st1[i]) / denom < 3.0e-5);
        }
        /* Dense same-bin d4 test: exercises o[0]==o[7] SoA broadcast in both a4 and ak leaves
         * across single-strip (G=15, cnt=4+4+4+3) and multi-strip (G=70, K_SEG=64). */
        const int32_t d4_Gs[2] = {15, 70};
        for (int gi = 0; gi < 2; gi++) {
            int32_t dG = d4_Gs[gi];
            int32_t dN = (gi == 0) ? 4 : 2;
            vn_segspectra sp_d = make_complex_spectra(a, dN * dG, 1, n_bins, pad, 1, T_seg, 0.0, 0.0, 9150u + (uint64_t)gi);
            for (int64_t i = 0; i < nt; i++) {
                tpl.lam[0][i] = (40.0 + (double)i / 16.0) * df1;
                tpl.lam[1][i] = 0.0;
                tpl.lam[2][i] = 0.0;
            }
            vn_combine_spec d_opt = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_D4, VN_BACKEND_AUTO, dN, dG, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec d_ref = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_D4, VN_BACKEND_AUTO, dN, dG, 0, 0, 0, 0, 0, 0, 0, 0, 1};
            CHECK(vn_combine_list(&d_opt, &sp_d, &tpl, st0, NULL) == VN_OK);
            CHECK(vn_combine_list(&d_ref, &sp_d, &tpl, st1, NULL) == VN_OK);
            for (int64_t i = 0; i < nt; i++) {
                double denom = (fabs((double)st1[i]) > 1.0) ? fabs((double)st1[i]) : 1.0;
                CHECK(fabs((double)st0[i] - (double)st1[i]) / denom < 3.0e-5);
            }
        }
        /* Multi-detector (n_det = 2, H1+L1) rec & d4 tests (sparse + dense, single- & multi-strip). */
        for (int m_var = 0; m_var < 2; m_var++) {
            const int32_t mP = (m_var == 0) ? 4 : 1;
            const vn_combiner_variant mv = (m_var == 0) ? VN_VAR_SEG_REC : VN_VAR_SEG_D4;
            const double dfm = 1.0 / ((double)mP * T_seg);
            const int32_t mGs[2] = {15, 70};
            for (int gi = 0; gi < 2; gi++) {
                int32_t mG = mGs[gi], mN = (gi == 0) ? 4 : 2;
                vn_segspectra sp2 = make_complex_spectra(a, mN * mG, 2, n_bins, pad, mP, T_seg, 0.0, 0.0,
                                                         9200u + (uint64_t)(m_var * 10 + gi));
                for (int64_t i = 0; i < nt; i++) {
                    tpl.lam[0][i] = (gi == 0) ? ((40.0 + (double)i / 16.0) * dfm)
                                              : ((35.0 + (double)((i * 37) % 160) + 0.37) * dfm);
                    tpl.lam[1][i] = 0.0;
                    tpl.lam[2][i] = 0.0;
                }
                vn_combine_spec m_opt = {VN_COMB_COH_SEGCOMB, mv, VN_BACKEND_AUTO, mN, mG, 0, 0, 0, 0, 0, 0, 0, 0, 0};
                vn_combine_spec m_ref = {VN_COMB_COH_SEGCOMB, mv, VN_BACKEND_AUTO, mN, mG, 0, 0, 0, 0, 0, 0, 0, 0, 1};
                CHECK(vn_combine_list(&m_opt, &sp2, &tpl, st0, NULL) == VN_OK);
                CHECK(vn_combine_list(&m_ref, &sp2, &tpl, st1, NULL) == VN_OK);
                for (int64_t i = 0; i < nt; i++) {
                    double denom = (fabs((double)st1[i]) > 1.0) ? fabs((double)st1[i]) : 1.0;
                    CHECK(fabs((double)st0[i] - (double)st1[i]) / denom < 3.0e-5);
                }
            }
        }
        /* Power-mode COH_DIRECT list AVX2 vs scalar ref (impl=1). */
        {
            vn_segspectra spp = make_power_spectra(a, 12, 1, n_bins, pad, 2, T_seg, 0.0, 0.0, 0, 9300u);
            const double dfp = 1.0 / (2.0 * T_seg);
            for (int64_t i = 0; i < nt; i++) {
                tpl.lam[0][i] = (30.0 + (double)((i * 29) % 180) + 0.23) * dfp;
                tpl.lam[1][i] = 0.0;
                tpl.lam[2][i] = 0.0;
            }
            vn_combine_spec p_opt = {VN_COMB_COH_DIRECT, VN_VAR_ZOOM, VN_BACKEND_AUTO, 12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec p_ref = {VN_COMB_COH_DIRECT, VN_VAR_ZOOM, VN_BACKEND_AUTO, 12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1};
            CHECK(vn_combine_list(&p_opt, &spp, &tpl, st0, NULL) == VN_OK);
            CHECK(vn_combine_list(&p_ref, &spp, &tpl, st1, NULL) == VN_OK);
            for (int64_t i = 0; i < nt; i++) {
                double denom = (fabs((double)st1[i]) > 1.0) ? fabs((double)st1[i]) : 1.0;
                CHECK(fabs((double)st0[i] - (double)st1[i]) / denom < 1.0e-5);
            }
        }
        /* Half-integer bin tie-break parity: AVX2 must match C17 scalar floor((f*inv_df - u) + 0.5)
         * with ZERO boundary-bin mismatches (no FMA contraction drift vs scalar or GPU). */
        {
            const double T_hi = 1800.0;
            const double df_hi = 1.0 / (4.0 * T_hi);
            vn_segspectra sp_hi = make_complex_spectra(a, 16, 1, n_bins, pad, 4, T_hi, 0.0, 0.0, 9400u);
            for (int64_t i = 0; i < nt; i++) {
                tpl.lam[0][i] = (30.5 + (double)i) * df_hi;
                tpl.lam[1][i] = 0.0;
                tpl.lam[2][i] = 0.0;
            }
            vn_combine_spec r_opt = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec r_ref = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 1};
            CHECK(vn_combine_list(&r_opt, &sp_hi, &tpl, st0, NULL) == VN_OK);
            CHECK(vn_combine_list(&r_ref, &sp_hi, &tpl, st1, NULL) == VN_OK);
            for (int64_t i = 0; i < nt; i++) {
                double denom = (fabs((double)st1[i]) > 1.0) ? fabs((double)st1[i]) : 1.0;
                CHECK(fabs((double)st0[i] - (double)st1[i]) / denom < 3.0e-5);
            }
        }
    }

    /* Test xfft on-grid with non-zero k0 and u_const. */
    {
        const double df_ch = 1.0 / ((double)G * T_seg);
        int64_t idx = 0;
        for (int b = 0; b < 8; b++) {
            double fb = ((double)k0_const + 40.0 + (double)(b * 16)) * df;
            for (int k = 0; k < 16; k++, idx++) {
                tpl.lam[0][idx] = fb + (double)(k - 8) * df_ch;
                tpl.lam[1][idx] = 0.0;
                tpl.lam[2][idx] = 0.0;
            }
        }
        vn_combine_spec s_opt = {VN_COMB_COH_SEGCOMB, VN_VAR_XFFT, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        vn_combine_spec s_ref = {VN_COMB_COH_SEGCOMB, VN_VAR_XFFT, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 1};
        CHECK(vn_combine_list(&s_opt, &sp, &tpl, st0, NULL) == VN_OK);
        CHECK(vn_combine_list(&s_ref, &sp, &tpl, st1, NULL) == VN_OK);
        for (int64_t i = 0; i < nt; i++) {
            double denom = (fabs((double)st1[i]) > 1.0) ? fabs((double)st1[i]) : 1.0;
            CHECK(fabs((double)st0[i] - (double)st1[i]) / denom < 3.0e-5);
        }
    }

    /* Test COH_DIRECT/zoom complex full-bank N=8 with inactive first/last segments + partial OOB edges. */
    {
        vn_segspectra spc = make_complex_spectra(a, 8, 1, 256, 8, 2, 1000.0, 0.0, 0.0, 9103);
        uint8_t act[8] = {0, 1, 1, 1, 0, 1, 1, 0};
        for (int32_t s = 0; s < 8; s++) spc.seg_active[s] = act[s];
        const double dfc = 1.0 / (2.0 * 1000.0);
        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_FFTGRID;
        bank.ndim = 2;
        bank.gen[0][0] = dfc;
        bank.origin[0] = -12.0 * dfc; /* intentionally starts OOB to test edge handling */
        bank.lo[0] = 0; bank.hi[0] = 280;
        bank.lo[1] = 0; bank.hi[1] = 1;
        vn_select_spec sel = {VN_SEL_FIXED, 10.0f, 0, 32, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
        vn_combine_spec s0 = {VN_COMB_COH_DIRECT, VN_VAR_ZOOM, VN_BACKEND_AUTO, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        vn_combine_spec s1 = {VN_COMB_COH_DIRECT, VN_VAR_ZOOM, VN_BACKEND_AUTO, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1};
        vn_survivors o0, o1;
        memset(&o0, 0, sizeof o0); memset(&o1, 0, sizeof o1);
        CHECK(vn_combine_full_bank(&s0, &spc, &bank, &sel, a, &o0, NULL) == VN_OK);
        CHECK(vn_combine_full_bank(&s1, &spc, &bank, &sel, a, &o1, NULL) == VN_OK);
        check_survivors_equal(&o0, &o1, 1.0e-4f);

        /* COH_DIRECT/zoom list N=8 AVX2 vs scalar impl=1. */
        vn_templates td;
        CHECK(vn_templates_alloc(a, 64, &td) == VN_OK);
        td.n = 64;
        for (int64_t i = 0; i < 64; i++) {
            td.lam[0][i] = (double)(i * 4 - 8) * dfc;
            td.lam[1][i] = 0.0;
            td.lam[2][i] = 0.0;
        }
        CHECK(vn_combine_list(&s0, &spc, &td, st0, NULL) == VN_OK);
        CHECK(vn_combine_list(&s1, &spc, &td, st1, NULL) == VN_OK);
        for (int64_t i = 0; i < 64; i++) {
            double denom = (fabs((double)st1[i]) > 1.0) ? fabs((double)st1[i]) : 1.0;
            CHECK(fabs((double)st0[i] - (double)st1[i]) / denom < 1.0e-5);
        }
    }

    /* Test COH_DIRECT/dft fp64 AVX2 octant sincos vs libm scalar impl=1 on Mode 2 3D. */
    {
        for (int32_t c = 0; c < n_col; c++) sp.col_fd[c] = (double)(c - 2) * 5.0e-11;
        uint64_t rng = 0x99CC5511ULL;
        for (int64_t i = 0; i < nt; i++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            double u1 = (double)((rng >> 32) & 0xFFFFu) / 65536.0;
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            double u2 = (double)((rng >> 32) & 0xFFFFu) / 65536.0 - 0.5;
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            double u3 = (double)((rng >> 32) & 0xFFFFu) / 65536.0 - 0.5;
            tpl.lam[0][i] = ((double)k0_const + 60.0 + 100.0 * u1) * df;
            tpl.lam[1][i] = 1.0e-10 * u2;
            tpl.lam[2][i] = 1.0e-18 * u3;
        }
        vn_combine_spec d0 = {VN_COMB_COH_DIRECT, VN_VAR_SPAN_DFT, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        vn_combine_spec d1 = {VN_COMB_COH_DIRECT, VN_VAR_SPAN_DFT, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 1};
        CHECK(vn_combine_list(&d0, &sp, &tpl, st0, NULL) == VN_OK);
        CHECK(vn_combine_list(&d1, &sp, &tpl, st1, NULL) == VN_OK);
        for (int64_t i = 0; i < nt; i++) {
            double denom = (fabs((double)st1[i]) > 1.0) ? fabs((double)st1[i]) : 1.0;
            CHECK(fabs((double)st0[i] - (double)st1[i]) / denom < 1.0e-6);
        }
    }

    /* Test COH_SEGCOMB/rec 1-bin (o0==o7), 2-bin (o0==o3 && o4==o7), any-split adjacent 2-bin (o7==o0+4),
     * and global bin-sort (n_chunks > 1, nt=4000 > SEGCOMB_BLK_TPL=3584) on G=15 (8+7) vs impl=1. */
    {
        for (int64_t i = 0; i < nt; i++) {
            int64_t bin_g = (i < 64) ? (40 + (i / 16) * 5) : (80 + (i / 5));
            tpl.lam[0][i] = ((double)k0_const + (double)bin_g + (double)(i % 5) * 0.01) * df;
            tpl.lam[1][i] = 0.0;
            tpl.lam[2][i] = 0.0;
        }
        vn_combine_spec r0 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        vn_combine_spec r1 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 1};
        CHECK(vn_combine_list(&r0, &sp, &tpl, st0, NULL) == VN_OK);
        CHECK(vn_combine_list(&r1, &sp, &tpl, st1, NULL) == VN_OK);
        for (int64_t i = 0; i < nt; i++) {
            double denom = (fabs((double)st1[i]) > 1.0) ? fabs((double)st1[i]) : 1.0;
            CHECK(fabs((double)st0[i] - (double)st1[i]) / denom < 3.0e-5);
        }

        /* Global bin-sort + any-split 2-bin + G=15 (cnt=8 + cnt=7) on 4000 unsorted templates. */
        const int64_t ntg = 4000;
        vn_segspectra sp15 = make_complex_spectra(a, 15, 1, 256, 16, 4, 1000.0, 0.0, 0.0, 9155);
        const double df15 = 1.0 / (4.0 * 1000.0);
        vn_templates tg;
        CHECK(vn_templates_alloc(a, ntg, &tg) == VN_OK);
        tg.n = ntg;
        uint64_t rngg = 0x5151CAFE1234ULL;
        for (int64_t i = 0; i < ntg; i++) {
            rngg = rngg * 6364136223846793005ULL + 1442695040888963407ULL;
            double u1 = (double)((rngg >> 32) & 0xFFFFu) / 65536.0;
            tg.lam[0][i] = (32.0 + 180.0 * u1) * df15;
            tg.lam[1][i] = 0.0;
            tg.lam[2][i] = 0.0;
        }
        float *sg0 = (float *)vn_arena_alloc(a, (size_t)ntg * sizeof(float), VN_ALIGN);
        float *sg1 = (float *)vn_arena_alloc(a, (size_t)ntg * sizeof(float), VN_ALIGN);
        CHECK(sg0 && sg1);
        vn_combine_spec g0 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, 1, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        vn_combine_spec g1 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, 1, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1};
        CHECK(vn_combine_list(&g0, &sp15, &tg, sg0, NULL) == VN_OK);
        CHECK(vn_combine_list(&g1, &sp15, &tg, sg1, NULL) == VN_OK);
        for (int64_t i = 0; i < ntg; i++) {
            double denom = (fabs((double)sg1[i]) > 1.0) ? fabs((double)sg1[i]) : 1.0;
            CHECK(fabs((double)sg0[i] - (double)sg1[i]) / denom < 3.0e-5);
        }
        /* Also exercise xfft fast off-grid early-exit path on 4000 templates. */
        vn_combine_spec x0 = {VN_COMB_COH_SEGCOMB, VN_VAR_XFFT, VN_BACKEND_AUTO, 1, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        vn_combine_spec x1 = {VN_COMB_COH_SEGCOMB, VN_VAR_XFFT, VN_BACKEND_AUTO, 1, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1};
        CHECK(vn_combine_list(&x0, &sp15, &tg, sg0, NULL) == VN_OK);
        CHECK(vn_combine_list(&x1, &sp15, &tg, sg1, NULL) == VN_OK);
        for (int64_t i = 0; i < ntg; i++) {
            double denom = (fabs((double)sg1[i]) > 1.0) ? fabs((double)sg1[i]) : 1.0;
            CHECK(fabs((double)sg0[i] - (double)sg1[i]) / denom < 3.0e-5);
        }

        /* Test Mode 1 & Mode 2 3D Fast Paths B/C with per-segment varying k0[s] (real 3D tile drift). */
        vn_segspectra sp_vk = make_complex_spectra(a, 16, 5, 256, 16, 4, 1000.0, 0.0, 0.0, 9166);
        for (int32_t c = 0; c < 5; c++) sp_vk.col_fd[c] = (double)(c - 2) * 2.0e-10;
        for (int32_t s = 0; s < 16; s++) sp_vk.k0[s] = k0_const + (int64_t)(s - 8) * 2;
        const double df_vk = 1.0 / (4.0 * 1000.0);
        for (int mode_v = 1; mode_v <= 2; mode_v++) {
            for (int64_t i = 0; i < nt; i++) {
                tpl.lam[0][i] = ((double)k0_const + 100.0 + (double)(i % 40) * 1.1) * df_vk;
                tpl.lam[1][i] = (double)((i % 7) - 3) * 1.5e-10;
                tpl.lam[2][i] = (mode_v == 2) ? ((double)((i % 5) - 2) * 1.0e-17) : 0.0;
            }
            vn_combine_spec mv0 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, 1, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec mv1 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, 1, 16, 0, 0, 0, 0, 0, 0, 0, 0, 1};
            CHECK(vn_combine_list(&mv0, &sp_vk, &tpl, st0, NULL) == VN_OK);
            CHECK(vn_combine_list(&mv1, &sp_vk, &tpl, st1, NULL) == VN_OK);
            for (int64_t i = 0; i < nt; i++) {
                double denom = (fabs((double)st1[i]) > 1.0) ? fabs((double)st1[i]) : 1.0;
                CHECK(fabs((double)st0[i] - (double)st1[i]) / denom < 5.0e-5);
            }
        }
    }

    /* Test MAXPLUS_TRACK J=1 multi-baseline (n_base=4) single- and multi-slab bit-exactness vs impl=1. */
    {
        for (int32_t N_j = 16; N_j <= 144; N_j += 128) {
            vn_segspectra spp = make_power_spectra(a, N_j, 1, 256, 16, 2, 1000.0, 0.0, 0.0, 0, 9200 + (uint64_t)N_j);
            const double dfp = 1.0 / (2.0 * 1000.0);
            vn_bank_tile bank;
            memset(&bank, 0, sizeof bank);
            bank.kind = VN_BANK_FFTGRID;
            bank.ndim = 2;
            bank.gen[0][0] = dfp;
            bank.gen[1][1] = 1.0e-12;
            bank.lo[0] = 0; bank.hi[0] = 256;
            bank.lo[1] = 0; bank.hi[1] = 4;
            vn_select_spec sel = {VN_SEL_FIXED, (N_j == 16) ? 110.0f : 1200.0f, 0, 4 * N_j, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
            vn_combine_spec m0 = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, N_j, 1, 0, 0, 0, 0, 1, 1, 1, 8, 0};
            vn_combine_spec m1 = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, N_j, 1, 0, 0, 0, 0, 1, 1, 1, 8, 1};
            vn_survivors o0, o1;
            memset(&o0, 0, sizeof o0); memset(&o1, 0, sizeof o1);
            CHECK(vn_combine_full_bank(&m0, &spp, &bank, &sel, a, &o0, NULL) == VN_OK);
            CHECK(vn_combine_full_bank(&m1, &spp, &bank, &sel, a, &o1, NULL) == VN_OK);
            check_survivors_equal(&o0, &o1, 0.0f);
        }
    }

    /* Test MAXPLUS_TRACK J=0 a=b=1 F2 2-step vertical wavefront fusion (K=16384, edge+interior tiles):
     * even N=15 (all active + inactive gap), odd N=16, and multi-slab N=140 vs impl=1 (bit-exact 0.0f). */
    {
        vn_arena *af = NULL;
        CHECK(vn_arena_create(128u << 20, &af) == VN_OK);
        const int32_t Ns[4] = {15, 15, 16, 140};
        const float thrs[4] = {75.0f, 65.0f, 80.0f, 820.0f};
        for (int ci = 0; ci < 4; ci++) {
            int32_t N_f = Ns[ci];
            int32_t nb_f = (N_f == 140) ? 17000 : 20000;
            size_t mk = vn_arena_mark(af);
            vn_segspectra spp = make_power_spectra(af, N_f, 1, nb_f, 16, 1, 100.0, 0.0, 0.0, 0, 9300 + (uint64_t)ci);
            if (ci == 1) spp.seg_active[7] = 0;
            vn_bank_tile bank;
            memset(&bank, 0, sizeof bank);
            bank.kind = VN_BANK_FFTGRID;
            bank.ndim = 2;
            bank.gen[0][0] = 0.01;
            bank.lo[0] = 0; bank.hi[0] = nb_f;
            bank.lo[1] = 0; bank.hi[1] = 1;
            vn_select_spec sel = {VN_SEL_FIXED, thrs[ci], 0, 4 * N_f, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
            vn_combine_spec m0 = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, N_f, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0};
            vn_combine_spec m1 = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, N_f, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1};
            vn_survivors o0, o1;
            memset(&o0, 0, sizeof o0); memset(&o1, 0, sizeof o1);
            CHECK(vn_combine_full_bank(&m0, &spp, &bank, &sel, af, &o0, NULL) == VN_OK);
            CHECK(vn_combine_full_bank(&m1, &spp, &bank, &sel, af, &o1, NULL) == VN_OK);
            CHECK(o0.t.n > 0);
            check_survivors_equal(&o0, &o1, 0.0f);
            vn_arena_release(af, mk);
        }
        vn_arena_destroy(af);
    }

    /* Test Lever 8: multi-baseline J=0 F2 (n_base=4, N=15 & N=140, Nf=17000) vs impl=1 (bit-exact 0.0f)
     * and Mode 0 rec + d4 varying per-segment k0[s] (global bin-sort, cnt==8, cnt<8, inactive gap). */
    {
        vn_arena *af = NULL;
        CHECK(vn_arena_create(128u << 20, &af) == VN_OK);
        const int32_t Ns_mb[2] = {15, 140};
        const float thrs_mb[2] = {75.0f, 820.0f};
        for (int ci = 0; ci < 2; ci++) {
            int32_t N_f = Ns_mb[ci];
            int32_t nb_f = 17000;
            size_t mk = vn_arena_mark(af);
            vn_segspectra spp = make_power_spectra(af, N_f, 1, nb_f, 16, 1, 100.0, 0.0, 0.0, 0, 9400 + (uint64_t)ci);
            vn_bank_tile bank;
            memset(&bank, 0, sizeof bank);
            bank.kind = VN_BANK_FFTGRID;
            bank.ndim = 2;
            bank.gen[0][0] = 0.01;
            bank.gen[1][1] = 1.0e-12;
            bank.lo[0] = 0; bank.hi[0] = nb_f;
            bank.lo[1] = 0; bank.hi[1] = 4;
            vn_select_spec sel = {VN_SEL_FIXED, thrs_mb[ci], 0, 4 * N_f, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
            vn_combine_spec m0 = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, N_f, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0};
            vn_combine_spec m1 = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, N_f, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1};
            vn_survivors o0, o1;
            memset(&o0, 0, sizeof o0); memset(&o1, 0, sizeof o1);
            CHECK(vn_combine_full_bank(&m0, &spp, &bank, &sel, af, &o0, NULL) == VN_OK);
            CHECK(vn_combine_full_bank(&m1, &spp, &bank, &sel, af, &o1, NULL) == VN_OK);
            CHECK(o0.t.n > 0);
            check_survivors_equal(&o0, &o1, 0.0f);
            vn_arena_release(af, mk);
        }

        /* Mode 0 rec (multi-chunk global bin-sort + cnt==8 + cnt==7 + inactive gap) & d4 with varying k0[s]. */
        {
            const int32_t N_v = 2, G_v = 15, M_v = N_v * G_v, nb_v = 128, pad_v = 16;
            const double T_seg_v = 100.0;
            const double df_v = 1.0 / (4.0 * T_seg_v);
            vn_segspectra sp_v = make_complex_spectra(af, M_v, 1, nb_v, pad_v, 4, T_seg_v, 0.0, 0.0, 9450);
            int64_t *k0_var = (int64_t *)vn_arena_alloc(af, (size_t)M_v * sizeof(int64_t), VN_ALIGN);
            for (int32_t s = 0; s < M_v; s++) k0_var[s] = 100000 + (s % 9) - 4;
            sp_v.k0 = k0_var;
            const int64_t nt_v = 4096;
            vn_templates tpl_v;
            memset(&tpl_v, 0, sizeof tpl_v);
            tpl_v.n = nt_v; tpl_v.cap = nt_v;
            for (int d = 0; d < VN_NPHYS; d++) {
                tpl_v.lam[d] = (double *)vn_arena_alloc(af, (size_t)nt_v * sizeof(double), VN_ALIGN);
            }
            for (int64_t i = 0; i < nt_v; i++) {
                /* Unsorted frequencies well inside [20, nb_v-20] so global bin-sort + varying k0[s] fire. */
                double bin = 20.0 + (double)((i * 73 + 19) % 88) + 0.125;
                tpl_v.lam[0][i] = (100000.0 + bin) * df_v;
                tpl_v.lam[1][i] = 0.0;
                tpl_v.lam[2][i] = 0.0;
            }
            float *s_rec0 = (float *)vn_arena_alloc(af, (size_t)nt_v * sizeof(float), VN_ALIGN);
            float *s_rec1 = (float *)vn_arena_alloc(af, (size_t)nt_v * sizeof(float), VN_ALIGN);
            vn_combine_spec sc0 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, N_v, G_v, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec sc1 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_SCALAR, N_v, G_v, 0, 0, 0, 0, 0, 0, 0, 0, 1};
            CHECK(vn_combine_list(&sc0, &sp_v, &tpl_v, s_rec0, NULL) == VN_OK);
            CHECK(vn_combine_list(&sc1, &sp_v, &tpl_v, s_rec1, NULL) == VN_OK);
            double max_rel_r = 0.0;
            for (int64_t i = 0; i < nt_v; i++) {
                double rel = fabs((double)s_rec0[i] - (double)s_rec1[i]) / (fabs((double)s_rec1[i]) + 1.0);
                if (rel > max_rel_r) max_rel_r = rel;
            }
            CHECK(max_rel_r < 2.0e-5);

            /* Same varying k0[s] with an inactive segment gap. */
            sp_v.seg_active[5] = 0;
            CHECK(vn_combine_list(&sc0, &sp_v, &tpl_v, s_rec0, NULL) == VN_OK);
            CHECK(vn_combine_list(&sc1, &sp_v, &tpl_v, s_rec1, NULL) == VN_OK);
            max_rel_r = 0.0;
            for (int64_t i = 0; i < nt_v; i++) {
                double rel = fabs((double)s_rec0[i] - (double)s_rec1[i]) / (fabs((double)s_rec1[i]) + 1.0);
                if (rel > max_rel_r) max_rel_r = rel;
            }
            CHECK(max_rel_r < 2.0e-5);

            /* Mode 0 d4 (P=1) with varying k0[s]. */
            const double df_d4 = 1.0 / T_seg_v;
            vn_segspectra sp_d4 = make_complex_spectra(af, M_v, 1, nb_v, pad_v, 1, T_seg_v, 0.0, 0.0, 9451);
            sp_d4.k0 = k0_var;
            for (int64_t i = 0; i < 256; i++) {
                double bin = 20.0 + (double)((i * 37 + 7) % 80) + 0.31;
                tpl_v.lam[0][i] = (100000.0 + bin) * df_d4;
            }
            tpl_v.n = 256;
            vn_combine_spec d4_0 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_D4, VN_BACKEND_AUTO, N_v, G_v, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec d4_1 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_D4, VN_BACKEND_SCALAR, N_v, G_v, 0, 0, 0, 0, 0, 0, 0, 0, 1};
            CHECK(vn_combine_list(&d4_0, &sp_d4, &tpl_v, s_rec0, NULL) == VN_OK);
            CHECK(vn_combine_list(&d4_1, &sp_d4, &tpl_v, s_rec1, NULL) == VN_OK);
            double max_rel_d4 = 0.0;
            for (int64_t i = 0; i < 256; i++) {
                double rel = fabs((double)s_rec0[i] - (double)s_rec1[i]) / (fabs((double)s_rec1[i]) + 1.0);
                if (rel > max_rel_d4) max_rel_d4 = rel;
            }
            CHECK(max_rel_d4 < 2.0e-5);

            /* Mode 0 on-grid xfft with varying k0[s] (uniform child step 1/(N_fft * T_seg)). */
            sp_v.seg_active[5] = 1;
            const double df_grid = 1.0 / (64.0 * T_seg_v);
            int64_t idx_x = 0;
            for (int blk = 0; blk < 16; blk++) {
                double f_base = (100000.0 + 24.0 + 3.0 * (double)blk) * df_v;
                for (int m = 0; m < 16; m++) {
                    tpl_v.lam[0][idx_x++] = f_base + (double)m * df_grid;
                }
            }
            tpl_v.n = idx_x;
            vn_combine_spec xf_0 = {VN_COMB_COH_SEGCOMB, VN_VAR_XFFT, VN_BACKEND_AUTO, N_v, G_v, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec xf_1 = {VN_COMB_COH_SEGCOMB, VN_VAR_XFFT, VN_BACKEND_SCALAR, N_v, G_v, 0, 0, 0, 0, 0, 0, 0, 0, 1};
            CHECK(vn_combine_list(&xf_0, &sp_v, &tpl_v, s_rec0, NULL) == VN_OK);
            CHECK(vn_combine_list(&xf_1, &sp_v, &tpl_v, s_rec1, NULL) == VN_OK);
            double max_rel_xf = 0.0;
            for (int64_t i = 0; i < idx_x; i++) {
                double rel = fabs((double)s_rec0[i] - (double)s_rec1[i]) / (fabs((double)s_rec1[i]) + 1.0);
                if (rel > max_rel_xf) max_rel_xf = rel;
            }
            CHECK(max_rel_xf < 2.0e-5);

            /* Lever 22: non-zero & varying subbin_u half-integer bin parity across rec, sincos, and COH_DIRECT. */
            double *u_var = (double *)vn_arena_alloc(af, (size_t)M_v * sizeof(double), 64);
            CHECK(u_var != NULL);
            for (int32_t s = 0; s < M_v; s++) u_var[s] = 0.37 + 0.01 * (double)(s % 5);
            sp_v.subbin_u = u_var;
            sp_v.k0 = NULL;
            const int64_t nh = 128;
            for (int64_t i = 0; i < nh; i++) {
                tpl_v.lam[0][i] = (30.5 + 0.37 + (double)i) * df_v;
                tpl_v.lam[1][i] = 0.0;
                tpl_v.lam[2][i] = 0.0;
            }
            tpl_v.n = nh;
            CHECK(vn_combine_list(&sc0, &sp_v, &tpl_v, s_rec0, NULL) == VN_OK);
            CHECK(vn_combine_list(&sc1, &sp_v, &tpl_v, s_rec1, NULL) == VN_OK);
            double max_rel_u_rec = 0.0;
            for (int64_t i = 0; i < nh; i++) {
                double rel = fabs((double)s_rec0[i] - (double)s_rec1[i]) / (fabs((double)s_rec1[i]) + 1.0);
                if (rel > max_rel_u_rec) max_rel_u_rec = rel;
            }
            CHECK(max_rel_u_rec < 2.0e-5);

            vn_combine_spec cd_c0 = {VN_COMB_COH_DIRECT, VN_VAR_SPAN_FFT, VN_BACKEND_AUTO, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec cd_c1 = {VN_COMB_COH_DIRECT, VN_VAR_SPAN_FFT, VN_BACKEND_SCALAR, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1};
            CHECK(vn_combine_list(&cd_c0, &sp_v, &tpl_v, s_rec0, NULL) == VN_OK);
            CHECK(vn_combine_list(&cd_c1, &sp_v, &tpl_v, s_rec1, NULL) == VN_OK);
            for (int64_t i = 0; i < nh; i++) {
                double rel = fabs((double)s_rec0[i] - (double)s_rec1[i]) / (fabs((double)s_rec1[i]) + 1.0);
                CHECK(rel < 1.0e-5);
            }

            vn_segspectra sp_pu = make_power_spectra(af, 8, 1, nb_v, pad_v, sp_v.P, T_seg_v, 0.0, 0.0, 0, 9455);
            sp_pu.subbin_u = u_var;
            CHECK(vn_combine_list(&cd_c0, &sp_pu, &tpl_v, s_rec0, NULL) == VN_OK);
            CHECK(vn_combine_list(&cd_c1, &sp_pu, &tpl_v, s_rec1, NULL) == VN_OK);
            for (int64_t i = 0; i < nh; i++) CHECK(s_rec0[i] == s_rec1[i]);

            /* Lever 23: general 2D/3D AVX2 COH_SEGCOMB/d4 (Mode 1, Mode 2 + multi-col, 2-det, gaps, edge bins). */
            {
                const int32_t N3 = 2, G3 = 24, M3 = N3 * G3, nc3 = 5, nb3 = 128, pad3 = 8;
                const double T3 = 1800.0, df3 = 1.0 / T3;
                vn_segspectra sp3 = make_complex_spectra(af, M3, nc3, nb3, pad3, 1, T3, -2.0e-10, 1.0e-10, 9461);
                sp3.seg_active[7] = 0; /* inactive gap */
                sp3.subbin_u = u_var;
                const int64_t nt3 = 135; /* non-multiple of 8 */
                vn_templates tpl3;
                memset(&tpl3, 0, sizeof tpl3);
                tpl3.n = nt3; tpl3.cap = nt3;
                for (int d = 0; d < VN_NPHYS; d++)
                    tpl3.lam[d] = (double *)vn_arena_alloc(af, (size_t)nt3 * sizeof(double), VN_ALIGN);
                float *o0 = (float *)vn_arena_alloc(af, (size_t)nt3 * sizeof(float), VN_ALIGN);
                float *o1 = (float *)vn_arena_alloc(af, (size_t)nt3 * sizeof(float), VN_ALIGN);
                vn_combine_spec d43_0 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_D4, VN_BACKEND_AUTO, N3, G3, 0, 0, 0, 0, 0, 0, 0, 0, 0};
                vn_combine_spec d43_1 = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_D4, VN_BACKEND_SCALAR, N3, G3, 0, 0, 0, 0, 0, 0, 0, 0, 1};

                /* Mode 1 (fd != 0) + edge bins */
                for (int64_t i = 0; i < nt3; i++) {
                    double b = (i < 6) ? ((double)i - 9.2) : (20.0 + (double)(i % 75) + 0.37 * (double)(i % 3));
                    tpl3.lam[0][i] = b * df3;
                    tpl3.lam[1][i] = -1.5e-10 + 3.0e-12 * (double)(i % 90);
                    tpl3.lam[2][i] = 0.0;
                }
                CHECK(vn_combine_list(&d43_0, &sp3, &tpl3, o0, NULL) == VN_OK);
                CHECK(vn_combine_list(&d43_1, &sp3, &tpl3, o1, NULL) == VN_OK);
                double mr1 = 0.0;
                for (int64_t i = 0; i < nt3; i++) {
                    double rel = fabs((double)o0[i] - (double)o1[i]) / (fabs((double)o1[i]) + 1.0);
                    if (rel > mr1) mr1 = rel;
                }
                CHECK(mr1 < 2.0e-5);

                /* Mode 2 (fdd != 0, multi-col phase rotation, multi-strip G=24 > K_SEG=16) */
                for (int64_t i = 0; i < nt3; i++) {
                    tpl3.lam[0][i] = (32.0 + 0.43 * (double)(i % 60)) * df3;
                    tpl3.lam[1][i] = -1.0e-10 + 2.0e-12 * (double)(i % 80);
                    tpl3.lam[2][i] = -4.0e-15 + 1.0e-16 * (double)(i % 80);
                }
                CHECK(vn_combine_list(&d43_0, &sp3, &tpl3, o0, NULL) == VN_OK);
                CHECK(vn_combine_list(&d43_1, &sp3, &tpl3, o1, NULL) == VN_OK);
                double mr2 = 0.0;
                for (int64_t i = 0; i < nt3; i++) {
                    double rel = fabs((double)o0[i] - (double)o1[i]) / (fabs((double)o1[i]) + 1.0);
                    if (rel > mr2) mr2 = rel;
                }
                CHECK(mr2 < 2.0e-5);

                /* 2-detector (H1+L1) Mode 2 + non-uniform t_mid */
                vn_segspectra sp3_2d = sp3;
                sp3_2d.n_det_out = 2;
                size_t seg_sz3 = (size_t)nc3 * (size_t)sp3.stride * 4u;
                size_t det_sz3 = (size_t)M3 * seg_sz3;
                float *data2 = (float *)vn_arena_alloc(af, 2u * det_sz3 * sizeof(float), VN_ALIGN);
                CHECK(data2 != NULL);
                memcpy(data2, sp3.data, det_sz3 * sizeof(float));
                for (size_t z = 0; z < det_sz3; z++) data2[det_sz3 + z] = 0.7f * sp3.data[(z * 7u + 13u) % det_sz3];
                sp3_2d.data = data2;
                double *tm_nu = (double *)vn_arena_alloc(af, (size_t)M3 * sizeof(double), VN_ALIGN);
                for (int32_t s = 0; s < M3; s++) tm_nu[s] = sp3.t_mid[s] + ((s % 5 == 0) ? 137.0 : 0.0);
                sp3_2d.t_mid = tm_nu;
                CHECK(vn_combine_list(&d43_0, &sp3_2d, &tpl3, o0, NULL) == VN_OK);
                CHECK(vn_combine_list(&d43_1, &sp3_2d, &tpl3, o1, NULL) == VN_OK);
                double mr3 = 0.0;
                for (int64_t i = 0; i < nt3; i++) {
                    double rel = fabs((double)o0[i] - (double)o1[i]) / (fabs((double)o1[i]) + 1.0);
                    if (rel > mr3) mr3 = rel;
                }
                CHECK(mr3 < 2.0e-5);
            }

            /* Lever 24: 8-block-wide AVX2 radix-2 FFT for on-grid COH_SEGCOMB/xfft (N_fft == G and N_fft > G + gaps + counters). */
            {
                const int32_t Nx = 4, Gx = 16, Mx = Nx * Gx, nbx = 256, padx = 8, Px = 4;
                const double Tx = 1800.0, dfx = 1.0 / ((double)Px * Tx);
                vn_segspectra spx = make_complex_spectra(af, Mx, 1, nbx, padx, Px, Tx, 0.0, 0.0, 9471);
                spx.seg_active[5] = 0; /* inactive segment gap inside block 0 */
                const int64_t ntx = 256;
                vn_templates tplx;
                memset(&tplx, 0, sizeof tplx);
                tplx.n = ntx; tplx.cap = ntx;
                for (int d = 0; d < VN_NPHYS; d++)
                    tplx.lam[d] = (double *)vn_arena_alloc(af, (size_t)ntx * sizeof(double), VN_ALIGN);
                float *ox0 = (float *)vn_arena_alloc(af, (size_t)ntx * sizeof(float), VN_ALIGN);
                float *ox1 = (float *)vn_arena_alloc(af, (size_t)ntx * sizeof(float), VN_ALIGN);
                const double dfg16 = 1.0 / (16.0 * Tx);
                int64_t ix = 0;
                for (int b = 0; b < 16; b++) {
                    double fb = (32.0 + 4.0 * (double)b) * dfx;
                    for (int m = 0; m < 16; m++) {
                        tplx.lam[0][ix] = fb + (double)m * dfg16;
                        tplx.lam[1][ix] = 0.0;
                        tplx.lam[2][ix] = 0.0;
                        ix++;
                    }
                }
                vn_combine_spec x0 = {VN_COMB_COH_SEGCOMB, VN_VAR_XFFT, VN_BACKEND_AUTO, Nx, Gx, 0, 0, 0, 0, 0, 0, 0, 0, 0};
                vn_combine_spec x1 = {VN_COMB_COH_SEGCOMB, VN_VAR_XFFT, VN_BACKEND_SCALAR, Nx, Gx, 0, 0, 0, 0, 0, 0, 0, 0, 1};
                vn_counters c0, c1;
                vn_counters_zero(&c0); vn_counters_zero(&c1);
                CHECK(vn_combine_list(&x0, &spx, &tplx, ox0, &c0) == VN_OK);
                CHECK(vn_combine_list(&x1, &spx, &tplx, ox1, &c1) == VN_OK);
                CHECK(c0.u[VN_U_TEMPLATE] == c1.u[VN_U_TEMPLATE]);
                CHECK(c0.u[VN_U_CHILD_TERM] == c1.u[VN_U_CHILD_TERM]);
                double mrx = 0.0;
                for (int64_t i = 0; i < ntx; i++) {
                    double rel = fabs((double)ox0[i] - (double)ox1[i]) / (fabs((double)ox1[i]) + 1.0);
                    if (rel > mrx) mrx = rel;
                }
                CHECK(mrx < 2.0e-5);
            }

            /* Lever 25: shrinking-cone MAXPLUS_TRACK list (N=32, asymmetric delta=(2,1)) bit-exact vs impl=1 & naive. */
            {
                const int32_t Nm = 32, nbm = 256, padm = 16;
                const double Tm = 1800.0, dfm = 1.0 / (2.0 * Tm);
                vn_segspectra spm = make_power_spectra(af, Nm, 1, nbm, padm, 2, Tm, 0.0, 0.0, 0, 9481);
                const int64_t ntm = 48;
                vn_templates tplm;
                memset(&tplm, 0, sizeof tplm);
                tplm.n = ntm; tplm.cap = ntm;
                for (int d = 0; d < VN_NPHYS; d++)
                    tplm.lam[d] = (double *)vn_arena_alloc(af, (size_t)ntm * sizeof(double), VN_ALIGN);
                for (int64_t i = 0; i < ntm; i++) {
                    tplm.lam[0][i] = (80.0 + 2.0 * (double)i) * dfm;
                    tplm.lam[1][i] = 0.0;
                    tplm.lam[2][i] = 0.0;
                }
                float *om0 = (float *)vn_arena_alloc(af, (size_t)ntm * sizeof(float), VN_ALIGN);
                float *om1 = (float *)vn_arena_alloc(af, (size_t)ntm * sizeof(float), VN_ALIGN);
                float *omn = (float *)vn_arena_alloc(af, (size_t)ntm * sizeof(float), VN_ALIGN);
                vn_combine_spec m0 = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, Nm, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0};
                vn_combine_spec m1 = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, Nm, 1, 0, 0, 0, 0, 2, 1, 0, 0, 1};
                vn_combine_spec mn = {VN_COMB_MAXPLUS_TRACK, VN_VAR_MAXPLUS_NAIVE, VN_BACKEND_SCALAR, Nm, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0};
                CHECK(vn_combine_list(&m0, &spm, &tplm, om0, NULL) == VN_OK);
                CHECK(vn_combine_list(&m1, &spm, &tplm, om1, NULL) == VN_OK);
                CHECK(vn_combine_list(&mn, &spm, &tplm, omn, NULL) == VN_OK);
                for (int64_t i = 0; i < ntm; i++) {
                    CHECK(om0[i] == om1[i]);
                    CHECK(om0[i] == omn[i]);
                }
            }
        }
        vn_arena_destroy(af);
    }

    vn_arena_destroy(a);
}

/* ============================================================================
 * 5c. FDMT / CS-FDMT positive gen[1][1] > 0 & gen[2][2] > 0 mapping tests
 * ============================================================================ */
static void test_incoh_tree_pos_fd_and_cs_fdd(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(0, &a) == VN_OK);

    /* (a) Plain FDMT / MC-FDMT with positive bank.gen[1][1] > 0:
     *     centered t_mid (L=6 N=64), asymmetric t_mid > 0 (L=6 N=64), G_inc=2 (L=4 N=32),
     *     and partial padded tree (L=4 N=11). */
    const struct {
        int32_t L;
        int32_t G_inc;
        int32_t N;
        double t_shift;
    } fd_cases[] = {
        {6, 1, 64, 0.0},
        {6, 1, 64, 32.0 * 100.0}, /* asymmetric t_mid > 0 (I10-style) */
        {4, 2, 32, 0.0},          /* MC-FDMT G_inc = 2 */
        {4, 1, 11, 0.0},          /* partial tree N < M_seg */
    };
    for (size_t ci = 0; ci < sizeof(fd_cases) / sizeof(fd_cases[0]); ci++) {
        size_t mk = vn_arena_mark(a);
        const int32_t L = fd_cases[ci].L;
        const int32_t G_inc = fd_cases[ci].G_inc;
        const int32_t N = fd_cases[ci].N;
        const int32_t M_tree = 1 << L;
        const double T_seg = 100.0;
        const int32_t P = 2;
        const double df = 1.0 / ((double)P * T_seg);
        const double dt_span = (double)(M_tree - 1) * (double)G_inc * T_seg;
        const double s_fd = df / dt_span; /* POSITIVE fd step (matches vn_bank_realise) */
        const int32_t n_bins = 256, pad = 16;

        vn_segspectra sp = make_power_spectra(a, N, 1, n_bins, pad, P, T_seg, 0.0, 0.0, 0, 9100u + (uint64_t)ci);
        for (int32_t s = 0; s < N; s++) sp.t_mid[s] += fd_cases[ci].t_shift;
        size_t tot_f = (size_t)N * (size_t)sp.stride;

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_FFTGRID;
        bank.ndim = 2;
        bank.gen[0][0] = df;
        bank.gen[1][1] = s_fd;
        bank.lo[0] = 40;
        bank.hi[0] = 216;
        bank.lo[1] = -M_tree - 10;
        bank.hi[1] = M_tree + 11;
        bank.lo[2] = 0;
        bank.hi[2] = 1;
        bank.lo[3] = 0;
        bank.hi[3] = 1;

        const int32_t test_c1[] = {-(M_tree + 5), -17, -1, 0, 1, 19, M_tree + 4};
        for (size_t ti = 0; ti < sizeof(test_c1) / sizeof(test_c1[0]); ti++) {
            int32_t c1_inj = test_c1[ti];
            int32_t c0_inj = 128 - (fd_cases[ci].t_shift > 0.0 ? (c1_inj / 2) : 0);
            if (c0_inj < 80) c0_inj = 80;
            if (c0_inj > 180) c0_inj = 180;
            double f_inj = ((double)c0_inj + 0.13) * df;
            double fd_inj = (double)c1_inj * s_fd;

            memset(sp.data, 0, tot_f * sizeof(float));
            for (int32_t s = 0; s < N; s++) {
                double nu = f_inj + fd_inj * sp.t_mid[s];
                double k_exact = nu / df - (double)sp.k0[s] + (double)pad;
                for (int dk = -1; dk <= 1; dk++) {
                    int64_t b = (int64_t)floor(k_exact + 0.5) + dk;
                    double u = ((double)b - k_exact) / (double)P;
                    double sinc = (fabs(u) < 1e-9) ? 1.0 : sin(3.14159265358979323846 * u) / (3.14159265358979323846 * u);
                    if (b >= 0 && b < n_bins + 2 * pad)
                        sp.data[(size_t)s * (size_t)sp.stride + (size_t)b] = (float)(10.0 * sinc * sinc);
                }
            }

            vn_combine_spec csp = {VN_COMB_INCOH_TREE, VN_VAR_FDMT, VN_BACKEND_AUTO, N, 1, L, G_inc, 0, 64, 0, 0, 0, 0, 0};
            vn_combine_spec csp_sc = csp;
            csp_sc.backend = VN_BACKEND_SCALAR;
            vn_select_spec sel = {VN_SEL_FIXED, 7.0f * (float)N, 0, 0, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
            vn_survivors sv_a = {0}, sv_s = {0};
            size_t mk2 = vn_arena_mark(a);
            CHECK(vn_combine_full_bank(&csp, &sp, &bank, &sel, a, &sv_a, NULL) == VN_OK);
            CHECK(vn_combine_full_bank(&csp_sc, &sp, &bank, &sel, a, &sv_s, NULL) == VN_OK);
            CHECK(vn_survivors_sort(&sv_a) == VN_OK);
            CHECK(vn_survivors_sort(&sv_s) == VN_OK);
            CHECK(sv_a.t.n > 0);
            CHECK(sv_a.t.n == sv_s.t.n);
            if (sv_a.t.n > 0 && sv_a.t.n == sv_s.t.n) {
                int64_t best = 0;
                for (int64_t i = 0; i < sv_a.t.n; i++) {
                    CHECK(fabsf(sv_a.stat[i] - sv_s.stat[i]) <= 1.0e-4f * (fabsf(sv_s.stat[i]) + 1.0f));
                    CHECK(sv_a.t.c[0][i] == sv_s.t.c[0][i] && sv_a.t.c[1][i] == sv_s.t.c[1][i]);
                    if (sv_a.stat[i] > sv_a.stat[best]) best = i;
                }
                CHECK(sv_a.stat[best] >= 0.78f * 10.0f * (float)N);
                CHECK(abs(sv_a.t.c[0][best] - c0_inj) <= 1);
                CHECK(abs(sv_a.t.c[1][best] - c1_inj) <= 2);
            }
            vn_arena_release(a, mk2);
        }
        vn_arena_release(a, mk);
    }

    /* (b) CS-FDMT with positive gen[1][1] > 0 AND gen[2][2] > 0 on both fftgrid and rect_fmean:
     *     verify m_int = -2, -1, 0, +1, +2 parabolic tracks peak at the exact c2 with unbiased c0. */
    for (int fmean = 0; fmean < 2; fmean++) {
        size_t mk = vn_arena_mark(a);
        const int32_t L = 6, N = 64, M_tree = 64;
        const double T_seg = 100.0;
        const int32_t P = 2;
        const double df = 1.0 / ((double)P * T_seg);
        const double dt_span = (double)(M_tree - 1) * T_seg;
        const double s_fd = df / dt_span;
        const double s_fdd = 16.0 * df / (dt_span * dt_span);
        const int32_t n_bins = 256, pad = 16;

        vn_segspectra sp = make_power_spectra(a, N, 1, n_bins, pad, P, T_seg, 0.0, 0.0, 0, 9200u + (uint64_t)fmean);
        size_t tot_f = (size_t)N * (size_t)sp.stride;

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = fmean ? VN_BANK_RECT_FMEAN : VN_BANK_FFTGRID;
        bank.ndim = 3;
        bank.gen[0][0] = df;
        bank.gen[1][1] = s_fd;
        bank.gen[2][2] = s_fdd;
        if (fmean) bank.gen[0][2] = -(1.0 / 24.0) * dt_span * dt_span * s_fdd; /* -2/3 * df */
        bank.lo[0] = 48;
        bank.hi[0] = 208;
        bank.lo[1] = -20;
        bank.hi[1] = 21;
        bank.lo[2] = -2;
        bank.hi[2] = 3; /* 1 coarse layer of 5: c2_mid = 0, m_int in [-2, +2] */
        bank.lo[3] = 0;
        bank.hi[3] = 1;

        for (int32_t c2_inj = -2; c2_inj <= 2; c2_inj++) {
            int32_t c0_inj = 128, c1_inj = 7 * (c2_inj % 2 ? 1 : -1);
            double f_inj = ((double)c0_inj + 0.13) * df + (double)c2_inj * bank.gen[0][2];
            double fd_inj = (double)c1_inj * s_fd;
            double fdd_inj = (double)c2_inj * s_fdd;

            memset(sp.data, 0, tot_f * sizeof(float));
            for (int32_t s = 0; s < N; s++) {
                double t = sp.t_mid[s];
                double nu = f_inj + fd_inj * t + 0.5 * fdd_inj * t * t;
                double k_exact = nu / df - (double)sp.k0[s] + (double)pad;
                /* Deposit a P=2 sinc^2-like 3-bin peak so sub-bin V-vs-parabola rounding reflects real spectra. */
                for (int dk = -1; dk <= 1; dk++) {
                    int64_t b = (int64_t)floor(k_exact + 0.5) + dk;
                    double u = ((double)b - k_exact) / (double)P;
                    double sinc = (fabs(u) < 1e-9) ? 1.0 : sin(3.14159265358979323846 * u) / (3.14159265358979323846 * u);
                    if (b >= 0 && b < n_bins + 2 * pad)
                        sp.data[(size_t)s * (size_t)sp.stride + (size_t)b] = (float)(10.0 * sinc * sinc);
                }
            }

            vn_combine_spec csp = {VN_COMB_INCOH_TREE, VN_VAR_CS_FDMT, VN_BACKEND_AUTO, N, 1, L, 1, 2, 64, 0, 0, 0, 0, 0};
            vn_combine_spec csp_sc = csp;
            csp_sc.backend = VN_BACKEND_SCALAR;
            vn_select_spec sel = {VN_SEL_FIXED, 350.0f, 0, 0, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
            vn_survivors sv_a = {0}, sv_s = {0};
            size_t mk2 = vn_arena_mark(a);
            CHECK(vn_combine_full_bank(&csp, &sp, &bank, &sel, a, &sv_a, NULL) == VN_OK);
            CHECK(vn_combine_full_bank(&csp_sc, &sp, &bank, &sel, a, &sv_s, NULL) == VN_OK);
            CHECK(vn_survivors_sort(&sv_a) == VN_OK);
            CHECK(vn_survivors_sort(&sv_s) == VN_OK);
            CHECK(sv_a.t.n > 0);
            CHECK(sv_a.t.n == sv_s.t.n);
            if (sv_a.t.n > 0 && sv_a.t.n == sv_s.t.n) {
                int64_t best = 0;
                for (int64_t i = 0; i < sv_a.t.n; i++) {
                    CHECK(fabsf(sv_a.stat[i] - sv_s.stat[i]) <= 1.0e-4f * (fabsf(sv_s.stat[i]) + 1.0f));
                    if (sv_a.stat[i] > sv_a.stat[best]) best = i;
                }
                CHECK(sv_a.stat[best] >= 0.72f * 10.0f * (float)N);
                CHECK(abs(sv_a.t.c[0][best] - c0_inj) <= 1);
                CHECK(abs(sv_a.t.c[1][best] - c1_inj) <= 2);
                CHECK(sv_a.t.c[2][best] == c2_inj);
            }
            vn_arena_release(a, mk2);
        }
        vn_arena_release(a, mk);
    }

    vn_arena_destroy(a);
}

/* ============================================================================
 * 6. Validation & error handling
 * ============================================================================ */
static void test_validation(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(4u << 20, &a) == VN_OK);
    vn_segspectra sp_p = make_power_spectra(a, 8, 1, 32, 4, 1, 100.0, 0.0, 0.0, 0, 505);
    vn_bank_tile bank;
    memset(&bank, 0, sizeof bank);
    bank.ndim = 1;
    bank.gen[0][0] = 0.01;
    bank.lo[0] = 0; bank.hi[0] = 32;
    vn_select_spec sel = {VN_SEL_FIXED, 100.0f, 0, 32, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
    vn_survivors out;
    memset(&out, 0, sizeof out);

    /* Variant mismatch -> VN_EINVAL */
    vn_combine_spec bad_var = {VN_COMB_INCOH_DIRECT, VN_VAR_FDMT, VN_BACKEND_AUTO, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    CHECK(vn_combine_full_bank(&bad_var, &sp_p, &bank, &sel, a, &out, NULL) == VN_EINVAL);

    /* GPU backend -> VN_EBACKEND on CPU-only builds (on GPU=1 builds an explicit GPU request is valid and runs the CUDA
     * kernel) */
#ifndef VN_HAVE_CUDA
    vn_combine_spec bad_gpu = {VN_COMB_INCOH_DIRECT, VN_VAR_ROW, VN_BACKEND_GPU, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    CHECK(vn_combine_full_bank(&bad_gpu, &sp_p, &bank, &sel, a, &out, NULL) == VN_EBACKEND);
#endif

    /* AVX2 requested in scalar build -> VN_EBACKEND */
#ifdef VN_SCALAR
    vn_combine_spec req_avx = {VN_COMB_INCOH_DIRECT, VN_VAR_ROW, VN_BACKEND_AVX2, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    CHECK(vn_combine_full_bank(&req_avx, &sp_p, &bank, &sel, a, &out, NULL) == VN_EBACKEND);
#endif

    /* Wrong emission (COH_SEGCOMB with POWER) -> VN_EINVAL */
    vn_combine_spec bad_emit = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, 1, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0 /* impl */};
    CHECK(vn_combine_full_bank(&bad_emit, &sp_p, &bank, &sel, a, &out, NULL) == VN_EINVAL);

    /* J = 1 without J_cells >= 1 -> VN_EINVAL */
    vn_combine_spec bad_j = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, 8, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0 /* impl */};
    CHECK(vn_combine_full_bank(&bad_j, &sp_p, &bank, &sel, a, &out, NULL) == VN_EINVAL);

    /* MAXPLUS_TRACK POWER with G > 1 -> VN_EINVAL */
    vn_combine_spec bad_g = {VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK, VN_BACKEND_AUTO, 8, 4, 0, 0, 0, 0, 1, 1, 0, 0, 0 /* impl */};
    CHECK(vn_combine_full_bank(&bad_g, &sp_p, &bank, &sel, a, &out, NULL) == VN_EINVAL);

    vn_arena_destroy(a);
}

/* ============================================================================
 * 7. FFTGRID-1 exactness & edge-case tests (child_batch Path A/B & full_bank)
 * ============================================================================ */
static void test_fftgrid_child_batch_edges(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(32u << 20, &a) == VN_OK);

    const int32_t M_cases[] = {1, 5, 13, 40, 72};
    const int n_mc = (int)(sizeof M_cases / sizeof M_cases[0]);
    const double T_seg = 1800.0;
    const int32_t P = 1;
    const double df = 1.0 / ((double)P * T_seg);

    for (int mi = 0; mi < n_mc; mi++) {
        const int32_t N = M_cases[mi];
        vn_segspectra sp = make_power_spectra(a, N, 1, 256, 16, P, T_seg, 0.0, 0.0, 1, 9001u + (uint64_t)mi);
        /* Inject exact subbin_u edge values on first segments (0.0, 0.5, 1.0 - 1e-12). */
        if (N >= 1) sp.subbin_u[0] = 0.0;
        if (N >= 2) sp.subbin_u[1] = 0.5;
        if (N >= 3) sp.subbin_u[2] = 1.0 - 1.0e-12;
        if (N >= 4) sp.subbin_u[3] = 1.0e-15;
        if (N >= 5) sp.seg_active[2] = 0; /* test inactive segment skipping */

        /* Mode 0: Path A (mean_cl >= 8), constant fq, dense + sparse + dup + unsorted + -0.0 + fringes.
         * Mode 1: Path B (mean_cl < 8), <= 32 unique fdd, constant fq, runs of len 1..4 + fringes.
         * Mode 2: Path B (mean_cl < 8), > 32 unique fdd (general fdd mode), non-constant fq + exact carry ties. */
        for (int mode = 0; mode < 3; mode++) {
            const int64_t n = (mode == 0) ? 512 : 420;
            vn_templates tpl;
            CHECK(vn_templates_alloc(a, n, &tpl) == VN_OK);
            tpl.n = n;
            vn_rng_stream rng = vn_rng_stream_make(7700u + (uint64_t)mi * 10u + (uint64_t)mode, 0, 0, VN_RNG_TEST, 0);

            if (mode == 0) {
                /* 12 classes x ~42 templates (mean_cl ~ 42 >= 8), including -0.0/+0.0, duplicates, unsorted, fringes. */
                for (int64_t i = 0; i < n; i++) {
                    int cls = (int)(i % 12);
                    int32_t pos = (int32_t)(i / 12);
                    double bin;
                    if (cls == 0) bin = (double)(pos * 3); /* sparse */
                    else if (cls == 1) bin = (double)(20 + (pos / 2)); /* duplicates */
                    else if (cls == 2) bin = (double)(240 - pos); /* descending / unsorted */
                    else if (cls == 3) bin = (double)(-14 + pos); /* left out-of-bounds fringe */
                    else if (cls == 4) bin = (double)(235 + pos); /* right out-of-bounds fringe */
                    else bin = (double)(40 + pos); /* dense contiguous run */
                    tpl.lam[0][i] = (bin + 0.5) * df;
                    if (cls == 5) {
                        tpl.lam[1][i] = (i & 1) ? -0.0 : 0.0;
                        tpl.lam[2][i] = (i & 2) ? -0.0 : 0.0;
                    } else {
                        tpl.lam[1][i] = (-3.0e-8 + (double)cls * 6.0e-9);
                        tpl.lam[2][i] = (cls % 3 == 0) ? 0.0 : ((double)(cls % 3) * 1.5e-14);
                    }
                }
            } else if (mode == 1) {
                /* Many small classes (mean_cl ~ 2.1 < 8), 5 unique fdd values, runs of len 1..4 + fringes. */
                int64_t i = 0;
                int cls = 0;
                while (i < n) {
                    int clen = 1 + (cls % 4);
                    if (i + clen > n) clen = (int)(n - i);
                    double fd = -4.0e-8 + (double)cls * 4.5e-10;
                    double fdd = (cls % 5 == 0) ? ((cls & 1) ? -0.0 : 0.0) : ((double)(cls % 5 - 2) * 2.0e-14);
                    int32_t base_bin = (cls == 0) ? -12 : ((cls == 1) ? 250 : (20 + (cls * 7) % 190));
                    for (int r = 0; r < clen; r++) {
                        tpl.lam[0][i] = ((double)(base_bin + r) + 0.25) * df;
                        tpl.lam[1][i] = fd;
                        tpl.lam[2][i] = fdd;
                        i++;
                    }
                    cls++;
                }
            } else {
                /* Many small classes (> 32 unique fdd), non-constant fq, explicit bin-edge carry ties! */
                for (int64_t i = 0; i < n; i++) {
                    int cls = (int)(i / 2);
                    double fd = -2.0e-8 + (double)cls * 2.1e-10;
                    double fdd = -5.0e-14 + (double)cls * 5.3e-16;
                    double frac;
                    if (i == 0) {
                        /* Exact tie: fd=0, fdd=0, u_s=0.0 -> db=0.5 -> df_m=0.5, ffq=0.5 -> MUST carry. */
                        fd = 0.0; fdd = 0.0; frac = 0.5;
                    } else if (i == 1) {
                        /* Just below tie: ffq = 0.5 - 2^-30 -> MUST NOT carry. */
                        fd = 0.0; fdd = 0.0; frac = 0.5 - (1.0 / 1073741824.0);
                    } else if (i == 2) {
                        /* u_s = 0.5 on seg 1 -> db=0.0 -> df_m=0.0, ffq=0.0 -> no carry. */
                        fd = 0.0; fdd = 0.0; frac = 0.0;
                    } else if (i == 3) {
                        /* Near 1.0 carry boundary: ffq = 1.0 - 2^-30. */
                        fd = 0.0; fdd = 0.0; frac = 1.0 - (1.0 / 1073741824.0);
                    } else {
                        frac = vn_rng_u01(&rng, (uint64_t)i);
                    }
                    int32_t base_bin = (i < 4) ? 100 : (15 + (int32_t)((i * 13) % 210));
                    tpl.lam[0][i] = ((double)base_bin + frac) * df;
                    tpl.lam[1][i] = fd;
                    tpl.lam[2][i] = fdd;
                }
            }

            float stat_auto[512], stat_scal[512];
            vn_combine_spec sp_a = {VN_COMB_INCOH_DIRECT, VN_VAR_CHILD_BATCH, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec sp_s = {VN_COMB_INCOH_DIRECT, VN_VAR_CHILD_BATCH, VN_BACKEND_SCALAR, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            CHECK(vn_combine_list(&sp_a, &sp, &tpl, stat_auto, NULL) == VN_OK);
            CHECK(vn_combine_list(&sp_s, &sp, &tpl, stat_scal, NULL) == VN_OK);
            /* Independent reference implementing main's exact class-batched split-f / carry formula. */
            const double inv_df = 1.0 / df;
            const int64_t row_len = (int64_t)sp.n_bins + 2 * (int64_t)sp.pad_bins;
            for (int64_t i = 0; i < n; i++) {
                double fb = tpl.lam[0][i] * inv_df;
                double fi_d = floor(fb);
                double ff = fb - fi_d;
                if (ff < 0.0) ff = 0.0;
                if (ff >= 1.0) { fi_d += 1.0; ff = 0.0; }
                int64_t fi = (int64_t)fi_d;
                int32_t fq = (int32_t)floor(ff * 1073741824.0);
                if (fq < 0) fq = 0;
                if (fq >= 1073741824) fq = 1073741823;
                double fd = tpl.lam[1][i], fdd = tpl.lam[2][i];
                float ref = 0.0f;
                for (int32_t s = 0; s < N; s++) {
                    if (!sp.seg_active[s]) continue;
                    double t = sp.t_mid[s];
                    double db = (fd * t + 0.5 * fdd * t * t) * inv_df - sp.subbin_u[s] + 0.5;
                    double di = floor(db);
                    double df_m = db - di;
                    if (df_m < 0.0) df_m = 0.0;
                    if (df_m >= 1.0) { di += 1.0; df_m = 0.0; }
                    int32_t tq = (int32_t)ceil((1.0 - df_m) * 1073741824.0);
                    if (tq < 1) tq = 1;
                    if (tq > 1073741824) tq = 1073741824;
                    int64_t idx = fi + (int64_t)di + (fq > (tq - 1) ? 1 : 0) - sp.k0[s] + (int64_t)sp.pad_bins;
                    if (idx >= 0 && idx < row_len) ref += sp.data[(size_t)s * (size_t)sp.stride + (size_t)idx];
                }
                /* Bit-for-bit match against both scalar twin and independent reference. */
                CHECK(memcmp(&stat_auto[i], &stat_scal[i], sizeof(float)) == 0);
                CHECK(memcmp(&stat_auto[i], &ref, sizeof(float)) == 0);
            }

#ifdef _OPENMP
            float stat_t1[512], stat_t4[512];
            omp_set_num_threads(1);
            CHECK(vn_combine_list(&sp_a, &sp, &tpl, stat_t1, NULL) == VN_OK);
            omp_set_num_threads(4);
            CHECK(vn_combine_list(&sp_a, &sp, &tpl, stat_t4, NULL) == VN_OK);
            CHECK(memcmp(stat_t1, stat_t4, (size_t)n * sizeof(float)) == 0);
#endif
        }
    }

    vn_arena_destroy(a);
}

static void test_fftgrid_full_bank_edges(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);

    const int32_t M_cases[] = {1, 5, 13, 37, 96};
    const int n_mc = (int)(sizeof M_cases / sizeof M_cases[0]);
    const double T_seg = 1000.0;
    const double df = 1.0 / T_seg;

    for (int mi = 0; mi < n_mc; mi++) {
        const int32_t N = M_cases[mi];
        const int32_t n_bins = 220, pad = 16;
        vn_segspectra sp = make_power_spectra(a, N, 1, n_bins, pad, 1, T_seg, 0.0, 0.0, 1, 8801u + (uint64_t)mi);
        if (N >= 13) sp.seg_active[N / 3] = 0;

        /* Negative-to-positive coordinates across c0, c1, c2 + fringes (c0 spans beyond [0, n_bins)). */
        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_FFTGRID;
        bank.ndim = 3;
        bank.shift_id = 7u + (uint32_t)mi;
        bank.origin[0] = 110.0 * df;
        bank.origin[1] = 0.0;
        bank.origin[2] = 0.0;
        bank.gen[0][0] = df;
        bank.gen[1][1] = 2.0e-9;
        bank.gen[2][2] = 5.0e-15;
        bank.lo[0] = -120; bank.hi[0] = 130; /* 250 freqs, including left & right fringes */
        bank.lo[1] = -9;   bank.hi[1] = 11;  /* 20 c1 lines (triggers c1_blk=16 + tail 4) */
        bank.lo[2] = -2;   bank.hi[2] = 3;   /* 5 c2 slabs */

        /* High survivor rate (~10-20%), exact zero survivors, and exact threshold-edge tie. */
        float thr_high_rate = (float)(4.0 * (double)N + 1.5 * sqrt(8.0 * (double)N));
        /* Probe exact sum at (c0=0, c1=0, c2=0) to build an exact threshold-edge tie test. */
        double lam_tie[VN_NPHYS] = {bank.origin[0], bank.origin[1], bank.origin[2]};
        float sum_tie = 0.0f;
        const int64_t row_len = (int64_t)n_bins + 2 * (int64_t)pad;
        for (int32_t s = 0; s < N; s++) {
            if (!sp.seg_active[s]) continue;
            double t = sp.t_mid[s];
            double nu = lam_tie[0] + lam_tie[1] * t + 0.5 * lam_tie[2] * t * t;
            int64_t idx = (int64_t)floor(nu / df - sp.subbin_u[s] + 0.5) + pad;
            if (idx >= 0 && idx < row_len) sum_tie += sp.data[(size_t)s * (size_t)sp.stride + (size_t)idx];
        }
        /* vn_comb_thresh applies (1.0f - VN_THRESH_GUARD) guard: find exact sel.x bracketing sum_tie. */
        const float guard_scale = 1.0f - VN_THRESH_GUARD;
        float x_tie_in = sum_tie / guard_scale;
        while (x_tie_in * guard_scale > sum_tie) x_tie_in = nextafterf(x_tie_in, -INFINITY);
        float x_tie_out = x_tie_in;
        while (x_tie_out * guard_scale <= sum_tie) x_tie_out = nextafterf(x_tie_out, INFINITY);
        const float thrs[4] = {thr_high_rate, 1.0e9f, x_tie_in, x_tie_out};

        for (int ti = 0; ti < 4; ti++) {
            const float eff_thr = thrs[ti] * guard_scale;
            vn_select_spec sel = {VN_SEL_FIXED, thrs[ti], 0, 1000000, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
            vn_combine_spec sp_row = {VN_COMB_INCOH_DIRECT, VN_VAR_ROW, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec sp_blk = {VN_COMB_INCOH_DIRECT, VN_VAR_BLK64, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_combine_spec sp_sca = {VN_COMB_INCOH_DIRECT, VN_VAR_ROW, VN_BACKEND_SCALAR, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
            vn_survivors out_r, out_b, out_s;
            memset(&out_r, 0, sizeof out_r);
            memset(&out_b, 0, sizeof out_b);
            memset(&out_s, 0, sizeof out_s);
            CHECK(vn_combine_full_bank(&sp_row, &sp, &bank, &sel, a, &out_r, NULL) == VN_OK);
            CHECK(vn_combine_full_bank(&sp_blk, &sp, &bank, &sel, a, &out_b, NULL) == VN_OK);
            CHECK(vn_combine_full_bank(&sp_sca, &sp, &bank, &sel, a, &out_s, NULL) == VN_OK);

            /* Bit-for-bit equality (tol = 0.0f) across ROW, BLK64, and SCALAR. */
            check_survivors_equal(&out_r, &out_s, 0.0f);
            check_survivors_equal(&out_r, &out_b, 0.0f);

            /* Verify strict lexicographic (c0, c1, c2, c3) sort order and threshold tie inclusion/exclusion. */
            int found_tie = 0;
            for (int64_t i = 0; i < out_r.t.n; i++) {
                CHECK(out_r.stat[i] >= eff_thr);
                CHECK(out_r.t.parent[i] == -1);
                CHECK(out_r.t.shift_id[i] == bank.shift_id);
                if (out_r.t.c[0][i] == 0 && out_r.t.c[1][i] == 0 && out_r.t.c[2][i] == 0) found_tie = 1;
                if (i > 0) {
                    int lt = 0;
                    for (int d = 0; d < VN_NDIM; d++) {
                        if (out_r.t.c[d][i - 1] < out_r.t.c[d][i]) { lt = 1; break; }
                        if (out_r.t.c[d][i - 1] > out_r.t.c[d][i]) { lt = 0; break; }
                    }
                    CHECK(lt == 1);
                }
            }
            if (ti == 1) CHECK(out_r.t.n == 0);
            if (ti == 2) CHECK(found_tie == 1);
            if (ti == 3) CHECK(found_tie == 0);
        }

#ifdef _OPENMP
        vn_select_spec sel = {VN_SEL_FIXED, thr_high_rate, 0, 1000000, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
        vn_combine_spec sp_mt = {VN_COMB_INCOH_DIRECT, VN_VAR_ROW, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        vn_survivors s1, s4;
        memset(&s1, 0, sizeof s1);
        memset(&s4, 0, sizeof s4);
        omp_set_num_threads(1);
        CHECK(vn_combine_full_bank(&sp_mt, &sp, &bank, &sel, a, &s1, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_full_bank(&sp_mt, &sp, &bank, &sel, a, &s4, NULL) == VN_OK);
        check_survivors_equal(&s1, &s4, 0.0f);
#endif
    }

    vn_arena_destroy(a);
}

static void test_fftgrid2_edges(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(128u << 20, &a) == VN_OK);

    const double T_seg = 1800.0;
    const double df = 1.0 / T_seg;
    const double inv_df = 1.0 / df;

    /* Helper lambda-style verification macro against scalar twin AND independent exact ref. */
    #define VERIFY_FG2_EXACT(sp_obj, tpl_obj, N_seg) do { \
        const int64_t _n = (tpl_obj).n; \
        float *_sa = (float *)malloc((size_t)_n * sizeof(float)); \
        float *_ss = (float *)malloc((size_t)_n * sizeof(float)); \
        CHECK(_sa && _ss); \
        vn_combine_spec _ca = {VN_COMB_INCOH_DIRECT, VN_VAR_CHILD_BATCH, VN_BACKEND_AUTO, (N_seg), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}; \
        vn_combine_spec _cs = {VN_COMB_INCOH_DIRECT, VN_VAR_CHILD_BATCH, VN_BACKEND_SCALAR, (N_seg), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}; \
        CHECK(vn_combine_list(&_ca, &(sp_obj), &(tpl_obj), _sa, NULL) == VN_OK); \
        CHECK(vn_combine_list(&_cs, &(sp_obj), &(tpl_obj), _ss, NULL) == VN_OK); \
        const int64_t _rl = (int64_t)(sp_obj).n_bins + 2 * (int64_t)(sp_obj).pad_bins; \
        for (int64_t _i = 0; _i < _n; _i++) { \
            double _fb = (tpl_obj).lam[0][_i] * inv_df; \
            double _fid = floor(_fb); \
            double _ff = _fb - _fid; \
            if (_ff < 0.0) _ff = 0.0; \
            if (_ff >= 1.0) { _fid += 1.0; _ff = 0.0; } \
            int64_t _fi = (int64_t)_fid; \
            int32_t _fq = (int32_t)floor(_ff * 1073741824.0); \
            if (_fq < 0) _fq = 0; \
            if (_fq >= 1073741824) _fq = 1073741823; \
            double _fd = (tpl_obj).lam[1][_i], _fdd = (tpl_obj).lam[2][_i]; \
            float _ref = 0.0f; \
            for (int32_t _s = 0; _s < (N_seg); _s++) { \
                if (!(sp_obj).seg_active[_s]) continue; \
                double _t = (sp_obj).t_mid[_s]; \
                double _db = (_fd * _t + (0.5 * _fdd * _t) * _t) * inv_df - (sp_obj).subbin_u[_s] + 0.5; \
                double _di = floor(_db); \
                double _dfm = _db - _di; \
                if (_dfm < 0.0) _dfm = 0.0; \
                if (_dfm >= 1.0) { _di += 1.0; _dfm = 0.0; } \
                int32_t _tq = (int32_t)ceil((1.0 - _dfm) * 1073741824.0); \
                if (_tq < 1) _tq = 1; \
                if (_tq > 1073741824) _tq = 1073741824; \
                int64_t _idx = _fi + (int64_t)_di + (_fq > (_tq - 1) ? 1 : 0) - (sp_obj).k0[_s] + (int64_t)(sp_obj).pad_bins; \
                if (_idx >= 0 && _idx < _rl) _ref += (sp_obj).data[(size_t)_s * (size_t)(sp_obj).stride + (size_t)_idx]; \
            } \
            CHECK(memcmp(&_sa[_i], &_ss[_i], sizeof(float)) == 0); \
            CHECK(memcmp(&_sa[_i], &_ref, sizeof(float)) == 0); \
        } \
        free(_sa); free(_ss); \
    } while (0)

    /* (1) Path B: r8 (5..8-wide) + r4 (2..4-wide) + r1, centered-float guard boundary hits (near != 0),
     *     max_shift >= 16384 double fallback, OOB fringes, and M_act in {1, 15, 16, 17, 32, 48}. */
    {
        const int32_t Ms[] = {1, 15, 16, 17, 32, 48};
        for (int mi = 0; mi < 6; mi++) {
            size_t mk = vn_arena_mark(a);
            const int32_t N = Ms[mi];
            vn_segspectra sp = make_power_spectra(a, N, 1, 512, 16, 1, T_seg, 0.0, 0.0, 1, 9501u + (uint64_t)mi);
            if (N >= 16) sp.seg_active[7] = 0;

            /* Build 400 small classes (mean_cl ~ 4.2 < 8) mixing run lengths 1..8, exact guard boundaries,
             * and a few classes with huge fd to force max_shift >= 16384 double fallback on some buckets. */
            const int32_t n_cls_t = 360;
            int64_t n_tot = 0;
            for (int32_t c = 0; c < n_cls_t; c++) {
                int clen = (c % 5 == 0) ? (5 + (c % 4)) : (1 + (c % 4)); /* 5..8 -> r8, 1..4 -> r4/r1 */
                n_tot += clen;
            }
            vn_templates tpl;
            CHECK(vn_templates_alloc(a, n_tot, &tpl) == VN_OK);
            tpl.n = n_tot;
            int64_t p = 0;
            const double eps_grid[5] = {0.0, 1.0e-9, -1.0e-9, 5.0e-6, -5.0e-6};
            for (int32_t c = 0; c < n_cls_t; c++) {
                int clen = (c % 5 == 0) ? (5 + (c % 4)) : (1 + (c % 4));
                double fd, fdd;
                if (c < 40 && N >= 2 && fabs(sp.t_mid[1]) > 1.0) {
                    /* Force exact centered-float boundary near integer on seg 1 (triggers fg_fixup_strip16/near8). */
                    double target_db = (double)(c - 20) + eps_grid[c % 5];
                    fd = (target_db + sp.subbin_u[1] - 0.5 - 0.25) * df / sp.t_mid[1];
                    fdd = (c % 3 == 0) ? 0.0 : ((double)(c % 3) * 1.0e-15);
                } else if (c >= n_cls_t - 16) {
                    /* Force huge fd shift -> max_shift >= 16384 (triggers seg_fast == 0 double fallback). */
                    fd = ((c & 1) ? 1.0 : -1.0) * 5.0e-4;
                    fdd = 0.0;
                } else {
                    fd = -2.0e-8 + (double)c * 1.2e-10;
                    fdd = (c % 12 == 0) ? ((c & 1) ? -0.0 : 0.0) : ((double)(c % 17 - 8) * 1.5e-14);
                }
                int32_t base_bin = (c == 40) ? -10 : ((c == 41) ? 506 : (60 + (c * 11) % 380));
                for (int r = 0; r < clen; r++) {
                    tpl.lam[0][p] = ((double)(base_bin + r) + 0.25) * df;
                    tpl.lam[1][p] = fd;
                    tpl.lam[2][p] = fdd;
                    p++;
                }
            }
            VERIFY_FG2_EXACT(sp, tpl, N);

#ifdef _OPENMP
            if (N == 32) {
                float *s1 = (float *)malloc((size_t)n_tot * sizeof(float));
                float *s4 = (float *)malloc((size_t)n_tot * sizeof(float));
                CHECK(s1 && s4);
                vn_combine_spec cm = {VN_COMB_INCOH_DIRECT, VN_VAR_CHILD_BATCH, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
                omp_set_num_threads(1);
                CHECK(vn_combine_list(&cm, &sp, &tpl, s1, NULL) == VN_OK);
                omp_set_num_threads(4);
                CHECK(vn_combine_list(&cm, &sp, &tpl, s4, NULL) == VN_OK);
                CHECK(memcmp(s1, s4, (size_t)n_tot * sizeof(float)) == 0);
                free(s1); free(s4);
            }
#endif
            vn_arena_release(a, mk);
        }
    }

    /* (2) Path A: F_CHUNK = 4096 multi-chunk (fspan = 5000), non-multiple-of-8 n_cls (11),
     *     8-class centered-float seg_off near-boundary + !fast fallback, r8/r4/r1 (n_r1 >= 16),
     *     non-monotone f with all_q_eq == 1, empty class in chunk 1, OOB fringes, 1T vs 4T. */
    {
        size_t mk = vn_arena_mark(a);
        const int32_t N = 34; /* 4 full m8 strips + 2-seg tail */
        vn_segspectra sp = make_power_spectra(a, N, 1, 5200, 16, 1, T_seg, 0.0, 0.0, 1, 9601u);
        sp.seg_active[5] = 0;

        const int32_t n_cls_a = 11;
        const int32_t per_cls = 48;
        const int64_t n_tot = (int64_t)n_cls_a * per_cls;
        vn_templates tpl;
        CHECK(vn_templates_alloc(a, n_tot, &tpl) == VN_OK);
        tpl.n = n_tot;
        int64_t p = 0;
        for (int32_t c = 0; c < n_cls_a; c++) {
            double fd, fdd;
            if (c == 0) { fd = -0.0; fdd = -0.0; }
            else if (c == 1 && fabs(sp.t_mid[1]) > 1.0) {
                /* Guard boundary hit on seg 1 */
                fd = (3.0 + sp.subbin_u[1] - 0.5 - 0.5) * df / sp.t_mid[1];
                fdd = 0.0;
            } else if (c == 10) {
                /* Huge fd -> !fast fallback in Path A tail block */
                fd = 4.0e-4;
                fdd = 0.0;
            } else {
                fd = -1.0e-8 + (double)c * 2.3e-9;
                fdd = (c % 4 == 0) ? 0.0 : ((double)(c % 4) * 1.0e-14);
            }
            for (int32_t k = 0; k < per_cls; k++) {
                int32_t bin;
                if (c == 2) bin = 40 + (per_cls - 1 - k); /* descending (non-monotone!) within chunk 0 only (empty in chunk 1) */
                else if (c == 3) bin = 100 + k * 3; /* sparse r1 (n_r1 = 48 >= 16 -> AVX2 gather + tail) */
                else if (c == 4) bin = -10 + k; /* left OOB fringe */
                else if (c == 5) bin = 5170 + k; /* right OOB fringe in chunk 1 */
                else if (k < 24) bin = 200 + k; /* chunk 0: r8 runs */
                else bin = 4300 + (k - 24) + ((k & 3) == 0 ? 1 : 0); /* chunk 1: mixed r4/r1 */
                tpl.lam[0][p] = ((double)bin + 0.5) * df;
                tpl.lam[1][p] = fd;
                tpl.lam[2][p] = fdd;
                p++;
            }
        }
        VERIFY_FG2_EXACT(sp, tpl, N);

#ifdef _OPENMP
        float *s1 = (float *)malloc((size_t)n_tot * sizeof(float));
        float *s4 = (float *)malloc((size_t)n_tot * sizeof(float));
        CHECK(s1 && s4);
        vn_combine_spec cm = {VN_COMB_INCOH_DIRECT, VN_VAR_CHILD_BATCH, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        omp_set_num_threads(1);
        CHECK(vn_combine_list(&cm, &sp, &tpl, s1, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_list(&cm, &sp, &tpl, s4, NULL) == VN_OK);
        CHECK(memcmp(s1, s4, (size_t)n_tot * sizeof(float)) == 0);
        free(s1); free(s4);
#endif
        vn_arena_release(a, mk);
    }

    /* (3) Hash table (fg_ht_slot): rehash (n_cls = 2600 > 2048 -> H grows 4096 -> 8192),
     *     FG_MC_MAXB = 128 2D bucketing, and NaN/Inf safe fallback without poisoning tls_ht. */
    {
        size_t mk = vn_arena_mark(a);
        const int32_t N = 20;
        vn_segspectra sp = make_power_spectra(a, N, 1, 256, 16, 1, T_seg, 0.0, 0.0, 1, 9701u);
        const int32_t n_cls_h = 2600;
        const int64_t n_tot = (int64_t)n_cls_h * 2;
        vn_templates tpl;
        CHECK(vn_templates_alloc(a, n_tot, &tpl) == VN_OK);
        tpl.n = n_tot;
        for (int32_t c = 0; c < n_cls_h; c++) {
            double fd = -5.0e-8 + (double)c * 4.0e-11;
            double fdd = -2.0e-14 + (double)(c % 25) * 1.7e-15;
            int32_t bin = 30 + (c % 180);
            for (int r = 0; r < 2; r++) {
                int64_t idx = (int64_t)c * 2 + r;
                tpl.lam[0][idx] = ((double)(bin + r) + 0.125) * df;
                tpl.lam[1][idx] = fd;
                tpl.lam[2][idx] = fdd;
            }
        }
        VERIFY_FG2_EXACT(sp, tpl, N);

        /* Inject NaN/Inf in fd and fdd: must not crash or poison tls_ht on subsequent valid call. */
        vn_templates tbad;
        CHECK(vn_templates_alloc(a, 16, &tbad) == VN_OK);
        tbad.n = 16;
        for (int64_t i = 0; i < 16; i++) {
            tbad.lam[0][i] = (40.0 + (double)i) * df;
            tbad.lam[1][i] = (i == 7) ? NAN : ((i == 11) ? INFINITY : 1.0e-9 * (double)i);
            tbad.lam[2][i] = (i == 9) ? -INFINITY : 0.0;
        }
        float out_bad[16];
        vn_combine_spec ca = {VN_COMB_INCOH_DIRECT, VN_VAR_CHILD_BATCH, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        CHECK(vn_combine_list(&ca, &sp, &tbad, out_bad, NULL) == VN_OK);
        /* Verify subsequent valid call still gives exact bit-for-bit results (tls_ht clean). */
        VERIFY_FG2_EXACT(sp, tpl, N);

        /* Regression test: !all_q_eq batch poisoning TLS ord_fq, followed by all_q_eq==1 scalar batch with fq0_i != 0. */
        vn_templates tmix;
        CHECK(vn_templates_alloc(a, 64, &tmix) == VN_OK);
        tmix.n = 64;
        for (int64_t i = 0; i < 64; i++) {
            tmix.lam[0][i] = (40.0 + (double)i + (double)(i % 7) * 0.13) * df;
            tmix.lam[1][i] = (double)(i % 4) * 1.0e-9;
            tmix.lam[2][i] = 0.0;
        }
        VERIFY_FG2_EXACT(sp, tmix, N);
        for (int64_t i = 0; i < 64; i++) {
            tmix.lam[0][i] = (40.0 + (double)i + 0.625) * df; /* constant non-zero fq across all 64 */
        }
        VERIFY_FG2_EXACT(sp, tmix, N);
        vn_arena_release(a, mk);
    }

    #undef VERIFY_FG2_EXACT
    vn_arena_destroy(a);
}

int main(void) {
    test_incoh_direct();
    test_fftgrid_child_batch_edges();
    test_fftgrid_full_bank_edges();
    test_fftgrid2_edges();
    test_incoh_tree();
    test_coh_segcomb_and_direct();
    test_xfft_and_coh_direct_avx2();
    test_maxplus();
    test_maxplus_tiled_and_multislab();
    test_maxplus_cohhmm_g4();
    test_maxplus_vit_s0();
    test_abi3_bank_column();
    test_lever5_k0_and_3d_modes();
    test_incoh_tree_pos_fd_and_cs_fdd();
    test_validation();
    printf("test_combine: %d checks, %d failed\n", n_check, n_fail);
    return n_fail ? 1 : 0;
}
