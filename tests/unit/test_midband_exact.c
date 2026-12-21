/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Mid-band combiner unit tests (helpers copied from test_combine.c):
 *   - exactness vs naive references across R, L, G, delta, J, wraps
 *   - AVX2 vs scalar agreement (and built against both libvernier.so and libvernier_scalar.so)
 *   - 1 vs 4 threads bit-identical outputs
 *   - max-plus traceback verification (J = 0 symmetric/asymmetric, J = 1 glitch recovery)
 *   - counter accounting and invalid-argument safety */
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


/* K2 MIDBAND: FFT-grid full-bank INCOH_DIRECT (ss_chain stage 0) after the L1 k-tiling / per-task row bases /
 * wide c1 blocks / pairs for M_act > 256 change: AVX2 (AUTO) vs SCALAR backend bit for bit, and vs a naive
 * left-to-right reference sum for n_col == 1, across M_act around the old pair limit (256), c1 counts around the
 * block sizes, fringes, threshold ties (in / out), zero survivors, 1 vs 4 threads. */
static float naive_sum(const vn_segspectra *sp, const vn_bank_tile *bank, int32_t c0, int32_t c1, int32_t c2) {
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    double f = bank->origin[0] + (double)c0 * bank->gen[0][0];
    double fd = bank->origin[1] + (double)c1 * bank->gen[1][1];
    double fdd = bank->origin[2] + (double)c2 * bank->gen[2][2];
    double df = 1.0 / (sp->T_seg * (double)sp->P);
    float s = 0.0f;
    for (int32_t m = 0; m < sp->n_seg; m++) {
        if (!sp->seg_active[m]) continue;
        double t = sp->t_mid[m];
        double nu = f + fd * t + 0.5 * fdd * t * t;
        int64_t idx = (int64_t)floor(nu * (1.0 / df) - sp->subbin_u[m] + 0.5) - sp->k0[m] + sp->pad_bins;
        if (idx >= 0 && idx < row_len) s += sp->data[(size_t)m * (size_t)sp->stride + (size_t)idx];
    }
    return s;
}

static void run_case(vn_arena *a, int32_t N, int32_t n_col, int32_t n_bins, int32_t n_c1, int32_t n_c2,
                     double gfd, uint64_t seed) {
    const double T_seg = 1000.0;
    const double df = 1.0 / T_seg;
    const int32_t pad = 16;
    vn_segspectra sp = make_power_spectra(a, N, n_col, n_bins, pad, 1, T_seg, -2.0e-8, 4.0e-8, 1, seed);
    if (N >= 13) { sp.seg_active[N / 3] = 0; sp.seg_active[N - 2] = 0; }
    vn_bank_tile bank;
    memset(&bank, 0, sizeof bank);
    bank.kind = VN_BANK_FFTGRID;
    bank.ndim = 3;
    bank.shift_id = 11u;
    bank.origin[0] = 0.5 * (double)n_bins * df;
    bank.gen[0][0] = df;
    bank.gen[1][1] = gfd;
    bank.gen[2][2] = 5.0e-16;
    bank.lo[0] = -n_bins / 2 - 9; bank.hi[0] = n_bins / 2 + 11;   /* fringes on both sides */
    bank.lo[1] = -n_c1 / 3;       bank.hi[1] = bank.lo[1] + n_c1;
    bank.lo[2] = -(n_c2 / 2);     bank.hi[2] = bank.lo[2] + n_c2;
    int32_t M_act = 0;
    for (int32_t s = 0; s < N; s++) M_act += sp.seg_active[s];
    float thr_rate = (float)(4.0 * (double)M_act + 1.8 * sqrt(8.0 * (double)M_act));
    /* exact tie at a template in the interior of the block structure */
    float sum_tie = naive_sum(&sp, &bank, 3, bank.lo[1] + n_c1 / 2, bank.lo[2]);
    const float gs = 1.0f - VN_THRESH_GUARD;
    float x_in = sum_tie / gs;
    while (x_in * gs > sum_tie) x_in = nextafterf(x_in, -INFINITY);
    float x_out = x_in;
    while (x_out * gs <= sum_tie) x_out = nextafterf(x_out, INFINITY);
    const float thrs[4] = {thr_rate, 1.0e9f, x_in, x_out};
    for (int ti = 0; ti < 4; ti++) {
        vn_select_spec sel = {VN_SEL_FIXED, thrs[ti], 0, 100000000, 0, 0, 0, VN_OVF_DECLARE, {0, 0, 0, 0}, 0, 0.0};
        vn_combine_spec c_auto = {VN_COMB_INCOH_DIRECT, VN_VAR_BLK64, VN_BACKEND_AUTO, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        vn_combine_spec c_scal = {VN_COMB_INCOH_DIRECT, VN_VAR_ROW, VN_BACKEND_SCALAR, N, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        vn_survivors oa, os;
        memset(&oa, 0, sizeof oa);
        memset(&os, 0, sizeof os);
#ifdef _OPENMP
        omp_set_num_threads(1);
#endif
        CHECK(vn_combine_full_bank(&c_auto, &sp, &bank, &sel, a, &oa, NULL) == VN_OK);
        CHECK(vn_combine_full_bank(&c_scal, &sp, &bank, &sel, a, &os, NULL) == VN_OK);
        check_survivors_equal(&oa, &os, 0.0f);
        if (ti == 1) CHECK(oa.t.n == 0);
        if (ti >= 2 || n_col == 1) {
            int found = 0;
            for (int64_t i = 0; i < oa.t.n; i++) {
                if (oa.t.c[0][i] == 3 && oa.t.c[1][i] == bank.lo[1] + n_c1 / 2 && oa.t.c[2][i] == bank.lo[2]) found = 1;
                if (n_col == 1 && (i % 97) == 0) {
                    CHECK(oa.stat[i] == naive_sum(&sp, &bank, oa.t.c[0][i], oa.t.c[1][i], oa.t.c[2][i]));
                }
            }
            if (ti == 2 && n_col == 1) CHECK(found == 1);
            if (ti == 3 && n_col == 1) CHECK(found == 0);
        }
        if (n_col == 1 && ti == 0) {
            /* full naive count at the rate threshold */
            int64_t cnt = 0;
            const float eff = thrs[0] * gs;
            for (int32_t c2 = bank.lo[2]; c2 < bank.hi[2]; c2++)
                for (int32_t c1 = bank.lo[1]; c1 < bank.hi[1]; c1++)
                    for (int32_t c0 = bank.lo[0]; c0 < bank.hi[0]; c0++)
                        if (naive_sum(&sp, &bank, c0, c1, c2) >= eff) cnt++;
            CHECK(cnt == oa.t.n);
            CHECK(cnt > 0);
        }
#ifdef _OPENMP
        if (ti == 0) {
            vn_survivors o4;
            memset(&o4, 0, sizeof o4);
            omp_set_num_threads(4);
            CHECK(vn_combine_full_bank(&c_auto, &sp, &bank, &sel, a, &o4, NULL) == VN_OK);
            check_survivors_equal(&oa, &o4, 0.0f);
            omp_set_num_threads(1);
        }
#endif
    }
}

int main(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(512u << 20, &a) == VN_OK);
    const int32_t Ns[] = {2, 9, 37, 105, 256, 257, 300, 349};
    const int32_t c1s[] = {1, 3, 17, 33, 64, 70};
    uint64_t seed = 424242u;
    for (size_t i = 0; i < sizeof Ns / sizeof Ns[0]; i++) {
        for (size_t j = 0; j < sizeof c1s / sizeof c1s[0]; j++) {
            size_t mark = vn_arena_mark(a);
            /* bin shifts per c1 step: 2e-9 x 1000 s x N/2 / 1e-3 Hz ~ N/1000 bins at the edge segments */
            run_case(a, Ns[i], 1, 700, c1s[j], 2, 2.0e-9, seed++);
            vn_arena_release(a, mark);
            mark = vn_arena_mark(a);
            run_case(a, Ns[i], 3, 333, c1s[j], 1, 7.0e-9, seed++);
            vn_arena_release(a, mark);
        }
    }
    vn_arena_destroy(a);
    printf("test_midband_exact: %d checks, %d failures\n", n_check, n_fail);
    return n_fail ? 1 : 0;
}
