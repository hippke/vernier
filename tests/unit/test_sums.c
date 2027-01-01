/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Unit tests for SUMS optimisations (INCOH_DIRECT non-integer stride, child_batch, integer stride; INCOH_TREE). */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _OPENMP
#include <omp.h>
#endif

#include "vernier.h"
#include "../../src/combine/combine_internal.h" /* executed-track centre: vn_incoh_tree_fexec_init / vn_tree_fexec_shift */

static int n_fail = 0, n_check = 0;
#define CHECK(cond)                                                                    \
    do {                                                                               \
        n_check++;                                                                     \
        if (!(cond)) {                                                                 \
            n_fail++;                                                                  \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);            \
        }                                                                              \
    } while (0)

static float rng_chi2_4(const vn_rng_stream *rng, uint64_t idx) {
    double u1 = vn_rng_u01(rng, 2 * idx) + 1.0e-12;
    double u2 = vn_rng_u01(rng, 2 * idx + 1) + 1.0e-12;
    return (float)(-2.0 * (log(u1) + log(u2)));
}

static vn_segspectra make_power_sp(vn_arena *a, int32_t n_seg, int32_t n_col, int32_t n_bins, int32_t pad_bins,
                                   int32_t P, double T_seg, double cfd0, double cdfd, int use_subbin, int64_t k0_base,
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
        sp.k0[s] = k0_base + (s % 5) - 2;
        sp.seg_active[s] = 1;
    }
    for (int32_t c = 0; c < n_col; c++) {
        sp.col_fd[c] = cfd0 + (double)c * cdfd;
        sp.col_fdd[c] = 0.0;
    }
    for (size_t i = 0; i < ntot; i++) sp.data[i] = rng_chi2_4(&rng, (uint64_t)i);
    return sp;
}

static void check_surv_bit_equal(const vn_survivors *a, const vn_survivors *b) {
    CHECK(a->t.n == b->t.n);
    if (a->t.n != b->t.n) return;
    for (int64_t i = 0; i < a->t.n; i++) {
        for (int d = 0; d < VN_NDIM; d++) CHECK(a->t.c[d][i] == b->t.c[d][i]);
        CHECK(a->stat[i] == b->stat[i]);
    }
}

static void test_nonint_stride(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(128u << 20, &a) == VN_OK);

    const double alphas[] = {1.0804138438593487, 1.3719, 0.7311, 2.6137};
    const int32_t Ns[] = {1, 2, 3, 4, 5, 8, 9, 25, 38};
    const int n_alpha = (int)(sizeof(alphas) / sizeof(alphas[0]));
    const int n_N = (int)(sizeof(Ns) / sizeof(Ns[0]));

    for (int ia = 0; ia < n_alpha; ia++) {
        double alpha = alphas[ia];
        for (int iN = 0; iN < n_N; iN++) {
            int32_t N = Ns[iN];
            size_t mark = vn_arena_mark(a);
            const int32_t n_col = 5, n_bins = 2600, pad = 12, P = 2;
            const double T_seg = 1000.0;
            const double df = 1.0 / ((double)P * T_seg);
            vn_segspectra sp = make_power_sp(a, N, n_col, n_bins, pad, P, T_seg, -2.0e-8, 1.0e-8, (ia & 1), 100,
                                             (uint64_t)(500 + ia * 31 + iN));
            if (N >= 9) sp.seg_active[3] = 0;

            vn_bank_tile bank;
            memset(&bank, 0, sizeof bank);
            bank.kind = (ia % 2 == 0) ? VN_BANK_A3STAR : VN_BANK_FFTGRID;
            bank.ndim = 3;
            int32_t c0_step = (bank.kind == VN_BANK_A3STAR) ? 2 : 1;
            bank.gen[0][0] = (alpha * df) / (double)c0_step;
            bank.gen[1][1] = -1.5e-9;
            bank.gen[2][2] = 4.0e-14;
            /* Start slightly before bin 0 so left fringe is exercised, and span past row_len for right fringe! */
            bank.origin[0] = (100.0 - 20.0) * df;
            bank.origin[1] = -1.2e-8;
            bank.origin[2] = 0.0;
            bank.shift[0] = 0.37123456;
            bank.shift[1] = 0.19;
            bank.shift[2] = -0.23;
            int32_t nk_try = (int32_t)((double)(n_bins + 60) / alpha);
            if (nk_try > 2600) nk_try = 2600;
            bank.lo[0] = 0;
            bank.hi[0] = nk_try * c0_step;
            bank.lo[1] = 0;
            bank.hi[1] = 4;
            bank.lo[2] = 0;
            bank.hi[2] = 2;
            bank.shift_id = 123;

            int32_t M_act = 0;
            for (int32_t s = 0; s < N; s++) M_act += sp.seg_active[s] ? 1 : 0;

            vn_select_spec sel;
            memset(&sel, 0, sizeof sel);
            sel.x = 4.0f * (float)M_act + 2.8f * sqrtf(8.0f * (float)M_act);
            float thr = sel.x * (1.0f - VN_THRESH_GUARD);

            /* Naive reference. */
            int64_t row_len = (int64_t)n_bins + 2 * (int64_t)pad;
            int64_t ref_n = 0;
            uint64_t ref_tpl = 0;
            double ref_sum = 0.0;
            for (int32_t c2 = bank.lo[2]; c2 < bank.hi[2]; c2++) {
                for (int32_t c1 = bank.lo[1]; c1 < bank.hi[1]; c1++) {
                    if (bank.kind == VN_BANK_A3STAR && ((c1 & 1) != (c2 & 1))) continue;
                    int32_t c0_lo = bank.lo[0], c0_hi = bank.hi[0] - 1;
                    if (c0_step == 2) {
                        if ((c0_lo & 1) != (c1 & 1)) c0_lo++;
                        if ((c0_hi & 1) != (c1 & 1)) c0_hi--;
                    }
                    double fd = bank.origin[1] + bank.gen[1][1] * ((double)c1 + bank.shift[1]);
                    double fdd = bank.origin[2] + bank.gen[2][2] * ((double)c2 + bank.shift[2]);
                    for (int32_t c0 = c0_lo; c0 <= c0_hi; c0 += c0_step) {
                        ref_tpl++;
                        double f = bank.origin[0] + bank.gen[0][0] * ((double)c0 + bank.shift[0]);
                        float sum = 0.0f;
                        for (int32_t s = 0; s < N; s++) {
                            if (!sp.seg_active[s]) continue;
                            double t = sp.t_mid[s];
                            int32_t ci = (int32_t)floor(((fd + fdd * t) - sp.col_fd[0]) / 1.0e-8 + 0.5);
                            if (ci < 0) ci = 0;
                            if (ci >= n_col) ci = n_col - 1;
                            double nu = f + fd * t + 0.5 * fdd * t * t;
                            int64_t idx = (int64_t)floor(nu / df - sp.subbin_u[s] + 0.5) - sp.k0[s] + pad;
                            if (idx >= 0 && idx < row_len)
                                sum += sp.data[((size_t)s * (size_t)n_col + (size_t)ci) * (size_t)sp.stride +
                                               (size_t)idx];
                        }
                        if (sum >= thr) {
                            ref_n++;
                            ref_sum += (double)sum;
                        }
                    }
                }
            }
            CHECK(ref_n > 0);

            vn_combine_spec spec;
            memset(&spec, 0, sizeof spec);
            spec.kind = VN_COMB_INCOH_DIRECT;
            spec.variant = VN_VAR_BCC;
            spec.N = N;

            vn_survivors out_avx, out_scal;
            memset(&out_avx, 0, sizeof out_avx);
            memset(&out_scal, 0, sizeof out_scal);
            vn_counters cnt_avx, cnt_scal;
            vn_counters_zero(&cnt_avx);
            vn_counters_zero(&cnt_scal);

            spec.backend = VN_BACKEND_AUTO;
            CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &out_avx, &cnt_avx) == VN_OK);
            spec.backend = VN_BACKEND_SCALAR;
            CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &out_scal, &cnt_scal) == VN_OK);

            CHECK(cnt_avx.u[VN_U_TEMPLATE] == ref_tpl);
            CHECK(cnt_avx.u[VN_U_SUM_TERM] == ref_tpl * (uint64_t)M_act);
            CHECK(out_avx.t.n == ref_n);
            double got_sum = 0.0;
            for (int64_t i = 0; i < out_avx.t.n; i++) got_sum += (double)out_avx.stat[i];
            CHECK(fabs(got_sum - ref_sum) <= 1.0e-3 * (double)ref_n + 1.0e-4);
            check_surv_bit_equal(&out_avx, &out_scal);

#ifdef _OPENMP
            if (N == 25 && ia == 0) {
                vn_survivors s1, s4;
                memset(&s1, 0, sizeof s1);
                memset(&s4, 0, sizeof s4);
                spec.backend = VN_BACKEND_AUTO;
                omp_set_num_threads(1);
                CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s1, NULL) == VN_OK);
                omp_set_num_threads(4);
                CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s4, NULL) == VN_OK);
                check_surv_bit_equal(&s1, &s4);
            }
#endif
            vn_arena_release(a, mark);
        }
    }

    vn_arena_destroy(a);
}

static void test_child_batch(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);

    const int32_t N = 137, n_col = 5, n_bins = 1024, pad = 16, P = 2;
    const double T_seg = 5668.0;
    const double df = 1.0 / ((double)P * T_seg);
    vn_segspectra sp = make_power_sp(a, N, n_col, n_bins, pad, P, T_seg, -2.0e-8, 1.0e-8, 1, 50, 999);
    sp.seg_active[7] = 0;
    sp.seg_active[50] = 0;
    const int32_t M_act = N - 2;

    /* Test 5 scenarios: (0) giant single class non-integer f + OOB edges;
     * (1) integer-offset class (all_q_eq == 1);
     * (2) mixed multi-class with singletons and large classes (> VN_CHILD_TILE);
     * (3) sorted dense+sparse mixed with odd tail (clen % 8 != 0);
     * (4) wide unsorted span (> 65536 bins) hitting unsorted dense/sparse verification. */
    for (int mode = 0; mode < 5; mode++) {
        int64_t nt = (mode == 0) ? 2600 : (mode == 1 ? 300 : (mode == 2 ? 2400 : (mode == 3 ? 131 : 93)));
        double *lf = (double *)malloc((size_t)nt * sizeof(double));
        double *lfd = (double *)malloc((size_t)nt * sizeof(double));
        double *lfdd = (double *)malloc((size_t)nt * sizeof(double));
        vn_rng_stream rng = vn_rng_stream_make((uint64_t)(700 + mode), 0, 0, VN_RNG_TEST, 0);
        for (int64_t i = 0; i < nt; i++) {
            double u = vn_rng_u01(&rng, (uint64_t)i);
            if (mode == 0) {
                /* Span from -25 to n_bins + 25 bins around k0=50 to exercise OOB segments too. */
                lf[i] = (25.0 + u * (double)(n_bins + 50)) * df;
                lfd[i] = -5.0e-9;
                lfdd[i] = 1.0e-15;
            } else if (mode == 1) {
                int64_t q = (i * 3) % (n_bins - 40);
                lf[i] = (70.0 + (double)q + 0.25) * df;
                lfd[i] = 0.0;
                lfdd[i] = 0.0;
            } else if (mode == 2) {
                int cls = (i < 10) ? (int)i : (i < 30 ? 10 + (int)(i % 3) : 100);
                lf[i] = (60.0 + u * (double)(n_bins - 40)) * df;
                lfd[i] = -1.5e-8 + (double)(cls % 5) * 4.0e-9;
                lfdd[i] = (cls % 2) * 1.0e-15;
            } else if (mode == 3) {
                /* Already sorted, alternating dense runs (step 0.5 bin) and sparse jumps (+20 bins). */
                double pos = (i < 64) ? (80.0 + 0.37 * (double)i) : (120.0 + 18.0 * (double)(i - 64) + 0.19 * (double)(i & 7));
                lf[i] = pos * df;
                lfd[i] = -3.0e-9;
                lfdd[i] = 0.0;
            } else {
                /* Unsorted with span > 65536 (includes out-of-range bin + dense cluster). */
                double pos = (i == 0) ? 70000.0 : (i < 40 ? (100.0 + (double)(i & 3) + 0.13 * (double)i) : (150.0 + u * 800.0));
                lf[i] = pos * df;
                lfd[i] = -2.0e-9;
                lfdd[i] = 5.0e-16;
            }
        }
        vn_templates tpl;
        memset(&tpl, 0, sizeof tpl);
        tpl.n = tpl.cap = nt;
        tpl.lam[0] = lf;
        tpl.lam[1] = lfd;
        tpl.lam[2] = lfdd;

        float *s_ref = (float *)calloc((size_t)nt, sizeof(float));
        float *s_avx = (float *)calloc((size_t)nt, sizeof(float));
        float *s_scal = (float *)calloc((size_t)nt, sizeof(float));

        vn_combine_spec sp_ref, sp_avx, sp_scal;
        memset(&sp_ref, 0, sizeof sp_ref);
        sp_ref.kind = VN_COMB_INCOH_DIRECT;
        sp_ref.variant = VN_VAR_ROW; /* unbatched exact scalar reference */
        sp_ref.backend = VN_BACKEND_SCALAR;
        sp_ref.N = N;

        sp_avx = sp_ref;
        sp_avx.variant = VN_VAR_CHILD_BATCH;
        sp_avx.backend = VN_BACKEND_AUTO;

        sp_scal = sp_avx;
        sp_scal.backend = VN_BACKEND_SCALAR;

        vn_counters c_ref, c_avx, c_scal;
        vn_counters_zero(&c_ref);
        vn_counters_zero(&c_avx);
        vn_counters_zero(&c_scal);

        CHECK(vn_combine_list(&sp_ref, &sp, &tpl, s_ref, &c_ref) == VN_OK);
        CHECK(vn_combine_list(&sp_avx, &sp, &tpl, s_avx, &c_avx) == VN_OK);
        CHECK(vn_combine_list(&sp_scal, &sp, &tpl, s_scal, &c_scal) == VN_OK);

        CHECK(c_avx.u[VN_U_TEMPLATE] == (uint64_t)nt);
        CHECK(c_avx.u[VN_U_SUM_TERM] == (uint64_t)nt * (uint64_t)M_act);
        for (int64_t i = 0; i < nt; i++) {
            CHECK(s_avx[i] == s_scal[i]);
            CHECK(fabsf(s_avx[i] - s_ref[i]) <= 1.0e-4f * (fabsf(s_ref[i]) + 1.0f));
        }

#ifdef _OPENMP
        if (mode == 0) {
            float *s1 = (float *)calloc((size_t)nt, sizeof(float));
            float *s4 = (float *)calloc((size_t)nt, sizeof(float));
            omp_set_num_threads(1);
            CHECK(vn_combine_list(&sp_avx, &sp, &tpl, s1, NULL) == VN_OK);
            omp_set_num_threads(4);
            CHECK(vn_combine_list(&sp_avx, &sp, &tpl, s4, NULL) == VN_OK);
            for (int64_t i = 0; i < nt; i++) CHECK(s1[i] == s4[i]);
            free(s1);
            free(s4);
        }
#endif
        free(s_ref);
        free(s_avx);
        free(s_scal);
        free(lf);
        free(lfd);
        free(lfdd);
    }

    /* Right-edge zero-pad stress test: pad_bins == 0, templates right up to row_len - 1 (both all_q_eq=1 and 0). */
    {
        const int32_t N2 = 13; /* 8 + 4 + 1 segments */
        const int32_t nb2 = 128;
        vn_segspectra sp2 = make_power_sp(a, N2, 1, nb2, 0, P, T_seg, 0.0, 1.0e-8, 0, 1, 911);
        for (int32_t s = 0; s < N2; s++) sp2.k0[s] = 0;
        for (int allq = 0; allq < 2; allq++) {
            const int64_t nt2 = 37;
            double lf2[37], lfd2[37], lfdd2[37];
            for (int64_t i = 0; i < nt2; i++) {
                double frac = allq ? 0.0 : (0.17 * (double)(i % 5));
                lf2[i] = ((double)(nb2 - 16 + (i % 16)) + frac) * df;
                lfd2[i] = 0.0;
                lfdd2[i] = 0.0;
            }
            vn_templates tpl2;
            memset(&tpl2, 0, sizeof tpl2);
            tpl2.n = tpl2.cap = nt2;
            tpl2.lam[0] = lf2;
            tpl2.lam[1] = lfd2;
            tpl2.lam[2] = lfdd2;
            float r_ref[37], r_avx[37], r_sc[37];
            vn_combine_spec sref, savx, ssc;
            memset(&sref, 0, sizeof sref);
            sref.kind = VN_COMB_INCOH_DIRECT;
            sref.variant = VN_VAR_ROW;
            sref.backend = VN_BACKEND_SCALAR;
            sref.N = N2;
            savx = sref; savx.variant = VN_VAR_CHILD_BATCH; savx.backend = VN_BACKEND_AUTO;
            ssc = savx;  ssc.backend = VN_BACKEND_SCALAR;
            CHECK(vn_combine_list(&sref, &sp2, &tpl2, r_ref, NULL) == VN_OK);
            CHECK(vn_combine_list(&savx, &sp2, &tpl2, r_avx, NULL) == VN_OK);
            CHECK(vn_combine_list(&ssc, &sp2, &tpl2, r_sc, NULL) == VN_OK);
            for (int64_t i = 0; i < nt2; i++) {
                CHECK(r_avx[i] == r_sc[i]);
                CHECK(fabsf(r_avx[i] - r_ref[i]) <= 1.0e-4f * (fabsf(r_ref[i]) + 1.0f));
            }
        }
    }

    vn_arena_destroy(a);
}

static void test_incoh_tree(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(256u << 20, &a) == VN_OK);

    /* Test cases: {L, G_inc, M_s, TF, n_fd, centered_tmid, use_box} */
    const int cases[][7] = {
        {0, 2, 0, 64,   3, 0, 0},
        {1, 1, 0, 64,   2, 0, 0},
        {1, 2, 0, 64,   2, 1, 0},
        {2, 1, 0, 128,  5, 0, 0},
        {2, 2, 0, 128,  4, 1, 1},
        {6, 1, 0, 2048, 70, 0, 0},
        {6, 2, 0, 2048, 65, 1, 1},
        {7, 1, 0, 4096, 132, 1, 0},
        {8, 1, 0, 4096, 260, 0, 0},
        {10, 1, 0, 4096, 1026, 0, 0}, /* exercises split_b=2 */
        {4, 2, 1, 64,   18, 1, 1},    /* CS-FDMT M_s=1 with mid_slope + box */
        {6, 1, 2, 2048, 66, 0, 0},    /* CS-FDMT M_s=2 */
    };
    const int n_cases = (int)(sizeof(cases) / sizeof(cases[0]));

    for (int ic = 0; ic < n_cases; ic++) {
        int32_t L = cases[ic][0], G_inc = cases[ic][1], M_s = cases[ic][2], TF = cases[ic][3];
        int32_t n_fd = cases[ic][4], centered = cases[ic][5], use_box = cases[ic][6];
        int32_t M_tree = 1 << L;
        int32_t M_seg = M_tree * G_inc;
        int32_t Nf = (L >= 10) ? 1400 : 1200;
        int32_t pad = 32;
        int32_t n_bins = Nf + 64;
        int32_t P = 2;
        double T_seg = 1000.0;
        double df = 1.0 / ((double)P * T_seg);
        double dt_leaf = (double)G_inc * T_seg;

        size_t mark = vn_arena_mark(a);
        vn_segspectra sp = make_power_sp(a, M_seg, 1, n_bins, pad, P, T_seg, 0.0, 1.0e-8, 0, 0, (uint64_t)(2000 + ic));
        for (int32_t s = 0; s < M_seg; s++) {
            int32_t leaf = s / G_inc;
            sp.t_mid[s] = centered ? (((double)leaf - 0.51 * (double)(M_tree - 1)) * dt_leaf) : ((double)leaf * dt_leaf);
            sp.k0[s] = 0;
        }
        if (M_seg >= 8) sp.seg_active[M_seg - 1] = 0;

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_RECT_FMEAN;
        bank.ndim = 3;
        bank.gen[0][0] = df;
        bank.gen[1][1] = -df / (double)(M_tree > 1 ? (M_tree - 1) : 1) / dt_leaf;
        bank.gen[2][2] = (M_s > 0) ? (4.0 * df / ((double)M_tree * dt_leaf * (double)M_tree * dt_leaf)) : 0.0;
        bank.origin[0] = 20.0 * df;
        bank.lo[0] = 0;
        bank.hi[0] = Nf;
        bank.lo[1] = -1;
        bank.hi[1] = -1 + n_fd;
        bank.lo[2] = 0;
        bank.hi[2] = (M_s > 0) ? (2 * M_s + 2) : 1;
        bank.shift_id = 77;

        int32_t M_act = 0;
        for (int32_t s = 0; s < M_seg; s++) M_act += sp.seg_active[s] ? 1 : 0;

        /* Plant a bright synthetic track at c1 = 0, c2 = M_s (exact match to INCOH_DIRECT for FDMT & CS-FDMT). */
        int32_t inj_c0 = Nf / 2, inj_c1 = 0, inj_c2 = M_s;
        double lam_inj[VN_NPHYS];
        lam_inj[0] = bank.origin[0] + bank.gen[0][0] * (double)inj_c0;
        lam_inj[1] = bank.origin[1] + bank.gen[1][1] * (double)inj_c1;
        lam_inj[2] = bank.origin[2] + bank.gen[2][2] * (double)inj_c2;
        for (int32_t s = 0; s < M_seg; s++) {
            if (!sp.seg_active[s]) continue;
            double t = sp.t_mid[s];
            double nu = lam_inj[0] + lam_inj[1] * t + 0.5 * lam_inj[2] * t * t;
            int64_t idx = (int64_t)floor(nu / df + 0.5) + pad;
            if (idx >= 0 && idx < (int64_t)n_bins + 2 * (int64_t)pad) {
                sp.data[(size_t)s * (size_t)sp.stride + (size_t)idx] += 25.0f;
            }
        }

        vn_select_spec sel;
        memset(&sel, 0, sizeof sel);
        sel.x = 4.0f * (float)M_act + 3.2f * sqrtf(8.0f * (float)M_act);

        vn_box box;
        vn_tile_geom tile;
        memset(&box, 0, sizeof box);
        memset(&tile, 0, sizeof tile);
        const vn_box *pbox = NULL;
        const vn_tile_geom *ptile = NULL;
        if (use_box) {
            box.f[0] = bank.origin[0] + 50.0 * df;
            box.f[1] = bank.origin[0] + (double)(Nf - 50) * df;
            box.fd[0] = -1.0;
            box.fd[1] = 1.0;
            box.fdd[0] = -1.0;
            box.fdd[1] = 1.0;
            tile.f[0] = box.f[0];
            tile.f[1] = box.f[1];
            tile.fd[0] = -1.0;
            tile.fd[1] = 1.0;
            tile.fdd[0] = -1.0;
            tile.fdd[1] = 1.0;
            pbox = &box;
            ptile = &tile;
        }

        vn_combine_spec spec;
        memset(&spec, 0, sizeof spec);
        spec.kind = VN_COMB_INCOH_TREE;
        spec.variant = (M_s > 0) ? VN_VAR_CS_FDMT : VN_VAR_FDMT;
        spec.N = M_seg;
        spec.tree_L = L;
        spec.tree_G_inc = G_inc;
        spec.tree_Ms = M_s;
        spec.tree_TF = TF;

        vn_survivors s_avx, s_scal;
        memset(&s_avx, 0, sizeof s_avx);
        memset(&s_scal, 0, sizeof s_scal);
        vn_counters c_avx, c_scal;
        vn_counters_zero(&c_avx);
        vn_counters_zero(&c_scal);

        spec.backend = VN_BACKEND_AUTO;
        CHECK(vn_combine_full_bank_x(&spec, &sp, &bank, pbox, ptile, &sel, a, &s_avx, &c_avx) == VN_OK);
        spec.backend = VN_BACKEND_SCALAR;
        CHECK(vn_combine_full_bank_x(&spec, &sp, &bank, pbox, ptile, &sel, a, &s_scal, &c_scal) == VN_OK);

        CHECK(s_avx.t.n > 0);
        CHECK(c_avx.u[VN_U_TEMPLATE] == c_scal.u[VN_U_TEMPLATE]);
        CHECK(c_avx.u[VN_U_TREE_NODE] == c_scal.u[VN_U_TREE_NODE]);
        check_surv_bit_equal(&s_avx, &s_scal);

        /* Cross-check recovered injected template stat against INCOH_DIRECT list evaluation! */
        int found_inj = 0;
        for (int64_t i = 0; i < s_avx.t.n; i++) {
            if (s_avx.t.c[0][i] == inj_c0 && s_avx.t.c[1][i] == inj_c1 && s_avx.t.c[2][i] == inj_c2) {
                found_inj = 1;
                double lf = s_avx.t.lam[0][i], lfd = s_avx.t.lam[1][i], lfdd = s_avx.t.lam[2][i];
                vn_templates qt;
                memset(&qt, 0, sizeof qt);
                qt.n = qt.cap = 1;
                qt.lam[0] = &lf;
                qt.lam[1] = &lfd;
                qt.lam[2] = &lfdd;
                vn_combine_spec dspec;
                memset(&dspec, 0, sizeof dspec);
                dspec.kind = VN_COMB_INCOH_DIRECT;
                dspec.variant = VN_VAR_ROW;
                dspec.backend = VN_BACKEND_SCALAR;
                dspec.N = M_seg;
                float direct_val = 0.0f;
                CHECK(vn_combine_list(&dspec, &sp, &qt, &direct_val, NULL) == VN_OK);
                CHECK(fabsf(s_avx.stat[i] - direct_val) <= 1.0e-3f * (fabsf(direct_val) + 1.0f));
                break;
            }
        }
        CHECK(found_inj == 1);

#ifdef _OPENMP
        if (L == 2 || L == 6 || L == 10 || M_s == 1) {
            vn_survivors s1, s4, s8;
            memset(&s1, 0, sizeof s1);
            memset(&s4, 0, sizeof s4);
            memset(&s8, 0, sizeof s8);
            vn_counters c1, c8;
            vn_counters_zero(&c1);
            vn_counters_zero(&c8);
            spec.backend = VN_BACKEND_AUTO;
            omp_set_num_threads(1);
            CHECK(vn_combine_full_bank_x(&spec, &sp, &bank, pbox, ptile, &sel, a, &s1, &c1) == VN_OK);
            omp_set_num_threads(4);
            CHECK(vn_combine_full_bank_x(&spec, &sp, &bank, pbox, ptile, &sel, a, &s4, NULL) == VN_OK);
            omp_set_num_threads(8);
            CHECK(vn_combine_full_bank_x(&spec, &sp, &bank, pbox, ptile, &sel, a, &s8, &c8) == VN_OK);
            check_surv_bit_equal(&s1, &s4);
            check_surv_bit_equal(&s1, &s8);
            CHECK(c1.u[VN_U_TEMPLATE] == c8.u[VN_U_TEMPLATE]);
            CHECK(c1.u[VN_U_TREE_NODE] == c8.u[VN_U_TREE_NODE]);
        }
#endif
        vn_arena_release(a, mark);
    }

    vn_arena_destroy(a);
}

static void test_int_stride(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(128u << 20, &a) == VN_OK);

    const int32_t q0s[] = {1, 2, 3, 5};
    const int32_t Ns[] = {1, 2, 4, 5, 8, 9, 24, 25, 50};
    const int n_q0 = (int)(sizeof(q0s) / sizeof(q0s[0]));
    const int n_N = (int)(sizeof(Ns) / sizeof(Ns[0]));

    for (int iq = 0; iq < n_q0; iq++) {
        int32_t q0 = q0s[iq];
        for (int iN = 0; iN < n_N; iN++) {
            int32_t N = Ns[iN];
            size_t mark = vn_arena_mark(a);
            const int32_t n_col = 3, P = 2, pad = 12;
            const int32_t nk_try = (q0 == 1) ? 2300 : (q0 == 2 ? 1200 : (q0 == 3 ? 1150 : 500));
            const int32_t n_bins = nk_try * q0 + 40;
            const double T_seg = 1000.0;
            const double df = 1.0 / ((double)P * T_seg);
            vn_segspectra sp = make_power_sp(a, N, n_col, n_bins, pad, P, T_seg, -1.0e-8, 1.0e-8, (iq & 1), 60,
                                             (uint64_t)(3000 + iq * 37 + iN));
            if (N >= 9) sp.seg_active[4] = 0;

            vn_bank_tile bank;
            memset(&bank, 0, sizeof bank);
            bank.kind = (iq % 2 == 0) ? VN_BANK_A3STAR : VN_BANK_FFTGRID;
            bank.ndim = 3;
            int32_t c0_step = (bank.kind == VN_BANK_A3STAR) ? 2 : 1;
            bank.gen[0][0] = ((double)q0 * df) / (double)c0_step;
            bank.gen[1][1] = -1.2e-9;
            bank.gen[2][2] = 3.0e-14;
            /* Start slightly before bin 0 and extend slightly past end to exercise exact edge fringes + boundary margin. */
            bank.origin[0] = (60.0 - 15.0) * df;
            bank.origin[1] = -8.0e-9;
            bank.origin[2] = 0.0;
            bank.shift[0] = 0.25;
            bank.shift[1] = 0.11;
            bank.shift[2] = -0.17;
            bank.lo[0] = 0;
            bank.hi[0] = (nk_try + 12) * c0_step;
            bank.lo[1] = 0;
            bank.hi[1] = 4;
            bank.lo[2] = 0;
            bank.hi[2] = 2;
            bank.shift_id = 321;

            int32_t M_act = 0;
            for (int32_t s = 0; s < N; s++) M_act += sp.seg_active[s] ? 1 : 0;

            vn_select_spec sel;
            memset(&sel, 0, sizeof sel);
            sel.x = 4.0f * (float)M_act + 2.8f * sqrtf(8.0f * (float)M_act);

            vn_combine_spec spec;
            memset(&spec, 0, sizeof spec);
            spec.kind = VN_COMB_INCOH_DIRECT;
            spec.variant = (iN % 3 == 0) ? VN_VAR_ROW : ((iN % 3 == 1) ? VN_VAR_BCC : VN_VAR_BLK64);
            spec.N = N;

            vn_survivors s_avx, s_scal;
            memset(&s_avx, 0, sizeof s_avx);
            memset(&s_scal, 0, sizeof s_scal);
            vn_counters c_avx, c_scal;
            vn_counters_zero(&c_avx);
            vn_counters_zero(&c_scal);

            spec.backend = VN_BACKEND_AUTO;
            CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_avx, &c_avx) == VN_OK);
            spec.backend = VN_BACKEND_SCALAR;
            CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_scal, &c_scal) == VN_OK);

            CHECK(s_avx.t.n > 0);
            CHECK(c_avx.u[VN_U_TEMPLATE] == c_scal.u[VN_U_TEMPLATE]);
            CHECK(c_avx.u[VN_U_SUM_TERM] == c_scal.u[VN_U_SUM_TERM]);
            check_surv_bit_equal(&s_avx, &s_scal);

            /* Also cross-check VN_VAR_ROW vs VN_VAR_BLK64 bit-identity on q0=1! */
            if (q0 == 1) {
                vn_survivors s_alt;
                memset(&s_alt, 0, sizeof s_alt);
                spec.backend = VN_BACKEND_AUTO;
                spec.variant = (spec.variant == VN_VAR_ROW) ? VN_VAR_BLK64 : VN_VAR_ROW;
                CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_alt, NULL) == VN_OK);
                check_surv_bit_equal(&s_avx, &s_alt);
            }

#ifdef _OPENMP
            if (N == 25) {
                vn_survivors s1, s4;
                memset(&s1, 0, sizeof s1);
                memset(&s4, 0, sizeof s4);
                spec.backend = VN_BACKEND_AUTO;
                spec.variant = VN_VAR_BCC;
                omp_set_num_threads(1);
                CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s1, NULL) == VN_OK);
                omp_set_num_threads(4);
                CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s4, NULL) == VN_OK);
                check_surv_bit_equal(&s1, &s4);
            }
#endif
            vn_arena_release(a, mark);
        }
    }

    vn_arena_destroy(a);
}

/* Lever 7b: c1-blocked L1/L2 frequency tiling (nk >= 4096, n1 = 19 > VN_COL_BLK=16) for q0=1, q0=3, nonint. */
static void test_col_blocked_tiling(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(128u << 20, &a) == VN_OK);

    const int32_t N = 12;
    const int32_t P = 2;
    const double T_seg = 1000.0;
    const double df = 1.0 / ((double)P * T_seg);
    const double f_steps[3] = {1.0, 3.0, 1.0804};

    for (int ic = 0; ic < 3; ic++) {
        size_t mark = vn_arena_mark(a);
        const int32_t nk = 4400;
        const int32_t nb = (ic == 1) ? 14000 : 5400;
        vn_segspectra sp = make_power_sp(a, N, 3, nb, 32, P, T_seg, -1.0e-8, 1.0e-8, 0, ic == 2, (uint64_t)(4100 + ic));
        for (int32_t s = 0; s < N; s++) sp.k0[s] = 0;

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_A3STAR;
        bank.ndim = 3;
        bank.gen[0][0] = 0.5 * f_steps[ic] * df; /* lat_step = 2 -> effective step = f_steps[ic] * df */
        bank.gen[0][1] = 2.5 * df;               /* non-zero slant across c1 to exercise koff_v alignment */
        bank.gen[1][1] = 3.0e-10;
        bank.gen[2][2] = 0.0;
        bank.origin[0] = 20.0 * df;
        bank.origin[1] = -3.0e-9;
        bank.lo[0] = 0;
        bank.hi[0] = nk * 2;
        bank.lo[1] = 0;
        bank.hi[1] = 19; /* > VN_COL_BLK (16): exercises full block + remainder block */
        bank.lo[2] = 0;
        bank.hi[2] = 1;
        bank.shift_id = 91;

        vn_select_spec sel;
        memset(&sel, 0, sizeof sel);
        sel.x = 4.0f * (float)N + 3.1f * sqrtf(8.0f * (float)N);

        vn_combine_spec spec;
        memset(&spec, 0, sizeof spec);
        spec.kind = VN_COMB_INCOH_DIRECT;
        spec.variant = VN_VAR_BCC;
        spec.N = N;

        vn_survivors s_avx, s_scal;
        memset(&s_avx, 0, sizeof s_avx);
        memset(&s_scal, 0, sizeof s_scal);
        vn_counters c_avx, c_scal;
        vn_counters_zero(&c_avx);
        vn_counters_zero(&c_scal);

        spec.backend = VN_BACKEND_AUTO;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_avx, &c_avx) == VN_OK);
        spec.backend = VN_BACKEND_SCALAR;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_scal, &c_scal) == VN_OK);

        CHECK(s_avx.t.n > 0);
        CHECK(c_avx.u[VN_U_TEMPLATE] == c_scal.u[VN_U_TEMPLATE]);
        check_surv_bit_equal(&s_avx, &s_scal);

#ifdef _OPENMP
        vn_survivors s1, s4;
        memset(&s1, 0, sizeof s1);
        memset(&s4, 0, sizeof s4);
        spec.backend = VN_BACKEND_AUTO;
        omp_set_num_threads(1);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s1, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s4, NULL) == VN_OK);
        check_surv_bit_equal(&s1, &s4);
#endif
        vn_arena_release(a, mark);
    }

    vn_arena_destroy(a);
}

/* Levers 10-13: CS-FDMT Ms>=1 Radix-4 + L=3 L1D k-tiling + q0-outer root; fused 2-line q0=1;
 * m-outer multi-line nonint blend (with & without metadata dedup); 4-accum q0=2/3; and k_splits 1t==4t. */
static void test_levers_10_13(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(256u << 20, &a) == VN_OK);

    const int32_t P = 2;
    const double T_seg = 1000.0;
    const double df = 1.0 / ((double)P * T_seg);

    /* Part 1: INCOH_DIRECT k_splits + sum_line2_blk32 + sum_lines_nonint_blend_avx2 + 4-accum q0=2/3. */
    struct {
        int32_t N;
        int32_t n1;
        double f_step;
        double gen01_bins;
        int is_a3;
    } dcases[6] = {
        {24, 8, 1.0,    0.0,  1}, /* q0=1 fused 2-line + k_splits */
        {19, 8, 2.0,    0.0,  1}, /* q0=2 4-accum + k_splits */
        {21, 8, 3.0,    0.0,  1}, /* q0=3 4-accum + k_splits */
        {17, 8, 1.0804, 0.0,  1}, /* nonint multi-line blend + metadata dedup + k_splits */
        {17, 9, 1.0804, 0.01, 1}, /* nonint multi-line blend non-dedup + odd nb + k_splits */
        {1,  1, 1.0,    0.0,  0}, /* M_act=1 n1=1 single-column + k_splits */
    };

    for (int ic = 0; ic < 6; ic++) {
        size_t mark = vn_arena_mark(a);
        const int32_t N = dcases[ic].N;
        const int32_t nk = 17113; /* >= 16384 triggers k_splits on 4t; odd triggers vector tails */
        const int32_t nb = (int32_t)ceil((double)nk * dcases[ic].f_step) + 1024;
        vn_segspectra sp = make_power_sp(a, N, 2, nb, 32, P, T_seg, -5.0e-9, 5.0e-9, 0, ic >= 3, (uint64_t)(6100 + ic));
        for (int32_t s = 0; s < N; s++) sp.k0[s] = 0;

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = dcases[ic].is_a3 ? VN_BANK_A3STAR : VN_BANK_FFTGRID;
        bank.ndim = 3;
        double lat = dcases[ic].is_a3 ? 2.0 : 1.0;
        bank.gen[0][0] = (dcases[ic].f_step / lat) * df;
        bank.gen[0][1] = dcases[ic].gen01_bins * df;
        bank.gen[1][1] = 2.0e-11; /* small enough that inner segments share pa[m]==pb[m] while outer differ */
        bank.origin[0] = 64.0 * df;
        bank.origin[1] = 0.0;
        bank.lo[0] = 0;
        bank.hi[0] = nk * (int32_t)lat;
        bank.lo[1] = 0;
        bank.hi[1] = dcases[ic].n1;
        bank.lo[2] = 0;
        bank.hi[2] = 1;
        bank.shift_id = 123 + ic;

        vn_select_spec sel;
        memset(&sel, 0, sizeof sel);
        sel.x = 4.0f * (float)N + 3.2f * sqrtf(8.0f * (float)N);

        vn_combine_spec spec;
        memset(&spec, 0, sizeof spec);
        spec.kind = VN_COMB_INCOH_DIRECT;
        spec.variant = dcases[ic].is_a3 ? VN_VAR_BCC : VN_VAR_ROW;
        spec.N = N;

        vn_survivors s_avx, s_scal;
        memset(&s_avx, 0, sizeof s_avx);
        memset(&s_scal, 0, sizeof s_scal);
        vn_counters c_avx, c_scal;
        vn_counters_zero(&c_avx);
        vn_counters_zero(&c_scal);

        spec.backend = VN_BACKEND_AUTO;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_avx, &c_avx) == VN_OK);
        spec.backend = VN_BACKEND_SCALAR;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_scal, &c_scal) == VN_OK);

        CHECK(s_avx.t.n > 0);
        CHECK(c_avx.u[VN_U_TEMPLATE] == c_scal.u[VN_U_TEMPLATE]);
        check_surv_bit_equal(&s_avx, &s_scal);

#ifdef _OPENMP
        vn_survivors s1, s4;
        memset(&s1, 0, sizeof s1);
        memset(&s4, 0, sizeof s4);
        spec.backend = VN_BACKEND_AUTO;
        omp_set_num_threads(1);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s1, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s4, NULL) == VN_OK);
        check_surv_bit_equal(&s1, &s4);
#endif
        vn_arena_release(a, mark);
    }

    /* Part 2: INCOH_TREE CS-FDMT Ms=1 (L=6) and Ms=2 (L=7) exercising Radix-4 + L=3 L1D k-tiling + q0-outer root. */
    struct {
        int32_t L;
        int32_t Ms;
        int32_t n2;
    } tcases[2] = {
        {6, 1, 5},
        {7, 2, 7},
    };
    for (int ic = 0; ic < 2; ic++) {
        size_t mark = vn_arena_mark(a);
        const int32_t L = tcases[ic].L;
        const int32_t N = 1 << L;
        const int32_t nb = 1600;
        vn_segspectra sp = make_power_sp(a, N, 1, nb, 16, P, T_seg, 0.0, 0.0, 0, 0, (uint64_t)(7100 + ic));
        for (int32_t s = 0; s < N; s++) sp.k0[s] = 0;

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_FFTGRID;
        bank.ndim = 3;
        double dt_span = (double)(N - 1) * T_seg;
        bank.gen[0][0] = df;
        bank.gen[1][1] = df / dt_span;
        bank.gen[2][2] = 2.0 * df / (dt_span * dt_span);
        bank.origin[0] = 256.0 * df;
        bank.lo[0] = 0;
        bank.hi[0] = 1024;
        bank.lo[1] = 0;
        bank.hi[1] = N;
        bank.lo[2] = 0;
        bank.hi[2] = tcases[ic].n2;
        bank.shift_id = 150 + ic;

        vn_select_spec sel;
        memset(&sel, 0, sizeof sel);
        sel.x = 4.0f * (float)N + 3.2f * sqrtf(8.0f * (float)N);

        vn_combine_spec spec;
        memset(&spec, 0, sizeof spec);
        spec.kind = VN_COMB_INCOH_TREE;
        spec.variant = VN_VAR_CS_FDMT;
        spec.N = N;
        spec.tree_L = L;
        spec.tree_G_inc = 1;
        spec.tree_Ms = tcases[ic].Ms;
        spec.tree_TF = 1024;

        vn_survivors s_avx, s_scal;
        memset(&s_avx, 0, sizeof s_avx);
        memset(&s_scal, 0, sizeof s_scal);
        vn_counters c_avx, c_scal;
        vn_counters_zero(&c_avx);
        vn_counters_zero(&c_scal);

        spec.backend = VN_BACKEND_AUTO;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_avx, &c_avx) == VN_OK);
        spec.backend = VN_BACKEND_SCALAR;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_scal, &c_scal) == VN_OK);

        CHECK(s_avx.t.n > 0);
        CHECK(c_avx.u[VN_U_TEMPLATE] == c_scal.u[VN_U_TEMPLATE]);
        check_surv_bit_equal(&s_avx, &s_scal);

#ifdef _OPENMP
        vn_survivors s1, s4;
        memset(&s1, 0, sizeof s1);
        memset(&s4, 0, sizeof s4);
        spec.backend = VN_BACKEND_AUTO;
        omp_set_num_threads(1);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s1, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s4, NULL) == VN_OK);
        check_surv_bit_equal(&s1, &s4);
#endif
        vn_arena_release(a, mark);
    }

    vn_arena_destroy(a);
}

/* Levers 14-15: run-packed zero8/4x2/gather nonint blend (1.0<=alpha<=1.25, unified c1-block metadata),
 * m-outer multi-line q0=2/3 (m+=8 + m+=4 + spread L2 prefetch), and INCOH_TREE L=8 + CS-FDMT SL-outer root. */
static void test_levers_14_15(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(256u << 20, &a) == VN_OK);

    const int32_t P = 2;
    const double T_seg = 1000.0;
    const double df = 1.0 / ((double)P * T_seg);

    struct {
        int32_t N;
        int32_t n1;
        double f_step;
        double gen01_bins;
    } dcases[6] = {
        {29, 8,  1.0804, 0.015}, /* nonint runpack m4+2*m8+m4+rem + gen01 folding */
        {21, 9,  1.193,  0.025}, /* nonint runpack wider alpha in (1.14, 1.25] + odd nb */
        {15, 8,  1.245,  0.0},   /* nonint runpack near 1.25 edge (mostly 4x2 + rem) */
        {25, 10, 2.0,    0.0},   /* multi-line q0=2 m4+2*m8+m4+rem + remainder block */
        {27, 10, 3.0,    0.0},   /* multi-line q0=3 m4+2*m8+m4+rem + remainder block */
        {13, 8,  3.0,    0.0},   /* multi-line q0=3 m4+m8+rem=1 edge */
    };

    for (int ic = 0; ic < 6; ic++) {
        size_t mark = vn_arena_mark(a);
        const int32_t N = dcases[ic].N;
        const int32_t nk = 4357; /* >= 4096 triggers c1-block multi-line; odd tests tails */
        const int32_t nb = (int32_t)ceil((double)nk * dcases[ic].f_step) + 512;
        vn_segspectra sp = make_power_sp(a, N, 2, nb, 32, P, T_seg, -5.0e-9, 5.0e-9, 0, ic < 3, (uint64_t)(8100 + ic));
        for (int32_t s = 0; s < N; s++) sp.k0[s] = 0;

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_A3STAR;
        bank.ndim = 3;
        bank.gen[0][0] = 0.5 * dcases[ic].f_step * df;
        bank.gen[0][1] = dcases[ic].gen01_bins * df;
        bank.gen[1][1] = 3.0e-11;
        bank.origin[0] = 48.0 * df;
        bank.origin[1] = 0.0;
        bank.lo[0] = 0;
        bank.hi[0] = nk * 2;
        bank.lo[1] = 0;
        bank.hi[1] = dcases[ic].n1;
        bank.lo[2] = 0;
        bank.hi[2] = 1;
        bank.shift_id = 210 + ic;

        vn_select_spec sel;
        memset(&sel, 0, sizeof sel);
        sel.x = 4.0f * (float)N + 3.0f * sqrtf(8.0f * (float)N);

        vn_combine_spec spec;
        memset(&spec, 0, sizeof spec);
        spec.kind = VN_COMB_INCOH_DIRECT;
        spec.variant = VN_VAR_BCC;
        spec.N = N;

        vn_survivors s_avx, s_scal;
        memset(&s_avx, 0, sizeof s_avx);
        memset(&s_scal, 0, sizeof s_scal);
        vn_counters c_avx, c_scal;
        vn_counters_zero(&c_avx);
        vn_counters_zero(&c_scal);

        spec.backend = VN_BACKEND_AUTO;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_avx, &c_avx) == VN_OK);
        spec.backend = VN_BACKEND_SCALAR;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_scal, &c_scal) == VN_OK);

        CHECK(s_avx.t.n > 0);
        CHECK(c_avx.u[VN_U_TEMPLATE] == c_scal.u[VN_U_TEMPLATE]);
        check_surv_bit_equal(&s_avx, &s_scal);

#ifdef _OPENMP
        vn_survivors s1, s4;
        memset(&s1, 0, sizeof s1);
        memset(&s4, 0, sizeof s4);
        spec.backend = VN_BACKEND_AUTO;
        omp_set_num_threads(1);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s1, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s4, NULL) == VN_OK);
        check_surv_bit_equal(&s1, &s4);
#endif
        vn_arena_release(a, mark);
    }

    /* CS-FDMT SL-outer (partial c2 layer n2=4 with Ms=2 + L=8 Ms=1 n2=3) and plain FDMT L=8 TF=1024 sb=0. */
    struct {
        int32_t L;
        int32_t Ms;
        int32_t n2;
        int32_t n1_sub;
    } tcases[3] = {
        {7, 2, 4, 19}, /* partial strip + partial c2 layer exercises SL-outer bounds guard */
        {8, 1, 3, 255},
        {8, 0, 1, 255},
    };
    for (int ic = 0; ic < 3; ic++) {
        size_t mark = vn_arena_mark(a);
        const int32_t L = tcases[ic].L;
        const int32_t N = 1 << L;
        const int32_t nb = 1700;
        vn_segspectra sp = make_power_sp(a, N, 1, nb, 16, P, T_seg, 0.0, 0.0, 0, 0, (uint64_t)(8200 + ic));
        for (int32_t s = 0; s < N; s++) sp.k0[s] = 0;

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_FFTGRID;
        bank.ndim = 3;
        double dt_span = (double)(N - 1) * T_seg;
        bank.gen[0][0] = df;
        bank.gen[1][1] = df / dt_span;
        bank.gen[2][2] = 2.0 * df / (dt_span * dt_span);
        bank.origin[0] = 300.0 * df;
        bank.lo[0] = 0;
        bank.hi[0] = 1100;
        bank.lo[1] = 0;
        bank.hi[1] = tcases[ic].n1_sub;
        bank.lo[2] = 0;
        bank.hi[2] = tcases[ic].n2;
        bank.shift_id = 250 + ic;

        vn_select_spec sel;
        memset(&sel, 0, sizeof sel);
        sel.x = 4.0f * (float)N + 3.1f * sqrtf(8.0f * (float)N);

        vn_combine_spec spec;
        memset(&spec, 0, sizeof spec);
        spec.kind = VN_COMB_INCOH_TREE;
        spec.variant = (tcases[ic].Ms > 0) ? VN_VAR_CS_FDMT : VN_VAR_FDMT;
        spec.N = N;
        spec.tree_L = L;
        spec.tree_G_inc = 1;
        spec.tree_Ms = tcases[ic].Ms;
        spec.tree_TF = 4096;

        vn_survivors s_avx, s_scal;
        memset(&s_avx, 0, sizeof s_avx);
        memset(&s_scal, 0, sizeof s_scal);
        vn_counters c_avx, c_scal;
        vn_counters_zero(&c_avx);
        vn_counters_zero(&c_scal);

        spec.backend = VN_BACKEND_AUTO;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_avx, &c_avx) == VN_OK);
        spec.backend = VN_BACKEND_SCALAR;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_scal, &c_scal) == VN_OK);

        CHECK(s_avx.t.n > 0);
        CHECK(c_avx.u[VN_U_TEMPLATE] == c_scal.u[VN_U_TEMPLATE]);
        check_surv_bit_equal(&s_avx, &s_scal);

#ifdef _OPENMP
        vn_survivors s1, s4;
        memset(&s1, 0, sizeof s1);
        memset(&s4, 0, sizeof s4);
        spec.backend = VN_BACKEND_AUTO;
        omp_set_num_threads(1);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s1, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s4, NULL) == VN_OK);
        check_surv_bit_equal(&s1, &s4);
#endif
        vn_arena_release(a, mark);
    }

    vn_arena_destroy(a);
}

/* Lever 16: zero-malloc single-class dense bin-sum + multi-class all_q_eq bin-sum + dual-accum child_dense8
 * + edge_buf M_hseg reuse with out-of-bounds frequency edges (AVX2 == scalar and 1t == 4t bit-identical). */
static void test_lever_16(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(128u << 20, &a) == VN_OK);

    const int32_t P = 2;
    const double T_seg = 1000.0;
    const double df = 1.0 / ((double)P * T_seg);

    /* Case 1: single-class all_tm_eq dense bin-sum (N=37, odd n_tpl=3117, span=1200) -> 1t == 4t & AVX2 == scalar. */
    /* Case 2: multi-class all_q_eq dense bin-sum (non-zero fd, subbin_u != 0, integer-grid f). */
    /* Case 3: multi-class general (all_tm_eq=0, all_q_eq=0) exercising child_dense8_q_accum + schedule(dynamic,1). */
    for (int ic = 0; ic < 3; ic++) {
        size_t mark = vn_arena_mark(a);
        const int32_t N = (ic == 0) ? 37 : 25;
        const int32_t nb = 2048;
        const int64_t n_tpl = (ic == 0) ? 3117 : 2603;
        vn_segspectra sp = make_power_sp(a, N, 2, nb, 16, P, T_seg, -5.0e-9, 5.0e-9, 0, ic != 0, (uint64_t)(9100 + ic));
        for (int32_t s = 0; s < N; s++) sp.k0[s] = 0;

        double *f = (double *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(double), VN_ALIGN);
        double *fd = (double *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(double), VN_ALIGN);
        double *fdd = (double *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(double), VN_ALIGN);
        float *s_avx = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), VN_ALIGN);
        float *s_scal = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), VN_ALIGN);
        float *s_1t = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), VN_ALIGN);
        float *s_4t = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), VN_ALIGN);
        CHECK(f && fd && fdd && s_avx && s_scal && s_1t && s_4t);

        uint64_t st = 0x123456789abcdef0ull ^ (uint64_t)ic * 0x9e3779b97f4a7c15ull;
        for (int64_t i = 0; i < n_tpl; i++) {
            st = st * 6364136223846793005ull + 1442695040888963407ull;
            double u = (double)(st >> 11) * (1.0 / 9007199254740992.0);
            if (ic == 0) {
                f[i] = (40.0 + u * 1200.0) * df;
                fd[i] = 0.0;
                fdd[i] = 0.0;
            } else if (ic == 1) {
                int32_t bin = 40 + (int32_t)(u * 300.0);
                f[i] = ((double)bin + 0.25) * df; /* identical fractional bin across class -> all_q_eq = 1 */
                fd[i] = (i & 1) ? 1.3e-9 : -2.1e-9;
                fdd[i] = 0.0;
            } else {
                f[i] = (40.0 + u * 500.0) * df;
                fd[i] = (i % 3 == 0) ? 1.7e-9 : ((i % 3 == 1) ? -1.4e-9 : 3.2e-9);
                fdd[i] = 0.0;
            }
        }
        vn_templates tpl;
        memset(&tpl, 0, sizeof tpl);
        tpl.n = tpl.cap = n_tpl;
        tpl.lam[0] = f;
        tpl.lam[1] = fd;
        tpl.lam[2] = fdd;

        vn_combine_spec spec;
        memset(&spec, 0, sizeof spec);
        spec.kind = VN_COMB_INCOH_DIRECT;
        spec.variant = VN_VAR_CHILD_BATCH;
        spec.N = N;

        spec.backend = VN_BACKEND_AUTO;
        CHECK(vn_combine_list(&spec, &sp, &tpl, s_avx, NULL) == VN_OK);
        spec.backend = VN_BACKEND_SCALAR;
        CHECK(vn_combine_list(&spec, &sp, &tpl, s_scal, NULL) == VN_OK);
        CHECK(memcmp(s_avx, s_scal, (size_t)n_tpl * sizeof(float)) == 0);

#ifdef _OPENMP
        spec.backend = VN_BACKEND_AUTO;
        omp_set_num_threads(1);
        CHECK(vn_combine_list(&spec, &sp, &tpl, s_1t, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_list(&spec, &sp, &tpl, s_4t, NULL) == VN_OK);
        CHECK(memcmp(s_1t, s_4t, (size_t)n_tpl * sizeof(float)) == 0);
#endif
        vn_arena_release(a, mark);
    }

    /* Case 4: INCOH_TREE compact M_hseg edge_buf reuse under partial OOB edges (both Ms=0 and Ms=1). */
    for (int ic = 0; ic < 2; ic++) {
        size_t mark = vn_arena_mark(a);
        const int32_t L = (ic == 0) ? 6 : 5;
        const int32_t N = 1 << L;
        const int32_t Ms = ic;
        const int32_t nb = 600;
        vn_segspectra sp = make_power_sp(a, N, 1, nb, 8, P, T_seg, 0.0, 0.0, 0, 0, (uint64_t)(9200 + ic));
        for (int32_t s = 0; s < N; s++) sp.k0[s] = 0;

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_FFTGRID;
        bank.ndim = 3;
        double dt_span = (double)(N - 1) * T_seg;
        bank.gen[0][0] = df;
        bank.gen[1][1] = df / dt_span;
        bank.gen[2][2] = 2.0 * df / (dt_span * dt_span);
        bank.origin[0] = -12.0 * df; /* starts before row_len=0 -> forces partial OOB edge_buf copies on both halves */
        bank.lo[0] = 0;
        bank.hi[0] = nb + 24;
        bank.lo[1] = 0;
        bank.hi[1] = N;
        bank.lo[2] = 0;
        bank.hi[2] = 2 * Ms + 1;
        bank.shift_id = 310 + ic;

        vn_select_spec sel;
        memset(&sel, 0, sizeof sel);
        sel.x = 4.0f * (float)N + 2.8f * sqrtf(8.0f * (float)N);

        vn_combine_spec spec;
        memset(&spec, 0, sizeof spec);
        spec.kind = VN_COMB_INCOH_TREE;
        spec.variant = (Ms > 0) ? VN_VAR_CS_FDMT : VN_VAR_FDMT;
        spec.N = N;
        spec.tree_L = L;
        spec.tree_G_inc = 1;
        spec.tree_Ms = Ms;
        spec.tree_TF = 256;

        vn_survivors s_avx, s_scal;
        memset(&s_avx, 0, sizeof s_avx);
        memset(&s_scal, 0, sizeof s_scal);
        spec.backend = VN_BACKEND_AUTO;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_avx, NULL) == VN_OK);
        spec.backend = VN_BACKEND_SCALAR;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_scal, NULL) == VN_OK);
        CHECK(s_avx.t.n > 0);
        check_surv_bit_equal(&s_avx, &s_scal);

#ifdef _OPENMP
        vn_survivors s1, s4;
        memset(&s1, 0, sizeof s1);
        memset(&s4, 0, sizeof s4);
        spec.backend = VN_BACKEND_AUTO;
        omp_set_num_threads(1);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s1, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s4, NULL) == VN_OK);
        check_surv_bit_equal(&s1, &s4);
#endif
        vn_arena_release(a, mark);
    }

    vn_arena_destroy(a);
}

/* Lever 17: lazy per-leaf exact-window prep (L>=6), L=3 half-strip L1D k-tiling (dl=0..3 & 4..7),
 * k0-outer strip grouping (n_strips > 1), G_inc=2 lazy leaf collapse, and tree_pad_stride alignment. */
static void test_lever_17(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(256u << 20, &a) == VN_OK);

    const int32_t P = 2;
    const double T_seg = 1000.0;
    const double df = 1.0 / ((double)P * T_seg);

    struct {
        int32_t L;
        int32_t G_inc;
        int32_t Ms;
        int32_t n_strips_mul;
        int32_t nb;
        int32_t nf;
        double orig_bins;
    } cases[5] = {
        {9, 1, 0, 1, 1400, 1205, -40.0},  /* L=9 split_b=1: L=3 half-strips 0..3 & 4..7 + partial OOB + odd tail */
        {9, 1, 0, 2, 2200, 1403,  600.0}, /* L=9 split_b=1: in-bounds L=3 half-strips + oct-fused root + odd tail */
        {7, 1, 0, 5, 3600, 3207, -24.0},  /* L=7 k0-outer strip grouping (5 strips = 4 + 1) + oct-fused root + OOB */
        {6, 2, 0, 2, 1600, 1317, -16.0},  /* L=6 G_inc=2 lazy leaf collapse + oct-fused root + odd tail */
        {7, 1, 1, 2, 1500, 1203, -20.0},  /* L=7 Ms=1 CS-FDMT lazy leaf prep + partial OOB wraps */
    };

    for (int ic = 0; ic < 5; ic++) {
        size_t mark = vn_arena_mark(a);
        const int32_t L = cases[ic].L;
        const int32_t G_inc = cases[ic].G_inc;
        const int32_t Ms = cases[ic].Ms;
        const int32_t M_tree = 1 << L;
        const int32_t N = M_tree * G_inc;
        const int32_t nb = cases[ic].nb;
        vn_segspectra sp = make_power_sp(a, N, 1, nb, 16, P, T_seg, 0.0, 0.0, 0, 0, (uint64_t)(9400 + ic));
        for (int32_t s = 0; s < N; s++) sp.k0[s] = 0;

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_RECT_FMEAN;
        bank.ndim = 3;
        double dt_span = (double)(M_tree - 1) * (double)G_inc * T_seg;
        bank.gen[0][0] = df;
        bank.gen[1][1] = -df / dt_span;
        bank.gen[2][2] = 8.0 * df / (dt_span * dt_span);
        bank.origin[0] = cases[ic].orig_bins * df;
        bank.lo[0] = 0;
        bank.hi[0] = cases[ic].nf;
        bank.lo[1] = 0;
        bank.hi[1] = cases[ic].n_strips_mul * (M_tree - 1) + 2;
        bank.lo[2] = 0;
        bank.hi[2] = 2 * Ms + 1;
        bank.shift_id = 350 + ic;

        vn_select_spec sel;
        memset(&sel, 0, sizeof sel);
        sel.x = 4.0f * (float)N + 3.0f * sqrtf(8.0f * (float)N);

        vn_combine_spec spec;
        memset(&spec, 0, sizeof spec);
        spec.kind = VN_COMB_INCOH_TREE;
        spec.variant = (Ms > 0) ? VN_VAR_CS_FDMT : VN_VAR_FDMT;
        spec.N = N;
        spec.tree_L = L;
        spec.tree_G_inc = G_inc;
        spec.tree_Ms = Ms;
        spec.tree_TF = 4096;

        vn_survivors s_avx, s_scal;
        memset(&s_avx, 0, sizeof s_avx);
        memset(&s_scal, 0, sizeof s_scal);
        vn_counters c_avx, c_scal;
        vn_counters_zero(&c_avx);
        vn_counters_zero(&c_scal);
        spec.backend = VN_BACKEND_AUTO;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_avx, &c_avx) == VN_OK);
        spec.backend = VN_BACKEND_SCALAR;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_scal, &c_scal) == VN_OK);
        CHECK(s_avx.t.n > 0);
        CHECK(c_avx.u[VN_U_TEMPLATE] == c_scal.u[VN_U_TEMPLATE]);
        check_surv_bit_equal(&s_avx, &s_scal);

#ifdef _OPENMP
        vn_survivors s1, s4;
        memset(&s1, 0, sizeof s1);
        memset(&s4, 0, sizeof s4);
        spec.backend = VN_BACKEND_AUTO;
        omp_set_num_threads(1);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s1, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s4, NULL) == VN_OK);
        check_surv_bit_equal(&s1, &s4);
#endif
        vn_arena_release(a, mark);
    }

    vn_arena_destroy(a);
}

/* Lever 19: compact 20-byte tree survivors, vectorized AVX2 record_oct8_avx2_cold, and O(N) radix-sort
 * survivor finalization (negative coords, multi-c2/c3, 0 / <256 / >=1000 survivors, exact (c0,c1,c2,c3) order,
 * exact lam evaluation, AVX2 == scalar, and 1t == 4t bit-identical). */
static void test_lever_19(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(128u << 20, &a) == VN_OK);

    const int32_t P = 2;
    const double T_seg = 1000.0;
    const double df = 1.0 / ((double)P * T_seg);

    /* Case 0: L=7 FDMT, negative lo[0..3], multi-c3 (3 sky pixels), >= 1000 survivors (32-bit radix + oct8 AVX2).
     * Case 1: L=7 FDMT, 0 survivors.
     * Case 2: L=7 FDMT, < 256 survivors (qsort fallback).
     * Case 3: L=6 Ms=1 CS-FDMT, negative coords, multi-c2 & multi-c3, >= 500 survivors (radix + root_scan_pair). */
    for (int ic = 0; ic < 4; ic++) {
        size_t mark = vn_arena_mark(a);
        const int32_t L = (ic == 3) ? 6 : 7;
        const int32_t Ms = (ic == 3) ? 1 : 0;
        const int32_t N = 1 << L;
        const int32_t nb = 1600;
        vn_segspectra sp = make_power_sp(a, N, 1, nb, 16, P, T_seg, 0.0, 0.0, 0, 0, (uint64_t)(9800 + ic));
        for (int32_t s = 0; s < N; s++) sp.k0[s] = 0;

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        bank.kind = VN_BANK_RECT_FMEAN;
        bank.ndim = 4;
        double dt_span = (double)(N - 1) * T_seg;
        bank.gen[0][0] = df;
        bank.gen[1][1] = -df / dt_span;
        bank.gen[2][2] = 8.0 * df / (dt_span * dt_span);
        bank.origin[0] = 600.0 * df;
        bank.shift[0] = 0.25;
        bank.shift[1] = -0.125;
        bank.shift[2] = 0.5;
        bank.lo[0] = -400;
        bank.hi[0] = 605; /* 1005 bins (odd tail) */
        bank.lo[1] = -95;
        bank.hi[1] = -95 + N + 11;
        bank.lo[2] = -2;
        bank.hi[2] = (Ms > 0) ? 1 : -1; /* 3 c2 layers for CS-FDMT, 1 for FDMT */
        bank.lo[3] = -2;
        bank.hi[3] = 1; /* 3 c3 layers: -2, -1, 0 */
        bank.shift_id = 410 + ic;

        vn_select_spec sel;
        memset(&sel, 0, sizeof sel);
        if (ic == 0 || ic == 3) {
            sel.x = 4.0f * (float)N + 2.1f * sqrtf(8.0f * (float)N); /* ~1.5% -> thousands of survivors */
        } else if (ic == 1) {
            sel.x = 1.0e9f; /* 0 survivors */
        } else {
            sel.x = 4.0f * (float)N + 3.6f * sqrtf(8.0f * (float)N); /* small (< 256) survivors */
        }

        vn_combine_spec spec;
        memset(&spec, 0, sizeof spec);
        spec.kind = VN_COMB_INCOH_TREE;
        spec.variant = (Ms > 0) ? VN_VAR_CS_FDMT : VN_VAR_FDMT;
        spec.N = N;
        spec.tree_L = L;
        spec.tree_G_inc = 1;
        spec.tree_Ms = Ms;
        spec.tree_TF = 4096;

        vn_survivors s_avx, s_scal;
        memset(&s_avx, 0, sizeof s_avx);
        memset(&s_scal, 0, sizeof s_scal);
        spec.backend = VN_BACKEND_AUTO;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_avx, NULL) == VN_OK);
        spec.backend = VN_BACKEND_SCALAR;
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s_scal, NULL) == VN_OK);

        if (ic == 0 || ic == 3) {
            CHECK(s_avx.t.n >= 512);
        } else if (ic == 1) {
            CHECK(s_avx.t.n == 0);
            CHECK(s_avx.stat != NULL);
        } else {
            CHECK(s_avx.t.n > 0 && s_avx.t.n < 256);
        }
        check_surv_bit_equal(&s_avx, &s_scal);

        /* Verify strict canonical ascending (c0, c1, c2, c3) order and exact deferred lam evaluation (lam0 is
         * the executed track centre = bank point + vn_tree_fexec_shift of this call's context). */
        vn_tree_fexec fx;
        CHECK(vn_incoh_tree_fexec_init(&spec, &sp, &bank, &fx) == VN_OK);
        for (int64_t i = 0; i < s_avx.t.n; i++) {
            if (i > 0) {
                int lt = 0;
                for (int d = 0; d < VN_NDIM; d++) {
                    if (s_avx.t.c[d][i - 1] != s_avx.t.c[d][i]) {
                        lt = (s_avx.t.c[d][i - 1] < s_avx.t.c[d][i]);
                        break;
                    }
                }
                CHECK(lt);
            }
            double x0 = (double)s_avx.t.c[0][i] + bank.shift[0];
            double x1 = (double)s_avx.t.c[1][i] + bank.shift[1];
            double x2 = (double)s_avx.t.c[2][i] + bank.shift[2];
            for (int d = 0; d < VN_NPHYS; d++) {
                double expect = bank.origin[d] + bank.gen[d][0] * x0 + bank.gen[d][1] * x1 + bank.gen[d][2] * x2;
                if (d == 0) expect += vn_tree_fexec_shift(&fx, s_avx.t.c[1][i], s_avx.t.c[2][i]);
                CHECK(s_avx.t.lam[d][i] == expect);
            }
            CHECK(s_avx.t.parent[i] == -1);
            CHECK(s_avx.t.shift_id[i] == bank.shift_id);
        }

#ifdef _OPENMP
        vn_survivors s1, s4;
        memset(&s1, 0, sizeof s1);
        memset(&s4, 0, sizeof s4);
        spec.backend = VN_BACKEND_AUTO;
        omp_set_num_threads(1);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s1, NULL) == VN_OK);
        omp_set_num_threads(4);
        CHECK(vn_combine_full_bank(&spec, &sp, &bank, &sel, a, &s4, NULL) == VN_OK);
        check_surv_bit_equal(&s1, &s4);
#endif
        vn_arena_release(a, mark);
    }

    vn_arena_destroy(a);
}

int main(void) {
    test_nonint_stride();
    test_child_batch();
    test_incoh_tree();
    test_int_stride();
    test_col_blocked_tiling();
    test_levers_10_13();
    test_levers_14_15();
    test_lever_16();
    test_lever_17();
    test_lever_19();
    printf("test_sums: %d checks, %d failed\n", n_check, n_fail);
    return n_fail ? 1 : 0;
}
