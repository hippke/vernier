/* SPDX-License-Identifier: GPL-3.0-or-later */
/* AVX-512 lattice-leaf edge-case unit tests: the COH_SEGCOMB/rec lattice Mode-2 class-grouped leaves
 * (segcomb_m2_g{2,3,4,N}_cls{1..4}_{f32,lm}) have 16-class AVX-512 twins selected at run time;
 * VN_LATSEG_ISA=avx2 (or VERNIER_AVX512=0) forces the 8-class AVX2 twin.
 * Every case verifies 0-ULP BIT-IDENTITY between AVX-512 and AVX2 (1 and 4 threads),
 * plus scalar reference accuracy (<= 5e-4), across:
 *   - G = 2, 3, 4, 5, 6, 10, 12, 17, 32
 *   - K = 1..4 pools and hybrid 16-class + 8-class tail sizes (n_cls = 1..40 per bucket)
 *   - stat_mode = 0 (2F) and 1 (lmax2)
 *   - uniform and non-uniform (gapped) blocks, constant and varying columns with column rotation,
 *     varying k0, negative bin offsets (b_nonneg == 0), and shuffled template order. */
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
                                     int vary_k0, uint64_t seed) {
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

    vn_rng_stream rng = vn_rng_stream_make(seed, 0, 0, VN_RNG_TEST, 17);
    for (int32_t s = 0; s < n_seg; s++) {
        double gap = (gapped && (s % 5 == 2)) ? 0.37 * T_seg : 0.0;
        sp.t_mid[s] = ((double)s - 0.5 * (double)(n_seg - 1)) * T_seg + gap;
        sp.subbin_u[s] = 0.0;
        sp.k0[s] = vary_k0 ? (int64_t)((s % 5) - 2) : 0;
        sp.seg_active[s] = 1u;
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

static void run_case(vn_arena *a, int32_t G, int32_t N, int mode, int stat_mode, int32_t n_cls, uint64_t seed) {
    /* mode 0: uniform, n_col=4 (col_rot + const-col buckets);
     * mode 1: uniform, n_col=12, strong fdd (cross-col rotation + clamping), vary_k0, shuffled;
     * mode 2: gapped (non-uniform t_mid), n_col=4, col_rot;
     * mode 3: uniform, n_col=4, b_nonneg==0 (negative bin indices shifted by pad_bins);
     * mode 4: unique (fd, fdd) per template (forces cls_ok == 0 -> g2_bkt / g3_bkt / gN_reg), uniform + const col;
     * mode 5: unique (fd, fdd) per template (cls_ok == 0), uniform + multi-col rotation;
     * mode 6: unique (fd, fdd) per template (cls_ok == 0), gapped non-uniform + multi-col rotation. */
    const double T_seg = 120.0;
    const int32_t P = 2;
    const double df = 1.0 / ((double)P * T_seg);
    const int32_t n_seg = N * G;
    const int32_t n_col = (mode == 1) ? 12 : 4;
    const int gapped = (mode == 2 || mode == 6);
    const int vary_k0 = (mode == 1);
    const int32_t pad_bins = (mode == 3) ? 64 : 16;
    const int unique_cls = (mode >= 4);
    size_t mk = vn_arena_mark(a);

    vn_segspectra sp = make_complex_sp(a, n_seg, n_col, 256, pad_bins, P, T_seg, -1.5e-7, 1.0e-7, gapped, vary_k0, seed);
    if (mode == 3) {
        for (int32_t s = 0; s < n_seg; s++) sp.k0[s] = -40;
    }

    /* Mix class lengths L in {1..9} to hit all K in {1,2,3,4} pools; or L=1 for unique_cls (cls_ok==0). */
    static const int32_t clens[9] = {1, 2, 3, 4, 5, 6, 7, 8, 9};
    int64_t n_tpl = 0;
    for (int32_t c = 0; c < n_cls; c++) n_tpl += unique_cls ? 1 : clens[c % 9];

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
        double frac = (n_cls > 1) ? ((double)c / (double)(n_cls - 1)) : 0.5;
        double fd = (mode == 1) ? (-4.0e-7 + 1.5e-6 * frac)
                                : ((mode == 4) ? (-1.5e-7 + 1.0e-9 * frac) : (-2.1e-7 + 4.2e-7 * frac));
        double fdd = (mode == 1) ? (4.5e-11 * ((c & 1) ? 1.0 : -1.0))
                                 : ((mode == 4) ? (1.0e-13 + 1.0e-15 * (double)c)
                                                : (-6.0e-12 + 1.2e-11 * ((double)(c % 11) / 10.0) + (unique_cls ? 1.0e-15 * (double)c : 0.0)));
        if (fdd == 0.0) fdd = 1.0e-13; /* guarantee global_max_mode == 2 */
        int32_t L = unique_cls ? 1 : clens[c % 9];
        double base_bin = (mode == 3) ? (-10.0 + (double)(c % 25)) : (90.0 + (double)(c % 50));
        double f0 = (base_bin + 0.173 + 0.0091 * (double)c) * df;
        double f_step = 0.23 * df;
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
        vn_rng_stream rng = vn_rng_stream_make(seed + 91u, 0, 0, VN_RNG_TEST, 0);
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
    float *sts = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);

    vn_combine_spec csp;
    memset(&csp, 0, sizeof csp);
    csp.kind = VN_COMB_COH_SEGCOMB;
    csp.variant = VN_VAR_SEG_REC;
    csp.backend = VN_BACKEND_AUTO;
    csp.N = N;
    csp.G = G;
    csp.stat = stat_mode;
    vn_combine_spec csp_s = csp;
    csp_s.backend = VN_BACKEND_SCALAR;

#ifdef _OPENMP
    omp_set_num_threads(1);
#endif
    setenv("VN_LATSEG_ISA", "avx2", 1);
    CHECK(vn_combine_list(&csp, &sp, &tpl, st2, NULL) == VN_OK);
    unsetenv("VN_LATSEG_ISA");
    CHECK(vn_combine_list(&csp, &sp, &tpl, st5, NULL) == VN_OK);
    CHECK(vn_combine_list(&csp_s, &sp, &tpl, sts, NULL) == VN_OK);

#ifdef _OPENMP
    omp_set_num_threads(4);
#endif
    CHECK(vn_combine_list(&csp, &sp, &tpl, st5_4, NULL) == VN_OK);
#ifdef _OPENMP
    omp_set_num_threads(1);
#endif

    int64_t n_diff = 0, n_diff4 = 0, n_nonfin = 0, n_nz = 0;
    double max_rel = 0.0;
    for (int64_t i = 0; i < n_tpl; i++) {
        if (!f32_bits_eq(st2[i], st5[i])) n_diff++;
        if (!f32_bits_eq(st5[i], st5_4[i])) n_diff4++;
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
    if (n_diff || n_diff4 || max_rel > 5.0e-4) {
        fprintf(stderr, "  case G=%d N=%d mode=%d stat=%d n_cls=%d: n_diff=%lld n_diff4=%lld max_rel=%.3e\n",
                G, N, mode, stat_mode, n_cls, (long long)n_diff, (long long)n_diff4, max_rel);
    }
    vn_arena_release(a, mk);
}

int main(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(128u << 20, &a) == VN_OK);
    const int32_t Gs[] = {2, 3, 4, 5, 6, 10, 12, 17, 32};
    const int32_t nG = (int32_t)(sizeof(Gs) / sizeof(Gs[0]));
    uint64_t seed = 20261224u;

    /* Full sweep over G, mode 0..3, stat_mode 0..1 with large n_cls (triggers 16-class + 8-class hybrid) */
    for (int gi = 0; gi < nG; gi++) {
        int32_t G = Gs[gi];
        int32_t N = (G <= 6) ? 4 : 2;
        for (int mode = 0; mode < 7; mode++) {
            run_case(a, G, N, mode, 0, (mode >= 4) ? 139 : 220, seed++);
            if (mode == 0 || mode == 2) {
                run_case(a, G, N, mode, 1, 140, seed++);
            }
        }
    }

    /* Boundary sweep over exact class-slot counts hitting r16 in {0, 1, 7, 8, 9, 15} inside a single bucket */
    const int32_t boundary_ncls[] = {16, 24, 32, 36, 45, 54, 63, 72, 81, 90, 99, 117};
    for (size_t bi = 0; bi < sizeof(boundary_ncls) / sizeof(boundary_ncls[0]); bi++) {
        run_case(a, 2, 3, 0, 0, boundary_ncls[bi], seed++);
        run_case(a, 3, 3, 0, 0, boundary_ncls[bi], seed++);
        run_case(a, 4, 2, 0, 0, boundary_ncls[bi], seed++);
        run_case(a, 10, 2, 0, 0, boundary_ncls[bi], seed++);
    }

    vn_arena_destroy(a);
    printf("test_latseg512: %d checks, %d failed\n", n_check, n_fail);
    return n_fail ? 1 : 0;
}
