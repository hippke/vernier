/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Shared block table (COH_SEGCOMB rec, bt_P > 0) at the band edges.
 *
 * A run's table cells cover the run's (f, fd, fdd) box, whose corners need not be children: with anti-correlated
 * (f, fd) children the box reaches far past them. Near a band edge the corners leave the valid spectra row while every
 * child stays inside. The row clamp in blocktab_core must send such runs to the exact kernel.
 *
 * The spectra buffer is malloc'd at its exact size and the last row ends at its last byte (stride == row length),
 * like a spectra buffer that fills an arena chunk to the end: under `make test-asan` any read past the last row is a
 * heap-buffer-overflow. Checks, for the AVX2 and the scalar evaluator:
 *   - the upper- and lower-edge runs (box out of the row, children inside) give the exact (bt_P = 0) statistic;
 *   - the interior run (box inside the row) still uses the table (differs from the exact statistic);
 *   - all statistics finite. */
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

static void rng_gauss2(const vn_rng_stream *rng, uint64_t idx, float *g0, float *g1) {
    double u1 = vn_rng_u01(rng, 2 * idx) + 1.0e-12;
    double u2 = vn_rng_u01(rng, 2 * idx + 1);
    double r = sqrt(-2.0 * log(u1));
    *g0 = (float)(r * cos(2.0 * M_PI * u2));
    *g1 = (float)(r * sin(2.0 * M_PI * u2));
}

enum { N_BLK = 4, G_SEG = 16, N_SEG = N_BLK * G_SEG, N_BINS = 56, PAD = 4, P_OV = 2 };

/* run r (0 = lower edge, 1 = interior, 2 = upper edge): children (b0, d) = bin at t = 0 and drift in bins at the
 * outermost segment; high-f children have small |fd|, low-f children large |fd|: box >> children */
static const double kids_up[7][2] = {{52.0, 8.0}, {52.0, -8.0}, {56.0, 4.0}, {56.0, -4.0},
                                     {59.0, 2.0}, {59.0, -2.0}, {61.5, 0.0}};

int main(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(0, &a) == VN_OK);
    if (!a) return 1;
    const double T_seg = 1800.0;
    const double df = 1.0 / ((double)P_OV * T_seg);

    vn_segspectra sp;
    memset(&sp, 0, sizeof sp);
    sp.emit = VN_EMIT_COMPLEX;
    sp.n_seg = N_SEG;
    sp.n_col = 1;
    sp.n_bins = N_BINS;
    sp.pad_bins = PAD;
    sp.P = P_OV;
    sp.n_det_out = 1;
    sp.stride = VN_ROUND_UP((int64_t)N_BINS + 2 * (int64_t)PAD, VN_ROW_PAD_FLOATS);
    CHECK(sp.stride == N_BINS + 2 * PAD); /* last row ends at the buffer's last byte */
    sp.T_seg = T_seg;
    sp.f_het = 100.0;
    sp.t_mid = (double *)vn_arena_alloc(a, N_SEG * sizeof(double), 0);
    sp.col_fd = (double *)vn_arena_alloc(a, sizeof(double), 0);
    sp.col_fdd = (double *)vn_arena_alloc(a, sizeof(double), 0);
    sp.subbin_u = (double *)vn_arena_alloc(a, N_SEG * sizeof(double), 0);
    sp.abc = (double *)vn_arena_alloc(a, N_SEG * 3u * sizeof(double), 0);
    sp.k0 = (int64_t *)vn_arena_alloc(a, N_SEG * sizeof(int64_t), 0);
    sp.seg_active = (uint8_t *)vn_arena_alloc(a, N_SEG * sizeof(uint8_t), 0);
    const size_t ntot = (size_t)N_SEG * (size_t)sp.stride * 4u;
    float *data = (float *)malloc(ntot * sizeof(float)); /* exact size: the redzone follows the last row */
    CHECK(data != NULL);
    if (!data) return 1;
    sp.data = data;
    sp.col_fd[0] = 0.0;
    sp.col_fdd[0] = 0.0;
    vn_rng_stream rng = vn_rng_stream_make(11u, 0, 0, VN_RNG_TEST, 3);
    for (int32_t s = 0; s < N_SEG; s++) {
        sp.t_mid[s] = ((double)s - 0.5 * (double)(N_SEG - 1)) * T_seg;
        sp.subbin_u[s] = 0.0;
        sp.k0[s] = 0;
        sp.seg_active[s] = 1u;
        sp.abc[3 * s + 0] = 1.1 + 0.1 * sin(0.3 * (double)s);
        sp.abc[3 * s + 1] = 0.9 + 0.07 * cos(0.4 * (double)s);
        sp.abc[3 * s + 2] = 0.1 * sin(0.2 * (double)s);
        double A = sp.abc[3 * s + 0], B = sp.abc[3 * s + 1], C = sp.abc[3 * s + 2];
        double l00 = sqrt(0.5 * A), l10 = (0.5 * C) / l00, l11 = sqrt(0.5 * B - l10 * l10);
        for (int64_t b = 0; b < sp.stride; b++) {
            uint64_t idx = (uint64_t)s * (uint64_t)sp.stride + (uint64_t)b;
            float z0r, z1r, z0i, z1i;
            rng_gauss2(&rng, 2 * idx, &z0r, &z1r);
            rng_gauss2(&rng, 2 * idx + 1, &z0i, &z1i);
            float *p = data + idx * 4u;
            p[0] = (float)(l00 * z0r);
            p[1] = (float)(l00 * z0i);
            p[2] = (float)(l10 * z0r + l11 * z1r);
            p[3] = (float)(l10 * z0i + l11 * z1i);
        }
    }
    const double t_ref = sp.t_mid[N_SEG - 1];
    const double fdd = 1.0e-14;

    /* bin(f, t) = (f + fd t + fdd t^2 / 2) / df + 1/2 + pad; three runs: lower edge (mirror of the upper), interior
     * (upper shifted down 30 bins), upper edge */
    const int n_kid = 7;
    const int64_t n_tpl = 3 * n_kid;
    vn_templates tpl;
    memset(&tpl, 0, sizeof tpl);
    tpl.n = tpl.cap = n_tpl;
    for (int d = 0; d < VN_NDIM; d++) tpl.c[d] = (int32_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(int32_t), 0);
    for (int d = 0; d < VN_NPHYS; d++) tpl.lam[d] = (double *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(double), 0);
    tpl.parent = (int64_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(int64_t), 0);
    tpl.shift_id = (uint32_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(uint32_t), 0);
    const double row_len = (double)(N_BINS + 2 * PAD);
    int64_t idx = 0;
    for (int r = 0; r < 3; r++) {
        for (int j = 0; j < n_kid; j++) {
            double b0 = kids_up[j][0], dd = kids_up[j][1];
            if (r == 0) b0 = row_len - b0; /* mirror: 61.5 -> 2.5 */
            if (r == 1) b0 -= 30.0;
            const double f = (b0 - 0.5 - (double)PAD) * df;
            const double fd = dd * df / t_ref;
            /* every child stays inside the evaluators' window [1, row_len - 1) on every segment */
            for (int32_t s = 0; s < N_SEG; s++) {
                double t = sp.t_mid[s];
                double b = (f + fd * t + 0.5 * fdd * t * t) / df + 0.5 + (double)PAD;
                CHECK(b >= 1.0 && b < row_len - 1.0);
            }
            tpl.c[0][idx] = (int32_t)idx;
            tpl.lam[0][idx] = f;
            tpl.lam[1][idx] = fd;
            tpl.lam[2][idx] = fdd;
            tpl.parent[idx] = r;
            idx++;
        }
    }

    float *st_ex = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
    float *st_bt = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
    const vn_backend bes[2] = {VN_BACKEND_AUTO, VN_BACKEND_SCALAR};
    for (int ib = 0; ib < 2; ib++) {
        vn_combine_spec ex;
        memset(&ex, 0, sizeof ex);
        ex.kind = VN_COMB_COH_SEGCOMB;
        ex.variant = VN_VAR_SEG_REC;
        ex.backend = bes[ib];
        ex.N = N_BLK;
        ex.G = G_SEG;
        vn_combine_spec bt = ex;
        bt.bt_P = 16;
        bt.bt_shift = 1;
        bt.bt_seed = 7u;
        CHECK(vn_combine_list(&ex, &sp, &tpl, st_ex, NULL) == VN_OK);
        CHECK(vn_combine_list(&bt, &sp, &tpl, st_bt, NULL) == VN_OK);
        double max_edge = 0.0, max_int = 0.0;
        int n_nonfin = 0;
        for (int64_t i = 0; i < n_tpl; i++) {
            if (!isfinite(st_bt[i]) || !isfinite(st_ex[i])) n_nonfin++;
            double rel = fabs((double)st_bt[i] - (double)st_ex[i]) / (fabs((double)st_ex[i]) + 1.0);
            if (tpl.parent[i] == 1) {
                if (rel > max_int) max_int = rel;
            } else if (rel > max_edge) {
                max_edge = rel;
            }
        }
        CHECK(n_nonfin == 0);
        CHECK(max_edge <= 1.0e-5); /* edge runs: clamped to the exact kernel */
        CHECK(max_int > 1.0e-6);   /* interior run: table */
        if (max_edge > 1.0e-5 || !(max_int > 1.0e-6))
            fprintf(stderr, "  backend %d: edge max rel %.3g (want exact), interior max rel %.3g (want table)\n", ib,
                    max_edge, max_int);
    }

    free(data);
    vn_arena_destroy(a);
    printf("test_blocktab_edges: %d/%d checks passed\n", n_check - n_fail, n_check);
    return n_fail ? 1 : 0;
}
