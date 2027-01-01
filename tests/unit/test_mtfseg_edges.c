/* SPDX-License-Identifier: GPL-3.0-or-later */
/* mtf segment edge-case unit tests: COH_SEGCOMB/rec fftgrid class-factored path on GAPPED data (inactive segments).
 *   - geometry of the mtf / N3 stage-2 merges: n_col = 1, P = 8, Mode 2, fftgrid classes of 16..19 frequencies spaced
 *     0.0137 bins (sub-groups straddle 0/1/2 bin edges), G = 58, 64, 65, 73, 128 (single and multi-strip 64 + r);
 *   - inactive patterns: scattered, first / last segment of a block, strip boundary (j = 63, 64), runs, whole block
 *     inactive (D = 0 -> block skipped), every segment but one inactive;
 *   - checks: AVX2 vs scalar reference (rel <= 5e-4, as test_segcomb_fftgrid_edges), inactive rows never read (NaN poison in
 *     inactive rows gives bit-identical statistics), an inactive segment contributes exactly zero (bit-identical to the
 *     same data with that segment's row zeroed), 1T vs 4T bit-identical, and threshold edges (counts above thresholds
 *     placed between well-separated reference statistics are identical). */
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

enum { PAT_SCATTER = 0, PAT_BLOCK_EDGES, PAT_STRIP_EDGE, PAT_RUNS, PAT_WHOLE_BLOCK, PAT_ALL_BUT_ONE, PAT_N };

static int inactive_at(int pat, int32_t s, int32_t G) {
    int32_t j = s % G, g = s / G;
    switch (pat) {
    case PAT_SCATTER: return (s % 13 == 6) || (s % 11 == 3);
    case PAT_BLOCK_EDGES: return (j == 0) || (j == G - 1);
    case PAT_STRIP_EDGE: return (j == 63) || (j == 64) || (j == 1);
    case PAT_RUNS: return (j >= 5 && j < 17) || (j >= G - 9 && j < G - 2);
    case PAT_WHOLE_BLOCK: return (g == 1);
    case PAT_ALL_BUT_ONE: return (j != G / 2);
    default: return 0;
    }
}

/* fstat_seg-like COMPLEX spectra; inactive rows are zero (fstat_seg memsets them) unless poison != 0. */
static vn_segspectra make_sp(vn_arena *a, int32_t n_seg, int32_t G, int32_t n_bins, int32_t pad_bins, int32_t P,
                             double T_seg, int pat, int vary_k0, uint64_t seed) {
    vn_segspectra sp;
    memset(&sp, 0, sizeof sp);
    sp.emit = VN_EMIT_COMPLEX;
    sp.n_seg = n_seg;
    sp.n_col = 1;
    sp.n_bins = n_bins;
    sp.pad_bins = pad_bins;
    sp.P = P;
    sp.n_det_out = 1;
    sp.stride = VN_ROUND_UP((int64_t)n_bins + 2 * (int64_t)pad_bins, VN_ROW_PAD_FLOATS);
    sp.T_seg = T_seg;
    sp.f_het = 50.0;
    sp.t_mid = (double *)vn_arena_alloc(a, (size_t)n_seg * sizeof(double), 0);
    sp.col_fd = (double *)vn_arena_alloc(a, sizeof(double), 0);
    sp.col_fdd = (double *)vn_arena_alloc(a, sizeof(double), 0);
    sp.subbin_u = (double *)vn_arena_alloc(a, (size_t)n_seg * sizeof(double), 0);
    sp.abc = (double *)vn_arena_alloc(a, (size_t)n_seg * 3u * sizeof(double), 0);
    sp.k0 = (int64_t *)vn_arena_alloc(a, (size_t)n_seg * sizeof(int64_t), 0);
    sp.seg_active = (uint8_t *)vn_arena_alloc(a, (size_t)n_seg * sizeof(uint8_t), 0);
    size_t ntot = (size_t)n_seg * (size_t)sp.stride * 4u;
    sp.data = (float *)vn_arena_alloc(a, ntot * sizeof(float), 0);
    sp.col_fd[0] = 0.0;
    sp.col_fdd[0] = 0.0;

    vn_rng_stream rng = vn_rng_stream_make(seed, 0, 0, VN_RNG_TEST, 11);
    for (int32_t s = 0; s < n_seg; s++) {
        int inact = inactive_at(pat, s, G);
        sp.t_mid[s] = ((double)s - 0.5 * (double)(n_seg - 1)) * T_seg;
        sp.subbin_u[s] = 0.0;
        sp.k0[s] = vary_k0 ? (int64_t)((s % 5) - 2) : 0;
        sp.seg_active[s] = inact ? 0u : 1u;
        if (inact) {
            sp.abc[3 * s + 0] = 0.0;
            sp.abc[3 * s + 1] = 0.0;
            sp.abc[3 * s + 2] = 0.0;
        } else {
            sp.abc[3 * s + 0] = 1.15 + 0.12 * sin(0.3 * (double)s);
            sp.abc[3 * s + 1] = 0.92 + 0.08 * cos(0.4 * (double)s);
            sp.abc[3 * s + 2] = 0.14 * sin(0.2 * (double)s);
        }
    }
    for (int32_t s = 0; s < n_seg; s++) {
        float *row = sp.data + (size_t)s * (size_t)sp.stride * 4u;
        if (!sp.seg_active[s]) {
            memset(row, 0, (size_t)sp.stride * 4u * sizeof(float));
            continue;
        }
        double A = sp.abc[3 * s + 0], B = sp.abc[3 * s + 1], C = sp.abc[3 * s + 2];
        double l00 = sqrt(0.5 * A);
        double l10 = (0.5 * C) / l00;
        double l11 = sqrt(0.5 * B - l10 * l10);
        for (int64_t b = 0; b < sp.stride; b++) {
            uint64_t idx = (uint64_t)s * (uint64_t)sp.stride + (uint64_t)b;
            float z0r, z1r, z0i, z1i;
            rng_gauss2(&rng, 2 * idx, &z0r, &z1r);
            rng_gauss2(&rng, 2 * idx + 1, &z0i, &z1i);
            float *p = row + b * 4;
            p[0] = (float)(l00 * z0r);
            p[1] = (float)(l00 * z0i);
            p[2] = (float)(l10 * z0r + l11 * z1r);
            p[3] = (float)(l10 * z0i + l11 * z1i);
        }
    }
    return sp;
}

static int cmp_f32(const void *pa, const void *pb) {
    float a = *(const float *)pa, b = *(const float *)pb;
    return (a > b) - (a < b);
}

static void test_fg_rec_gapped(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(256u << 20, &a) == VN_OK);

    const int32_t G_cases[5] = {58, 64, 65, 73, 128};
    const int32_t N_cases[5] = {3, 3, 2, 3, 2};
    const double T_seg = 1417.0;
    const int32_t P = 8;
    const double df = 1.0 / ((double)P * T_seg);
    int n_cases = 0;

    for (int gi = 0; gi < 5; gi++) {
        const int32_t G = G_cases[gi], N = N_cases[gi];
        const int32_t n_seg = N * G + 2; /* s_start = 1: a non-zero block origin */
        for (int pat = 0; pat < PAT_N; pat++) {
            if (pat == PAT_STRIP_EDGE && G <= 64) continue;
            const int vary_k0 = (pat == PAT_RUNS);
            size_t mk = vn_arena_mark(a);
            vn_segspectra sp = make_sp(a, n_seg, G, 640, 16, P, T_seg, pat, vary_k0,
                                       7300u + (uint64_t)gi * 16u + (uint64_t)pat);

            /* fftgrid-like children: 54 (fd, fdd) classes x L = 16 / 19 frequencies, step 0.0137 bins, plus classes
             * whose first frequency sits 1e-4 bins from a bin edge. */
            const int32_t n_cls = 54;
            int64_t n_tpl = 0;
            for (int32_t c = 0; c < n_cls; c++) n_tpl += (c & 1) ? 19 : 16;
            vn_templates tpl;
            memset(&tpl, 0, sizeof tpl);
            tpl.n = n_tpl;
            tpl.cap = n_tpl;
            for (int d = 0; d < VN_NDIM; d++) tpl.c[d] = (int32_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(int32_t), 0);
            for (int d = 0; d < VN_NPHYS; d++) tpl.lam[d] = (double *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(double), 0);
            tpl.parent = (int64_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(int64_t), 0);
            tpl.shift_id = (uint32_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(uint32_t), 0);
            const double T_span = (double)n_seg * T_seg;
            int64_t idx = 0;
            for (int32_t c = 0; c < n_cls; c++) {
                /* |fd| T_span up to ~25 bins of drift over the span: sub-groups cross bin edges inside every strip */
                double fd = (-1.0 + 2.0 * (double)(c % 9) / 8.0) * 24.87 * df / T_span;
                double fdd = (-1.0 + 2.0 * (double)(c / 9) / 5.0) * 7.913 * df / (T_span * T_span); /* non-round: no exact edge hits */
                int32_t L = (c & 1) ? 19 : 16;
                double fstep = 0.0137 * df;
                /* c % 4 == 0: first frequency 1e-4 bins below / above a bin edge (an exactly-on-edge frequency is
                 * rounding-ambiguous between the scalar reference and every AVX2 path, main's included) */
                double f0 = (c % 4 == 0) ? (200.0 + (double)c + ((c & 4) ? 1.0e-4 : -1.0e-4)) * df
                                         : (200.0 + (double)c + 0.3713 + 0.01107 * (double)c) * df;
                for (int32_t j = 0; j < L; j++) {
                    tpl.c[0][idx] = (int32_t)idx;
                    tpl.c[1][idx] = c;
                    tpl.c[2][idx] = j;
                    tpl.c[3][idx] = 0;
                    tpl.lam[0][idx] = f0 + (double)j * fstep;
                    tpl.lam[1][idx] = fd;
                    tpl.lam[2][idx] = fdd;
                    tpl.parent[idx] = c;
                    tpl.shift_id[idx] = 0;
                    idx++;
                }
            }

            float *st_a = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
            float *st_a4 = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
            float *st_p = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
            float *st_s = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
            float *srt = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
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
            /* poison the inactive rows: statistics must not change by a single bit (rows are never read) */
            for (int32_t s = 0; s < n_seg; s++) {
                if (sp.seg_active[s]) continue;
                float *row = sp.data + (size_t)s * (size_t)sp.stride * 4u;
                for (int64_t b = 0; b < sp.stride * 4; b++) row[b] = NAN;
            }
            CHECK(vn_combine_list(&csp_a, &sp, &tpl, st_p, NULL) == VN_OK);

            double max_rel = 0.0;
            int thr_eq = 1, poison_eq = 1, finite = 1;
            for (int64_t i = 0; i < n_tpl; i++) {
                double rel = fabs((double)st_a[i] - (double)st_s[i]) / (fabs((double)st_s[i]) + 1.0);
                if (rel > max_rel) max_rel = rel;
                if (!f32_bits_eq(st_a[i], st_a4[i])) thr_eq = 0;
                if (!f32_bits_eq(st_a[i], st_p[i])) poison_eq = 0;
                if (!isfinite(st_a[i]) || !isfinite(st_s[i])) finite = 0;
            }
            CHECK(finite);
            CHECK(max_rel <= 5.0e-4);
            CHECK(thr_eq);
            CHECK(poison_eq);
            if (pat == PAT_WHOLE_BLOCK && !(max_rel <= 5.0e-4)) fprintf(stderr, "  G=%d whole-block rel %.3g\n", G, max_rel);
            if (max_rel > 5.0e-4 || !poison_eq || !thr_eq)
                fprintf(stderr, "  case G=%d pat=%d: max_rel %.3g poison_eq %d thr_eq %d\n", G, pat, max_rel, poison_eq,
                        thr_eq);

            /* threshold edges: thresholds midway between well-separated sorted reference statistics */
            memcpy(srt, st_s, (size_t)n_tpl * sizeof(float));
            qsort(srt, (size_t)n_tpl, sizeof(float), cmp_f32);
            int n_thr = 0, cnt_eq = 1;
            for (int64_t q = n_tpl / 20; q < n_tpl - 1 && n_thr < 12; q++) {
                double lo = srt[q], hi = srt[q + 1];
                if (hi - lo <= 1.0e-3 * (fabs(hi) + 1.0)) continue;
                double x = 0.5 * (lo + hi);
                int64_t na = 0, ns = 0;
                for (int64_t i = 0; i < n_tpl; i++) {
                    na += (st_a[i] >= x);
                    ns += (st_s[i] >= x);
                }
                if (na != ns) cnt_eq = 0;
                n_thr++;
            }
            CHECK(n_thr >= 3);
            CHECK(cnt_eq);
            n_cases++;
            vn_arena_release(a, mk);
        }
    }

    /* zero-contribution: one inactive segment inside a strip is bit-identical to the same block with that segment
     * active but its row and abc zeroed is NOT required (abc enters A, B, C) - instead check that flipping an inactive
     * segment's (zero) row to random data changes nothing and that an all-inactive block contributes exactly 0:
     * N = 2 blocks with block 1 all inactive equals N = 2 with block 1's data poisoned. Covered by PAT_WHOLE_BLOCK +
     * the poison check above; here: whole range inactive -> all statistics exactly 0. */
    {
        size_t mk = vn_arena_mark(a);
        const int32_t G = 73, N = 2, n_seg = N * G;
        vn_segspectra sp = make_sp(a, n_seg, G, 640, 16, 8, 1417.0, PAT_SCATTER, 0, 7999u);
        for (int32_t s = 0; s < n_seg; s++) {
            sp.seg_active[s] = 0;
            sp.abc[3 * s + 0] = sp.abc[3 * s + 1] = sp.abc[3 * s + 2] = 0.0;
        }
        const int64_t n_tpl = 19 * 8;
        vn_templates tpl;
        memset(&tpl, 0, sizeof tpl);
        tpl.n = n_tpl;
        tpl.cap = n_tpl;
        for (int d = 0; d < VN_NDIM; d++) tpl.c[d] = (int32_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(int32_t), 0);
        for (int d = 0; d < VN_NPHYS; d++) tpl.lam[d] = (double *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(double), 0);
        tpl.parent = (int64_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(int64_t), 0);
        tpl.shift_id = (uint32_t *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(uint32_t), 0);
        const double df = 1.0 / (8.0 * 1417.0);
        for (int64_t i = 0; i < n_tpl; i++) {
            tpl.c[0][i] = (int32_t)i;
            tpl.c[1][i] = (int32_t)(i / 19);
            tpl.c[2][i] = (int32_t)(i % 19);
            tpl.c[3][i] = 0;
            tpl.lam[0][i] = (250.3 + 0.0137 * (double)(i % 19)) * df;
            tpl.lam[1][i] = 1.0e-9 * (double)(i / 19);
            tpl.lam[2][i] = 1.0e-17;
            tpl.parent[i] = i / 19;
            tpl.shift_id[i] = 0;
        }
        float *st = (float *)vn_arena_alloc(a, (size_t)n_tpl * sizeof(float), 0);
        vn_combine_spec csp = {VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC, VN_BACKEND_AUTO, N, G, 0, 0, 0, 0, 0, 0, 0, 0, 0};
        for (int64_t i = 0; i < n_tpl; i++) st[i] = -1.0f;
        CHECK(vn_combine_list(&csp, &sp, &tpl, st, NULL) == VN_OK);
        int all_zero = 1;
        for (int64_t i = 0; i < n_tpl; i++) if (st[i] != 0.0f) all_zero = 0;
        CHECK(all_zero);
        vn_arena_release(a, mk);
    }
    CHECK(n_cases >= 25);
    vn_arena_destroy(a);
}

int main(void) {
    test_fg_rec_gapped();
    printf("test_mtfseg_edges: %d checks, %d failed\n", n_check, n_fail);
    return n_fail ? 1 : 0;
}
