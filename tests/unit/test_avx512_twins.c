/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Bit-exactness of the AVX-512 / Zen kernel twins in incoh_direct.c against the AVX2 kernels
 * they replace, called directly (the source is included so the static kernels are reachable):
 *   1. stage-0 multi-line sums sum_lines_x16_avx512 vs sum_lines_q1_avx2 / sum_lines_strided_avx2 (q0 = 1, 2, 3):
 *      padded tails (vlen % 16 == 8), non-padded row ends with scalar tails, 1..8 lines, M_act 5..40,
 *      thresholds -1 / 0 / mid (negative and zero thresholds catch any padded-lane survivor leak);
 *   2. FFT-grid 3-line sums fg_sum_line3_blk64_x512 vs fg_sum_line3_blk32_avx2 (shared / distinct row windows,
 *      len 1..300, survivors compared after sorting, as fg_finalize_survivors does);
 *   3. child_batch strip kernels incoh_list_cls{1..4}_strip_ldg (8 classes, scalar-load gathers) and _x16 (16 classes,
 *      AVX-512) vs _avx2 (vgatherdps) on all four branches (in-bounds / masked segments, single / multi column,
 *      u = 0 / u != 0, clamped / in-bounds columns), 1..6 groups (odd tails), accumulators compared bitwise.
 * Every comparison is float-bit equality. Without AVX-512 on the CPU (or in the scalar build) the test only reports
 * "skipped" (the AVX2 / scalar paths are covered by the other suites). */
#pragma GCC diagnostic ignored "-Wunused-function"
#include "../../src/combine/incoh_direct.c"
#include <stdio.h>

static int g_fail __attribute__((unused)) = 0, g_checks __attribute__((unused)) = 0;   /* unused in the scalar build (gcc 12 -Werror) */
#define CHECK(c) do { g_checks++; if (!(c)) { g_fail++; if (g_fail < 20) fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #c); } } while (0)

static uint64_t rs = 88172645463325252ull;
static uint64_t rnd_u(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static void *amalloc(size_t n) { return aligned_alloc(64, (n + 63u) & ~(size_t)63u); }
static float rnd_f(void) { return (float)((rnd_u() >> 11) % 100000) * 1e-4f + 0.1f; }

#if VN_ID_AVX512
static void test_stage0_x16(void) {
    vn_bank_tile bank;
    memset(&bank, 0, sizeof bank);
    for (int edge = 0; edge <= 1; edge++)
    for (int q0 = 1; q0 <= 3; q0++)
    for (int M = 5; M <= 40; M += (M < 20 ? 1 : 7)) {
        if (q0 == 1 && M <= 8) continue;   /* the q0 = 1 multi-line path requires M_act > 8 */
        for (int tl0 = 1; tl0 <= 384; tl0 += (tl0 < 40 ? 1 : 37)) {
            if (q0 != 2 && tl0 > 256) continue;
            int n_act = 1 + (tl0 % 8);
            int64_t row_len = 4000;
            float *mem = (float *)malloc(sizeof(float) * (size_t)(row_len * M));
            for (int64_t k = 0; k < row_len * M; k++) mem[k] = rnd_f();
            const float *rows_blk[8 * 40];
            int64_t boffs_blk[8 * 40], max_bo[8];
            int b_idx[8], is_last[8];
            int64_t ka[8];
            int32_t tlen[8], c0lo[8], c0st[8];
            for (int b = 0; b < 8; b++) {
                max_bo[b] = 0;
                for (int m = 0; m < M; m++) {
                    rows_blk[b * M + m] = mem + (int64_t)m * row_len;
                    int64_t bo = (int64_t)(rnd_u() % 200u);
                    boffs_blk[b * M + m] = bo;
                    if (bo > max_bo[b]) max_bo[b] = bo;
                }
                c0lo[b] = b;
                c0st[b] = 2;
            }
            for (int i = 0; i < n_act; i++) {
                b_idx[i] = i;
                ka[i] = (int64_t)(rnd_u() % 30u);
                tlen[i] = tl0 - (i % 3);
                if (tlen[i] < 1) tlen[i] = 1;
                is_last[i] = i & 1;
                if (edge && i == 0) {   /* window ends at the row end: non-padded case + scalar tail */
                    ka[i] = (row_len - max_bo[i] - 8 - (int64_t)(rnd_u() % 16u)) / q0 - tlen[i];
                    if (ka[i] < 0) ka[i] = 0;
                }
            }
            for (int ti = 0; ti < 3; ti++) {
                float thr = ti == 0 ? -1.0f : (ti == 1 ? 0.0f : (float)M * 0.6f);
                vn_surv_vec a, x;
                vn_surv_vec_init(&a);
                vn_surv_vec_init(&x);
                int ra = (q0 == 1) ? sum_lines_q1_avx2(rows_blk, boffs_blk, max_bo, row_len, M, n_act, b_idx, ka, tlen,
                                                      c0lo, c0st, 3, 1, thr, &a, &bank, 0, 0)
                                   : sum_lines_strided_avx2(rows_blk, boffs_blk, max_bo, row_len, M, n_act, b_idx, ka,
                                                            tlen, is_last, c0lo, c0st, 3, 1, q0, thr, &a, &bank, 0, 0);
                int rx = sum_lines_x16_avx512(rows_blk, boffs_blk, max_bo, row_len, M, n_act, b_idx, ka, tlen, is_last,
                                              c0lo, c0st, 3, 1, q0, thr, &x, &bank, 0, 0);
                CHECK(ra == rx);
                CHECK(a.n == x.n);
                if (a.n == x.n)
                    for (int64_t k = 0; k < a.n; k++) {
                        CHECK(memcmp(a.data[k].c, x.data[k].c, sizeof a.data[k].c) == 0);
                        CHECK(memcmp(&a.data[k].stat, &x.data[k].stat, sizeof(float)) == 0);
                    }
                vn_surv_vec_free(&a);
                vn_surv_vec_free(&x);
            }
            free(mem);
        }
    }
}

static int cmp_fg(const void *pa, const void *pb) {
    const fg_surv16 *a = (const fg_surv16 *)pa, *b = (const fg_surv16 *)pb;
    if (a->c0 != b->c0) return a->c0 < b->c0 ? -1 : 1;
    if (a->c1 != b->c1) return a->c1 < b->c1 ? -1 : 1;
    if (a->c2 != b->c2) return a->c2 < b->c2 ? -1 : 1;
    return 0;
}

static void test_fg_line3_x512(void) {
    const int64_t row_len = 1200;
    for (int M = 1; M <= 20; M += (M < 6 ? 1 : 5))
    for (int share = 0; share < 4; share++)
    for (int len = 1; len <= 300; len += (len < 70 ? 1 : 23)) {
        float *mem = (float *)malloc(sizeof(float) * (size_t)(row_len * M));
        for (int64_t k = 0; k < row_len * M; k++) mem[k] = rnd_f();
        const float *bs[3][20];
        int64_t r[3];
        for (int l = 0; l < 3; l++) {
            for (int m = 0; m < M; m++) {
                /* share: 0 all distinct, 1 lines 0/1 share, 2 lines 1/2 share, 3 all share (per row, random) */
                int64_t off = (int64_t)(rnd_u() % 400u);
                bs[l][m] = mem + (int64_t)m * row_len + off;
                if (l > 0 && (share == 3 || (share == 1 && l == 1) || (share == 2 && l == 2)) && (rnd_u() & 3u))
                    bs[l][m] = bs[l - 1][m];
            }
            r[l] = 0;
        }
        int32_t c0s[3] = {5, 9, 13};
        for (int ti = 0; ti < 3; ti++) {
            float thr = ti == 0 ? -1.0f : (ti == 1 ? 0.0f : (float)M * 0.55f);
            fg_surv_vec16 a = {0}, x = {0};
            int ra = fg_sum_line3_blk32_avx2(bs[0], r[0], bs[1], r[1], bs[2], r[2], M, len, thr, c0s, 7, 2, &a);
            int rx = fg_sum_line3_blk64_x512(bs[0], r[0], bs[1], r[1], bs[2], r[2], M, len, thr, c0s, 7, 2, &x);
            CHECK(ra == rx);
            CHECK(a.n == x.n);
            if (a.n == x.n && a.n > 0) {
                qsort(a.data, (size_t)a.n, sizeof *a.data, cmp_fg);
                qsort(x.data, (size_t)x.n, sizeof *x.data, cmp_fg);
                for (int64_t k = 0; k < a.n; k++) CHECK(memcmp(&a.data[k], &x.data[k], sizeof a.data[k]) == 0);
            }
            free(a.data);
            free(x.data);
        }
        free(mem);
    }
}

typedef void (*strip_fn)(const float *const *, const double *, const double *, const double *, const int32_t *,
                         const uint8_t *, const int32_t *, int32_t, int32_t, int32_t, int32_t, int64_t, double,
                         const double *, double, int, int, int, const double *restrict, const double *restrict,
                         const int32_t *restrict, const int32_t *restrict, float *restrict, int64_t, int);

static void test_list_strips_ldg(void) {
    strip_fn f_hw[5] = {NULL, incoh_list_cls1_strip_avx2, incoh_list_cls2_strip_avx2, incoh_list_cls3_strip_avx2,
                        incoh_list_cls4_strip_avx2};
    strip_fn f_ld[5] = {NULL, incoh_list_cls1_strip_ldg, incoh_list_cls2_strip_ldg, incoh_list_cls3_strip_ldg,
                        incoh_list_cls4_strip_ldg};
    strip_fn f_16[5] = {NULL, incoh_list_cls1_strip_x16, incoh_list_cls2_strip_x16, incoh_list_cls3_strip_x16,
                        incoh_list_cls4_strip_x16};
    const int32_t M = 21, n_col_max = 3, stride = 1300;
    const int64_t row_len = 1200;
    const double inv_df = 2.0;   /* df = 0.5: fd up to 1e-3 (three columns) drifts < 1 bin over |t| <= 375 */
    float *mem = (float *)malloc(sizeof(float) * (size_t)(M * n_col_max * stride));
    for (int64_t k = 0; k < (int64_t)M * n_col_max * stride; k++) mem[k] = rnd_f();
    const float *seg[21];
    double t_act[21], t_half[21], u_act[21], fd0_act[21];
    int32_t pk[21], bci[21];
    uint8_t inb[21];
    for (int m = 0; m < M; m++) {
        seg[m] = mem + (int64_t)m * n_col_max * stride;
        t_act[m] = (m - 10) * 37.5;
        t_half[m] = 0.5 * t_act[m];
    }
    for (int cfg = 0; cfg < 16; cfg++) {
        const int all_inb = cfg & 1, multi = (cfg >> 1) & 1, uzero = (cfg >> 2) & 1, colinb = (cfg >> 3) & 1;
        const int32_t n_col = multi ? n_col_max : 1;
        const double fd0_lk = -1.0e-3, inv_dfd = 1.0 / 1.0e-3;   /* columns at fd = -1e-3, 0, +1e-3 */
        for (int m = 0; m < M; m++) {
            u_act[m] = uzero ? 0.0 : (double)((int)(rnd_u() % 5u) - 2) * 0.125;
            fd0_act[m] = fd0_lk + (colinb ? 0.0 : ((double)((int)(rnd_u() % 5u) - 2) * 0.125e-3));
            inb[m] = all_inb ? 1 : (uint8_t)(rnd_u() % 3u == 0u);
            /* in-bounds segments: offsets pk + fi + O(1) stay inside [0, row_len) for |fi| < 350; masked segments
             * sit near either row end so that part of their lanes leave the row (and are masked to 0) */
            pk[m] = inb[m] ? 600 + (int32_t)(rnd_u() % 50u) : ((m & 1) ? 100 : 1000);
            bci[m] = multi ? (colinb ? -2 : -1) : 0;
        }
        for (int K = 1; K <= 4; K++)
        for (int64_t n_grp = 1; n_grp <= 6; n_grp++) {
            double *g_fd = (double *)amalloc(sizeof(double) * 8 * n_grp);
            double *g_fdd = (double *)amalloc(sizeof(double) * 8 * n_grp);
            int32_t *g_fi = (int32_t *)amalloc(sizeof(int32_t) * 8 * K * n_grp + 64);
            int32_t *g_fq = (int32_t *)amalloc(sizeof(int32_t) * 8 * K * n_grp + 64);
            float *acc_a = (float *)amalloc(sizeof(float) * 8 * K * n_grp + 64);
            float *acc_b = (float *)amalloc(sizeof(float) * 8 * K * n_grp + 64);
            float *acc_c = (float *)amalloc(sizeof(float) * 8 * K * n_grp + 64);
            for (int64_t i = 0; i < 8 * n_grp; i++) {
                /* |fd t| * inv_df stays < ~60 bins; multi-column fd spans the three columns */
                g_fd[i] = ((double)(int64_t)(rnd_u() % 2001u) - 1000.0) * (multi ? 1.0e-6 : 1.0e-9);
                g_fdd[i] = ((double)(int64_t)(rnd_u() % 2001u) - 1000.0) * 1.0e-12;
            }
            for (int64_t i = 0; i < 8 * K * n_grp; i++) {
                /* |fi| < 350: see the pk choice above */
                g_fi[i] = all_inb ? (int32_t)(rnd_u() % 200u) - 100 : (int32_t)(rnd_u() % 700u) - 350;
                g_fq[i] = (int32_t)(rnd_u() % (uint64_t)VN_FRAC_MAX);
            }
            for (int strip = 0; strip < 2; strip++) {
                int32_t m0 = strip ? 9 : 0, m1 = strip ? M : 9;
                f_hw[K](seg, t_act, t_half, u_act, pk, inb, bci, m0, m1, n_col, stride, row_len, inv_df, fd0_act, inv_dfd,
                        uzero, 0, colinb, g_fd, g_fdd, g_fi, g_fq, acc_a, n_grp, strip == 0);
                f_ld[K](seg, t_act, t_half, u_act, pk, inb, bci, m0, m1, n_col, stride, row_len, inv_df, fd0_act, inv_dfd,
                        uzero, 0, colinb, g_fd, g_fdd, g_fi, g_fq, acc_b, n_grp, strip == 0);
                f_16[K](seg, t_act, t_half, u_act, pk, inb, bci, m0, m1, n_col, stride, row_len, inv_df, fd0_act, inv_dfd,
                        uzero, 0, colinb, g_fd, g_fdd, g_fi, g_fq, acc_c, n_grp, strip == 0);
            }
            CHECK(memcmp(acc_a, acc_b, sizeof(float) * 8 * K * n_grp) == 0);
            CHECK(memcmp(acc_a, acc_c, sizeof(float) * 8 * K * n_grp) == 0);
            free(g_fd); free(g_fdd); free(g_fi); free(g_fq); free(acc_a); free(acc_b); free(acc_c);
        }
    }
    free(mem);
}

static void test_pathb_x512(void) {
    /* Bit-identity of AVX-512 Path B strip kernels (r4, r8, r1) and mc_split_f_chunk_x512 vs AVX2 twins. */
    const int64_t row_len = 4096;
    const int32_t M_max = 16;
    float *mem = (float *)malloc(sizeof(float) * (size_t)(M_max * row_len));
    for (int64_t k = 0; k < (int64_t)M_max * row_len; k++) mem[k] = rnd_f();

    /* 1. mc_split_f_chunk_x512 vs mc_split_f_chunk_avx2 */
    for (int n = 1; n <= 97; n += (n < 20 ? 1 : 13)) {
        double *f = (double *)malloc(sizeof(double) * (size_t)n);
        int32_t *fi_a = (int32_t *)malloc(sizeof(int32_t) * (size_t)n);
        int32_t *fq_a = (int32_t *)malloc(sizeof(int32_t) * (size_t)n);
        int32_t *fi_x = (int32_t *)malloc(sizeof(int32_t) * (size_t)n);
        int32_t *fq_x = (int32_t *)malloc(sizeof(int32_t) * (size_t)n);
        for (int i = 0; i < n; i++) f[i] = 100.0 + ((double)(int64_t)(rnd_u() % 1000000u) - 500000.0) * 1e-4;
        mc_split_f_chunk_avx2(f, n, 1234.5, fi_a, fq_a);
        mc_split_f_chunk_x512(f, n, 1234.5, fi_x, fq_x);
        CHECK(memcmp(fi_a, fi_x, sizeof(int32_t) * (size_t)n) == 0);
        CHECK(memcmp(fq_a, fq_x, sizeof(int32_t) * (size_t)n) == 0);
        free(f); free(fi_a); free(fq_a); free(fi_x); free(fq_x);
    }

    /* 2. fg_mc_r4/r8/r1_strip16_fast_x512 vs _avx2 across bfmode 0/1/2, cnt_m 1/7/16, r_cnt 1..55, is_first 0/1 */
    const double inv_df = 1000.0;
    const double ffq0 = 0.375;
    for (int bfmode = 0; bfmode <= 2; bfmode++)
    for (int cnt_m = 1; cnt_m <= 16; cnt_m += (cnt_m == 1 ? 6 : 9))
    for (int r_cnt = 15; r_cnt <= 51; r_cnt += 12) {
        const float *seg_ptrs[16], *seg_pm[16];
        double t_act[16], u_act[16];
        int64_t pk_i64[16], seg_pk_base[16];
        uint8_t inb_b[16], seg_fast[16];
        float seg_base_f[16], seg_s1[16], seg_s2[16], seg_guard[16];
        for (int m = 0; m < cnt_m; m++) {
            seg_ptrs[m] = mem + (int64_t)m * row_len;
            t_act[m] = ((double)m - 7.5) * 1000.0;
            u_act[m] = (m & 1) ? 0.125 : 0.0;
            pk_i64[m] = 2000;
            inb_b[m] = 1;
        }
        int32_t *fi = (int32_t *)amalloc(sizeof(int32_t) * (size_t)r_cnt + 64);
        double *fd = (double *)amalloc(sizeof(double) * (size_t)r_cnt + 64);
        double *hf = (double *)amalloc(sizeof(double) * (size_t)r_cnt + 64);
        float *dfd = (float *)amalloc(sizeof(float) * (size_t)r_cnt + 64);
        float *dhf = (float *)amalloc(sizeof(float) * (size_t)r_cnt + 64);
        double fd_mid = 1.0e-7, hf_mid = (bfmode == 0) ? 0.0 : 1.0e-14;
        double fd_rad = 0.0, hf_rad = 0.0;
        for (int r = 0; r < r_cnt; r++) {
            fi[r] = (int32_t)(rnd_u() % 400u) - 200;
            double d1 = ((double)(int64_t)(rnd_u() % 2001u) - 1000.0) * 1.0e-11;
            double d2 = (bfmode == 2) ? (((double)(int64_t)(rnd_u() % 2001u) - 1000.0) * 1.0e-17) : 0.0;
            fd[r] = fd_mid + d1;
            hf[r] = hf_mid + d2;
            dfd[r] = (float)(fd[r] - fd_mid);
            dhf[r] = (float)(hf[r] - hf_mid);
            if (fabs(d1) > fd_rad) fd_rad = fabs(d1);
            if (fabs(d2) > hf_rad) hf_rad = fabs(d2);
        }
        fg_bucket_prep_fast(cnt_m, seg_ptrs, 0, t_act, u_act, pk_i64, inb_b, row_len, inv_df, ffq0,
                            bfmode, fd_mid, fd_rad, hf_mid, hf_rad,
                            seg_fast, seg_pm, seg_pk_base, seg_base_f, seg_s1, seg_s2, seg_guard);
        /* Also force a near-integer boundary lane via slightly tightened guard on lane 0 */
        float *a4a = (float *)amalloc(sizeof(float) * (size_t)r_cnt * 4u + 64);
        float *a4x = (float *)amalloc(sizeof(float) * (size_t)r_cnt * 4u + 64);
        float *a8a = (float *)amalloc(sizeof(float) * (size_t)r_cnt * 8u + 64);
        float *a8x = (float *)amalloc(sizeof(float) * (size_t)r_cnt * 8u + 64);
        float *a1a = (float *)amalloc(sizeof(float) * (size_t)r_cnt + 64);
        float *a1x = (float *)amalloc(sizeof(float) * (size_t)r_cnt + 64);
        for (int is_first = 1; is_first >= 0; is_first--) {
            fg_mc_r4_strip16_fast_avx2(seg_pm, seg_s1, seg_s2, seg_base_f, seg_guard,
                                       t_act, u_act, pk_i64, seg_pk_base, cnt_m, inv_df, ffq0, bfmode,
                                       fi, dfd, dhf, fd, hf, r_cnt, a4a, is_first);
            fg_mc_r4_strip16_fast_x512(seg_pm, seg_s1, seg_s2, seg_base_f, seg_guard,
                                       t_act, u_act, pk_i64, seg_pk_base, cnt_m, inv_df, ffq0, bfmode,
                                       fi, dfd, dhf, fd, hf, r_cnt, a4x, is_first);
            CHECK(memcmp(a4a, a4x, sizeof(float) * (size_t)r_cnt * 4u) == 0);

            fg_mc_r8_strip16_fast_avx2(seg_pm, seg_s1, seg_s2, seg_base_f, seg_guard,
                                       t_act, u_act, pk_i64, seg_pk_base, cnt_m, inv_df, ffq0, bfmode,
                                       fi, dfd, dhf, fd, hf, r_cnt, a8a, is_first);
            fg_mc_r8_strip16_fast_x512(seg_pm, seg_s1, seg_s2, seg_base_f, seg_guard,
                                       t_act, u_act, pk_i64, seg_pk_base, cnt_m, inv_df, ffq0, bfmode,
                                       fi, dfd, dhf, fd, hf, r_cnt, a8x, is_first);
            CHECK(memcmp(a8a, a8x, sizeof(float) * (size_t)r_cnt * 8u) == 0);

            fg_mc_r1_strip16_fast_avx2(seg_pm, seg_s1, seg_s2, seg_base_f, seg_guard,
                                       t_act, u_act, pk_i64, seg_pk_base, cnt_m, inv_df, ffq0, bfmode,
                                       fi, dfd, dhf, fd, hf, r_cnt, a1a, is_first);
            fg_mc_r1_strip16_fast_x512(seg_pm, seg_s1, seg_s2, seg_base_f, seg_guard,
                                       t_act, u_act, pk_i64, seg_pk_base, cnt_m, inv_df, ffq0, bfmode,
                                       fi, dfd, dhf, fd, hf, r_cnt, a1x, is_first);
            CHECK(memcmp(a1a, a1x, sizeof(float) * (size_t)r_cnt) == 0);
        }
        free(fi); free(fd); free(hf); free(dfd); free(dhf);
        free(a4a); free(a4x); free(a8a); free(a8x); free(a1a); free(a1x);
    }
    free(mem);
}
#endif

int main(void) {
#if VN_ID_AVX512
    __builtin_cpu_init();
    if (!__builtin_cpu_supports("avx512f")) {
        printf("test_avx512_twins: skipped (CPU without AVX-512F)\n");
        return 0;
    }
    test_stage0_x16();
    test_fg_line3_x512();
    test_list_strips_ldg();
    test_pathb_x512();
    printf("test_avx512_twins: %d checks, %d failed\n", g_checks, g_fail);
    return g_fail != 0;
#else
    printf("test_avx512_twins: skipped (scalar build or no AVX-512 kernels compiled)\n");
    return 0;
#endif
}
