/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Stage-0 kernels (INCOH_DIRECT impl "s0k") bit-identity: vn_s0k_task against the brute-force fp32 left-to-right line sums
 * main computes (v = x_0; v += x_1; ...; keep iff v >= thr), on random tasks of 1..64 lines with shared / distinct
 * rows, q0 = 1, 2, 3 (residue sub-rows), jittered track offsets, ragged interior ranges and relative alignments,
 * M_act 2..131 (odd / even / quad
 * remainders), and adversarial powers: NaN, +-inf, -0, negatives, subnormals, 1e30, values just below a code step
 * ((q + 1) / A - ulp, the worst case of the guard) and thresholds equal to a template's fp32 sum (ties) or one ulp
 * above it.  Every ISA the CPU and the build support (scalar reference, AVX2, AVX-512BW) and K = 1, 2, 4 must give
 * exactly the reference survivor list (templates and statistic bits).  The source is included so the static
 * primitives are reachable. */
#pragma GCC diagnostic ignored "-Wunused-function"
#include "../../src/combine/incoh_s0k.c"
#include <stdio.h>

static int g_fail = 0, g_checks = 0, g_surv = 0;
#define CHECK(c) do { g_checks++; if (!(c)) { g_fail++; if (g_fail < 20) fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #c); } } while (0)

static uint64_t rs = 0x9E3779B97F4A7C15ull;
static uint64_t rnd_u(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static double rnd_d(void) { return (double)(rnd_u() >> 11) * (1.0 / 9007199254740992.0); }

typedef struct { int32_t c0, c1; uint32_t bits; } rec;
static int cmp_rec(const void *a, const void *b) {
    const rec *x = (const rec *)a, *y = (const rec *)b;
    if (x->c1 != y->c1) return x->c1 < y->c1 ? -1 : 1;
    if (x->c0 != y->c0) return x->c0 < y->c0 ? -1 : 1;
    return 0;
}
static uint32_t fbits(float v) { uint32_t u; memcpy(&u, &v, 4); return u; }

static int collect(const vn_surv_vec *sv, rec *out) {
    for (int64_t i = 0; i < sv->n; i++) {
        out[i].c0 = sv->data[i].c[0];
        out[i].c1 = sv->data[i].c[1];
        out[i].bits = fbits(sv->data[i].stat);
    }
    qsort(out, (size_t)sv->n, sizeof *out, cmp_rec);
    return (int)sv->n;
}

static float rnd_power(int adv) {
    double u = rnd_d();
    if (adv) {
        uint64_t r = rnd_u() % 1000u;
        if (r == 0) return NAN;
        if (r == 1) return INFINITY;
        if (r == 2) return -INFINITY;
        if (r == 3) return -0.0f;
        if (r < 8) return -(float)(5.0 * rnd_d());
        if (r < 10) return 1e-40f;
        if (r == 10) return 1e30f;
    }
    return (float)(-2.0 * log(1.0 - u) * (1.0 + (u > 0.999 ? 20.0 : 0.0)));   /* ~chi2_2, a few strong lines */
}

/* One random task; returns 0 if the kernel declined it. */
static void one_task(int it) {
    const int adv = (it % 3) != 0;
    const int32_t M = 2 + (int32_t)(rnd_u() % 130u);
    const int nb = 1 + (int)(rnd_u() % (unsigned)VN_S0K_NB_MAX);
    const int n_col = 1 + (int)(rnd_u() % 4u);
    const int32_t q0 = 1 + (int32_t)(rnd_u() % 3u);
    const int64_t row_len = 700 + (int64_t)(rnd_u() % 3000u) * q0;
    const size_t stride = (size_t)row_len + 8u;
    float *mem = (float *)malloc(sizeof(float) * (size_t)M * (size_t)n_col * stride);
    const float **seg_base = (const float **)malloc(sizeof(float *) * (size_t)M);
    for (int32_t m = 0; m < M; m++) {
        seg_base[m] = mem + (size_t)m * (size_t)n_col * stride;
        for (size_t k = 0; k < (size_t)n_col * stride; k++) mem[(size_t)m * n_col * stride + k] = rnd_power(adv);
    }
    /* lines: per segment a track offset shared by all lines plus a small per-line drift, column mostly shared */
    const int64_t nk = 200 + (int64_t)(rnd_u() % 2500u);
    const float **rows_blk = (const float **)malloc(sizeof(float *) * (size_t)nb * (size_t)M);
    int64_t *boffs = (int64_t *)malloc(sizeof(int64_t) * (size_t)nb * (size_t)M);
    int64_t klo[VN_S0K_NB_MAX], khi[VN_S0K_NB_MAX], koff[VN_S0K_NB_MAX];
    int32_t c0lo[VN_S0K_NB_MAX], c0st[VN_S0K_NB_MAX];
    const int drift = (int)(rnd_u() % 4u);
    for (int32_t m = 0; m < M; m++) {
        int64_t t0 = (int64_t)(rnd_u() % 300u) - 100;
        int c_shared = (int)(rnd_u() % (unsigned)n_col);
        for (int b = 0; b < nb; b++) {
            int c = (rnd_u() % 8u == 0) ? (int)(rnd_u() % (unsigned)n_col) : c_shared;
            rows_blk[b * M + m] = seg_base[m] + (size_t)c * stride;
            boffs[b * M + m] = t0 + (int64_t)((drift * b * m) / (M + 1)) + (int64_t)(rnd_u() % 3u);
        }
    }
    int64_t bin_min = INT64_MAX;
    for (int b = 0; b < nb; b++) {
        int64_t mn = INT64_MAX, mx = INT64_MIN;
        for (int32_t m = 0; m < M; m++) {
            if (boffs[b * M + m] < mn) mn = boffs[b * M + m];
            if (boffs[b * M + m] > mx) mx = boffs[b * M + m];
        }
        int64_t nkb = nk - (int64_t)(rnd_u() % 50u);
        klo[b] = (mn < 0) ? (-mn + q0 - 1) / q0 : 0;
        klo[b] += (int64_t)(rnd_u() % 7u);
        khi[b] = (row_len - 1 - mx) / q0 + 1;
        if (khi[b] > nkb) khi[b] = nkb;
        if (rnd_u() % 10u == 0) khi[b] = klo[b];   /* empty line */
        if (khi[b] < klo[b]) khi[b] = klo[b];
        c0lo[b] = 3 * b;
        c0st[b] = 2;
        int64_t bin0 = boffs[b * M] + klo[b] * q0;
        if (khi[b] > klo[b] && bin0 < bin_min) bin_min = bin0;
    }
    int64_t k_end_max = 0;
    for (int b = 0; b < nb; b++) {
        koff[b] = (khi[b] > klo[b]) ? (boffs[b * M] + klo[b] * q0 - bin_min) / q0 : 0;
        if (khi[b] > klo[b] && koff[b] + khi[b] - klo[b] > k_end_max) k_end_max = koff[b] + khi[b] - klo[b];
    }
    /* threshold: a quantile of the template sums, a tie with one template, or one ulp above it */
    int64_t ntpl = 0;
    for (int b = 0; b < nb; b++) ntpl += khi[b] - klo[b];
    if (ntpl == 0) goto done;
    float *sums = (float *)malloc(sizeof(float) * (size_t)ntpl);
    {
        int64_t p = 0;
        /* plant a worst-case template: every power just below a code step of the stage's scale */
        int bp = (int)(rnd_u() % (unsigned)nb);
        if (khi[bp] > klo[bp] && it % 4 == 1) {
            int64_t kp = klo[bp] + (int64_t)(rnd_u() % (uint64_t)(khi[bp] - klo[bp]));
            float A = 64.0f;
            for (int32_t m = 0; m < M; m++) {
                float *row = (float *)rows_blk[bp * M + m];
                row[boffs[bp * M + m] + kp * q0] = nextafterf((float)(1 + (int)(rnd_u() % 400u)) / A, 0.0f);
            }
        }
        for (int b = 0; b < nb; b++)
            for (int64_t k = klo[b]; k < khi[b]; k++) {
                float v = rows_blk[b * M][boffs[b * M] + k * q0];
                for (int32_t m = 1; m < M; m++) v += rows_blk[b * M + m][boffs[b * M + m] + k * q0];
                sums[p++] = v;
            }
        float thr;
        int mode = it % 4;
        int64_t pick = (int64_t)(rnd_u() % (uint64_t)ntpl);
        if (mode == 1) {   /* the largest finite sum (the planted template when present): tie */
            thr = -INFINITY;
            for (int64_t i = 0; i < ntpl; i++) if (isfinite(sums[i]) && sums[i] > thr) thr = sums[i];
        } else if (mode == 2) thr = sums[pick];
        else if (mode == 3) thr = nextafterf(sums[pick], INFINITY);
        else thr = (float)(2.0 * M * (1.0 + 2.0 * rnd_d() / sqrt((double)M)));
        if (!(thr > 0.0f) || !isfinite(thr)) thr = (float)(2.0 * M + 3.0);

        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        vn_surv_vec ref;
        vn_surv_vec_init(&ref);
        for (int b = 0; b < nb; b++)
            for (int64_t k = klo[b]; k < khi[b]; k++) {
                float v = rows_blk[b * M][boffs[b * M] + k * q0];
                for (int32_t m = 1; m < M; m++) v += rows_blk[b * M + m][boffs[b * M + m] + k * q0];
                if (v >= thr) s0k_emit(&ref, &bank, c0lo[b] + (int32_t)k * c0st[b], 5 + 2 * b, 7, 0, v);
            }
        rec *rr = (rec *)malloc(sizeof(rec) * (size_t)(ref.n + 1));
        int nref = collect(&ref, rr);
        g_surv += nref;

        vn_s0k_screen sc;
        if (vn_s0k_screen_make(thr, M, &sc)) {
            int isas[3] = {VN_S0K_ISA_SCALAR, VN_S0K_ISA_AVX2, VN_S0K_ISA_AVX512BW}, n_isa = 1;
#if VN_COMB_AVX2
            n_isa = 2;
#if S0K_HAVE_512
            __builtin_cpu_init();
            if (__builtin_cpu_supports("avx512bw")) n_isa = 3;
#endif
#endif
            for (int ii = 0; ii < n_isa; ii++) {
                for (int K = 1; K <= 4; K *= 2) {
                    vn_s0k_qcopy qc;   /* fresh lazy copy per run: blocks are filled by the task itself */
                    CHECK(vn_s0k_qcopy_alloc(&qc, seg_base, M, n_col, stride, row_len, q0, sc.A, isas[ii]));
                    vn_s0k_opts o = {1, isas[ii], K, 0};
                    vn_s0k_ws *ws = vn_s0k_ws_new(M);
                    vn_surv_vec sv;
                    vn_surv_vec_init(&sv);
                    int r = vn_s0k_task(ws, &o, &sc, &qc, rows_blk, boffs, M, nb, klo, khi, koff, k_end_max, row_len, q0,
                                        c0lo, c0st, 5, 2, 7, 0, thr, &sv, &bank);
                    if (r == 1) {
                        rec *rs2 = (rec *)malloc(sizeof(rec) * (size_t)(sv.n + 1));
                        int ns = collect(&sv, rs2);
                        CHECK(ns == nref);
                        if (ns == nref) {
                            int same = 1;
                            for (int i = 0; i < ns; i++)
                                if (rs2[i].c0 != rr[i].c0 || rs2[i].c1 != rr[i].c1 || rs2[i].bits != rr[i].bits) same = 0;
                            CHECK(same);
                        } else if (g_fail < 20) {
                            fprintf(stderr, "  it %d isa %d K %d M %d nb %d thr %.9g: %d vs %d\n", it, isas[ii], K, M, nb, thr, ns, nref);
                        }
                        free(rs2);
                    } else {
                        CHECK(r == -1);
                    }
                    vn_surv_vec_free(&sv);
                    vn_s0k_ws_free(ws);
                    vn_s0k_qcopy_free(&qc);
                }
            }
        }
        free(rr);
        vn_surv_vec_free(&ref);
    }
    free(sums);
done:
    free(rows_blk);
    free(boffs);
    free(seg_base);
    free(mem);
}

/* The guard on its own: every value just below a code step, at many thresholds and M. */
static void guard_sweep(void) {
    for (int32_t M = 1; M <= 2048; M = M * 3 / 2 + 1) {
        for (int t = 0; t < 200; t++) {
            float thr = (float)(M * (0.5 + 10.0 * rnd_d()));
            vn_s0k_screen sc;
            if (!vn_s0k_screen_make(thr, M, &sc)) continue;
            /* x_m just below (q_m + 1) / A, scaled so that the fp32 sum lands at or just above thr */
            float x[2048];
            uint32_t qs = 0;
            float v = 0.0f;
            double target = (double)thr / M * sc.A;
            for (int32_t m = 0; m < M; m++) {
                int q = (int)floor(target - 0.5 + rnd_d());
                if (q < 0) q = 0;
                x[m] = nextafterf((float)(q + 1) / sc.A, 0.0f);
            }
            for (int pass = 0; pass < 64; pass++) {
                v = x[0];
                for (int32_t m = 1; m < M; m++) v += x[m];
                if (v >= thr) break;
                int32_t m = (int32_t)(rnd_u() % (uint32_t)M);
                x[m] = nextafterf(x[m] + 1.0f / sc.A, 0.0f);
            }
            if (!(v >= thr)) continue;
            qs = 0;
            for (int32_t m = 0; m < M; m++) qs += s0k_q1(x[m], sc.A);
            CHECK((qs > 65535u ? 65535u : qs) >= (uint32_t)sc.C);
        }
    }
}

/* 8-bit L2-slab screen unit tests (both u8-u16 and u8-u8 across scalar, AVX2, AVX-512BW). */
static void q8_guard_sweep(void) {
    for (int u8_acc = 0; u8_acc <= 1; u8_acc++) {
        setenv("VERNIER_S0K_Q8", u8_acc ? "u8" : "u16", 1);
        for (int32_t M = 2; M <= 256; M = M * 3 / 2 + 1) {
            for (int t = 0; t < 150; t++) {
                float thr = (float)(M * (1.0 + 9.0 * rnd_d()));
                vn_q8_screen sc;
                if (!vn_q8_screen_make(thr, M, 0, VN_VAR_BCC, 1, 1, &sc)) continue;
                float x[256];
                double target = (double)thr / M * sc.A;
                for (int32_t m = 0; m < M; m++) {
                    int q = (int)floor(target - 0.5 + rnd_d());
                    if (q < 0) q = 0;
                    if (q > 253) q = 253;
                    x[m] = nextafterf((float)(q + 1) / sc.A, 0.0f);
                }
                float v = 0.0f;
                for (int pass = 0; pass < 64; pass++) {
                    v = x[0];
                    for (int32_t m = 1; m < M; m++) v += x[m];
                    if (v >= thr) break;
                    int32_t m = (int32_t)(rnd_u() % (uint32_t)M);
                    x[m] = nextafterf(x[m] + 1.0f / sc.A, 0.0f);
                }
                if (!(v >= thr)) continue;
                int sat = 0;
                uint32_t qs = 0;
                uint32_t lim = u8_acc ? 255u : 65535u;
                for (int32_t m = 0; m < M; m++) {
                    qs += q8_one(x[m], sc.A, &sat);
                    if (qs > lim) qs = lim;
                }
                if (u8_acc) CHECK(qs >= (uint32_t)sc.C);
                else CHECK(sat || qs >= (uint32_t)sc.C);
            }
        }
    }
    unsetenv("VERNIER_S0K_Q8");
}

static void q8_one_task(int it) {
    const int adv = (it % 3) != 0;
    const int32_t M = 9 + (int32_t)(rnd_u() % 80u);
    const int nb = 1 + (int)(rnd_u() % 16u);
    const int32_t q0 = (it % 2 == 0) ? 2 : 3;
    const int64_t n_sub = 300 + (int64_t)(rnd_u() % 600u);
    const int64_t row_len = n_sub * q0 + (int64_t)(rnd_u() % (unsigned)q0);
    const size_t stride = (size_t)row_len + 8u;
    float *mem = (float *)malloc(sizeof(float) * (size_t)M * stride);
    for (int32_t m = 0; m < M; m++)
        for (size_t k = 0; k < stride; k++) mem[(size_t)m * stride + k] = rnd_power(adv);
    const float **rows_blk = (const float **)malloc(sizeof(float *) * (size_t)nb * (size_t)M);
    int64_t *boffs = (int64_t *)malloc(sizeof(int64_t) * (size_t)nb * (size_t)M);
    int64_t klo[16], khi[16], off_v[16];
    int32_t c0lo[16], c0st[16], tlen_v[16];
    int b_idx[16];
    int n_act = 0;
    for (int b = 0; b < nb; b++) {
        int64_t mx = 0;
        for (int32_t m = 0; m < M; m++) {
            rows_blk[b * M + m] = mem + (size_t)m * stride;
            int64_t bo = (int64_t)(rnd_u() % 20u);
            boffs[b * M + m] = bo;
            if (bo > mx) mx = bo;
        }
        klo[b] = (int64_t)(rnd_u() % 5u);
        int64_t max_k = (row_len - 1 - mx) / q0 + 1;
        int64_t len = 1 + (int64_t)(rnd_u() % 260u);
        khi[b] = klo[b] + len;
        if (khi[b] > max_k) khi[b] = max_k;
        c0lo[b] = 5 * b;
        c0st[b] = 2;
        if (khi[b] > klo[b]) {
            b_idx[n_act] = b;
            off_v[n_act] = 0;
            tlen_v[n_act] = (int32_t)(khi[b] - klo[b]);
            n_act++;
        }
    }
    if (n_act == 0) goto q8_done;
    float thr = (float)(2.0 * M * (1.0 + 1.5 * rnd_d() / sqrt((double)M)));
    vn_bank_tile bank;
    memset(&bank, 0, sizeof bank);
    vn_surv_vec ref;
    vn_surv_vec_init(&ref);
    for (int i = 0; i < n_act; i++) {
        int b = b_idx[i];
        for (int64_t k = klo[b]; k < khi[b]; k++) {
            float v = rows_blk[b * M][boffs[b * M] + k * q0];
            for (int32_t m = 1; m < M; m++) v += rows_blk[b * M + m][boffs[b * M + m] + k * q0];
            if (v >= thr) s0k_emit(&ref, &bank, c0lo[b] + (int32_t)k * c0st[b], 5 + 2 * b, 7, 0, v);
        }
    }
    rec *rr = (rec *)malloc(sizeof(rec) * (size_t)(ref.n + 1));
    int nref = collect(&ref, rr);
    g_surv += nref;

    int isas[3] = {VN_S0K_ISA_SCALAR, VN_S0K_ISA_AVX2, VN_S0K_ISA_AVX512BW}, n_isa = 1;
#if VN_COMB_AVX2
    n_isa = 2;
#if S0K_HAVE_512
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx512bw")) n_isa = 3;
#endif
#endif
    const int64_t d_ssub = ((row_len / q0 + 128) + 63) & ~63ll;
    uint8_t *slab = (uint8_t *)malloc((size_t)M * (size_t)q0 * (size_t)d_ssub);
    const uint8_t **q8_ptrs = (const uint8_t **)malloc((size_t)nb * (size_t)M * sizeof(uint8_t *));
    int64_t ka_act[16];
    for (int i = 0; i < n_act; i++) ka_act[i] = klo[b_idx[i]];

    for (int u8_acc = 0; u8_acc <= 1; u8_acc++) {
        setenv("VERNIER_S0K_Q8", u8_acc ? "u8" : "u16", 1);
        for (int ii = 0; ii < n_isa; ii++) {
            vn_q8_screen sc;
            if (!vn_q8_screen_make(thr, M, 0, VN_VAR_BCC, 1, 1, &sc)) continue;
            sc.isa = isas[ii];
            int any_sat = 0;
            for (int32_t m = 0; m < M; m++) {
                uint8_t *db = slab + (size_t)m * (size_t)q0 * (size_t)d_ssub;
                int sat = vn_q8_deint_q23(mem + (size_t)m * stride, db, db + d_ssub, (q0 == 3) ? (db + 2 * d_ssub) : NULL,
                                          row_len / q0, (int32_t)(row_len % q0), q0, sc.A, sc.isa);
                if (sat) any_sat = 1;
                for (int b = 0; b < nb; b++) {
                    int64_t bo0 = boffs[b * M + m] + klo[b] * q0;
                    q8_ptrs[b * M + m] = db + (size_t)(bo0 % q0) * (size_t)d_ssub + (size_t)(bo0 / q0);
                }
            }
            if (!sc.u8_acc && any_sat) continue; /* u8-u16 falls back to fp32 on sat */
            vn_q8_cand cand;
            memset(&cand, 0, sizeof cand);
            vn_surv_vec sv;
            vn_surv_vec_init(&sv);
            CHECK(vn_q8_tile_screen(&cand, &sc, q8_ptrs, M, n_act, b_idx, ka_act, off_v, tlen_v,
                                    rows_blk, boffs, q0, c0lo, c0st, 5, 2, 7, 0, thr, &sv, &bank));
            CHECK(vn_q8_replay(&cand, rows_blk, boffs, M, q0, c0lo, c0st, 5, 2, 7, 0, thr, &sv, &bank));
            rec *rs2 = (rec *)malloc(sizeof(rec) * (size_t)(sv.n + 1));
            int ns = collect(&sv, rs2);
            CHECK(ns == nref);
            if (ns == nref) {
                int same = 1;
                for (int i = 0; i < ns; i++)
                    if (rs2[i].c0 != rr[i].c0 || rs2[i].c1 != rr[i].c1 || rs2[i].bits != rr[i].bits) same = 0;
                CHECK(same);
            } else if (g_fail < 20) {
                fprintf(stderr, "  q8 it %d u8_acc %d isa %d M %d q0 %d thr %.6g: %d vs %d\n",
                        it, u8_acc, isas[ii], M, q0, thr, ns, nref);
            }
            free(rs2);
            vn_surv_vec_free(&sv);
            vn_q8_cand_free(&cand);
        }
    }
    unsetenv("VERNIER_S0K_Q8");
    free(q8_ptrs);
    free(slab);
    free(rr);
    vn_surv_vec_free(&ref);
q8_done:
    free(rows_blk);
    free(boffs);
    free(mem);
}

int main(void) {
    guard_sweep();
    for (int it = 0; it < 400; it++) one_task(it);
    q8_guard_sweep();
    for (int it = 0; it < 300; it++) q8_one_task(it);
    printf("test_s0k: %d checks, %d reference survivors, %d failures\n", g_checks, g_surv, g_fail);
    return g_fail ? 1 : 0;
}
