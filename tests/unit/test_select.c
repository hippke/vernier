/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Select unit tests: threshold with the R7 guard, out-of-box filter, deterministic sort (input-order independent),
 * union-find clusters (ids, heads), per-cluster and per-tile caps with declare / drop_lowest / error, counters. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "vernier.h"

static int fails = 0;
#define CHECK(c)                                                                                                       \
    do {                                                                                                               \
        if (!(c)) {                                                                                                    \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #c);                                               \
            fails++;                                                                                                   \
        }                                                                                                              \
    } while (0)

typedef struct { int32_t c0, c1, c2; float stat; uint32_t flags; } pt;

static void fill(vn_survivors *s, const pt *p, int n, const int *perm) {
    for (int k = 0; k < n; k++) {
        int i = perm ? perm[k] : k;
        s->t.c[0][k] = p[i].c0;
        s->t.c[1][k] = p[i].c1;
        s->t.c[2][k] = p[i].c2;
        s->t.c[3][k] = 0;
        for (int d = 0; d < 3; d++) s->t.lam[d][k] = 1e-3 * p[i].c0 + d;
        s->t.parent[k] = i % 5;
        s->t.shift_id[k] = 0;
        s->stat[k] = p[i].stat;
        s->flags[k] = p[i].flags;
        s->cluster[k] = 0;
        s->aux[k] = 0;
    }
    s->t.n = n;
}

static vn_select_spec spec0(float x) {
    vn_select_spec sp;
    memset(&sp, 0, sizeof sp);
    sp.kind = VN_SEL_FIXED;
    sp.x = x;
    sp.overflow = VN_OVF_DECLARE;
    return sp;
}

/* a loud cluster of 30 points (a 6 x 5 block at even spacing), a pair, 5 isolated noise points, 3 sub-threshold
 * points, 1 out-of-box */
static int scene(pt *p) {
    int n = 0;
    for (int i = 0; i < 6; i++)
        for (int j = 0; j < 5; j++) p[n++] = (pt){100 + 2 * i, 40 + j, 0, 20.0f + (float)(i * 5 + j), 0};
    p[n++] = (pt){-50, 0, 0, 12.0f, 0};
    p[n++] = (pt){-49, 1, 1, 13.0f, 0};
    for (int k = 0; k < 5; k++) p[n++] = (pt){1000 * (k + 1), -300 * k, 7 * k, 10.5f + k, 0};
    p[n++] = (pt){0, 0, 0, 9.0f, 0};
    p[n++] = (pt){5, 5, 5, 9.99f, 0};
    p[n++] = (pt){7, 7, 7, 10.0f * (1.0f - 0.5e-6f), 0}; /* passes through the guard */
    p[n++] = (pt){9, 9, 9, 50.0f, VN_SF_OUT_OF_BOX};
    return n;
}

static void test_basic(vn_arena *a) {
    pt p[64];
    int n = scene(p);
    vn_survivors s;
    CHECK(vn_survivors_alloc(a, n, 1, &s) == VN_OK);
    fill(&s, p, n, NULL);
    vn_select_spec sp = spec0(10.0f);
    vn_select_stats st;
    vn_counters cnt;
    vn_counters_zero(&cnt);
    CHECK(vn_select_apply(&sp, &s, a, &st, &cnt) == VN_OK);
    /* 30 + 2 + 5 + guard point = 38; out-of-box dropped (but counted as passing) */
    CHECK(st.n_in == n && st.n_out == 38);
    CHECK(cnt.u[VN_U_SURVIVOR] == 39);
    CHECK(st.n_clusters == 1 + 1 + 5 + 1);
    CHECK(st.n_overflows == 0 && st.n_declared == 0);
    /* sorted by c0 */
    for (int64_t i = 1; i < s.t.n; i++) CHECK(s.t.c[0][i - 1] <= s.t.c[0][i]);
    /* cluster ids in order of first member, one head per cluster = loudest */
    uint32_t maxid = 0;
    int heads = 0;
    for (int64_t i = 0; i < s.t.n; i++) {
        CHECK(s.cluster[i] >= 1 && s.cluster[i] <= maxid + 1);
        if (s.cluster[i] > maxid) maxid = s.cluster[i];
        if (s.flags[i] & VN_SF_CLUSTER_HEAD) {
            heads++;
            for (int64_t j = 0; j < s.t.n; j++)
                if (s.cluster[j] == s.cluster[i]) CHECK(s.stat[j] <= s.stat[i]);
        }
    }
    CHECK(heads == 8);
    printf("select basic: %lld in, %lld out, %lld clusters\n", (long long)st.n_in, (long long)st.n_out,
           (long long)st.n_clusters);
}

static void test_caps(vn_arena *a) {
    pt p[64];
    int n = scene(p);
    vn_survivors s;
    vn_select_stats st;
    vn_counters cnt;
    /* per-cluster cap 10, declare: the 30-cluster is declared, nothing dropped */
    CHECK(vn_survivors_alloc(a, n, 1, &s) == VN_OK);
    fill(&s, p, n, NULL);
    vn_select_spec sp = spec0(10.0f);
    sp.cap_per_cluster = 10;
    vn_counters_zero(&cnt);
    CHECK(vn_select_apply(&sp, &s, a, &st, &cnt) == VN_OK);
    int decl = 0;
    for (int64_t i = 0; i < s.t.n; i++) decl += (s.flags[i] & VN_SF_CAP_DECLARED) != 0;
    CHECK(st.n_out == 38 && decl == 30 && st.n_declared == 30 && st.n_overflows == 1);
    CHECK(cnt.u[VN_U_CAP_OVERFLOW] == 1);
    for (int64_t i = 0; i < s.t.n; i++)
        if (s.flags[i] & VN_SF_CAP_DECLARED) CHECK(s.flags[i] & VN_SF_FOLLOWUP);
    /* drop_lowest: the 10 loudest of the cluster stay */
    fill(&s, p, n, NULL);
    sp.overflow = VN_OVF_DROP_LOWEST;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_OK);
    CHECK(st.n_out == 38 - 20);
    int big = 0;
    for (int64_t i = 0; i < s.t.n; i++)
        if (s.t.c[0][i] >= 100 && s.t.c[0][i] < 200) {
            big++;
            CHECK(s.stat[i] >= 40.0f);
        }
    CHECK(big == 10);
    /* error */
    fill(&s, p, n, NULL);
    sp.overflow = VN_OVF_ERROR;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_ECAP);
    /* per-tile cap 20 with declare: the largest cluster (30) is declared, then 8 live <= 20 */
    fill(&s, p, n, NULL);
    sp = spec0(10.0f);
    sp.cap_per_tile = 20;
    vn_counters_zero(&cnt);
    CHECK(vn_select_apply(&sp, &s, a, &st, &cnt) == VN_OK);
    CHECK(st.n_declared == 30 && st.n_overflows == 1 && st.n_out == 38);
    /* per-tile cap 5: then the pair (size 2, then by loudness) and singles follow until <= 5 live */
    fill(&s, p, n, NULL);
    sp.cap_per_tile = 5;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_OK);
    int live = 0;
    for (int64_t i = 0; i < s.t.n; i++) live += !(s.flags[i] & VN_SF_CAP_DECLARED);
    CHECK(live <= 5 && live >= 4);
    /* declared singles are the loudest singles: the live ones are quieter than every declared single */
    printf("select caps: per-tile 5 -> %d live, %lld declared in %lld clusters\n", live, (long long)st.n_declared,
           (long long)st.n_overflows);
    /* per-tile drop_lowest keeps the 5 loudest */
    fill(&s, p, n, NULL);
    sp.overflow = VN_OVF_DROP_LOWEST;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_OK);
    CHECK(s.t.n == 5);
    for (int64_t i = 0; i < s.t.n; i++) CHECK(s.stat[i] >= 45.0f);
    /* invalid */
    sp.cap_per_tile = -1;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_EINVAL);
    CHECK(vn_select_apply(NULL, &s, a, &st, NULL) == VN_EINVAL);
}

/* random large scene: output identical for any input order (determinism) */
static void test_determinism(vn_arena *a) {
    int n = 20000;
    pt *p = malloc(sizeof(pt) * (size_t)n);
    int *perm = malloc(sizeof(int) * (size_t)n);
    vn_rng_stream r = vn_rng_stream_make(4, 0, 0, VN_RNG_TEST, 0);
    for (int i = 0; i < n; i++) {
        p[i].c0 = (int32_t)(vn_rng_u01(&r, 4 * (uint64_t)i) * 3000);
        p[i].c1 = (int32_t)(vn_rng_u01(&r, 4 * (uint64_t)i + 1) * 60);
        p[i].c2 = (int32_t)(vn_rng_u01(&r, 4 * (uint64_t)i + 2) * 6);
        p[i].stat = (float)(vn_rng_u01(&r, 4 * (uint64_t)i + 3) * 20.0);
        p[i].flags = 0;
        perm[i] = i;
    }
    vn_survivors s1, s2;
    CHECK(vn_survivors_alloc(a, n, 0, &s1) == VN_OK);
    CHECK(vn_survivors_alloc(a, n, 0, &s2) == VN_OK);
    for (int i = n - 1; i > 0; i--) {
        int j = (int)(vn_rng_u01(&r, 1000000 + (uint64_t)i) * (i + 1));
        int t = perm[i];
        perm[i] = perm[j];
        perm[j] = t;
    }
    fill(&s1, p, n, NULL);
    fill(&s2, p, n, perm);
    for (int k = 0; k < n; k++) s2.t.parent[k] = perm[k] % 5; /* parent follows the point */
    vn_select_spec sp = spec0(5.0f);
    sp.cap_per_cluster = 50;
    sp.cap_per_tile = 9000;
    vn_select_stats a1, a2;
    CHECK(vn_select_apply(&sp, &s1, a, &a1, NULL) == VN_OK);
    CHECK(vn_select_apply(&sp, &s2, a, &a2, NULL) == VN_OK);
    int same = a1.n_out == a2.n_out && a1.n_clusters == a2.n_clusters && a1.n_declared == a2.n_declared;
    for (int64_t i = 0; same && i < s1.t.n; i++)
        same = s1.t.c[0][i] == s2.t.c[0][i] && s1.t.c[1][i] == s2.t.c[1][i] && s1.t.c[2][i] == s2.t.c[2][i] &&
               s1.stat[i] == s2.stat[i] && s1.flags[i] == s2.flags[i] && s1.cluster[i] == s2.cluster[i] &&
               s1.t.lam[0][i] == s2.t.lam[0][i];
    printf("select determinism (n = %d, shuffled input): %lld out, %lld clusters, %lld declared: %s\n", n,
           (long long)a1.n_out, (long long)a1.n_clusters, (long long)a1.n_declared, same ? "identical" : "DIFFER");
    CHECK(same);
    /* vn_survivors_sort alone */
    fill(&s2, p, n, perm);
    CHECK(vn_survivors_sort(&s2) == VN_OK);
    for (int64_t i = 1; i < s2.t.n; i++)
        CHECK(s2.t.c[0][i - 1] < s2.t.c[0][i] || (s2.t.c[0][i - 1] == s2.t.c[0][i] && s2.t.c[1][i - 1] <= s2.t.c[1][i]));
    CHECK(vn_survivors_sort(NULL) == VN_EINVAL);
    free(p);
    free(perm);
}

/* regression test: cap_per_tile DECLARE on a poisoned reused arena (used to read uninitialized head[i] for non-roots) */
static void test_reused_arena_cap_overflow(vn_arena *a) {
    size_t mk = vn_arena_mark(a);
    void *poison = vn_arena_alloc(a, 1u << 20, 0);
    CHECK(poison != NULL);
    if (poison) memset(poison, 0xA5, 1u << 20);
    vn_arena_release(a, mk);

    int n = 4000;
    pt *p = malloc(sizeof(pt) * (size_t)n);
    vn_rng_stream r = vn_rng_stream_make(99, 0, 0, VN_RNG_TEST, 0);
    for (int i = 0; i < n; i++) {
        p[i].c0 = (int32_t)(vn_rng_u01(&r, 4 * (uint64_t)i) * 400);
        p[i].c1 = (int32_t)(vn_rng_u01(&r, 4 * (uint64_t)i + 1) * 10);
        p[i].c2 = 0;
        p[i].stat = (float)(10.0 + vn_rng_u01(&r, 4 * (uint64_t)i + 3) * 20.0);
        p[i].flags = 0;
    }
    vn_survivors s;
    CHECK(vn_survivors_alloc(a, n, 0, &s) == VN_OK);
    fill(&s, p, n, NULL);
    vn_select_spec sp = spec0(5.0f);
    sp.cap_per_tile = 500;
    vn_select_stats st;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_OK);
    int64_t live = 0;
    for (int64_t i = 0; i < s.t.n; i++) live += !(s.flags[i] & VN_SF_CAP_DECLARED);
    CHECK(live <= 500 && st.n_declared > 0 && st.n_out == n);
    /* drop_lowest per-cluster cap with many clusters */
    fill(&s, p, n, NULL);
    sp.cap_per_tile = 0;
    sp.cap_per_cluster = 3;
    sp.overflow = VN_OVF_DROP_LOWEST;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_OK);
    CHECK(st.n_out < n && st.n_out > 0);
    free(p);
    vn_arena_release(a, mk);
}

/* Independent O(n^2) brute-force reference for clustering + heads + cluster ids on sorted survivors. */
static void ref_cluster_and_check(vn_arena *a, const char *tag, int n, const int32_t (*coords)[4],
                                  const float *stats, const int32_t rad_in[4]) {
    vn_survivors s;
    CHECK(vn_survivors_alloc(a, n, 0, &s) == VN_OK);
    for (int i = 0; i < n; i++) {
        for (int d = 0; d < 4; d++) s.t.c[d][i] = coords[i][d];
        for (int d = 0; d < 3; d++) s.t.lam[d][i] = 0.0;
        s.t.parent[i] = i;
        s.t.shift_id[i] = 0;
        s.stat[i] = stats[i];
        s.flags[i] = 0;
        s.cluster[i] = 0;
        s.aux[i] = 0;
    }
    s.t.n = n;
    vn_select_spec sp = spec0(-1e30f);
    for (int d = 0; d < 4; d++) sp.cluster_radius[d] = rad_in[d];
    vn_select_stats st;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_OK);
    CHECK(st.n_out == n);

    /* Compute exact brute-force connected components on the sorted output s. */
    int32_t rad[4];
    int allz = (rad_in[0] == 0 && rad_in[1] == 0 && rad_in[2] == 0 && rad_in[3] == 0);
    for (int d = 0; d < 4; d++) rad[d] = allz ? 2 : rad_in[d];
    int *p = malloc(sizeof(int) * (size_t)(n > 0 ? n : 1));
    int *cid = malloc(sizeof(int) * (size_t)(n > 0 ? n : 1));
    int *head = malloc(sizeof(int) * (size_t)(n > 0 ? n : 1));
    for (int i = 0; i < n; i++) p[i] = i;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            int ok = 1;
            for (int d = 0; d < 4; d++) {
                int64_t df = (int64_t)s.t.c[d][j] - (int64_t)s.t.c[d][i];
                if (df < -rad[d] || df > rad[d]) { ok = 0; break; }
            }
            if (ok) {
                int ri = i, rj = j;
                while (p[ri] != ri) ri = p[ri];
                while (p[rj] != rj) rj = p[rj];
                if (ri < rj) p[rj] = ri; else if (rj < ri) p[ri] = rj;
            }
        }
    }
    int nc = 0;
    for (int i = 0; i < n; i++) {
        int r = i;
        while (p[r] != r) r = p[r];
        p[i] = r;
        if (r == i) { cid[i] = ++nc; head[i] = i; }
        else if (s.stat[i] > s.stat[head[r]]) head[r] = i;
    }
    if (st.n_clusters != nc) {
        fprintf(stderr, "FAIL %s: nc=%lld ref=%d\n", tag, (long long)st.n_clusters, nc);
        fails++;
    }
    int bad = 0;
    for (int i = 0; i < n; i++) {
        if ((int)s.cluster[i] != cid[p[i]]) bad++;
        int is_head = (s.flags[i] & VN_SF_CLUSTER_HEAD) != 0;
        int want_head = (head[p[i]] == i);
        if (is_head != want_head) bad++;
    }
    if (bad) {
        fprintf(stderr, "FAIL %s: %d mismatches vs brute-force reference\n", tag, bad);
        fails++;
    }
    free(p);
    free(cid);
    free(head);
}

/* Exhaustive clustering tests covering every path: 1D, 2D fast3, 2D general (div0>4 & large span),
 * 3D dense3, 3D sparse fast3 (span_k2 small & large), 3D general, 4D, and INT32_MIN/INT32_MAX corners. */
static void test_cluster_paths_and_extremes(vn_arena *a) {
    size_t mk = vn_arena_mark(a);
    vn_rng_stream r = vn_rng_stream_make(20261219, 0, 0, VN_RNG_TEST, 0);
    const int n = 320;
    int32_t (*c)[4] = malloc(sizeof(*c) * (size_t)n);
    float *st = malloc(sizeof(float) * (size_t)n);
    int32_t rad2[4] = {0, 0, 0, 0};

    /* 1. 1D path (c1..c3 constant, negative + positive) */
    for (int i = 0; i < n; i++) {
        c[i][0] = (int32_t)(vn_rng_u01(&r, 5 * (uint64_t)i) * 400) - 200;
        c[i][1] = -7; c[i][2] = 42; c[i][3] = 0;
        st[i] = (float)(10.0 + (i % 7)); /* intentional stat ties! */
    }
    ref_cluster_and_check(a, "1d_rad2", n, c, st, rad2);
    int32_t rad1d_0[4] = {0, 1, 0, 0};
    ref_cluster_and_check(a, "1d_rad0", n, c, st, rad1d_0);

    /* 2. 2D fast3 path (rad=2, span_k1 <= 16384, dense 3x3 cells with negative coords) */
    for (int i = 0; i < n; i++) {
        c[i][0] = (int32_t)(vn_rng_u01(&r, 10000 + 5 * (uint64_t)i) * 40) - 20;
        c[i][1] = (int32_t)(vn_rng_u01(&r, 10001 + 5 * (uint64_t)i) * 24) - 12;
        c[i][2] = 0; c[i][3] = 0;
        st[i] = (float)(10.0 + (i % 5));
    }
    ref_cluster_and_check(a, "2d_fast3_dense", n, c, st, rad2);

    /* 3. 2D general path: rad=[5,3,0,0] (div0 > 4) and rad=[1,0,0,0] and huge span_k1 > 16384 */
    int32_t rad2d_big[4] = {5, 3, 0, 0};
    ref_cluster_and_check(a, "2d_gen_div6", n, c, st, rad2d_big);
    int32_t rad2d_10[4] = {1, 0, 0, 0};
    ref_cluster_and_check(a, "2d_gen_rad10", n, c, st, rad2d_10);
    c[0][1] = -100000; c[1][1] = 100000; /* forces span_k1 > 16384 -> cluster_2d_i32 */
    ref_cluster_and_check(a, "2d_gen_hugespan", n, c, st, rad2);

    /* 4. 3D dense3 path (rad=2, (span_k1+1)*(span_k2+1) <= 16384, dense 3x3x3 cubes) */
    for (int i = 0; i < n; i++) {
        c[i][0] = (int32_t)(vn_rng_u01(&r, 20000 + 5 * (uint64_t)i) * 18) - 9;
        c[i][1] = (int32_t)(vn_rng_u01(&r, 20001 + 5 * (uint64_t)i) * 18) - 9;
        c[i][2] = (int32_t)(vn_rng_u01(&r, 20002 + 5 * (uint64_t)i) * 12) - 6;
        c[i][3] = 0;
        st[i] = (float)(10.0 + (i % 4));
    }
    ref_cluster_and_check(a, "3d_dense3", n, c, st, rad2);

    /* 5. 3D sparse fast3 path: (span_k1+1)*(span_k2+1) > 16384, span_k1 <= 32768 */
    c[0][1] = -600; c[1][1] = 600;   /* span_k1 = 400 */
    c[2][2] = -300; c[3][2] = 300;   /* span_k2 = 200 -> product = 80000 > 16384, both <= 16383 */
    ref_cluster_and_check(a, "3d_fast3_d12", n, c, st, rad2);
    c[2][2] = -100000; c[3][2] = 100000; /* span_k2 > 16383 -> non-fast_d12 branch in cluster_3d_fast3 */
    ref_cluster_and_check(a, "3d_fast3_wide2", n, c, st, rad2);

    /* 6. 3D general path: div0 > 4 and span_k1 > 32768 */
    int32_t rad3d_big[4] = {6, 1, 3, 0};
    ref_cluster_and_check(a, "3d_gen_div7", n, c, st, rad3d_big);
    c[0][1] = -200000; c[1][1] = 200000; /* span_k1 > 32768 -> cluster_3d_i32 */
    ref_cluster_and_check(a, "3d_gen_hugespan", n, c, st, rad2);

    /* 7. 4D path */
    for (int i = 0; i < n; i++) {
        c[i][0] = (int32_t)(vn_rng_u01(&r, 30000 + 5 * (uint64_t)i) * 10) - 5;
        c[i][1] = (int32_t)(vn_rng_u01(&r, 30001 + 5 * (uint64_t)i) * 10) - 5;
        c[i][2] = (int32_t)(vn_rng_u01(&r, 30002 + 5 * (uint64_t)i) * 10) - 5;
        c[i][3] = (int32_t)(vn_rng_u01(&r, 30003 + 5 * (uint64_t)i) * 10) - 5;
        st[i] = (float)(10.0 + (i % 3));
    }
    ref_cluster_and_check(a, "4d_rad2", n, c, st, rad2);
    int32_t rad4d_m[4] = {1, 2, 0, 3};
    ref_cluster_and_check(a, "4d_mixed", n, c, st, rad4d_m);

    /* 8. INT32_MIN / INT32_MAX coordinate corners (zero signed-overflow UB!) */
    int32_t ext[16][4] = {
        {INT32_MIN, INT32_MIN, 0, 0},
        {INT32_MIN + 2, INT32_MIN + 1, 0, 0},
        {INT32_MIN + 3, INT32_MIN + 1, 0, 0},
        {INT32_MIN + 6, INT32_MIN, 0, 0},
        {INT32_MAX - 3, INT32_MAX - 2, 0, 0},
        {INT32_MAX - 1, INT32_MAX, 0, 0},
        {INT32_MAX, INT32_MAX, 0, 0},
        {INT32_MIN, INT32_MAX, 0, 0},
        {INT32_MAX, INT32_MIN, 0, 0},
        {-3, -3, 0, 0}, {-1, -1, 0, 0}, {0, 0, 0, 0}, {2, 2, 0, 0}, {3, 3, 0, 0},
        {INT32_MIN, 0, INT32_MIN, 0}, {INT32_MAX, 0, INT32_MAX, 0},
    };
    float est[16];
    for (int i = 0; i < 16; i++) est[i] = 15.0f + (float)(i % 3);
    ref_cluster_and_check(a, "ext_2d3d_rad2", 16, ext, est, rad2);
    int32_t rad_ext0[4] = {0, 0, 1, 0};
    ref_cluster_and_check(a, "ext_rad0", 16, ext, est, rad_ext0);

    free(c);
    free(st);
    vn_arena_release(a, mk);
}

/* Edge-case tests for ties (sort keys, cluster heads, cap overflow order) and exact cap boundaries. */
static void test_ties_and_cap_boundaries(vn_arena *a) {
    size_t mk = vn_arena_mark(a);

    /* A. Sort tie-breaking: identical c[0..3], differing by shift_id, parent, stat (+0/-0), aux */
    {
        vn_survivors s;
        CHECK(vn_survivors_alloc(a, 8, 0, &s) == VN_OK);
        float neg0 = -0.0f, pos0 = +0.0f;
        int32_t sh[8]  = {1, 0, 0, 0, 0, 0, 0, 0};
        int64_t pa[8]  = {0, 2, 1, 1, 1, 1, 1, 1};
        float   sv[8]  = {5.0f, 5.0f, 5.0f, 5.0f, neg0, pos0, 5.0f, 5.0f};
        int32_t ax[8]  = {0, 0, 9, 3, 0, 0, 3, 1};
        for (int i = 0; i < 8; i++) {
            s.t.c[0][i] = 10; s.t.c[1][i] = 20; s.t.c[2][i] = 30; s.t.c[3][i] = 0;
            for (int d = 0; d < 3; d++) s.t.lam[d][i] = (double)i;
            s.t.shift_id[i] = (uint32_t)sh[i];
            s.t.parent[i] = pa[i];
            s.stat[i] = sv[i];
            s.flags[i] = 0; s.cluster[i] = 0; s.aux[i] = ax[i];
        }
        s.t.n = 8;
        CHECK(vn_survivors_sort_arena(&s, a) == VN_OK);
        /* Expected order: shift 0 before shift 1; parent 1 before 2; fbits(+0)=0 < fbits(5.0) < fbits(-0)=0x80000000;
         * for identical (shift=0, parent=1, stat=5.0), aux 1 < 3 <= 3 < 9! */
        CHECK(s.t.shift_id[7] == 1);
        CHECK(s.t.parent[6] == 2);
        CHECK(s.stat[0] == 0.0f && s.t.lam[0][0] == 5.0); /* +0.0f first */
        CHECK(s.aux[1] == 1 && s.aux[2] == 3 && s.aux[3] == 3 && s.aux[4] == 9);
        CHECK(s.t.lam[0][2] == 3.0 && s.t.lam[0][3] == 6.0); /* stability preserved */
        CHECK(s.t.lam[0][5] == 4.0); /* -0.0f has sign bit 0x80000000 > fbits(5.0f) */
        /* Calling sort again must be a no-op */
        CHECK(vn_survivors_sort_arena(&s, a) == VN_OK);
    }

    /* B. Exact cap boundaries & tie-breaking: 4 isolated clusters of sizes (3, 3, 3, 2):
     *   C1 (c0=0..2):  size 3, stats [20, 20, 15] -> head must be index 0 (tie -> lowest idx), hstat 20
     *   C2 (c0=20..22): size 3, stats [15, 25, 25] -> head must be index 4 (tie -> lowest idx), hstat 25
     *   C3 (c0=40..42): size 3, stats [20, 10, 20] -> head must be index 6 (tie -> lowest idx), hstat 20
     *   C4 (c0=60..61): size 2, stats [30, 30]     -> head must be index 9, hstat 30
     *   Total n = 11.
     */
    pt pts[11] = {
        {0, 0, 0, 20.0f, 0}, {1, 0, 0, 20.0f, 0}, {2, 0, 0, 15.0f, 0},
        {20, 0, 0, 15.0f, 0}, {21, 0, 0, 25.0f, 0}, {22, 0, 0, 25.0f, 0},
        {40, 0, 0, 20.0f, 0}, {41, 0, 0, 10.0f, 0}, {42, 0, 0, 20.0f, 0},
        {60, 0, 0, 30.0f, 0}, {61, 0, 0, 30.0f, 0},
    };
    vn_survivors s;
    CHECK(vn_survivors_alloc(a, 11, 0, &s) == VN_OK);
    vn_select_stats st;

    /* B1: cap_per_cluster == 3 (exact boundary: NO overflow!) and cap_per_tile == 11 (exact boundary: NO overflow!) */
    fill(&s, pts, 11, NULL);
    vn_select_spec sp = spec0(5.0f);
    sp.cap_per_cluster = 3;
    sp.cap_per_tile = 11;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_OK);
    CHECK(st.n_clusters == 4 && st.n_overflows == 0 && st.n_declared == 0 && st.n_out == 11);
    /* Verify head tie-breaking (lowest index per cluster) */
    CHECK((s.flags[0] & VN_SF_CLUSTER_HEAD) && !(s.flags[1] & VN_SF_CLUSTER_HEAD));
    CHECK((s.flags[4] & VN_SF_CLUSTER_HEAD) && !(s.flags[5] & VN_SF_CLUSTER_HEAD));
    CHECK((s.flags[6] & VN_SF_CLUSTER_HEAD) && !(s.flags[8] & VN_SF_CLUSTER_HEAD));
    CHECK((s.flags[9] & VN_SF_CLUSTER_HEAD) && !(s.flags[10] & VN_SF_CLUSTER_HEAD));

    /* B2: cap_per_tile == 10 (1 over boundary -> declares 1 cluster: C2 has size 3 & loudest hstat 25!) */
    fill(&s, pts, 11, NULL);
    sp.cap_per_cluster = 0;
    sp.cap_per_tile = 10;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_OK);
    CHECK(st.n_overflows == 1 && st.n_declared == 3);
    CHECK(!(s.flags[0] & VN_SF_CAP_DECLARED) && (s.flags[3] & VN_SF_CAP_DECLARED) &&
          (s.flags[4] & VN_SF_CAP_DECLARED) && (s.flags[5] & VN_SF_CAP_DECLARED) &&
          !(s.flags[6] & VN_SF_CAP_DECLARED));

    /* B3: cap_per_tile == 7 (live 11 -> declare C2 (live=8) -> still >7 -> tie between C1 (size 3, hstat 20, id 1)
     * and C3 (size 3, hstat 20, id 3) -> MUST declare C1 (lower cluster id), leaving live = 5 <= 7!) */
    fill(&s, pts, 11, NULL);
    sp.cap_per_tile = 7;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_OK);
    CHECK(st.n_overflows == 2 && st.n_declared == 6);
    CHECK((s.flags[0] & VN_SF_CAP_DECLARED) && (s.flags[3] & VN_SF_CAP_DECLARED) &&
          !(s.flags[6] & VN_SF_CAP_DECLARED) && !(s.flags[9] & VN_SF_CAP_DECLARED));

    /* B4: combined cap_per_cluster=2 + cap_per_tile=2 (DECLARE): per-cluster declares C1,C2,C3 (9 pts),
     * leaving live=2 <= cap_per_tile=2, so C4 must NOT be declared! */
    fill(&s, pts, 11, NULL);
    sp.cap_per_cluster = 2;
    sp.cap_per_tile = 2;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_OK);
    CHECK(st.n_overflows == 3 && st.n_declared == 9 && !(s.flags[9] & VN_SF_CAP_DECLARED));

    /* B5: cap_per_cluster=2 DROP_LOWEST: C1 keeps [0,1] (stats 20,20; drops idx 2 stat 15),
     * C2 keeps [4,5] (25,25; drops idx 3), C3 keeps [6,8] (20,20; drops idx 7), C4 keeps [9,10].
     * Re-marked heads must be lowest remaining index per cluster! */
    fill(&s, pts, 11, NULL);
    sp.overflow = VN_OVF_DROP_LOWEST;
    sp.cap_per_cluster = 2;
    sp.cap_per_tile = 0;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_OK);
    CHECK(st.n_out == 8 && st.n_overflows == 3);
    CHECK(s.t.c[0][0] == 0 && s.t.c[0][1] == 1 && s.t.c[0][2] == 21 && s.t.c[0][3] == 22 &&
          s.t.c[0][4] == 40 && s.t.c[0][5] == 42 && s.t.c[0][6] == 60 && s.t.c[0][7] == 61);
    CHECK((s.flags[0] & VN_SF_CLUSTER_HEAD) && !(s.flags[1] & VN_SF_CLUSTER_HEAD));
    CHECK((s.flags[2] & VN_SF_CLUSTER_HEAD) && !(s.flags[3] & VN_SF_CLUSTER_HEAD));
    CHECK((s.flags[4] & VN_SF_CLUSTER_HEAD) && !(s.flags[5] & VN_SF_CLUSTER_HEAD));
    CHECK((s.flags[6] & VN_SF_CLUSTER_HEAD) && !(s.flags[7] & VN_SF_CLUSTER_HEAD));

    /* B6: cap_per_tile=5 DROP_LOWEST across stat ties:
     * sorted by stat desc then idx asc: (9:30), (10:30), (4:25), (5:25), (0:20), (1:20), (6:20), (8:20)...
     * Top 5 MUST keep indices {0, 4, 5, 9, 10} (in sorted order: c0 = 0, 21, 22, 60, 61)! */
    fill(&s, pts, 11, NULL);
    sp.overflow = VN_OVF_DROP_LOWEST;
    sp.cap_per_cluster = 0;
    sp.cap_per_tile = 5;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_OK);
    CHECK(st.n_out == 5 && st.n_overflows == 1);
    CHECK(s.t.c[0][0] == 0 && s.t.c[0][1] == 21 && s.t.c[0][2] == 22 && s.t.c[0][3] == 60 && s.t.c[0][4] == 61);
    CHECK((s.flags[0] & VN_SF_CLUSTER_HEAD) && (s.flags[1] & VN_SF_CLUSTER_HEAD) &&
          !(s.flags[2] & VN_SF_CLUSTER_HEAD) && (s.flags[3] & VN_SF_CLUSTER_HEAD) &&
          !(s.flags[4] & VN_SF_CLUSTER_HEAD));

    /* B7: all-OOB / empty-after-filter + negative radius validation */
    fill(&s, pts, 11, NULL);
    for (int i = 0; i < 11; i++) s.flags[i] = VN_SF_OUT_OF_BOX | VN_SF_CAP_DECLARED;
    sp = spec0(5.0f);
    vn_counters cnt;
    vn_counters_zero(&cnt);
    CHECK(vn_select_apply(&sp, &s, a, &st, &cnt) == VN_OK);
    CHECK(st.n_in == 11 && st.n_out == 0 && st.n_clusters == 0 && cnt.u[VN_U_SURVIVOR] == 11);
    sp.cluster_radius[1] = -1;
    CHECK(vn_select_apply(&sp, &s, a, &st, NULL) == VN_EINVAL);

    printf("select edges (all paths + ties + cap boundaries): ok\n");
    vn_arena_release(a, mk);
}

int main(void) {
    vn_arena *a = NULL;
    if (vn_arena_create(0, &a) != VN_OK) return 1;
    test_basic(a);
    test_caps(a);
    test_determinism(a);
    test_reused_arena_cap_overflow(a);
    test_cluster_paths_and_extremes(a);
    test_ties_and_cap_boundaries(a);
    vn_arena_destroy(a);
    if (fails) {
        fprintf(stderr, "test_select: %d failures\n", fails);
        return 1;
    }
    printf("test_select: all passed\n");
    return 0;
}
