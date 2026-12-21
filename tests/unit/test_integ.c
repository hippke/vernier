/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Integration (ABI 3): the public R2-R4, R6 entry points (vn_bank_column, vn_bank_contains, vn_children_box,
 * vn_survivors_sort_arena) reject bad arguments, and the arena sort releases its scratch and equals the plain sort. */
#include <math.h>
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

static void fill(vn_survivors *s, int64_t n, uint32_t seed) {
    uint32_t x = seed;
    for (int64_t i = 0; i < n; i++) {
        x = x * 1664525u + 1013904223u;
        for (int d = 0; d < VN_NDIM; d++) s->t.c[d][i] = d == 3 ? 0 : (int32_t)((x >> (8 * d)) & 63) - 32;
        for (int d = 0; d < VN_NPHYS; d++) s->t.lam[d][i] = (double)s->t.c[d][i];
        s->t.parent[i] = i;
        s->t.shift_id[i] = x >> 28;
        s->stat[i] = (float)(x & 0xffff);
        s->flags[i] = s->cluster[i] = 0;
        s->aux[i] = 0;
    }
    s->t.n = n;
}

static void test_sort_arena(void) {
    vn_arena *a = NULL, *b = NULL;
    CHECK(vn_arena_create(0, &a) == VN_OK && vn_arena_create(0, &b) == VN_OK);
    vn_survivors s1, s2;
    const int64_t n = 5000;
    CHECK(vn_survivors_alloc(a, n, 0, &s1) == VN_OK && vn_survivors_alloc(b, n, 0, &s2) == VN_OK);
    fill(&s1, n, 7);
    fill(&s2, n, 7);
    size_t mark = vn_arena_mark(a);
    CHECK(vn_survivors_sort_arena(&s1, a) == VN_OK);
    CHECK(vn_arena_mark(a) == mark);           /* scratch released */
    CHECK(vn_arena_peak(a) >= mark + 3 * 8 * (size_t)n); /* and taken from this arena */
    CHECK(vn_survivors_sort(&s2) == VN_OK);
    int same = 1;
    for (int64_t i = 0; i < n; i++)
        for (int d = 0; d < VN_NDIM; d++) same &= s1.t.c[d][i] == s2.t.c[d][i];
    for (int64_t i = 0; i < n; i++) same &= s1.stat[i] == s2.stat[i] && s1.t.parent[i] == s2.t.parent[i];
    CHECK(same);
    CHECK(vn_survivors_sort_arena(&s2, NULL) == VN_OK);
    CHECK(vn_survivors_sort_arena(NULL, a) == VN_EINVAL);
    /* arena too small for the scratch: ENOMEM, survivors untouched */
    vn_arena *c = NULL;
    CHECK(vn_arena_create(1024, &c) == VN_OK);
    fill(&s1, n, 9);
    CHECK(vn_survivors_sort_arena(&s1, c) == VN_ENOMEM);
    vn_arena_destroy(c);
    vn_arena_destroy(a);
    vn_arena_destroy(b);
}

static void test_null_safety(void) {
    int32_t cr[3] = {0, 0, 0}, lo, hi, st, c[VN_NDIM] = {0, 0, 0, 0};
    CHECK(vn_bank_column(NULL, NULL, NULL, cr, &lo, &hi, &st) == VN_EINVAL);
    CHECK(vn_bank_contains(NULL, NULL, NULL, c, 0) == 0);
    int64_t m = -1;
    CHECK(vn_children_box(NULL, NULL, NULL, NULL, 0, 0, NULL, NULL, NULL, NULL, NULL, &m) == VN_EINVAL);
    vn_stage_spec s;
    memset(&s, 0, sizeof s);
    vn_bank_tile b;
    vn_box box;
    vn_tile_geom t;
    memset(&box, 0, sizeof box);
    memset(&t, 0, sizeof t);
    /* fftgrid without R1 steps or bin width: EINVAL (R1 geometry missing) */
    s.bank.kind = s.bank.lattice = VN_BANK_FFTGRID;
    box.f[0] = 100.0;
    box.f[1] = 100.1;
    t.f[0] = 100.0;
    t.f[1] = 100.1;
    t.f_c = 100.05;
    CHECK(vn_bank_realise(&s, &box, &t, NULL, &b) == VN_EINVAL);
    s.bank.f_bin_hz = 1.0 / 86400.0; /* now a 1-D bin grid */
    CHECK(vn_bank_realise(&s, &box, &t, NULL, &b) == VN_OK);
    CHECK(b.kind == VN_BANK_FFTGRID && b.gen[0][0] == s.bank.f_bin_hz);
    int64_t n = 0;
    CHECK(vn_bank_count(&b, &box, &t, &n) == VN_OK && n > 8600 && n < 8700);
}

/* Merged band series carry weight rows (sum a~^2, sum b~^2, sum a~ b~); fstat_seg's A, B, C are their
 * plain sums (not sums of squares as for the unmerged (a sqrt w, b sqrt w) rows). */
static void test_merged_weights(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);
    const int64_t n = 1024;
    vn_bandseries bs;
    memset(&bs, 0, sizeof bs);
    bs.n_det = 1;
    bs.n_chan = 2;
    bs.merged = 1;
    bs.n_samp = n;
    bs.stride = n;
    bs.t0_gps = 1000.0;
    bs.dt = 1.0;
    bs.f_het = 100.0;
    bs.ref_time_gps = 1000.0 + 0.5 * (double)n;
    bs.scale[0] = 1.0;
    bs.re = vn_arena_alloc(a, sizeof(float) * 2 * (size_t)n, 0);
    bs.im = vn_arena_alloc(a, sizeof(float) * 2 * (size_t)n, 0);
    bs.weight = vn_arena_alloc(a, sizeof(float) * 3 * (size_t)n, 0);
    CHECK(bs.re && bs.im && bs.weight);
    memset(bs.re, 0, sizeof(float) * 2 * (size_t)n);
    memset(bs.im, 0, sizeof(float) * 2 * (size_t)n);
    for (int64_t j = 0; j < n; j++) {
        bs.weight[j] = 2.0f;
        bs.weight[n + j] = 3.0f;
        bs.weight[2 * n + j] = 0.5f;
    }
    vn_tile_geom tile = {0, {99.8, 100.2}, {0.0, 0.0}, {0.0, 0.0}, 100.0, 0.0, 0.0, 0.4, 99.7, 100.3, 0, {0, 0}, {0, 0}, {0, 0}, 0, 0, 0 /* ABI 5 orbit */};
    vn_spectra_spec sp;
    memset(&sp, 0, sizeof sp);
    sp.kind = VN_SPEC_FSTAT_SEG;
    sp.emit = VN_EMIT_POWER;
    sp.T_seg = 256.0;
    sp.n_seg = 4;
    sp.segments.kind = VN_SEGSEL_ALL;
    sp.P = 1;
    sp.n_col_fd = sp.n_col_fdd = 1;
    vn_segspectra out;
    memset(&out, 0, sizeof out);
    vn_status st = vn_spectra(&sp, &bs, &tile, NULL, a, &out, NULL);
    CHECK(st == VN_OK);
    if (st == VN_OK && out.abc) {
        for (int s = 0; s < out.n_seg; s++) {
            double A = out.abc[3 * s], B = out.abc[3 * s + 1], C = out.abc[3 * s + 2];
            CHECK(A > 0 && fabs(B / A - 1.5) < 1e-12 && fabs(C / A - 0.25) < 1e-12);
        }
    }
    vn_arena_destroy(a);
}

int main(void) {
    test_merged_weights();
    test_sort_arena();
    test_null_safety();
    if (fails) {
        fprintf(stderr, "test_integ: %d failures\n", fails);
        return 1;
    }
    printf("test_integ: all passed\n");
    return 0;
}
