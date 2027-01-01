/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Core unit tests: status strings, build info, counters, FFT classes, arena, Philox RNG, NULL-argument safety of
 * every public entry point. Run by `make test`. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "vernier.h"

static int n_fail = 0, n_check = 0;
#define CHECK(cond)                                                                    \
    do {                                                                               \
        n_check++;                                                                     \
        if (!(cond)) {                                                                 \
            n_fail++;                                                                  \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);            \
        }                                                                              \
    } while (0)

static void test_status(void) {
    for (int s = 0; s < VN_NSTATUS; s++) {
        const char *m = vn_strerror((vn_status)s);
        CHECK(m && strncmp(m, "VN_", 3) == 0);
    }
    CHECK(strstr(vn_strerror(VN_ENOTIMPL), "ENOTIMPL") != NULL);
    CHECK(strstr(vn_strerror((vn_status)999), "unknown") != NULL);
    vn_build_info b = vn_build();
    CHECK(b.abi == VN_ABI_VERSION);
    CHECK(strcmp(b.version, VN_VERSION_STRING) == 0);
#ifdef VN_SCALAR
    CHECK(b.avx2 == 0);
#endif
    printf("build: abi %d version %s avx2 %d openmp %d fftw %d (%s)\n", b.abi, b.version, b.avx2, b.openmp, b.fftw,
           b.fftw_version);
}

static void test_counters(void) {
    for (int u = 0; u < VN_NUNITS; u++) CHECK(vn_unit_name((vn_unit)u) != NULL);
    CHECK(vn_unit_name(VN_NUNITS) == NULL);
    for (int p = 0; p < VN_NPRIM; p++) CHECK(vn_prim_name((vn_prim)p) != NULL);
    CHECK(strcmp(vn_unit_name(VN_U_PASS_SAMPLE), "pass_sample") == 0);
    CHECK(strcmp(vn_unit_name(VN_U_SUM_TERM), "sum_term") == 0);
    /* FFT classes */
    CHECK(vn_fft_class(1) == 0);
    CHECK(vn_fft_class(1 << 18) == 18);
    CHECK(vn_fft_class(3 << 10) == VN_FFT_MAXLOG2 + 10);
    CHECK(vn_fft_class(5) == 2 * VN_FFT_MAXLOG2);
    CHECK(vn_fft_class(9 << 4) == 3 * VN_FFT_MAXLOG2 + 4);
    CHECK(vn_fft_class(7) == -1);
    CHECK(vn_fft_class(15) == -1);
    CHECK(vn_fft_class(0) == -1);
    for (int c = 0; c < VN_FFT_NCLASS; c++) {
        int64_t n = vn_fft_class_size(c);
        CHECK(n > 0 && vn_fft_class(n) == c);
    }
    CHECK(vn_fft_class_size(-1) == -1 && vn_fft_class_size(VN_FFT_NCLASS) == -1);
    vn_counters a, b;
    vn_counters_zero(&a);
    vn_counters_zero(&b);
    vn_count(&a, VN_U_SUM_TERM, 7);
    CHECK(vn_count_fft(&a, 1 << 20, 3) == VN_OK);
    CHECK(vn_count_fft(&a, 7, 1) == VN_EINVAL);
    a.ns[VN_P_SPECTRA] = 1.5;
    vn_counters_add(&b, &a);
    vn_counters_add(&b, &a);
    CHECK(b.u[VN_U_SUM_TERM] == 14);
    CHECK(b.u[VN_U_FFT_CALL] == 6);
    CHECK(b.fft_calls[20] == 6);
    CHECK(b.ns[VN_P_SPECTRA] == 3.0);
    vn_count(NULL, VN_U_SUM_TERM, 1); /* NULL counters are allowed */
}

static void test_arena(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(4u << 20, &a) == VN_OK && a);
    float *x = vn_arena_alloc(a, 1000 * sizeof(float), 0);
    CHECK(x && ((uintptr_t)x % VN_ALIGN) == 0);
    for (int i = 0; i < 1000; i++) x[i] = (float)i;
    size_t m = vn_arena_mark(a);
    void *y = vn_arena_alloc(a, 3u << 20, 4096); /* forces a second chunk */
    CHECK(y && ((uintptr_t)y % 4096) == 0);
    CHECK(vn_arena_alloc(a, 2u << 20, 0) == NULL); /* over the 4 MB limit */
    CHECK(vn_arena_peak(a) >= (3u << 20));
    vn_arena_release(a, m);
    CHECK(vn_arena_used(a) == m);
    void *z = vn_arena_alloc(a, 1u << 20, 0);
    CHECK(z != NULL);
    CHECK(x[999] == 999.0f); /* memory before the mark is untouched */
    CHECK(vn_arena_alloc(a, 16, 3) == NULL); /* bad alignment */
    CHECK(vn_arena_limit(a) == (4u << 20));
    vn_survivors s;
    CHECK(vn_survivors_alloc(a, 100, 1, &s) == VN_OK);
    CHECK(s.t.cap == 100 && s.t.n == 0 && s.stage == 1 && s.stat && s.t.c[3] && s.t.lam[2] && s.aux);
    vn_arena_destroy(a);
    vn_arena *u = NULL;
    CHECK(vn_arena_create(0, &u) == VN_OK); /* unlimited */
    for (int i = 0; i < 10; i++) CHECK(vn_arena_alloc(u, 1u << 20, 0) != NULL);
    vn_arena_destroy(u);
    /* Thread-local chunk pool recycling preserves exact accounting and limit enforcement across create/destroy cycles */
    size_t peak0 = 0, used0 = 0;
    for (int iter = 0; iter < 4; iter++) {
        vn_arena *r = NULL;
        CHECK(vn_arena_create(8u << 20, &r) == VN_OK && r);
        uint8_t *p1 = vn_arena_alloc(r, 2u << 20, 64);
        uint8_t *p2 = vn_arena_alloc(r, 3u << 20, 4096);
        CHECK(p1 && p2 && ((uintptr_t)p1 % 64) == 0 && ((uintptr_t)p2 % 4096) == 0);
        memset(p1, 0xA0 + iter, 4096);
        memset(p2, 0x50 + iter, 4096);
        CHECK(vn_arena_alloc(r, 4u << 20, 0) == NULL); /* still respects 8 MB limit */
        if (iter == 0) {
            used0 = vn_arena_used(r);
            peak0 = vn_arena_peak(r);
        } else {
            CHECK(vn_arena_used(r) == used0 && vn_arena_peak(r) == peak0);
        }
        CHECK(p1[0] == (uint8_t)(0xA0 + iter) && p2[0] == (uint8_t)(0x50 + iter));
        vn_arena_destroy(r);
    }
    /* Intra-tile pool mremap reuse, prefaulted prefix tracking, and drain on tile exit */
    {
        extern void vn_x_arena_tile_begin(size_t max_bytes);
        extern void vn_x_arena_tile_end(void);
        extern size_t vn_x_arena_prefaulted_bytes(const vn_arena *a, const void *ptr);
        vn_x_arena_tile_begin(32u << 20);
        vn_arena *t1 = NULL, *t2 = NULL;
        CHECK(vn_arena_create(16u << 20, &t1) == VN_OK && t1);
        uint8_t *q1 = vn_arena_alloc(t1, 6u << 20, 64);
        CHECK(q1 && ((uintptr_t)q1 % 64) == 0);
        memset(q1, 0x33, 6u << 20);
        vn_arena_destroy(t1);
        CHECK(vn_arena_create(16u << 20, &t2) == VN_OK && t2);
        uint8_t *q2 = vn_arena_alloc(t2, 12u << 20, 64);
        CHECK(q2 && ((uintptr_t)q2 % 64) == 0);
        CHECK(vn_arena_used(t2) == (12u << 20) && vn_arena_peak(t2) == (12u << 20));
#if defined(__linux__) && !defined(VN_GPU)
        CHECK(vn_x_arena_prefaulted_bytes(t2, q2) >= (6u << 20));
#endif
        memset(q2, 0x77, 12u << 20);
        CHECK(q2[0] == 0x77 && q2[(12u << 20) - 1] == 0x77);
        vn_arena_destroy(t2);
        vn_x_arena_tile_end();
    }
}

static void test_philox(void) {
    /* Random123 kat_vectors, philox4x32 R = 10 */
    struct { uint32_t ctr[4], key[2], out[4]; } kat[3] = {
        {{0, 0, 0, 0}, {0, 0}, {0x6627e8d5u, 0xe169c58du, 0xbc57ac4cu, 0x9b00dbd8u}},
        {{0xffffffffu, 0xffffffffu, 0xffffffffu, 0xffffffffu}, {0xffffffffu, 0xffffffffu},
         {0x408f276du, 0x41c83b0eu, 0xa20bc7c6u, 0x6d5451fdu}},
        {{0x243f6a88u, 0x85a308d3u, 0x13198a2eu, 0x03707344u}, {0xa4093822u, 0x299f31d0u},
         {0xd16cfe09u, 0x94fdccebu, 0x5001e420u, 0x24126ea1u}},
    };
    for (int i = 0; i < 3; i++) {
        uint32_t o[4];
        vn_philox4x32_10(kat[i].ctr, kat[i].key, o);
        CHECK(memcmp(o, kat[i].out, sizeof o) == 0);
    }
    vn_rng_stream s1 = vn_rng_stream_make(4711, 0, VN_RNG_TILE_BOX, VN_RNG_BANK_SHIFT, 0);
    vn_rng_stream s2 = vn_rng_stream_make(4711, 1, VN_RNG_TILE_BOX, VN_RNG_BANK_SHIFT, 0);
    CHECK(vn_rng_u01(&s1, 5) == vn_rng_u01(&s1, 5));
    CHECK(vn_rng_u01(&s1, 5) != vn_rng_u01(&s2, 5));
    double sum = 0, sum2 = 0, lo = 1, hi = 0;
    const int n = 200000;
    for (int i = 0; i < n; i++) {
        double u = vn_rng_u01(&s1, (uint64_t)i);
        sum += u;
        sum2 += u * u;
        if (u < lo) lo = u;
        if (u > hi) hi = u;
    }
    double mean = sum / n, var = sum2 / n - mean * mean;
    CHECK(lo >= 0.0 && hi < 1.0);
    CHECK(fabs(mean - 0.5) < 5.0 * sqrt(1.0 / 12.0 / n));
    CHECK(fabs(var - 1.0 / 12.0) < 0.002);
}

static void test_null_safety(void) {
    /* Every public entry point must reject NULL arguments without crashing (stubs: VN_ENOTIMPL). */
    vn_plan *p = (vn_plan *)1;
    CHECK(vn_plan_load_json(NULL, 0, &p) != VN_OK && p == NULL);
    char h[VN_SHA256_HEX];
    CHECK(vn_plan_sha256(NULL, h) != VN_OK);
    CHECK(vn_plan_n_stages(NULL) < 0);
    CHECK(vn_plan_n_spectra(NULL) < 0);
    CHECK(vn_plan_box(NULL, NULL) != VN_OK);
    CHECK(vn_plan_prep(NULL, NULL) != VN_OK);
    CHECK(vn_plan_spectra(NULL, 0, NULL) != VN_OK);
    CHECK(vn_plan_stage(NULL, 0, NULL) != VN_OK);
    CHECK(vn_plan_seed(NULL, NULL) != VN_OK);
    CHECK(vn_plan_n_tiles(NULL, NULL, NULL) != VN_OK);
    CHECK(vn_plan_tile(NULL, NULL, 0, NULL) != VN_OK);
    vn_data *d = (vn_data *)1;
    CHECK(vn_data_open(NULL, &d) != VN_OK && d == NULL);
    CHECK(vn_data_layout_sha256(NULL, h) != VN_OK);
    CHECK(vn_sft_read(NULL, 0, NULL, 0, 0, NULL, NULL, NULL) != VN_OK);
    CHECK(vn_prep_bandseries(NULL, NULL, NULL, NULL, NULL, NULL, NULL) != VN_OK);
    CHECK(vn_spectra(NULL, NULL, NULL, NULL, NULL, NULL, NULL) != VN_OK);
    CHECK(vn_spectra_lazy(NULL, NULL, NULL, NULL, 0, NULL, NULL, NULL) != VN_OK);
    CHECK(vn_combine_full_bank(NULL, NULL, NULL, NULL, NULL, NULL, NULL) != VN_OK);
    CHECK(vn_combine_list(NULL, NULL, NULL, NULL, NULL) != VN_OK);
    CHECK(vn_maxplus_traceback(NULL, NULL, NULL, 0, NULL, NULL) != VN_OK);
    CHECK(vn_bank_realise(NULL, NULL, NULL, NULL, NULL) != VN_OK);
    CHECK(vn_bank_count(NULL, NULL, NULL, NULL) != VN_OK);
    CHECK(vn_children(NULL, NULL, NULL, NULL, 0, 0, NULL, NULL, NULL) != VN_OK);
    CHECK(vn_select_apply(NULL, NULL, NULL, NULL, NULL) != VN_OK);
    CHECK(vn_survivors_sort(NULL) != VN_OK);
    vn_tile_result *r = (vn_tile_result *)1;
    CHECK(vn_execute_tile(NULL, NULL, 0, NULL, &r) != VN_OK && r == NULL);
    CHECK(vn_tile_result_export(NULL, NULL, NULL, NULL) != VN_OK);
    CHECK(vn_templates_alloc(NULL, 10, NULL) != VN_OK);
    CHECK(vn_arena_create(0, NULL) != VN_OK);
    vn_plan_free(NULL);
    vn_data_free(NULL);
    vn_tile_result_free(NULL);
    vn_arena_destroy(NULL);
}

int main(void) {
    test_status();
    test_counters();
    test_arena();
    test_philox();
    test_null_safety();
    printf("test_core: %d checks, %d failed\n", n_check, n_fail);
    return n_fail ? 1 : 0;
}
