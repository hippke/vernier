/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * test_safety.c -- regression tests for input validation, overflow guards, and UB fixes
 * (non-finite SFT bins, allocator overflow, arena wrap, SFT bin count wrap, tree.L bound, empty clustering).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "vernier.h"

static int g_fail = 0;
#define CHECK(cond, msg) do { if (!(cond)) { fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, msg); g_fail++; } } while (0)

static void write_sft_v3(const char *path, const char det[2], double t_start, double T_sft,
                         int32_t k0, int32_t n_bins, const vn_cf32 *bins) {
    FILE *f = fopen(path, "wb");
    CHECK(f != NULL, "fopen temp sft");
    if (!f) return;
    uint8_t h[48];
    memset(h, 0, sizeof h);
    double ver = 3.0;
    int32_t sec = (int32_t)t_start;
    int32_t nsec = 0;
    uint64_t crc = 0;
    uint16_t ws = 0;
    int32_t cl = 0;
    memcpy(h + 0, &ver, 8);
    memcpy(h + 8, &sec, 4);
    memcpy(h + 12, &nsec, 4);
    memcpy(h + 16, &T_sft, 8);
    memcpy(h + 24, &k0, 4);
    memcpy(h + 28, &n_bins, 4);
    memcpy(h + 32, &crc, 8);
    h[40] = (uint8_t)det[0];
    h[41] = (uint8_t)det[1];
    memcpy(h + 42, &ws, 2);
    memcpy(h + 44, &cl, 4);
    fwrite(h, 1, sizeof h, f);
    fwrite(bins, sizeof(vn_cf32), (size_t)n_bins, f);
    fclose(f);
}

static void test_arena_and_alloc_overflow(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(0, &a) == VN_OK && a != NULL, "arena create");
    size_t u0 = vn_arena_used(a);

    /* m5: SIZE_MAX - 63 must not wrap VN_ROUND_UP to 0 */
    void *p = vn_arena_alloc(a, SIZE_MAX - 63u, 64);
    CHECK(p == NULL, "arena alloc SIZE_MAX-63 returns NULL");
    CHECK(vn_arena_used(a) == u0, "arena used unchanged after overflow reject");

    /* M3: cap = 2^62 must not wrap n * sizeof(double) */
    int64_t huge = ((int64_t)1) << 62;
    vn_templates tpl;
    vn_status st = vn_templates_alloc(a, huge, &tpl);
    CHECK(st == VN_ENOMEM, "vn_templates_alloc(2^62) -> VN_ENOMEM");
    CHECK(tpl.cap == 0 && tpl.lam[0] == NULL, "vn_templates_alloc leaves zeroed struct on error");

    vn_survivors sv;
    st = vn_survivors_alloc(a, huge, 0, &sv);
    CHECK(st == VN_ENOMEM, "vn_survivors_alloc(2^62) -> VN_ENOMEM");
    CHECK(sv.t.cap == 0 && sv.stat == NULL, "vn_survivors_alloc leaves zeroed struct on error");

    /* m2: empty survivor clustering must not read uninitialised mn_c/mx_c */
    vn_survivors empty;
    CHECK(vn_survivors_alloc(a, 0, 0, &empty) == VN_OK, "survivors alloc 0");
    vn_select_spec sel;
    memset(&sel, 0, sizeof sel);
    sel.kind = VN_SEL_FIXED;
    sel.x = 1.0f;
    sel.cap_per_tile = 100;
    sel.cap_per_cluster = 1;
    sel.overflow = VN_OVF_DECLARE;
    sel.cluster_radius[0] = 2;
    vn_select_stats sst;
    memset(&sst, 0, sizeof sst);
    CHECK(vn_select_apply(&sel, &empty, a, &sst, NULL) == VN_OK, "vn_select_apply empty");
    CHECK(sst.n_out == 0 && sst.n_clusters == 0, "vn_select_apply empty stats");

    vn_arena_destroy(a);
}

static void test_nonfinite_sfts_and_bin_wrap(void) {
    /* M2 arrays: NaN and Inf bins rejected with VN_EINVAL + message */
    vn_gps_t ts[2] = {1000000000.0, 1000001800.0};
    vn_cf32 bins[8];
    for (int i = 0; i < 8; i++) { bins[i].re = 1.0f; bins[i].im = -0.5f; }
    vn_data_desc desc;
    memset(&desc, 0, sizeof desc);
    desc.source = VN_DATA_ARRAYS;
    desc.n_det = 1;
    desc.noise = VN_NOISE_KNOWN;
    desc.sqrt_sn_known[0] = 1.0;
    desc.arrays[0].detector[0] = 'H';
    desc.arrays[0].detector[1] = '1';
    desc.arrays[0].n_sft = 2;
    desc.arrays[0].T_sft = 1800.0;
    desc.arrays[0].df = 1.0 / 1800.0;
    desc.arrays[0].k0 = 180000;
    desc.arrays[0].n_bins = 4;
    desc.arrays[0].t_start = ts;
    desc.arrays[0].bins = bins;

    vn_data *d = NULL;
    CHECK(vn_data_open(&desc, &d) == VN_OK && d != NULL, "finite bins open OK");
    vn_data_free(d);

    bins[5].re = NAN;
    d = NULL;
    CHECK(vn_data_open(&desc, &d) == VN_EINVAL && d == NULL, "NaN bin rejected");
    CHECK(vn_last_error() && strstr(vn_last_error(), "non-finite") != NULL, "NaN error message mentions non-finite");

    bins[5].re = 1.0f;
    bins[6].im = INFINITY;
    d = NULL;
    CHECK(vn_data_open(&desc, &d) == VN_EINVAL && d == NULL, "Inf bin rejected");
    CHECK(vn_last_error() && strstr(vn_last_error(), "non-finite") != NULL, "Inf error message mentions non-finite");

    /* M2 + m4 on SFT v3 files */
    char path[256];
    snprintf(path, sizeof path, "/tmp/vn_test_safety_%d.sft", (int)getpid());
    bins[6].im = 0.25f;
    write_sft_v3(path, "H1", 1000000000.0, 1800.0, 180000, 4, bins);

    vn_arena *a = NULL;
    CHECK(vn_arena_create(0, &a) == VN_OK, "arena for sft");
    const char *paths[1] = {path};
    vn_sft_read_result res;
    CHECK(vn_sft_read(paths, 1, "H1", 100.0, 100.0 + 3.0 / 1800.0, a, &res, NULL) == VN_OK,
          "finite sft file read OK");

    /* m4: huge f_hi must not wrap int32 nb */
    CHECK(vn_sft_read(paths, 1, "H1", 100.0, 1e12, a, &res, NULL) == VN_EINVAL,
          "huge f_hi rejected with VN_EINVAL");

    /* M2: NaN bin in SFT file rejected */
    bins[2].im = NAN;
    write_sft_v3(path, "H1", 1000000000.0, 1800.0, 180000, 4, bins);
    CHECK(vn_sft_read(paths, 1, "H1", 100.0, 100.0 + 3.0 / 1800.0, a, &res, NULL) == VN_EINVAL,
          "NaN sft file rejected");
    CHECK(vn_last_error() && strstr(vn_last_error(), "non-finite") != NULL,
          "NaN sft file error message mentions non-finite");

    remove(path);
    vn_arena_destroy(a);
}

static void test_misc_api_contracts(void) {
    /* m12: documented edge cases */
    CHECK(vn_unit_name((vn_unit)-1) == NULL, "vn_unit_name(-1) == NULL");
    CHECK(vn_fft_wisdom_import(NULL) == 0, "vn_fft_wisdom_import(NULL) == 0");

    /* m1: tree.L > 30 rejected without UB shift */
    const char *bad_plan =
        "{\"schema\":\"vernier-plan/1\",\"seed\":1,"
        "\"box\":{\"sky\":{\"ra\":0.0,\"dec\":0.0},\"ref_time_gps\":1000000000.0,"
        "\"f\":[100.0,100.1],\"fd\":{\"rule\":\"range\",\"lo\":0.0,\"hi\":0.0},"
        "\"fdd\":{\"rule\":\"range\",\"lo\":0.0,\"hi\":0.0},\"pad\":0.0},"
        "\"data\":{\"detectors\":[\"H1\"],\"window_gps\":[1000000000.0,1000010000.0],"
        "\"T_read\":10000.0,\"T_sft\":1800.0,\"noise\":\"known\"},"
        "\"prep\":{\"resampler\":\"wls\",\"fs_over_band\":2.0,\"tile\":{\"df_hz\":0.1}},"
        "\"spectra\":[{\"id\":\"s0\",\"kind\":\"fft_seg\",\"emit\":\"power\",\"T_seg\":1000.0,\"P\":1}],"
        "\"stages\":[{\"k\":0,\"T\":1000.0,\"N\":8,\"spectra\":\"s0\","
        "\"combine\":{\"kind\":\"INCOH_TREE\",\"variant\":\"fdmt\",\"tree\":{\"L\":97,\"G_inc\":1}},"
        "\"bank\":{\"kind\":\"fftgrid\",\"shift\":\"none\"},"
        "\"select\":{\"kind\":\"fixed\",\"x\":10.0}}]}";
    vn_plan *p = NULL;
    vn_status st = vn_plan_load_json(bad_plan, strlen(bad_plan), &p);
    CHECK(st == VN_ESCHEMA && p == NULL, "tree.L=97 rejected with VN_ESCHEMA");
}

int main(void) {
    test_arena_and_alloc_overflow();
    test_nonfinite_sfts_and_bin_wrap();
    test_misc_api_contracts();
    if (g_fail) {
        fprintf(stderr, "test_safety: %d failure(s)\n", g_fail);
        return 1;
    }
    printf("test_safety: all passed\n");
    return 0;
}
