/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Executor unit tests: SHA-256, JSON reader, plan decoder, tiling, and the executor end to end on a synthetic three-stage
 * plan driven by the mock primitives (src/exec/mock.c): 1 vs 8 threads bit-identical, lineage of the synthetic
 * signal, hash and conformance checks, arena bound, checkpoint and resume. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#include "vernier.h"
#include "../../src/exec/exec_internal.h"

static int n_fail = 0, n_check = 0;
#define CHECK(cond)                                                                    \
    do {                                                                               \
        n_check++;                                                                     \
        if (!(cond)) {                                                                 \
            n_fail++;                                                                  \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);            \
        }                                                                              \
    } while (0)

static void test_sha256(void) {
    char h[VN_SHA256_HEX];
    vn_sha256_hex("", 0, h);
    CHECK(strcmp(h, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855") == 0);
    vn_sha256_hex("abc", 3, h);
    CHECK(strcmp(h, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") == 0);
    const char *m = "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    vn_sha256_hex(m, strlen(m), h);
    CHECK(strcmp(h, "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1") == 0);
    /* one million 'a', fed in odd-sized pieces */
    vn_sha256_ctx c;
    vn_sha256_init(&c);
    char buf[997];
    memset(buf, 'a', sizeof buf);
    size_t left = 1000000;
    while (left) {
        size_t n = left < sizeof buf ? left : sizeof buf;
        vn_sha256_update(&c, buf, n);
        left -= n;
    }
    unsigned char d[32];
    vn_sha256_final(&c, d);
    vn_sha256_tohex(d, h);
    CHECK(strcmp(h, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0") == 0);
}

static void test_json(void) {
    vj_pool *pool;
    const vj_node *r;
    char err[256];
    const char *ok = " {\"a\": [1, -2.5e3, true, false, null, \"x\\u00e9\\n\\ud83d\\ude00\"], \"b\": {\"c\": 18446744073709551615}} ";
    CHECK(vj_parse(ok, strlen(ok), &pool, &r, err, sizeof err) == VN_OK);
    if (r) {
        const vj_node *a = vj_get(r, "a");
        CHECK(a && a->type == VJ_ARR && a->n == 6);
        CHECK(a->kids[0].is_int && a->kids[0].mag == 1 && a->kids[1].num == -2500.0 && !a->kids[1].is_int);
        CHECK(a->kids[2].type == VJ_BOOL && a->kids[2].b == 1 && a->kids[4].type == VJ_NULL);
        CHECK(a->kids[5].type == VJ_STR && strcmp(a->kids[5].str, "x\xc3\xa9\n\xf0\x9f\x98\x80") == 0);
        const vj_node *c = vj_get(vj_get(r, "b"), "c");
        CHECK(c && c->is_int && c->mag == UINT64_MAX);
        vj_free(pool);
    }
    const char *bad[] = {"{\"a\":1,\"a\":2}", "[1,]", "{\"a\" 1}", "01", "[1] x", "\"abc", "{\"a\":tru}", "[\"\\x\"]",
                         "-", "1.", "1e", "[\"\x01\"]", ""};
    for (size_t i = 0; i < sizeof bad / sizeof bad[0]; i++) {
        CHECK(vj_parse(bad[i], strlen(bad[i]), &pool, &r, err, sizeof err) == VN_EFORMAT);
        CHECK(err[0] != '\0');
    }
    /* Python's shortest float repr round-trips exactly */
    const char *f = "[0.1, 1e-06, 176.77757, 10414000000.0, 1371567618.0, 5e-324]";
    CHECK(vj_parse(f, strlen(f), &pool, &r, err, sizeof err) == VN_OK);
    if (r) {
        CHECK(r->kids[0].num == 0.1 && r->kids[1].num == 1e-06 && r->kids[2].num == 176.77757);
        CHECK(r->kids[3].num == 10414000000.0 && r->kids[4].num == 1371567618.0 && r->kids[5].num == 5e-324);
        vj_free(pool);
    }
}

static char *read_file(const char *path, size_t *n) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long len = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *b = malloc((size_t)len + 1);
    if (b && fread(b, 1, (size_t)len, f) != (size_t)len) { free(b); b = NULL; }
    fclose(f);
    if (b) { b[len] = '\0'; *n = (size_t)len; }
    return b;
}

static void test_example_plan(void) {
    size_t n = 0;
    char *js = read_file("examples/plans/i100_s24a.plan.json", &n);
    CHECK(js != NULL);
    if (!js) return;
    vn_plan *p = NULL;
    vn_status s = vn_plan_load_json(js, n, &p);
    if (s != VN_OK) fprintf(stderr, "%s\n", vn_x_last_error());
    CHECK(s == VN_OK && p);
    if (p) {
        char h[VN_SHA256_HEX], want[VN_SHA256_HEX];
        vn_sha256_hex(js, n, want);
        CHECK(vn_plan_sha256(p, h) == VN_OK && strcmp(h, want) == 0);
        CHECK(vn_plan_n_stages(p) == 3 && vn_plan_n_spectra(p) == 2);
        vn_box b;
        CHECK(vn_plan_box(p, &b) == VN_OK && b.fd_rule == VN_FD_AGE && b.fdd_rule == VN_FDD_AGE);
        CHECK(b.tau_s == 10414000000.0 && b.fdd_k_hi == 5.0 && b.rect_at_fmax == 1 && b.pad_r2 == 1);
        CHECK(b.f[0] == 200.0 && b.f[1] == 200.1 && b.sky[0] == 6.1237);
        vn_prep_spec pr;
        CHECK(vn_plan_prep(p, &pr) == VN_OK && pr.taps == 12 && pr.halo_hz < 0 && pr.dechirp == VN_DECHIRP_NONE);
        CHECK(pr.merge_detectors == 1 && pr.noise == VN_NOISE_KNOWN && pr.tile_df_hz == 0.1);
        vn_spectra_spec sp;
        CHECK(vn_plan_spectra(p, 0, &sp) == VN_OK && sp.kind == VN_SPEC_FSTAT_SEG && sp.emit == VN_EMIT_POWER);
        CHECK(sp.n_seg == 24 && sp.n_col_fd == 176 && sp.n_col_fdd == 1 && sp.P == 2 && sp.pad_bins == 2);
        CHECK(vn_plan_spectra(p, 1, &sp) == VN_OK && sp.emit == VN_EMIT_COMPLEX && sp.n_seg == 720 && sp.P == 16);
        CHECK(vn_plan_spectra(p, 2, &sp) == VN_EINVAL);
        vn_stage_spec st;
        CHECK(vn_plan_stage(p, 0, &st) == VN_OK && st.N == 24 && st.combine.kind == VN_COMB_INCOH_DIRECT);
        CHECK(st.combine.variant == VN_VAR_BCC && st.bank.kind == VN_BANK_A3STAR && st.bank.metric == VN_METRIC_SEMI);
        CHECK(st.bank.mu == 0.3 && st.bank.contraction == 0.915 && st.select.kind == VN_SEL_CHI2_TAIL);
        CHECK(st.select.x == 176.77757f && st.select.dof == 96 && st.select.q == 1e-6 && st.spectra == 0);
        CHECK(st.select.cap_per_tile == 200000 && st.select.overflow == VN_OVF_DECLARE);
        CHECK(vn_plan_stage(p, 1, &st) == VN_OK && st.combine.kind == VN_COMB_COH_SEGCOMB && st.combine.G == 90);
        CHECK(st.combine.variant == VN_VAR_SEG_REC && st.bank.kind == VN_BANK_CHILDREN && st.bank.lattice == VN_BANK_A3STAR);
        CHECK(st.bank.enclosure == VN_ENCL_MINKOWSKI_ELLIPSOID && st.bank.m_max == 4096 && st.bank.rng_stream == 1);
        CHECK(st.select.cap_per_cluster == 200 && st.spectra == 1 && st.segments.kind == VN_SEGSEL_CENTRAL && st.segments.count == 8);
        CHECK(vn_plan_stage(p, 2, &st) == VN_OK && st.select.kind == VN_SEL_UNION_FINAL && st.select.alpha == 0.01);
        CHECK(vn_plan_stage(p, 3, &st) == VN_EINVAL);
        uint64_t seed;
        CHECK(vn_plan_seed(p, &seed) == VN_OK && seed == 4711);
        int64_t nt;
        CHECK(vn_plan_n_tiles(p, NULL, &nt) == VN_OK && nt == 1);
        vn_tile_geom g;
        CHECK(vn_plan_tile(p, NULL, 0, &g) == VN_OK);
        /* single-tile mode: band = drift of the whole box over the window */
        CHECK(g.f[0] == 200.0 && g.f[1] == 200.1 && fabs(g.fd[0] + 200.1 / 10414000000.0) < 1e-20 && g.fd[1] == 0.0);
        CHECK(g.band_hz > 0.1 && g.band_hz < 0.2 && g.read_lo_hz < 199.97 && g.read_hi_hz > 200.12);
        CHECK(vn_plan_tile(p, NULL, 1, &g) == VN_EINVAL);
        CHECK(vn_x_fft_size(p, 0, &g) > 0 && vn_fft_class(vn_x_fft_size(p, 0, &g)) >= 0);
        vn_plan_free(p);
    }
    /* C-side schema checks (the full bad-plan list runs in tests/unit/test_exec_plan.py against plan.py) */
    struct { const char *from, *to; } muts[] = {
        {"\"vernier-plan/1\"", "\"vernier-plan/2\""},
        {"\"variant\": \"bcc\"", "\"variant\": \"cs_fdmt\""},
        {"\"P\": 2", "\"P\": 7"},   /* 3 is a valid 5-smooth P now */
        {"\"seed\": 4711", "\"seed\": -1"},
        {"\"G\": 90", "\"G\": 91"},
        {"\"x\": 90.0", "\"x\": \"90\""},
        {"\"m_max\": 4096,\n    \"rng_stream\": 1", "\"rng_stream\": 1"},
        {"\"rect_at_fmax\": true", "\"rect_at_fmax\": 1"},
    };
    for (size_t i = 0; i < sizeof muts / sizeof muts[0]; i++) {
        char *m = strstr(js, muts[i].from);
        CHECK(m != NULL);
        if (!m) continue;
        size_t a = (size_t)(m - js), lf = strlen(muts[i].from), lt = strlen(muts[i].to);
        char *b = malloc(n - lf + lt + 1);
        memcpy(b, js, a);
        memcpy(b + a, muts[i].to, lt);
        memcpy(b + a + lt, js + a + lf, n - a - lf + 1);
        vn_plan *q = (vn_plan *)1;
        vn_status s2 = vn_plan_load_json(b, n - lf + lt, &q);
        CHECK(s2 == VN_ESCHEMA && q == NULL && strlen(vn_x_last_error()) > 0);
        if (s2 != VN_ESCHEMA) fprintf(stderr, "mutation %zu not rejected (%d)\n", i, s2);
        free(b);
    }
    vn_plan *q = (vn_plan *)1;
    CHECK(vn_plan_load_json("{\"schema\": ", 11, &q) == VN_EFORMAT && q == NULL);
    free(js);
}

/* A synthetic three-stage plan for the mock primitives: 4 x 2 tiles; stage 0 StackSlide-like sums over 8 segments,
 * stage 1 children over 10 blocks, stage 2 coherent (N = 1) with union_final. */
static const char *PLAN_FMT =
    "{\"schema\":\"vernier-plan/1\",\"meta\":{\"name\":\"mock %s\"},"
    "\"box\":{\"sky\":{\"ra\":1.0,\"dec\":0.5},\"ref_time_gps\":1000432000.0,\"f\":[100.0,100.02],"
    "\"fd\":{\"rule\":\"range\",\"lo\":-1e-09,\"hi\":0.0},\"fdd\":{\"rule\":\"range\",\"lo\":0.0,\"hi\":0.0}},"
    "\"data\":{\"detectors\":[\"H1\",\"L1\"],\"window_gps\":[1000000000.0,1000864000.0],\"T_read\":864000.0,"
    "\"T_sft\":1800.0,\"noise\":\"known\"},"
    "\"prep\":{\"resampler\":{\"kind\":\"wls\"},\"fs_over_band\":1.25,\"dechirp\":\"tile_centre\",\"merge_detectors\":true,"
    "\"tile\":{\"df_hz\":0.005,\"dfd\":5e-10}},"
    "\"spectra\":[{\"id\":\"coarse\",\"kind\":\"fstat_seg\",\"emit\":\"power\",\"T_seg\":86400.0,"
    "\"segments\":{\"select\":\"central\",\"count\":8},\"P\":2,\"cols\":{\"fd\":4},\"pad_bins\":2},"
    "{\"id\":\"fine\",\"kind\":\"fstat_seg\",\"emit\":\"complex\",\"T_seg\":7200.0,"
    "\"segments\":{\"select\":\"all\",\"count\":120},\"P\":4,\"cols\":{\"fd\":2},\"pad_bins\":4%s}],"
    "\"stages\":["
    "{\"k\":0,\"T\":86400.0,\"L\":691200.0,\"N\":8,\"spectra\":\"coarse\",\"combine\":{\"kind\":\"INCOH_DIRECT\",\"variant\":\"row\"},"
    "\"bank\":{\"kind\":\"fftgrid\",\"K_max\":1000},\"select\":{\"kind\":\"chi2_tail\",\"q\":0.2,\"dof\":16,\"x\":20.47,"
    "\"cap\":{\"per_tile\":%d,\"overflow\":\"%s\"}}},"
    "{\"k\":1,\"T\":86400.0,\"L\":864000.0,\"N\":10,\"spectra\":\"fine\",\"combine\":{\"kind\":\"COH_SEGCOMB\",\"G\":12},"
    "\"bank\":{\"kind\":\"children\",\"lattice\":\"fftgrid\",\"enclosure\":\"rect_window\",\"win\":[1,1],\"m_max\":%d},"
    "\"select\":{\"kind\":\"fixed\",\"x\":28.41}},"
    "{\"k\":2,\"T\":864000.0,\"L\":864000.0,\"N\":1,\"spectra\":\"fine\",\"combine\":{\"kind\":\"COH_SEGCOMB\",\"G\":120},"
    "\"bank\":{\"kind\":\"children\",\"lattice\":\"fftgrid\",\"enclosure\":\"rect_window\",\"win\":[1,1],\"m_max\":16},"
    "\"select\":{\"kind\":\"union_final\",\"alpha\":0.01,\"x\":9.21}}],"
    "\"rng\":{\"seed\":4711,\"generator\":\"philox4x32-10\"}}";

static vn_plan *mock_plan(const char *name, int cap, const char *ovf, int m1, int lazy, char **json_out) {
    char *b = malloc(8192);
    snprintf(b, 8192, PLAN_FMT, name, lazy ? ",\"lazy\":true" : "", cap, ovf, m1);
    vn_plan *p = NULL;
    vn_status s = vn_plan_load_json(b, strlen(b), &p);
    if (s != VN_OK) fprintf(stderr, "mock plan: %s\n%s\n", vn_strerror(s), vn_x_last_error());
    if (json_out) *json_out = b;
    else free(b);
    return p;
}

static int same_cand(const vn_candidates *a, const vn_candidates *b) {
    if (a->n != b->n || a->n_stages != b->n_stages) return 0;
    size_t n = (size_t)a->n, K = (size_t)a->n_stages;
    return !memcmp(a->f, b->f, n * 8) && !memcmp(a->fd, b->fd, n * 8) && !memcmp(a->fdd, b->fdd, n * 8) &&
           !memcmp(a->stat, b->stat, n * 4) && !memcmp(a->chain, b->chain, n * K * 4) &&
           !memcmp(a->cluster, b->cluster, n * 4) && !memcmp(a->flags, b->flags, n * 4) &&
           !memcmp(a->cluster_size, b->cluster_size, n * 8) && !memcmp(a->shift_id, b->shift_id, n * 4);
}

static void test_mock_run(void) {
    vn_x_exec_mock(1, -1);
    char *js = NULL;
    vn_plan *p = mock_plan("a", 100000, "declare", 65536, 0, &js);
    CHECK(p != NULL);
    if (!p) return;
    int64_t nt = 0;
    CHECK(vn_plan_n_tiles(p, NULL, &nt) == VN_OK && nt == 8);
    vn_tile_geom g;
    CHECK(vn_plan_tile(p, NULL, 5, &g) == VN_OK);
    /* tile 5 = (i_f 2, i_fd 1): f [100.01, 100.015], fd [-5e-10, 0]; band = W + dfd tau, tau = 432000 s */
    CHECK(fabs(g.f[0] - 100.01) < 1e-12 && fabs(g.f[1] - 100.015) < 1e-12 && fabs(g.fd[0] + 5e-10) < 1e-22);
    CHECK(fabs(g.band_hz - (0.005 + 5e-10 * 432000.0)) < 1e-12);
    CHECK(g.read_lo_hz < g.f[0] - 1.06e-4 * 100.0 && g.read_hi_hz > g.f[1] + 1.06e-4 * 100.0);
    char sha[VN_SHA256_HEX], dsha[VN_SHA256_HEX];
    vn_plan_sha256(p, sha);
    vn_x_prims_mock.data_layout_sha256(NULL, dsha);
    int64_t certK[3] = {1000, 100000, 100000};
    vn_exec_opts o;
    memset(&o, 0, sizeof o);
    o.cert_plan_sha256 = sha;
    o.cert_data_sha256 = dsha;
    o.cert_K = certK;
    int64_t total = 0, found = 0;
    for (int64_t t = 0; t < nt; t++) {
        vn_tile_result *r1 = NULL, *r8 = NULL;
        o.nthreads = 1;
        vn_status s1 = vn_execute_tile(p, NULL, t, &o, &r1);
        o.nthreads = 8;
        vn_status s8 = vn_execute_tile(p, NULL, t, &o, &r8);
        CHECK(s1 == VN_OK && s8 == VN_OK);
        if (s1 != VN_OK) fprintf(stderr, "%s\n", vn_x_last_error());
        if (!r1 || !r8) continue;
        vn_candidates c1, c8;
        vn_tile_counters k1, k8;
        vn_conformance f1, f8;
        CHECK(vn_tile_result_export(r1, &c1, &k1, &f1) == VN_OK);
        CHECK(vn_tile_result_export(r8, &c8, &k8, &f8) == VN_OK);
        CHECK(same_cand(&c1, &c8));
        CHECK(!memcmp(k1.stage[1].u, k8.stage[1].u, sizeof k1.stage[1].u));
        CHECK(!memcmp(f1.evaluated, f8.evaluated, sizeof f1.evaluated) && !memcmp(f1.survivors, f8.survivors, sizeof f1.survivors));
        CHECK(f1.certified == 1 && f1.plan_hash_ok && f1.data_hash_ok && f1.counts_ok && f1.thresholds_ok);
        CHECK(f1.evaluated[0] == 384 && f1.evaluated[1] == 4 * f1.survivors[0] && f1.evaluated[2] == 4 * f1.survivors[1]);
        CHECK(f1.max_children[1] == 4 && f1.m_bound[1] == 65536 && f1.K_bound[0] == 1000 && f1.x_used[1] == 28.41f);
        CHECK(f1.seed == 4711 && c1.tile == t && c1.n == f1.survivors[2] && c1.n_stages == 3);
        CHECK(k1.prep.u[VN_U_PASS_SAMPLE] == 1024 && k1.stage[0].u[VN_U_TEMPLATE] == 384);
        CHECK(k1.stage[1].u[VN_U_CHILD] == (uint64_t)f1.evaluated[1] && k1.stage[0].u[VN_U_SUM_TERM] == 384 * 8);
        CHECK(k1.peak_bytes > 0 && k1.wall_ns > 0);
        /* the synthetic signal: one candidate per tile with the lineage tag, at stage-0 cell (J0, C0) */
        vn_tile_geom tg;
        vn_plan_tile(p, NULL, t, &tg);
        for (int64_t i = 0; i < c1.n; i++) {
            CHECK(c1.stat[i] >= 9.21f * (1 - VN_THRESH_GUARD) && c1.chain[i * 3 + 2] == c1.stat[i]);
            CHECK(c1.chain[i * 3 + 0] >= 20.47f * (1 - VN_THRESH_GUARD) && c1.chain[i * 3 + 1] >= 28.41f * (1 - VN_THRESH_GUARD));
            CHECK(c1.f[i] >= tg.f[0] && c1.f[i] <= tg.f[1] && c1.fd[i] >= tg.fd[0] - 1e-20 && c1.fd[i] <= tg.fd[1] + 1e-20);
            CHECK(c1.cluster_size[i] == 1);
            if (c1.shift_id[i] & VN_X_MOCK_TAG) {
                found++;
                double f_exp = tg.f[0] + (tg.f[1] - tg.f[0]) / 48.0 * 0.25 * (4 * VN_X_MOCK_J0 + 0.5);
                CHECK(fabs(c1.f[i] - f_exp) < 1e-9);
                CHECK(c1.chain[i * 3 + 0] > 8 * VN_X_MOCK_AMP && c1.stat[i] > VN_X_MOCK_AMP);
            }
        }
        total += c1.n;
        CHECK(vn_x_tile_result_resumed(r1) == 0);
        vn_tile_result_free(r1);
        vn_tile_result_free(r8);
    }
    CHECK(found == nt);
    CHECK(total > nt); /* noise survivors exist, so the merge and sort paths are exercised */
    printf("mock run: %lld tiles, %lld candidates, %lld injected found\n", (long long)nt, (long long)total, (long long)found);

    /* hash checks */
    vn_tile_result *r = (vn_tile_result *)1;
    char bad[VN_SHA256_HEX];
    memcpy(bad, sha, VN_SHA256_HEX);
    bad[0] = bad[0] == '0' ? '1' : '0';
    o.cert_plan_sha256 = bad;
    CHECK(vn_execute_tile(p, NULL, 0, &o, &r) == VN_EHASH && r == NULL);
    o.cert_plan_sha256 = sha;
    o.cert_data_sha256 = bad;
    CHECK(vn_execute_tile(p, NULL, 0, &o, &r) == VN_EHASH);
    o.cert_data_sha256 = dsha;
    vn_plan *p2 = mock_plan("b", 100000, "declare", 65536, 0, NULL); /* modified plan (meta), same certificate */
    CHECK(p2 && vn_execute_tile(p2, NULL, 0, &o, &r) == VN_EHASH);
    o.flags = VN_EXEC_UNCERTIFIED; /* allowed, but marked */
    CHECK(vn_execute_tile(p2, NULL, 0, &o, &r) == VN_OK && r);
    if (r) {
        vn_conformance f;
        vn_tile_result_export(r, NULL, NULL, &f);
        CHECK(f.plan_hash_ok == 0 && f.certified == 0 && f.data_hash_ok == 1);
        vn_tile_result_free(r);
    }
    vn_plan_free(p2);
    o.flags = 0;
    CHECK(vn_execute_tile(p, NULL, 0, NULL, &r) == VN_EHASH); /* no certificate, not marked uncertified */

    /* conformance: K bound and m bound */
    int64_t smallK[3] = {100, 100000, 100000};
    o.cert_K = smallK;
    CHECK(vn_execute_tile(p, NULL, 0, &o, &r) == VN_ECONFORM);
    int64_t smallK1[3] = {1000, 10, 100000};
    o.cert_K = smallK1;
    CHECK(vn_execute_tile(p, NULL, 0, &o, &r) == VN_ECONFORM);
    o.cert_K = certK;
    vn_plan *p3 = mock_plan("c", 100000, "declare", 2, 0, NULL);
    o.flags = VN_EXEC_UNCERTIFIED;
    CHECK(p3 && vn_execute_tile(p3, NULL, 0, &o, &r) == VN_ECONFORM);
    vn_plan_free(p3);
    /* no K bounds: runs, counts_ok = 0 */
    o.cert_K = NULL;
    CHECK(vn_execute_tile(p, NULL, 0, &o, &r) == VN_OK);
    if (r) {
        vn_conformance f;
        vn_tile_result_export(r, NULL, NULL, &f);
        CHECK(f.counts_ok == 0 && f.K_bound[1] == 0 && f.certified == 0);
        vn_tile_result_free(r);
    }
    o.cert_K = certK;
    o.flags = 0;

    /* caps: declare keeps every parent and flags them; error -> VN_ECAP; drop_lowest -> uncertifiable */
    vn_plan *p4 = mock_plan("d", 10, "declare", 65536, 0, NULL);
    o.flags = VN_EXEC_UNCERTIFIED;
    CHECK(p4 && vn_execute_tile(p4, NULL, 0, &o, &r) == VN_OK);
    if (r) {
        vn_conformance f;
        vn_tile_result_export(r, NULL, NULL, &f);
        CHECK(f.cap_overflows[0] == 1 && f.clusters_declared[0] == 1 && f.survivors[0] > 10 && f.thresholds_ok == 1);
        vn_tile_result_free(r);
    }
    vn_plan_free(p4);
    vn_plan *p5 = mock_plan("e", 10, "error", 65536, 0, NULL);
    CHECK(p5 && vn_execute_tile(p5, NULL, 0, &o, &r) == VN_ECAP);
    vn_plan_free(p5);
    vn_plan *p6 = mock_plan("f", 10, "drop_lowest", 65536, 0, NULL);
    CHECK(p6 && vn_execute_tile(p6, NULL, 0, &o, &r) == VN_OK);
    if (r) {
        vn_conformance f;
        vn_tile_result_export(r, NULL, NULL, &f);
        CHECK(f.survivors[0] == 10 && f.thresholds_ok == 0 && f.certified == 0);
        vn_tile_result_free(r);
    }
    vn_plan_free(p6);
    /* lazy spectra for the fine provider: same lineage, zoom samples counted */
    vn_plan *p7 = mock_plan("g", 100000, "declare", 65536, 1, NULL);
    CHECK(p7 && vn_execute_tile(p7, NULL, 3, &o, &r) == VN_OK);
    if (r) {
        vn_candidates c;
        vn_tile_counters k;
        vn_tile_result_export(r, &c, &k, NULL);
        int tagged = 0;
        for (int64_t i = 0; i < c.n; i++) tagged += (c.shift_id[i] & VN_X_MOCK_TAG) != 0;
        CHECK(tagged == 1 && k.stage[1].u[VN_U_ZOOM_SAMPLE] > 0 && k.stage[1].u[VN_U_DEMOD_SAMPLE] == 0);
        vn_tile_result_free(r);
    }
    vn_plan_free(p7);
    o.flags = 0;

    /* arena bound */
    o.nthreads = 4;
    o.arena_bytes = 64 * 1024;
    CHECK(vn_execute_tile(p, NULL, 1, &o, &r) == VN_ENOMEM && r == NULL);
    o.arena_bytes = 64u << 20;
    CHECK(vn_execute_tile(p, NULL, 1, &o, &r) == VN_OK);
    if (r) {
        vn_tile_counters k;
        vn_tile_result_export(r, NULL, &k, NULL);
        CHECK(k.peak_bytes > 0 && (size_t)k.peak_bytes <= o.arena_bytes);
        printf("arena: peak %lld bytes under a bound of %zu\n", (long long)k.peak_bytes, o.arena_bytes);
        vn_tile_result_free(r);
    }
    o.arena_bytes = 0;

    /* checkpoint and resume */
    char dir[256];
    snprintf(dir, sizeof dir, "build/test_exec_ckpt_%ld", (long)getpid());
    mkdir("build", 0755);
    CHECK(mkdir(dir, 0755) == 0);
    o.checkpoint_dir = dir;
    vn_tile_result *ra = NULL, *rb = NULL, *rc = NULL;
    CHECK(vn_execute_tile(p, NULL, 2, &o, &ra) == VN_OK && vn_x_tile_result_resumed(ra) == 0);
    char path[512];
    vn_x_checkpoint_path(dir, 2, path, sizeof path);
    CHECK(access(path, F_OK) == 0);
    CHECK(vn_execute_tile(p, NULL, 2, &o, &rb) == VN_OK && vn_x_tile_result_resumed(rb) == 1);
    if (ra && rb) {
        vn_candidates ca, cb;
        vn_conformance fa, fb;
        vn_tile_result_export(ra, &ca, NULL, &fa);
        vn_tile_result_export(rb, &cb, NULL, &fb);
        CHECK(same_cand(&ca, &cb) && fb.certified == 1 && !memcmp(fa.survivors, fb.survivors, sizeof fa.survivors));
    }
    /* a damaged checkpoint is recomputed */
    CHECK(truncate(path, 100) == 0);
    CHECK(vn_execute_tile(p, NULL, 2, &o, &rc) == VN_OK && vn_x_tile_result_resumed(rc) == 0);
    if (ra && rc) {
        vn_candidates ca, cc;
        vn_tile_result_export(ra, &ca, NULL, NULL);
        vn_tile_result_export(rc, &cc, NULL, NULL);
        CHECK(same_cand(&ca, &cc));
    }
    /* a checkpoint of another plan is not used */
    vn_plan *p8 = mock_plan("h", 100000, "declare", 65536, 0, NULL);
    vn_tile_result *rd = NULL;
    o.flags = VN_EXEC_UNCERTIFIED;
    CHECK(p8 && vn_execute_tile(p8, NULL, 2, &o, &rd) == VN_OK && vn_x_tile_result_resumed(rd) == 0);
    vn_tile_result_free(rd);
    vn_plan_free(p8);
    vn_tile_result_free(ra);
    vn_tile_result_free(rb);
    vn_tile_result_free(rc);
    unlink(path);
    rmdir(dir);
    o.checkpoint_dir = NULL;

    /* real primitives: the executor needs a data set */
    vn_x_exec_mock(0, -1);
    CHECK(vn_execute_tile(p, NULL, 0, &o, &r) == VN_EINVAL);
    vn_plan_free(p);
    free(js);
}

static void test_i10_tile_fs(void) {
    /* I10: compatible multi-provider plan (S24A: D0=2*129600, D1=16*7200, ratio 9/4) derives exact class fs;
     * mutually incompatible eager providers sharing one band series are rejected with VN_ECONFORM. */
    size_t n = 0;
    char *js = read_file("examples/plans/i100_s24a.plan.json", &n);
    CHECK(js != NULL);
    if (!js) return;
    vn_plan *p = NULL;
    CHECK(vn_plan_load_json(js, n, &p) == VN_OK && p != NULL);
    if (p) {
        vn_tile_geom g;
        CHECK(vn_plan_tile(p, NULL, 0, &g) == VN_OK);
        double fs = vn_x_tile_fs(p, &g);
        CHECK(fs >= p->prep.fs_over_band * g.band_hz * (1.0 - 1e-12));
        for (int32_t i = 0; i < vn_plan_n_spectra(p); i++) {
            vn_spectra_spec sp;
            CHECK(vn_plan_spectra(p, i, &sp) == VN_OK);
            int64_t nf = vn_x_fft_size(p, i, &g);
            double exact = (double)sp.P * sp.T_seg * fs;
            CHECK(nf > 0 && vn_fft_class(nf) >= 0);
            CHECK(fabs((double)nf - exact) <= 1e-9 * exact);
            CHECK((nf % sp.P) == 0);
        }
        vn_plan_free(p);
    }
    free(js);

    /* Minimal 2-provider plan with incompatible D0 / D1 = 86400 / 12345 (prime factor 823): must return VN_ECONFORM */
    const char *incompat =
        "{"
        "\"schema\":\"vernier-plan/1\","
        "\"box\":{\"sky\":{\"ra\":1.0,\"dec\":0.5},\"ref_time_gps\":1369018818.0,"
        "  \"f\":[200.0,200.04],\"fd\":{\"rule\":\"range\",\"lo\":-1e-10,\"hi\":0.0},"
        "  \"fdd\":{\"rule\":\"range\",\"lo\":0.0,\"hi\":0.0},\"pad\":\"none\"},"
        "\"data\":{\"detectors\":[\"H1\"],\"window_gps\":[1368975618.0,1369062018.0],"
        "  \"T_read\":86400.0,\"T_sft\":1800.0,\"layout_sha256\":null,\"noise\":\"known\",\"line_mask_sha256\":null},"
        "\"prep\":{\"resampler\":{\"kind\":\"wls\",\"taps\":12},\"fs_over_band\":1.25,\"dechirp\":\"none\","
        "  \"merge_detectors\":false,\"tile\":{\"df_hz\":0.05,\"halo_hz\":\"auto\"}},"
        "\"spectra\":["
        "  {\"id\":\"s0\",\"kind\":\"fstat_seg\",\"emit\":\"power\",\"T_seg\":86400.0,"
        "   \"segments\":{\"select\":\"all\",\"count\":1},\"P\":2,\"cols\":{\"fd\":1,\"fdd\":1},\"pad_bins\":2},"
        "  {\"id\":\"s1\",\"kind\":\"fstat_seg\",\"emit\":\"complex\",\"T_seg\":12345.0,"
        "   \"segments\":{\"select\":\"all\",\"count\":1},\"P\":2,\"cols\":{\"fd\":1,\"fdd\":1},\"pad_bins\":2}"
        "],"
        "\"stages\":["
        "  {\"k\":0,\"T\":86400.0,\"L\":86400.0,\"N\":1,\"spectra\":\"s0\","
        "   \"combine\":{\"kind\":\"INCOH_DIRECT\",\"variant\":\"row\"},"
        "   \"bank\":{\"kind\":\"fftgrid\",\"shift\":\"none\",\"K_max\":100000},"
        "   \"select\":{\"kind\":\"chi2_tail\",\"x\":10.0,\"q\":1e-2,\"dof\":4}},"
        "  {\"k\":1,\"T\":86400.0,\"L\":86400.0,\"N\":1,\"spectra\":\"s1\","
        "   \"combine\":{\"kind\":\"COH_DIRECT\",\"variant\":\"span_fft\"},"
        "   \"bank\":{\"kind\":\"children\",\"lattice\":\"fftgrid\",\"enclosure\":\"rect_window\","
        "     \"win\":[2,1],\"m_max\":16,\"K_max\":100000},"
        "   \"select\":{\"kind\":\"union_final\",\"x\":20.0,\"alpha\":0.01}}"
        "],"
        "\"rng\":{\"seed\":0,\"generator\":\"philox4x32-10\"}"
        "}";
    vn_plan *bad = NULL;
    vn_status st = vn_plan_load_json(incompat, strlen(incompat), &bad);
    CHECK(st == VN_ECONFORM && bad == NULL);
}

int main(void) {
    test_sha256();
    test_json();
    test_example_plan();
    test_mock_run();
    test_i10_tile_fs();
    printf("test_exec: %d checks, %d failed\n", n_check, n_fail);
    return n_fail ? 1 : 0;
}
