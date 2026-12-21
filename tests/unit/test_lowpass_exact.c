/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * test_lowpass_exact.c -- low-budget kernel levers (both builds): the exact optimisations are bit-identical.
 *  1. WLS tables: vn__wls_table / vn__wls_fast_table (one LU factorisation replayed per rhs) are bit-identical to the
 *     per-rhs Gaussian elimination they replaced (reference copy below), ntap 2..16, fmax 0.05..0.45, incl. the
 *     pivot-swap edge (fmax near 0.5 makes G ill-conditioned) and QT boundary rows q = 0 and q = QT.
 *  2. Band series of a medium tile (n_fft in the small-Bailey range [16384, 262144), 2 detectors, gapped SFTs):
 *     a. identical on a fresh arena, on recycled pool chunks poisoned with NaN bytes, and in a child process with
 *        VERNIER_ARENA_POOL=0, VERNIER_PREP_TW_SIMD=0 (scalar twiddle rows) and VERNIER_PREP_GAP_BSEARCH=0 (the former
 *        sample-by-sample SFT-edge / gap scans) -> pool, SIMD twiddles and the binary-searched edges are exact
 *        (the synthetic data has a one-SFT gap and SFT edges inside resampler blocks);
 *     b. bit-identical for 1 and 3 threads.
 *  3. Arena pool: chunks >= 64 MB are 2 MB aligned; under a tight RLIMIT_AS (child) an allocation that only fits
 *     once the pooled chunks are released succeeds (drain + retry), and logical used/peak accounting is unchanged.
 */
#define _DEFAULT_SOURCE 1
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <unistd.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#include "vernier.h"
#include "../../src/prep/prep_internal.h"

static int n_fail = 0;
#define CHECK(c, ...) do { if (!(c)) { n_fail++; printf("FAIL %s:%d: ", __FILE__, __LINE__); printf(__VA_ARGS__); printf("\n"); } } while (0)

/* ---- 1. reference WLS tables (the pre-K1 per-rhs elimination, verbatim) ---- */
static double ref_sinc_pi(double x) { return fabs(x) < 1e-12 ? 1.0 : sin(M_PI * x) / (M_PI * x); }
static int ref_solve(int n, const double *A, const double *b, double *x) {
    double M[VN_WLS_MAXTAP][VN_WLS_MAXTAP + 1];
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) M[i][j] = A[i * n + j];
        M[i][n] = b[i];
    }
    for (int c = 0; c < n; c++) {
        int p = c;
        for (int r = c + 1; r < n; r++)
            if (fabs(M[r][c]) > fabs(M[p][c])) p = r;
        if (M[p][c] == 0.0) return -1;
        if (p != c)
            for (int k = c; k <= n; k++) { double t = M[c][k]; M[c][k] = M[p][k]; M[p][k] = t; }
        for (int r = c + 1; r < n; r++) {
            double f = M[r][c] / M[c][c];
            for (int k = c; k <= n; k++) M[r][k] -= f * M[c][k];
        }
    }
    for (int i = n - 1; i >= 0; i--) {
        double s = M[i][n];
        for (int j = i + 1; j < n; j++) s -= M[i][j] * x[j];
        x[i] = s / M[i][i];
    }
    return 0;
}
static void ref_gram(int ntap, double fmax, double *G) {
    for (int a = 0; a < ntap; a++)
        for (int b = 0; b < ntap; b++)
            G[a * ntap + b] = 2.0 * fmax * ref_sinc_pi(2.0 * fmax * (double)(a - b)) + (a == b ? 1e-9 : 0.0);
}
static int ref_wls_table(int ntap, double fmax, float *tab) {
    const int W = ntap / 2;
    double G[VN_WLS_MAXTAP * VN_WLS_MAXTAP], rhs[VN_WLS_MAXTAP], sol[VN_WLS_MAXTAP];
    ref_gram(ntap, fmax, G);
    for (int q = 0; q <= VN_WLS_QT; q++) {
        const double u = (double)q / VN_WLS_QT;
        for (int a = 0; a < ntap; a++) rhs[a] = 2.0 * fmax * ref_sinc_pi(2.0 * fmax * ((double)(a - W + 1) - u));
        if (ref_solve(ntap, G, rhs, sol) != 0) return -1;
        float *row = tab + (size_t)q * VN_WLS_MAXTAP;
        for (int a = 0; a < VN_WLS_MAXTAP; a++) row[a] = a < ntap ? (float)sol[a] : 0.0f;
    }
    return 0;
}
static int ref_wls_fast(int ntap, double fmax, vn_wls_row *rows) {
    const int W = ntap / 2;
    double G[VN_WLS_MAXTAP * VN_WLS_MAXTAP], rhs[VN_WLS_MAXTAP], sol_a[VN_WLS_MAXTAP], sol_b[VN_WLS_MAXTAP];
    ref_gram(ntap, fmax, G);
    const double inv_sqrt3 = 0.57735026918962576451, sqrt3 = 1.73205080756887729353;
    const double gl_lo = 0.5 * (1.0 - inv_sqrt3), gl_hi = 0.5 * (1.0 + inv_sqrt3);
    memset(rows, 0, sizeof(vn_wls_row) * VN_WLS_FAST_QT);
    for (int q = 0; q < VN_WLS_FAST_QT; q++) {
        const double ua = ((double)q + gl_lo) / (double)VN_WLS_FAST_QT;
        const double ub = ((double)q + gl_hi) / (double)VN_WLS_FAST_QT;
        for (int a = 0; a < ntap; a++) rhs[a] = 2.0 * fmax * ref_sinc_pi(2.0 * fmax * ((double)(a - W + 1) - ua));
        if (ref_solve(ntap, G, rhs, sol_a) != 0) return -1;
        for (int a = 0; a < ntap; a++) rhs[a] = 2.0 * fmax * ref_sinc_pi(2.0 * fmax * ((double)(a - W + 1) - ub));
        if (ref_solve(ntap, G, rhs, sol_b) != 0) return -1;
        double k0d[VN_WLS_MAXTAP], dkd[VN_WLS_MAXTAP];
        for (int a = 0; a < VN_WLS_MAXTAP; a++) {
            if (a < ntap) {
                double d = sqrt3 * (sol_b[a] - sol_a[a]);
                k0d[a] = 0.5 * (sol_a[a] + sol_b[a]) - 0.5 * d;
                dkd[a] = d;
            } else {
                k0d[a] = 0.0;
                dkd[a] = 0.0;
            }
        }
        for (int a = 0; a < 8; a++) {
            float v0 = (float)k0d[a], dv = (float)dkd[a];
            int g = a >> 2, j = (a & 3) << 1;
            rows[q].c[g].k0[j] = v0; rows[q].c[g].k0[j + 1] = v0;
            rows[q].c[g].dk[j] = dv; rows[q].c[g].dk[j + 1] = dv;
        }
        if (ntap <= 12) {
            for (int a = 8; a < 12; a++) {
                float v0 = (float)k0d[a], dv = (float)dkd[a];
                int j = (a - 8) << 1;
                rows[q].c[2].k0[j] = v0; rows[q].c[2].k0[j + 1] = v0;
                rows[q].c[2].dk[j] = dv; rows[q].c[2].dk[j + 1] = dv;
            }
        } else {
            static const int p8[8] = {0, 1, 4, 5, 2, 3, 6, 7};
            for (int i = 0; i < 8; i++) {
                rows[q].c[2].k0[p8[i]] = (float)k0d[8 + i];
                rows[q].c[2].dk[p8[i]] = (float)dkd[8 + i];
            }
        }
    }
    return 0;
}

/* ---- 2. synthetic medium tile ---- */
#define T_SFT 1800.0
#define T0GPS 1368975618.0
#define NSFT 6
#define FC 101.23
#define BAND 6.0
#define NB 15000
static const double TREF = T0GPS + 3.5 * 1800.0;
static double delay_fn(double t, int det, double *dd) {
    const double w_y = 2 * M_PI / 3.15576e7, w_d = 2 * M_PI / 86164.0, u = t - T0GPS;
    double ph = det ? 0.7 : 0.0;
    double d = 480.0 * sin(w_y * u + 1.0) + 0.012 * cos(w_d * u + ph);
    if (dd) *dd = 480.0 * w_y * cos(w_y * u + 1.0) - 0.012 * w_d * sin(w_d * u + ph);
    return d;
}
typedef struct { double *delay, *ddelay, *a, *b; vn_timing_table tt; } tab_t;
static void make_table(tab_t *T, int det) {
    int64_t n = (int64_t)((9 * T_SFT + 4000.0) / 60.0) + 1;
    T->delay = malloc(sizeof(double) * n); T->ddelay = malloc(sizeof(double) * n);
    T->a = malloc(sizeof(double) * n); T->b = malloc(sizeof(double) * n);
    for (int64_t i = 0; i < n; i++) {
        double t = T0GPS - 2000.0 + 60.0 * i;
        T->delay[i] = delay_fn(t, det, &T->ddelay[i]);
        T->a[i] = 0.5 + 0.3 * cos(2 * M_PI * (t - T0GPS) / 86164.0 + det);
        T->b[i] = 0.4 * sin(2 * M_PI * (t - T0GPS) / 86164.0 + det);
    }
    T->tt = (vn_timing_table){T0GPS - 2000.0, 60.0, n, T->delay, T->ddelay, T->a, T->b};
}
static uint64_t g_rng = 0x9E3779B97F4A7C15ull;
static double urand(void) { g_rng = g_rng * 6364136223846793005ull + 1442695040888963407ull; return ((g_rng >> 11) + 0.5) / 9007199254740992.0; }
static double grand(void) { return sqrt(-2.0 * log(urand())) * cos(2.0 * M_PI * urand()); }

static uint64_t fnv(uint64_t h, const void *p, size_t n) {
    const unsigned char *c = p;
    for (size_t i = 0; i < n; i++) { h ^= c[i]; h *= 1099511628211ull; }
    return h;
}
static uint64_t bs_hash(const vn_bandseries *b) {
    uint64_t h = 1469598103934665603ull;
    int rows = b->n_det * b->n_chan, wrows = b->merged ? 3 : 2 * b->n_det;
    int64_t nw = (b->n_samp + 63) / 64;
    h = fnv(h, &b->n_samp, sizeof b->n_samp);
    h = fnv(h, &b->t0_gps, sizeof b->t0_gps);
    for (int r = 0; r < rows; r++) {
        h = fnv(h, b->re + (size_t)r * (size_t)b->stride, sizeof(float) * (size_t)b->n_samp);
        h = fnv(h, b->im + (size_t)r * (size_t)b->stride, sizeof(float) * (size_t)b->n_samp);
    }
    for (int r = 0; r < wrows; r++) h = fnv(h, b->weight + (size_t)r * (size_t)b->stride, sizeof(float) * (size_t)b->n_samp);
    h = fnv(h, b->valid, sizeof(uint64_t) * (size_t)b->n_det * (size_t)nw);
    return h;
}

static vn_data *g_d = NULL;
static tab_t g_tb[2];
static double g_ts[NSFT];
static vn_cf32 *g_bins[2];
static void make_world(void) {
    for (int k = 0, slot = 0; k < NSFT; slot++) {   /* gap: slot 2 */
        if (slot == 2) continue;
        g_ts[k++] = T0GPS + slot * T_SFT;
    }
    const int64_t k0 = (int64_t)llround(FC * T_SFT) - NB / 2;
    vn_data_desc desc;
    memset(&desc, 0, sizeof desc);
    desc.source = VN_DATA_ARRAYS;
    desc.n_det = 2;
    desc.noise = VN_NOISE_KNOWN;
    for (int X = 0; X < 2; X++) {
        make_table(&g_tb[X], X);
        g_bins[X] = malloc(sizeof(vn_cf32) * NSFT * NB);
        const double sc = sqrt(T_SFT / 4.0);
        for (size_t i = 0; i < (size_t)NSFT * NB; i++) { g_bins[X][i].re = (float)(sc * grand()); g_bins[X][i].im = (float)(sc * grand()); }
        vn_sft_block *b = &desc.arrays[X];
        memcpy(b->detector, X ? "L1" : "H1", 3);
        b->n_sft = NSFT; b->T_sft = T_SFT; b->df = 1.0 / T_SFT; b->k0 = k0; b->n_bins = NB;
        b->t_start = g_ts; b->bins = g_bins[X]; b->sqrt_sn = NULL;
        desc.timing[X] = g_tb[X].tt;
        desc.sqrt_sn_known[X] = 1.0;
    }
    if (vn_data_open(&desc, &g_d) != VN_OK) { printf("FAIL vn_data_open\n"); exit(1); }
}
static uint64_t prep_hash(int nthr, int64_t *n_samp) {
    vn_prep_spec sp = {VN_RESAMP_WLS, 12, 1.25, VN_DECHIRP_TILE_CENTRE, 0, VN_NOISE_KNOWN, 101, 0, 0, 0, -1.0, 0, 0, 0 /* ABI 5 tile_da_lts, tile_dtasc_s */};
    vn_box box;
    memset(&box, 0, sizeof box);
    box.ref_time_gps = TREF;
    vn_tile_geom tile;
    memset(&tile, 0, sizeof tile);
    tile.f_c = FC; tile.fd_c = -3.0e-9; tile.band_hz = BAND;
#ifdef _OPENMP
    int old = omp_get_max_threads();
    omp_set_num_threads(nthr);
#else
    (void)nthr;
#endif
    vn_arena *a = NULL;
    vn_bandseries bs;
    uint64_t h = 0;
    if (vn_arena_create(0, &a) == VN_OK && vn_prep_bandseries(g_d, &sp, &box, &tile, a, &bs, NULL) == VN_OK) {
        h = bs_hash(&bs);
        if (n_samp) *n_samp = bs.n_samp;
    }
    vn_arena_destroy(a);
#ifdef _OPENMP
    omp_set_num_threads(old);
#endif
    return h;
}
/* fill the thread's arena pool with NaN-poisoned chunks of assorted sizes */
static void poison_pool(void) {
    static const size_t sz[] = {1u << 20, 3u << 20, 6u << 20, 13u << 20, 27u << 20};
    vn_arena *a = NULL;
    if (vn_arena_create(0, &a) != VN_OK) return;
    for (size_t i = 0; i < sizeof sz / sizeof sz[0]; i++) {
        void *p = vn_arena_alloc(a, sz[i], 0);
        if (p) memset(p, 0xFF, sz[i]);
    }
    vn_arena_destroy(a);
}

static int child_main(const char *mode) {
    if (!strcmp(mode, "prep")) {
        make_world();
        printf("%016llx\n", (unsigned long long)prep_hash(1, NULL));
        return 0;
    }
    if (!strcmp(mode, "rlimit")) {
        /* address space = current + 640 MB; pool cap = limit / 32 (>= 20 MB); pool a 16 MB chunk, then ask for headroom -
         * 6 MB: it does not fit next to the pooled chunk (forces drain + retry) but fits after the drain with ~4 MB to
         * spare for 2 MB alignment slack and other growth). */
        FILE *f = fopen("/proc/self/statm", "r");
        unsigned long pages = 0;
        if (!f || fscanf(f, "%lu", &pages) != 1) return 2;
        fclose(f);
        size_t vm = (size_t)pages * (size_t)sysconf(_SC_PAGESIZE);
        size_t head = 640u << 20;
        struct rlimit rl = {vm + head, vm + head};
        if (setrlimit(RLIMIT_AS, &rl) != 0) return 3;
        vn_arena *a = NULL;
        if (vn_arena_create(0, &a) != VN_OK) return 4;
        void *p = vn_arena_alloc(a, 16u << 20, 0);
        if (!p) return 5;
        memset(p, 1, 16u << 20);
        vn_arena_destroy(a);   /* 16 MB chunk retained by the pool (cap >= limit / 32 >= 20 MB) */
        if (vn_arena_create(0, &a) != VN_OK) return 6;
        size_t big = head - (6u << 20);
        void *q = vn_arena_alloc(a, big, 0);
        int ok = q != NULL && vn_arena_used(a) == big && vn_arena_peak(a) == big;
        vn_arena_destroy(a);
        printf("%s\n", ok ? "ok" : "fail");
        return 0;
    }
    return 1;
}

static int run_child(const char *self, const char *env, const char *mode, char *out, size_t n) {
    char cmd[4096];
    snprintf(cmd, sizeof cmd, "%s '%s' child %s", env, self, mode);
    FILE *p = popen(cmd, "r");
    if (!p) return -1;
    out[0] = 0;
    if (!fgets(out, (int)n, p)) out[0] = 0;
    int rc = pclose(p);
    size_t l = strlen(out);
    if (l && out[l - 1] == '\n') out[l - 1] = 0;
    return rc;
}

int main(int argc, char **argv) {
    /* pool every chunk size here (default minimum 16 MB) so the small test tile runs on recycled chunks too; set before
     * the first arena use, inherited by the child processes */
    if (!getenv("VERNIER_ARENA_POOL_MIN_MB")) setenv("VERNIER_ARENA_POOL_MIN_MB", "0", 1);
    if (argc >= 3 && !strcmp(argv[1], "child")) return child_main(argv[2]);
    char self[4096];
    ssize_t sl = readlink("/proc/self/exe", self, sizeof self - 1);
    if (sl <= 0) { printf("FAIL readlink\n"); return 1; }
    self[sl] = 0;

    /* 1. WLS tables */
    {
        static const double fm[] = {0.05, 0.1, 0.2, 0.25, 0.3, 0.4, 0.45, 0.4999};
        float *t_new = malloc(sizeof(float) * (VN_WLS_QT + 1) * VN_WLS_MAXTAP);
        float *t_ref = malloc(sizeof(float) * (VN_WLS_QT + 1) * VN_WLS_MAXTAP);
        vn_wls_row *r_ref = aligned_alloc(64, sizeof(vn_wls_row) * VN_WLS_FAST_QT);
        int n_cmp = 0;
        for (int nt = 2; nt <= VN_WLS_MAXTAP; nt += 2)
            for (size_t i = 0; i < sizeof fm / sizeof fm[0]; i++) {
                memset(t_new, 0, sizeof(float) * (VN_WLS_QT + 1) * VN_WLS_MAXTAP);
                memset(t_ref, 0, sizeof(float) * (VN_WLS_QT + 1) * VN_WLS_MAXTAP);
                int e_new = vn__wls_table(nt, fm[i], t_new) != VN_OK;
                int e_ref = ref_wls_table(nt, fm[i], t_ref) != 0;
                CHECK(e_new == e_ref, "wls_table status ntap %d fmax %g", nt, fm[i]);
                CHECK(!memcmp(t_new, t_ref, sizeof(float) * (VN_WLS_QT + 1) * VN_WLS_MAXTAP),
                      "wls_table not bit-identical ntap %d fmax %g", nt, fm[i]);
                /* the fast table is cached for the process (8 slots, never freed): check 6 shapes (production 12 /
                 * 0.25 and 16 / 0.30, pivot and fmax edges) so the cache is not overrun (it would leak) */
                const int fast_case = (nt == 12 && fm[i] == 0.25) || (nt == 16 && fm[i] == 0.3) ||
                                      (nt == 2 && fm[i] == 0.45) || (nt == 8 && fm[i] == 0.1) ||
                                      (nt == 14 && fm[i] == 0.4999) || (nt == 16 && fm[i] == 0.05);
                if (!fast_case) { n_cmp++; continue; }
                const vn_wls_row *r_new = NULL;
                e_new = vn__wls_fast_table(nt, fm[i], &r_new) != VN_OK;
                e_ref = ref_wls_fast(nt, fm[i], r_ref) != 0;
                CHECK(e_new == e_ref, "wls_fast status ntap %d fmax %g", nt, fm[i]);
                if (!e_new && !e_ref)
                    CHECK(!memcmp(r_new, r_ref, sizeof(vn_wls_row) * VN_WLS_FAST_QT),
                          "wls_fast_table not bit-identical ntap %d fmax %g", nt, fm[i]);
                n_cmp++;
            }
        printf("WLS tables: %d (ntap, fmax) pairs (6 fast tables) bit-identical to the per-rhs elimination\n", n_cmp);
        free(t_new); free(t_ref); free(r_ref);
    }

    /* 2. band series: fresh arena, poisoned pool chunks, pool off + scalar twiddles (child), threads */
    make_world();
    int64_t n_samp = 0;
    uint64_t h1 = prep_hash(1, &n_samp);
    CHECK(h1 != 0 && n_samp > 0, "prep failed");
    poison_pool();
    uint64_t h2 = prep_hash(1, NULL);
    CHECK(h2 == h1, "band series differs on recycled NaN-poisoned pool chunks (%016llx vs %016llx)",
          (unsigned long long)h2, (unsigned long long)h1);
    poison_pool();
    uint64_t h3 = prep_hash(3, NULL);
    CHECK(h3 == h1, "band series differs with 3 threads (%016llx vs %016llx)", (unsigned long long)h3,
          (unsigned long long)h1);
    char buf[256];
    int rc = run_child(self, "VERNIER_ARENA_POOL=0 VERNIER_PREP_TW_SIMD=0 VERNIER_PREP_GAP_BSEARCH=0", "prep", buf, sizeof buf);
    char want[32];
    snprintf(want, sizeof want, "%016llx", (unsigned long long)h1);
    CHECK(rc == 0 && !strcmp(buf, want), "pool off + scalar twiddles + linear edge scans: %s vs %s (rc %d)", buf, want, rc);
    rc = run_child(self, "VERNIER_PREP_GAP_BSEARCH=0", "prep", buf, sizeof buf);
    CHECK(rc == 0 && !strcmp(buf, want), "linear edge scans: %s vs %s (rc %d)", buf, want, rc);
    rc = run_child(self, "VERNIER_ARENA_POOL=1 VERNIER_PREP_TW_SIMD=1", "prep", buf, sizeof buf);
    CHECK(rc == 0 && !strcmp(buf, want), "pool on + SIMD twiddles (child): %s vs %s (rc %d)", buf, want, rc);
    printf("band series (n_samp %lld): fresh / poisoned pool / 3 threads / pool off + scalar twiddles + linear edge "
           "scans identical\n",
           (long long)n_samp);

    /* 3. arena pool: huge-page alignment, accounting, RLIMIT_AS drain + retry */
    {
        vn_arena *a = NULL;
        CHECK(vn_arena_create(0, &a) == VN_OK, "arena");
        size_t big = 70u << 20;
        unsigned char *p = vn_arena_alloc(a, big, 0);
        CHECK(p != NULL && ((uintptr_t)p & ((2u << 20) - 1)) == 0, "70 MB chunk not 2 MB aligned (%p)", (void *)p);
        CHECK(vn_arena_used(a) == big && vn_arena_peak(a) == big, "accounting %zu %zu", vn_arena_used(a), vn_arena_peak(a));
        vn_arena_destroy(a);
    }
#if defined(__SANITIZE_ADDRESS__)
    printf("RLIMIT_AS drain + retry: skipped under AddressSanitizer (shadow memory needs the address space)\n");
#else
    rc = run_child(self, "VERNIER_ARENA_POOL=1", "rlimit", buf, sizeof buf);
    CHECK(rc == 0 && !strcmp(buf, "ok"), "RLIMIT_AS drain + retry: '%s' (rc %d)", buf, rc);
#endif

    vn_data_free(g_d);
    for (int X = 0; X < 2; X++) {
        free(g_bins[X]); free(g_tb[X].delay); free(g_tb[X].ddelay); free(g_tb[X].a); free(g_tb[X].b);
    }
    printf("%s: %d failures\n", __FILE__, n_fail);
    return n_fail ? 1 : 0;
}
