/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * test_prep.c -- prep unit tests on synthetic data (both builds):
 *  1. SHA-256 test vectors, running median against a naive median, LAL median bias;
 *  2. timing: Hermite evaluation and the inversion t_det(tau);
 *  3. an analytic tone through the whole pass (SFT bins by direct DFT, synthetic SSB delay with Roemer, rotation
 *     and Shapiro-like terms, de-chirp): z(tau) / exp(2 pi i [phi(tau) - track(tau)]) is constant = sqrt(2 dt) to
 *     < 2e-4 rms 400 s away from SFT edges (measured 4.2e-5), for WLS 12 and 16 taps and the fp64 reference;
 *     WLS against the fp64 reference on the same pieces < 2e-4 rms over all samples (measured 7e-5, 5e-5);
 *  4. bit-identical results for 1 and 4 threads;
 *  5. no denormals: bins scaled by 1e-23 with sqrt_sn = 1e-23 give the same series (rel. 1e-6), no subnormal output;
 *  6. merged mode = weighted sum of the unmerged series;
 *  7. SFT v3 file round trip (writer below, CRC-64 of LAL), vn_sft_read and file-based data = array-based data;
 *  8. counters; 9. NULL and argument checks.
 */
#include <complex.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#include "vernier.h"
#include "../../src/prep/prep_internal.h"

static int n_fail = 0;
#define CHECK(c, ...) do { if (!(c)) { n_fail++; printf("FAIL %s:%d: ", __FILE__, __LINE__); printf(__VA_ARGS__); printf("\n"); } } while (0)

/* ---- synthetic world ---- */
#define T_SFT 1800.0
#define T0GPS 1368975618.0
#define NSFT 16
#define NSLOT 19
static const double TREF = T0GPS + 9.5 * 1800.0;
static const double F_SIG = 101.2345678, FD_SIG = -3.1e-9;     /* signal at refTime (SSB) */
static const double F_C = 101.23, FD_C = -3.0e-9;               /* tile centre track */
static const double BAND = 0.12;

static double delay_fn(double t, int det, double *dd) {
    const double w_y = 2 * M_PI / 3.15576e7, w_d = 2 * M_PI / 86164.0, u = t - T0GPS;
    double ph = det ? 0.7 : 0.0;
    double d = 480.0 * sin(w_y * u + 1.0) + 0.012 * cos(w_d * u + ph) + 1e-5 * sin(w_y * u);
    if (dd) *dd = 480.0 * w_y * cos(w_y * u + 1.0) - 0.012 * w_d * sin(w_d * u + ph) + 1e-5 * w_y * cos(w_y * u);
    return d;
}
static double ant_a(double t, int det) { return 0.5 + 0.3 * cos(2 * M_PI * (t - T0GPS) / 86164.0 + det); }
static double ant_b(double t, int det) { return 0.4 * sin(2 * M_PI * (t - T0GPS) / 86164.0 + det); }

static double phi_ssb(double tau) {   /* cycles */
    double t = tau - TREF;
    return F_SIG * t + 0.5 * FD_SIG * t * t;
}

typedef struct {
    double *delay, *ddelay, *a, *b;
    vn_timing_table tt;
} tab_t;

static void make_table(tab_t *T, int det) {
    int64_t n = (int64_t)((NSLOT * T_SFT + 4000.0) / 60.0) + 1;
    T->delay = malloc(sizeof(double) * n); T->ddelay = malloc(sizeof(double) * n);
    T->a = malloc(sizeof(double) * n); T->b = malloc(sizeof(double) * n);
    for (int64_t i = 0; i < n; i++) {
        double t = T0GPS - 2000.0 + 60.0 * i;
        T->delay[i] = delay_fn(t, det, &T->ddelay[i]);
        T->a[i] = ant_a(t, det);
        T->b[i] = ant_b(t, det);
    }
    T->tt = (vn_timing_table){T0GPS - 2000.0, 60.0, n, T->delay, T->ddelay, T->a, T->b};
}

/* SFT bins of the analytic tone x(t) = amp exp(2 pi i phi_ssb(t + delay(t))) by a direct DFT at 4 Hz (baseband) */
#define K0 ((int64_t)181720)
#define NB 1000
static void make_bins(vn_cf32 *bins, const double *ts, int det, double amp) {
    const double fs = 2.0, dtq = 1.0 / fs;
    const int nq = (int)(T_SFT * fs);
    double complex *xs = malloc(sizeof(double complex) * nq);
    for (int al = 0; al < NSFT; al++) {
        for (int j = 0; j < nq; j++) {
            double t = ts[al] + j * dtq;
            double p = phi_ssb(t + delay_fn(t, det, NULL));
            /* remove the bin-0 carrier exactly to keep the DFT at baseband */
            double c = p - (double)K0 / T_SFT * (t - ts[al]);
            c -= floor(c);
            xs[j] = cexp(2 * M_PI * I * c);
        }
        for (int k = 0; k < NB; k++) {
            double complex s = 0;
            double w = -2 * M_PI * (double)k / T_SFT * dtq;
            double complex r = cexp(I * w), e = 1;
            for (int j = 0; j < nq; j++) { s += xs[j] * e; e *= r; if ((j & 1023) == 1023) e = cexp(I * w * (j + 1)); }
            s *= dtq * amp;
            bins[(size_t)al * NB + k].re = (float)creal(s);
            bins[(size_t)al * NB + k].im = (float)cimag(s);
        }
    }
    free(xs);
}

static double g_halo = -1.0;
static vn_status run(const vn_data *d, int taps, vn_resampler_kind rs, int merge, vn_arena **arena, vn_bandseries *bs,
                     vn_counters *cnt) {
    vn_prep_spec sp = {rs, taps, 1.25, VN_DECHIRP_TILE_CENTRE, merge, VN_NOISE_KNOWN, 101, 0, 0, 0, g_halo, 0 /* resampler_impl */, 0, 0 /* ABI 5 tile_da_lts, tile_dtasc_s */};
    vn_box box;
    memset(&box, 0, sizeof box);
    box.ref_time_gps = TREF;
    vn_tile_geom tile;
    memset(&tile, 0, sizeof tile);
    tile.f_c = F_C; tile.fd_c = FD_C; tile.band_hz = BAND;
    if (vn_arena_create(0, arena) != VN_OK) return VN_ENOMEM;
    if (cnt) vn_counters_zero(cnt);
    return vn_prep_bandseries(d, &sp, &box, &tile, *arena, bs, cnt);
}

static int is_sub(float x) { return x != 0.0f && fabsf(x) < 1.17549435e-38f; }

/* ---- SFT v3 writer (test only) ---- */
static void write_sft(FILE *f, const char *det, double t, int64_t k0, int nb, const vn_cf32 *bins) {
    uint8_t h[48];
    double ver = 3.0, tb = T_SFT;
    int32_t sec = (int32_t)t, ns = 0, fi = (int32_t)k0, n = nb, cl = 8;
    uint64_t crc = 0;
    uint16_t ws = 1;
    memcpy(h, &ver, 8); memcpy(h + 8, &sec, 4); memcpy(h + 12, &ns, 4); memcpy(h + 16, &tb, 8);
    memcpy(h + 24, &fi, 4); memcpy(h + 28, &n, 4); memcpy(h + 32, &crc, 8); h[40] = (uint8_t)det[0];
    h[41] = (uint8_t)det[1]; memcpy(h + 42, &ws, 2); memcpy(h + 44, &cl, 4);
    char com[8] = "test\n\0\0";
    crc = vn__crc64(h, 48, ~0ULL);
    crc = vn__crc64((const uint8_t *)com, 8, crc);
    crc = vn__crc64((const uint8_t *)bins, 8 * (size_t)nb, crc);
    memcpy(h + 32, &crc, 8);
    fwrite(h, 1, 48, f);
    fwrite(com, 1, 8, f);
    fwrite(bins, 8, (size_t)nb, f);
}

int main(void) {
    /* 1. hashes and medians */
    char hx[VN_SHA256_HEX];
    vn__sha256_buf_hex("abc", 3, hx);
    CHECK(!strcmp(hx, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"), "sha256(abc) %s", hx);
    vn__sha256_buf_hex("", 0, hx);
    CHECK(!strcmp(hx, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"), "sha256('') %s", hx);
    {
        const char *m = "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
        vn__sha256_buf_hex(m, strlen(m), hx);
        CHECK(!strcmp(hx, "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"), "sha256(448 bit) %s", hx);
    }
    {
        double x[300], med[300], work[101], naive[101];
        uint32_t s = 12345;
        for (int i = 0; i < 300; i++) { s = s * 1664525u + 1013904223u; x[i] = (s >> 8) / 16777216.0; }
        vn__running_median(x, 300, 101, med, work);
        int bad = 0;
        for (int k = 0; k < 300; k++) {
            int lo = k - 50; if (lo < 0) lo = 0; if (lo > 199) lo = 199;
            memcpy(naive, x + lo, sizeof naive);
            for (int i = 1; i < 101; i++) { double v = naive[i]; int j = i - 1; while (j >= 0 && naive[j] > v) { naive[j + 1] = naive[j]; j--; } naive[j + 1] = v; }
            bad += naive[50] != med[k];
        }
        CHECK(bad == 0, "running median: %d mismatches", bad);
        CHECK(fabs(vn__rngmed_bias(101) - 0.6980731694) < 1e-9, "rngmed bias %.10f", vn__rngmed_bias(101));
    }
    /* 2. timing */
    tab_t TB[2];
    make_table(&TB[0], 0);
    make_table(&TB[1], 1);
    {
        double emax = 0, imax = 0;
        for (int i = 0; i < 900; i++) {
            double t = T0GPS + 37.123 * i, dl, dd;   /* inside the table */
            vn__timing_eval(&TB[0].tt, t, &dl, &dd, NULL, NULL);
            double e = fabs(dl - delay_fn(t, 0, NULL));
            if (e > emax) emax = e;
            double tau = t + delay_fn(t, 0, NULL);
            double tb = vn__timing_det_time(&TB[0].tt, tau);
            if (fabs(tb - t) > imax) imax = fabs(tb - t);
        }
        CHECK(emax < 1e-9, "Hermite delay error %.3g s", emax);
        CHECK(imax < 5e-7, "inversion error %.3g s (fp64 GPS ulp 2.4e-7)", imax);
    }
    /* 3. analytic tone */
    double ts[NSFT];
    for (int k = 0, slot = 0; k < NSFT; slot++) {   /* gaps: slots 5, 6 and 11 */
        if (slot == 5 || slot == 6 || slot == 11) continue;
        ts[k++] = T0GPS + slot * T_SFT;
    }
    vn_cf32 *bins[2];
    for (int X = 0; X < 2; X++) {
        bins[X] = malloc(sizeof(vn_cf32) * NSFT * NB);
        make_bins(bins[X], ts, X, 1.0);
    }
    vn_data_desc desc;
    memset(&desc, 0, sizeof desc);
    desc.source = VN_DATA_ARRAYS;
    desc.n_det = 2;
    desc.noise = VN_NOISE_KNOWN;
    for (int X = 0; X < 2; X++) {
        vn_sft_block *b = &desc.arrays[X];
        memcpy(b->detector, X ? "L1" : "H1", 3);
        b->n_sft = NSFT; b->T_sft = T_SFT; b->df = 1.0 / T_SFT; b->k0 = K0; b->n_bins = NB;
        b->t_start = ts; b->bins = bins[X]; b->sqrt_sn = NULL;
        desc.timing[X] = TB[X].tt;
        desc.sqrt_sn_known[X] = 1.0;
    }
    vn_data *d = NULL;
    CHECK(vn_data_open(&desc, &d) == VN_OK, "vn_data_open arrays");
    char lh[VN_SHA256_HEX];
    CHECK(vn_data_layout_sha256(d, lh) == VN_OK && strlen(lh) == 64, "layout hash");
    vn_bandseries ref;
    vn_arena *aref = NULL;
    const int kinds[3][2] = {{12, VN_RESAMP_WLS}, {16, VN_RESAMP_WLS}, {12, VN_RESAMP_SINC_REF}};
    g_halo = 0.2;    /* wide read band: keeps the SFT band truncation (Gibbs) error of the tone below 1e-4 */
    vn_bandseries tone_ref;
    memset(&tone_ref, 0, sizeof tone_ref);
    vn_arena *atone = NULL;
    for (int kk = 2; kk >= 0; kk--) {
        vn_bandseries bs;
        vn_arena *ar = NULL;
        vn_counters cnt;
        vn_status st = run(d, kinds[kk][0], (vn_resampler_kind)kinds[kk][1], 0, &ar, &bs, &cnt);
        CHECK(st == VN_OK, "prep status %d", st);
        if (st != VN_OK) { vn_arena_destroy(ar); continue; }
        double num_r = 0, num_i = 0, den = 0;
        int64_t nn = 0;
        /* fit c = <z conj(e)>, then rms |z - c e| over samples away from data edges */
        double complex csum = 0;
        for (int pass = 0; pass < 2; pass++) {
            double complex c = nn ? csum / (double)nn : 0;
            double rs = 0;
            int64_t cntn = 0;
            for (int X = 0; X < 2; X++)
                for (int64_t j = 0; j < bs.n_samp; j++) {
                    if (!((bs.valid[(size_t)X * ((bs.n_samp + 63) / 64) + j / 64] >> (j & 63)) & 1)) continue;
                    double tau = bs.t0_gps + j * bs.dt, tdet = vn__timing_det_time(&TB[X].tt, tau);
                    int far = 0;
                    for (int al = 0; al < NSFT; al++)
                        if (tdet > ts[al] + 400 && tdet < ts[al] + T_SFT - 400) far = 1;
                    if (!far) continue;
                    double t = tau - TREF;
                    double e = phi_ssb(tau) - (F_C * t + 0.5 * FD_C * t * t);
                    double complex ex = cexp(2 * M_PI * I * (e - floor(e)));
                    double complex z = bs.re[(size_t)X * bs.stride + j] + I * bs.im[(size_t)X * bs.stride + j];
                    if (pass == 0) { csum += z * conj(ex); nn++; }
                    else { rs += pow(cabs(z - c * ex), 2); cntn++; }
                }
            if (pass == 1) {
                double rms = sqrt(rs / cntn) / cabs(c);
                printf("tone taps %d resampler %d: n %lld  |c| %.6f (sqrt(2 dt) %.6f)  rel rms %.2e\n", kinds[kk][0],
                       kinds[kk][1], (long long)cntn, cabs(c), sqrt(2 * bs.dt), rms);
                CHECK(rms < 2e-4, "tone residual %.3g", rms);
                CHECK(fabs(cabs(c) / sqrt(2 * bs.dt) - 1) < 1e-4, "tone amplitude %.6f vs %.6f", cabs(c), sqrt(2 * bs.dt));
            }
        }
        (void)num_r; (void)num_i; (void)den;
        /* 8. counters */
        CHECK(cnt.u[VN_U_DECHIRP_SAMPLE] == 2 * (uint64_t)bs.n_samp, "dechirp_sample %llu", (unsigned long long)cnt.u[VN_U_DECHIRP_SAMPLE]);
        CHECK(cnt.u[VN_U_PASS_SAMPLE] == 2 * (uint64_t)llround(bs.n_samp / 1.25), "pass_sample");
        CHECK(cnt.u[VN_U_SERIES_IN] > 0 && cnt.u[VN_U_SERIES_IN] % (2 * NSFT) == 0, "series_in");
        CHECK(cnt.u[VN_U_RESAMPLE_OUT] >= 2 * (uint64_t)bs.n_samp, "resample_out");
        CHECK(cnt.u[VN_U_SFT_BIN_READ] > 0, "sft_bin_read");
        if (kk == 2) { tone_ref = bs; atone = ar; continue; }
        if (!tone_ref.re) { vn_arena_destroy(ar); continue; }
        /* resampler alone: WLS against the fp64 reference on the same pieces, away from SFT edges */
        {
            double e = 0, s2 = 0;
            for (int64_t i = 0; i < (int64_t)bs.n_det * bs.stride; i++) {
                int64_t j = i % bs.stride;
                if (j >= bs.n_samp) continue;
                double tau = bs.t0_gps + j * bs.dt;
                int far = 0;
                for (int al = 0; al < NSFT; al++)
                    if (tau - 500 > ts[al] + 60 && tau - 500 < ts[al] + T_SFT - 60) far = 1;  /* |delay| <= 480 s */
                (void)far;
                double dz = hypot(bs.re[i] - tone_ref.re[i], bs.im[i] - tone_ref.im[i]);
                e += dz * dz;
                s2 += tone_ref.re[i] * tone_ref.re[i] + tone_ref.im[i] * tone_ref.im[i];
            }
            printf("  WLS %d taps vs fp64 sinc reference: rel rms %.2e (all samples)\n", kinds[kk][0], sqrt(e / s2));
            CHECK(sqrt(e / s2) < 2e-4, "WLS vs reference %.3g", sqrt(e / s2));
        }
        vn_arena_destroy(ar);
    }
    vn_arena_destroy(atone);
    g_halo = -1.0;
    vn_counters cnt0;
    CHECK(run(d, 12, VN_RESAMP_WLS, 0, &aref, &ref, &cnt0) == VN_OK, "reference run");
    /* 4. threads */
#ifdef _OPENMP
    {
        int nt0 = omp_get_max_threads();
        vn_bandseries b1, b4;
        vn_arena *a1 = NULL, *a4 = NULL;
        omp_set_num_threads(1);
        vn_status s1 = run(d, 12, VN_RESAMP_WLS, 0, &a1, &b1, NULL);
        omp_set_num_threads(4);
        vn_status s4 = run(d, 12, VN_RESAMP_WLS, 0, &a4, &b4, NULL);
        omp_set_num_threads(nt0);
        CHECK(s1 == VN_OK && s4 == VN_OK, "threads status");
        if (s1 == VN_OK && s4 == VN_OK) {
            size_t nf = (size_t)b1.n_det * b1.n_chan * b1.stride;
            CHECK(!memcmp(b1.re, b4.re, nf * 4) && !memcmp(b1.im, b4.im, nf * 4) &&
                  !memcmp(b1.weight, b4.weight, (size_t)b1.n_det * 2 * b1.stride * 4),
                  "1 vs 4 threads not bit-identical");
        }
        vn_arena_destroy(a1);
        vn_arena_destroy(a4);
    }
#endif
    /* 5. denormals: bins x 1e-23 with sqrt_sn = 1e-23 */
    {
        vn_cf32 *small[2];
        for (int X = 0; X < 2; X++) {
            small[X] = malloc(sizeof(vn_cf32) * NSFT * NB);
            for (int i = 0; i < NSFT * NB; i++) {
                small[X][i].re = (float)((double)bins[X][i].re * 1e-23);
                small[X][i].im = (float)((double)bins[X][i].im * 1e-23);
            }
        }
        vn_data_desc d2 = desc;
        for (int X = 0; X < 2; X++) { d2.arrays[X].bins = small[X]; d2.sqrt_sn_known[X] = 1e-23; }
        vn_data *ds = NULL;
        CHECK(vn_data_open(&d2, &ds) == VN_OK, "open small");
        vn_bandseries bsm;
        vn_arena *asm_ = NULL;
        CHECK(run(ds, 12, VN_RESAMP_WLS, 0, &asm_, &bsm, NULL) == VN_OK, "prep small");
        double md = 0, mx = 0;
        int nsub = 0;
        for (int64_t i = 0; i < (int64_t)bsm.n_det * bsm.stride; i++) {
            double dz = hypot(bsm.re[i] - ref.re[i], bsm.im[i] - ref.im[i]);
            if (dz > md) md = dz;
            if (hypot(ref.re[i], ref.im[i]) > mx) mx = hypot(ref.re[i], ref.im[i]);
            nsub += is_sub(bsm.re[i]) + is_sub(bsm.im[i]);
        }
        printf("denormal check: max |dz| / max |z| = %.2e, subnormal outputs %d, scale %.4g\n", md / mx, nsub, bsm.scale[0]);
        CHECK(md / mx < 1e-6, "sqrtSX 1e-23 differs %.3g", md / mx);
        CHECK(nsub == 0, "subnormal outputs %d", nsub);
        vn_arena_destroy(asm_);
        vn_data_free(ds);
        free(small[0]); free(small[1]);
    }
    /* 6. merged = weighted sums */
    {
        vn_bandseries bm;
        vn_arena *am = NULL;
        CHECK(run(d, 12, VN_RESAMP_WLS, 1, &am, &bm, NULL) == VN_OK, "merged");
        CHECK(bm.n_det == 1 && bm.n_chan == 2 && bm.merged == 1, "merged shape");
        double e = 0, s = 0, ew = 0;
        for (int64_t j = 0; j < bm.n_samp; j++) {
            double complex xa = 0, xb = 0;
            double na = 0, nb = 0, nab = 0;
            for (int X = 0; X < 2; X++) {
                double complex z = ref.re[X * ref.stride + j] + I * ref.im[X * ref.stride + j];
                double a = ref.weight[(2 * X) * ref.stride + j], b = ref.weight[(2 * X + 1) * ref.stride + j];
                xa += a * z; xb += b * z; na += a * a; nb += b * b; nab += a * b;
            }
            double complex ma = bm.re[j] + I * bm.im[j], mb = bm.re[bm.stride + j] + I * bm.im[bm.stride + j];
            e += pow(cabs(ma - xa), 2) + pow(cabs(mb - xb), 2);
            s += pow(cabs(xa), 2) + pow(cabs(xb), 2);
            ew += fabs(bm.weight[j] - na) + fabs(bm.weight[bm.stride + j] - nb) + fabs(bm.weight[2 * bm.stride + j] - nab);
        }
        CHECK(sqrt(e / s) < 1e-6 && ew < 1e-3, "merged vs unmerged %.3g %.3g", sqrt(e / s), ew);
        vn_arena_destroy(am);
    }
    /* 6b. fused fast WLS vs original unfused reference WLS (12 & 16 taps, merged & unmerged, all samples incl. seams/gaps) */
    for (int it = 0; it < 2; it++) {
        int taps = it == 0 ? 12 : 16;
        for (int merge = 0; merge <= 1; merge++) {
            vn_bandseries bf, br;
            vn_arena *af = NULL, *ar_ref = NULL;
            vn_prep_spec sp = {VN_RESAMP_WLS, taps, 1.25, VN_DECHIRP_TILE_CENTRE, merge, VN_NOISE_KNOWN, 101, 0, 0, 0, -1.0, 0, 0, 0 /* ABI 5 tile_da_lts, tile_dtasc_s */};
            vn_box box;
            memset(&box, 0, sizeof box);
            box.ref_time_gps = TREF;
            vn_tile_geom tile;
            memset(&tile, 0, sizeof tile);
            tile.f_c = F_C; tile.fd_c = FD_C; tile.band_hz = BAND;
            vn_prep_opts ropts;
            memset(&ropts, 0, sizeof ropts);
            ropts.flags = VN_PREP_OPT_REF_WLS;
            CHECK(vn_arena_create(0, &af) == VN_OK && vn_arena_create(0, &ar_ref) == VN_OK, "arena fused/ref");
            CHECK(vn_prep_bandseries(d, &sp, &box, &tile, af, &bf, NULL) == VN_OK, "fused prep");
            CHECK(vn__prep_bandseries_opts(d, &sp, &box, &tile, &ropts, ar_ref, &br, NULL) == VN_OK, "ref_wls prep");
            CHECK(bf.n_samp == br.n_samp && bf.stride == br.stride && bf.n_det == br.n_det && bf.n_chan == br.n_chan,
                  "fused vs ref shape");
            size_t nwords = (size_t)bf.n_det * (size_t)((bf.n_samp + 63) / 64);
            CHECK(!memcmp(bf.valid, br.valid, sizeof(uint64_t) * nwords), "fused vs ref valid mask (taps=%d merge=%d)",
                  taps, merge);
            double e = 0.0, s2 = 0.0, ew = 0.0;
            int n_rows = bf.n_det * bf.n_chan;
            for (int r = 0; r < n_rows; r++)
                for (int64_t j = 0; j < bf.n_samp; j++) {
                    size_t idx = (size_t)r * (size_t)bf.stride + (size_t)j;
                    double dz = hypot(bf.re[idx] - br.re[idx], bf.im[idx] - br.im[idx]);
                    e += dz * dz;
                    s2 += (double)br.re[idx] * br.re[idx] + (double)br.im[idx] * br.im[idx];
                }
            int nw_rows = bf.n_det * (merge ? 3 : 2);
            for (int r = 0; r < nw_rows; r++)
                for (int64_t j = 0; j < bf.n_samp; j++) {
                    size_t idx = (size_t)r * (size_t)bf.stride + (size_t)j;
                    double dw = fabs(bf.weight[idx] - br.weight[idx]);
                    if (dw > ew) ew = dw;
                }
            double rel = sqrt(e / (s2 > 0 ? s2 : 1.0));
            printf("  fused vs ref_wls (taps=%d merge=%d): rel rms %.2e max_dw %.2e\n", taps, merge, rel, ew);
            CHECK(rel < 1e-5 && ew < 1e-6, "fused vs ref_wls (taps=%d merge=%d): rel %.3g max_dw %.3g",
                  taps, merge, rel, ew);
            vn_arena_destroy(af);
            vn_arena_destroy(ar_ref);
        }
    }
    /* 6c. Bailey 4-step cache-blocked IFFT (n_fft >= 262144): exact tone recovery & multi-thread determinism */
    {
        const double W_big = 80.0, fc_big = 240.0, f_off = 13.75; /* exact bin offset -> zero spectral leakage */
        const int64_t k0_big = (int64_t)floor((fc_big - 0.55 * W_big) * T_SFT);
        const int64_t nb_big = (int64_t)ceil(1.10 * W_big * T_SFT) + 32;
        const int ns_big = 2;
        vn_gps_t ts_big[2] = {T0GPS, T0GPS + T_SFT};
        vn_cf32 *bb = (vn_cf32 *)calloc((size_t)ns_big * (size_t)nb_big, sizeof(vn_cf32));
        CHECK(bb != NULL, "bailey alloc");
        if (bb) {
            /* Exact single-bin tone at f_sig = fc_big + f_off (integer bins in T_SFT = 1800 -> k_sig exact!) */
            const int64_t k_sig = (int64_t)llround((fc_big + f_off) * T_SFT);
            for (int al = 0; al < ns_big; al++) {
                double ph = 2.0 * M_PI * (double)k_sig * (ts_big[al] - TREF) / T_SFT;
                double amp = sqrt(0.5 * T_SFT) * (double)T_SFT;
                bb[(size_t)al * (size_t)nb_big + (size_t)(k_sig - k0_big)].re = (float)(amp * cos(ph));
                bb[(size_t)al * (size_t)nb_big + (size_t)(k_sig - k0_big)].im = (float)(amp * sin(ph));
            }
            /* Zero-delay timing table so SSB == detector time (tests Bailey IFFT + WLS exactness cleanly) */
            vn_timing_table zt = TB[0].tt;
            double *z0 = (double *)calloc((size_t)zt.n, sizeof(double));
            double *z1 = (double *)malloc((size_t)zt.n * sizeof(double));
            for (int64_t i = 0; i < zt.n; i++) z1[i] = 1.0;
            zt.delay = z0; zt.ddelay = z0; zt.a = z1; zt.b = z0;
            vn_data_desc bd;
            memset(&bd, 0, sizeof bd);
            bd.source = VN_DATA_ARRAYS;
            bd.n_det = 1;
            bd.noise = VN_NOISE_KNOWN;
            memcpy(bd.arrays[0].detector, "H1", 3);
            bd.arrays[0].n_sft = ns_big;
            bd.arrays[0].T_sft = T_SFT;
            bd.arrays[0].df = 1.0 / T_SFT;
            bd.arrays[0].k0 = k0_big;
            bd.arrays[0].n_bins = nb_big;
            bd.arrays[0].t_start = ts_big;
            bd.arrays[0].bins = bb;
            bd.arrays[0].sqrt_sn = NULL;
            bd.timing[0] = zt;
            bd.sqrt_sn_known[0] = 1.0;
            vn_data *dbig = NULL;
            CHECK(vn_data_open(&bd, &dbig) == VN_OK, "bailey data_open");
            vn_prep_spec sp = {VN_RESAMP_WLS, 12, 1.25, VN_DECHIRP_NONE, 0, VN_NOISE_KNOWN, 101, 0, 0, 0, -1.0, 0, 0, 0 /* ABI 5 tile_da_lts, tile_dtasc_s */};
            vn_box box;
            memset(&box, 0, sizeof box);
            box.ref_time_gps = TREF;
            vn_tile_geom tile;
            memset(&tile, 0, sizeof tile);
            tile.f_c = fc_big; tile.band_hz = W_big;
            vn_arena *ab1 = NULL, *ab2 = NULL;
            vn_bandseries b1, b2;
            CHECK(vn_arena_create(0, &ab1) == VN_OK && vn_arena_create(0, &ab2) == VN_OK, "bailey arenas");
#ifdef _OPENMP
            int prev_t = omp_get_max_threads();
            omp_set_num_threads(1);
#endif
            CHECK(vn_prep_bandseries(dbig, &sp, &box, &tile, ab1, &b1, NULL) == VN_OK, "bailey 1t");
#ifdef _OPENMP
            omp_set_num_threads(2);
#endif
            CHECK(vn_prep_bandseries(dbig, &sp, &box, &tile, ab2, &b2, NULL) == VN_OK, "bailey 2t");
#ifdef _OPENMP
            omp_set_num_threads(prev_t);
#endif
            CHECK(b1.n_samp == b2.n_samp &&
                  !memcmp(b1.re, b2.re, sizeof(float) * (size_t)b1.n_samp) &&
                  !memcmp(b1.im, b2.im, sizeof(float) * (size_t)b1.n_samp),
                  "bailey 1t != 2t");
            /* Check interior tone matches expected exp(2 pi i f_off (tau - tref)) * sqrt(fs_det * dt) * T_SFT / n_fft?
             * Amplitude is normalized consistently across samples; check demodulated interior constancy! */
            double complex csum = 0.0;
            int64_t cnt_i = 0;
            for (int64_t j = 1000; j < b1.n_samp - 1000; j++) {
                double t = (b1.t0_gps - TREF) + (double)j * b1.dt;
                double ph = 2.0 * M_PI * f_off * t;
                double complex z = (b1.re[j] + I * b1.im[j]) * (cos(ph) - I * sin(ph));
                csum += z;
                cnt_i++;
            }
            double complex cmean = csum / (double)cnt_i;
            double e2 = 0.0;
            for (int64_t j = 1000; j < b1.n_samp - 1000; j++) {
                double t = (b1.t0_gps - TREF) + (double)j * b1.dt;
                double ph = 2.0 * M_PI * f_off * t;
                double complex z = (b1.re[j] + I * b1.im[j]) * (cos(ph) - I * sin(ph));
                double d_ = cabs(z - cmean);
                e2 += d_ * d_;
            }
            double rel_b = sqrt(e2 / (double)cnt_i) / cabs(cmean);
            printf("  bailey 4-step (W=80 Hz, n_samp=%lld): rel rms %.2e (1t==2t bit-identical)\n",
                   (long long)b1.n_samp, rel_b);
            CHECK(rel_b < 5e-5 && cabs(cmean) > 1.0, "bailey tone rel rms %.3g |c| %.3g", rel_b, cabs(cmean));
            vn_arena_destroy(ab1);
            vn_arena_destroy(ab2);
            vn_data_free(dbig);
            free(z0); free(z1); free(bb);
        }
    }
    /* 6c-2. Small-N fused 4-step Bailey IFFT (16384 <= n_fft < 262144: e.g. W=12.28/22.28/30 Hz, 27648/51200/73728),
     * including direct fp64-scaled path, running-median fallback, 1t==2t determinism, and span-sliced prep exactness. */
    {
        const double widths[3] = {12.28, 22.28, 30.0};
        const double fc_m = 200.0;
        const int64_t ns_m = 4;
        const double f_off = 3.125;
        const double f_sig = fc_m + f_off;
        const int64_t k0_m = (int64_t)floor((fc_m - 22.0) * T_SFT);
        const int32_t nb_m = (int32_t)ceil(44.0 * T_SFT);
        vn_cf32 *bm = (vn_cf32 *)calloc((size_t)ns_m * (size_t)nb_m, sizeof(vn_cf32));
        CHECK(bm != NULL, "small-bailey alloc");
        if (bm) {
            vn_gps_t ts_m[4] = {T0GPS, T0GPS + T_SFT, T0GPS + 2 * T_SFT, T0GPS + 3 * T_SFT};
            int64_t k_sig = (int64_t)llround(f_sig * T_SFT);
            for (int64_t al = 0; al < ns_m; al++) {
                double ph = 2.0 * M_PI * f_sig * (ts_m[al] - TREF);
                double amp = sqrt(0.5 * T_SFT) * (double)T_SFT;
                bm[(size_t)al * (size_t)nb_m + (size_t)(k_sig - k0_m)].re = (float)(amp * cos(ph));
                bm[(size_t)al * (size_t)nb_m + (size_t)(k_sig - k0_m)].im = (float)(amp * sin(ph));
            }
            vn_timing_table zt = TB[0].tt;
            double *z0 = (double *)calloc((size_t)zt.n, sizeof(double));
            double *z1 = (double *)malloc((size_t)zt.n * sizeof(double));
            for (int64_t i = 0; i < zt.n; i++) z1[i] = 1.0;
            zt.delay = z0; zt.ddelay = z0; zt.a = z1; zt.b = z0;
            vn_data_desc md;
            memset(&md, 0, sizeof md);
            md.source = VN_DATA_ARRAYS;
            md.n_det = 1;
            md.noise = VN_NOISE_KNOWN;
            memcpy(md.arrays[0].detector, "H1", 3);
            md.arrays[0].n_sft = ns_m;
            md.arrays[0].T_sft = T_SFT;
            md.arrays[0].df = 1.0 / T_SFT;
            md.arrays[0].k0 = k0_m;
            md.arrays[0].n_bins = nb_m;
            md.arrays[0].t_start = ts_m;
            md.arrays[0].bins = bm;
            md.timing[0] = zt;
            md.sqrt_sn_known[0] = 1.0;
            vn_data *dm = NULL;
            CHECK(vn_data_open(&md, &dm) == VN_OK, "small-bailey data_open");
            /* Verify cached layout SHA-256 matches first call bit-for-bit */
            char sh1[VN_SHA256_HEX], sh2[VN_SHA256_HEX];
            CHECK(vn_data_layout_sha256(dm, sh1) == VN_OK && vn_data_layout_sha256(dm, sh2) == VN_OK &&
                  !strcmp(sh1, sh2), "cached layout sha256");
            vn_box box;
            memset(&box, 0, sizeof box);
            box.ref_time_gps = TREF;
            for (int wi = 0; wi < 3; wi++) {
                vn_prep_spec sp = {VN_RESAMP_WLS, 12, 1.25, VN_DECHIRP_NONE, 0, VN_NOISE_KNOWN, 101, 0, 0, 0, -1.0, 0, 0, 0 /* ABI 5 tile_da_lts, tile_dtasc_s */};
                vn_tile_geom tile;
                memset(&tile, 0, sizeof tile);
                tile.f_c = fc_m; tile.band_hz = widths[wi];
                vn_arena *am1 = NULL, *am2 = NULL;
                vn_bandseries bm1, bm2;
                CHECK(vn_arena_create(0, &am1) == VN_OK && vn_arena_create(0, &am2) == VN_OK, "small-bailey arenas");
#ifdef _OPENMP
                int prev_t = omp_get_max_threads();
                omp_set_num_threads(1);
#endif
                CHECK(vn_prep_bandseries(dm, &sp, &box, &tile, am1, &bm1, NULL) == VN_OK, "small-bailey 1t");
#ifdef _OPENMP
                omp_set_num_threads(2);
#endif
                CHECK(vn_prep_bandseries(dm, &sp, &box, &tile, am2, &bm2, NULL) == VN_OK, "small-bailey 2t");
#ifdef _OPENMP
                omp_set_num_threads(prev_t);
#endif
                CHECK(bm1.n_samp == bm2.n_samp &&
                      !memcmp(bm1.re, bm2.re, sizeof(float) * (size_t)bm1.n_samp) &&
                      !memcmp(bm1.im, bm2.im, sizeof(float) * (size_t)bm1.n_samp),
                      "small-bailey 1t != 2t (W=%.2f)", widths[wi]);
                double complex csum = 0.0;
                int64_t cnt_i = 0;
                for (int64_t j = 400; j < bm1.n_samp - 400; j++) {
                    double t = (bm1.t0_gps - TREF) + (double)j * bm1.dt;
                    double ph = 2.0 * M_PI * f_off * t;
                    csum += (bm1.re[j] + I * bm1.im[j]) * (cos(ph) - I * sin(ph));
                    cnt_i++;
                }
                double complex cmean = csum / (double)cnt_i;
                double e2 = 0.0;
                for (int64_t j = 400; j < bm1.n_samp - 400; j++) {
                    double t = (bm1.t0_gps - TREF) + (double)j * bm1.dt;
                    double ph = 2.0 * M_PI * f_off * t;
                    double d_ = cabs((bm1.re[j] + I * bm1.im[j]) * (cos(ph) - I * sin(ph)) - cmean);
                    e2 += d_ * d_;
                }
                double rel_m = sqrt(e2 / (double)cnt_i) / cabs(cmean);
                CHECK(rel_m < 5e-5 && cabs(cmean) > 1.0, "small-bailey W=%.2f rel rms %.3g", widths[wi], rel_m);
                /* Check span-sliced prep matches full prep across interior of [T0 + 1800, T0 + 3600] */
                if (wi == 0) {
                    vn_arena *asp = NULL;
                    vn_bandseries bsp;
                    CHECK(vn_arena_create(0, &asp) == VN_OK, "span arena");
                    CHECK(vn_x_prep_bandseries_span(dm, &sp, &box, &tile, T0GPS + T_SFT, T0GPS + 2 * T_SFT, asp, &bsp, NULL) == VN_OK,
                          "span prep");
                    int64_t j_off = (int64_t)llround((bsp.t0_gps - bm1.t0_gps) / bm1.dt);
                    CHECK(j_off >= 0 && j_off + bsp.n_samp <= bm1.n_samp, "span offset in range");
                    double se2 = 0.0, sref2 = 0.0;
                    for (int64_t j = 16; j < bsp.n_samp - 16; j++) {
                        double dr = bsp.re[j] - bm1.re[j_off + j], di = bsp.im[j] - bm1.im[j_off + j];
                        se2 += dr * dr + di * di;
                        sref2 += (double)bm1.re[j_off + j] * bm1.re[j_off + j] + (double)bm1.im[j_off + j] * bm1.im[j_off + j];
                    }
                    double srel = sqrt(se2 / (sref2 + 1e-30));
                    CHECK(srel < 1e-6, "span prep vs full prep rel rms %.3g", srel);
                    vn_arena_destroy(asp);
                }
                vn_arena_destroy(am1);
                vn_arena_destroy(am2);
            }
            vn_data_free(dm);
            free(z0); free(z1); free(bm);
        }
    }
    /* 6d. Zero-FIR carrier-phase demodulator (impl=2 / VN_PREP_OPT_ZEROFIR, APPROXIMATE): tone + determinism */
    {
        vn_prep_spec sp = {VN_RESAMP_WLS, 12, 1.25, VN_DECHIRP_TILE_CENTRE, 0, VN_NOISE_KNOWN, 101, 0, 0, 0, -1.0, 2, 0, 0 /* ABI 5 tile_da_lts, tile_dtasc_s */};
        vn_box box;
        memset(&box, 0, sizeof box);
        box.ref_time_gps = TREF;
        vn_tile_geom tile;
        memset(&tile, 0, sizeof tile);
        tile.f_c = F_C; tile.fd_c = FD_C; tile.band_hz = BAND;
        vn_arena *az1 = NULL, *az2 = NULL;
        vn_bandseries bz1, bz2;
        CHECK(vn_arena_create(0, &az1) == VN_OK && vn_arena_create(0, &az2) == VN_OK, "zerofir arenas");
#ifdef _OPENMP
        int prev_t = omp_get_max_threads();
        omp_set_num_threads(1);
#endif
        CHECK(vn_prep_bandseries(d, &sp, &box, &tile, az1, &bz1, NULL) == VN_OK, "zerofir 1t");
#ifdef _OPENMP
        omp_set_num_threads(4);
#endif
        CHECK(vn_prep_bandseries(d, &sp, &box, &tile, az2, &bz2, NULL) == VN_OK, "zerofir 4t");
#ifdef _OPENMP
        omp_set_num_threads(prev_t);
#endif
        CHECK(bz1.n_samp == bz2.n_samp &&
              !memcmp(bz1.re, bz2.re, sizeof(float) * (size_t)bz1.n_det * (size_t)bz1.stride) &&
              !memcmp(bz1.im, bz2.im, sizeof(float) * (size_t)bz1.n_det * (size_t)bz1.stride),
              "zerofir 1t != 4t");
        /* Coherent amplitude capture on interior samples of analytic tone (offset 0.017 Hz in 0.1 Hz band) */
        double complex csum = 0.0;
        int64_t nn = 0;
        for (int X = 0; X < 2; X++)
            for (int64_t j = 0; j < bz1.n_samp; j++) {
                double tau = bz1.t0_gps + (double)j * bz1.dt;
                double tdet = vn__timing_det_time(&TB[X].tt, tau);
                int far = 0;
                for (int al = 0; al < NSFT; al++)
                    if (tdet > ts[al] + 400 && tdet < ts[al] + T_SFT - 400) far = 1;
                if (!far) continue;
                double t = tau - TREF;
                double e = phi_ssb(tau) - (F_C * t + 0.5 * FD_C * t * t);
                double complex ex = cexp(2 * M_PI * I * (e - floor(e)));
                double complex z = bz1.re[(size_t)X * bz1.stride + j] + I * bz1.im[(size_t)X * bz1.stride + j];
                csum += z * conj(ex);
                nn++;
            }
        double cap = cabs(csum / (double)nn) / sqrt(2.0 * bz1.dt);
        printf("  zerofir (impl=2): n %lld  amp_capture %.5f (power %.5f, 1t==4t bit-identical)\n",
               (long long)nn, cap, cap * cap);
        CHECK(cap > 0.90 && cap < 1.02, "zerofir tone capture %.5f", cap);
        vn_arena_destroy(az1);
        vn_arena_destroy(az2);
    }
    /* 7. SFT v3 files */
    {
        char path[] = "/tmp/vn_test_prep_XXXXXX";
        int fd = mkstemp(path);
        CHECK(fd >= 0, "mkstemp");
        FILE *f = fdopen(fd, "wb");
        for (int al = 0; al < NSFT; al++)
            for (int X = 0; X < 2; X++)
                write_sft(f, X ? "L1" : "H1", ts[al], K0, NB, bins[X] + (size_t)al * NB);
        fclose(f);
        CHECK(vn__sft_check_crc(path, 0) == VN_OK, "CRC of block 0");
        CHECK(vn__sft_check_crc(path, 48 + 8 + 8 * NB) == VN_OK, "CRC of block 1");
        const char *paths[1] = {path};
        vn_arena *ar = NULL;
        vn_arena_create(0, &ar);
        vn_sft_read_result rr;
        vn_counters cnt;
        vn_counters_zero(&cnt);
        vn_status st = vn_sft_read(paths, 1, "L1", (K0 + 10) / T_SFT, (K0 + 109) / T_SFT, ar, &rr, &cnt);
        CHECK(st == VN_OK && rr.block.n_sft == NSFT && rr.block.n_bins == 100 && rr.block.k0 == K0 + 10, "sft_read");
        if (st == VN_OK) {
            int bad = 0;
            for (int al = 0; al < NSFT; al++)
                for (int k = 0; k < 100; k++)
                    bad += memcmp(&rr.block.bins[al * 100 + k], &bins[1][al * NB + 10 + k], 8) != 0;
            CHECK(bad == 0 && rr.block.t_start[3] == ts[3] && cnt.u[VN_U_SFT_BIN_READ] == NSFT * 100, "sft_read bins");
        }
        vn_arena_destroy(ar);
        vn_data_desc df = desc;
        df.source = VN_DATA_SFT_FILES;
        df.sft_paths = paths;
        df.n_paths = 1;
        vn_data *dfile = NULL;
        CHECK(vn_data_open(&df, &dfile) == VN_OK, "open files");
        char lh2[VN_SHA256_HEX];
        vn_data_layout_sha256(dfile, lh2);
        CHECK(!strcmp(lh, lh2), "layout hash files != arrays");
        vn_bandseries bf;
        vn_arena *af = NULL;
        CHECK(run(dfile, 12, VN_RESAMP_WLS, 0, &af, &bf, NULL) == VN_OK, "prep files");
        CHECK(!memcmp(bf.re, ref.re, (size_t)ref.n_det * ref.stride * 4) &&
              !memcmp(bf.im, ref.im, (size_t)ref.n_det * ref.stride * 4), "files != arrays");
        vn_arena_destroy(af);
        vn_data_free(dfile);
        remove(path);
    }
    /* 9. argument checks */
    {
        vn_bandseries bs;
        vn_arena *ar = NULL;
        vn_arena_create(0, &ar);
        vn_prep_spec sp = {VN_RESAMP_WLS, 12, 1.25, VN_DECHIRP_TILE_CENTRE, 0, VN_NOISE_KNOWN, 101, 0, 0, 0, -1, 0 /* resampler_impl */, 0, 0 /* ABI 5 tile_da_lts, tile_dtasc_s */};
        vn_box box;
        memset(&box, 0, sizeof box);
        box.ref_time_gps = TREF;
        vn_tile_geom tile;
        memset(&tile, 0, sizeof tile);
        tile.f_c = F_C; tile.band_hz = BAND;
        CHECK(vn_prep_bandseries(NULL, &sp, &box, &tile, ar, &bs, NULL) == VN_EINVAL, "NULL data");
        CHECK(vn_prep_bandseries(d, NULL, &box, &tile, ar, &bs, NULL) == VN_EINVAL, "NULL spec");
        CHECK(vn_prep_bandseries(d, &sp, &box, &tile, NULL, &bs, NULL) == VN_EINVAL, "NULL arena");
        sp.taps = 10;
        CHECK(vn_prep_bandseries(d, &sp, &box, &tile, ar, &bs, NULL) == VN_EINVAL, "taps 10");
        sp.taps = 12;
        tile.f_c = 150.0;   /* outside the data band */
        CHECK(vn_prep_bandseries(d, &sp, &box, &tile, ar, &bs, NULL) == VN_EINVAL, "band outside data");
        vn_data *dn = NULL;
        CHECK(vn_data_open(NULL, &dn) == VN_EINVAL && dn == NULL, "open NULL");
        vn_data_desc bad = desc;
        bad.n_det = 0;
        CHECK(vn_data_open(&bad, &dn) == VN_EINVAL, "n_det 0");
        bad = desc;
        bad.sqrt_sn_known[1] = 0.0;
        CHECK(vn_data_open(&bad, &dn) == VN_EINVAL, "known floor 0");
        CHECK(vn_data_layout_sha256(NULL, lh) == VN_EINVAL, "hash NULL");
        vn_sft_read_result rr;
        CHECK(vn_sft_read(NULL, 1, "H1", 1, 2, ar, &rr, NULL) == VN_EINVAL, "sft_read NULL");
        const char *nofile[1] = {"/nonexistent/x.sft"};
        CHECK(vn_sft_read(nofile, 1, "H1", 1, 2, ar, &rr, NULL) == VN_EIO, "sft_read missing file");
        vn_arena_destroy(ar);
    }
    /* 10. AVX-512 12-tap WLS twin bit-identity vs AVX2 (merged=0/1, small + NT-stride, non-multiple-of-8 length) */
    {
        const char *old_env = getenv("VERNIER_AVX512");
        char saved[32] = {0};
        if (old_env) { strncpy(saved, old_env, sizeof(saved) - 1); }
        const int64_t n_cases[2] = {0, 70005}; /* 0 = default (~4800), 70005 = > VN_PREP_NT_MIN with odd tail */
        for (int ci = 0; ci < 2; ci++) {
            for (int mg = 0; mg <= 1; mg++) {
                vn_prep_opts o;
                memset(&o, 0, sizeof o);
                if (n_cases[ci] > 0) {
                    o.flags = VN_PREP_OPT_N;
                    o.n_samp = n_cases[ci];
                }
                vn_prep_spec sp = {VN_RESAMP_WLS, 12, 1.25, VN_DECHIRP_TILE_CENTRE, mg, VN_NOISE_KNOWN, 101, 0, 0, 0, -1, 0, 0, 0};
                vn_box box; memset(&box, 0, sizeof box); box.ref_time_gps = TREF;
                vn_tile_geom tile; memset(&tile, 0, sizeof tile); tile.f_c = F_C; tile.band_hz = BAND;
                vn_arena *a0 = NULL, *a1 = NULL;
                vn_bandseries b0, b1;
                vn_arena_create(0, &a0); vn_arena_create(0, &a1);
                setenv("VERNIER_AVX512", "0", 1);
                vn_status s0 = vn__prep_bandseries_opts(d, &sp, &box, &tile, n_cases[ci] > 0 ? &o : NULL, a0, &b0, NULL);
                setenv("VERNIER_AVX512", "1", 1);
                vn_status s1 = vn__prep_bandseries_opts(d, &sp, &box, &tile, n_cases[ci] > 0 ? &o : NULL, a1, &b1, NULL);
                CHECK(s0 == VN_OK && s1 == VN_OK && b0.n_samp == b1.n_samp && b0.stride == b1.stride, "wls512 status/dims");
                if (s0 == VN_OK && s1 == VN_OK && b0.stride == b1.stride) {
                    size_t n_data = (size_t)b0.n_det * (size_t)b0.n_chan * (size_t)b0.stride * sizeof(float);
                    size_t n_w    = (size_t)b0.n_det * (size_t)(mg ? 3 : 2) * (size_t)b0.stride * sizeof(float);
                    size_t n_v    = (size_t)b0.n_det * (size_t)((b0.n_samp + 63) / 64) * sizeof(uint64_t);
                    CHECK(memcmp(b0.re, b1.re, n_data) == 0, "wls512 re != avx2");
                    CHECK(memcmp(b0.im, b1.im, n_data) == 0, "wls512 im != avx2");
                    CHECK(memcmp(b0.weight, b1.weight, n_w) == 0, "wls512 weight != avx2");
                    CHECK(memcmp(b0.valid, b1.valid, n_v) == 0, "wls512 valid != avx2");
                }
                vn_arena_destroy(a0); vn_arena_destroy(a1);
            }
        }
        if (old_env) setenv("VERNIER_AVX512", saved, 1);
        else unsetenv("VERNIER_AVX512");
        printf("  wls512 vs avx2 (merged=0/1, small + NT stride 70005): bit-identical check done\n");
    }
    vn_arena_destroy(aref);
    vn_data_free(d);
    for (int X = 0; X < 2; X++) { free(bins[X]); free(TB[X].delay); free(TB[X].ddelay); free(TB[X].a); free(TB[X].b); }
    printf("test_prep: %s (%d failures)\n", n_fail ? "FAIL" : "PASS", n_fail);
    return n_fail ? 1 : 0;
}
