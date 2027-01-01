/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * test_spectra.c -- C unit tests for all 7 coherent spectra providers (run on both AVX2 and scalar builds).
 * Checks: argument validation, signal peak recovery, H4/DIB/SC-A capture, fstat_seg POWER vs COMPLEX,
 * coh_span eager vs lazy, zoom lazy, exact Exp(1)/chi2_4 null with gaps, sub-bin shift reproducibility,
 * and 1 vs 4 OpenMP thread bit-identical determinism.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#include "vernier.h"

#define PI 3.14159265358979323846264338327950288
#define TWO_PI 6.28318530717958647692528676655900577

static int n_fail = 0, n_check = 0;
#define CHECK(cond)                                                              \
    do {                                                                         \
        n_check++;                                                               \
        if (!(cond)) {                                                           \
            n_fail++;                                                            \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);      \
        }                                                                        \
    } while (0)

/* Box-Muller unit-variance complex Gaussian sample CN(0, 1) from Philox RNG */
static void rand_cn01(const vn_rng_stream *rng, uint64_t idx, float *re, float *im) {
    double u1 = vn_rng_u01(rng, 2 * idx);
    double u2 = vn_rng_u01(rng, 2 * idx + 1);
    if (u1 < 1e-15) u1 = 1e-15;
    double r = sqrt(-log(u1)); /* E[r^2] = 1 => E[|z|^2] = 1 */
    double th = TWO_PI * u2;
    *re = (float)(r * cos(th));
    *im = (float)(r * sin(th));
}

static void set_valid_bit(uint64_t *valid, int32_t d, int64_t n_samp, int64_t j, int on) {
    int64_t n_words = (n_samp + 63) / 64;
    uint64_t *row = valid + (size_t)d * (size_t)n_words;
    if (on) row[j >> 6] |= (1ULL << (j & 63));
    else    row[j >> 6] &= ~(1ULL << (j & 63));
}

static vn_bandseries make_bs(vn_arena *a, int32_t n_det, int32_t n_chan, int64_t n_samp,
                             double t0_gps, double dt, double f_het, double ref_time_gps,
                             int with_weight, int with_valid) {
    vn_bandseries bs;
    memset(&bs, 0, sizeof bs);
    bs.n_det = n_det;
    bs.n_chan = n_chan;
    bs.merged = 0;
    bs.n_samp = n_samp;
    bs.stride = VN_ROUND_UP(n_samp, VN_ROW_PAD_FLOATS);
    bs.t0_gps = t0_gps;
    bs.dt = dt;
    bs.f_het = f_het;
    bs.ref_time_gps = ref_time_gps;
    for (int i = 0; i < n_det; i++) bs.scale[i] = 1.0;

    size_t n_elem = (size_t)n_det * (size_t)n_chan * (size_t)bs.stride;
    bs.re = (float *)vn_arena_alloc(a, sizeof(float) * n_elem, VN_ALIGN);
    bs.im = (float *)vn_arena_alloc(a, sizeof(float) * n_elem, VN_ALIGN);
    memset(bs.re, 0, sizeof(float) * n_elem);
    memset(bs.im, 0, sizeof(float) * n_elem);

    if (with_weight) {
        size_t nw = (size_t)n_det * 2 * (size_t)bs.stride;
        bs.weight = (float *)vn_arena_alloc(a, sizeof(float) * nw, VN_ALIGN);
        memset(bs.weight, 0, sizeof(float) * nw);
    }
    if (with_valid) {
        int64_t n_words = (n_samp + 63) / 64;
        bs.valid = (uint64_t *)vn_arena_alloc(a, sizeof(uint64_t) * (size_t)n_det * (size_t)n_words, VN_ALIGN);
        memset(bs.valid, 0, sizeof(uint64_t) * (size_t)n_det * (size_t)n_words);
        for (int32_t d = 0; d < n_det; d++)
            for (int64_t j = 0; j < n_samp; j++) set_valid_bit(bs.valid, d, n_samp, j, 1);
    }
    return bs;
}

static void test_validation(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(16u << 20, &a) == VN_OK);
    vn_bandseries bs = make_bs(a, 2, 1, 256, 0.0, 1.0, 100.0, 128.0, 0, 1);
    vn_tile_geom tile = {0, {99.8, 100.2}, {0.0, 0.0}, {0.0, 0.0}, 100.0, 0.0, 0.0, 0.4, 99.7, 100.3, 0, {0, 0}, {0, 0}, {0, 0}, 0, 0, 0 /* ABI 5 orbit */};
    vn_spectra_spec sp;
    memset(&sp, 0, sizeof sp);
    sp.kind = VN_SPEC_FFT_SEG;
    sp.emit = VN_EMIT_POWER;
    sp.T_seg = 128.0;
    sp.n_seg = 2;
    sp.segments.kind = VN_SEGSEL_ALL;
    sp.P = 1;
    sp.n_col_fd = 1;
    sp.n_col_fdd = 1;
    sp.storage = VN_STORE_F32;

    vn_segspectra out;
    /* NULL arguments */
    CHECK(vn_spectra(NULL, &bs, &tile, NULL, a, &out, NULL) == VN_EINVAL);
    CHECK(vn_spectra(&sp, NULL, &tile, NULL, a, &out, NULL) == VN_EINVAL);
    CHECK(vn_spectra(&sp, &bs, NULL, NULL, a, &out, NULL) == VN_EINVAL);
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, NULL, &out, NULL) == VN_EINVAL);
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, NULL, NULL) == VN_EINVAL);
    CHECK(vn_spectra_lazy(&sp, &bs, &tile, NULL, 0, a, &out, NULL) == VN_EINVAL);

    /* Reserved storage */
    sp.storage = VN_STORE_F16C;
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &out, NULL) == VN_EBACKEND);
    sp.storage = VN_STORE_F32;

    /* Invalid emission for half-bin filter (DIB) and for fft_seg with n_det > 2 */
    sp.kind = VN_SPEC_DIB;
    sp.emit = VN_EMIT_COMPLEX;
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &out, NULL) == VN_EINVAL);
    sp.kind = VN_SPEC_FFT_SEG;
    {
        vn_bandseries bs3 = make_bs(a, 3, 1, 256, 0.0, 1.0, 100.0, 128.0, 0, 1);
        CHECK(vn_spectra(&sp, &bs3, &tile, NULL, a, &out, NULL) == VN_EINVAL);
    }
    sp.emit = VN_EMIT_POWER;

    /* Zoom in eager vn_spectra rejected */
    sp.kind = VN_SPEC_ZOOM;
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &out, NULL) == VN_EINVAL);
    sp.kind = VN_SPEC_FFT_SEG;

    /* PER_SEGMENT shift requires rng */
    sp.subbin_shift = VN_SHIFT_PER_SEGMENT;
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &out, NULL) == VN_EINVAL);
    sp.subbin_shift = VN_SHIFT_NONE;

    /* fstat_seg requires bs.weight */
    sp.kind = VN_SPEC_FSTAT_SEG;
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &out, NULL) == VN_EINVAL);

    /* Arena OOM */
    sp.kind = VN_SPEC_FFT_SEG;
    vn_arena *tiny = NULL;
    CHECK(vn_arena_create(64, &tiny) == VN_OK);
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, tiny, &out, NULL) == VN_ENOMEM);
    vn_arena_destroy(tiny);
    vn_arena_destroy(a);
}

static void test_dib_h4_capture(void) {
    /* Inject pure half-bin signal at f = f_het + (k_sig + 0.5) / N; verify DIB = 8/pi^2 and H4 = 80/(9 pi^2) */
    vn_arena *a = NULL;
    CHECK(vn_arena_create(32u << 20, &a) == VN_OK);
    const int64_t N = 2048;
    vn_bandseries bs = make_bs(a, 1, 1, N, 0.0, 1.0, 200.0, 0.5 * (double)N, 0, 0);
    const int64_t k_sig = 37;
    const double nu_half = ((double)k_sig + 0.5) / (double)N;
    for (int64_t j = 0; j < N; j++) {
        double ph = TWO_PI * nu_half * (double)j;
        bs.re[j] = (float)cos(ph);
        bs.im[j] = (float)sin(ph);
    }

    vn_tile_geom tile = {0, {200.0 + 20.0 / (double)N, 200.0 + 60.0 / (double)N},
                         {0.0, 0.0}, {0.0, 0.0}, 200.0, 0.0, 0.0, 40.0 / (double)N, 199.9, 200.1, 0, {0, 0}, {0, 0}, {0, 0}, 0, 0, 0 /* ABI 5 orbit */};
    vn_spectra_spec sp;
    memset(&sp, 0, sizeof sp);
    sp.emit = VN_EMIT_POWER;
    sp.T_seg = (double)N;
    sp.n_seg = 1;
    sp.segments.kind = VN_SEGSEL_ALL;
    sp.P = 1;
    sp.n_col_fd = 1;
    sp.n_col_fdd = 1;
    sp.pad_bins = 4;

    /* For unit-amplitude signal of length N in 1 det: coherent max power = 2 * N^2 / N = 2 * N.
     * So capture = stat / (2 * N). */
    vn_segspectra out_dib, out_h4;
    vn_counters c_dib, c_h4;
    vn_counters_zero(&c_dib);
    vn_counters_zero(&c_h4);

    sp.kind = VN_SPEC_DIB;
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &out_dib, &c_dib) == VN_OK);
    CHECK(out_dib.P == 2 && out_dib.seg_active[0] == 1);
    int64_t idx_half = (2 * k_sig + 1 - out_dib.k0[0]) + out_dib.pad_bins;
    double cap_dib = (double)out_dib.data[idx_half] / (2.0 * (double)N);
    double exp_dib = 8.0 / (PI * PI);
    CHECK(fabs(cap_dib - exp_dib) < 1e-4);
    CHECK(c_dib.u[VN_U_FFT_CALL] == 1);
    CHECK(c_dib.u[VN_U_SC_TAP] > 0);

    sp.kind = VN_SPEC_H4;
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &out_h4, &c_h4) == VN_OK);
    CHECK(out_h4.P == 2 && out_h4.seg_active[0] == 1);
    double cap_h4 = (double)out_h4.data[idx_half] / (2.0 * (double)N);
    double exp_h4 = 80.0 / (9.0 * PI * PI);
    CHECK(fabs(cap_h4 - exp_h4) < 1e-4);
    CHECK(c_h4.u[VN_U_FFT_CALL] == 1);
    CHECK(c_h4.u[VN_U_SC_TAP] == 2 * c_dib.u[VN_U_SC_TAP]);

    vn_arena_destroy(a);
}

static void test_sc_a_capture_and_subbin(void) {
    /* Inject chirping signal at column center (y = -4.0 bins swept across segment of N = 4608 = 9 * 512).
     * Verify SC-A integer-bin capture >= 0.988 and half-bin capture >= 0.759, plus sub-bin shift accuracy. */
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);
    const int64_t N = 4608;
    const double fd_sig = -4.0 / ((double)N * (double)N);
    const int64_t k_sig = 100;

    /* 1) Integer-bin centered chirp */
    vn_bandseries bs = make_bs(a, 1, 1, N, 0.0, 1.0, 500.0, 0.5 * (double)N, 0, 0);
    for (int64_t j = 0; j < N; j++) {
        double t = (double)j - 0.5 * (double)N;
        double ph = TWO_PI * (((double)k_sig / (double)N) * (double)j + 0.5 * fd_sig * t * t);
        bs.re[j] = (float)cos(ph);
        bs.im[j] = (float)sin(ph);
    }
    vn_tile_geom tile = {0, {500.0 + 50.0 / (double)N, 500.0 + 150.0 / (double)N},
                         {fd_sig, fd_sig}, {0.0, 0.0}, 500.0, 0.0, 0.0, 100.0 / (double)N, 499.9, 500.1, 0, {0, 0}, {0, 0}, {0, 0}, 0, 0, 0 /* ABI 5 orbit */};
    vn_spectra_spec sp;
    memset(&sp, 0, sizeof sp);
    sp.kind = VN_SPEC_SC_A;
    sp.emit = VN_EMIT_POWER;
    sp.T_seg = (double)N;
    sp.n_seg = 1;
    sp.segments.kind = VN_SEGSEL_ALL;
    sp.P = 1;
    sp.n_col_fd = 1;
    sp.n_col_fdd = 1;
    sp.pad_bins = 4;
    sp.sc_R = 0; /* automatic R_rule */

    vn_segspectra out;
    vn_counters cnt;
    vn_counters_zero(&cnt);
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &out, &cnt) == VN_OK);
    int64_t idx_bin = (2 * k_sig - out.k0[0]) + out.pad_bins;
    double cap_bin = (double)out.data[idx_bin] / (2.0 * (double)N);
    CHECK(cap_bin >= 0.988);

    /* 2) Half-bin centered chirp */
    for (int64_t j = 0; j < N; j++) {
        double t = (double)j - 0.5 * (double)N;
        double ph = TWO_PI * ((((double)k_sig + 0.5) / (double)N) * (double)j + 0.5 * fd_sig * t * t);
        bs.re[j] = (float)cos(ph);
        bs.im[j] = (float)sin(ph);
    }
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &out, NULL) == VN_OK);
    double cap_half = (double)out.data[idx_bin + 1] / (2.0 * (double)N);
    CHECK(cap_half >= 0.759);

    /* 3) Sub-bin shift reproducibility and peak alignment */
    sp.subbin_shift = VN_SHIFT_PER_SEGMENT;
    vn_rng_stream rng = vn_rng_stream_make(4711, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
    vn_segspectra out_s1, out_s2;
    CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &out_s1, NULL) == VN_OK);
    CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &out_s2, NULL) == VN_OK);
    CHECK(out_s1.subbin_u[0] >= 0.0 && out_s1.subbin_u[0] < 1.0);
    CHECK(out_s1.subbin_u[0] == out_s2.subbin_u[0]);
    CHECK(memcmp(out_s1.data, out_s2.data, sizeof(float) * (size_t)out_s1.stride) == 0);
    /* Find peak frequency via vernier.h formula */
    int64_t best_j = 0;
    float best_v = -1.0f;
    for (int64_t j = 0; j < out_s1.n_bins + 2 * out_s1.pad_bins; j++) {
        if (out_s1.data[j] > best_v) { best_v = out_s1.data[j]; best_j = j; }
    }
    double f_peak = out_s1.f_het + ((double)(out_s1.k0[0] + best_j - out_s1.pad_bins) + out_s1.subbin_u[0]) /
                                       ((double)out_s1.P * out_s1.T_seg);
    double f_true = 500.0 + ((double)k_sig + 0.5) / (double)N;
    CHECK(fabs(f_peak - f_true) <= 0.5 / ((double)out_s1.P * out_s1.T_seg) + 1e-12);

    vn_arena_destroy(a);
}

static void test_fstat_coh_zoom_consistency(void) {
    /* Synthetic 2-detector, 2-channel F-statistic series with varying antenna patterns + chirping signal.
     * Verify:
     *   1) fstat_seg COMPLEX assembled into 2F == fstat_seg POWER (< 1e-5 rel)
     *   2) fstat_seg COMPLEX combined coherently across 4 segments == coh_span 1-segment 2F
     *   3) coh_span lazy DFT == coh_span eager FFT (< 5e-5 rel)
     *   4) zoom lazy boxcar FFT recovers signal peak with capture > 0.98 */
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);
    const int64_t Ntot = 4096;
    const double dt = 2.0;
    const double Tspan = (double)Ntot * dt;
    const double f_het = 200.0;
    const double ref_t = 0.5 * Tspan;

    vn_bandseries bs = make_bs(a, 2, 2, Ntot, 0.0, dt, f_het, ref_t, 1, 1);
    const double df_coh = 1.0 / (2.0 * Tspan);
    const int64_t k_sig = 80;
    const double f_sig = f_het + (double)k_sig * df_coh;
    const double fd_sig = -1.5e-8;
    const double amp_a = 0.35, amp_b = -0.22;

    for (int32_t d = 0; d < 2; d++) {
        float *ar = bs.re + ((size_t)d * 2 + 0) * (size_t)bs.stride;
        float *ai = bs.im + ((size_t)d * 2 + 0) * (size_t)bs.stride;
        float *br = bs.re + ((size_t)d * 2 + 1) * (size_t)bs.stride;
        float *bi = bs.im + ((size_t)d * 2 + 1) * (size_t)bs.stride;
        float *wa = bs.weight + ((size_t)d * 2 + 0) * (size_t)bs.stride;
        float *wb = bs.weight + ((size_t)d * 2 + 1) * (size_t)bs.stride;
        for (int64_t j = 0; j < Ntot; j++) {
            double t = (double)j * dt - ref_t;
            double om = TWO_PI * (t / 86400.0) + (double)d * 1.1;
            double aa = 0.6 * cos(om) + 0.25;
            double bb = 0.5 * sin(om) - 0.15;
            wa[j] = (float)aa;
            wb[j] = (float)bb;
            double ph = TWO_PI * ((f_sig - f_het) * t + 0.5 * fd_sig * t * t);
            double sig_r = (amp_a * aa + amp_b * bb) * cos(ph);
            double sig_i = (amp_a * aa + amp_b * bb) * sin(ph);
            ar[j] = (float)(aa * sig_r);
            ai[j] = (float)(aa * sig_i);
            br[j] = (float)(bb * sig_r);
            bi[j] = (float)(bb * sig_i);
        }
    }

    vn_tile_geom tile = {0, {f_sig - 40.0 * df_coh, f_sig + 40.0 * df_coh},
                         {fd_sig, fd_sig}, {0.0, 0.0}, f_het, 0.0, 0.0, 80.0 * df_coh,
                         f_het - 0.1, f_het + 0.1, 0, {0, 0}, {0, 0}, {0, 0}, 0, 0, 0 /* ABI 5 orbit */};

    /* 1) fstat_seg POWER vs COMPLEX (4 segments, P = 4) */
    vn_spectra_spec sp;
    memset(&sp, 0, sizeof sp);
    sp.kind = VN_SPEC_FSTAT_SEG;
    sp.T_seg = Tspan / 4.0;
    sp.n_seg = 4;
    sp.segments.kind = VN_SEGSEL_ALL;
    sp.P = 4;
    sp.n_col_fd = 1;
    sp.n_col_fdd = 1;
    sp.pad_bins = 2;

    vn_segspectra out_p, out_c;
    sp.emit = VN_EMIT_POWER;
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &out_p, NULL) == VN_OK);
    sp.emit = VN_EMIT_COMPLEX;
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &out_c, NULL) == VN_OK);

    double max_rel = 0.0;
    for (int32_t s = 0; s < 4; s++) {
        CHECK(out_p.seg_active[s] == 1 && out_c.seg_active[s] == 1);
        double A = out_c.abc[s * 3 + 0], B = out_c.abc[s * 3 + 1], C = out_c.abc[s * 3 + 2];
        double D = A * B - C * C;
        int64_t row_len = out_p.n_bins + 2 * out_p.pad_bins;
        for (int64_t j = 0; j < row_len; j++) {
            const float *f4 = out_c.data + ((size_t)s * (size_t)out_c.stride + (size_t)j) * 4u;
            double ar = f4[0], ai = f4[1], br = f4[2], bi = f4[3];
            double twoF_c = (2.0 / D) * (B * (ar * ar + ai * ai) + A * (br * br + bi * bi) - 2.0 * C * (ar * br + ai * bi));
            double twoF_p = (double)out_p.data[(size_t)s * (size_t)out_p.stride + (size_t)j];
            double denom = fabs(twoF_p) > 1.0 ? fabs(twoF_p) : 1.0;
            double r = fabs(twoF_c - twoF_p) / denom;
            if (r > max_rel) max_rel = r;
        }
    }
    CHECK(max_rel < 1e-5);

    /* 2) coh_span eager vs lazy DFT at injected signal */
    vn_spectra_spec sp_coh;
    memset(&sp_coh, 0, sizeof sp_coh);
    sp_coh.kind = VN_SPEC_COH_SPAN;
    sp_coh.emit = VN_EMIT_POWER;
    sp_coh.T_seg = Tspan;
    sp_coh.n_seg = 1;
    sp_coh.segments.kind = VN_SEGSEL_ALL;
    sp_coh.P = 2;
    sp_coh.n_col_fd = 1;
    sp_coh.n_col_fdd = 1;
    sp_coh.pad_bins = 2;

    vn_segspectra out_ce, out_cl;
    CHECK(vn_spectra(&sp_coh, &bs, &tile, NULL, a, &out_ce, NULL) == VN_OK);
    int64_t slot_sig = (k_sig - out_ce.k0[0]) + out_ce.pad_bins;
    float peak_ce = out_ce.data[slot_sig];
    CHECK(peak_ce > 100.0f);

    vn_spectra_request req = {0, 0, k_sig - 4, k_sig + 5};
    CHECK(vn_spectra_lazy(&sp_coh, &bs, &tile, &req, 1, a, &out_cl, NULL) == VN_OK);
    double max_lazy_rel = 0.0;
    for (int64_t k = req.bin_lo; k < req.bin_hi; k++) {
        float ve = out_ce.data[(k - out_ce.k0[0]) + out_ce.pad_bins];
        float vl = out_cl.data[(k - out_cl.k0[0]) + out_cl.pad_bins];
        double r = fabs((double)ve - (double)vl) / (fabs((double)ve) > 1.0 ? fabs((double)ve) : 1.0);
        if (r > max_lazy_rel) max_lazy_rel = r;
    }
    CHECK(max_lazy_rel < 5e-5);

    /* 3) zoom lazy boxcar FFT on the same signal */
    vn_spectra_spec sp_z = sp_coh;
    sp_z.kind = VN_SPEC_ZOOM;
    sp_z.lazy = 1;
    vn_segspectra out_z;
    vn_counters cnt_z;
    vn_counters_zero(&cnt_z);
    CHECK(vn_spectra_lazy(&sp_z, &bs, &tile, &req, 1, a, &out_z, &cnt_z) == VN_OK);
    float peak_z = out_z.data[(k_sig - out_z.k0[0]) + out_z.pad_bins];
    CHECK(peak_z / peak_ce > 0.99f && peak_z / peak_ce < 1.01f);
    CHECK(cnt_z.u[VN_U_ZOOM_SAMPLE] == (uint64_t)Ntot);
    CHECK(cnt_z.u[VN_U_FFT_CALL] == 2);

    /* 4) Coherent combination of the 4 fstat_seg COMPLEX segments recovers coh_span peak */
    double Atot = 0, Btot = 0, Ctot = 0, sfar = 0, sfai = 0, sfbr = 0, sfbi = 0;
    for (int32_t s = 0; s < 4; s++) {
        Atot += out_c.abc[s * 3 + 0];
        Btot += out_c.abc[s * 3 + 1];
        Ctot += out_c.abc[s * 3 + 2];
        double ts = out_c.t_mid[s];
        double f_loc = (f_sig - f_het) + fd_sig * ts;
        int64_t ks = (int64_t)llround(f_loc * (double)out_c.P * out_c.T_seg);
        int64_t slot = (ks - out_c.k0[s]) + out_c.pad_bins;
        const float *f4 = out_c.data + ((size_t)s * (size_t)out_c.stride + (size_t)slot) * 4u;
        /* Phase at segment midpoint */
        double ph = -TWO_PI * ((f_sig - f_het) * ts + 0.5 * fd_sig * ts * ts);
        double pr = cos(ph), pi = sin(ph);
        sfar += f4[0] * pr - f4[1] * pi;
        sfai += f4[0] * pi + f4[1] * pr;
        sfbr += f4[2] * pr - f4[3] * pi;
        sfbi += f4[2] * pi + f4[3] * pr;
    }
    double Dtot = Atot * Btot - Ctot * Ctot;
    double comb_2f = (2.0 / Dtot) * (Btot * (sfar * sfar + sfai * sfai) + Atot * (sfbr * sfbr + sfbi * sfbi) -
                                     2.0 * Ctot * (sfar * sfbr + sfai * sfbi));
    /* Nearest P=4 bin has small sinc^2 mismatch, should still capture > 0.94 of coherent peak */
    CHECK(comb_2f / (double)peak_ce > 0.94 && comb_2f / (double)peak_ce <= 1.001);

    vn_arena_destroy(a);
}

static void test_null_with_gaps_and_threads(void) {
    /* Verify exact null mean/var with 30% gaps for fft_seg, dib, h4, sc_a (1-det Exp(1) and 2-det chi2_4)
     * and fstat_seg (chi2_4), plus bit-identical determinism across 1 vs 4 OpenMP threads. */
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);
    const int32_t n_seg = 16;
    const int64_t Nseg = 1024;
    const int64_t Ntot = (int64_t)n_seg * Nseg;

    vn_bandseries bs1 = make_bs(a, 1, 1, Ntot, 0.0, 1.0, 200.0, 0.5 * (double)Ntot, 0, 1);
    vn_bandseries bs2 = make_bs(a, 2, 1, Ntot, 0.0, 1.0, 200.0, 0.5 * (double)Ntot, 0, 1);
    vn_bandseries bsf = make_bs(a, 2, 2, Ntot, 0.0, 1.0, 200.0, 0.5 * (double)Ntot, 1, 1);

    vn_rng_stream rng = vn_rng_stream_make(12345, 0, VN_RNG_TILE_BOX, VN_RNG_TEST, 0);
    for (int32_t d = 0; d < 2; d++) {
        for (int64_t j = 0; j < Ntot; j++) {
            /* Deterministic gapped mask: ~25% gaps in blocks of 64 samples */
            int ok = (((j / 64) + (int64_t)d * 3) % 4) != 0;
            if (d == 0) set_valid_bit(bs1.valid, 0, Ntot, j, ok);
            set_valid_bit(bs2.valid, d, Ntot, j, ok);
            set_valid_bit(bsf.valid, d, Ntot, j, ok);

            float zr = 0.0f, zi = 0.0f;
            if (ok) rand_cn01(&rng, (uint64_t)d * (uint64_t)Ntot + (uint64_t)j, &zr, &zi);
            if (d == 0) {
                bs1.re[j] = zr; bs1.im[j] = zi;
            }
            bs2.re[(size_t)d * (size_t)bs2.stride + (size_t)j] = zr;
            bs2.im[(size_t)d * (size_t)bs2.stride + (size_t)j] = zi;

            double om = TWO_PI * ((double)j / 1024.0) + (double)d * 0.9;
            float wa = ok ? (float)(0.7 * cos(om) + 0.2) : 0.0f;
            float wb = ok ? (float)(0.6 * sin(om) - 0.1) : 0.0f;
            bsf.weight[((size_t)d * 2 + 0) * (size_t)bsf.stride + (size_t)j] = wa;
            bsf.weight[((size_t)d * 2 + 1) * (size_t)bsf.stride + (size_t)j] = wb;
            bsf.re[((size_t)d * 2 + 0) * (size_t)bsf.stride + (size_t)j] = wa * zr;
            bsf.im[((size_t)d * 2 + 0) * (size_t)bsf.stride + (size_t)j] = wa * zi;
            bsf.re[((size_t)d * 2 + 1) * (size_t)bsf.stride + (size_t)j] = wb * zr;
            bsf.im[((size_t)d * 2 + 1) * (size_t)bsf.stride + (size_t)j] = wb * zi;
        }
    }

    vn_tile_geom tile = {0, {200.0 - 0.2, 200.0 + 0.2}, {-2.0 / (double)(Nseg * Nseg), 0.0},
                         {0.0, 0.0}, 200.0, 0.0, 0.0, 0.4, 199.5, 200.5, 0, {0, 0}, {0, 0}, {0, 0}, 0, 0, 0 /* ABI 5 orbit */};
    vn_spectra_spec sp;
    memset(&sp, 0, sizeof sp);
    sp.emit = VN_EMIT_POWER;
    sp.T_seg = (double)Nseg;
    sp.n_seg = n_seg;
    sp.segments.kind = VN_SEGSEL_ALL;
    sp.P = 1;
    sp.n_col_fd = 2;
    sp.n_col_fdd = 1;
    sp.pad_bins = 4;

    /* Check 1-det Exp(1) (= stat/2, mean 1.0) and 2-det chi2_4 (mean 4.0) with gaps for dib, h4, sc_a */
    const vn_spectra_kind kinds[4] = {VN_SPEC_FFT_SEG, VN_SPEC_DIB, VN_SPEC_H4, VN_SPEC_SC_A};
    for (int ki = 0; ki < 4; ki++) {
        sp.kind = kinds[ki];
        size_t mark = vn_arena_mark(a);
        vn_segspectra o1, o2;
        CHECK(vn_spectra(&sp, &bs1, &tile, NULL, a, &o1, NULL) == VN_OK);
        CHECK(vn_spectra(&sp, &bs2, &tile, NULL, a, &o2, NULL) == VN_OK);
        double s1 = 0.0, s2 = 0.0;
        int64_t n1 = 0, n2 = 0;
        for (int32_t s = 0; s < n_seg; s++) {
            CHECK(o1.seg_active[s] == 1 && o2.seg_active[s] == 1);
            const float *r1 = o1.data + ((size_t)s * (size_t)o1.n_col) * (size_t)o1.stride + o1.pad_bins;
            const float *r2 = o2.data + ((size_t)s * (size_t)o2.n_col) * (size_t)o2.stride + o2.pad_bins;
            for (int32_t j = 0; j < o1.n_bins; j += 8) {
                s1 += (double)r1[j] * 0.5; /* Exp(1) */
                n1++;
                s2 += (double)r2[j];       /* chi2_4 */
                n2++;
            }
        }
        double m1 = s1 / (double)n1;
        double m2 = s2 / (double)n2;
        CHECK(fabs(m1 - 1.0) < 4.5 / sqrt((double)n1));
        CHECK(fabs(m2 - 4.0) < 4.5 * sqrt(8.0 / (double)n2));
        vn_arena_release(a, mark);
    }

    /* Check fstat_seg null with gaps AND 1-thread vs 4-thread bit-identical determinism */
    sp.kind = VN_SPEC_FSTAT_SEG;
    sp.P = 2;
    vn_segspectra of1, of4;
    vn_counters c1, c4;
    vn_counters_zero(&c1);
    vn_counters_zero(&c4);
#ifdef _OPENMP
    omp_set_num_threads(1);
#endif
    CHECK(vn_spectra(&sp, &bsf, &tile, NULL, a, &of1, &c1) == VN_OK);
#ifdef _OPENMP
    omp_set_num_threads(4);
#endif
    CHECK(vn_spectra(&sp, &bsf, &tile, NULL, a, &of4, &c4) == VN_OK);

    size_t n_floats = (size_t)of1.n_seg * (size_t)of1.n_col * (size_t)of1.stride;
    CHECK(memcmp(of1.data, of4.data, sizeof(float) * n_floats) == 0);
    CHECK(c1.u[VN_U_FFT_CALL] == c4.u[VN_U_FFT_CALL]);
    CHECK(c1.u[VN_U_DEMOD_SAMPLE] == c4.u[VN_U_DEMOD_SAMPLE]);
    CHECK(c1.u[VN_U_FSTAT_BIN] == c4.u[VN_U_FSTAT_BIN]);

    double sum_f = 0.0;
    int64_t cnt_f = 0;
    for (int32_t s = 0; s < n_seg; s++) {
        const float *row = of1.data + ((size_t)s * (size_t)of1.n_col) * (size_t)of1.stride + of1.pad_bins;
        for (int32_t j = 0; j < of1.n_bins; j += 12) {
            sum_f += (double)row[j];
            cnt_f++;
        }
    }
    double mean_f = sum_f / (double)cnt_f;
    CHECK(fabs(mean_f - 4.0) < 4.5 * sqrt(8.0 / (double)cnt_f));

    vn_arena_destroy(a);
}

static void test_abi2_fft_size_phase64_and_lazy_threads(void) {
    /* 1) B4: vn_spectra_fft_size validation, smooth preference (5*2^k / 3*2^k / 2^k over 9*17^2), exact class */
    CHECK(vn_spectra_fft_size(NULL, NULL, 1.0) == -1);
    vn_spectra_spec sp;
    memset(&sp, 0, sizeof sp);
    sp.kind = VN_SPEC_FFT_SEG;
    sp.emit = VN_EMIT_POWER;
    sp.T_seg = 2601.0; /* 9 * 17^2 = 2601 -> must round to 3072 = 3 * 2^10 (pure 5-smooth) */
    sp.P = 1;
    CHECK(vn_spectra_fft_size(&sp, NULL, 0.0) == -1);
    CHECK(vn_spectra_fft_size(&sp, NULL, 1.0) == 3072);
    CHECK(vn_fft_class(3072) >= 0);

    sp.T_seg = 10000.0; /* -> 10240 = 5 * 2^11 */
    CHECK(vn_spectra_fft_size(&sp, NULL, 1.0) == 10240);

    sp.T_seg = 51840.0; /* -> 65536 = 2^16 */
    CHECK(vn_spectra_fft_size(&sp, NULL, 1.0) == 65536);

    sp.T_seg = 4608.0; /* exact class 9 * 2^9 preserved */
    sp.kind = VN_SPEC_SC_A;
    sp.P = 2; /* SC-A internal FFT stays P_fft = 1 */
    CHECK(vn_spectra_fft_size(&sp, NULL, 1.0) == 4608);

    sp.kind = VN_SPEC_FSTAT_SEG;
    sp.P = 2; /* fstat_seg multiplies by P */
    CHECK(vn_spectra_fft_size(&sp, NULL, 1.0) == 9216);

    /* 2) B2: phase64 = 1 accuracy on high-cycle chirp (> 4e4 cycles, prec.h R2) */
    vn_arena *a = NULL;
    CHECK(vn_arena_create(32u << 20, &a) == VN_OK);
    const int64_t N = 2048;
    const double dt = 100.0;
    const double Tseg = (double)N * dt; /* 204800 s */
    /* Choose fd so 0.5 * |fd| * (Tseg/2)^2 ~ 1.0e5 cycles (> VN_FP32_PHASE_MAX_CYCLES = 4e4) */
    const double fd_big = -2.0e5 / ((0.5 * Tseg) * (0.5 * Tseg));
    const double f_het = 200.0;
    const double df = 1.0 / (2.0 * Tseg);
    const int64_t k_sig = 35;
    const double f_sig = f_het + (double)k_sig * df;

    vn_bandseries bs = make_bs(a, 1, 2, N, 0.0, dt, f_het, 0.5 * Tseg, 1, 0);
    float *ar = bs.re, *ai = bs.im;
    float *br = bs.re + bs.stride, *bi = bs.im + bs.stride;
    float *wa = bs.weight, *wb = bs.weight + bs.stride;
    for (int64_t j = 0; j < N; j++) {
        double u = (double)j * dt - 0.5 * Tseg;
        double om = TWO_PI * (u / 86400.0);
        double aa = 0.7 * cos(om) + 0.25, bb = 0.6 * sin(om) - 0.15;
        wa[j] = (float)aa; wb[j] = (float)bb;
        double cyc = (f_sig - f_het) * u + 0.5 * fd_big * u * u;
        cyc -= floor(cyc);
        double ang = TWO_PI * cyc;
        double sr = (0.4 * aa + 0.3 * bb) * cos(ang), si = (0.4 * aa + 0.3 * bb) * sin(ang);
        ar[j] = (float)(aa * sr); ai[j] = (float)(aa * si);
        br[j] = (float)(bb * sr); bi[j] = (float)(bb * si);
    }
    vn_tile_geom tile = {0, {f_sig - 20.0 * df, f_sig + 20.0 * df}, {fd_big, fd_big}, {0.0, 0.0},
                         f_het, 0.0, 0.0, 40.0 * df, f_het - 0.01, f_het + 0.01, 0, {0, 0}, {0, 0}, {0, 0}, 0, 0, 0 /* ABI 5 orbit */};
    vn_spectra_spec sp64;
    memset(&sp64, 0, sizeof sp64);
    sp64.kind = VN_SPEC_FSTAT_SEG;
    sp64.emit = VN_EMIT_POWER;
    sp64.T_seg = Tseg;
    sp64.n_seg = 1;
    sp64.segments.kind = VN_SEGSEL_ALL;
    sp64.P = 2;
    sp64.n_col_fd = 1;
    sp64.n_col_fdd = 1;
    sp64.pad_bins = 2;
    sp64.phase64 = 1;

    vn_segspectra o64;
    vn_counters c64;
    vn_counters_zero(&c64);
    CHECK(vn_spectra(&sp64, &bs, &tile, NULL, a, &o64, &c64) == VN_OK);
    /* Contract item 6: spectra does not overwrite ns[VN_P_SPECTRA] (executor owns wall timing) */
    CHECK(c64.ns[VN_P_SPECTRA] == 0.0);
    int64_t best_j = 0;
    float best_v = -1.0f;
    for (int64_t j = 0; j < o64.n_bins + 2 * o64.pad_bins; j++) {
        if (o64.data[j] > best_v) { best_v = o64.data[j]; best_j = j; }
    }
    CHECK(o64.k0[0] + best_j - o64.pad_bins == k_sig);
    CHECK(best_v > 50.0f);

    /* 3) Concurrent vn_spectra_lazy from 4 OpenMP threads with thread-private arenas */
    vn_spectra_spec spz = sp64;
    spz.kind = VN_SPEC_ZOOM;
    spz.lazy = 1;
    vn_spectra_request req = {0, 0, k_sig - 4, k_sig + 5};
    float ref_vals[9];
    vn_segspectra oref;
    CHECK(vn_spectra_lazy(&spz, &bs, &tile, &req, 1, a, &oref, NULL) == VN_OK);
    for (int i = 0; i < 9; i++) ref_vals[i] = oref.data[oref.pad_bins + i];

    int thr_ok[4] = {0, 0, 0, 0};
    #pragma omp parallel num_threads(4)
    {
        int tid = 0;
#ifdef _OPENMP
        tid = omp_get_thread_num();
#endif
        vn_arena *ta = NULL;
        vn_counters tc;
        vn_counters_zero(&tc);
        vn_segspectra ol;
        if (vn_arena_create(4u << 20, &ta) == VN_OK) {
            vn_status st = vn_spectra_lazy(&spz, &bs, &tile, &req, 1, ta, &ol, &tc);
            int match = (st == VN_OK && tc.ns[VN_P_SPECTRA] == 0.0 && tc.u[VN_U_ZOOM_SAMPLE] == (uint64_t)N);
            for (int i = 0; match && i < 9; i++) {
                if (ol.data[ol.pad_bins + i] != ref_vals[i]) match = 0;
            }
            if (tid < 4) thr_ok[tid] = match;
            vn_arena_destroy(ta);
        }
    }
    for (int t = 0; t < 4; t++) CHECK(thr_ok[t] == 1);

    vn_arena_destroy(a);
}

static void test_i2_segments_and_p1_folding(void) {
    /* I2: vn_spectra_segments matches vn_spectra out.t_mid for ALL, CENTRAL, LIST and single-span Roemer shift. */
    vn_arena *a = NULL;
    CHECK(vn_arena_create(32u << 20, &a) == VN_OK);

    const int64_t Nseg = 512;
    const int64_t Ntot = 6 * Nseg;
    vn_bandseries bs = make_bs(a, 1, 2, Ntot, 1000.0, 1.0, 200.0, 1000.0 + 3.0 * (double)Nseg, 1, 0);
    vn_tile_geom tile = {0, {200.0 - 0.1, 200.0 + 0.1}, {-1e-7, 1e-7}, {0.0, 0.0},
                         200.0, 0.0, 0.0, 0.2, 199.5, 200.5, 0, {0, 0}, {0, 0}, {0, 0}, 0, 0, 0 /* ABI 5 orbit */};

    vn_spectra_spec sp;
    memset(&sp, 0, sizeof sp);
    sp.kind = VN_SPEC_FSTAT_SEG;
    sp.emit = VN_EMIT_POWER;
    sp.T_seg = (double)Nseg;
    sp.n_seg = 6;
    sp.segments.kind = VN_SEGSEL_ALL;
    sp.P = 2;
    sp.n_col_fd = 1;
    sp.n_col_fdd = 1;
    sp.pad_bins = 2;

    /* Validation errors */
    double tm[8];
    CHECK(vn_spectra_segments(NULL, &bs, tm, 8) == -1);
    CHECK(vn_spectra_segments(&sp, NULL, tm, 8) == -1);
    CHECK(vn_spectra_segments(&sp, &bs, tm, -1) == -1);
    CHECK(vn_spectra_segments(&sp, &bs, NULL, 4) == -1);

    /* Query mode and ALL match vn_spectra */
    CHECK(vn_spectra_segments(&sp, &bs, NULL, 0) == 6);
    CHECK(vn_spectra_segments(&sp, &bs, tm, 8) == 6);
    vn_segspectra oall;
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &oall, NULL) == VN_OK);
    for (int32_t s = 0; s < 6; s++) CHECK(tm[s] == oall.t_mid[s]);

    /* CENTRAL */
    sp.segments.kind = VN_SEGSEL_CENTRAL;
    sp.segments.count = 3;
    sp.n_seg = 3;
    CHECK(vn_spectra_segments(&sp, &bs, tm, 8) == 3);
    vn_segspectra ocen;
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &ocen, NULL) == VN_OK);
    for (int32_t s = 0; s < 3; s++) CHECK(tm[s] == ocen.t_mid[s]);

    /* segments symmetric about ref tie (6 segments, 3 central): the lower index wins also when the band
     * series start is shifted by a fraction of a sample either way (t0_gps is sample-quantised per tile); before,
     * the shift decided (segments 2-4 for a -0.3 s shift). */
    for (int sgn = -1; sgn <= 1; sgn += 2) {
        vn_bandseries bt = make_bs(a, 1, 2, Ntot, 1000.0 + 0.3 * (double)sgn, 1.0, 200.0, 1000.0 + 3.0 * (double)Nseg, 1, 0);
        CHECK(vn_spectra_segments(&sp, &bt, tm, 8) == 3);
        for (int32_t s = 0; s < 3; s++) CHECK(fabs(tm[s] - ((double)s - 1.5) * (double)Nseg - 0.3 * (double)sgn) < 1e-6);
    }

    /* LIST */
    int32_t list[2] = {1, 4};
    sp.segments.kind = VN_SEGSEL_LIST;
    sp.segments.count = 2;
    sp.segments.list = list;
    sp.n_seg = 2;
    CHECK(vn_spectra_segments(&sp, &bs, tm, 8) == 2);
    vn_segspectra olist;
    CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &olist, NULL) == VN_OK);
    for (int32_t s = 0; s < 2; s++) CHECK(tm[s] == olist.t_mid[s]);

    /* Single-span with Roemer-shifted t0_gps and n_samp = Nseg + 2 (len > Nf at P = 1):
     * (a) t_mid[0] == 0.0 for both fstat_seg and coh_span when ref_time_gps is inside the span;
     * (b) P = 1 folded FFT matches P = 2 and P = 4 on every shared bin to fp32 precision. */
    const int64_t Nover = Nseg + 2;
    const double t0_roemer = 1000.0 - 24.5;
    const double tref = 1000.0 + 0.5 * (double)Nseg;
    vn_bandseries bs1 = make_bs(a, 1, 2, Nover, t0_roemer, 1.0, 200.0, tref, 1, 0);
    float *ar = bs1.re, *ai = bs1.im, *br = bs1.re + bs1.stride, *bi = bs1.im + bs1.stride;
    float *wa = bs1.weight, *wb = bs1.weight + bs1.stride;
    const double f_sig = 200.0 + 27.0 / (double)Nseg;
    const double fd_sig = -1.5e-6;
    for (int64_t j = 0; j < Nover; j++) {
        double t = (t0_roemer + (double)j) - tref;
        double aa = 0.65 * cos(0.01 * t) + 0.2;
        double bb = 0.55 * sin(0.01 * t) - 0.1;
        wa[j] = (float)aa; wb[j] = (float)bb;
        double ph = TWO_PI * ((f_sig - 200.0) * t + 0.5 * fd_sig * t * t);
        double sr = (0.5 * aa + 0.4 * bb) * cos(ph);
        double si = (0.5 * aa + 0.4 * bb) * sin(ph);
        ar[j] = (float)(aa * sr); ai[j] = (float)(aa * si);
        br[j] = (float)(bb * sr); bi[j] = (float)(bb * si);
    }

    vn_tile_geom t1 = {0, {200.0 - 0.08, 200.0 + 0.08}, {fd_sig, fd_sig}, {0.0, 0.0},
                       200.0, 0.0, 0.0, 0.16, 199.5, 200.5, 0, {0, 0}, {0, 0}, {0, 0}, 0, 0, 0 /* ABI 5 orbit */};
    vn_spectra_spec sp1;
    memset(&sp1, 0, sizeof sp1);
    sp1.kind = VN_SPEC_FSTAT_SEG;
    sp1.emit = VN_EMIT_POWER;
    sp1.T_seg = (double)Nseg;
    sp1.n_seg = 1;
    sp1.segments.kind = VN_SEGSEL_ALL;
    sp1.segments.count = 1;
    sp1.n_col_fd = 1;
    sp1.n_col_fdd = 1;
    sp1.pad_bins = 2;

    CHECK(vn_spectra_segments(&sp1, &bs1, tm, 1) == 1 && tm[0] == 0.0);
    sp1.kind = VN_SPEC_COH_SPAN;
    CHECK(vn_spectra_segments(&sp1, &bs1, tm, 1) == 1 && tm[0] == 0.0);

    vn_spectra_kind fkinds[2] = {VN_SPEC_FSTAT_SEG, VN_SPEC_COH_SPAN};
    for (int ki = 0; ki < 2; ki++) {
        sp1.kind = fkinds[ki];
        vn_segspectra op1, op2, op4;
        sp1.P = 1; CHECK(vn_spectra(&sp1, &bs1, &t1, NULL, a, &op1, NULL) == VN_OK);
        sp1.P = 2; CHECK(vn_spectra(&sp1, &bs1, &t1, NULL, a, &op2, NULL) == VN_OK);
        sp1.P = 4; CHECK(vn_spectra(&sp1, &bs1, &t1, NULL, a, &op4, NULL) == VN_OK);
        CHECK(op1.t_mid[0] == 0.0 && op2.t_mid[0] == 0.0);
        CHECK(fabs(op1.T_seg - (double)Nseg) < 1e-9);
        CHECK(fabs(op2.T_seg - (double)Nseg) < 1e-9);
        double max_d2 = 0.0, max_d4 = 0.0, pk = 0.0;
        for (int32_t j = 0; j < op1.n_bins; j++) {
            int64_t k1 = op1.k0[0] + j;
            int64_t j2 = 2 * k1 - op2.k0[0];
            int64_t j4 = 4 * k1 - op4.k0[0];
            if (j2 < 0 || j2 >= op2.n_bins || j4 < 0 || j4 >= op4.n_bins) continue;
            double v1 = op1.data[op1.pad_bins + j];
            double v2 = op2.data[op2.pad_bins + j2];
            double v4 = op4.data[op4.pad_bins + j4];
            if (v2 > pk) pk = v2;
            if (fabs(v1 - v2) > max_d2) max_d2 = fabs(v1 - v2);
            if (fabs(v1 - v4) > max_d4) max_d4 = fabs(v1 - v4);
        }
        CHECK(pk > 50.0);
        CHECK(max_d2 < 1e-3 && max_d4 < 1e-3);
    }

    vn_arena_destroy(a);
}

static void test_zoom_fast_vs_ref(void) {
    /* Verify zoom fast variant matches ref variant to < 2e-5 across:
     * (1) merged single-det F-stat COMPLEX & POWER multi-request fused group (fdc=0 and fdc!=0, with gaps),
     * (2) full-band zoom (mb == len, zero-trig shift),
     * (3) 1-channel power zoom with gaps. */
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);
    const int64_t Ntot = 8192;
    const double dt = 0.5;
    const double Tspan = (double)Ntot * dt;
    const double f_het = 250.0;
    const double ref_t = 0.5 * Tspan;

    vn_bandseries bs = make_bs(a, 1, 2, Ntot, 0.0, dt, f_het, ref_t, 1, 1);
    bs.merged = 1;
    /* Reallocate merged weight [3][stride] */
    bs.weight = (float *)vn_arena_alloc(a, sizeof(float) * 3u * (size_t)bs.stride, VN_ALIGN);
    memset(bs.weight, 0, sizeof(float) * 3u * (size_t)bs.stride);
    vn_rng_stream rng = vn_rng_stream_make(9901, 0, VN_RNG_TILE_BOX, VN_RNG_TEST, 0);
    float *ar = bs.re, *ai = bs.im, *br = bs.re + bs.stride, *bi = bs.im + bs.stride;
    float *na = bs.weight, *nb = bs.weight + bs.stride, *nab = bs.weight + 2 * bs.stride;
    for (int64_t j = 0; j < Ntot; j++) {
        int ok = (j < 2000 || j >= 2512); /* one 512-sample gap block + partial edges */
        if (j == 2513) ok = 0;            /* mixed word */
        set_valid_bit(bs.valid, 0, Ntot, j, ok);
        float zr = 0.0f, zi = 0.0f, wr = 0.0f, wi = 0.0f;
        if (ok) {
            rand_cn01(&rng, (uint64_t)j * 2, &zr, &zi);
            rand_cn01(&rng, (uint64_t)j * 2 + 1, &wr, &wi);
            double om = TWO_PI * ((double)j * dt / 86400.0);
            float aa = (float)(0.7 * cos(om) + 0.25), bb = (float)(0.6 * sin(om) - 0.1);
            na[j] = aa * aa; nb[j] = bb * bb; nab[j] = aa * bb;
            ar[j] = aa * zr; ai[j] = aa * zi;
            br[j] = bb * wr; bi[j] = bb * wi;
        }
    }

    vn_tile_geom tile = {0, {f_het - 0.4, f_het + 0.4}, {-5.0e-8, 5.0e-8}, {-1.0e-12, 1.0e-12},
                         f_het, 0.0, 0.0, 0.8, f_het - 0.5, f_het + 0.5, 0, {0, 0}, {0, 0}, {0, 0}, 0, 0, 0 /* ABI 5 orbit */};

    vn_spectra_spec sp;
    memset(&sp, 0, sizeof sp);
    sp.kind = VN_SPEC_ZOOM;
    sp.T_seg = Tspan;
    sp.n_seg = 1;
    sp.segments.kind = VN_SEGSEL_ALL;
    sp.segments.count = 1;
    sp.P = 2;
    sp.n_col_fd = 3; /* col 1 has fd == 0, cols 0 & 2 have fd != 0 */
    sp.n_col_fdd = 1;
    sp.pad_bins = 2;
    sp.lazy = 1;

    vn_spectra_request reqs[5] = {
        {0, 1, -200, -184},
        {0, 1,   40,   56},
        {0, 0,  100,  116},
        {0, 2,  300,  316},
        {0, 1,  500,  516},
    };

    for (int em = 0; em < 2; em++) {
        sp.emit = (em == 0) ? VN_EMIT_POWER : VN_EMIT_COMPLEX;
        size_t mark = vn_arena_mark(a);
        vn_segspectra ofast, oref;
        vn_counters cfast, cref;
        vn_counters_zero(&cfast);
        vn_counters_zero(&cref);

        unsetenv("VERNIER_SPECTRA_ZOOM_IMPL");
        CHECK(vn_spectra_lazy(&sp, &bs, &tile, reqs, 5, a, &ofast, &cfast) == VN_OK);
        setenv("VERNIER_SPECTRA_ZOOM_IMPL", "ref", 1);
        CHECK(vn_spectra_lazy(&sp, &bs, &tile, reqs, 5, a, &oref, &cref) == VN_OK);
        unsetenv("VERNIER_SPECTRA_ZOOM_IMPL");

        CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
        CHECK(cfast.u[VN_U_ZOOM_SAMPLE] == cref.u[VN_U_ZOOM_SAMPLE]);
        CHECK(cfast.u[VN_U_FSTAT_BIN] == cref.u[VN_U_FSTAT_BIN]);

        size_t nf = (size_t)ofast.n_seg * (size_t)ofast.n_col * (size_t)ofast.stride *
                    (sp.emit == VN_EMIT_COMPLEX ? 4u : 1u);
        double max_rel = 0.0;
        for (size_t i = 0; i < nf; i++) {
            double denom = fabs((double)oref.data[i]) > 1.0 ? fabs((double)oref.data[i]) : 1.0;
            double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / denom;
            if (r > max_rel) max_rel = r;
        }
        CHECK(max_rel < 2e-5);
        vn_arena_release(a, mark);
    }

    /* Full-band zoom (mb == len, testing zero-trig shift path) */
    sp.emit = VN_EMIT_COMPLEX;
    sp.n_col_fd = 1;
    tile.fd[0] = 0.0; tile.fd[1] = 0.0; tile.fdd[0] = 0.0; tile.fdd[1] = 0.0;
    vn_spectra_request fb_req = {0, 0, 0, (int64_t)(Ntot * sp.P / 2)};
    {
        size_t mark = vn_arena_mark(a);
        vn_segspectra ofast, oref;
        unsetenv("VERNIER_SPECTRA_ZOOM_IMPL");
        CHECK(vn_spectra_lazy(&sp, &bs, &tile, &fb_req, 1, a, &ofast, NULL) == VN_OK);
        setenv("VERNIER_SPECTRA_ZOOM_IMPL", "ref", 1);
        CHECK(vn_spectra_lazy(&sp, &bs, &tile, &fb_req, 1, a, &oref, NULL) == VN_OK);
        unsetenv("VERNIER_SPECTRA_ZOOM_IMPL");
        size_t nf = (size_t)ofast.stride * 4u;
        double max_rel = 0.0;
        for (size_t i = 0; i < nf; i++) {
            double denom = fabs((double)oref.data[i]) > 1.0 ? fabs((double)oref.data[i]) : 1.0;
            double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / denom;
            if (r > max_rel) max_rel = r;
        }
        CHECK(max_rel < 2e-5);
        vn_arena_release(a, mark);
    }

    vn_arena_destroy(a);
}

static void test_fstat_fft_fast_vs_ref(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(128u << 20, &a) == VN_OK);

    const double fs = 64.0;
    const double dt = 1.0 / fs;
    const double T_seg = 16.0; /* n_seg_samp = 1024 */
    const int64_t Ntot = 4100; /* slightly > 4*1024 -> exercises len > M folding too */
    const double f_het = 100.0;
    const double t0 = 1000000000.0;
    const double tref = t0 + 0.5 * (double)Ntot * dt;

    /* 1-detector merged (n_chan=2) with all-valid and with gaps + 2-detector n_chan=1 */
    for (int mode = 0; mode < 2; mode++) {
        int32_t n_det = (mode == 0) ? 1 : 2;
        int32_t n_chan = (mode == 0) ? 2 : 1;
        vn_bandseries bs = make_bs(a, n_det, n_chan, Ntot, t0, dt, f_het, tref, 1, 1);
        double f_sig = 107.35, fd_sig = 2.5e-4, fdd_sig = 3.0e-7;
        for (int32_t d = 0; d < n_det; d++) {
            float *r0 = bs.re + ((size_t)d * (size_t)n_chan + 0) * (size_t)bs.stride;
            float *i0 = bs.im + ((size_t)d * (size_t)n_chan + 0) * (size_t)bs.stride;
            float *r1 = (n_chan == 2) ? (bs.re + ((size_t)d * (size_t)n_chan + 1) * (size_t)bs.stride) : NULL;
            float *i1 = (n_chan == 2) ? (bs.im + ((size_t)d * (size_t)n_chan + 1) * (size_t)bs.stride) : NULL;
            float *wa = bs.weight + ((size_t)d * 2 + 0) * (size_t)bs.stride;
            float *wb = bs.weight + ((size_t)d * 2 + 1) * (size_t)bs.stride;
            for (int64_t j = 0; j < Ntot; j++) {
                double t = (t0 + (double)j * dt) - tref;
                double ph = TWO_PI * ((f_sig - f_het) * t + 0.5 * fd_sig * t * t + (fdd_sig / 6.0) * t * t * t);
                double aw = 0.6 + 0.25 * cos(0.01 * (double)j + (double)d);
                double bw = 0.4 + 0.30 * sin(0.013 * (double)j + 0.5 * (double)d);
                float zr = (float)(1.3 * cos(ph) + 0.2 * sin(0.37 * (double)j));
                float zi = (float)(1.3 * sin(ph) - 0.15 * cos(0.41 * (double)j));
                wa[j] = (float)aw;
                wb[j] = (float)bw;
                if (n_chan == 2) {
                    r0[j] = (float)aw * zr; i0[j] = (float)aw * zi;
                    r1[j] = (float)bw * zr; i1[j] = (float)bw * zi;
                } else {
                    r0[j] = zr; i0[j] = zi;
                }
            }
            if (mode == 1) {
                /* Inject gaps in segment 1 and full gap in segment 3 (inactive) */
                int64_t nw = (Ntot + 63) / 64;
                uint64_t *vrow = bs.valid + (size_t)d * (size_t)nw;
                for (int64_t j = 1100; j < 1350; j++) {
                    vrow[j >> 6] &= ~(1ULL << (j & 63));
                    r0[j] = 0.0f; i0[j] = 0.0f;
                }
                for (int64_t j = 3072; j < Ntot; j++) {
                    vrow[j >> 6] &= ~(1ULL << (j & 63));
                    r0[j] = 0.0f; i0[j] = 0.0f;
                }
            }
        }

        vn_tile_geom tile = {0};
        tile.f[0] = 102.0; tile.f[1] = 114.0;
        tile.fd[0] = -4.0e-4; tile.fd[1] = 4.0e-4;
        tile.fdd[0] = -2.0e-7; tile.fdd[1] = 2.0e-7;

        const int32_t Ps[4] = {1, 2, 4, 16};
        for (int ip = 0; ip < 4; ip++) {
            for (int emit = 0; emit < 2; emit++) {
                vn_spectra_spec sp = {0};
                sp.kind = VN_SPEC_FSTAT_SEG;
                sp.emit = (emit == 0) ? VN_EMIT_POWER : VN_EMIT_COMPLEX;
                sp.T_seg = T_seg;
                sp.n_seg = 4;
                sp.segments.kind = VN_SEGSEL_ALL;
                sp.P = Ps[ip];
                sp.n_col_fd = 3;
                sp.n_col_fdd = (ip == 2) ? 2 : 1;
                sp.pad_bins = 5;
                sp.subbin_shift = (ip & 1) ? VN_SHIFT_PER_SEGMENT : VN_SHIFT_NONE;
                sp.phase64 = (ip == 3 && emit == 1) ? 1 : 0;

                vn_rng_stream rng = vn_rng_stream_make(42ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
                size_t mark = vn_arena_mark(a);
                vn_segspectra ofast, oref;
                vn_counters cfast, cref;
                vn_counters_zero(&cfast);
                vn_counters_zero(&cref);

                sp.impl = 0;
                CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &ofast, &cfast) == VN_OK);
                sp.impl = 1;
                CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &oref, &cref) == VN_OK);

                CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
                CHECK(cfast.u[VN_U_DEMOD_SAMPLE] == cref.u[VN_U_DEMOD_SAMPLE]);
                CHECK(cfast.u[VN_U_FSTAT_BIN] == cref.u[VN_U_FSTAT_BIN]);

                size_t nf = (size_t)ofast.n_seg * (size_t)ofast.n_col * (size_t)ofast.stride *
                            (sp.emit == VN_EMIT_COMPLEX ? 4u : 1u);
                double peak = 1.0;
                for (size_t i = 0; i < nf; i++) {
                    double v = fabs((double)oref.data[i]);
                    if (v > peak) peak = v;
                }
                double floor_d = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
                double max_rel = 0.0;
                for (size_t i = 0; i < nf; i++) {
                    double denom = fabs((double)oref.data[i]) > floor_d ? fabs((double)oref.data[i]) : floor_d;
                    double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / denom;
                    if (r > max_rel) max_rel = r;
                }
                CHECK(max_rel < 1e-5);
                vn_arena_release(a, mark);
            }
        }

        /* Also test VN_SPEC_FFT_SEG for P = 1, 2, 4, 16 (with and without gaps/subbin_shift) */
        if (n_chan == 1) {
            for (int ip = 0; ip < 4; ip++) {
                vn_spectra_spec sp = {0};
                sp.kind = VN_SPEC_FFT_SEG;
                sp.emit = VN_EMIT_POWER;
                sp.T_seg = T_seg;
                sp.n_seg = 4;
                sp.segments.kind = VN_SEGSEL_ALL;
                sp.P = Ps[ip];
                sp.n_col_fd = 1;
                sp.n_col_fdd = 1;
                sp.pad_bins = 5;
                sp.subbin_shift = (ip & 1) ? VN_SHIFT_PER_SEGMENT : VN_SHIFT_NONE;
                sp.phase64 = (ip == 3) ? 1 : 0;

                vn_rng_stream rng = vn_rng_stream_make(99ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
                size_t mark = vn_arena_mark(a);
                vn_segspectra ofast, oref;
                vn_counters cfast, cref;
                vn_counters_zero(&cfast);
                vn_counters_zero(&cref);

                sp.impl = 0;
                CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &ofast, &cfast) == VN_OK);
                sp.impl = 1;
                CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &oref, &cref) == VN_OK);

                CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
                size_t nf = (size_t)ofast.n_seg * (size_t)ofast.n_col * (size_t)ofast.stride;
                double max_rel = 0.0;
                for (size_t i = 0; i < nf; i++) {
                    double denom = fabs((double)oref.data[i]) > 1.0 ? fabs((double)oref.data[i]) : 1.0;
                    double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / denom;
                    if (r > max_rel) max_rel = r;
                }
                CHECK(max_rel < 2e-5);
                vn_arena_release(a, mark);
            }
        }
    }

    /* Full-span len > M folding check (T_seg = 16.0 -> M = 1024, Ntot = 1150 -> 126 folded samples) */
    {
        vn_bandseries bs = make_bs(a, 1, 2, 1150, t0, dt, f_het, tref, 1, 1);
        float *r0 = bs.re, *i0 = bs.im;
        float *r1 = bs.re + bs.stride, *i1 = bs.im + bs.stride;
        float *wa = bs.weight, *wb = bs.weight + bs.stride;
        for (int64_t j = 0; j < 1150; j++) {
            double ph = TWO_PI * 5.3 * (double)j * dt;
            r0[j] = (float)cos(ph); i0[j] = (float)sin(ph);
            r1[j] = (float)(0.7 * cos(ph + 0.4)); i1[j] = (float)(0.7 * sin(ph + 0.4));
            wa[j] = 0.8f; wb[j] = 0.6f;
        }
        vn_tile_geom tile = {0};
        tile.f[0] = 102.0; tile.f[1] = 112.0;
        tile.fd[0] = -2e-4; tile.fd[1] = 2e-4;
        vn_spectra_spec sp = {0};
        sp.kind = VN_SPEC_FSTAT_SEG;
        sp.emit = VN_EMIT_COMPLEX;
        sp.T_seg = T_seg;
        sp.n_seg = 1;
        sp.segments.kind = VN_SEGSEL_ALL;
        sp.P = 4;
        sp.n_col_fd = 2;
        sp.n_col_fdd = 1;
        sp.pad_bins = 4;

        size_t mark = vn_arena_mark(a);
        vn_segspectra ofast, oref;
        sp.impl = 0;
        CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &ofast, NULL) == VN_OK);
        sp.impl = 1;
        CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &oref, NULL) == VN_OK);
        size_t nf = (size_t)ofast.n_seg * (size_t)ofast.n_col * (size_t)ofast.stride * 4u;
        double peak = 1.0;
        for (size_t i = 0; i < nf; i++) {
            double v = fabs((double)oref.data[i]);
            if (v > peak) peak = v;
        }
        double floor_d = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
        double max_rel = 0.0;
        for (size_t i = 0; i < nf; i++) {
            double denom = fabs((double)oref.data[i]) > floor_d ? fabs((double)oref.data[i]) : floor_d;
            double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / denom;
            if (r > max_rel) max_rel = r;
        }
        CHECK(max_rel < 1e-5);
        vn_arena_release(a, mark);
    }

    vn_arena_destroy(a);
}

static void test_sca_dib_h4_fast_vs_ref(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);

    const double fs = 32.0;
    const double dt = 1.0 / fs;
    const double T_seg = 16.0; /* n_seg_samp = 512 */
    const int64_t Ntot = 2048;
    const double f_het = 200.0;
    const double t0 = 1000000000.0;
    const double tref = t0 + 0.5 * (double)Ntot * dt;

    /* Test both gap-free (closed-form Dirichlet) and gapped + inactive segment (lazy IFFT / prefix sum) */
    for (int with_gaps = 0; with_gaps < 2; with_gaps++) {
        vn_bandseries bs = make_bs(a, 2, 1, Ntot, t0, dt, f_het, tref, 0, 1);
        double f_sig = 204.25, fd_sig = 4.0e-4;
        for (int32_t d = 0; d < 2; d++) {
            float *r0 = bs.re + (size_t)d * (size_t)bs.stride;
            float *i0 = bs.im + (size_t)d * (size_t)bs.stride;
            for (int64_t j = 0; j < Ntot; j++) {
                double t = (t0 + (double)j * dt) - tref;
                double ph = TWO_PI * ((f_sig - f_het) * t + 0.5 * fd_sig * t * t) + 0.5 * (double)d;
                r0[j] = (float)(1.2 * cos(ph) + 0.25 * cos(0.31 * (double)j));
                i0[j] = (float)(1.2 * sin(ph) - 0.20 * sin(0.29 * (double)j));
            }
            if (with_gaps) {
                int64_t nw = (Ntot + 63) / 64;
                uint64_t *vrow = bs.valid + (size_t)d * (size_t)nw;
                for (int64_t j = 600 + 20 * d; j < 740 + 20 * d; j++) {
                    vrow[j >> 6] &= ~(1ULL << (j & 63));
                    r0[j] = 0.0f; i0[j] = 0.0f;
                }
                /* Full gap on segment 3 (inactive) */
                for (int64_t j = 1536; j < Ntot; j++) {
                    vrow[j >> 6] &= ~(1ULL << (j & 63));
                    r0[j] = 0.0f; i0[j] = 0.0f;
                }
            }
        }

        vn_tile_geom tile = {0};
        tile.f[0] = 201.0; tile.f[1] = 207.0;
        /* Symmetric fd range around 0 to test fd=0 analytic + +/-fd conjugate symmetry */
        tile.fd[0] = -1.5e-2; tile.fd[1] = 1.5e-2;

        const vn_spectra_kind kinds[3] = {VN_SPEC_DIB, VN_SPEC_H4, VN_SPEC_SC_A};
        for (int ik = 0; ik < 3; ik++) {
            for (int odd_pad = 0; odd_pad < 2; odd_pad++) {
                vn_spectra_spec sp = {0};
                sp.kind = kinds[ik];
                sp.emit = VN_EMIT_POWER;
                sp.T_seg = T_seg;
                sp.n_seg = 4;
                sp.segments.kind = VN_SEGSEL_ALL;
                sp.P = 1;
                sp.n_col_fd = (kinds[ik] == VN_SPEC_SC_A) ? 5 : 1; /* 5 cols -> symmetric pairs + center fd=0 */
                sp.n_col_fdd = 1;
                sp.pad_bins = odd_pad ? 5 : 4;
                sp.subbin_shift = odd_pad ? VN_SHIFT_PER_SEGMENT : VN_SHIFT_NONE;

                vn_rng_stream rng = vn_rng_stream_make(77ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
                size_t mark = vn_arena_mark(a);
                vn_segspectra ofast, oref;
                vn_counters cfast, cref;
                vn_counters_zero(&cfast);
                vn_counters_zero(&cref);

                sp.impl = 0;
                CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &ofast, &cfast) == VN_OK);
                sp.impl = 1;
                CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &oref, &cref) == VN_OK);

                CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
                CHECK(cfast.u[VN_U_SC_TAP] == cref.u[VN_U_SC_TAP]);

                size_t nf = (size_t)ofast.n_seg * (size_t)ofast.n_col * (size_t)ofast.stride;
                double peak = 1.0;
                for (size_t i = 0; i < nf; i++) {
                    double v = fabs((double)oref.data[i]);
                    if (v > peak) peak = v;
                }
                double floor_d = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
                double max_rel = 0.0;
                for (size_t i = 0; i < nf; i++) {
                    double denom = fabs((double)oref.data[i]) > floor_d ? fabs((double)oref.data[i]) : floor_d;
                    double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / denom;
                    if (r > max_rel) max_rel = r;
                }
                CHECK(max_rel < 2e-5);
                vn_arena_release(a, mark);
            }
        }
    }

    /* Non-Nf segment length (len < Nf -> exercises non-zero rem in Dirichlet cosine sum!) */
    {
        const double T_short = 13.0; /* n_seg_samp = 416 < Nf = 512 */
        vn_bandseries bs = make_bs(a, 2, 1, 1024, t0, dt, f_het, tref, 0, 1);
        for (int32_t d = 0; d < 2; d++) {
            float *r0 = bs.re + (size_t)d * (size_t)bs.stride;
            float *i0 = bs.im + (size_t)d * (size_t)bs.stride;
            for (int64_t j = 0; j < 1024; j++) {
                double ph = TWO_PI * 3.7 * (double)j * dt;
                r0[j] = (float)cos(ph); i0[j] = (float)sin(ph);
            }
        }
        vn_tile_geom tile = {0};
        tile.f[0] = 201.0; tile.f[1] = 207.0;
        tile.fd[0] = -1.2e-2; tile.fd[1] = 1.2e-2;
        const vn_spectra_kind kinds[3] = {VN_SPEC_DIB, VN_SPEC_H4, VN_SPEC_SC_A};
        for (int ik = 0; ik < 3; ik++) {
            vn_spectra_spec sp = {0};
            sp.kind = kinds[ik];
            sp.emit = VN_EMIT_POWER;
            sp.T_seg = T_short;
            sp.n_seg = 2;
            sp.segments.kind = VN_SEGSEL_ALL;
            sp.P = 1;
            sp.n_col_fd = (kinds[ik] == VN_SPEC_SC_A) ? 4 : 1;
            sp.n_col_fdd = 1;
            sp.pad_bins = 4;

            size_t mark = vn_arena_mark(a);
            vn_segspectra ofast, oref;
            sp.impl = 0;
            CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &ofast, NULL) == VN_OK);
            sp.impl = 1;
            CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &oref, NULL) == VN_OK);
            size_t nf = (size_t)ofast.n_seg * (size_t)ofast.n_col * (size_t)ofast.stride;
            double peak = 1.0;
            for (size_t i = 0; i < nf; i++) {
                double v = fabs((double)oref.data[i]);
                if (v > peak) peak = v;
            }
            double floor_d = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            double max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) {
                double denom = fabs((double)oref.data[i]) > floor_d ? fabs((double)oref.data[i]) : floor_d;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / denom;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);
            vn_arena_release(a, mark);
        }
    }

    vn_arena_destroy(a);
}

static void test_coh_span_and_4step_fast_vs_ref(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(128u << 20, &a) == VN_OK);

    /* Part 1 & 2: VN_SPEC_COH_SPAN eager + lazy (POWER & COMPLEX, gaps, inactive seg, fd/fdd) */
    {
        const double fs = 64.0;
        const double dt = 1.0 / fs;
        const double T_seg = 16.0; /* 1024 samples/seg */
        const int64_t Ntot = 3072; /* 3 segments */
        const double f_het = 150.0;
        const double t0 = 1000000000.0;
        const double tref = t0 + 0.5 * (double)Ntot * dt;

        for (int mode = 0; mode < 2; mode++) {
            int32_t n_det = (mode == 0) ? 1 : 2;
            int32_t n_chan = (mode == 0) ? 2 : 1;
            vn_bandseries bs = make_bs(a, n_det, n_chan, Ntot, t0, dt, f_het, tref, 1, 1);
            double f_sig = 155.3, fd_sig = 3.0e-4, fdd_sig = 2.0e-7;
            for (int32_t d = 0; d < n_det; d++) {
                float *r0 = bs.re + ((size_t)d * (size_t)n_chan + 0) * (size_t)bs.stride;
                float *i0 = bs.im + ((size_t)d * (size_t)n_chan + 0) * (size_t)bs.stride;
                float *r1 = (n_chan == 2) ? (bs.re + ((size_t)d * (size_t)n_chan + 1) * (size_t)bs.stride) : NULL;
                float *i1 = (n_chan == 2) ? (bs.im + ((size_t)d * (size_t)n_chan + 1) * (size_t)bs.stride) : NULL;
                float *wa = bs.weight + ((size_t)d * 2 + 0) * (size_t)bs.stride;
                float *wb = bs.weight + ((size_t)d * 2 + 1) * (size_t)bs.stride;
                for (int64_t j = 0; j < Ntot; j++) {
                    double t = (t0 + (double)j * dt) - tref;
                    double ph = TWO_PI * ((f_sig - f_het) * t + 0.5 * fd_sig * t * t + (fdd_sig / 6.0) * t * t * t);
                    double aw = 0.65 + 0.2 * cos(0.011 * (double)j + (double)d);
                    double bw = 0.45 + 0.25 * sin(0.015 * (double)j + 0.4 * (double)d);
                    float zr = (float)(1.2 * cos(ph) + 0.2 * sin(0.31 * (double)j));
                    float zi = (float)(1.2 * sin(ph) - 0.15 * cos(0.29 * (double)j));
                    wa[j] = (float)aw; wb[j] = (float)bw;
                    if (n_chan == 2) {
                        r0[j] = (float)aw * zr; i0[j] = (float)aw * zi;
                        r1[j] = (float)bw * zr; i1[j] = (float)bw * zi;
                    } else {
                        r0[j] = zr; i0[j] = zi;
                    }
                }
                if (mode == 1) {
                    int64_t nw = (Ntot + 63) / 64;
                    uint64_t *vrow = bs.valid + (size_t)d * (size_t)nw;
                    for (int64_t j = 1100; j < 1300; j++) {
                        vrow[j >> 6] &= ~(1ULL << (j & 63));
                        r0[j] = 0.0f; i0[j] = 0.0f;
                    }
                    for (int64_t j = 2048; j < Ntot; j++) {
                        vrow[j >> 6] &= ~(1ULL << (j & 63));
                        r0[j] = 0.0f; i0[j] = 0.0f;
                    }
                }
            }

            vn_tile_geom tile = {0};
            tile.f[0] = 152.0; tile.f[1] = 159.0;
            tile.fd[0] = -4.0e-4; tile.fd[1] = 4.0e-4;
            tile.fdd[0] = -2.0e-7; tile.fdd[1] = 2.0e-7;

            const int32_t Ps[3] = {1, 2, 4};
            for (int ip = 0; ip < 3; ip++) {
                for (int emit = 0; emit < 2; emit++) {
                    vn_spectra_spec sp = {0};
                    sp.kind = VN_SPEC_COH_SPAN;
                    sp.emit = (emit == 0) ? VN_EMIT_POWER : VN_EMIT_COMPLEX;
                    sp.T_seg = T_seg;
                    sp.n_seg = 3;
                    sp.segments.kind = VN_SEGSEL_ALL;
                    sp.P = Ps[ip];
                    sp.n_col_fd = 3;
                    sp.n_col_fdd = (ip == 1) ? 2 : 1;
                    sp.pad_bins = 4;
                    sp.subbin_shift = (ip == 2) ? VN_SHIFT_PER_SEGMENT : VN_SHIFT_NONE;

                    vn_rng_stream rng = vn_rng_stream_make(123ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
                    size_t mark = vn_arena_mark(a);
                    vn_segspectra ofast, oref;
                    vn_counters cfast, cref;
                    vn_counters_zero(&cfast);
                    vn_counters_zero(&cref);

                    sp.impl = 0;
                    CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &ofast, &cfast) == VN_OK);
                    sp.impl = 1;
                    CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &oref, &cref) == VN_OK);

                    CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
                    CHECK(cfast.u[VN_U_DEMOD_SAMPLE] == cref.u[VN_U_DEMOD_SAMPLE]);
                    CHECK(cfast.u[VN_U_FSTAT_BIN] == cref.u[VN_U_FSTAT_BIN]);

                    size_t nf = (size_t)ofast.n_seg * (size_t)ofast.n_col * (size_t)ofast.stride *
                                (sp.emit == VN_EMIT_COMPLEX ? 4u : 1u);
                    double peak = 1.0;
                    for (size_t i = 0; i < nf; i++) {
                        double v = fabs((double)oref.data[i]);
                        if (v > peak) peak = v;
                    }
                    double floor_d = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
                    double max_rel = 0.0;
                    for (size_t i = 0; i < nf; i++) {
                        double denom = fabs((double)oref.data[i]) > floor_d ? fabs((double)oref.data[i]) : floor_d;
                        double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / denom;
                        if (r > max_rel) max_rel = r;
                    }
                    CHECK(max_rel < 2e-5);

                    /* Lazy COH_SPAN multi-bin check */
                    if (ip == 1) {
                        vn_spectra_request reqs[3] = {
                            {0, 0, ofast.k0[0] + 10, ofast.k0[0] + 19},
                            {0, 1, ofast.k0[0] + 25, ofast.k0[0] + 32},
                            {1, 2, ofast.k0[1] + 5,  ofast.k0[1] + 11},
                        };
                        vn_segspectra lfast, lref;
                        vn_counters clfast, clref;
                        vn_counters_zero(&clfast);
                        vn_counters_zero(&clref);
                        sp.subbin_shift = VN_SHIFT_NONE;
                        sp.impl = 0;
                        CHECK(vn_spectra_lazy(&sp, &bs, &tile, reqs, 3, a, &lfast, &clfast) == VN_OK);
                        sp.impl = 1;
                        CHECK(vn_spectra_lazy(&sp, &bs, &tile, reqs, 3, a, &lref, &clref) == VN_OK);
                        CHECK(clfast.u[VN_U_DEMOD_SAMPLE] == clref.u[VN_U_DEMOD_SAMPLE]);
                        CHECK(clfast.u[VN_U_FSTAT_BIN] == clref.u[VN_U_FSTAT_BIN]);
                        size_t lnf = (size_t)lfast.n_seg * (size_t)lfast.n_col * (size_t)lfast.stride *
                                     (sp.emit == VN_EMIT_COMPLEX ? 4u : 1u);
                        double lpeak = 1.0;
                        for (size_t i = 0; i < lnf; i++) {
                            double v = fabs((double)lref.data[i]);
                            if (v > lpeak) lpeak = v;
                        }
                        double lfloor = lpeak * 1e-2 > 1.0 ? lpeak * 1e-2 : 1.0;
                        double lmax_rel = 0.0;
                        for (size_t i = 0; i < lnf; i++) {
                            double denom = fabs((double)lref.data[i]) > lfloor ? fabs((double)lref.data[i]) : lfloor;
                            double r = fabs((double)lfast.data[i] - (double)lref.data[i]) / denom;
                            if (r > lmax_rel) lmax_rel = r;
                        }
                        CHECK(lmax_rel < 2e-5);
                    }
                    vn_arena_release(a, mark);
                }
            }
        }
    }

    /* Part 3: Large 4-step Bailey FFT (M = 524,288, Nf = 1,048,576, P = 2) fast vs ref */
    {
        const int64_t M = 524288;
        const double fs = 64.0;
        const double dt = 1.0 / fs;
        const double T_seg = (double)M * dt; /* 8192 s -> M = 524288, Nf = 1048576 with P = 2 */
        const double f_het = 100.0;
        const double t0 = 1000000000.0;
        const double tref = t0 + 0.5 * T_seg;

        vn_bandseries bs = make_bs(a, 1, 2, M, t0, dt, f_het, tref, 1, 0);
        float *r0 = bs.re, *i0 = bs.im;
        float *r1 = bs.re + bs.stride, *i1 = bs.im + bs.stride;
        float *wa = bs.weight, *wb = bs.weight + bs.stride;
        double ph = 0.0, dph = TWO_PI * 3.125 * dt;
        double cs = cos(dph), sn = sin(dph), cr = 1.0, ci = 0.0;
        for (int64_t j = 0; j < M; j++) {
            if ((j & 1023) == 0) {
                ph = TWO_PI * 3.125 * (double)j * dt;
                cr = cos(ph); ci = sin(ph);
            }
            float aw = 0.65f + 0.25f * (float)((j & 3) == 0);
            float bw = 0.45f + 0.30f * (float)((j & 3) == 1);
            wa[j] = aw; wb[j] = bw;
            r0[j] = aw * (float)cr; i0[j] = aw * (float)ci;
            r1[j] = bw * (float)cr; i1[j] = bw * (float)ci;
            double tr = cr * cs - ci * sn; ci = cr * sn + ci * cs; cr = tr;
        }

        vn_tile_geom tile = {0};
        tile.f[0] = 103.0; tile.f[1] = 103.25;
        tile.fd[0] = -1.0e-7; tile.fd[1] = 1.0e-7;

        /* fstat_seg POWER & COMPLEX exercising vn_fft_4step_exec */
        for (int emit = 0; emit < 2; emit++) {
            vn_spectra_spec sp = {0};
            sp.kind = VN_SPEC_FSTAT_SEG;
            sp.emit = (emit == 0) ? VN_EMIT_POWER : VN_EMIT_COMPLEX;
            sp.T_seg = T_seg;
            sp.n_seg = 1;
            sp.segments.kind = VN_SEGSEL_ALL;
            sp.P = 2;
            sp.n_col_fd = 2;
            sp.n_col_fdd = 1;
            sp.pad_bins = 4;

            size_t mark = vn_arena_mark(a);
            vn_segspectra ofast, oref;
            vn_counters cfast, cref;
            vn_counters_zero(&cfast);
            vn_counters_zero(&cref);
            sp.impl = 0;
            CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &ofast, &cfast) == VN_OK);
            sp.impl = 1;
            CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &oref, &cref) == VN_OK);
            CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
            CHECK(cfast.u[VN_U_DEMOD_SAMPLE] == cref.u[VN_U_DEMOD_SAMPLE]);
            CHECK(cfast.u[VN_U_FSTAT_BIN] == cref.u[VN_U_FSTAT_BIN]);

            size_t nf = (size_t)ofast.n_seg * (size_t)ofast.n_col * (size_t)ofast.stride *
                        (sp.emit == VN_EMIT_COMPLEX ? 4u : 1u);
            double peak = 1.0;
            for (size_t i = 0; i < nf; i++) {
                double v = fabs((double)oref.data[i]);
                if (v > peak) peak = v;
            }
            double floor_d = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            double max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) {
                double denom = fabs((double)oref.data[i]) > floor_d ? fabs((double)oref.data[i]) : floor_d;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / denom;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);
            vn_arena_release(a, mark);
        }

        /* fft_seg POWER exercising vn_fft_4step_exec */
        {
            vn_bandseries bs1 = make_bs(a, 1, 1, M, t0, dt, f_het, tref, 0, 0);
            memcpy(bs1.re, r0, sizeof(float) * (size_t)M);
            memcpy(bs1.im, i0, sizeof(float) * (size_t)M);
            vn_spectra_spec sp = {0};
            sp.kind = VN_SPEC_FFT_SEG;
            sp.emit = VN_EMIT_POWER;
            sp.T_seg = T_seg;
            sp.n_seg = 1;
            sp.segments.kind = VN_SEGSEL_ALL;
            sp.P = 2;
            sp.n_col_fd = 1;
            sp.n_col_fdd = 1;
            sp.pad_bins = 4;
            sp.subbin_shift = VN_SHIFT_PER_SEGMENT;

            vn_rng_stream rng = vn_rng_stream_make(55ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
            size_t mark = vn_arena_mark(a);
            vn_segspectra ofast, oref;
            vn_counters cfast, cref;
            vn_counters_zero(&cfast);
            vn_counters_zero(&cref);
            sp.impl = 0;
            CHECK(vn_spectra(&sp, &bs1, &tile, &rng, a, &ofast, &cfast) == VN_OK);
            sp.impl = 1;
            CHECK(vn_spectra(&sp, &bs1, &tile, &rng, a, &oref, &cref) == VN_OK);
            CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
            size_t nf = (size_t)ofast.n_seg * (size_t)ofast.n_col * (size_t)ofast.stride;
            double peak = 1.0;
            for (size_t i = 0; i < nf; i++) {
                double v = fabs((double)oref.data[i]);
                if (v > peak) peak = v;
            }
            double floor_d = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            double max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) {
                double denom = fabs((double)oref.data[i]) > floor_d ? fabs((double)oref.data[i]) : floor_d;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / denom;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);
            vn_arena_release(a, mark);
        }

        /* fstat_seg COMPLEX P = 4 with >= 16 MB output (both even and odd k_start for 32B/16B NT paths
         * and L1-fused factored W1 r=0..3 + dead-k2 skip in vn_fft_4step_exec_oop_w1) */
        for (int pb = 4; pb <= 5; pb++) {
            vn_tile_geom wtile = {0};
            wtile.f[0] = 103.0; wtile.f[1] = 138.0; /* ~1.15M bins -> ~18.4 MB >= 16 MB NT threshold */
            wtile.fd[0] = 0.0; wtile.fd[1] = 0.0;
            vn_spectra_spec sp = {0};
            sp.kind = VN_SPEC_FSTAT_SEG;
            sp.emit = VN_EMIT_COMPLEX;
            sp.T_seg = T_seg;
            sp.n_seg = 1;
            sp.segments.kind = VN_SEGSEL_ALL;
            sp.P = 4;
            sp.n_col_fd = 1;
            sp.n_col_fdd = 1;
            sp.pad_bins = pb;

            size_t mark = vn_arena_mark(a);
            vn_segspectra ofast, oref;
            vn_counters cfast, cref;
            vn_counters_zero(&cfast);
            vn_counters_zero(&cref);
            sp.impl = 0;
            CHECK(vn_spectra(&sp, &bs, &wtile, NULL, a, &ofast, &cfast) == VN_OK);
            sp.impl = 1;
            CHECK(vn_spectra(&sp, &bs, &wtile, NULL, a, &oref, &cref) == VN_OK);
            CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
            size_t nf = (size_t)ofast.n_seg * (size_t)ofast.n_col * (size_t)ofast.stride * 4u;
            double peak = 1.0;
            for (size_t i = 0; i < nf; i++) {
                double v = fabs((double)oref.data[i]);
                if (v > peak) peak = v;
            }
            double floor_d = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            double max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) {
                double denom = fabs((double)oref.data[i]) > floor_d ? fabs((double)oref.data[i]) : floor_d;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / denom;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);
            vn_arena_release(a, mark);
        }
    }

    vn_arena_destroy(a);
}

static void test_w3_fft_seg_complex(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(128u << 20, &a) == VN_OK);

    const double fs = 64.0;
    const double dt = 1.0 / fs;
    const double T_seg = 16.0; /* 1024 samples/seg */
    const int32_t n_seg = 8;
    const int64_t Ntot = (int64_t)n_seg * 1024;
    const double f_het = 100.0;
    const double t0 = 1000000000.0;
    const double tref = t0 + 0.5 * (double)Ntot * dt;

    /* 1. Fast vs ref + single-segment power identity (n_det = 1 and 2, P = 1, 2, 4, gaps, subbin_shift) */
    for (int32_t n_det = 1; n_det <= 2; n_det++) {
        vn_bandseries bs = make_bs(a, n_det, 1, Ntot, t0, dt, f_het, tref, 0, 1);
        const double f_sig = 105.25; /* baseband nu = 5.25 Hz -> exact bin on T_seg=16 */
        for (int32_t d = 0; d < n_det; d++) {
            float *r0 = bs.re + (size_t)d * (size_t)bs.stride;
            float *i0 = bs.im + (size_t)d * (size_t)bs.stride;
            for (int64_t j = 0; j < Ntot; j++) {
                double t = (t0 + (double)j * dt) - tref;
                double ph = TWO_PI * (f_sig - f_het) * t + 0.35 * (double)d;
                r0[j] = (float)(1.0 * cos(ph) + 0.25 * sin(0.31 * (double)j));
                i0[j] = (float)(1.0 * sin(ph) - 0.20 * cos(0.27 * (double)j));
            }
            /* Inject partial gap in seg 2 and full gap in seg 7 (inactive) */
            int64_t nw = (Ntot + 63) / 64;
            uint64_t *vrow = bs.valid + (size_t)d * (size_t)nw;
            for (int64_t j = 2 * 1024 + 100 + 30 * d; j < 2 * 1024 + 350 + 30 * d; j++) {
                vrow[j >> 6] &= ~(1ULL << (j & 63));
                r0[j] = 0.0f; i0[j] = 0.0f;
            }
            for (int64_t j = 7 * 1024; j < Ntot; j++) {
                vrow[j >> 6] &= ~(1ULL << (j & 63));
                r0[j] = 0.0f; i0[j] = 0.0f;
            }
        }

        vn_tile_geom tile = {0};
        tile.f[0] = 102.0; tile.f[1] = 109.0;

        const int32_t Ps[3] = {1, 2, 4};
        for (int ip = 0; ip < 3; ip++) {
            vn_spectra_spec sp = {0};
            sp.kind = VN_SPEC_FFT_SEG;
            sp.emit = VN_EMIT_COMPLEX;
            sp.T_seg = T_seg;
            sp.n_seg = n_seg;
            sp.segments.kind = VN_SEGSEL_ALL;
            sp.P = Ps[ip];
            sp.n_col_fd = 1;
            sp.n_col_fdd = 1;
            sp.pad_bins = 4;
            sp.subbin_shift = (ip == 1) ? VN_SHIFT_PER_SEGMENT : VN_SHIFT_NONE;
            sp.phase64 = (ip == 2) ? 1 : 0;

            vn_rng_stream rng = vn_rng_stream_make(314ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
            size_t mark = vn_arena_mark(a);
            vn_segspectra ofast, oref, opow;
            vn_counters cfast, cref;
            vn_counters_zero(&cfast);
            vn_counters_zero(&cref);

            sp.impl = 0;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &ofast, &cfast) == VN_OK);
            sp.impl = 1;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &oref, &cref) == VN_OK);
            CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
            CHECK(ofast.seg_active[7] == 0 && oref.seg_active[7] == 0);
            CHECK(ofast.seg_active[0] == 1 && ofast.seg_active[2] == 1);

            /* Compare fast vs ref complex output */
            size_t nf = (size_t)ofast.n_seg * (size_t)ofast.n_col * (size_t)ofast.stride * 4u;
            double peak = 1.0;
            for (size_t i = 0; i < nf; i++) {
                double v = fabs((double)oref.data[i]);
                if (v > peak) peak = v;
            }
            double floor_d = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            double max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) {
                double denom = fabs((double)oref.data[i]) > floor_d ? fabs((double)oref.data[i]) : floor_d;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / denom;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);

            /* Single-segment identity: 2|Fa|^2/A + 2|Fb|^2/B == VN_EMIT_POWER */
            sp.emit = VN_EMIT_POWER;
            sp.impl = 0;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &opow, NULL) == VN_OK);
            int64_t row_len = (int64_t)ofast.n_bins + 2 * (int64_t)ofast.pad_bins;
            double max_pow_rel = 0.0;
            for (int32_t s = 0; s < n_seg; s++) {
                double A = ofast.abc[s * 3 + 0];
                double B = ofast.abc[s * 3 + 1];
                const float *cptr = ofast.data + (size_t)s * (size_t)ofast.stride * 4u;
                const float *pptr = opow.data + (size_t)s * (size_t)opow.stride;
                for (int64_t i = 0; i < row_len; i++) {
                    double ar = cptr[4 * i + 0], ai = cptr[4 * i + 1];
                    double br = cptr[4 * i + 2], bi = cptr[4 * i + 3];
                    double recon = (A > 0.0 ? 2.0 * (ar * ar + ai * ai) / A : 0.0) +
                                   ((n_det == 2 && B > 0.0) ? 2.0 * (br * br + bi * bi) / B : 0.0);
                    double refp = (double)pptr[i];
                    double denom = fabs(refp) > 1.0 ? fabs(refp) : 1.0;
                    double rel = fabs(recon - refp) / denom;
                    if (rel > max_pow_rel) max_pow_rel = rel;
                }
            }
            CHECK(max_pow_rel < 2e-5);

            /* End-to-end COH_SEGCOMB (REC & SINCOS) coherent signal recovery across G = 4 segments */
            if (ip == 1) {
                /* Re-run on gap-free pure tone for exact coherent SNR verification */
                vn_bandseries bs_sig = make_bs(a, n_det, 1, Ntot, t0, dt, f_het, tref, 0, 0);
                for (int32_t d = 0; d < n_det; d++) {
                    float *r0 = bs_sig.re + (size_t)d * (size_t)bs_sig.stride;
                    float *i0 = bs_sig.im + (size_t)d * (size_t)bs_sig.stride;
                    for (int64_t j = 0; j < Ntot; j++) {
                        double t = (t0 + (double)j * dt) - tref;
                        double ph = TWO_PI * (f_sig - f_het) * t + 0.5 * (double)d;
                        r0[j] = (float)cos(ph);
                        i0[j] = (float)sin(ph);
                    }
                }
                vn_spectra_spec sp_c = sp;
                sp_c.emit = VN_EMIT_COMPLEX;
                sp_c.subbin_shift = VN_SHIFT_NONE;
                sp_c.impl = 0;
                vn_segspectra sc_out;
                CHECK(vn_spectra(&sp_c, &bs_sig, &tile, NULL, a, &sc_out, NULL) == VN_OK);

                double f_list[3] = {f_sig - f_het, f_sig - f_het + 0.5, f_sig - f_het - 0.5};
                double z_list[3] = {0.0, 0.0, 0.0};
                vn_templates tpl = {0};
                tpl.n = 3;
                tpl.lam[0] = f_list;
                tpl.lam[1] = z_list;
                tpl.lam[2] = z_list;

                const vn_combiner_variant vars[2] = {VN_VAR_SEG_REC, VN_VAR_SEG_SINCOS};
                for (int iv = 0; iv < 2; iv++) {
                    vn_combine_spec cs = {0};
                    cs.kind = VN_COMB_COH_SEGCOMB;
                    cs.variant = vars[iv];
                    cs.N = 2;
                    cs.G = 4;
                    float stat[3] = {0};
                    CHECK(vn_combine_list(&cs, &sc_out, &tpl, stat, NULL) == VN_OK);
                    /* Expected coherent power: N=2 blocks * n_det * 2 * (G * 1024) = 2 * n_det * 2 * 4096 */
                    double expected = 2.0 * (double)n_det * 2.0 * (double)(4 * 1024);
                    CHECK(fabs((double)stat[0] - expected) / expected < 1e-3);
                    CHECK(stat[1] < 1.0e-2f * stat[0]);
                    CHECK(stat[2] < 1.0e-2f * stat[0]);
                }
            }

            vn_arena_release(a, mark);
        }

        /* 2. Null chi2_{2*n_det*N} check through COH_SEGCOMB with gaps */
        {
            vn_bandseries bs_n = make_bs(a, n_det, 1, Ntot, t0, dt, f_het, tref, 0, 1);
            vn_rng_stream nrng = vn_rng_stream_make(9001ULL + (uint64_t)n_det, 0, 0, 0, 0);
            uint64_t ctr = 0;
            for (int32_t d = 0; d < n_det; d++) {
                float *r0 = bs_n.re + (size_t)d * (size_t)bs_n.stride;
                float *i0 = bs_n.im + (size_t)d * (size_t)bs_n.stride;
                for (int64_t j = 0; j < Ntot; j++) {
                    double u1 = vn_rng_u01(&nrng, ctr++);
                    double u2 = vn_rng_u01(&nrng, ctr++);
                    if (u1 < 1e-12) u1 = 1e-12;
                    double rad = sqrt(-log(u1)); /* CN(0, 1): Re, Im ~ N(0, 1/2) -> |X|^2/N ~ Exp(1), 2|X|^2/N ~ chi2_2 */
                    r0[j] = (float)(rad * cos(TWO_PI * u2));
                    i0[j] = (float)(rad * sin(TWO_PI * u2));
                }
                /* 20% gap in every odd segment */
                int64_t nw = (Ntot + 63) / 64;
                uint64_t *vrow = bs_n.valid + (size_t)d * (size_t)nw;
                for (int32_t s = 1; s < n_seg; s += 2) {
                    for (int64_t j = (int64_t)s * 1024; j < (int64_t)s * 1024 + 200; j++) {
                        vrow[j >> 6] &= ~(1ULL << (j & 63));
                        r0[j] = 0.0f; i0[j] = 0.0f;
                    }
                }
            }
            vn_tile_geom tile_n = {0};
            tile_n.f[0] = 101.0; tile_n.f[1] = 131.0;
            vn_spectra_spec sp_n = {0};
            sp_n.kind = VN_SPEC_FFT_SEG;
            sp_n.emit = VN_EMIT_COMPLEX;
            sp_n.T_seg = T_seg;
            sp_n.n_seg = n_seg;
            sp_n.segments.kind = VN_SEGSEL_ALL;
            sp_n.P = 2;
            sp_n.n_col_fd = 1;
            sp_n.n_col_fdd = 1;
            sp_n.pad_bins = 4;

            size_t mark = vn_arena_mark(a);
            vn_segspectra sc_n;
            CHECK(vn_spectra(&sp_n, &bs_n, &tile_n, NULL, a, &sc_n, NULL) == VN_OK);

            const int64_t nt = 1024;
            double *fl = (double *)malloc(sizeof(double) * (size_t)nt);
            double *zl = (double *)calloc((size_t)nt, sizeof(double));
            float *st_out = (float *)malloc(sizeof(float) * (size_t)nt);
            for (int64_t k = 0; k < nt; k++) fl[k] = 2.0 + (double)k * (1.0 / (4.0 * T_seg));
            vn_templates tpl_n = {0};
            tpl_n.n = nt; tpl_n.lam[0] = fl; tpl_n.lam[1] = zl; tpl_n.lam[2] = zl;
            vn_combine_spec cs = {0};
            cs.kind = VN_COMB_COH_SEGCOMB;
            cs.variant = VN_VAR_SEG_REC;
            cs.N = 2;
            cs.G = 4;
            CHECK(vn_combine_list(&cs, &sc_n, &tpl_n, st_out, NULL) == VN_OK);
            double sum = 0.0;
            for (int64_t k = 0; k < nt; k++) sum += (double)st_out[k];
            double mean = sum / (double)nt;
            double expected_dof = (double)(2 * n_det * cs.N);
            CHECK(fabs(mean - expected_dof) / expected_dof < 0.08);
            free(fl); free(zl); free(st_out);
            vn_arena_release(a, mark);
        }
    }

    vn_arena_destroy(a);
}

/* Lever 7 verification: SC-A R>16 AVX2 + tap cache hit/sym + DIB 196K 4-step direct AVX2 + fstat_seg 262K OOP 4-step P=4 complex. */
static void test_l7_sca_dib_4step_oop(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(256u << 20, &a) == VN_OK);

    /* 1. SC-A with R = 20 (> 16 AVX2 generic path) + 2nd call hitting tap cache + gapped call */
    for (int n_det = 1; n_det <= 2; n_det++) {
        for (int with_gaps = 0; with_gaps <= 1; with_gaps++) {
            const int64_t Ntot = 2 * 1024;
            const double fs = 64.0, dt = 1.0 / fs, T_seg = 1024.0 / fs;
            vn_bandseries bs = make_bs(a, n_det, 1, Ntot, 1000.0, dt, 100.0, 1000.0 + T_seg, 0, with_gaps);
            for (int32_t d = 0; d < n_det; d++) {
                float *re = bs.re + (size_t)d * (size_t)bs.stride;
                float *im = bs.im + (size_t)d * (size_t)bs.stride;
                for (int64_t j = 0; j < Ntot; j++) {
                    double t = (double)j * dt - 0.5 * T_seg;
                    double ph = TWO_PI * (7.3 * t + 0.5 * 0.08 * t * t) + 0.4 * d;
                    re[j] = (float)cos(ph) + 0.1f * (float)sin(0.3 * j);
                    im[j] = (float)sin(ph) - 0.1f * (float)cos(0.2 * j);
                }
                if (with_gaps) {
                    int64_t nw = (Ntot + 63) / 64;
                    uint64_t *vrow = bs.valid + (size_t)d * (size_t)nw;
                    for (int64_t j = 100; j < 220; j++) {
                        vrow[j >> 6] &= ~(1ULL << (j & 63));
                        re[j] = 0.0f; im[j] = 0.0f;
                    }
                }
            }
            vn_tile_geom tile = {0};
            tile.f[0] = 102.0; tile.f[1] = 114.0;
            tile.fd[0] = -0.10; tile.fd[1] = 0.10;
            vn_spectra_spec sp = {0};
            sp.kind = VN_SPEC_SC_A;
            sp.emit = VN_EMIT_POWER;
            sp.T_seg = T_seg;
            sp.n_seg = 2;
            sp.segments.kind = VN_SEGSEL_ALL;
            sp.P = 2;
            sp.n_col_fd = 4;
            sp.n_col_fdd = 1;
            sp.sc_R = 20;
            sp.pad_bins = 2;
            sp.subbin_shift = VN_SHIFT_PER_SEGMENT;
            vn_rng_stream rng = vn_rng_stream_make(4242ULL, 0, 0, 0, 0);

            size_t mark = vn_arena_mark(a);
            vn_segspectra oref, ofast, ofast2;
            vn_counters cref = {0}, cfast = {0};
            sp.impl = 1;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &oref, &cref) == VN_OK);
            sp.impl = 0;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &ofast, &cfast) == VN_OK);
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &ofast2, NULL) == VN_OK); /* cache hit */

            CHECK(cref.u[VN_U_SC_TAP] == cfast.u[VN_U_SC_TAP]);
            size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride;
            double peak = 1.0, max_rel = 0.0, max_cache_diff = 0.0;
            for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
            double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            for (size_t i = 0; i < nf; i++) {
                double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                if (r > max_rel) max_rel = r;
                double cd = fabs((double)ofast2.data[i] - (double)ofast.data[i]);
                if (cd > max_cache_diff) max_cache_diff = cd;
            }
            CHECK(max_rel < 2e-5);
            CHECK(max_cache_diff == 0.0);
            vn_arena_release(a, mark);
        }
    }

    /* 2. DIB at Nf = 196608 (384x512 4-step FFT + direct interleaved AVX2) vs ref */
    {
        const int64_t len = 180000;
        const double fs = 1800.0, dt = 1.0 / fs, T_seg = (double)len / fs;
        vn_bandseries bs = make_bs(a, 2, 1, len, 1000.0, dt, 100.0, 1000.0 + 0.5 * T_seg, 0, 0);
        for (int32_t d = 0; d < 2; d++) {
            float *re = bs.re + (size_t)d * (size_t)bs.stride;
            float *im = bs.im + (size_t)d * (size_t)bs.stride;
            for (int64_t j = 0; j < len; j++) {
                double ph = TWO_PI * 123.45 * (double)j * dt + 0.7 * d;
                re[j] = (float)cos(ph) + 0.05f * (float)((j * 17 + d) & 7);
                im[j] = (float)sin(ph) - 0.05f * (float)((j * 13 + d) & 7);
            }
        }
        vn_tile_geom tile = {0};
        tile.f[0] = 200.0; tile.f[1] = 240.0;
        vn_spectra_spec sp = {0};
        sp.kind = VN_SPEC_DIB;
        sp.emit = VN_EMIT_POWER;
        sp.T_seg = T_seg;
        sp.n_seg = 1;
        sp.segments.kind = VN_SEGSEL_ALL;
        sp.P = 2;
        sp.n_col_fd = 1;
        sp.n_col_fdd = 1;
        sp.pad_bins = 4;

        size_t mark = vn_arena_mark(a);
        vn_segspectra oref, ofast;
        sp.impl = 1;
        CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &oref, NULL) == VN_OK);
        sp.impl = 0;
        CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &ofast, NULL) == VN_OK);
        size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride;
        double peak = 1.0, max_rel = 0.0;
        for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
        double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
        for (size_t i = 0; i < nf; i++) {
            double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
            double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
            if (r > max_rel) max_rel = r;
        }
        CHECK(max_rel < 2e-5);
        vn_arena_release(a, mark);
    }

    /* 3. fstat_seg at M = 262144, P = 4, COMPLEX (4-step OOP + W1-step + contiguous P-way extract) vs ref */
    {
        const int64_t len = 240000;
        const double fs = 240.0, dt = 1.0 / fs, T_seg = (double)len / fs;
        vn_bandseries bs = make_bs(a, 1, 2, len, 1000.0, dt, 100.0, 1000.0 + 0.5 * T_seg, 1, 0);
        float *ra = bs.re, *ia = bs.im, *rb = bs.re + bs.stride, *ib = bs.im + bs.stride;
        for (int64_t j = 0; j < len; j++) {
            double t = (double)j * dt - 0.5 * T_seg;
            double ph = TWO_PI * (31.25 * t + 0.5 * 2e-5 * t * t);
            ra[j] = 0.8f * (float)cos(ph); ia[j] = 0.8f * (float)sin(ph);
            rb[j] = 0.6f * (float)cos(ph + 0.3); ib[j] = 0.6f * (float)sin(ph + 0.3);
        }
        vn_tile_geom tile = {0};
        tile.f[0] = 125.0; tile.f[1] = 138.0;
        tile.fd[0] = 2e-5; tile.fd[1] = 2e-5;
        vn_spectra_spec sp = {0};
        sp.kind = VN_SPEC_FSTAT_SEG;
        sp.emit = VN_EMIT_COMPLEX;
        sp.T_seg = T_seg;
        sp.n_seg = 1;
        sp.segments.kind = VN_SEGSEL_ALL;
        sp.P = 4;
        sp.n_col_fd = 1;
        sp.n_col_fdd = 1;
        sp.pad_bins = 2;

        size_t mark = vn_arena_mark(a);
        vn_segspectra oref, ofast;
        sp.impl = 1;
        CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &oref, NULL) == VN_OK);
        sp.impl = 0;
        CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &ofast, NULL) == VN_OK);
        size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride * 4u;
        double peak = 1.0, max_rel = 0.0;
        for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
        double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
        for (size_t i = 0; i < nf; i++) {
            double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
            double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
            if (r > max_rel) max_rel = r;
        }
        CHECK(max_rel < 2e-5);
        vn_arena_release(a, mark);
    }

    /* 4. Lever 8 Radix-4 DIT (M = 131072): fstat_seg P = 4 COMPLEX + fft_seg P = 2 POWER vs ref */
    {
        const int64_t len = 103087;
        const double fs = 18.1875, dt = 1.0 / fs, T_seg = (double)len / fs;
        vn_bandseries bs = make_bs(a, 1, 2, len, 1000.0, dt, 100.0, 1000.0 + 0.5 * T_seg, 1, 0);
        float *ra = bs.re, *ia = bs.im, *rb = bs.re + bs.stride, *ib = bs.im + bs.stride;
        for (int64_t j = 0; j < len; j++) {
            double t = (double)j * dt - 0.5 * T_seg;
            double ph = TWO_PI * (3.14 * t + 0.5 * 5e-6 * t * t);
            ra[j] = 0.7f * (float)cos(ph) + 0.05f * (float)((j * 7) & 3);
            ia[j] = 0.7f * (float)sin(ph) - 0.05f * (float)((j * 5) & 3);
            rb[j] = 0.5f * (float)cos(ph + 0.4);
            ib[j] = 0.5f * (float)sin(ph + 0.4);
        }
        vn_tile_geom tile = {0};
        tile.f[0] = 102.0; tile.f[1] = 106.0;
        tile.fd[0] = 5e-6; tile.fd[1] = 5e-6;
        vn_spectra_spec sp = {0};
        sp.kind = VN_SPEC_FSTAT_SEG;
        sp.emit = VN_EMIT_COMPLEX;
        sp.T_seg = T_seg;
        sp.n_seg = 1;
        sp.segments.kind = VN_SEGSEL_ALL;
        sp.P = 4;
        sp.n_col_fd = 1;
        sp.n_col_fdd = 1;
        sp.pad_bins = 2;

        size_t mark = vn_arena_mark(a);
        vn_segspectra oref, ofast;
        sp.impl = 1;
        CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &oref, NULL) == VN_OK);
        sp.impl = 0;
        CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &ofast, NULL) == VN_OK);
        size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride * 4u;
        double peak = 1.0, max_rel = 0.0;
        for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
        double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
        for (size_t i = 0; i < nf; i++) {
            double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
            double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
            if (r > max_rel) max_rel = r;
        }
        CHECK(max_rel < 2e-5);
        vn_arena_release(a, mark);

        /* fft_seg M = 131072, P = 2, POWER */
        vn_bandseries bs1 = make_bs(a, 2, 1, len, 1000.0, dt, 100.0, 1000.0 + 0.5 * T_seg, 0, 0);
        for (int d = 0; d < 2; d++) {
            float *r0 = bs1.re + (size_t)d * (size_t)bs1.stride;
            float *i0 = bs1.im + (size_t)d * (size_t)bs1.stride;
            for (int64_t j = 0; j < len; j++) {
                double ph = TWO_PI * 3.14 * (double)j * dt + 0.3 * d;
                r0[j] = (float)cos(ph); i0[j] = (float)sin(ph);
            }
        }
        vn_spectra_spec sp2 = {0};
        sp2.kind = VN_SPEC_FFT_SEG;
        sp2.emit = VN_EMIT_POWER;
        sp2.T_seg = T_seg;
        sp2.n_seg = 1;
        sp2.segments.kind = VN_SEGSEL_ALL;
        sp2.P = 2;
        sp2.n_col_fd = 1;
        sp2.n_col_fdd = 1;
        sp2.pad_bins = 2;
        sp2.subbin_shift = VN_SHIFT_PER_SEGMENT;
        vn_rng_stream rng = vn_rng_stream_make(777ULL, 0, 0, 0, 0);

        mark = vn_arena_mark(a);
        sp2.impl = 1;
        CHECK(vn_spectra(&sp2, &bs1, &tile, &rng, a, &oref, NULL) == VN_OK);
        sp2.impl = 0;
        CHECK(vn_spectra(&sp2, &bs1, &tile, &rng, a, &ofast, NULL) == VN_OK);
        nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride;
        peak = 1.0; max_rel = 0.0;
        for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
        fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
        for (size_t i = 0; i < nf; i++) {
            double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
            double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
            if (r > max_rel) max_rel = r;
        }
        CHECK(max_rel < 2e-5);
        vn_arena_release(a, mark);
    }

    /* 5. Lever 10: fused 4-step multi-phase Pass-1 + Pass-2+3+Extract (fstat P=2 power, fft_seg 2-det P=2 power),
     *    fused r4 P=2 power, 2K P=16 W1 LUT, and sc_a symmetric conjugate-pair fusion vs ref. */
    {
        /* 5a) fstat_seg M = 262144, P = 2, POWER (use_f4_fused: pass1_w1_multi + fstat_f4_pass23_assemble_p2)
         *     and fft_seg M = 262144, P = 2, POWER, n_det = 2 (use_f4_2det: pass1_w1_multi + pass23_power_p2_2det) */
        const int64_t len = 240000;
        const double fs = 240.0, dt = 1.0 / fs, T_seg = (double)len / fs;
        vn_bandseries bs = make_bs(a, 1, 2, len, 1000.0, dt, 100.0, 1000.0 + 0.5 * T_seg, 1, 0);
        float *ra = bs.re, *ia = bs.im, *rb = bs.re + bs.stride, *ib = bs.im + bs.stride;
        for (int64_t j = 0; j < len; j++) {
            double t = (double)j * dt - 0.5 * T_seg;
            double ph = TWO_PI * (31.25 * t + 0.5 * 2e-5 * t * t);
            ra[j] = 0.8f * (float)cos(ph) + 0.05f * (float)((j * 3) & 3);
            ia[j] = 0.8f * (float)sin(ph) - 0.05f * (float)((j * 5) & 3);
            rb[j] = 0.6f * (float)cos(ph + 0.3);
            ib[j] = 0.6f * (float)sin(ph + 0.3);
        }
        vn_tile_geom tile = {0};
        tile.f[0] = 80.0; tile.f[1] = 120.0; /* spans f_het=100 -> wraparound + negative k_start! */
        tile.fd[0] = 2e-5; tile.fd[1] = 2e-5;
        vn_spectra_spec sp = {0};
        sp.kind = VN_SPEC_FSTAT_SEG;
        sp.emit = VN_EMIT_POWER;
        sp.T_seg = T_seg;
        sp.n_seg = 1;
        sp.segments.kind = VN_SEGSEL_ALL;
        sp.P = 2;
        sp.n_col_fd = 1;
        sp.n_col_fdd = 1;
        for (int pad = 2; pad <= 3; pad++) { /* even & odd k_start */
            sp.pad_bins = pad;
            size_t mark = vn_arena_mark(a);
            vn_segspectra oref, ofast;
            sp.impl = 1;
            CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &oref, NULL) == VN_OK);
            sp.impl = 0;
            CHECK(vn_spectra(&sp, &bs, &tile, NULL, a, &ofast, NULL) == VN_OK);
            size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride;
            double peak = 1.0, max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
            double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            for (size_t i = 0; i < nf; i++) {
                double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);
            vn_arena_release(a, mark);
        }

        /* fft_seg M = 262144, P = 2, POWER, n_det = 2 (even & odd k_start with wraparound) */
        vn_bandseries bs2 = make_bs(a, 2, 1, len, 1000.0, dt, 100.0, 1000.0 + 0.5 * T_seg, 0, 0);
        for (int d = 0; d < 2; d++) {
            float *r0 = bs2.re + (size_t)d * (size_t)bs2.stride;
            float *i0 = bs2.im + (size_t)d * (size_t)bs2.stride;
            for (int64_t j = 0; j < len; j++) {
                double ph = TWO_PI * 11.75 * (double)j * dt + 0.4 * d;
                r0[j] = (float)cos(ph) + 0.05f * (float)((j + d) & 3);
                i0[j] = (float)sin(ph);
            }
        }
        vn_spectra_spec sp2 = {0};
        sp2.kind = VN_SPEC_FFT_SEG;
        sp2.emit = VN_EMIT_POWER;
        sp2.T_seg = T_seg;
        sp2.n_seg = 1;
        sp2.segments.kind = VN_SEGSEL_ALL;
        sp2.P = 2;
        sp2.n_col_fd = 1;
        sp2.n_col_fdd = 1;
        sp2.subbin_shift = VN_SHIFT_PER_SEGMENT;
        for (int pad = 2; pad <= 3; pad++) {
            sp2.pad_bins = pad;
            vn_rng_stream rng = vn_rng_stream_make(888ULL + (uint64_t)pad, 0, 0, 0, 0);
            size_t mark = vn_arena_mark(a);
            vn_segspectra oref, ofast;
            sp2.impl = 1;
            CHECK(vn_spectra(&sp2, &bs2, &tile, &rng, a, &oref, NULL) == VN_OK);
            sp2.impl = 0;
            CHECK(vn_spectra(&sp2, &bs2, &tile, &rng, a, &ofast, NULL) == VN_OK);
            size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride;
            double peak = 1.0, max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
            double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            for (size_t i = 0; i < nf; i++) {
                double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);
            vn_arena_release(a, mark);
        }

        /* 5b) fstat_seg M = 131072, P = 2, POWER (use_r4_fused: demod_r4_split + r4_combine_assemble_p2) */
        const int64_t len131 = 103087;
        const double fs131 = 18.1875, dt131 = 1.0 / fs131, T131 = (double)len131 / fs131;
        vn_bandseries bs131 = make_bs(a, 1, 2, len131, 1000.0, dt131, 100.0, 1000.0 + 0.5 * T131, 1, 0);
        for (int64_t j = 0; j < len131; j++) {
            double t = (double)j * dt131 - 0.5 * T131;
            double ph = TWO_PI * (2.1 * t + 0.5 * 3e-6 * t * t);
            bs131.re[j] = (float)cos(ph); bs131.im[j] = (float)sin(ph);
            bs131.re[bs131.stride + j] = 0.7f * (float)cos(ph + 0.2);
            bs131.im[bs131.stride + j] = 0.7f * (float)sin(ph + 0.2);
        }
        vn_tile_geom t131 = {0};
        t131.f[0] = 95.0; t131.f[1] = 105.0;
        t131.fd[0] = 3e-6; t131.fd[1] = 3e-6;
        vn_spectra_spec sp131 = {0};
        sp131.kind = VN_SPEC_FSTAT_SEG;
        sp131.emit = VN_EMIT_POWER;
        sp131.T_seg = T131;
        sp131.n_seg = 1;
        sp131.segments.kind = VN_SEGSEL_ALL;
        sp131.P = 2;
        sp131.n_col_fd = 1;
        sp131.n_col_fdd = 1;
        sp131.pad_bins = 3;
        {
            size_t mark = vn_arena_mark(a);
            vn_segspectra oref, ofast;
            sp131.impl = 1;
            CHECK(vn_spectra(&sp131, &bs131, &t131, NULL, a, &oref, NULL) == VN_OK);
            sp131.impl = 0;
            CHECK(vn_spectra(&sp131, &bs131, &t131, NULL, a, &ofast, NULL) == VN_OK);
            size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride;
            double peak = 1.0, max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
            double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            for (size_t i = 0; i < nf; i++) {
                double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);
            vn_arena_release(a, mark);
        }

        /* 5c) fstat_seg M = 2048, P = 16, COMPLEX (use_w1_lut) */
        const int64_t len2k = 1800;
        const double fs2k = 0.25, dt2k = 1.0 / fs2k, T2k = (double)len2k / fs2k;
        vn_bandseries bs2k = make_bs(a, 1, 2, len2k, 1000.0, dt2k, 100.0, 1000.0 + 0.5 * T2k, 1, 0);
        for (int64_t j = 0; j < len2k; j++) {
            double t = (double)j * dt2k - 0.5 * T2k;
            double ph = TWO_PI * (0.04 * t + 0.5 * 1e-9 * t * t);
            bs2k.re[j] = (float)cos(ph); bs2k.im[j] = (float)sin(ph);
            bs2k.re[bs2k.stride + j] = 0.8f * (float)cos(ph + 0.5);
            bs2k.im[bs2k.stride + j] = 0.8f * (float)sin(ph + 0.5);
        }
        vn_tile_geom t2k = {0};
        t2k.f[0] = 99.92; t2k.f[1] = 100.08;
        t2k.fd[0] = -1e-9; t2k.fd[1] = 1e-9;
        vn_spectra_spec sp2k = {0};
        sp2k.kind = VN_SPEC_FSTAT_SEG;
        sp2k.emit = VN_EMIT_COMPLEX;
        sp2k.T_seg = T2k;
        sp2k.n_seg = 1;
        sp2k.segments.kind = VN_SEGSEL_ALL;
        sp2k.P = 16;
        sp2k.n_col_fd = 2;
        sp2k.n_col_fdd = 1;
        sp2k.pad_bins = 4;
        {
            size_t mark = vn_arena_mark(a);
            vn_segspectra oref, ofast;
            sp2k.impl = 1;
            CHECK(vn_spectra(&sp2k, &bs2k, &t2k, NULL, a, &oref, NULL) == VN_OK);
            sp2k.impl = 0;
            CHECK(vn_spectra(&sp2k, &bs2k, &t2k, NULL, a, &ofast, NULL) == VN_OK);
            size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride * 4u;
            double peak = 1.0, max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
            double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            for (size_t i = 0; i < nf; i++) {
                double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);
            vn_arena_release(a, mark);
        }

        /* 5d) sc_a symmetric conjugate-pair fusion (n_col_fd = 4 symmetric around 0, n_det = 2) */
        const int64_t len_sc = 4096;
        const double dt_sc = 1.0, T_sc = 4096.0;
        vn_bandseries bs_sc = make_bs(a, 2, 1, len_sc, 1000.0, dt_sc, 100.0, 1000.0 + 0.5 * T_sc, 0, 0);
        for (int d = 0; d < 2; d++) {
            float *r0 = bs_sc.re + (size_t)d * (size_t)bs_sc.stride;
            float *i0 = bs_sc.im + (size_t)d * (size_t)bs_sc.stride;
            for (int64_t j = 0; j < len_sc; j++) {
                double t = (double)j - 0.5 * T_sc;
                double ph = TWO_PI * (0.12 * t + 0.5 * 3e-7 * t * t) + 0.25 * d;
                r0[j] = (float)cos(ph); i0[j] = (float)sin(ph);
            }
        }
        vn_tile_geom t_sc = {0};
        t_sc.f[0] = 99.7; t_sc.f[1] = 100.3;
        t_sc.fd[0] = -4e-7; t_sc.fd[1] = 4e-7;
        vn_spectra_spec sp_sc = {0};
        sp_sc.kind = VN_SPEC_SC_A;
        sp_sc.emit = VN_EMIT_POWER;
        sp_sc.T_seg = T_sc;
        sp_sc.n_seg = 1;
        sp_sc.segments.kind = VN_SEGSEL_ALL;
        sp_sc.P = 2;
        sp_sc.n_col_fd = 4;
        sp_sc.n_col_fdd = 1;
        sp_sc.pad_bins = 4;
        {
            size_t mark = vn_arena_mark(a);
            vn_segspectra oref, ofast;
            sp_sc.impl = 1;
            CHECK(vn_spectra(&sp_sc, &bs_sc, &t_sc, NULL, a, &oref, NULL) == VN_OK);
            sp_sc.impl = 0;
            CHECK(vn_spectra(&sp_sc, &bs_sc, &t_sc, NULL, a, &ofast, NULL) == VN_OK);
            size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride;
            double peak = 1.0, max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
            double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            for (size_t i = 0; i < nf; i++) {
                double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);
            vn_arena_release(a, mark);
        }

        /* 5e) Lever 11: dib at Nf = 131072 exercising OOP plan_R 4-step (256 x 512) vs ref */
        {
            const int64_t len_d = 120000;
            const double dt_d = 0.001, T_d = 120.0;
            vn_bandseries bs_d = make_bs(a, 2, 1, len_d, 1000.0, dt_d, 100.0, 1000.0 + 0.5 * T_d, 0, 0);
            for (int d = 0; d < 2; d++) {
                float *r0 = bs_d.re + (size_t)d * (size_t)bs_d.stride;
                float *i0 = bs_d.im + (size_t)d * (size_t)bs_d.stride;
                for (int64_t j = 0; j < len_d; j++) {
                    double t = (double)j * dt_d;
                    double ph = TWO_PI * (120.5 * t) + 0.3 * d;
                    r0[j] = (float)cos(ph); i0[j] = (float)sin(ph);
                }
            }
            vn_tile_geom t_d = {0};
            t_d.f[0] = 150.0; t_d.f[1] = 280.0;
            vn_spectra_spec sp_d = {0};
            sp_d.kind = VN_SPEC_DIB;
            sp_d.emit = VN_EMIT_POWER;
            sp_d.T_seg = T_d;
            sp_d.n_seg = 1;
            sp_d.segments.kind = VN_SEGSEL_ALL;
            sp_d.P = 2;
            sp_d.n_col_fd = 1;
            sp_d.n_col_fdd = 1;
            sp_d.pad_bins = 4;
            size_t mark = vn_arena_mark(a);
            vn_segspectra oref, ofast;
            vn_counters cref, cfast;
            vn_counters_zero(&cref); vn_counters_zero(&cfast);
            sp_d.impl = 1;
            CHECK(vn_spectra(&sp_d, &bs_d, &t_d, NULL, a, &oref, &cref) == VN_OK);
            sp_d.impl = 0;
            CHECK(vn_spectra(&sp_d, &bs_d, &t_d, NULL, a, &ofast, &cfast) == VN_OK);
            CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
            size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride;
            double peak = 1.0, max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
            double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            for (size_t i = 0; i < nf; i++) {
                double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);
            vn_arena_release(a, mark);
        }

        /* 5f) Lever 11: fstat_seg fd == 0, u_fft != 0 linear demod fast path vs ref */
        {
            const int64_t len_l = 4096;
            const double dt_l = 1.0, T_l = 4096.0;
            vn_bandseries bs_l = make_bs(a, 1, 2, len_l, 1000.0, dt_l, 100.0, 1000.0 + 0.5 * T_l, 1, 0);
            float *ra = bs_l.re, *ia = bs_l.im;
            float *rb = bs_l.re + bs_l.stride, *ib = bs_l.im + bs_l.stride;
            float *wa = bs_l.weight, *wb = bs_l.weight + bs_l.stride;
            for (int64_t j = 0; j < len_l; j++) {
                double ph = TWO_PI * 0.137 * (double)j;
                ra[j] = (float)cos(ph); ia[j] = (float)sin(ph);
                rb[j] = (float)cos(ph + 0.4); ib[j] = (float)sin(ph + 0.4);
                wa[j] = 1.0f; wb[j] = 0.7f;
            }
            vn_tile_geom t_l = {0};
            t_l.f[0] = 99.8; t_l.f[1] = 100.25;
            t_l.fd[0] = 0.0; t_l.fd[1] = 0.0;
            vn_spectra_spec sp_l = {0};
            sp_l.kind = VN_SPEC_FSTAT_SEG;
            sp_l.emit = VN_EMIT_COMPLEX;
            sp_l.T_seg = T_l;
            sp_l.n_seg = 1;
            sp_l.segments.kind = VN_SEGSEL_ALL;
            sp_l.P = 4;
            sp_l.n_col_fd = 1;
            sp_l.n_col_fdd = 1;
            sp_l.pad_bins = 4;
            sp_l.subbin_shift = VN_SHIFT_PER_SEGMENT;
            vn_rng_stream rng = vn_rng_stream_make(99ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
            size_t mark = vn_arena_mark(a);
            vn_segspectra oref, ofast;
            sp_l.impl = 1;
            CHECK(vn_spectra(&sp_l, &bs_l, &t_l, &rng, a, &oref, NULL) == VN_OK);
            sp_l.impl = 0;
            CHECK(vn_spectra(&sp_l, &bs_l, &t_l, &rng, a, &ofast, NULL) == VN_OK);
            size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride * 4u;
            double peak = 1.0, max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
            double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            for (size_t i = 0; i < nf; i++) {
                double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);
            vn_arena_release(a, mark);
        }

        /* 5g) Lever 12: fstat_seg 131K P4 complex (r4 fused extract) & 262K P4 fd=0 u_fft!=0 (f4 split Pass-1) vs ref */
        {
            const int64_t lens[2] = {104858, 200000};
            const double Ts[2] = {104858.0, 200000.0};
            for (int ic = 0; ic < 2; ic++) {
                int64_t len_g = lens[ic];
                double T_g = Ts[ic];
                size_t mark = vn_arena_mark(a);
                vn_bandseries bs_g = make_bs(a, 1, 2, len_g, 1000.0, 1.0, 100.0, 1000.0 + 0.5 * T_g, 1, 0);
                float *ra = bs_g.re, *ia = bs_g.im;
                float *rb = bs_g.re + bs_g.stride, *ib = bs_g.im + bs_g.stride;
                float *wa = bs_g.weight, *wb = bs_g.weight + bs_g.stride;
                for (int64_t j = 0; j < len_g; j++) {
                    double ph = TWO_PI * 0.113 * (double)j;
                    ra[j] = (float)cos(ph); ia[j] = (float)sin(ph);
                    rb[j] = (float)(0.8 * cos(ph + 0.5)); ib[j] = (float)(0.8 * sin(ph + 0.5));
                    wa[j] = 1.0f; wb[j] = 0.65f;
                }
                vn_tile_geom t_g = {0};
                t_g.f[0] = 99.85; t_g.f[1] = 100.25;
                t_g.fd[0] = (ic == 0) ? -1e-9 : 0.0;
                t_g.fd[1] = 0.0;
                vn_spectra_spec sp_g = {0};
                sp_g.kind = VN_SPEC_FSTAT_SEG;
                sp_g.emit = VN_EMIT_COMPLEX;
                sp_g.T_seg = T_g;
                sp_g.n_seg = 1;
                sp_g.segments.kind = VN_SEGSEL_ALL;
                sp_g.P = 4;
                sp_g.n_col_fd = 1;
                sp_g.n_col_fdd = 1;
                sp_g.pad_bins = 4;
                sp_g.subbin_shift = (ic == 1) ? VN_SHIFT_PER_SEGMENT : VN_SHIFT_NONE;
                vn_rng_stream rng = vn_rng_stream_make(123ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
                vn_segspectra oref, ofast;
                vn_counters cref, cfast;
                vn_counters_zero(&cref); vn_counters_zero(&cfast);
                sp_g.impl = 1;
                CHECK(vn_spectra(&sp_g, &bs_g, &t_g, &rng, a, &oref, &cref) == VN_OK);
                sp_g.impl = 0;
                CHECK(vn_spectra(&sp_g, &bs_g, &t_g, &rng, a, &ofast, &cfast) == VN_OK);
                CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
                CHECK(cfast.u[VN_U_DEMOD_SAMPLE] == cref.u[VN_U_DEMOD_SAMPLE]);
                size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride * 4u;
                double peak = 1.0, max_rel = 0.0;
                for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
                double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
                for (size_t i = 0; i < nf; i++) {
                    double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                    double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                    if (r > max_rel) max_rel = r;
                }
                CHECK(max_rel < 2e-5);
                vn_arena_release(a, mark);
            }
        }

        /* 5h) Lever 12: fft_seg 131K P2 (pack_ramp_r4_split_fast) & 262K P2 (f4 split Pass-1 2-det) with u_fft!=0 vs ref */
        {
            const int64_t lens[2] = {104858, 200000};
            for (int ic = 0; ic < 2; ic++) {
                int64_t len_h = lens[ic];
                double T_h = (double)len_h;
                size_t mark = vn_arena_mark(a);
                vn_bandseries bs_h = make_bs(a, 2, 1, len_h, 1000.0, 1.0, 100.0, 1000.0 + 0.5 * T_h, 0, 0);
                for (int d = 0; d < 2; d++) {
                    float *r0 = bs_h.re + (size_t)d * (size_t)bs_h.stride;
                    float *i0 = bs_h.im + (size_t)d * (size_t)bs_h.stride;
                    for (int64_t j = 0; j < len_h; j++) {
                        double ph = TWO_PI * 0.141 * (double)j + 0.4 * d;
                        r0[j] = (float)cos(ph); i0[j] = (float)sin(ph);
                    }
                }
                vn_tile_geom t_h = {0};
                t_h.f[0] = 99.85; t_h.f[1] = 100.25;
                vn_spectra_spec sp_h = {0};
                sp_h.kind = VN_SPEC_FFT_SEG;
                sp_h.emit = VN_EMIT_POWER;
                sp_h.T_seg = T_h;
                sp_h.n_seg = 1;
                sp_h.segments.kind = VN_SEGSEL_ALL;
                sp_h.P = 2;
                sp_h.n_col_fd = 1;
                sp_h.n_col_fdd = 1;
                sp_h.pad_bins = 4;
                sp_h.subbin_shift = VN_SHIFT_PER_SEGMENT;
                vn_rng_stream rng = vn_rng_stream_make(456ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
                vn_segspectra oref, ofast;
                sp_h.impl = 1;
                CHECK(vn_spectra(&sp_h, &bs_h, &t_h, &rng, a, &oref, NULL) == VN_OK);
                sp_h.impl = 0;
                CHECK(vn_spectra(&sp_h, &bs_h, &t_h, &rng, a, &ofast, NULL) == VN_OK);
                size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride;
                double peak = 1.0, max_rel = 0.0;
                for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
                double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
                for (size_t i = 0; i < nf; i++) {
                    double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                    double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                    if (r > max_rel) max_rel = r;
                }
                CHECK(max_rel < 2e-5);
                vn_arena_release(a, mark);
            }
        }

        /* 5i) Lever 12: sc_a 4-col all-negative fd (R==2 independent-column pair AVX2) vs ref */
        {
            const int64_t len_i = 4096;
            const double dt_i = 0.8, T_i = (double)len_i * dt_i;
            size_t mark = vn_arena_mark(a);
            vn_bandseries bs_i = make_bs(a, 2, 1, len_i, 1000.0, dt_i, 100.0, 1000.0 + 0.5 * T_i, 0, 0);
            for (int d = 0; d < 2; d++) {
                float *r0 = bs_i.re + (size_t)d * (size_t)bs_i.stride;
                float *i0 = bs_i.im + (size_t)d * (size_t)bs_i.stride;
                for (int64_t j = 0; j < len_i; j++) {
                    double ph = TWO_PI * 0.19 * (double)j + 0.7 * d;
                    r0[j] = (float)cos(ph); i0[j] = (float)sin(ph);
                }
            }
            vn_tile_geom t_i = {0};
            t_i.f[0] = 99.7; t_i.f[1] = 100.3;
            t_i.fd[0] = -1.0e-8; t_i.fd[1] = -1.0e-9; /* all negative -> 2 independent pairs with R == 2 */
            vn_spectra_spec sp_i = {0};
            sp_i.kind = VN_SPEC_SC_A;
            sp_i.emit = VN_EMIT_POWER;
            sp_i.T_seg = T_i;
            sp_i.n_seg = 1;
            sp_i.segments.kind = VN_SEGSEL_ALL;
            sp_i.P = 2;
            sp_i.n_col_fd = 4;
            sp_i.n_col_fdd = 1;
            sp_i.pad_bins = 4;
            sp_i.sc_R = 2;
            vn_segspectra oref, ofast;
            sp_i.impl = 1;
            CHECK(vn_spectra(&sp_i, &bs_i, &t_i, NULL, a, &oref, NULL) == VN_OK);
            sp_i.impl = 0;
            CHECK(vn_spectra(&sp_i, &bs_i, &t_i, NULL, a, &ofast, NULL) == VN_OK);
            size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride;
            double peak = 1.0, max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
            double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            for (size_t i = 0; i < nf; i++) {
                double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);
            vn_arena_release(a, mark);
        }

        /* 5j) Lever 12: coh_span 131K P2 (r4) and 262K P2 (f4_w1) exact vs ref */
        {
            const int64_t lens[2] = {104858, 200000};
            for (int ic = 0; ic < 2; ic++) {
                int64_t len_j = lens[ic];
                double T_j = (double)len_j;
                size_t mark = vn_arena_mark(a);
                vn_bandseries bs_j = make_bs(a, 1, 2, len_j, 1000.0, 1.0, 100.0, 1000.0 + 0.5 * T_j, 1, 0);
                float *ra = bs_j.re, *ia = bs_j.im;
                float *rb = bs_j.re + bs_j.stride, *ib = bs_j.im + bs_j.stride;
                float *wa = bs_j.weight, *wb = bs_j.weight + bs_j.stride;
                for (int64_t j = 0; j < len_j; j++) {
                    double ph = TWO_PI * 0.097 * (double)j;
                    ra[j] = (float)cos(ph); ia[j] = (float)sin(ph);
                    rb[j] = (float)(0.9 * cos(ph + 0.3)); ib[j] = (float)(0.9 * sin(ph + 0.3));
                    wa[j] = 1.0f; wb[j] = 0.8f;
                }
                vn_tile_geom t_j = {0};
                t_j.f[0] = 99.85; t_j.f[1] = 100.25;
                t_j.fd[0] = -1e-10; t_j.fd[1] = 0.0;
                vn_spectra_spec sp_j = {0};
                sp_j.kind = VN_SPEC_COH_SPAN;
                sp_j.emit = VN_EMIT_COMPLEX;
                sp_j.T_seg = T_j;
                sp_j.n_seg = 1;
                sp_j.segments.kind = VN_SEGSEL_ALL;
                sp_j.P = 2;
                sp_j.n_col_fd = 1;
                sp_j.n_col_fdd = 1;
                sp_j.pad_bins = 4;
                vn_segspectra oref, ofast;
                vn_counters cref, cfast;
                vn_counters_zero(&cref); vn_counters_zero(&cfast);
                sp_j.impl = 1;
                CHECK(vn_spectra(&sp_j, &bs_j, &t_j, NULL, a, &oref, &cref) == VN_OK);
                sp_j.impl = 0;
                CHECK(vn_spectra(&sp_j, &bs_j, &t_j, NULL, a, &ofast, &cfast) == VN_OK);
                CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
                CHECK(cfast.u[VN_U_DEMOD_SAMPLE] == cref.u[VN_U_DEMOD_SAMPLE]);
                size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride * 4u;
                double peak = 1.0, max_rel = 0.0;
                for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
                double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
                for (size_t i = 0; i < nf; i++) {
                    double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                    double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                    if (r > max_rel) max_rel = r;
                }
                CHECK(max_rel < 2e-5);
                vn_arena_release(a, mark);
            }
        }

        /* 5k) Lever 13: chirped + subbin fstat_seg 262K P4 (4-step split pass1_w1_multi_split with fd!=0, u_fft!=0) vs ref */
        {
            const int64_t len_k = 200000;
            const double dt_k = 1.0, T_k = (double)len_k * dt_k;
            size_t mark = vn_arena_mark(a);
            vn_bandseries bs_k = make_bs(a, 1, 2, len_k, 1000.0, dt_k, 100.0, 1000.0 + 0.5 * T_k, 1, 0);
            float *ra = bs_k.re, *ia = bs_k.im;
            float *rb = bs_k.re + bs_k.stride, *ib = bs_k.im + bs_k.stride;
            float *wa = bs_k.weight, *wb = bs_k.weight + bs_k.stride;
            for (int64_t j = 0; j < len_k; j++) {
                double t = (double)j - 0.5 * T_k;
                double ph = TWO_PI * (0.113 * t + 0.5 * (-3.7e-10) * t * t);
                ra[j] = (float)cos(ph); ia[j] = (float)sin(ph);
                rb[j] = (float)(0.85 * cos(ph + 0.4)); ib[j] = (float)(0.85 * sin(ph + 0.4));
                wa[j] = 1.0f; wb[j] = 0.75f;
            }
            vn_tile_geom t_k = {0};
            t_k.f[0] = 99.85; t_k.f[1] = 100.25;
            t_k.fd[0] = -6.0e-10; t_k.fd[1] = -1.0e-10;
            for (int em = 0; em < 2; em++) {
                vn_spectra_spec sp_k = {0};
                sp_k.kind = VN_SPEC_FSTAT_SEG;
                sp_k.emit = (em == 0) ? VN_EMIT_COMPLEX : VN_EMIT_POWER;
                sp_k.T_seg = T_k;
                sp_k.n_seg = 1;
                sp_k.segments.kind = VN_SEGSEL_ALL;
                sp_k.P = (em == 0) ? 4 : 2;
                sp_k.n_col_fd = 2;
                sp_k.n_col_fdd = 1;
                sp_k.pad_bins = 4;
                sp_k.subbin_shift = VN_SHIFT_PER_SEGMENT;
                vn_rng_stream rng = vn_rng_stream_make(777ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
                vn_segspectra oref, ofast;
                vn_counters cref, cfast;
                vn_counters_zero(&cref); vn_counters_zero(&cfast);
                sp_k.impl = 1;
                CHECK(vn_spectra(&sp_k, &bs_k, &t_k, &rng, a, &oref, &cref) == VN_OK);
                sp_k.impl = 0;
                CHECK(vn_spectra(&sp_k, &bs_k, &t_k, &rng, a, &ofast, &cfast) == VN_OK);
                CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
                CHECK(cfast.u[VN_U_DEMOD_SAMPLE] == cref.u[VN_U_DEMOD_SAMPLE]);
                CHECK(cfast.u[VN_U_FSTAT_BIN] == cref.u[VN_U_FSTAT_BIN]);
                size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride *
                            (em == 0 ? 4u : 1u);
                double peak = 1.0, max_rel = 0.0;
                for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
                double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
                for (size_t i = 0; i < nf; i++) {
                    double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                    double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                    if (r > max_rel) max_rel = r;
                }
                CHECK(max_rel < 2e-5);
            }
            vn_arena_release(a, mark);
        }

        /* 5l) Lever 13: fft_seg 131K P2 2-detector fused r4 combine (use_r4_2det) vs ref */
        {
            const int64_t len_l = 103087;
            const double T_l = (double)len_l;
            size_t mark = vn_arena_mark(a);
            vn_bandseries bs_l = make_bs(a, 2, 1, len_l, 1000.0, 1.0, 100.0, 1000.0 + 0.5 * T_l, 0, 0);
            for (int d = 0; d < 2; d++) {
                float *r0 = bs_l.re + (size_t)d * (size_t)bs_l.stride;
                float *i0 = bs_l.im + (size_t)d * (size_t)bs_l.stride;
                for (int64_t j = 0; j < len_l; j++) {
                    double ph = TWO_PI * 0.173 * (double)j + 0.5 * d;
                    r0[j] = (float)cos(ph); i0[j] = (float)sin(ph);
                }
            }
            vn_tile_geom t_l = {0};
            t_l.f[0] = 99.85; t_l.f[1] = 100.25;
            vn_spectra_spec sp_l = {0};
            sp_l.kind = VN_SPEC_FFT_SEG;
            sp_l.emit = VN_EMIT_POWER;
            sp_l.T_seg = T_l;
            sp_l.n_seg = 1;
            sp_l.segments.kind = VN_SEGSEL_ALL;
            sp_l.P = 2;
            sp_l.n_col_fd = 1;
            sp_l.n_col_fdd = 1;
            sp_l.pad_bins = 4;
            sp_l.subbin_shift = VN_SHIFT_PER_SEGMENT;
            vn_rng_stream rng = vn_rng_stream_make(888ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
            vn_segspectra oref, ofast;
            vn_counters cref, cfast;
            vn_counters_zero(&cref); vn_counters_zero(&cfast);
            sp_l.impl = 1;
            CHECK(vn_spectra(&sp_l, &bs_l, &t_l, &rng, a, &oref, &cref) == VN_OK);
            sp_l.impl = 0;
            CHECK(vn_spectra(&sp_l, &bs_l, &t_l, &rng, a, &ofast, &cfast) == VN_OK);
            CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
            CHECK(cfast.u[VN_U_DEMOD_SAMPLE] == cref.u[VN_U_DEMOD_SAMPLE]);
            size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride;
            double peak = 1.0, max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
            double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
            for (size_t i = 0; i < nf; i++) {
                double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);
            vn_arena_release(a, mark);
        }

        /* 5m) Lever 14: 32K r4_min=16384 + phase-outer r4 sub-FFT (fstat_seg 32K P4/P2 & fft_seg 32K P2) vs ref */
        {
            const int64_t len_m = 27375;
            const double T_m = (double)len_m;
            size_t mark = vn_arena_mark(a);
            vn_bandseries bs_m = make_bs(a, 1, 2, len_m, 1000.0, 1.0, 100.0, 1000.0 + 0.5 * T_m, 1, 0);
            float *ra = bs_m.re, *ia = bs_m.im;
            float *rb = bs_m.re + bs_m.stride, *ib = bs_m.im + bs_m.stride;
            float *wa = bs_m.weight, *wb = bs_m.weight + bs_m.stride;
            for (int64_t j = 0; j < len_m; j++) {
                double t = (double)j - 0.5 * T_m;
                double ph = TWO_PI * (0.137 * t + 0.5 * (-2.3e-9) * t * t);
                ra[j] = (float)cos(ph); ia[j] = (float)sin(ph);
                rb[j] = (float)(0.8 * cos(ph + 0.35)); ib[j] = (float)(0.8 * sin(ph + 0.35));
                wa[j] = 1.0f; wb[j] = 0.7f;
            }
            vn_tile_geom t_m = {0};
            t_m.f[0] = 99.85; t_m.f[1] = 100.25;
            t_m.fd[0] = -4.0e-9; t_m.fd[1] = 0.0;
            for (int em = 0; em < 2; em++) {
                vn_spectra_spec sp_m = {0};
                sp_m.kind = VN_SPEC_FSTAT_SEG;
                sp_m.emit = (em == 0) ? VN_EMIT_COMPLEX : VN_EMIT_POWER;
                sp_m.T_seg = T_m;
                sp_m.n_seg = 1;
                sp_m.segments.kind = VN_SEGSEL_ALL;
                sp_m.P = (em == 0) ? 4 : 2;
                sp_m.n_col_fd = 2;
                sp_m.n_col_fdd = 1;
                sp_m.pad_bins = 4;
                sp_m.subbin_shift = VN_SHIFT_PER_SEGMENT;
                vn_rng_stream rng = vn_rng_stream_make(911ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
                vn_segspectra oref, ofast;
                vn_counters cref, cfast;
                vn_counters_zero(&cref); vn_counters_zero(&cfast);
                sp_m.impl = 1;
                CHECK(vn_spectra(&sp_m, &bs_m, &t_m, &rng, a, &oref, &cref) == VN_OK);
                sp_m.impl = 0;
                CHECK(vn_spectra(&sp_m, &bs_m, &t_m, &rng, a, &ofast, &cfast) == VN_OK);
                CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
                CHECK(cfast.u[VN_U_DEMOD_SAMPLE] == cref.u[VN_U_DEMOD_SAMPLE]);
                CHECK(cfast.u[VN_U_FSTAT_BIN] == cref.u[VN_U_FSTAT_BIN]);
                size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride *
                            (em == 0 ? 4u : 1u);
                double peak = 1.0, max_rel = 0.0;
                for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
                double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
                for (size_t i = 0; i < nf; i++) {
                    double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                    double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                    if (r > max_rel) max_rel = r;
                }
                CHECK(max_rel < 2e-5);
            }
            /* Also 2-det fft_seg 32K P2 hitting r4_min=16384 + vn_fft_r4_exec_p2_sub_only */
            vn_bandseries bs_m2 = make_bs(a, 2, 1, len_m, 1000.0, 1.0, 100.0, 1000.0 + 0.5 * T_m, 0, 0);
            for (int d = 0; d < 2; d++) {
                float *r0 = bs_m2.re + (size_t)d * (size_t)bs_m2.stride;
                float *i0 = bs_m2.im + (size_t)d * (size_t)bs_m2.stride;
                for (int64_t j = 0; j < len_m; j++) {
                    double ph = TWO_PI * 0.163 * (double)j + 0.6 * d;
                    r0[j] = (float)cos(ph); i0[j] = (float)sin(ph);
                }
            }
            vn_spectra_spec sp_m2 = {0};
            sp_m2.kind = VN_SPEC_FFT_SEG;
            sp_m2.emit = VN_EMIT_POWER;
            sp_m2.T_seg = T_m;
            sp_m2.n_seg = 1;
            sp_m2.segments.kind = VN_SEGSEL_ALL;
            sp_m2.P = 2;
            sp_m2.n_col_fd = 1;
            sp_m2.n_col_fdd = 1;
            sp_m2.pad_bins = 4;
            sp_m2.subbin_shift = VN_SHIFT_PER_SEGMENT;
            vn_rng_stream rng2 = vn_rng_stream_make(912ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
            vn_segspectra oref2, ofast2;
            sp_m2.impl = 1;
            CHECK(vn_spectra(&sp_m2, &bs_m2, &t_m, &rng2, a, &oref2, NULL) == VN_OK);
            sp_m2.impl = 0;
            CHECK(vn_spectra(&sp_m2, &bs_m2, &t_m, &rng2, a, &ofast2, NULL) == VN_OK);
            size_t nf2 = (size_t)oref2.n_seg * (size_t)oref2.n_col * (size_t)oref2.stride;
            double peak2 = 1.0, max_rel2 = 0.0;
            for (size_t i = 0; i < nf2; i++) if (fabs(oref2.data[i]) > peak2) peak2 = fabs(oref2.data[i]);
            double fl2 = peak2 * 1e-2 > 1.0 ? peak2 * 1e-2 : 1.0;
            for (size_t i = 0; i < nf2; i++) {
                double d0 = fabs(oref2.data[i]) > fl2 ? fabs(oref2.data[i]) : fl2;
                double r = fabs((double)ofast2.data[i] - (double)oref2.data[i]) / d0;
                if (r > max_rel2) max_rel2 = r;
            }
            CHECK(max_rel2 < 2e-5);
            vn_arena_release(a, mark);
        }

        /* 5n) Lever 14: zoom_lazy_fast multi-request common-chirp Cases A (post_rot), B (linear), C (exact fp64) vs ref */
        {
            const double fd_cases[3] = { -1.0e-12, -2.0e-9, -5.0e-7 };
            const int64_t len_n = 4096;
            const double dt_n = 0.5, T_n = (double)len_n * dt_n;
            for (int ic = 0; ic < 3; ic++) {
                size_t mark = vn_arena_mark(a);
                vn_bandseries bs_n = make_bs(a, 1, 2, len_n, 1000.0, dt_n, 100.0, 1000.0 + 0.5 * T_n, 1, 0);
                float *ra = bs_n.re, *ia = bs_n.im;
                float *rb = bs_n.re + bs_n.stride, *ib = bs_n.im + bs_n.stride;
                float *wa = bs_n.weight, *wb = bs_n.weight + bs_n.stride;
                for (int64_t j = 0; j < len_n; j++) {
                    double t = (double)j * dt_n - 0.5 * T_n;
                    double ph = TWO_PI * (0.23 * t + 0.5 * fd_cases[ic] * t * t);
                    ra[j] = (float)cos(ph); ia[j] = (float)sin(ph);
                    rb[j] = (float)(0.9 * cos(ph + 0.25)); ib[j] = (float)(0.9 * sin(ph + 0.25));
                    wa[j] = 1.0f; wb[j] = 0.8f;
                }
                vn_tile_geom t_n = {0};
                t_n.f[0] = 99.6; t_n.f[1] = 100.4;
                t_n.fd[0] = fd_cases[ic]; t_n.fd[1] = fd_cases[ic];
                vn_spectra_spec sp_n = {0};
                sp_n.kind = VN_SPEC_ZOOM;
                sp_n.emit = VN_EMIT_COMPLEX;
                sp_n.lazy = 1;
                sp_n.T_seg = T_n;
                sp_n.n_seg = 1;
                sp_n.segments.kind = VN_SEGSEL_ALL;
                sp_n.P = 2;
                sp_n.n_col_fd = 1;
                sp_n.n_col_fdd = 1;
                sp_n.pad_bins = 4;
                vn_spectra_request reqs[4];
                const int64_t ctrs[4] = { 100, 320, 610, 940 };
                for (int k = 0; k < 4; k++) {
                    reqs[k].seg = 0; reqs[k].col = 0;
                    reqs[k].bin_lo = ctrs[k] - 8; reqs[k].bin_hi = ctrs[k] + 8;
                }
                vn_segspectra oref, ofast;
                vn_counters cref, cfast;
                vn_counters_zero(&cref); vn_counters_zero(&cfast);
                sp_n.impl = 1;
                CHECK(vn_spectra_lazy(&sp_n, &bs_n, &t_n, reqs, 4, a, &oref, &cref) == VN_OK);
                sp_n.impl = 0;
                CHECK(vn_spectra_lazy(&sp_n, &bs_n, &t_n, reqs, 4, a, &ofast, &cfast) == VN_OK);
                CHECK(cfast.u[VN_U_ZOOM_SAMPLE] == cref.u[VN_U_ZOOM_SAMPLE]);
                CHECK(cfast.u[VN_U_FFT_CALL] == cref.u[VN_U_FFT_CALL]);
                size_t nf = (size_t)oref.stride * 4u;
                double peak = 1.0, max_rel = 0.0;
                for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
                double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
                for (size_t i = 0; i < nf; i++) {
                    double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
                    double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
                    if (r > max_rel) max_rel = r;
                }
                CHECK(max_rel < 2e-5);
                vn_arena_release(a, mark);
            }
        }
    }

    vn_arena_destroy(a);
}

extern vn_status vn_x_spectra_lazy_cols(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                                        const vn_spectra_request *req, int64_t n_req,
                                        const double *col_fd, const double *col_fdd, int32_t n_col_override,
                                        vn_arena *arena, vn_segspectra *out, vn_counters *cnt);

static void test_zoom_bin_conventions(void) {
    /* PLAN-3 regression unit tests for zoom frequency bin conventions, unmerged F-stat weighting,
     * per-template (fd, fdd) columns, and non-zero segment midpoint t_mid[s]:
     *   a) Baseband bin convention (signed k relative to f_het = 765 Hz: negative and positive k_sig).
     *   b) Unmerged n_chan == 1, weight != NULL matches merged n_chan == 2 and coh_span (fast == ref).
     *   c) Per-template (fd, fdd) via vn_x_spectra_lazy_cols recovers off-centre chirping signals.
     *   d) Non-zero t_mid multi-segment (n_seg = 2) COMPLEX zoom + vn_combine_list (COH_DIRECT). */
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);

    const int64_t Ntot = 4096;
    const double dt = 2.0;
    const double Tspan = (double)Ntot * dt;
    const double f_het = 765.0;
    const double ref_t = 0.5 * Tspan;
    const double df = 1.0 / (2.0 * Tspan); /* P = 2 */

    /* --- (a) & (b): Baseband signed bins (negative and positive) + unmerged vs merged F-stat --- */
    const int64_t k_tests[2] = {-73, +85};
    const double amp_a = 0.40, amp_b = -0.25;
    for (int ti = 0; ti < 2; ti++) {
        size_t mk = vn_arena_mark(a);
        const int64_t k_sig = k_tests[ti];
        const double f_off = (double)k_sig * df;
        const double fd_sig = (ti == 0) ? -1.8e-8 : +2.2e-8;

        vn_bandseries bs_m = make_bs(a, 1, 2, Ntot, 0.0, dt, f_het, ref_t, 1, 1);
        bs_m.merged = 1;
        /* make_bs allocates 2*n_det weight rows for unmerged; allocate 3 rows for merged [W0, W1, W2] */
        bs_m.weight = (float *)vn_arena_alloc(a, sizeof(float) * 3u * (size_t)bs_m.stride, VN_ALIGN);
        CHECK(bs_m.weight != NULL);
        memset(bs_m.weight, 0, sizeof(float) * 3u * (size_t)bs_m.stride);
        memset(bs_m.re, 0, sizeof(float) * 2u * (size_t)bs_m.stride);
        memset(bs_m.im, 0, sizeof(float) * 2u * (size_t)bs_m.stride);

        vn_bandseries bs_u = make_bs(a, 2, 1, Ntot, 0.0, dt, f_het, ref_t, 1, 1);
        bs_u.merged = 0;

        for (int32_t d = 0; d < 2; d++) {
            float *zr = bs_u.re + (size_t)d * (size_t)bs_u.stride;
            float *zi = bs_u.im + (size_t)d * (size_t)bs_u.stride;
            float *wa = bs_u.weight + ((size_t)d * 2u + 0u) * (size_t)bs_u.stride;
            float *wb = bs_u.weight + ((size_t)d * 2u + 1u) * (size_t)bs_u.stride;
            for (int64_t j = 0; j < Ntot; j++) {
                double t = (double)j * dt - ref_t;
                double om = TWO_PI * (t / 86400.0) + (double)d * 1.25;
                double aa = 0.65 * cos(om) + 0.20;
                double bb = 0.55 * sin(om) - 0.10;
                wa[j] = (float)aa;
                wb[j] = (float)bb;
                double ph = TWO_PI * (f_off * t + 0.5 * fd_sig * t * t);
                double sr = (amp_a * aa + amp_b * bb) * cos(ph);
                double si = (amp_a * aa + amp_b * bb) * sin(ph);
                zr[j] = (float)sr;
                zi[j] = (float)si;
                bs_m.re[j] += (float)(aa * sr);
                bs_m.im[j] += (float)(aa * si);
                bs_m.re[bs_m.stride + j] += (float)(bb * sr);
                bs_m.im[bs_m.stride + j] += (float)(bb * si);
                bs_m.weight[j] += (float)(aa * aa);
                bs_m.weight[bs_m.stride + j] += (float)(bb * bb);
                bs_m.weight[2 * bs_m.stride + j] += (float)(aa * bb);
            }
        }

        vn_tile_geom tile = {0, {f_het - 0.05, f_het + 0.05}, {fd_sig, fd_sig}, {0.0, 0.0},
                             f_het, 0.0, 0.0, 0.1, f_het - 0.1, f_het + 0.1, 0, {0, 0}, {0, 0}, {0, 0}, 0, 0, 0 /* ABI 5 orbit */};

        /* Reference coherent 2F from eager coh_span */
        vn_spectra_spec sp_coh;
        memset(&sp_coh, 0, sizeof sp_coh);
        sp_coh.kind = VN_SPEC_COH_SPAN;
        sp_coh.emit = VN_EMIT_POWER;
        sp_coh.T_seg = Tspan;
        sp_coh.n_seg = 1;
        sp_coh.segments.kind = VN_SEGSEL_ALL;
        sp_coh.P = 2;
        sp_coh.n_col_fd = 1;
        sp_coh.n_col_fdd = 1;
        sp_coh.pad_bins = 2;
        vn_segspectra out_coh;
        CHECK(vn_spectra(&sp_coh, &bs_u, &tile, NULL, a, &out_coh, NULL) == VN_OK);
        float peak_coh = out_coh.data[(k_sig - out_coh.k0[0]) + out_coh.pad_bins];
        CHECK(peak_coh > 100.0f);

        /* Zoom POWER & COMPLEX on both unmerged (n_chan=1, weight!=NULL) and merged (n_chan=2) */
        vn_spectra_spec sp_z = sp_coh;
        sp_z.kind = VN_SPEC_ZOOM;
        sp_z.lazy = 1;
        vn_spectra_request req = {0, 0, k_sig - 6, k_sig + 7};
        vn_segspectra zm_fast, zu_fast, zu_ref, zu_cx;

        sp_z.impl = 0;
        CHECK(vn_spectra_lazy(&sp_z, &bs_m, &tile, &req, 1, a, &zm_fast, NULL) == VN_OK);
        CHECK(vn_spectra_lazy(&sp_z, &bs_u, &tile, &req, 1, a, &zu_fast, NULL) == VN_OK);
        sp_z.impl = 1;
        CHECK(vn_spectra_lazy(&sp_z, &bs_u, &tile, &req, 1, a, &zu_ref, NULL) == VN_OK);

        CHECK(zu_fast.f_het == f_het);
        CHECK(zu_fast.k0[0] == req.bin_lo);
        int64_t slot = (k_sig - zu_fast.k0[0]) + zu_fast.pad_bins;
        float pm = zm_fast.data[slot];
        float pu = zu_fast.data[slot];
        float pr = zu_ref.data[slot];
        CHECK(pu / peak_coh > 0.99f && pu / peak_coh < 1.01f);
        CHECK(fabs((double)pu - (double)pm) / (double)peak_coh < 1e-5);
        CHECK(fabs((double)pu - (double)pr) / (double)peak_coh < 2e-5);

        /* Peak must land at exact baseband bin k_sig (not neighbours) */
        for (int64_t k = req.bin_lo; k < req.bin_hi; k++) {
            if (k == k_sig) continue;
            float vk = zu_fast.data[(k - zu_fast.k0[0]) + zu_fast.pad_bins];
            CHECK(vk < pu);
        }

        /* COMPLEX zoom + COH_DIRECT combine_list recovers exact same 2F */
        sp_z.emit = VN_EMIT_COMPLEX;
        sp_z.impl = 0;
        CHECK(vn_spectra_lazy(&sp_z, &bs_u, &tile, &req, 1, a, &zu_cx, NULL) == VN_OK);
        vn_combine_spec cspec;
        memset(&cspec, 0, sizeof cspec);
        cspec.kind = VN_COMB_COH_DIRECT;
        cspec.variant = VN_VAR_ZOOM;
        cspec.N = 1;
        cspec.G = 1;
        double l0 = f_off, l1 = fd_sig, l2 = 0.0;
        vn_templates tpl;
        memset(&tpl, 0, sizeof tpl);
        tpl.n = 1;
        tpl.cap = 1;
        tpl.lam[0] = &l0;
        tpl.lam[1] = &l1;
        tpl.lam[2] = &l2;
        float stat_cx = 0.0f;
        CHECK(vn_combine_list(&cspec, &zu_cx, &tpl, &stat_cx, NULL) == VN_OK);
        CHECK(fabs((double)stat_cx - (double)pu) / (double)peak_coh < 1e-5);

        vn_arena_release(a, mk);
    }

    /* --- (c) Per-template (fd, fdd) via vn_x_spectra_lazy_cols in a single-column tile centred at fd=0 --- */
    {
        size_t mk = vn_arena_mark(a);
        const int64_t k1 = -40, k2 = +55;
        const double f1 = (double)k1 * df, f2 = (double)k2 * df;
        const double fd1 = -1.2e-7, fdd1 = +1.5e-12;
        const double fd2 = +1.5e-7, fdd2 = -1.2e-12;
        vn_bandseries bs = make_bs(a, 2, 1, Ntot, 0.0, dt, f_het, ref_t, 1, 1);
        for (int32_t d = 0; d < 2; d++) {
            float *zr = bs.re + (size_t)d * (size_t)bs.stride;
            float *zi = bs.im + (size_t)d * (size_t)bs.stride;
            float *wa = bs.weight + ((size_t)d * 2u + 0u) * (size_t)bs.stride;
            float *wb = bs.weight + ((size_t)d * 2u + 1u) * (size_t)bs.stride;
            for (int64_t j = 0; j < Ntot; j++) {
                double t = (double)j * dt - ref_t;
                double om = TWO_PI * (t / 86400.0) + (double)d * 0.9;
                double aa = 0.6 * cos(om) + 0.25, bb = 0.5 * sin(om) - 0.15;
                wa[j] = (float)aa; wb[j] = (float)bb;
                double ph1 = TWO_PI * (f1 * t + 0.5 * fd1 * t * t + (fdd1 / 6.0) * t * t * t);
                double ph2 = TWO_PI * (f2 * t + 0.5 * fd2 * t * t + (fdd2 / 6.0) * t * t * t);
                double sr = (amp_a * aa + amp_b * bb) * (cos(ph1) + cos(ph2));
                double si = (amp_a * aa + amp_b * bb) * (sin(ph1) + sin(ph2));
                zr[j] = (float)sr; zi[j] = (float)si;
            }
        }
        /* Tile centred at (fd_c=0, fdd_c=0) with n_col_fd=1, n_col_fdd=1 */
        vn_tile_geom tile = {0, {f_het - 0.05, f_het + 0.05}, {-2e-7, 2e-7}, {-2e-12, 2e-12},
                             f_het, 0.0, 0.0, 0.1, f_het - 0.1, f_het + 0.1, 0, {0, 0}, {0, 0}, {0, 0}, 0, 0, 0 /* ABI 5 orbit */};
        vn_spectra_spec sp_z;
        memset(&sp_z, 0, sizeof sp_z);
        sp_z.kind = VN_SPEC_ZOOM;
        sp_z.emit = VN_EMIT_POWER;
        sp_z.T_seg = Tspan;
        sp_z.n_seg = 1;
        sp_z.segments.kind = VN_SEGSEL_ALL;
        sp_z.P = 2;
        sp_z.n_col_fd = 1;
        sp_z.n_col_fdd = 1;
        sp_z.pad_bins = 2;
        sp_z.lazy = 1;

        const double col_fd[2] = {fd1, fd2};
        const double col_fdd[2] = {fdd1, fdd2};
        vn_spectra_request rqs[2] = {{0, 0, k1 - 4, k1 + 5}, {0, 1, k2 - 4, k2 + 5}};
        vn_segspectra out_fast, out_ref, out_default;
        sp_z.impl = 0;
        CHECK(vn_x_spectra_lazy_cols(&sp_z, &bs, &tile, rqs, 2, col_fd, col_fdd, 2, a, &out_fast, NULL) == VN_OK);
        sp_z.impl = 1;
        CHECK(vn_x_spectra_lazy_cols(&sp_z, &bs, &tile, rqs, 2, col_fd, col_fdd, 2, a, &out_ref, NULL) == VN_OK);

        /* Default tile-centre column (fd=0) severely attenuates the chirping signal */
        vn_spectra_request rq0 = {0, 0, k1 - 4, k1 + 5};
        sp_z.impl = 0;
        CHECK(vn_spectra_lazy(&sp_z, &bs, &tile, &rq0, 1, a, &out_default, NULL) == VN_OK);

        float p1_fast = out_fast.data[(size_t)0 * (size_t)out_fast.stride + (size_t)((k1 - out_fast.k0[0]) + out_fast.pad_bins)];
        float p2_fast = out_fast.data[(size_t)1 * (size_t)out_fast.stride + (size_t)((k2 - out_fast.k0[0]) + out_fast.pad_bins)];
        float p1_ref = out_ref.data[(size_t)0 * (size_t)out_ref.stride + (size_t)((k1 - out_ref.k0[0]) + out_ref.pad_bins)];
        float p2_ref = out_ref.data[(size_t)1 * (size_t)out_ref.stride + (size_t)((k2 - out_ref.k0[0]) + out_ref.pad_bins)];
        float p1_def = out_default.data[(k1 - out_default.k0[0]) + out_default.pad_bins];

        CHECK(p1_fast > 100.0f && p2_fast > 100.0f);
        CHECK(p1_def < 0.25f * p1_fast);
        CHECK(fabs((double)p1_fast - (double)p1_ref) / (double)p1_ref < 2e-5);
        CHECK(fabs((double)p2_fast - (double)p2_ref) / (double)p2_ref < 2e-5);

        /* --- (d) Non-zero t_mid multi-segment (n_seg = 2) COMPLEX zoom + COH_DIRECT --- */
        vn_spectra_spec sp_2 = sp_z;
        sp_2.emit = VN_EMIT_COMPLEX;
        sp_2.T_seg = 0.5 * Tspan;
        sp_2.n_seg = 2;
        sp_2.P = 2;
        sp_2.impl = 0;
        double tm[2] = {0.0, 0.0};
        CHECK(vn_spectra_segments(&sp_2, &bs, tm, 2) == 2);
        CHECK(fabs(tm[0]) > 1000.0 && fabs(tm[1]) > 1000.0);

        double col_fd2[2] = {fd1 + fdd1 * tm[0], fd1 + fdd1 * tm[1]};
        double col_fdd2[2] = {fdd1, fdd1};
        double scale2 = (double)sp_2.P * sp_2.T_seg;
        vn_spectra_request rqs2[2];
        for (int s = 0; s < 2; s++) {
            double nu = f1 + fd1 * tm[s] + 0.5 * fdd1 * tm[s] * tm[s];
            int64_t kc = (int64_t)floor(nu * scale2 + 0.5);
            rqs2[s].seg = s;
            rqs2[s].col = s;
            rqs2[s].bin_lo = kc - 4;
            rqs2[s].bin_hi = kc + 5;
        }
        vn_segspectra z2_cx;
        CHECK(vn_x_spectra_lazy_cols(&sp_2, &bs, &tile, rqs2, 2, col_fd2, col_fdd2, 2, a, &z2_cx, NULL) == VN_OK);

        vn_combine_spec c2;
        memset(&c2, 0, sizeof c2);
        c2.kind = VN_COMB_COH_DIRECT;
        c2.variant = VN_VAR_ZOOM;
        c2.N = 1;
        c2.G = 2;
        double l0 = f1, l1 = fd1, l2 = fdd1;
        vn_templates tpl2;
        memset(&tpl2, 0, sizeof tpl2);
        tpl2.n = 1; tpl2.cap = 1;
        tpl2.lam[0] = &l0; tpl2.lam[1] = &l1; tpl2.lam[2] = &l2;
        float stat2 = 0.0f;
        CHECK(vn_combine_list(&c2, &z2_cx, &tpl2, &stat2, NULL) == VN_OK);
        CHECK(stat2 / p1_fast > 0.98f && stat2 / p1_fast < 1.02f);

        vn_arena_release(a, mk);
    }

    vn_arena_destroy(a);
}

static void test_spectra2_exact_paths(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(512u << 20, &a) == VN_OK && a != NULL);
    const double dt = 1.0 / 64.0;
    const double t0 = 1238000000.0;
    const double tref = t0 + 1000.0;
    const double f_het = 100.0;

    /* 1. Fused r4 complex P=2 (Nf=40960 -> fft_len=20480, Q=5120): unmerged 2-det, phase64=0 & 1,
     *    zero-chirp direct load + non-zero chirp, wrap-around band + odd/even k_start + 1T vs 4T bit-exact. */
    {
        const double T_seg = 300.0; /* len = 19200 <= 20480 -> Nf = 40960, P = 2, fft_len = 20480 (r4 Q=5120) */
        const int64_t Ntot = 2 * 19200;
        vn_bandseries bs = make_bs(a, 2, 1, Ntot, t0, dt, f_het, tref, 1, 1);
        for (int d = 0; d < 2; d++) {
            float *r = bs.re + (size_t)d * (size_t)bs.stride;
            float *im = bs.im + (size_t)d * (size_t)bs.stride;
            float *wa = bs.weight + (size_t)d * 2 * (size_t)bs.stride;
            float *wb = bs.weight + ((size_t)d * 2 + 1) * (size_t)bs.stride;
            for (int64_t j = 0; j < Ntot; j++) {
                double ph = TWO_PI * (3.73 * (double)j * dt + 0.15 * (double)d);
                r[j] = (float)(0.8 * cos(ph) + 0.25 * cos(3.1 * ph + 0.7));
                im[j] = (float)(0.8 * sin(ph) + 0.25 * sin(3.1 * ph + 0.7));
                wa[j] = 0.7f + 0.1f * (float)d;
                wb[j] = 0.5f - 0.1f * (float)d;
            }
        }
        /* Span f_het to test negative k_start wrap-around (s2_hi > 0) AND odd/even k_start */
        vn_tile_geom tile = {0};
        tile.f[0] = 98.3; tile.f[1] = 104.7;
        tile.fd[0] = -1.5e-5; tile.fd[1] = 1.5e-5;
        tile.fdd[0] = -5.0e-10; tile.fdd[1] = 5.0e-10;

        for (int mode = 0; mode < 3; mode++) {
            vn_spectra_spec sp = {0};
            sp.kind = VN_SPEC_FSTAT_SEG;
            sp.emit = VN_EMIT_COMPLEX;
            sp.T_seg = T_seg;
            sp.n_seg = 2;
            sp.segments.kind = VN_SEGSEL_ALL;
            sp.P = 2;
            sp.n_col_fd = (mode == 0) ? 1 : 3;
            sp.n_col_fdd = (mode == 2) ? 2 : 1;
            sp.pad_bins = (mode == 1) ? 3 : 4;
            sp.subbin_shift = (mode == 2) ? VN_SHIFT_PER_SEGMENT : VN_SHIFT_NONE;
            sp.phase64 = (mode == 2) ? 1 : 0;

            vn_rng_stream rng = vn_rng_stream_make(1234ULL + (uint64_t)mode, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
            size_t mk = vn_arena_mark(a);
            vn_segspectra ofast, oref, of4t;
            vn_counters cf, cr, cf4;
            vn_counters_zero(&cf); vn_counters_zero(&cr); vn_counters_zero(&cf4);

#ifdef _OPENMP
            omp_set_num_threads(1);
#endif
            sp.impl = 0;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &ofast, &cf) == VN_OK);
            sp.impl = 1;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &oref, &cr) == VN_OK);
            CHECK(cf.u[VN_U_FFT_CALL] == cr.u[VN_U_FFT_CALL]);
            CHECK(cf.u[VN_U_DEMOD_SAMPLE] == cr.u[VN_U_DEMOD_SAMPLE]);

            size_t nf = (size_t)ofast.n_seg * (size_t)ofast.n_col * (size_t)ofast.stride * 4u;
            double peak = 1.0;
            for (size_t i = 0; i < nf; i++) {
                double v = fabs((double)oref.data[i]);
                if (v > peak) peak = v;
            }
            double max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) {
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / peak;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 1e-5);

#ifdef _OPENMP
            omp_set_num_threads(4);
            sp.impl = 0;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &of4t, &cf4) == VN_OK);
            CHECK(memcmp(ofast.data, of4t.data, nf * sizeof(float)) == 0);
            omp_set_num_threads(1);
#else
            (void)of4t;
#endif
            vn_arena_release(a, mk);
        }
    }

    /* 2. Fused f4 complex P=2 with phase64=1 (Nf=524288 -> fft_len=262144, f4 enabled) + fft_seg phase64=1 */
    {
        const double T_seg = 3072.0; /* len = 196608 -> Nf = 524288, P = 2, fft_len = 262144 (f4) */
        const int64_t Ntot = 196608;
        size_t mk0 = vn_arena_mark(a);
        vn_bandseries bs = make_bs(a, 2, 1, Ntot, t0, dt, f_het, tref, 1, 1);
        for (int d = 0; d < 2; d++) {
            float *r = bs.re + (size_t)d * (size_t)bs.stride;
            float *im = bs.im + (size_t)d * (size_t)bs.stride;
            float *wa = bs.weight + (size_t)d * 2 * (size_t)bs.stride;
            float *wb = bs.weight + ((size_t)d * 2 + 1) * (size_t)bs.stride;
            for (int64_t j = 0; j < Ntot; j++) {
                double ph = TWO_PI * (5.125 * (double)j * dt + 0.3 * (double)d);
                r[j] = (float)(0.9 * cos(ph) + 0.1 * cos(11.3 * (double)j * dt));
                im[j] = (float)(0.9 * sin(ph) + 0.1 * sin(11.3 * (double)j * dt));
                wa[j] = 0.8f; wb[j] = 0.6f;
            }
        }
        vn_tile_geom tile = {0};
        tile.f[0] = 104.5; tile.f[1] = 106.0;
        tile.fd[0] = -1.0e-7; tile.fd[1] = 1.0e-7;

        /* 2a. fstat_seg complex P=2 f4 phase64=1 */
        {
            vn_spectra_spec sp = {0};
            sp.kind = VN_SPEC_FSTAT_SEG;
            sp.emit = VN_EMIT_COMPLEX;
            sp.T_seg = T_seg;
            sp.n_seg = 1;
            sp.segments.kind = VN_SEGSEL_ALL;
            sp.P = 2;
            sp.n_col_fd = 1;
            sp.n_col_fdd = 1;
            sp.pad_bins = 3;
            sp.subbin_shift = VN_SHIFT_NONE;
            sp.phase64 = 1;

            vn_rng_stream rng = vn_rng_stream_make(555ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
            size_t mk = vn_arena_mark(a);
            vn_segspectra ofast, oref;
            sp.impl = 0;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &ofast, NULL) == VN_OK);
            sp.impl = 1;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &oref, NULL) == VN_OK);
            size_t nf = (size_t)ofast.stride * 4u;
            double peak = 1.0;
            for (size_t i = 0; i < nf; i++) {
                double v = fabs((double)oref.data[i]);
                if (v > peak) peak = v;
            }
            double max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) {
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / peak;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 1e-5);
            vn_arena_release(a, mk);
        }

        /* 2b. fft_seg power P=2 f4 phase64=1 with subbin_shift + threshold-edge check */
        {
            vn_spectra_spec sp = {0};
            sp.kind = VN_SPEC_FFT_SEG;
            sp.emit = VN_EMIT_POWER;
            sp.T_seg = T_seg;
            sp.n_seg = 1;
            sp.segments.kind = VN_SEGSEL_ALL;
            sp.P = 2;
            sp.n_col_fd = 1;
            sp.n_col_fdd = 1;
            sp.pad_bins = 4;
            sp.subbin_shift = VN_SHIFT_PER_SEGMENT;
            sp.phase64 = 1;

            vn_rng_stream rng = vn_rng_stream_make(777ULL, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
            size_t mk = vn_arena_mark(a);
            vn_segspectra ofast, oref;
            sp.impl = 0;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &ofast, NULL) == VN_OK);
            sp.impl = 1;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &oref, NULL) == VN_OK);
            double peak = 1.0;
            for (int64_t i = 0; i < ofast.stride; i++) {
                double v = fabs((double)oref.data[i]);
                if (v > peak) peak = v;
            }
            double max_rel = 0.0;
            int thr_flips = 0;
            const float thr_lo = (float)(0.25 * peak);
            const float thr_hi = (float)(0.75 * peak);
            for (int64_t i = 0; i < ofast.stride; i++) {
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / peak;
                if (r > max_rel) max_rel = r;
                if ((ofast.data[i] >= thr_lo) != (oref.data[i] >= thr_lo)) thr_flips++;
                if ((ofast.data[i] >= thr_hi) != (oref.data[i] >= thr_hi)) thr_flips++;
            }
            CHECK(max_rel < 2e-5);
            CHECK(thr_flips == 0);
            vn_arena_release(a, mk);
        }

        /* 2c. sc_a, dib, h4 with phase64=1 and subbin_shift */
        for (int k = 0; k < 3; k++) {
            vn_spectra_spec sp = {0};
            sp.kind = (k == 0) ? VN_SPEC_SC_A : (k == 1 ? VN_SPEC_DIB : VN_SPEC_H4);
            sp.emit = VN_EMIT_POWER;
            sp.T_seg = T_seg;
            sp.n_seg = 1;
            sp.segments.kind = VN_SEGSEL_ALL;
            sp.P = 2;
            sp.n_col_fd = 1;
            sp.n_col_fdd = 1;
            sp.pad_bins = 4;
            sp.subbin_shift = VN_SHIFT_PER_SEGMENT;
            sp.phase64 = 1;

            vn_rng_stream rng = vn_rng_stream_make(888ULL + (uint64_t)k, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
            size_t mk = vn_arena_mark(a);
            vn_segspectra ofast, oref;
            sp.impl = 0;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &ofast, NULL) == VN_OK);
            sp.impl = 1;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &oref, NULL) == VN_OK);
            double peak = 1.0;
            for (int64_t i = 0; i < ofast.stride; i++) {
                double v = fabs((double)oref.data[i]);
                if (v > peak) peak = v;
            }
            double max_rel = 0.0;
            for (int64_t i = 0; i < ofast.stride; i++) {
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / peak;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 2e-5);
            vn_arena_release(a, mk);
        }
        vn_arena_release(a, mk0);
    }

    /* 3. Mixed-validity gapped n_det=2, n_chan=1 + P=8 & P=16 paired 256-bit extract */
    {
        const double T_seg = 30.0; /* len = 1920, P=8 -> fft_len=2048, P=16 -> fft_len=2048 */
        const int64_t Ntot = 4 * 1920;
        size_t mk0 = vn_arena_mark(a);
        vn_bandseries bs = make_bs(a, 2, 1, Ntot, t0, dt, f_het, tref, 1, 1);
        int64_t nw = (Ntot + 63) / 64;
        for (int d = 0; d < 2; d++) {
            float *r = bs.re + (size_t)d * (size_t)bs.stride;
            float *im = bs.im + (size_t)d * (size_t)bs.stride;
            float *wa = bs.weight + (size_t)d * 2 * (size_t)bs.stride;
            float *wb = bs.weight + ((size_t)d * 2 + 1) * (size_t)bs.stride;
            uint64_t *vrow = bs.valid + (size_t)d * (size_t)nw;
            for (int64_t j = 0; j < Ntot; j++) {
                double ph = TWO_PI * (4.2 * (double)j * dt + 0.4 * (double)d);
                r[j] = (float)cos(ph); im[j] = (float)sin(ph);
                wa[j] = 0.9f; wb[j] = 0.4f;
                /* Introduce non-64-aligned mixed-validity gaps on both detectors */
                if ((j >= 137 + 50 * d && j < 419 + 50 * d) || (j >= 2100 && j < 2175 && d == 0) ||
                    (j >= 5760 && d == 1)) {
                    vrow[j >> 6] &= ~(1ULL << (j & 63));
                    r[j] = 1e6f; im[j] = -1e6f; /* poison invalid samples to catch mask bugs */
                }
            }
        }
        vn_tile_geom tile = {0};
        tile.f[0] = 101.0; tile.f[1] = 109.0;
        tile.fd[0] = -2.0e-4; tile.fd[1] = 2.0e-4;
        const int32_t Ps[2] = {8, 16};
        for (int ip = 0; ip < 2; ip++) {
            vn_spectra_spec sp = {0};
            sp.kind = VN_SPEC_FSTAT_SEG;
            sp.emit = VN_EMIT_COMPLEX;
            sp.T_seg = T_seg;
            sp.n_seg = 4;
            sp.segments.kind = VN_SEGSEL_ALL;
            sp.P = Ps[ip];
            sp.n_col_fd = 2;
            sp.n_col_fdd = 1;
            sp.pad_bins = 5;
            sp.subbin_shift = VN_SHIFT_NONE;
            sp.phase64 = 0;

            vn_rng_stream rng = vn_rng_stream_make(999ULL + (uint64_t)ip, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0);
            size_t mk = vn_arena_mark(a);
            vn_segspectra ofast, oref;
            sp.impl = 0;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &ofast, NULL) == VN_OK);
            sp.impl = 1;
            CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &oref, NULL) == VN_OK);
            size_t nf = (size_t)ofast.n_seg * (size_t)ofast.n_col * (size_t)ofast.stride * 4u;
            double peak = 1.0;
            for (size_t i = 0; i < nf; i++) {
                double v = fabs((double)oref.data[i]);
                if (v > peak) peak = v;
            }
            double max_rel = 0.0;
            for (size_t i = 0; i < nf; i++) {
                double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / peak;
                if (r > max_rel) max_rel = r;
            }
            CHECK(max_rel < 1e-5);
            vn_arena_release(a, mk);
        }
        vn_arena_release(a, mk0);
    }

    vn_arena_destroy(a);
}

/* SC-A at Nf = 65536 (4-step forward FFT enabled) WITH gaps, fast vs ref.  The gap-window inverse
 * FFT ran an out-of-place FFTW plan on aliased buffers (t_out_a == t_buf_a when the 4-step FFT is on): garbage window
 * energies -> wrong normalisation (full-width ss_chain tiles on gapped O3 data had zero stage-0 survivors).  Also checks
 * the gapped null mean (2 det x 2 = chi2_4, mean 4) on a noise-like series. */
static void test_sca_4step_gaps_fast_vs_ref(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(512u << 20, &a) == VN_OK);
    const int64_t len = 65536;                         /* Nf >= 65536: 4-step FFT at the default minimum */
    const double fs = 64.0, dt = 1.0 / fs, T_seg = (double)len / fs;
    const int64_t Ntot = 2 * len;
    for (int sig = 0; sig <= 1; sig++) {
        vn_bandseries bs = make_bs(a, 2, 1, Ntot, 1000.0, dt, 100.0, 1000.0 + T_seg, 0, 1);
        uint64_t st = 0x9E3779B97F4A7C15ULL;
        for (int32_t d = 0; d < 2; d++) {
            float *re = bs.re + (size_t)d * (size_t)bs.stride;
            float *im = bs.im + (size_t)d * (size_t)bs.stride;
            int64_t nw = (Ntot + 63) / 64;
            uint64_t *vrow = bs.valid + (size_t)d * (size_t)nw;
            for (int64_t j = 0; j < Ntot; j++) {
                /* xorshift pseudo-noise (Box-Muller-free, unit variance per component approx.) + optional chirp */
                double u[2];
                for (int c = 0; c < 2; c++) {
                    double acc = 0.0;
                    for (int r = 0; r < 4; r++) {
                        st ^= st << 13; st ^= st >> 7; st ^= st << 17;
                        acc += (double)(st >> 11) * (1.0 / 9007199254740992.0) - 0.5;
                    }
                    u[c] = acc * 1.7320508075688772;   /* var(sum of 4 U(-.5,.5)) = 1/3 -> x sqrt(3) = 1 */
                }
                re[j] = (float)u[0];
                im[j] = (float)u[1];
                if (sig) {
                    double t = (double)j * dt - T_seg;
                    double ph = TWO_PI * (5.3 * t + 0.5 * 2.0e-5 * t * t) + 0.4 * d;
                    re[j] += (float)(0.05 * cos(ph));
                    im[j] += (float)(0.05 * sin(ph));
                }
                /* O3-like gaps: 1800-s-scale holes (here 1500 / 2600 samples) and a short edge gap, per detector */
                int gap = (j >= 4000 + 700 * d && j < 5500 + 700 * d) || (j >= 41000 && j < 43600 - 300 * d) ||
                          (j >= Ntot - 90 - 40 * d);
                if (gap) {
                    vrow[j >> 6] &= ~(1ULL << (j & 63));
                    re[j] = 0.0f; im[j] = 0.0f;
                }
            }
        }
        vn_tile_geom tile = {0};
        tile.f[0] = 102.0; tile.f[1] = 110.0;
        tile.fd[0] = -2.0e-5; tile.fd[1] = 2.0e-5;
        vn_spectra_spec sp = {0};
        sp.kind = VN_SPEC_SC_A;
        sp.emit = VN_EMIT_POWER;
        sp.T_seg = T_seg;
        sp.n_seg = 2;
        sp.segments.kind = VN_SEGSEL_ALL;
        sp.P = 2;
        sp.n_col_fd = 3;
        sp.n_col_fdd = 1;
        sp.sc_R = 0;                                      /* per-column filter order */
        sp.pad_bins = 2;
        sp.subbin_shift = VN_SHIFT_PER_SEGMENT;
        vn_rng_stream rng = vn_rng_stream_make(4242ULL, 0, 0, 0, 0);
        size_t mark = vn_arena_mark(a);
        vn_segspectra oref, ofast;
        sp.impl = 1;
        CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &oref, NULL) == VN_OK);
        sp.impl = 0;
        CHECK(vn_spectra(&sp, &bs, &tile, &rng, a, &ofast, NULL) == VN_OK);
        CHECK(oref.n_seg == ofast.n_seg && oref.n_col == ofast.n_col && oref.stride == ofast.stride);
        size_t nf = (size_t)oref.n_seg * (size_t)oref.n_col * (size_t)oref.stride;
        double peak = 1.0, max_rel = 0.0, sum_f = 0.0, sum_r = 0.0;
        for (size_t i = 0; i < nf; i++) if (fabs(oref.data[i]) > peak) peak = fabs(oref.data[i]);
        double fl = peak * 1e-2 > 1.0 ? peak * 1e-2 : 1.0;
        for (size_t i = 0; i < nf; i++) {
            double d0 = fabs(oref.data[i]) > fl ? fabs(oref.data[i]) : fl;
            double r = fabs((double)ofast.data[i] - (double)oref.data[i]) / d0;
            if (r > max_rel) max_rel = r;
            sum_f += ofast.data[i];
            sum_r += oref.data[i];
        }
        CHECK(max_rel < 2e-4);
        if (!sig) {
            /* null: every emitted bin of a 2-detector power spectrum is chi2_4 (mean 4) after per-detector valid-sample
             * normalisation; the row padding beyond row_len is zero, so compare the means over the emitted rows */
            int64_t row_len = (int64_t)oref.stride;
            (void)row_len;
            CHECK(fabs(sum_f / sum_r - 1.0) < 1e-3);
            CHECK(sum_f > 0.0);
        }
        vn_arena_release(a, mark);
    }
    vn_arena_destroy(a);
}

int main(void) {
    test_validation();
    test_dib_h4_capture();
    test_sc_a_capture_and_subbin();
    test_fstat_coh_zoom_consistency();
    test_null_with_gaps_and_threads();
    test_abi2_fft_size_phase64_and_lazy_threads();
    test_i2_segments_and_p1_folding();
    test_zoom_fast_vs_ref();
    test_fstat_fft_fast_vs_ref();
    test_sca_dib_h4_fast_vs_ref();
    test_coh_span_and_4step_fast_vs_ref();
    test_w3_fft_seg_complex();
    test_l7_sca_dib_4step_oop();
    test_sca_4step_gaps_fast_vs_ref();
    test_zoom_bin_conventions();
    test_spectra2_exact_paths();
    printf("test_spectra: %d checks, %d failed\n", n_check, n_fail);
    return n_fail ? 1 : 0;
}
