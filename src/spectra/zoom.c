/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * zoom.c -- VN_SPEC_ZOOM: lazy disjoint boxcar Zoom-FFT around survivor bin ranges (N1 Theorem DZ / I10N).
 * Supports both weighted F-statistic (bs->weight != NULL, both merged n_chan == 2 and unmerged n_chan == 1;
 * power 2F or complex Fa/Fb) and unweighted power (bs->weight == NULL, n_chan == 1, chi2_{2 n_det}).
 *
 * Frequency & phase convention (consistent end-to-end with bandseries.c, spectra.c, exec.c, coh_direct.c):
 *   - Request bin indices req[r].{bin_lo, bin_hi} and output out->k0[s] are BASEBAND bins relative to bs->f_het,
 *     so bin k has physical frequency f_phys = bs->f_het + k * df (df = 1 / (P * T_seg)).
 *   - Demodulation is referenced to segment midpoint u = (tau - ref_time_gps) - out->t_mid[s] (u == t when
 *     out->t_mid[s] == 0.0 on single full-span segments), using each column's (col_fd[c], col_fdd[c]).
 *
 * Variants:
 *   - "avx2_fused" (default, EXACT): fused multi-request L1-blocked 2-stream AVX2/scalar block-phasor
 *     boxcar demodulation, zero-copy merged band-series read, full-band zero-trig shift fast path,
 *     and re-anchored output phase recurrence.
 *   - "ref" (callable via VERNIER_SPECTRA_ZOOM_IMPL=ref): original scalar per-sample fp64 cos/sin reference.
 */
#include <math.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#include "spectra_internal.h"

/* Choose power-of-2 boxcar sub-block count M_b satisfying N1 Theorem DZ (P_b = 12 margin), capped at len. */
static int64_t choose_zoom_mb(int64_t n_bins_req, int32_t P, int64_t len) {
    int64_t need = (int64_t)ceil(12.0 * (double)n_bins_req / (double)P);
    if (need < 8) need = 8;
    int64_t mb = 8;
    while (mb < need && mb < len) mb <<= 1;
    if (mb > len) {
        /* Use full segment length via smooth FFT if shorter than decimation size */
        mb = len;
    }
    return mb;
}

#ifdef VN_HAVE_FFTW

/* ------------------------------------------------------------------------------------------------------------------
 * Original reference implementation ("ref"), kept callable for A/B and unit-test verification.
 * ---------------------------------------------------------------------------------------------------------------- */
static vn_status zoom_lazy_ref(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                               const vn_spectra_request *req, int64_t n_req,
                               vn_segspectra *out, vn_counters *cnt) {
    const int32_t n_col = g->n_col;
    const int32_t n_det = bs->n_det;
    const int32_t P = spec->P;
    const double df = g->df_out;
    const int is_fstat = (bs->weight != NULL);
    const int is_complex = (spec->emit == VN_EMIT_COMPLEX);
    if (is_complex && !is_fstat) return VN_EINVAL;

    uint8_t *touched = (uint8_t *)calloc((size_t)g->n_seg, sizeof(uint8_t));
    if (!touched) return VN_ENOMEM;
    for (int64_t r = 0; r < n_req; r++) touched[req[r].seg] = 1;

    for (int32_t s = 0; s < g->n_seg; s++) {
        if (!touched[s]) continue;
        int64_t a = g->j0[s], b = g->j1[s];
        int64_t len = b - a;
        if (is_fstat) {
            double A = 0.0, B = 0.0, C = 0.0;
            vn_segment_abc(bs, a, b, &A, &B, &C);
            out->abc[s * 3 + 0] = A;
            out->abc[s * 3 + 1] = B;
            out->abc[s * 3 + 2] = C;
            double D = A * B - C * C;
            out->seg_active[s] = is_complex
                                     ? (uint8_t)(len > 0 && (A > 0.0 || B > 0.0))
                                     : (uint8_t)(len > 0 && D > 1.0e-12 * (A * B + 1.0e-300));
        } else {
            int any = 0;
            for (int32_t d = 0; d < n_det; d++) {
                if (!bs->valid) { if (len > 0) any = 1; break; }
                for (int64_t j = 0; j < len; j++) {
                    if (vn_bs_is_valid(bs, d, a + j)) { any = 1; break; }
                }
                if (any) break;
            }
            out->seg_active[s] = (uint8_t)any;
        }
    }
    free(touched);

    int64_t *req_mb = (int64_t *)malloc(sizeof(int64_t) * (size_t)n_req);
    int64_t *req_lfft = (int64_t *)malloc(sizeof(int64_t) * (size_t)n_req);
    fftwf_plan *req_plan = (fftwf_plan *)malloc(sizeof(fftwf_plan) * (size_t)n_req);
    if (!req_mb || !req_lfft || !req_plan) {
        free(req_mb); free(req_lfft); free(req_plan);
        return VN_ENOMEM;
    }
    for (int64_t r = 0; r < n_req; r++) {
        int32_t s = req[r].seg;
        int64_t len = g->j1[s] - g->j0[s];
        int64_t nb = req[r].bin_hi - req[r].bin_lo;
        int64_t mb = (len > 0) ? choose_zoom_mb(nb, P, len) : 8;
        int64_t lfft = vn_fft_next_size(mb * (int64_t)P);
        if (lfft < 2) lfft = 2;
        req_mb[r] = mb;
        req_lfft[r] = lfft;
        vn_status st = vn_fft_plan_get(lfft, FFTW_FORWARD, &req_plan[r]);
        if (st != VN_OK) {
            free(req_mb); free(req_lfft); free(req_plan);
            return st;
        }
    }

    uint64_t *req_nfft = (uint64_t *)calloc((size_t)n_req, sizeof(uint64_t));
    if (!req_nfft) {
        free(req_mb); free(req_lfft); free(req_plan);
        return VN_ENOMEM;
    }

    uint64_t total_zoom_samp = 0;
    uint64_t total_fstat = 0;
    int oom = 0;

    #pragma omp parallel if(!omp_in_parallel()) reduction(+:total_zoom_samp, total_fstat) reduction(|:oom)
    {
        vn_prec_thread_init();

        #pragma omp for schedule(dynamic, 1)
        for (int64_t r = 0; r < n_req; r++) {
            if (oom) continue;
            int32_t s = req[r].seg;
            int32_t c = req[r].col;
            if (!out->seg_active[s]) continue;

            int64_t a = g->j0[s], b = g->j1[s];
            int64_t len = b - a;
            int64_t mb = req_mb[r];
            int64_t lfft = req_lfft[r];
            fftwf_plan plan = req_plan[r];

            int64_t k_center = req[r].bin_lo + (req[r].bin_hi - req[r].bin_lo) / 2;
            double f_center = (double)k_center * df;
            double fdc = out->col_fd[c];
            double fddc = out->col_fdd[c];
            double t_start = ((bs->t0_gps + (double)a * bs->dt) - bs->ref_time_gps) - out->t_mid[s];

            if (is_fstat) {
                fftwf_complex *in_a = fftwf_alloc_complex((size_t)lfft);
                fftwf_complex *in_b = fftwf_alloc_complex((size_t)lfft);
                fftwf_complex *out_a = fftwf_alloc_complex((size_t)lfft);
                fftwf_complex *out_b = fftwf_alloc_complex((size_t)lfft);
                if (!in_a || !in_b || !out_a || !out_b) {
                    if (in_a) fftwf_free(in_a);
                    if (in_b) fftwf_free(in_b);
                    if (out_a) fftwf_free(out_a);
                    if (out_b) fftwf_free(out_b);
                    oom = 1;
                    continue;
                }
                memset(in_a, 0, sizeof(fftwf_complex) * (size_t)lfft);
                memset(in_b, 0, sizeof(fftwf_complex) * (size_t)lfft);

                for (int64_t q = 0; q < mb; q++) {
                    int64_t s0 = (q * len) / mb;
                    int64_t s1 = ((q + 1) * len) / mb;
                    double acc_ar = 0.0, acc_ai = 0.0, acc_br = 0.0, acc_bi = 0.0;
                    for (int64_t j = s0; j < s1; j++) {
                        double t = t_start + (double)j * bs->dt;
                        double cyc = -(f_center + (0.5 * fdc + (fddc / 6.0) * t) * t) * t;
                        cyc -= floor(cyc);
                        double ang = VN_TWO_PI * cyc;
                        double cr = cos(ang), ci = sin(ang);
                        double sr_a = 0.0, si_a = 0.0, sr_b = 0.0, si_b = 0.0;
                        for (int32_t d = 0; d < n_det; d++) {
                            if (bs->valid && !vn_bs_is_valid(bs, d, a + j)) continue;
                            if (bs->n_chan == 2) {
                                sr_a += (double)vn_bs_re(bs, d, 0)[a + j];
                                si_a += (double)vn_bs_im(bs, d, 0)[a + j];
                                sr_b += (double)vn_bs_re(bs, d, 1)[a + j];
                                si_b += (double)vn_bs_im(bs, d, 1)[a + j];
                            } else {
                                double aw = (double)vn_bs_wa(bs, d)[a + j];
                                double bw = (double)vn_bs_wb(bs, d)[a + j];
                                double zr = (double)vn_bs_re(bs, d, 0)[a + j];
                                double zi = (double)vn_bs_im(bs, d, 0)[a + j];
                                sr_a += aw * zr;
                                si_a += aw * zi;
                                sr_b += bw * zr;
                                si_b += bw * zi;
                            }
                        }
                        acc_ar += sr_a * cr - si_a * ci;
                        acc_ai += sr_a * ci + si_a * cr;
                        acc_br += sr_b * cr - si_b * ci;
                        acc_bi += sr_b * ci + si_b * cr;
                    }
                    in_a[q][0] = (float)acc_ar; in_a[q][1] = (float)acc_ai;
                    in_b[q][0] = (float)acc_br; in_b[q][1] = (float)acc_bi;
                }
                total_zoom_samp += (uint64_t)len;

                fftwf_execute_dft(plan, in_a, out_a);
                fftwf_execute_dft(plan, in_b, out_b);
                req_nfft[r] = 2;

                double A = out->abc[s * 3 + 0], B = out->abc[s * 3 + 1], C = out->abc[s * 3 + 2];
                double D = A * B - C * C;
                float fA = (!is_complex && D > 0.0) ? (float)(2.0 * A / D) : 0.0f;
                float fB = (!is_complex && D > 0.0) ? (float)(2.0 * B / D) : 0.0f;
                float f2C = (!is_complex && D > 0.0) ? (float)(-4.0 * C / D) : 0.0f;

                double T_act = (double)len * bs->dt;
                double dt_box = T_act / (double)mb;
                double df_z = 1.0 / ((double)lfft * dt_box);
                for (int64_t k = req[r].bin_lo; k < req[r].bin_hi; k++) {
                    int64_t dk = (int64_t)llround(((double)(k - k_center) * df) / df_z);
                    int64_t idx = dk % lfft;
                    if (idx < 0) idx += lfft;
                    float ar = out_a[idx][0], ai = out_a[idx][1];
                    float br = out_b[idx][0], bi = out_b[idx][1];
                    int64_t slot = (k - out->k0[s]) + (int64_t)g->pad_bins;
                    if (is_complex) {
                        double cyc = -(double)(k - k_center) * df * (t_start + 0.5 * dt_box);
                        cyc -= floor(cyc);
                        float rrf = (float)cos(VN_TWO_PI * cyc);
                        float rif = (float)sin(VN_TWO_PI * cyc);
                        float *dst4 = out->data + (((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride + (size_t)slot) * 4u;
                        dst4[0] = ar * rrf - ai * rif;
                        dst4[1] = ar * rif + ai * rrf;
                        dst4[2] = br * rrf - bi * rif;
                        dst4[3] = br * rif + bi * rrf;
                    } else {
                        float *dst = out->data + ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride;
                        dst[slot] = fB * (ar * ar + ai * ai) + fA * (br * br + bi * bi) + f2C * (ar * br + ai * bi);
                        total_fstat += 1;
                    }
                }
                fftwf_free(in_a); fftwf_free(in_b); fftwf_free(out_a); fftwf_free(out_b);
            } else {
                fftwf_complex *in = fftwf_alloc_complex((size_t)lfft);
                fftwf_complex *fftout = fftwf_alloc_complex((size_t)lfft);
                if (!in || !fftout) {
                    if (in) fftwf_free(in);
                    if (fftout) fftwf_free(fftout);
                    oom = 1;
                    continue;
                }
                float *dst = out->data + ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride;
                for (int64_t k = req[r].bin_lo; k < req[r].bin_hi; k++) {
                    dst[(k - out->k0[s]) + (int64_t)g->pad_bins] = 0.0f;
                }
                double T_act = (double)len * bs->dt;
                double df_z = (double)mb / ((double)lfft * T_act);

                uint64_t nfft_r = 0;
                for (int32_t d = 0; d < n_det; d++) {
                    memset(in, 0, sizeof(fftwf_complex) * (size_t)lfft);
                    int64_t n_valid = 0;
                    const float *re = vn_bs_re(bs, d, 0) + a;
                    const float *im = vn_bs_im(bs, d, 0) + a;

                    for (int64_t q = 0; q < mb; q++) {
                        int64_t s0 = (q * len) / mb;
                        int64_t s1 = ((q + 1) * len) / mb;
                        double acc_r = 0.0, acc_i = 0.0;
                        for (int64_t j = s0; j < s1; j++) {
                            if (bs->valid && !vn_bs_is_valid(bs, d, a + j)) continue;
                            double t = t_start + (double)j * bs->dt;
                            double cyc = -(f_center + (0.5 * fdc + (fddc / 6.0) * t) * t) * t;
                            cyc -= floor(cyc);
                            double ang = VN_TWO_PI * cyc;
                            double cr = cos(ang), ci = sin(ang);
                            double zr = (double)re[j], zi = (double)im[j];
                            acc_r += zr * cr - zi * ci;
                            acc_i += zr * ci + zi * cr;
                            n_valid++;
                        }
                        in[q][0] = (float)acc_r;
                        in[q][1] = (float)acc_i;
                    }
                    total_zoom_samp += (uint64_t)len;
                    if (n_valid <= 0) continue;

                    fftwf_execute_dft(plan, in, fftout);
                    nfft_r++;

                    float scale = (float)(2.0 / (double)n_valid);
                    for (int64_t k = req[r].bin_lo; k < req[r].bin_hi; k++) {
                        int64_t dk = (int64_t)llround(((double)(k - k_center) * df) / df_z);
                        int64_t idx = dk % lfft;
                        if (idx < 0) idx += lfft;
                        float or_ = fftout[idx][0], oi_ = fftout[idx][1];
                        int64_t slot = (k - out->k0[s]) + (int64_t)g->pad_bins;
                        dst[slot] += scale * (or_ * or_ + oi_ * oi_);
                    }
                }
                req_nfft[r] = nfft_r;
                fftwf_free(in);
                fftwf_free(fftout);
            }
        }
    }

    if (!oom) {
        for (int64_t r = 0; r < n_req; r++) {
            if (req_nfft[r] > 0) {
                vn_status st = vn_count_fft(cnt, req_lfft[r], req_nfft[r]);
                if (st != VN_OK) {
                    free(req_mb); free(req_lfft); free(req_plan); free(req_nfft);
                    return st;
                }
            }
        }
        vn_count(cnt, VN_U_ZOOM_SAMPLE, total_zoom_samp);
        vn_count(cnt, VN_U_FSTAT_BIN, total_fstat);
    }

    free(req_mb); free(req_lfft); free(req_plan); free(req_nfft);
    return oom ? VN_ENOMEM : VN_OK;
}

/* ------------------------------------------------------------------------------------------------------------------
 * Fast EXACT variant ("avx2_fused"):
 *  - L1-blocked (B = 256) fused multi-request boxcar demodulation (up to ZOOM_KGRP = 8 requests per group
 *    sharing the same (seg, mb), reading DRAM once for all requests in the group).
 *  - 2-stream 16-sample/iter AVX2 linear phasor recurrence (with exact fp64 block-midpoint tangent anchor
 *    and automatic nonlinear error guard < 2e-6 cycles -> exact fp64 fallback on extreme chirps).
 *  - Zero-copy direct read on merged unmasked bandseries; L1 stack merge on unmerged/gapped series.
 *  - Full-band (mb == len) fast path with zero-trig FFT bin shift when f_center is an exact FFT bin,
 *    plus re-anchored fp64 output phase recurrence.
 * ---------------------------------------------------------------------------------------------------------------- */
#define ZOOM_BLK  512
#define ZOOM_KGRP 8

#if VN_USE_AVX2
static inline float hsum256_ps(__m256 v) {
    __m128 lo = _mm256_castps256_ps128(v);
    __m128 hi = _mm256_extractf128_ps(v, 1);
    __m128 s = _mm_add_ps(lo, hi);
    __m128 sh = _mm_movehl_ps(s, s);
    s = _mm_add_ps(s, sh);
    sh = _mm_shuffle_ps(s, s, 0x1);
    return _mm_cvtss_f32(_mm_add_ss(s, sh));
}
#endif

/* Precomputed constant-frequency phasor state for a request with fdc == 0 && fddc == 0. */
typedef struct {
    int is_const;
    double dcyc;
    double e1r, e1i;
    double e8r, e8i;
    double e_blk_r, e_blk_i;
    float s8r, s8i;
    float s16r, s16i;
    float q0r[8], q0i[8]; /* relative offsets exp(2*pi*i * k * dcyc), k = 0..7 */
    float q1r[8], q1i[8]; /* relative offsets exp(2*pi*i * (k+8) * dcyc), k = 0..7 */
} zoom_cphase;

static void zoom_cphase_init(zoom_cphase *cp, double f_center, double fdc, double fddc, double dt) {
    if (fdc != 0.0 || fddc != 0.0) {
        cp->is_const = 0;
        return;
    }
    cp->is_const = 1;
    double dcyc = -f_center * dt;
    dcyc -= floor(dcyc);
    cp->dcyc = dcyc;
    double dang = VN_TWO_PI * dcyc;
    double e1r = cos(dang), e1i = sin(dang);
    double e2r = e1r * e1r - e1i * e1i, e2i = 2.0 * e1r * e1i;
    double e4r = e2r * e2r - e2i * e2i, e4i = 2.0 * e2r * e2i;
    double e8r = e4r * e4r - e4i * e4i, e8i = 2.0 * e4r * e4i;
    double e16r = e8r * e8r - e8i * e8i, e16i = 2.0 * e8r * e8i;
    double e32r = e16r * e16r - e16i * e16i, e32i = 2.0 * e16r * e16i;
    double e64r = e32r * e32r - e32i * e32i, e64i = 2.0 * e32r * e32i;
    double e128r = e64r * e64r - e64i * e64i, e128i = 2.0 * e64r * e64i;
    double e256r = e128r * e128r - e128i * e128i, e256i = 2.0 * e128r * e128i;
    double e512r = e256r * e256r - e256i * e256i, e512i = 2.0 * e256r * e256i;
    cp->e1r = e1r; cp->e1i = e1i;
    cp->e8r = e8r; cp->e8i = e8i;
    cp->e_blk_r = e512r; cp->e_blk_i = e512i;
    cp->s8r = (float)e8r; cp->s8i = (float)e8i;
    cp->s16r = (float)e16r; cp->s16i = (float)e16i;
    double cr = 1.0, ci = 0.0;
    for (int k = 0; k < 8; k++) {
        cp->q0r[k] = (float)cr;
        cp->q0i[k] = (float)ci;
        cp->q1r[k] = (float)(cr * e8r - ci * e8i);
        cp->q1i[k] = (float)(cr * e8i + ci * e8r);
        double nr = cr * e1r - ci * e1i;
        ci = cr * e1i + ci * e1r;
        cr = nr;
    }
}

/* Single const-frequency request demod with pre-anchored fp64 phase (p0d_r, p0d_i) -> ZERO trig calls! */
static inline void zoom_demod_accum_ab_const1(const float *ar, const float *ai, const float *br, const float *bi,
                                              int64_t n, double p0d_r, double p0d_i, const zoom_cphase *cp,
                                              double *acc_ar, double *acc_ai, double *acc_br, double *acc_bi) {
#if VN_USE_AVX2
    if (n >= 16) {
        __m256 vbr0 = _mm256_set1_ps((float)p0d_r);
        __m256 vbi0 = _mm256_set1_ps((float)p0d_i);
        __m256 q0r = _mm256_loadu_ps(cp->q0r), q0i = _mm256_loadu_ps(cp->q0i);
        __m256 q1r = _mm256_loadu_ps(cp->q1r), q1i = _mm256_loadu_ps(cp->q1i);
        __m256 p0r = _mm256_fnmadd_ps(vbi0, q0i, _mm256_mul_ps(vbr0, q0r));
        __m256 p0i = _mm256_fmadd_ps(vbi0, q0r, _mm256_mul_ps(vbr0, q0i));
        __m256 p1r = _mm256_fnmadd_ps(vbi0, q1i, _mm256_mul_ps(vbr0, q1r));
        __m256 p1i = _mm256_fmadd_ps(vbi0, q1r, _mm256_mul_ps(vbr0, q1i));
        __m256 sr = _mm256_set1_ps(cp->s16r), si = _mm256_set1_ps(cp->s16i);

        __m256 var = _mm256_setzero_ps(), vai = _mm256_setzero_ps();
        __m256 vbr = _mm256_setzero_ps(), vbi = _mm256_setzero_ps();

        int64_t m = 0;
        for (; m + 16 <= n; m += 16) {
            __m256 x0r = _mm256_loadu_ps(ar + m), x0i = _mm256_loadu_ps(ai + m);
            var = _mm256_fmadd_ps(x0r, p0r, _mm256_fnmadd_ps(x0i, p0i, var));
            vai = _mm256_fmadd_ps(x0r, p0i, _mm256_fmadd_ps(x0i, p0r, vai));

            __m256 y0r = _mm256_loadu_ps(br + m), y0i = _mm256_loadu_ps(bi + m);
            vbr = _mm256_fmadd_ps(y0r, p0r, _mm256_fnmadd_ps(y0i, p0i, vbr));
            vbi = _mm256_fmadd_ps(y0r, p0i, _mm256_fmadd_ps(y0i, p0r, vbi));

            __m256 np0r = _mm256_fnmadd_ps(p0i, si, _mm256_mul_ps(p0r, sr));
            __m256 np0i = _mm256_fmadd_ps(p0i, sr, _mm256_mul_ps(p0r, si));
            p0r = np0r; p0i = np0i;

            __m256 x1r = _mm256_loadu_ps(ar + m + 8), x1i = _mm256_loadu_ps(ai + m + 8);
            var = _mm256_fmadd_ps(x1r, p1r, _mm256_fnmadd_ps(x1i, p1i, var));
            vai = _mm256_fmadd_ps(x1r, p1i, _mm256_fmadd_ps(x1i, p1r, vai));

            __m256 y1r = _mm256_loadu_ps(br + m + 8), y1i = _mm256_loadu_ps(bi + m + 8);
            vbr = _mm256_fmadd_ps(y1r, p1r, _mm256_fnmadd_ps(y1i, p1i, vbr));
            vbi = _mm256_fmadd_ps(y1r, p1i, _mm256_fmadd_ps(y1i, p1r, vbi));

            __m256 np1r = _mm256_fnmadd_ps(p1i, si, _mm256_mul_ps(p1r, sr));
            __m256 np1i = _mm256_fmadd_ps(p1i, sr, _mm256_mul_ps(p1r, si));
            p1r = np1r; p1i = np1i;
        }
        if (m + 8 <= n) {
            __m256 x0r = _mm256_loadu_ps(ar + m), x0i = _mm256_loadu_ps(ai + m);
            var = _mm256_fmadd_ps(x0r, p0r, _mm256_fnmadd_ps(x0i, p0i, var));
            vai = _mm256_fmadd_ps(x0r, p0i, _mm256_fmadd_ps(x0i, p0r, vai));

            __m256 y0r = _mm256_loadu_ps(br + m), y0i = _mm256_loadu_ps(bi + m);
            vbr = _mm256_fmadd_ps(y0r, p0r, _mm256_fnmadd_ps(y0i, p0i, vbr));
            vbi = _mm256_fmadd_ps(y0r, p0i, _mm256_fmadd_ps(y0i, p0r, vbi));
            m += 8;
        }
        double sar = *acc_ar + (double)hsum256_ps(var);
        double sai = *acc_ai + (double)hsum256_ps(vai);
        double sbr = *acc_br + (double)hsum256_ps(vbr);
        double sbi = *acc_bi + (double)hsum256_ps(vbi);
        if (m < n) {
            /* Advance fp64 phase to m using e8 steps (at most 63 steps, zero trig!) */
            double tr = p0d_r, ti = p0d_i;
            int64_t steps8 = m >> 3;
            for (int64_t s8 = 0; s8 < steps8; s8++) {
                double nr = tr * cp->e8r - ti * cp->e8i;
                ti = tr * cp->e8i + ti * cp->e8r;
                tr = nr;
            }
            for (; m < n; m++) {
                double a_r = (double)ar[m], a_i = (double)ai[m];
                double b_r = (double)br[m], b_i = (double)bi[m];
                sar += a_r * tr - a_i * ti;
                sai += a_r * ti + a_i * tr;
                sbr += b_r * tr - b_i * ti;
                sbi += b_r * ti + b_i * tr;
                double nr = tr * cp->e1r - ti * cp->e1i;
                ti = tr * cp->e1i + ti * cp->e1r;
                tr = nr;
            }
        }
        *acc_ar = sar; *acc_ai = sai; *acc_br = sbr; *acc_bi = sbi;
        return;
    }
#endif
    double sar = *acc_ar, sai = *acc_ai, sbr = *acc_br, sbi = *acc_bi;
    double cr = p0d_r, ci = p0d_i;
    for (int64_t m = 0; m < n; m++) {
        double a_r = (double)ar[m], a_i = (double)ai[m];
        double b_r = (double)br[m], b_i = (double)bi[m];
        sar += a_r * cr - a_i * ci;
        sai += a_r * ci + a_i * cr;
        sbr += b_r * cr - b_i * ci;
        sbi += b_r * ci + b_i * cr;
        double nr = cr * cp->e1r - ci * cp->e1i;
        ci = cr * cp->e1i + ci * cp->e1r;
        cr = nr;
    }
    *acc_ar = sar; *acc_ai = sai; *acc_br = sbr; *acc_bi = sbi;
}

/* Fused 2-request const-frequency demod: reads (ar, ai, br, bi) ONCE for 2 requests, zero trig calls! */
static inline void zoom_demod_accum_ab_const2(const float *ar, const float *ai, const float *br, const float *bi,
                                              int64_t n,
                                              double p0d_r, double p0d_i, const zoom_cphase *cp0,
                                              double p1d_r, double p1d_i, const zoom_cphase *cp1,
                                              double *acc_ar0, double *acc_ai0, double *acc_br0, double *acc_bi0,
                                              double *acc_ar1, double *acc_ai1, double *acc_br1, double *acc_bi1) {
#if VN_USE_AVX2
    if (n >= 8) {
        __m256 v0r = _mm256_set1_ps((float)p0d_r), v0i = _mm256_set1_ps((float)p0d_i);
        __m256 q0r = _mm256_loadu_ps(cp0->q0r), q0i = _mm256_loadu_ps(cp0->q0i);
        __m256 p0r = _mm256_fnmadd_ps(v0i, q0i, _mm256_mul_ps(v0r, q0r));
        __m256 p0i = _mm256_fmadd_ps(v0i, q0r, _mm256_mul_ps(v0r, q0i));

        __m256 v1r = _mm256_set1_ps((float)p1d_r), v1i = _mm256_set1_ps((float)p1d_i);
        __m256 q1r = _mm256_loadu_ps(cp1->q0r), q1i = _mm256_loadu_ps(cp1->q0i);
        __m256 p1r = _mm256_fnmadd_ps(v1i, q1i, _mm256_mul_ps(v1r, q1r));
        __m256 p1i = _mm256_fmadd_ps(v1i, q1r, _mm256_mul_ps(v1r, q1i));

        __m256 a0r = _mm256_setzero_ps(), a0i = _mm256_setzero_ps();
        __m256 b0r = _mm256_setzero_ps(), b0i = _mm256_setzero_ps();
        __m256 a1r = _mm256_setzero_ps(), a1i = _mm256_setzero_ps();
        __m256 b1r = _mm256_setzero_ps(), b1i = _mm256_setzero_ps();

        int64_t m = 0;
        for (; m + 8 <= n; m += 8) {
            __m256 xr = _mm256_loadu_ps(ar + m), xi = _mm256_loadu_ps(ai + m);
            a0r = _mm256_fmadd_ps(xr, p0r, _mm256_fnmadd_ps(xi, p0i, a0r));
            a0i = _mm256_fmadd_ps(xr, p0i, _mm256_fmadd_ps(xi, p0r, a0i));
            a1r = _mm256_fmadd_ps(xr, p1r, _mm256_fnmadd_ps(xi, p1i, a1r));
            a1i = _mm256_fmadd_ps(xr, p1i, _mm256_fmadd_ps(xi, p1r, a1i));

            __m256 yr = _mm256_loadu_ps(br + m), yi = _mm256_loadu_ps(bi + m);
            b0r = _mm256_fmadd_ps(yr, p0r, _mm256_fnmadd_ps(yi, p0i, b0r));
            b0i = _mm256_fmadd_ps(yr, p0i, _mm256_fmadd_ps(yi, p0r, b0i));
            b1r = _mm256_fmadd_ps(yr, p1r, _mm256_fnmadd_ps(yi, p1i, b1r));
            b1i = _mm256_fmadd_ps(yr, p1i, _mm256_fmadd_ps(yi, p1r, b1i));

            __m256 s0r = _mm256_set1_ps(cp0->s8r), s0i = _mm256_set1_ps(cp0->s8i);
            __m256 np0r = _mm256_fnmadd_ps(p0i, s0i, _mm256_mul_ps(p0r, s0r));
            __m256 np0i = _mm256_fmadd_ps(p0i, s0r, _mm256_mul_ps(p0r, s0i));
            p0r = np0r; p0i = np0i;

            __m256 s1r = _mm256_set1_ps(cp1->s8r), s1i = _mm256_set1_ps(cp1->s8i);
            __m256 np1r = _mm256_fnmadd_ps(p1i, s1i, _mm256_mul_ps(p1r, s1r));
            __m256 np1i = _mm256_fmadd_ps(p1i, s1r, _mm256_mul_ps(p1r, s1i));
            p1r = np1r; p1i = np1i;
        }
        *acc_ar0 += (double)hsum256_ps(a0r); *acc_ai0 += (double)hsum256_ps(a0i);
        *acc_br0 += (double)hsum256_ps(b0r); *acc_bi0 += (double)hsum256_ps(b0i);
        *acc_ar1 += (double)hsum256_ps(a1r); *acc_ai1 += (double)hsum256_ps(a1i);
        *acc_br1 += (double)hsum256_ps(b1r); *acc_bi1 += (double)hsum256_ps(b1i);
        if (m < n) {
            double t0r = p0d_r, t0i = p0d_i, t1r = p1d_r, t1i = p1d_i;
            int64_t steps8 = m >> 3;
            for (int64_t s8 = 0; s8 < steps8; s8++) {
                double n0 = t0r * cp0->e8r - t0i * cp0->e8i; t0i = t0r * cp0->e8i + t0i * cp0->e8r; t0r = n0;
                double n1 = t1r * cp1->e8r - t1i * cp1->e8i; t1i = t1r * cp1->e8i + t1i * cp1->e8r; t1r = n1;
            }
            for (; m < n; m++) {
                double xr = (double)ar[m], xi = (double)ai[m], yr = (double)br[m], yi = (double)bi[m];
                *acc_ar0 += xr * t0r - xi * t0i; *acc_ai0 += xr * t0i + xi * t0r;
                *acc_br0 += yr * t0r - yi * t0i; *acc_bi0 += yr * t0i + yi * t0r;
                *acc_ar1 += xr * t1r - xi * t1i; *acc_ai1 += xr * t1i + xi * t1r;
                *acc_br1 += yr * t1r - yi * t1i; *acc_bi1 += yr * t1i + yi * t1r;
                double n0 = t0r * cp0->e1r - t0i * cp0->e1i; t0i = t0r * cp0->e1i + t0i * cp0->e1r; t0r = n0;
                double n1 = t1r * cp1->e1r - t1i * cp1->e1i; t1i = t1r * cp1->e1i + t1i * cp1->e1r; t1r = n1;
            }
        }
        return;
    }
#endif
    zoom_demod_accum_ab_const1(ar, ai, br, bi, n, p0d_r, p0d_i, cp0, acc_ar0, acc_ai0, acc_br0, acc_bi0);
    zoom_demod_accum_ab_const1(ar, ai, br, bi, n, p1d_r, p1d_i, cp1, acc_ar1, acc_ai1, acc_br1, acc_bi1);
}

/* Apply a common quadratic+cubic chirp exp(-2*pi*i*(0.5*fdc*t^2 + (fddc/6)*t^3)) ONCE over an L1-resident
 * block [j0, j0 + n) (n <= ZOOM_BLK) into (car, cai, cbr, cbi) so all K requests in a group with identical
 * (fdc, fddc) reduce to pure constant-frequency zoom_demod_accum_ab_const2! */
static inline void zoom_apply_common_chirp_ab(const float *ar, const float *ai, const float *br, const float *bi,
                                              int64_t j0, int64_t n, double t_start, double dt,
                                              double fdc, double fddc, int linear_ok,
                                              float *car, float *cai, float *cbr, float *cbi) {
    if (!linear_ok) {
        for (int64_t m = 0; m < n; m++) {
            double t = t_start + (double)(j0 + m) * dt;
            double cyc = -(0.5 * fdc * t * t + (fddc / 6.0) * t * t * t);
            cyc -= floor(cyc);
            double ang = VN_TWO_PI * cyc;
            float cr = (float)cos(ang), ci = (float)sin(ang);
            float xr = ar[m], xi = ai[m], yr = br[m], yi = bi[m];
            car[m] = xr * cr - xi * ci; cai[m] = xr * ci + xi * cr;
            cbr[m] = yr * cr - yi * ci; cbi[m] = yr * ci + yi * cr;
        }
        return;
    }
    double t_m = t_start + ((double)j0 + 0.5 * (double)(n - 1)) * dt;
    double t0 = t_start + (double)j0 * dt;
    double f_inst = fdc * t_m + 0.5 * fddc * t_m * t_m;
    double cyc_m = -(0.5 * fdc * t_m * t_m + (fddc / 6.0) * t_m * t_m * t_m);
    double cyc0 = cyc_m - f_inst * (t0 - t_m);
    cyc0 -= floor(cyc0);
    double dcyc = -f_inst * dt;
    dcyc -= floor(dcyc);
    double p0r_d = cos(VN_TWO_PI * cyc0), p0i_d = sin(VN_TWO_PI * cyc0);
    double e1r = cos(VN_TWO_PI * dcyc), e1i = sin(VN_TWO_PI * dcyc);
#if VN_USE_AVX2
    if (n >= 16) {
        double e2r = e1r * e1r - e1i * e1i, e2i = 2.0 * e1r * e1i;
        double e4r = e2r * e2r - e2i * e2i, e4i = 2.0 * e2r * e2i;
        double e8r = e4r * e4r - e4i * e4i, e8i = 2.0 * e4r * e4i;
        double e16r = e8r * e8r - e8i * e8i, e16i = 2.0 * e8r * e8i;
        float q0r[8], q0i[8], q1r[8], q1i[8];
        double cr = p0r_d, ci = p0i_d;
        for (int l = 0; l < 8; l++) {
            q0r[l] = (float)cr; q0i[l] = (float)ci;
            q1r[l] = (float)(cr * e8r - ci * e8i);
            q1i[l] = (float)(cr * e8i + ci * e8r);
            double nr = cr * e1r - ci * e1i; ci = cr * e1i + ci * e1r; cr = nr;
        }
        __m256 p0r = _mm256_loadu_ps(q0r), p0i = _mm256_loadu_ps(q0i);
        __m256 p1r = _mm256_loadu_ps(q1r), p1i = _mm256_loadu_ps(q1i);
        __m256 sr = _mm256_set1_ps((float)e16r), si = _mm256_set1_ps((float)e16i);
        int64_t m = 0;
        for (; m + 16 <= n; m += 16) {
            __m256 x0r = _mm256_loadu_ps(ar + m), x0i = _mm256_loadu_ps(ai + m);
            _mm256_storeu_ps(car + m, _mm256_fnmadd_ps(x0i, p0i, _mm256_mul_ps(x0r, p0r)));
            _mm256_storeu_ps(cai + m, _mm256_fmadd_ps(x0i, p0r, _mm256_mul_ps(x0r, p0i)));
            __m256 y0r = _mm256_loadu_ps(br + m), y0i = _mm256_loadu_ps(bi + m);
            _mm256_storeu_ps(cbr + m, _mm256_fnmadd_ps(y0i, p0i, _mm256_mul_ps(y0r, p0r)));
            _mm256_storeu_ps(cbi + m, _mm256_fmadd_ps(y0i, p0r, _mm256_mul_ps(y0r, p0i)));
            __m256 np0r = _mm256_fnmadd_ps(p0i, si, _mm256_mul_ps(p0r, sr));
            __m256 np0i = _mm256_fmadd_ps(p0i, sr, _mm256_mul_ps(p0r, si));
            p0r = np0r; p0i = np0i;

            __m256 x1r = _mm256_loadu_ps(ar + m + 8), x1i = _mm256_loadu_ps(ai + m + 8);
            _mm256_storeu_ps(car + m + 8, _mm256_fnmadd_ps(x1i, p1i, _mm256_mul_ps(x1r, p1r)));
            _mm256_storeu_ps(cai + m + 8, _mm256_fmadd_ps(x1i, p1r, _mm256_mul_ps(x1r, p1i)));
            __m256 y1r = _mm256_loadu_ps(br + m + 8), y1i = _mm256_loadu_ps(bi + m + 8);
            _mm256_storeu_ps(cbr + m + 8, _mm256_fnmadd_ps(y1i, p1i, _mm256_mul_ps(y1r, p1r)));
            _mm256_storeu_ps(cbi + m + 8, _mm256_fmadd_ps(y1i, p1r, _mm256_mul_ps(y1r, p1i)));
            __m256 np1r = _mm256_fnmadd_ps(p1i, si, _mm256_mul_ps(p1r, sr));
            __m256 np1i = _mm256_fmadd_ps(p1i, sr, _mm256_mul_ps(p1r, si));
            p1r = np1r; p1i = np1i;
        }
        if (m < n) {
            double ct = cyc0 + (double)m * dcyc; ct -= floor(ct);
            double tr = cos(VN_TWO_PI * ct), ti = sin(VN_TWO_PI * ct);
            for (; m < n; m++) {
                float fr = (float)tr, fi = (float)ti;
                float xr = ar[m], xi = ai[m], yr = br[m], yi = bi[m];
                car[m] = xr * fr - xi * fi; cai[m] = xr * fi + xi * fr;
                cbr[m] = yr * fr - yi * fi; cbi[m] = yr * fi + yi * fr;
                double nr = tr * e1r - ti * e1i; ti = tr * e1i + ti * e1r; tr = nr;
            }
        }
        return;
    }
#endif
    double tr = p0r_d, ti = p0i_d;
    for (int64_t m = 0; m < n; m++) {
        float fr = (float)tr, fi = (float)ti;
        float xr = ar[m], xi = ai[m], yr = br[m], yi = bi[m];
        car[m] = xr * fr - xi * fi; cai[m] = xr * fi + xi * fr;
        cbr[m] = yr * fr - yi * fi; cbi[m] = yr * fi + yi * fr;
        double nr = tr * e1r - ti * e1i; ti = tr * e1i + ti * e1r; tr = nr;
    }
}

/* Merge detectors and apply valid bitmask for a short L1-resident chunk [a + j0, a + j0 + n) (n <= ZOOM_BLK).
 * Handles both n_chan == 2 (pre-weighted (x_a, x_b)) and n_chan == 1 (unmerged z weighted by (wa, wb)).
 * Returns 1 if any valid sample existed, 0 if all detectors were masked out. */
static inline int zoom_load_chunk_ab(const vn_bandseries *bs, int64_t a, int64_t j0, int64_t n,
                                     float *ar, float *ai, float *br, float *bi) {
    int any = 0;
    int first = 1;
    for (int32_t d = 0; d < bs->n_det; d++) {
        int vs = vn_bs_range_valid_state(bs, d, a + j0, n);
        if (vs == 0) continue;
        any = 1;
        if (bs->n_chan == 2) {
            const float *dar = vn_bs_re(bs, d, 0) + a + j0;
            const float *dai = vn_bs_im(bs, d, 0) + a + j0;
            const float *dbr = vn_bs_re(bs, d, 1) + a + j0;
            const float *dbi = vn_bs_im(bs, d, 1) + a + j0;
            if (vs == 1) {
                if (first) {
                    memcpy(ar, dar, sizeof(float) * (size_t)n);
                    memcpy(ai, dai, sizeof(float) * (size_t)n);
                    memcpy(br, dbr, sizeof(float) * (size_t)n);
                    memcpy(bi, dbi, sizeof(float) * (size_t)n);
                    first = 0;
                } else {
                    int64_t m = 0;
#if VN_USE_AVX2
                    for (; m + 8 <= n; m += 8) {
                        _mm256_storeu_ps(ar + m, _mm256_add_ps(_mm256_loadu_ps(ar + m), _mm256_loadu_ps(dar + m)));
                        _mm256_storeu_ps(ai + m, _mm256_add_ps(_mm256_loadu_ps(ai + m), _mm256_loadu_ps(dai + m)));
                        _mm256_storeu_ps(br + m, _mm256_add_ps(_mm256_loadu_ps(br + m), _mm256_loadu_ps(dbr + m)));
                        _mm256_storeu_ps(bi + m, _mm256_add_ps(_mm256_loadu_ps(bi + m), _mm256_loadu_ps(dbi + m)));
                    }
#endif
                    for (; m < n; m++) {
                        ar[m] += dar[m]; ai[m] += dai[m];
                        br[m] += dbr[m]; bi[m] += dbi[m];
                    }
                }
            } else {
                if (first) {
                    memset(ar, 0, sizeof(float) * (size_t)n);
                    memset(ai, 0, sizeof(float) * (size_t)n);
                    memset(br, 0, sizeof(float) * (size_t)n);
                    memset(bi, 0, sizeof(float) * (size_t)n);
                    first = 0;
                }
                for (int64_t m = 0; m < n; m++) {
                    if (!vn_bs_is_valid(bs, d, a + j0 + m)) continue;
                    ar[m] += dar[m]; ai[m] += dai[m];
                    br[m] += dbr[m]; bi[m] += dbi[m];
                }
            }
        } else {
            const float *zr = vn_bs_re(bs, d, 0) + a + j0;
            const float *zi = vn_bs_im(bs, d, 0) + a + j0;
            const float *wa = vn_bs_wa(bs, d) + a + j0;
            const float *wb = vn_bs_wb(bs, d) + a + j0;
            if (vs == 1) {
                int64_t m = 0;
                if (first) {
#if VN_USE_AVX2
                    for (; m + 8 <= n; m += 8) {
                        __m256 vzr = _mm256_loadu_ps(zr + m), vzi = _mm256_loadu_ps(zi + m);
                        __m256 vwa = _mm256_loadu_ps(wa + m), vwb = _mm256_loadu_ps(wb + m);
                        _mm256_storeu_ps(ar + m, _mm256_mul_ps(vwa, vzr));
                        _mm256_storeu_ps(ai + m, _mm256_mul_ps(vwa, vzi));
                        _mm256_storeu_ps(br + m, _mm256_mul_ps(vwb, vzr));
                        _mm256_storeu_ps(bi + m, _mm256_mul_ps(vwb, vzi));
                    }
#endif
                    for (; m < n; m++) {
                        float aw = wa[m], bw = wb[m];
                        ar[m] = aw * zr[m]; ai[m] = aw * zi[m];
                        br[m] = bw * zr[m]; bi[m] = bw * zi[m];
                    }
                    first = 0;
                } else {
#if VN_USE_AVX2
                    for (; m + 8 <= n; m += 8) {
                        __m256 vzr = _mm256_loadu_ps(zr + m), vzi = _mm256_loadu_ps(zi + m);
                        __m256 vwa = _mm256_loadu_ps(wa + m), vwb = _mm256_loadu_ps(wb + m);
                        _mm256_storeu_ps(ar + m, _mm256_fmadd_ps(vwa, vzr, _mm256_loadu_ps(ar + m)));
                        _mm256_storeu_ps(ai + m, _mm256_fmadd_ps(vwa, vzi, _mm256_loadu_ps(ai + m)));
                        _mm256_storeu_ps(br + m, _mm256_fmadd_ps(vwb, vzr, _mm256_loadu_ps(br + m)));
                        _mm256_storeu_ps(bi + m, _mm256_fmadd_ps(vwb, vzi, _mm256_loadu_ps(bi + m)));
                    }
#endif
                    for (; m < n; m++) {
                        float aw = wa[m], bw = wb[m];
                        ar[m] += aw * zr[m]; ai[m] += aw * zi[m];
                        br[m] += bw * zr[m]; bi[m] += bw * zi[m];
                    }
                }
            } else {
                if (first) {
                    memset(ar, 0, sizeof(float) * (size_t)n);
                    memset(ai, 0, sizeof(float) * (size_t)n);
                    memset(br, 0, sizeof(float) * (size_t)n);
                    memset(bi, 0, sizeof(float) * (size_t)n);
                    first = 0;
                }
                for (int64_t m = 0; m < n; m++) {
                    if (!vn_bs_is_valid(bs, d, a + j0 + m)) continue;
                    float aw = wa[m], bw = wb[m];
                    ar[m] += aw * zr[m]; ai[m] += aw * zi[m];
                    br[m] += bw * zr[m]; bi[m] += bw * zi[m];
                }
            }
        }
    }
    if (!any) {
        memset(ar, 0, sizeof(float) * (size_t)n);
        memset(ai, 0, sizeof(float) * (size_t)n);
        memset(br, 0, sizeof(float) * (size_t)n);
        memset(bi, 0, sizeof(float) * (size_t)n);
    }
    return any;
}

/* Demodulate & accumulate one L1-resident chunk [j0, j0 + n) (n <= ZOOM_BLK) for 2-channel F-stat. */
static inline void zoom_demod_accum_ab(const float *ar, const float *ai, const float *br, const float *bi,
                                       int64_t j0, int64_t n, double t_start, double dt,
                                       double f_center, double fdc, double fddc, const zoom_cphase *cp,
                                       double *acc_ar, double *acc_ai, double *acc_br, double *acc_bi) {
    double cyc0, dcyc, p0d_r, p0d_i, e1r, e1i;

    if (cp && cp->is_const) {
        double t0 = t_start + (double)j0 * dt;
        cyc0 = -f_center * t0;
        cyc0 -= floor(cyc0);
        dcyc = cp->dcyc;
        double ang0 = VN_TWO_PI * cyc0;
        p0d_r = cos(ang0);
        p0d_i = sin(ang0);
        e1r = cp->e1r;
        e1i = cp->e1i;

#if VN_USE_AVX2
        if (n >= 16) {
            __m256 vbr0 = _mm256_set1_ps((float)p0d_r);
            __m256 vbi0 = _mm256_set1_ps((float)p0d_i);
            __m256 q0r = _mm256_loadu_ps(cp->q0r), q0i = _mm256_loadu_ps(cp->q0i);
            __m256 q1r = _mm256_loadu_ps(cp->q1r), q1i = _mm256_loadu_ps(cp->q1i);
            __m256 p0r = _mm256_fnmadd_ps(vbi0, q0i, _mm256_mul_ps(vbr0, q0r));
            __m256 p0i = _mm256_fmadd_ps(vbi0, q0r, _mm256_mul_ps(vbr0, q0i));
            __m256 p1r = _mm256_fnmadd_ps(vbi0, q1i, _mm256_mul_ps(vbr0, q1r));
            __m256 p1i = _mm256_fmadd_ps(vbi0, q1r, _mm256_mul_ps(vbr0, q1i));
            __m256 sr = _mm256_set1_ps(cp->s16r), si = _mm256_set1_ps(cp->s16i);

            __m256 var = _mm256_setzero_ps(), vai = _mm256_setzero_ps();
            __m256 vbr = _mm256_setzero_ps(), vbi = _mm256_setzero_ps();

            int64_t m = 0;
            for (; m + 16 <= n; m += 16) {
                __m256 x0r = _mm256_loadu_ps(ar + m), x0i = _mm256_loadu_ps(ai + m);
                var = _mm256_fmadd_ps(x0r, p0r, _mm256_fnmadd_ps(x0i, p0i, var));
                vai = _mm256_fmadd_ps(x0r, p0i, _mm256_fmadd_ps(x0i, p0r, vai));

                __m256 y0r = _mm256_loadu_ps(br + m), y0i = _mm256_loadu_ps(bi + m);
                vbr = _mm256_fmadd_ps(y0r, p0r, _mm256_fnmadd_ps(y0i, p0i, vbr));
                vbi = _mm256_fmadd_ps(y0r, p0i, _mm256_fmadd_ps(y0i, p0r, vbi));

                __m256 np0r = _mm256_fnmadd_ps(p0i, si, _mm256_mul_ps(p0r, sr));
                __m256 np0i = _mm256_fmadd_ps(p0i, sr, _mm256_mul_ps(p0r, si));
                p0r = np0r; p0i = np0i;

                __m256 x1r = _mm256_loadu_ps(ar + m + 8), x1i = _mm256_loadu_ps(ai + m + 8);
                var = _mm256_fmadd_ps(x1r, p1r, _mm256_fnmadd_ps(x1i, p1i, var));
                vai = _mm256_fmadd_ps(x1r, p1i, _mm256_fmadd_ps(x1i, p1r, vai));

                __m256 y1r = _mm256_loadu_ps(br + m + 8), y1i = _mm256_loadu_ps(bi + m + 8);
                vbr = _mm256_fmadd_ps(y1r, p1r, _mm256_fnmadd_ps(y1i, p1i, vbr));
                vbi = _mm256_fmadd_ps(y1r, p1i, _mm256_fmadd_ps(y1i, p1r, vbi));

                __m256 np1r = _mm256_fnmadd_ps(p1i, si, _mm256_mul_ps(p1r, sr));
                __m256 np1i = _mm256_fmadd_ps(p1i, sr, _mm256_mul_ps(p1r, si));
                p1r = np1r; p1i = np1i;
            }
            if (m + 8 <= n) {
                __m256 x0r = _mm256_loadu_ps(ar + m), x0i = _mm256_loadu_ps(ai + m);
                var = _mm256_fmadd_ps(x0r, p0r, _mm256_fnmadd_ps(x0i, p0i, var));
                vai = _mm256_fmadd_ps(x0r, p0i, _mm256_fmadd_ps(x0i, p0r, vai));

                __m256 y0r = _mm256_loadu_ps(br + m), y0i = _mm256_loadu_ps(bi + m);
                vbr = _mm256_fmadd_ps(y0r, p0r, _mm256_fnmadd_ps(y0i, p0i, vbr));
                vbi = _mm256_fmadd_ps(y0r, p0i, _mm256_fmadd_ps(y0i, p0r, vbi));
                m += 8;
            }

            double sar = *acc_ar + (double)hsum256_ps(var);
            double sai = *acc_ai + (double)hsum256_ps(vai);
            double sbr = *acc_br + (double)hsum256_ps(vbr);
            double sbi = *acc_bi + (double)hsum256_ps(vbi);

            if (m < n) {
                double c_tail = cyc0 + (double)m * dcyc;
                c_tail -= floor(c_tail);
                double tr = cos(VN_TWO_PI * c_tail), ti = sin(VN_TWO_PI * c_tail);
                for (; m < n; m++) {
                    double a_r = (double)ar[m], a_i = (double)ai[m];
                    double b_r = (double)br[m], b_i = (double)bi[m];
                    sar += a_r * tr - a_i * ti;
                    sai += a_r * ti + a_i * tr;
                    sbr += b_r * tr - b_i * ti;
                    sbi += b_r * ti + b_i * tr;
                    double nr = tr * e1r - ti * e1i;
                    ti = tr * e1i + ti * e1r;
                    tr = nr;
                }
            }
            *acc_ar = sar; *acc_ai = sai; *acc_br = sbr; *acc_bi = sbi;
            return;
        }
#endif
        double sar = *acc_ar, sai = *acc_ai, sbr = *acc_br, sbi = *acc_bi;
        double cr = p0d_r, ci = p0d_i;
        for (int64_t m = 0; m < n; m++) {
            double a_r = (double)ar[m], a_i = (double)ai[m];
            double b_r = (double)br[m], b_i = (double)bi[m];
            sar += a_r * cr - a_i * ci;
            sai += a_r * ci + a_i * cr;
            sbr += b_r * cr - b_i * ci;
            sbi += b_r * ci + b_i * cr;
            double nr = cr * e1r - ci * e1i;
            ci = cr * e1i + ci * e1r;
            cr = nr;
        }
        *acc_ar = sar; *acc_ai = sai; *acc_br = sbr; *acc_bi = sbi;
        return;
    }

    double dur = (double)n * dt;
    double t_m = t_start + ((double)j0 + 0.5 * (double)(n - 1)) * dt;
    double fp_abs = fabs(fdc + fddc * t_m);
    double d2 = 0.125 * fp_abs * dur * dur + (1.0 / 48.0) * fabs(fddc) * dur * dur * dur;

    if (d2 >= 2.0e-7) {
        /* Subdivide into smaller AVX2-friendly linear-tangent chunks when sub >= 16 keeps error < 2e-7 cycles
         * (< 1.3e-6 rad, keeping fast vs ref 2F agreement well below 2e-5); otherwise fall back to exact fp64 cos/sin. */
        int64_t sub = 0;
        if (n >= 32 && fp_abs > 0.0) {
            double dur_max = sqrt(1.5e-7 / (0.125 * fp_abs));
            sub = ((int64_t)(dur_max / dt)) & ~15LL;
            if (sub > n / 2) sub = (n / 2) & ~15LL;
        }
        if (sub >= 16) {
            for (int64_t off = 0; off < n; off += sub) {
                int64_t cnt_sub = (off + sub <= n) ? sub : (n - off);
                zoom_demod_accum_ab(ar + off, ai + off, br + off, bi + off, j0 + off, cnt_sub, t_start, dt,
                                    f_center, fdc, fddc, NULL, acc_ar, acc_ai, acc_br, acc_bi);
            }
            return;
        }
        /* Exact fp64 fallback for extreme nonlinear chirp over this block */
        double sar = *acc_ar, sai = *acc_ai, sbr = *acc_br, sbi = *acc_bi;
        for (int64_t m = 0; m < n; m++) {
            double t = t_start + (double)(j0 + m) * dt;
            double cyc = -(f_center + (0.5 * fdc + (fddc / 6.0) * t) * t) * t;
            cyc -= floor(cyc);
            double ang = VN_TWO_PI * cyc;
            double cr = cos(ang), ci = sin(ang);
            double a_r = (double)ar[m], a_i = (double)ai[m];
            double b_r = (double)br[m], b_i = (double)bi[m];
            sar += a_r * cr - a_i * ci;
            sai += a_r * ci + a_i * cr;
            sbr += b_r * cr - b_i * ci;
            sbi += b_r * ci + b_i * cr;
        }
        *acc_ar = sar; *acc_ai = sai; *acc_br = sbr; *acc_bi = sbi;
        return;
    }

    /* Block-midpoint linear tangent phase: exact to < 2e-6 cycles across [j0, j0 + n) */
    double f_loc = f_center + (fdc + 0.5 * fddc * t_m) * t_m;
    double cyc_m = -(f_center + (0.5 * fdc + (fddc / 6.0) * t_m) * t_m) * t_m;
    cyc0 = cyc_m + f_loc * (0.5 * (double)(n - 1) * dt);
    cyc0 -= floor(cyc0);
    dcyc = -f_loc * dt;
    dcyc -= floor(dcyc);

    double ang0 = VN_TWO_PI * cyc0;
    double dang = VN_TWO_PI * dcyc;
    p0d_r = cos(ang0); p0d_i = sin(ang0);
    e1r = cos(dang); e1i = sin(dang);

#if VN_USE_AVX2
    if (n >= 16) {
        /* Build 2 independent 8-lane phasor streams p0[0..7], p1[0..7] and 16-step rotator s16 = e1^16 */
        double e2r = e1r * e1r - e1i * e1i, e2i = 2.0 * e1r * e1i;
        double e4r = e2r * e2r - e2i * e2i, e4i = 2.0 * e2r * e2i;
        double e8r = e4r * e4r - e4i * e4i, e8i = 2.0 * e4r * e4i;
        double e16r = e8r * e8r - e8i * e8i, e16i = 2.0 * e8r * e8i;

        float q0r[8], q0i[8], q1r[8], q1i[8];
        double cr = p0d_r, ci = p0d_i;
        for (int k = 0; k < 8; k++) {
            q0r[k] = (float)cr;
            q0i[k] = (float)ci;
            q1r[k] = (float)(cr * e8r - ci * e8i);
            q1i[k] = (float)(cr * e8i + ci * e8r);
            double nr = cr * e1r - ci * e1i;
            ci = cr * e1i + ci * e1r;
            cr = nr;
        }
        __m256 p0r = _mm256_loadu_ps(q0r), p0i = _mm256_loadu_ps(q0i);
        __m256 p1r = _mm256_loadu_ps(q1r), p1i = _mm256_loadu_ps(q1i);
        __m256 sr = _mm256_set1_ps((float)e16r), si = _mm256_set1_ps((float)e16i);

        __m256 var = _mm256_setzero_ps(), vai = _mm256_setzero_ps();
        __m256 vbr = _mm256_setzero_ps(), vbi = _mm256_setzero_ps();

        int64_t m = 0;
        for (; m + 16 <= n; m += 16) {
            __m256 x0r = _mm256_loadu_ps(ar + m);
            __m256 x0i = _mm256_loadu_ps(ai + m);
            var = _mm256_fmadd_ps(x0r, p0r, _mm256_fnmadd_ps(x0i, p0i, var));
            vai = _mm256_fmadd_ps(x0r, p0i, _mm256_fmadd_ps(x0i, p0r, vai));

            __m256 y0r = _mm256_loadu_ps(br + m);
            __m256 y0i = _mm256_loadu_ps(bi + m);
            vbr = _mm256_fmadd_ps(y0r, p0r, _mm256_fnmadd_ps(y0i, p0i, vbr));
            vbi = _mm256_fmadd_ps(y0r, p0i, _mm256_fmadd_ps(y0i, p0r, vbi));

            __m256 np0r = _mm256_fnmadd_ps(p0i, si, _mm256_mul_ps(p0r, sr));
            __m256 np0i = _mm256_fmadd_ps(p0i, sr, _mm256_mul_ps(p0r, si));
            p0r = np0r; p0i = np0i;

            __m256 x1r = _mm256_loadu_ps(ar + m + 8);
            __m256 x1i = _mm256_loadu_ps(ai + m + 8);
            var = _mm256_fmadd_ps(x1r, p1r, _mm256_fnmadd_ps(x1i, p1i, var));
            vai = _mm256_fmadd_ps(x1r, p1i, _mm256_fmadd_ps(x1i, p1r, vai));

            __m256 y1r = _mm256_loadu_ps(br + m + 8);
            __m256 y1i = _mm256_loadu_ps(bi + m + 8);
            vbr = _mm256_fmadd_ps(y1r, p1r, _mm256_fnmadd_ps(y1i, p1i, vbr));
            vbi = _mm256_fmadd_ps(y1r, p1i, _mm256_fmadd_ps(y1i, p1r, vbi));

            __m256 np1r = _mm256_fnmadd_ps(p1i, si, _mm256_mul_ps(p1r, sr));
            __m256 np1i = _mm256_fmadd_ps(p1i, sr, _mm256_mul_ps(p1r, si));
            p1r = np1r; p1i = np1i;
        }
        if (m + 8 <= n) {
            __m256 x0r = _mm256_loadu_ps(ar + m);
            __m256 x0i = _mm256_loadu_ps(ai + m);
            var = _mm256_fmadd_ps(x0r, p0r, _mm256_fnmadd_ps(x0i, p0i, var));
            vai = _mm256_fmadd_ps(x0r, p0i, _mm256_fmadd_ps(x0i, p0r, vai));

            __m256 y0r = _mm256_loadu_ps(br + m);
            __m256 y0i = _mm256_loadu_ps(bi + m);
            vbr = _mm256_fmadd_ps(y0r, p0r, _mm256_fnmadd_ps(y0i, p0i, vbr));
            vbi = _mm256_fmadd_ps(y0r, p0i, _mm256_fmadd_ps(y0i, p0r, vbi));
            m += 8;
        }

        double sar = *acc_ar + (double)hsum256_ps(var);
        double sai = *acc_ai + (double)hsum256_ps(vai);
        double sbr = *acc_br + (double)hsum256_ps(vbr);
        double sbi = *acc_bi + (double)hsum256_ps(vbi);

        if (m < n) {
            double c_tail = cyc0 + (double)m * dcyc;
            c_tail -= floor(c_tail);
            double tr = cos(VN_TWO_PI * c_tail), ti = sin(VN_TWO_PI * c_tail);
            for (; m < n; m++) {
                double a_r = (double)ar[m], a_i = (double)ai[m];
                double b_r = (double)br[m], b_i = (double)bi[m];
                sar += a_r * tr - a_i * ti;
                sai += a_r * ti + a_i * tr;
                sbr += b_r * tr - b_i * ti;
                sbi += b_r * ti + b_i * tr;
                double nr = tr * e1r - ti * e1i;
                ti = tr * e1i + ti * e1r;
                tr = nr;
            }
        }
        *acc_ar = sar; *acc_ai = sai; *acc_br = sbr; *acc_bi = sbi;
        return;
    }
#endif

    double sar = *acc_ar, sai = *acc_ai, sbr = *acc_br, sbi = *acc_bi;
    double cr = p0d_r, ci = p0d_i;
    for (int64_t m = 0; m < n; m++) {
        double a_r = (double)ar[m], a_i = (double)ai[m];
        double b_r = (double)br[m], b_i = (double)bi[m];
        sar += a_r * cr - a_i * ci;
        sai += a_r * ci + a_i * cr;
        sbr += b_r * cr - b_i * ci;
        sbi += b_r * ci + b_i * cr;
        double nr = cr * e1r - ci * e1i;
        ci = cr * e1i + ci * e1r;
        cr = nr;
    }
    *acc_ar = sar; *acc_ai = sai; *acc_br = sbr; *acc_bi = sbi;
}

/* Demodulate & accumulate one L1-resident chunk [j0, j0 + n) for 1-channel power zoom. */
static inline void zoom_demod_accum_1ch(const float *zr, const float *zi,
                                        int64_t j0, int64_t n, double t_start, double dt,
                                        double f_center, double fdc, double fddc,
                                        double *acc_r, double *acc_i) {
    double dur = (double)n * dt;
    double t_m = t_start + ((double)j0 + 0.5 * (double)(n - 1)) * dt;
    double d2 = (fdc == 0.0 && fddc == 0.0)
                    ? 0.0
                    : (0.125 * fabs(fdc + fddc * t_m) * dur * dur + (1.0 / 48.0) * fabs(fddc) * dur * dur * dur);

    if (d2 >= 2.0e-6) {
        double sr = *acc_r, si = *acc_i;
        for (int64_t m = 0; m < n; m++) {
            double t = t_start + (double)(j0 + m) * dt;
            double cyc = -(f_center + (0.5 * fdc + (fddc / 6.0) * t) * t) * t;
            cyc -= floor(cyc);
            double ang = VN_TWO_PI * cyc;
            double cr = cos(ang), ci = sin(ang);
            double x_r = (double)zr[m], x_i = (double)zi[m];
            sr += x_r * cr - x_i * ci;
            si += x_r * ci + x_i * cr;
        }
        *acc_r = sr; *acc_i = si;
        return;
    }

    double f_loc = f_center + (fdc + 0.5 * fddc * t_m) * t_m;
    double cyc_m = -(f_center + (0.5 * fdc + (fddc / 6.0) * t_m) * t_m) * t_m;
    double cyc0 = cyc_m + f_loc * (0.5 * (double)(n - 1) * dt);
    cyc0 -= floor(cyc0);
    double dcyc = -f_loc * dt;
    dcyc -= floor(dcyc);

    double ang0 = VN_TWO_PI * cyc0;
    double dang = VN_TWO_PI * dcyc;
    double p0d_r = cos(ang0), p0d_i = sin(ang0);
    double e1r = cos(dang), e1i = sin(dang);

#if VN_USE_AVX2
    if (n >= 16) {
        double e2r = e1r * e1r - e1i * e1i, e2i = 2.0 * e1r * e1i;
        double e4r = e2r * e2r - e2i * e2i, e4i = 2.0 * e2r * e2i;
        double e8r = e4r * e4r - e4i * e4i, e8i = 2.0 * e4r * e4i;
        double e16r = e8r * e8r - e8i * e8i, e16i = 2.0 * e8r * e8i;

        float q0r[8], q0i[8], q1r[8], q1i[8];
        double cr = p0d_r, ci = p0d_i;
        for (int k = 0; k < 8; k++) {
            q0r[k] = (float)cr; q0i[k] = (float)ci;
            q1r[k] = (float)(cr * e8r - ci * e8i);
            q1i[k] = (float)(cr * e8i + ci * e8r);
            double nr = cr * e1r - ci * e1i;
            ci = cr * e1i + ci * e1r;
            cr = nr;
        }
        __m256 p0r = _mm256_loadu_ps(q0r), p0i = _mm256_loadu_ps(q0i);
        __m256 p1r = _mm256_loadu_ps(q1r), p1i = _mm256_loadu_ps(q1i);
        __m256 sr = _mm256_set1_ps((float)e16r), si = _mm256_set1_ps((float)e16i);
        __m256 vr = _mm256_setzero_ps(), vi = _mm256_setzero_ps();

        int64_t m = 0;
        for (; m + 16 <= n; m += 16) {
            __m256 x0r = _mm256_loadu_ps(zr + m), x0i = _mm256_loadu_ps(zi + m);
            vr = _mm256_fmadd_ps(x0r, p0r, _mm256_fnmadd_ps(x0i, p0i, vr));
            vi = _mm256_fmadd_ps(x0r, p0i, _mm256_fmadd_ps(x0i, p0r, vi));
            __m256 np0r = _mm256_fnmadd_ps(p0i, si, _mm256_mul_ps(p0r, sr));
            __m256 np0i = _mm256_fmadd_ps(p0i, sr, _mm256_mul_ps(p0r, si));
            p0r = np0r; p0i = np0i;

            __m256 x1r = _mm256_loadu_ps(zr + m + 8), x1i = _mm256_loadu_ps(zi + m + 8);
            vr = _mm256_fmadd_ps(x1r, p1r, _mm256_fnmadd_ps(x1i, p1i, vr));
            vi = _mm256_fmadd_ps(x1r, p1i, _mm256_fmadd_ps(x1i, p1r, vi));
            __m256 np1r = _mm256_fnmadd_ps(p1i, si, _mm256_mul_ps(p1r, sr));
            __m256 np1i = _mm256_fmadd_ps(p1i, sr, _mm256_mul_ps(p1r, si));
            p1r = np1r; p1i = np1i;
        }
        if (m + 8 <= n) {
            __m256 x0r = _mm256_loadu_ps(zr + m), x0i = _mm256_loadu_ps(zi + m);
            vr = _mm256_fmadd_ps(x0r, p0r, _mm256_fnmadd_ps(x0i, p0i, vr));
            vi = _mm256_fmadd_ps(x0r, p0i, _mm256_fmadd_ps(x0i, p0r, vi));
            m += 8;
        }
        double accr = *acc_r + (double)hsum256_ps(vr);
        double acci = *acc_i + (double)hsum256_ps(vi);
        if (m < n) {
            double c_tail = cyc0 + (double)m * dcyc;
            c_tail -= floor(c_tail);
            double tr = cos(VN_TWO_PI * c_tail), ti = sin(VN_TWO_PI * c_tail);
            for (; m < n; m++) {
                double x_r = (double)zr[m], x_i = (double)zi[m];
                accr += x_r * tr - x_i * ti;
                acci += x_r * ti + x_i * tr;
                double nr = tr * e1r - ti * e1i;
                ti = tr * e1i + ti * e1r;
                tr = nr;
            }
        }
        *acc_r = accr; *acc_i = acci;
        return;
    }
#endif

    double accr = *acc_r, acci = *acc_i;
    double cr = p0d_r, ci = p0d_i;
    for (int64_t m = 0; m < n; m++) {
        double x_r = (double)zr[m], x_i = (double)zi[m];
        accr += x_r * cr - x_i * ci;
        acci += x_r * ci + x_i * cr;
        double nr = cr * e1r - ci * e1i;
        ci = cr * e1i + ci * e1r;
        cr = nr;
    }
    *acc_r = accr; *acc_i = acci;
}

/* Fill interleaved (in_a, in_b) for full-band zoom (mb == len) using block-phasor demodulation. */
static void zoom_fill_fullband_ab(const vn_bandseries *bs, int64_t a, int64_t len, int64_t lfft,
                                  double t_start, double f_center, double fdc, double fddc,
                                  int zero_trig_shift, float *in_a, float *in_b) {
    const int single_det = (bs->n_det == 1 && bs->n_chan == 2);
    const float *dar_base = single_det ? (vn_bs_re(bs, 0, 0) + a) : NULL;
    const float *dai_base = single_det ? (vn_bs_im(bs, 0, 0) + a) : NULL;
    const float *dbr_base = single_det ? (vn_bs_re(bs, 0, 1) + a) : NULL;
    const float *dbi_base = single_det ? (vn_bs_im(bs, 0, 1) + a) : NULL;

    float blk_ar[ZOOM_BLK], blk_ai[ZOOM_BLK], blk_br[ZOOM_BLK], blk_bi[ZOOM_BLK];
    const double dt = bs->dt;

    for (int64_t j0 = 0; j0 < len; j0 += ZOOM_BLK) {
        int64_t n = (j0 + ZOOM_BLK <= len) ? ZOOM_BLK : (len - j0);
        const float *ar, *ai, *br, *bi;
        if (single_det) {
            int vs = vn_bs_range_valid_state(bs, 0, a + j0, n);
            if (vs == 0) {
                memset(in_a + 2 * j0, 0, sizeof(float) * 2 * (size_t)n);
                memset(in_b + 2 * j0, 0, sizeof(float) * 2 * (size_t)n);
                continue;
            } else if (vs == 1) {
                ar = dar_base + j0; ai = dai_base + j0;
                br = dbr_base + j0; bi = dbi_base + j0;
            } else {
                zoom_load_chunk_ab(bs, a, j0, n, blk_ar, blk_ai, blk_br, blk_bi);
                ar = blk_ar; ai = blk_ai; br = blk_br; bi = blk_bi;
            }
        } else {
            if (!zoom_load_chunk_ab(bs, a, j0, n, blk_ar, blk_ai, blk_br, blk_bi)) {
                memset(in_a + 2 * j0, 0, sizeof(float) * 2 * (size_t)n);
                memset(in_b + 2 * j0, 0, sizeof(float) * 2 * (size_t)n);
                continue;
            }
            ar = blk_ar; ai = blk_ai; br = blk_br; bi = blk_bi;
        }

        if (zero_trig_shift) {
            int64_t m = 0;
#if VN_USE_AVX2
            for (; m + 8 <= n; m += 8) {
                __m256 xar = _mm256_loadu_ps(ar + m), xai = _mm256_loadu_ps(ai + m);
                __m256 xbr = _mm256_loadu_ps(br + m), xbi = _mm256_loadu_ps(bi + m);
                __m256 alo = _mm256_unpacklo_ps(xar, xai), ahi = _mm256_unpackhi_ps(xar, xai);
                __m256 blo = _mm256_unpacklo_ps(xbr, xbi), bhi = _mm256_unpackhi_ps(xbr, xbi);
                _mm256_storeu_ps(in_a + 2 * (j0 + m),     _mm256_permute2f128_ps(alo, ahi, 0x20));
                _mm256_storeu_ps(in_a + 2 * (j0 + m) + 8, _mm256_permute2f128_ps(alo, ahi, 0x31));
                _mm256_storeu_ps(in_b + 2 * (j0 + m),     _mm256_permute2f128_ps(blo, bhi, 0x20));
                _mm256_storeu_ps(in_b + 2 * (j0 + m) + 8, _mm256_permute2f128_ps(blo, bhi, 0x31));
            }
#endif
            for (; m < n; m++) {
                in_a[2 * (j0 + m) + 0] = ar[m]; in_a[2 * (j0 + m) + 1] = ai[m];
                in_b[2 * (j0 + m) + 0] = br[m]; in_b[2 * (j0 + m) + 1] = bi[m];
            }
            continue;
        }

        double dur = (double)n * dt;
        double t_m = t_start + ((double)j0 + 0.5 * (double)(n - 1)) * dt;
        double d2 = (fdc == 0.0 && fddc == 0.0)
                        ? 0.0
                        : (0.125 * fabs(fdc + fddc * t_m) * dur * dur + (1.0 / 48.0) * fabs(fddc) * dur * dur * dur);
        if (d2 >= 2.0e-6) {
            for (int64_t m = 0; m < n; m++) {
                double t = t_start + (double)(j0 + m) * dt;
                double cyc = -(f_center + (0.5 * fdc + (fddc / 6.0) * t) * t) * t;
                cyc -= floor(cyc);
                double ang = VN_TWO_PI * cyc;
                float cr = (float)cos(ang), ci = (float)sin(ang);
                in_a[2 * (j0 + m) + 0] = ar[m] * cr - ai[m] * ci;
                in_a[2 * (j0 + m) + 1] = ar[m] * ci + ai[m] * cr;
                in_b[2 * (j0 + m) + 0] = br[m] * cr - bi[m] * ci;
                in_b[2 * (j0 + m) + 1] = br[m] * ci + bi[m] * cr;
            }
            continue;
        }

        double f_loc = f_center + (fdc + 0.5 * fddc * t_m) * t_m;
        double cyc_m = -(f_center + (0.5 * fdc + (fddc / 6.0) * t_m) * t_m) * t_m;
        double cyc0 = cyc_m + f_loc * (0.5 * (double)(n - 1) * dt);
        cyc0 -= floor(cyc0);
        double dcyc = -f_loc * dt;
        dcyc -= floor(dcyc);
        double p0d_r = cos(VN_TWO_PI * cyc0), p0d_i = sin(VN_TWO_PI * cyc0);
        double e1r = cos(VN_TWO_PI * dcyc), e1i = sin(VN_TWO_PI * dcyc);

        int64_t m = 0;
#if VN_USE_AVX2
        if (n >= 8) {
            double e2r = e1r * e1r - e1i * e1i, e2i = 2.0 * e1r * e1i;
            double e4r = e2r * e2r - e2i * e2i, e4i = 2.0 * e2r * e2i;
            double e8r = e4r * e4r - e4i * e4i, e8i = 2.0 * e4r * e4i;
            float q0r[8], q0i[8];
            double cr = p0d_r, ci = p0d_i;
            for (int k = 0; k < 8; k++) {
                q0r[k] = (float)cr; q0i[k] = (float)ci;
                double nr = cr * e1r - ci * e1i;
                ci = cr * e1i + ci * e1r;
                cr = nr;
            }
            __m256 pr = _mm256_loadu_ps(q0r), pi = _mm256_loadu_ps(q0i);
            __m256 sr = _mm256_set1_ps((float)e8r), si = _mm256_set1_ps((float)e8i);
            for (; m + 8 <= n; m += 8) {
                __m256 xar = _mm256_loadu_ps(ar + m), xai = _mm256_loadu_ps(ai + m);
                __m256 xbr = _mm256_loadu_ps(br + m), xbi = _mm256_loadu_ps(bi + m);
                __m256 yar = _mm256_fnmadd_ps(xai, pi, _mm256_mul_ps(xar, pr));
                __m256 yai = _mm256_fmadd_ps(xai, pr, _mm256_mul_ps(xar, pi));
                __m256 ybr = _mm256_fnmadd_ps(xbi, pi, _mm256_mul_ps(xbr, pr));
                __m256 ybi = _mm256_fmadd_ps(xbi, pr, _mm256_mul_ps(xbr, pi));
                __m256 alo = _mm256_unpacklo_ps(yar, yai), ahi = _mm256_unpackhi_ps(yar, yai);
                __m256 blo = _mm256_unpacklo_ps(ybr, ybi), bhi = _mm256_unpackhi_ps(ybr, ybi);
                _mm256_storeu_ps(in_a + 2 * (j0 + m),     _mm256_permute2f128_ps(alo, ahi, 0x20));
                _mm256_storeu_ps(in_a + 2 * (j0 + m) + 8, _mm256_permute2f128_ps(alo, ahi, 0x31));
                _mm256_storeu_ps(in_b + 2 * (j0 + m),     _mm256_permute2f128_ps(blo, bhi, 0x20));
                _mm256_storeu_ps(in_b + 2 * (j0 + m) + 8, _mm256_permute2f128_ps(blo, bhi, 0x31));
                __m256 npr = _mm256_fnmadd_ps(pi, si, _mm256_mul_ps(pr, sr));
                __m256 npi = _mm256_fmadd_ps(pi, sr, _mm256_mul_ps(pr, si));
                pr = npr; pi = npi;
            }
        }
#endif
        if (m < n) {
            double cr, ci;
            if (m == 0) {
                cr = p0d_r; ci = p0d_i;
            } else {
                double c_tail = cyc0 + (double)m * dcyc;
                c_tail -= floor(c_tail);
                cr = cos(VN_TWO_PI * c_tail);
                ci = sin(VN_TWO_PI * c_tail);
            }
            for (; m < n; m++) {
                float crf = (float)cr, cif = (float)ci;
                in_a[2 * (j0 + m) + 0] = ar[m] * crf - ai[m] * cif;
                in_a[2 * (j0 + m) + 1] = ar[m] * cif + ai[m] * crf;
                in_b[2 * (j0 + m) + 0] = br[m] * crf - bi[m] * cif;
                in_b[2 * (j0 + m) + 1] = br[m] * cif + bi[m] * crf;
                double nr = cr * e1r - ci * e1i;
                ci = cr * e1i + ci * e1r;
                cr = nr;
            }
        }
    }
    if (len < lfft) {
        memset(in_a + 2 * len, 0, sizeof(float) * 2 * (size_t)(lfft - len));
        memset(in_b + 2 * len, 0, sizeof(float) * 2 * (size_t)(lfft - len));
    }
}

/* Extract output bins for one F-stat zoom request (re-anchored fp64 phase recurrence for complex). */
static void zoom_extract_fstat(const fftwf_complex *out_a, const fftwf_complex *out_b,
                               int64_t lfft, int64_t k_shift, double df, double df_z,
                               double t_phase_ref, double extra_cyc0,
                               int64_t bin_lo, int64_t bin_hi, int64_t k_center,
                               int32_t s, int32_t c, int32_t n_col, const vn_spec_geom *g,
                               int is_complex, float fA, float fB, float f2C,
                               vn_segspectra *out, uint64_t *fstat_added) {
    const double inv_dfz = 1.0 / df_z;
    const int64_t base_slot = (int64_t)g->pad_bins - out->k0[s];
#if VN_USE_AVX2
    const int64_t n_bins = bin_hi - bin_lo;
    const int unit_stride = (fabs(df - df_z) <= 1.0e-12 * fabs(df));
#endif

    if (is_complex) {
        float *row4 = out->data + (((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride) * 4u;
        double dph = -df * t_phase_ref;
        dph -= floor(dph);
        double ekr = cos(VN_TWO_PI * dph), eki = sin(VN_TWO_PI * dph);
#if VN_USE_AVX2
        if (unit_stride && n_bins >= 16) {
            const float *oa = (const float *)out_a;
            const float *ob = (const float *)out_b;
            double d4_cyc = -4.0 * df * t_phase_ref; d4_cyc -= floor(d4_cyc);
            const double d4r = cos(VN_TWO_PI * d4_cyc), d4i = sin(VN_TWO_PI * d4_cyc);
            double lr_d[4], li_d[4];
            {
                double cr = 1.0, ci = 0.0;
                for (int l = 0; l < 4; l++) {
                    lr_d[l] = cr; li_d[l] = ci;
                    double tr = cr * ekr - ci * eki; ci = cr * eki + ci * ekr; cr = tr;
                }
            }
            const __m256d vdr = _mm256_loadu_pd(lr_d), vdi = _mm256_loadu_pd(li_d);
            int64_t i = 0;
            while (i < n_bins) {
                int64_t k_cur = bin_lo + i;
                int64_t idx0 = ((k_cur - k_center) + k_shift) % lfft;
                if (idx0 < 0) idx0 += lfft;
                int64_t chunk = n_bins - i;
                if (idx0 + chunk > lfft) chunk = lfft - idx0;

                double br = 1.0, bi = 0.0;
                int64_t t = 0;
                for (; t + 4 <= chunk; t += 4) {
                    if ((t & 511) == 0) {
                        double cyc = extra_cyc0 - (double)(k_cur + t - k_center) * df * t_phase_ref;
                        cyc -= floor(cyc);
                        br = cos(VN_TWO_PI * cyc); bi = sin(VN_TWO_PI * cyc);
                    }
                    __m256d b0r = _mm256_set1_pd(br), b0i = _mm256_set1_pd(bi);
                    {
                        double tr = br * d4r - bi * d4i; bi = br * d4i + bi * d4r; br = tr;
                    }
                    __m128 fwr = _mm256_cvtpd_ps(_mm256_fnmadd_pd(b0i, vdi, _mm256_mul_pd(b0r, vdr)));
                    __m128 fwi = _mm256_cvtpd_ps(_mm256_fmadd_pd(b0i, vdr, _mm256_mul_pd(b0r, vdi)));
                    __m256 wr = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_unpacklo_ps(fwr, fwr)),
                                                     _mm_unpackhi_ps(fwr, fwr), 1);
                    __m256 wi = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_unpacklo_ps(fwi, fwi)),
                                                     _mm_unpackhi_ps(fwi, fwi), 1);

                    __m256 a0 = _mm256_loadu_ps(oa + 2 * (idx0 + t));
                    __m256 b0 = _mm256_loadu_ps(ob + 2 * (idx0 + t));
                    __m256 fa0 = _mm256_fmaddsub_ps(a0, wr, _mm256_mul_ps(_mm256_shuffle_ps(a0, a0, 0xB1), wi));
                    __m256 fb0 = _mm256_fmaddsub_ps(b0, wr, _mm256_mul_ps(_mm256_shuffle_ps(b0, b0, 0xB1), wi));
                    __m256d da0 = _mm256_castps_pd(fa0), db0 = _mm256_castps_pd(fb0);
                    __m256 c02 = _mm256_castpd_ps(_mm256_unpacklo_pd(da0, db0));
                    __m256 c13 = _mm256_castpd_ps(_mm256_unpackhi_pd(da0, db0));
                    float *dp = row4 + (size_t)(k_cur + t + base_slot) * 4u;
                    _mm256_storeu_ps(dp + 0, _mm256_permute2f128_ps(c02, c13, 0x20));
                    _mm256_storeu_ps(dp + 8, _mm256_permute2f128_ps(c02, c13, 0x31));
                }
                if (t < chunk) {
                    double cyc = extra_cyc0 - (double)(k_cur + t - k_center) * df * t_phase_ref;
                    cyc -= floor(cyc);
                    double rr = cos(VN_TWO_PI * cyc), ri = sin(VN_TWO_PI * cyc);
                    for (; t < chunk; t++) {
                        float ar = oa[2 * (idx0 + t)], ai = oa[2 * (idx0 + t) + 1];
                        float brv = ob[2 * (idx0 + t)], biv = ob[2 * (idx0 + t) + 1];
                        float rrf = (float)rr, rif = (float)ri;
                        float *dst4 = row4 + (size_t)(k_cur + t + base_slot) * 4u;
                        dst4[0] = ar * rrf - ai * rif; dst4[1] = ar * rif + ai * rrf;
                        dst4[2] = brv * rrf - biv * rif; dst4[3] = brv * rif + biv * rrf;
                        double nr = rr * ekr - ri * eki; ri = rr * eki + ri * ekr; rr = nr;
                    }
                }
                i += chunk;
            }
            return;
        }
#endif
        double rr = 1.0, ri = 0.0;
        int64_t i = 0;
        for (int64_t k = bin_lo; k < bin_hi; k++, i++) {
            if ((i & 511) == 0) {
                double cyc = extra_cyc0 - (double)(k - k_center) * df * t_phase_ref;
                cyc -= floor(cyc);
                rr = cos(VN_TWO_PI * cyc);
                ri = sin(VN_TWO_PI * cyc);
            }
            int64_t dk = (int64_t)llround(((double)(k - k_center) * df) * inv_dfz) + k_shift;
            int64_t idx = dk % lfft;
            if (idx < 0) idx += lfft;
            float ar = out_a[idx][0], ai = out_a[idx][1];
            float br = out_b[idx][0], bi = out_b[idx][1];
            float rrf = (float)rr, rif = (float)ri;
            float *dst4 = row4 + (size_t)(k + base_slot) * 4u;
            dst4[0] = ar * rrf - ai * rif;
            dst4[1] = ar * rif + ai * rrf;
            dst4[2] = br * rrf - bi * rif;
            dst4[3] = br * rif + bi * rrf;
            double nr = rr * ekr - ri * eki;
            ri = rr * eki + ri * ekr;
            rr = nr;
        }
    } else {
        float *dst = out->data + ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride;
        for (int64_t k = bin_lo; k < bin_hi; k++) {
            int64_t dk = (int64_t)llround(((double)(k - k_center) * df) * inv_dfz) + k_shift;
            int64_t idx = dk % lfft;
            if (idx < 0) idx += lfft;
            float ar = out_a[idx][0], ai = out_a[idx][1];
            float br = out_b[idx][0], bi = out_b[idx][1];
            dst[k + base_slot] = fB * (ar * ar + ai * ai) + fA * (br * br + bi * bi) + f2C * (ar * br + ai * bi);
        }
        *fstat_added += (uint64_t)(bin_hi - bin_lo);
    }
}

typedef struct {
    int64_t idx[ZOOM_KGRP];
    int count;
} zoom_group;

static vn_status zoom_lazy_fast(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                                const vn_spectra_request *req, int64_t n_req,
                                vn_segspectra *out, vn_counters *cnt) {
    const int32_t n_col = g->n_col;
    const int32_t n_det = bs->n_det;
    const int32_t P = spec->P;
    const double df = g->df_out;
    const int is_fstat = (bs->weight != NULL);
    const int is_complex = (spec->emit == VN_EMIT_COMPLEX);
    if (is_complex && !is_fstat) return VN_EINVAL;

    /* Pre-populate A, B, C and seg_active for touched segments */
    uint8_t *touched = (uint8_t *)calloc((size_t)g->n_seg, sizeof(uint8_t));
    if (!touched) return VN_ENOMEM;
    for (int64_t r = 0; r < n_req; r++) touched[req[r].seg] = 1;

    for (int32_t s = 0; s < g->n_seg; s++) {
        if (!touched[s]) continue;
        int64_t a = g->j0[s], b = g->j1[s];
        int64_t len = b - a;
        if (is_fstat) {
            double A = 0.0, B = 0.0, C = 0.0;
            vn_segment_abc(bs, a, b, &A, &B, &C);
            out->abc[s * 3 + 0] = A;
            out->abc[s * 3 + 1] = B;
            out->abc[s * 3 + 2] = C;
            double D = A * B - C * C;
            out->seg_active[s] = is_complex
                                     ? (uint8_t)(len > 0 && (A > 0.0 || B > 0.0))
                                     : (uint8_t)(len > 0 && D > 1.0e-12 * (A * B + 1.0e-300));
        } else {
            int any = 0;
            for (int32_t d = 0; d < n_det; d++) {
                if (!bs->valid) { if (len > 0) any = 1; break; }
                for (int64_t j = 0; j < len; j++) {
                    if (vn_bs_is_valid(bs, d, a + j)) { any = 1; break; }
                }
                if (any) break;
            }
            out->seg_active[s] = (uint8_t)any;
        }
    }
    free(touched);

    /* Pre-resolve FFT plans (and 4-step / r4 for large full-band zoom) serially before OpenMP loop */
    int64_t *req_mb = (int64_t *)malloc(sizeof(int64_t) * (size_t)n_req);
    int64_t *req_lfft = (int64_t *)malloc(sizeof(int64_t) * (size_t)n_req);
    fftwf_plan *req_plan = (fftwf_plan *)calloc((size_t)n_req, sizeof(fftwf_plan));
    vn_fft_4step *req_f4 = (vn_fft_4step *)calloc((size_t)n_req, sizeof(vn_fft_4step));
    vn_fft_r4 *req_r4 = (vn_fft_r4 *)calloc((size_t)n_req, sizeof(vn_fft_r4));
    uint64_t *req_nfft = (uint64_t *)calloc((size_t)n_req, sizeof(uint64_t));
    if (!req_mb || !req_lfft || !req_plan || !req_f4 || !req_r4 || !req_nfft) {
        free(req_mb); free(req_lfft); free(req_plan); free(req_f4); free(req_r4); free(req_nfft);
        return VN_ENOMEM;
    }
    for (int64_t r = 0; r < n_req; r++) {
        int32_t s = req[r].seg;
        int64_t len = g->j1[s] - g->j0[s];
        int64_t nb = req[r].bin_hi - req[r].bin_lo;
        int64_t mb = (len > 0) ? choose_zoom_mb(nb, P, len) : 8;
        int64_t lfft = vn_fft_next_size(mb * (int64_t)P);
        if (lfft < 2) lfft = 2;
        req_mb[r] = mb;
        req_lfft[r] = lfft;
        vn_status st = VN_OK;
        if (is_fstat && mb == len && lfft >= 196608) {
            st = vn_fft_4step_init(lfft, FFTW_FORWARD, &req_f4[r]);
        } else if (is_fstat && mb == len && lfft >= 65536 && lfft < 196608) {
            st = vn_fft_r4_init(lfft, FFTW_FORWARD, &req_r4[r]);
        }
        if (st == VN_OK && !req_f4[r].enabled && !req_r4[r].enabled) {
            st = vn_fft_plan_get(lfft, FFTW_FORWARD, &req_plan[r]);
        }
        if (st != VN_OK) {
            free(req_mb); free(req_lfft); free(req_plan); free(req_f4); free(req_r4); free(req_nfft);
            return st;
        }
    }

    /* Group narrow F-stat requests sharing the same (seg, mb) (with mb < len and lfft <= 65536)
     * so we read the tile band series from DRAM once per group instead of once per request. */
    zoom_group *groups = (zoom_group *)malloc(sizeof(zoom_group) * (size_t)n_req);
    uint8_t *used = (uint8_t *)calloc((size_t)n_req, sizeof(uint8_t));
    if (!groups || !used) {
        free(groups); free(used);
        free(req_mb); free(req_lfft); free(req_plan); free(req_f4); free(req_r4); free(req_nfft);
        return VN_ENOMEM;
    }
    int64_t n_groups = 0;
    for (int64_t r = 0; r < n_req; r++) {
        if (used[r]) continue;
        used[r] = 1;
        zoom_group *gr = &groups[n_groups++];
        gr->idx[0] = r;
        gr->count = 1;
        int32_t s = req[r].seg;
        int64_t len = g->j1[s] - g->j0[s];
        int64_t mb = req_mb[r];
        if (is_fstat && out->seg_active[s] && mb < len && req_lfft[r] <= 65536) {
            for (int64_t r2 = r + 1; r2 < n_req && gr->count < ZOOM_KGRP; r2++) {
                if (used[r2]) continue;
                if (req[r2].seg == s && req_mb[r2] == mb && req_lfft[r2] == req_lfft[r]) {
                    used[r2] = 1;
                    gr->idx[gr->count++] = r2;
                }
            }
        }
    }
    free(used);

    uint64_t total_zoom_samp = 0;
    uint64_t total_fstat = 0;
    int oom = 0;
    const int single_det_fstat = (is_fstat && bs->n_det == 1 && bs->n_chan == 2);

    int max_thr = 1;
#ifdef _OPENMP
    max_thr = omp_get_max_threads();
    if (max_thr < 1) max_thr = 1;
#endif
    const int n_thr = (n_groups < (int64_t)max_thr) ? ((n_groups > 0) ? (int)n_groups : 1) : max_thr;

    #pragma omp parallel if(n_thr > 1 && !omp_in_parallel()) num_threads(n_thr) reduction(+:total_zoom_samp, total_fstat) reduction(|:oom)
    {
        vn_prec_thread_init();

        #pragma omp for schedule(dynamic, 1)
        for (int64_t gi = 0; gi < n_groups; gi++) {
            if (oom) continue;
            const zoom_group *gr = &groups[gi];
            const int64_t r0 = gr->idx[0];
            const int32_t s = req[r0].seg;
            if (!out->seg_active[s]) {
                if (n_req == 1 && g->n_seg == 1 && n_col == 1) {
                    size_t ef = is_complex ? 4u : 1u;
                    memset(out->data, 0, sizeof(float) * (size_t)g->stride * ef);
                }
                continue;
            }

            const int64_t a = g->j0[s], b = g->j1[s];
            const int64_t len = b - a;
            const int64_t mb = req_mb[r0];
            const int64_t lfft = req_lfft[r0];
            const fftwf_plan plan = req_plan[r0];
            const double t_start = ((bs->t0_gps + (double)a * bs->dt) - bs->ref_time_gps) - out->t_mid[s];
            const double T_act = (double)len * bs->dt;
            const double dt_box = T_act / (double)mb;
            const double df_z = 1.0 / ((double)lfft * dt_box);

            if (is_fstat) {
                const double A = out->abc[s * 3 + 0];
                const double B = out->abc[s * 3 + 1];
                const double C = out->abc[s * 3 + 2];
                const double D = A * B - C * C;
                const float fA = (!is_complex && D > 0.0) ? (float)(2.0 * A / D) : 0.0f;
                const float fB = (!is_complex && D > 0.0) ? (float)(2.0 * B / D) : 0.0f;
                const float f2C = (!is_complex && D > 0.0) ? (float)(-4.0 * C / D) : 0.0f;

                if (mb == len) {
                    /* Full-band zoom path (gr->count == 1): thread-local scratch + 4-step / r4 FFT! */
                    const int32_t c = req[r0].col;
                    const int64_t k_center = req[r0].bin_lo + (req[r0].bin_hi - req[r0].bin_lo) / 2;
                    const double f_center = (double)k_center * df;
                    const double fdc = out->col_fd[c];
                    const double fddc = out->col_fdd[c];
                    const vn_fft_4step *f4 = &req_f4[r0];
                    const vn_fft_r4 *r4 = &req_r4[r0];

                    size_t b_buf = ((sizeof(fftwf_complex) * (size_t)lfft + 63u) & ~63u);
                    size_t b_r4 = r4->enabled ? ((sizeof(fftwf_complex) * (size_t)(4 * r4->Q_ld) + 63u) & ~63u) : 0u;
                    size_t slab_bytes = 4u * b_buf + (f4->enabled ? vn_fft_4step_ws_bytes(f4) : 0u) + 2u * b_r4;
                    vn_spec_scratch sc = {0};
                    if (!vn_spec_scratch_begin(&sc, slab_bytes)) {
                        oom = 1;
                        continue;
                    }
                    fftwf_complex *in_a = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)lfft);
                    fftwf_complex *in_b = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)lfft);
                    fftwf_complex *out_a = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)lfft);
                    fftwf_complex *out_b = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)lfft);
                    vn_fft_4step_ws ws4 = {0};
                    fftwf_complex *r4_in = NULL, *r4_out = NULL;
                    int ok_sc = (in_a && in_b && out_a && out_b);
                    if (ok_sc && f4->enabled) ok_sc = vn_fft_4step_ws_bind(f4, &sc, &ws4);
                    if (ok_sc && r4->enabled) {
                        r4_in = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)(4 * r4->Q_ld));
                        r4_out = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)(4 * r4->Q_ld));
                        ok_sc = (r4_in && r4_out);
                    }
                    if (!ok_sc) {
                        vn_spec_scratch_end(&sc);
                        oom = 1;
                        continue;
                    }

                    /* Zero-trig shift when fdc == 0, fddc == 0 and f_center is an exact FFT bin of lfft */
                    int zero_trig = 0;
                    int64_t k_shift = 0;
                    double extra_cyc0 = 0.0;
                    if (fdc == 0.0 && fddc == 0.0) {
                        double exact_k = f_center * (double)lfft * bs->dt;
                        int64_t kr = (int64_t)llround(exact_k);
                        if (fabs(exact_k - (double)kr) * (double)len < 1.0e-7) {
                            zero_trig = 1;
                            k_shift = kr;
                            extra_cyc0 = -f_center * t_start;
                        }
                    }

                    zoom_fill_fullband_ab(bs, a, len, lfft, t_start, f_center, fdc, fddc,
                                          zero_trig, (float *)in_a, (float *)in_b);
                    total_zoom_samp += (uint64_t)len;

                    if (f4->enabled) {
                        int64_t q_lo = (req[r0].bin_lo - k_center) + k_shift;
                        int64_t q_cnt = req[r0].bin_hi - req[r0].bin_lo;
                        if (fabs(df - df_z) > 1.0e-12 * fabs(df)) { q_lo = 0; q_cnt = lfft; }
                        vn_fft_4step_exec_oop_w1(f4, in_a, out_a, &ws4, 0, 1, q_lo, q_cnt, (lfft >= 1048576));
                        vn_fft_4step_exec_oop_w1(f4, in_b, out_b, &ws4, 0, 1, q_lo, q_cnt, (lfft >= 1048576));
                    } else if (r4->enabled) {
                        vn_fft_r4_split((const float *)in_a, len, r4->Q, r4->Q_ld, (float *)r4_in);
                        vn_fft_r4_exec_sub(r4, r4_in, r4_out, out_a);
                        vn_fft_r4_split((const float *)in_b, len, r4->Q, r4->Q_ld, (float *)r4_in);
                        vn_fft_r4_exec_sub(r4, r4_in, r4_out, out_b);
                    } else {
                        fftwf_execute_dft(plan, in_a, out_a);
                        fftwf_execute_dft(plan, in_b, out_b);
                    }
                    req_nfft[r0] = 2;

                    zoom_extract_fstat(out_a, out_b, lfft, k_shift, df, df_z,
                                       t_start + 0.5 * dt_box, extra_cyc0,
                                       req[r0].bin_lo, req[r0].bin_hi, k_center,
                                       s, c, n_col, g, is_complex, fA, fB, f2C, out, &total_fstat);

                    vn_spec_scratch_end(&sc);
                } else {
                    /* Fused multi-request boxcar demodulation (1..ZOOM_KGRP requests read segment once) */
                    const int K = gr->count;
                    size_t b_k = ((sizeof(fftwf_complex) * (size_t)K * (size_t)lfft + 63u) & ~63u);
                    size_t b_1 = ((sizeof(fftwf_complex) * (size_t)lfft + 63u) & ~63u);
                    vn_spec_scratch sc = {0};
                    if (!vn_spec_scratch_begin(&sc, 2u * b_k + 2u * b_1)) {
                        oom = 1;
                        continue;
                    }
                    fftwf_complex *in_a_all = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)K * (size_t)lfft);
                    fftwf_complex *in_b_all = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)K * (size_t)lfft);
                    fftwf_complex *out_a = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)lfft);
                    fftwf_complex *out_b = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)lfft);
                    if (!in_a_all || !in_b_all || !out_a || !out_b) {
                        vn_spec_scratch_end(&sc);
                        oom = 1;
                        continue;
                    }
                    memset(in_a_all, 0, sizeof(fftwf_complex) * (size_t)K * (size_t)lfft);
                    memset(in_b_all, 0, sizeof(fftwf_complex) * (size_t)K * (size_t)lfft);

                    int64_t k_center[ZOOM_KGRP];
                    double f_center[ZOOM_KGRP], fdc[ZOOM_KGRP] = {0}, fddc[ZOOM_KGRP] = {0};
                    zoom_cphase cph[ZOOM_KGRP];
                    for (int k = 0; k < K; k++) {
                        int64_t rk = gr->idx[k];
                        int32_t ck = req[rk].col;
                        k_center[k] = req[rk].bin_lo + (req[rk].bin_hi - req[rk].bin_lo) / 2;
                        f_center[k] = (double)k_center[k] * df;
                        fdc[k] = out->col_fd[ck];
                        fddc[k] = out->col_fdd[ck];
                    }
                    int common_chirp = (K >= 2 && (fdc[0] != 0.0 || fddc[0] != 0.0));
                    if (common_chirp) {
                        for (int k = 1; k < K; k++) {
                            if (fdc[k] != fdc[0] || fddc[k] != fddc[0]) { common_chirp = 0; break; }
                        }
                    }
                    for (int k = 0; k < K; k++) {
                        zoom_cphase_init(&cph[k], f_center[k],
                                         common_chirp ? 0.0 : fdc[k],
                                         common_chirp ? 0.0 : fddc[k], bs->dt);
                    }
                    const double fdc0 = fdc[0], fddc0 = fddc[0];

                    const float *dar_base = single_det_fstat ? (vn_bs_re(bs, 0, 0) + a) : NULL;
                    const float *dai_base = single_det_fstat ? (vn_bs_im(bs, 0, 0) + a) : NULL;
                    const float *dbr_base = single_det_fstat ? (vn_bs_re(bs, 0, 1) + a) : NULL;
                    const float *dbi_base = single_det_fstat ? (vn_bs_im(bs, 0, 1) + a) : NULL;
                    _Alignas(32) float blk_ar[ZOOM_BLK], blk_ai[ZOOM_BLK], blk_br[ZOOM_BLK], blk_bi[ZOOM_BLK];
                    _Alignas(32) float ch_ar[ZOOM_BLK], ch_ai[ZOOM_BLK], ch_br[ZOOM_BLK], ch_bi[ZOOM_BLK];

                    for (int64_t q = 0; q < mb; q++) {
                        int64_t s0 = (q * len) / mb;
                        int64_t s1 = ((q + 1) * len) / mb;
                        double acc_ar[ZOOM_KGRP], acc_ai[ZOOM_KGRP], acc_br[ZOOM_KGRP], acc_bi[ZOOM_KGRP];
                        double cur_pr[ZOOM_KGRP], cur_pi[ZOOM_KGRP];
                        for (int k = 0; k < K; k++) {
                            acc_ar[k] = 0.0; acc_ai[k] = 0.0;
                            acc_br[k] = 0.0; acc_bi[k] = 0.0;
                            if (cph[k].is_const) {
                                double cyc0 = -f_center[k] * (t_start + (double)s0 * bs->dt);
                                cyc0 -= floor(cyc0);
                                cur_pr[k] = cos(VN_TWO_PI * cyc0);
                                cur_pi[k] = sin(VN_TWO_PI * cyc0);
                            } else {
                                cur_pr[k] = 1.0; cur_pi[k] = 0.0;
                            }
                        }
                        int64_t blk_idx = 0;
                        for (int64_t j0 = s0; j0 < s1; j0 += ZOOM_BLK, blk_idx++) {
                            int64_t n = (j0 + ZOOM_BLK <= s1) ? ZOOM_BLK : (s1 - j0);
                            if (blk_idx > 0 && (blk_idx & 63) == 0) {
                                for (int k = 0; k < K; k++) {
                                    if (cph[k].is_const) {
                                        double cyc0 = -f_center[k] * (t_start + (double)j0 * bs->dt);
                                        cyc0 -= floor(cyc0);
                                        cur_pr[k] = cos(VN_TWO_PI * cyc0);
                                        cur_pi[k] = sin(VN_TWO_PI * cyc0);
                                    }
                                }
                            }
                            const float *ar = NULL, *ai = NULL, *br = NULL, *bi = NULL;
                            int has_data = 1;
                            if (single_det_fstat) {
                                int vs = vn_bs_range_valid_state(bs, 0, a + j0, n);
                                if (vs == 0) {
                                    has_data = 0;
                                } else if (vs == 1) {
                                    ar = dar_base + j0; ai = dai_base + j0;
                                    br = dbr_base + j0; bi = dbi_base + j0;
                                } else {
                                    zoom_load_chunk_ab(bs, a, j0, n, blk_ar, blk_ai, blk_br, blk_bi);
                                    ar = blk_ar; ai = blk_ai; br = blk_br; bi = blk_bi;
                                }
                            } else {
                                if (!zoom_load_chunk_ab(bs, a, j0, n, blk_ar, blk_ai, blk_br, blk_bi)) {
                                    has_data = 0;
                                } else {
                                    ar = blk_ar; ai = blk_ai; br = blk_br; bi = blk_bi;
                                }
                            }
                            if (has_data) {
                                int post_rot = 0;
                                double cm_r = 1.0, cm_i = 0.0;
                                if (common_chirp) {
                                    double dur = (double)n * bs->dt;
                                    double t_m = t_start + ((double)j0 + 0.5 * (double)(n - 1)) * bs->dt;
                                    double f_ch = fdc0 * t_m + 0.5 * fddc0 * t_m * t_m;
                                    double d1_ch = 0.5 * fabs(f_ch) * dur;
                                    double d2_ch = 0.125 * fabs(fdc0 + fddc0 * t_m) * dur * dur +
                                                   (1.0 / 48.0) * fabs(fddc0) * dur * dur * dur;
                                    if (d1_ch + d2_ch < 2.0e-7) {
                                        /* Common chirp is constant to < 2e-7 cycles over this block:
                                         * skip per-sample chirp multiply and rotate block sums once! */
                                        double cm_cyc = -(0.5 * fdc0 * t_m * t_m + (fddc0 / 6.0) * t_m * t_m * t_m);
                                        cm_cyc -= floor(cm_cyc);
                                        cm_r = cos(VN_TWO_PI * cm_cyc);
                                        cm_i = sin(VN_TWO_PI * cm_cyc);
                                        post_rot = 1;
                                    } else {
                                        zoom_apply_common_chirp_ab(ar, ai, br, bi, j0, n, t_start, bs->dt,
                                                                   fdc0, fddc0, (d2_ch < 2.0e-6),
                                                                   ch_ar, ch_ai, ch_br, ch_bi);
                                        ar = ch_ar; ai = ch_ai; br = ch_br; bi = ch_bi;
                                    }
                                }
                                if (post_rot) {
                                    int k = 0;
                                    while (k < K) {
                                        if (k + 1 < K) {
                                            double bar0 = 0.0, bai0 = 0.0, bbr0 = 0.0, bbi0 = 0.0;
                                            double bar1 = 0.0, bai1 = 0.0, bbr1 = 0.0, bbi1 = 0.0;
                                            zoom_demod_accum_ab_const2(
                                                ar, ai, br, bi, n,
                                                cur_pr[k], cur_pi[k], &cph[k],
                                                cur_pr[k + 1], cur_pi[k + 1], &cph[k + 1],
                                                &bar0, &bai0, &bbr0, &bbi0,
                                                &bar1, &bai1, &bbr1, &bbi1);
                                            acc_ar[k] += bar0 * cm_r - bai0 * cm_i;
                                            acc_ai[k] += bar0 * cm_i + bai0 * cm_r;
                                            acc_br[k] += bbr0 * cm_r - bbi0 * cm_i;
                                            acc_bi[k] += bbr0 * cm_i + bbi0 * cm_r;
                                            acc_ar[k + 1] += bar1 * cm_r - bai1 * cm_i;
                                            acc_ai[k + 1] += bar1 * cm_i + bai1 * cm_r;
                                            acc_br[k + 1] += bbr1 * cm_r - bbi1 * cm_i;
                                            acc_bi[k + 1] += bbr1 * cm_i + bbi1 * cm_r;
                                            k += 2;
                                        } else {
                                            double bar0 = 0.0, bai0 = 0.0, bbr0 = 0.0, bbi0 = 0.0;
                                            zoom_demod_accum_ab_const1(
                                                ar, ai, br, bi, n, cur_pr[k], cur_pi[k], &cph[k],
                                                &bar0, &bai0, &bbr0, &bbi0);
                                            acc_ar[k] += bar0 * cm_r - bai0 * cm_i;
                                            acc_ai[k] += bar0 * cm_i + bai0 * cm_r;
                                            acc_br[k] += bbr0 * cm_r - bbi0 * cm_i;
                                            acc_bi[k] += bbr0 * cm_i + bbi0 * cm_r;
                                            k++;
                                        }
                                    }
                                } else {
                                    int k = 0;
                                    while (k < K) {
                                        if (k + 1 < K && cph[k].is_const && cph[k + 1].is_const) {
                                            zoom_demod_accum_ab_const2(
                                                ar, ai, br, bi, n,
                                                cur_pr[k], cur_pi[k], &cph[k],
                                                cur_pr[k + 1], cur_pi[k + 1], &cph[k + 1],
                                                &acc_ar[k], &acc_ai[k], &acc_br[k], &acc_bi[k],
                                                &acc_ar[k + 1], &acc_ai[k + 1], &acc_br[k + 1], &acc_bi[k + 1]);
                                            k += 2;
                                        } else if (cph[k].is_const) {
                                            zoom_demod_accum_ab_const1(
                                                ar, ai, br, bi, n, cur_pr[k], cur_pi[k], &cph[k],
                                                &acc_ar[k], &acc_ai[k], &acc_br[k], &acc_bi[k]);
                                            k++;
                                        } else {
                                            zoom_demod_accum_ab(ar, ai, br, bi, j0, n, t_start, bs->dt,
                                                                f_center[k], fdc[k], fddc[k], &cph[k],
                                                                &acc_ar[k], &acc_ai[k], &acc_br[k], &acc_bi[k]);
                                            k++;
                                        }
                                    }
                                }
                            }
                            if (n == ZOOM_BLK && j0 + ZOOM_BLK < s1) {
                                for (int k = 0; k < K; k++) {
                                    if (cph[k].is_const) {
                                        double nr = cur_pr[k] * cph[k].e_blk_r - cur_pi[k] * cph[k].e_blk_i;
                                        cur_pi[k] = cur_pr[k] * cph[k].e_blk_i + cur_pi[k] * cph[k].e_blk_r;
                                        cur_pr[k] = nr;
                                    }
                                }
                            }
                        }
                        for (int k = 0; k < K; k++) {
                            fftwf_complex *ia = in_a_all + (size_t)k * (size_t)lfft;
                            fftwf_complex *ib = in_b_all + (size_t)k * (size_t)lfft;
                            ia[q][0] = (float)acc_ar[k]; ia[q][1] = (float)acc_ai[k];
                            ib[q][0] = (float)acc_br[k]; ib[q][1] = (float)acc_bi[k];
                        }
                    }
                    total_zoom_samp += (uint64_t)K * (uint64_t)len;

                    for (int k = 0; k < K; k++) {
                        int64_t rk = gr->idx[k];
                        fftwf_complex *ia = in_a_all + (size_t)k * (size_t)lfft;
                        fftwf_complex *ib = in_b_all + (size_t)k * (size_t)lfft;
                        fftwf_execute_dft(plan, ia, out_a);
                        fftwf_execute_dft(plan, ib, out_b);
                        req_nfft[rk] = 2;

                        zoom_extract_fstat(out_a, out_b, lfft, 0, df, df_z,
                                           t_start + 0.5 * dt_box, 0.0,
                                           req[rk].bin_lo, req[rk].bin_hi, k_center[k],
                                           s, req[rk].col, n_col, g, is_complex, fA, fB, f2C, out, &total_fstat);
                    }

                    vn_spec_scratch_end(&sc);
                }
            } else {
                /* 1-channel power zoom (gr->count == 1) */
                const int32_t c = req[r0].col;
                const int64_t k_center = req[r0].bin_lo + (req[r0].bin_hi - req[r0].bin_lo) / 2;
                const double f_center = (double)k_center * df;
                const double fdc = out->col_fd[c];
                const double fddc = out->col_fdd[c];

                fftwf_complex *in = fftwf_alloc_complex((size_t)lfft);
                fftwf_complex *fftout = fftwf_alloc_complex((size_t)lfft);
                if (!in || !fftout) {
                    if (in) fftwf_free(in);
                    if (fftout) fftwf_free(fftout);
                    oom = 1;
                    continue;
                }
                float *dst = out->data + ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride;
                for (int64_t k = req[r0].bin_lo; k < req[r0].bin_hi; k++) {
                    dst[(k - out->k0[s]) + (int64_t)g->pad_bins] = 0.0f;
                }

                float blk_zr[ZOOM_BLK], blk_zi[ZOOM_BLK];
                uint64_t nfft_r = 0;
                for (int32_t d = 0; d < n_det; d++) {
                    memset(in, 0, sizeof(fftwf_complex) * (size_t)lfft);
                    int64_t n_valid = 0;
                    const float *re = vn_bs_re(bs, d, 0) + a;
                    const float *im = vn_bs_im(bs, d, 0) + a;

                    for (int64_t q = 0; q < mb; q++) {
                        int64_t s0 = (q * len) / mb;
                        int64_t s1 = ((q + 1) * len) / mb;
                        double acc_r = 0.0, acc_i = 0.0;
                        for (int64_t j0 = s0; j0 < s1; j0 += ZOOM_BLK) {
                            int64_t n = (j0 + ZOOM_BLK <= s1) ? ZOOM_BLK : (s1 - j0);
                            int vs = vn_bs_range_valid_state(bs, d, a + j0, n);
                            if (vs == 0) continue;
                            if (vs == 1) {
                                n_valid += n;
                                zoom_demod_accum_1ch(re + j0, im + j0, j0, n, t_start, bs->dt,
                                                     f_center, fdc, fddc, &acc_r, &acc_i);
                            } else {
                                int64_t nv_blk = 0;
                                for (int64_t m = 0; m < n; m++) {
                                    if (vn_bs_is_valid(bs, d, a + j0 + m)) {
                                        blk_zr[m] = re[j0 + m];
                                        blk_zi[m] = im[j0 + m];
                                        nv_blk++;
                                    } else {
                                        blk_zr[m] = 0.0f;
                                        blk_zi[m] = 0.0f;
                                    }
                                }
                                n_valid += nv_blk;
                                if (nv_blk > 0) {
                                    zoom_demod_accum_1ch(blk_zr, blk_zi, j0, n, t_start, bs->dt,
                                                         f_center, fdc, fddc, &acc_r, &acc_i);
                                }
                            }
                        }
                        in[q][0] = (float)acc_r;
                        in[q][1] = (float)acc_i;
                    }
                    total_zoom_samp += (uint64_t)len;
                    if (n_valid <= 0) continue;

                    fftwf_execute_dft(plan, in, fftout);
                    nfft_r++;

                    float scale = (float)(2.0 / (double)n_valid);
                    const double inv_dfz = 1.0 / df_z;
                    const int64_t base_slot = (int64_t)g->pad_bins - out->k0[s];
                    for (int64_t k = req[r0].bin_lo; k < req[r0].bin_hi; k++) {
                        int64_t dk = (int64_t)llround(((double)(k - k_center) * df) * inv_dfz);
                        int64_t idx = dk % lfft;
                        if (idx < 0) idx += lfft;
                        float or_ = fftout[idx][0], oi_ = fftout[idx][1];
                        dst[k + base_slot] += scale * (or_ * or_ + oi_ * oi_);
                    }
                }
                req_nfft[r0] = nfft_r;
                fftwf_free(in);
                fftwf_free(fftout);
            }
        }
    }

    if (!oom) {
        for (int64_t r = 0; r < n_req; r++) {
            if (req_nfft[r] > 0) {
                vn_status st = vn_count_fft(cnt, req_lfft[r], req_nfft[r]);
                if (st != VN_OK) {
                    free(groups); free(req_mb); free(req_lfft); free(req_plan);
                    free(req_f4); free(req_r4); free(req_nfft);
                    return st;
                }
            }
        }
        vn_count(cnt, VN_U_ZOOM_SAMPLE, total_zoom_samp);
        vn_count(cnt, VN_U_FSTAT_BIN, total_fstat);
    }

    free(groups); free(req_mb); free(req_lfft); free(req_plan);
    free(req_f4); free(req_r4); free(req_nfft);
    return oom ? VN_ENOMEM : VN_OK;
}
#endif /* VN_HAVE_FFTW */

vn_status vn_spec_run_zoom_lazy(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                                const vn_spectra_request *req, int64_t n_req,
                                vn_segspectra *out, vn_counters *cnt) {
#ifndef VN_HAVE_FFTW
    (void)spec; (void)bs; (void)g; (void)req; (void)n_req; (void)out; (void)cnt;
    return VN_EBACKEND;
#else
    const char *impl = getenv("VERNIER_SPECTRA_ZOOM_IMPL");
    if (spec->impl == 1 || (impl && strcmp(impl, "ref") == 0)) {
        return zoom_lazy_ref(spec, bs, g, req, n_req, out, cnt);
    }
    return zoom_lazy_fast(spec, bs, g, req, n_req, out, cnt);
#endif
}
