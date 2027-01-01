/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * fft_seg.c -- VN_SPEC_FFT_SEG: plain FFT per segment and detector, exact gap-aware normalization.
 * Supports VN_EMIT_POWER (chi2_{2*n_det}) and VN_EMIT_COMPLEX (W3: midpoint-referenced (Fa, Fb)
 * for n_det <= 2 with abc = (n_valid_0, n_valid_1, 0), compatible with COH_SEGCOMB).
 *
 * impl == 0 (default, EXACT): popcount valid count, zero-padded pruned P x M FFTs (L2-resident
 *   in-place for M >= 131072), fused 2-stream AVX2 sub-bin + twiddle ramp, direct first-det store.
 * impl == 1 ("ref", or VERNIER_SPECTRA_FFTSEG_IMPL=ref): original full-Nf reference implementation.
 */
#include <math.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#include "spectra_internal.h"
#include "../exec/gapseg.h"

#ifdef VN_HAVE_FFTW

static void fft_seg_extract_complex_ref(const float *out0, const float *out1, int64_t Nf,
                                        int64_t k_start, int64_t row_len, double df, double u0, double u_fft,
                                        int phase64, float *dst4) {
    double dph = -df * u0;
    dph -= floor(dph);
    double ekr = cos(VN_TWO_PI * dph), eki = sin(VN_TWO_PI * dph);
    double rr = 1.0, ri = 0.0;

    for (int64_t i = 0; i < row_len; i++) {
        int64_t k = k_start + i;
        if (phase64 || (i & 1023) == 0) {
            double cyc = -((double)k + u_fft) * df * u0;
            cyc -= floor(cyc);
            rr = cos(VN_TWO_PI * cyc);
            ri = sin(VN_TWO_PI * cyc);
        }
        int64_t km = k % Nf;
        if (km < 0) km += Nf;
        float rrf = (float)rr, rif = (float)ri;
        if (out0) {
            float ar = out0[2 * km + 0], ai = out0[2 * km + 1];
            dst4[4 * i + 0] = ar * rrf - ai * rif;
            dst4[4 * i + 1] = ar * rif + ai * rrf;
        } else {
            dst4[4 * i + 0] = 0.0f;
            dst4[4 * i + 1] = 0.0f;
        }
        if (out1) {
            float br = out1[2 * km + 0], bi = out1[2 * km + 1];
            dst4[4 * i + 2] = br * rrf - bi * rif;
            dst4[4 * i + 3] = br * rif + bi * rrf;
        } else {
            dst4[4 * i + 2] = 0.0f;
            dst4[4 * i + 3] = 0.0f;
        }
        if (!phase64) {
            double tr = rr * ekr - ri * eki;
            ri = rr * eki + ri * ekr;
            rr = tr;
        }
    }
}

static void fft_seg_extract_complex_strided(const float *out0, const float *out1, int64_t M,
                                            int64_t q_start, int64_t k_first, int64_t bin_step, int64_t n_out,
                                            double df, double u0, double u_fft, int phase64,
                                            float *dst4) {
    if (phase64) {
        const double dph_step = -(double)bin_step * df * u0;
        double d1_cyc = dph_step - floor(dph_step);
        const double ekr = cos(VN_TWO_PI * d1_cyc), eki = sin(VN_TWO_PI * d1_cyc);
#if VN_USE_AVX2
        enum { P64_EXT_BLK = 64 };
        double d4_cyc = 4.0 * dph_step; d4_cyc -= floor(d4_cyc);
        const __m256d vs4r = _mm256_set1_pd(cos(VN_TWO_PI * d4_cyc));
        const __m256d vs4i = _mm256_set1_pd(sin(VN_TWO_PI * d4_cyc));
        double lr[4], li[4];
        {
            double cr = 1.0, ci = 0.0;
            for (int l = 0; l < 4; l++) {
                lr[l] = cr; li[l] = ci;
                double tr = cr * ekr - ci * eki; ci = cr * eki + ci * ekr; cr = tr;
            }
        }
        const __m256d vlr = _mm256_loadu_pd(lr), vli = _mm256_loadu_pd(li);
        int64_t i = 0;
        while (i < n_out) {
            int64_t qm = (q_start + i) % M;
            if (qm < 0) qm += M;
            int64_t chunk = n_out - i;
            if (qm + chunk > M) chunk = M - qm;
            for (int64_t t0 = 0; t0 < chunk; t0 += P64_EXT_BLK) {
                int64_t t1 = (t0 + P64_EXT_BLK < chunk) ? (t0 + P64_EXT_BLK) : chunk;
                int64_t k0 = k_first + (i + t0) * bin_step;
                double cyc = -((double)k0 + u_fft) * df * u0; cyc -= floor(cyc);
                __m256d vb0r = _mm256_set1_pd(cos(VN_TWO_PI * cyc));
                __m256d vb0i = _mm256_set1_pd(sin(VN_TWO_PI * cyc));
                __m256d wr = _mm256_fnmadd_pd(vb0i, vli, _mm256_mul_pd(vb0r, vlr));
                __m256d wi = _mm256_fmadd_pd(vb0i, vlr, _mm256_mul_pd(vb0r, vli));
                int64_t t = t0;
                for (; t + 4 <= t1; t += 4) {
                    __m128 wrf = _mm256_cvtpd_ps(wr), wif = _mm256_cvtpd_ps(wi);
                    __m256 wr2 = _mm256_moveldup_ps(_mm256_insertf128_ps(_mm256_castps128_ps256(_mm_unpacklo_ps(wrf, wrf)),
                                                                         _mm_unpackhi_ps(wrf, wrf), 1));
                    __m256 wi2 = _mm256_moveldup_ps(_mm256_insertf128_ps(_mm256_castps128_ps256(_mm_unpacklo_ps(wif, wif)),
                                                                         _mm_unpackhi_ps(wif, wif), 1));
                    __m256 fa = _mm256_setzero_ps(), fb = _mm256_setzero_ps();
                    if (out0) {
                        __m256 a = _mm256_loadu_ps(out0 + 2 * (qm + t));
                        fa = _mm256_fmaddsub_ps(a, wr2, _mm256_mul_ps(_mm256_shuffle_ps(a, a, 0xB1), wi2));
                    }
                    if (out1) {
                        __m256 b = _mm256_loadu_ps(out1 + 2 * (qm + t));
                        fb = _mm256_fmaddsub_ps(b, wr2, _mm256_mul_ps(_mm256_shuffle_ps(b, b, 0xB1), wi2));
                    }
                    __m256 c02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa), _mm256_castps_pd(fb)));
                    __m256 c13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa), _mm256_castps_pd(fb)));
                    float *dp = dst4 + 4 * (i + t) * bin_step;
                    _mm_storeu_ps(dp + 0 * 4 * bin_step, _mm256_castps256_ps128(c02));
                    _mm_storeu_ps(dp + 1 * 4 * bin_step, _mm256_castps256_ps128(c13));
                    _mm_storeu_ps(dp + 2 * 4 * bin_step, _mm256_extractf128_ps(c02, 1));
                    _mm_storeu_ps(dp + 3 * 4 * bin_step, _mm256_extractf128_ps(c13, 1));
                    __m256d nwr = _mm256_fnmadd_pd(wi, vs4i, _mm256_mul_pd(wr, vs4r));
                    __m256d nwi = _mm256_fmadd_pd(wi, vs4r, _mm256_mul_pd(wr, vs4i));
                    wr = nwr; wi = nwi;
                }
                if (t < t1) {
                    int64_t kt = k_first + (i + t) * bin_step;
                    double ct = -((double)kt + u_fft) * df * u0; ct -= floor(ct);
                    double rr = cos(VN_TWO_PI * ct), ri = sin(VN_TWO_PI * ct);
                    for (; t < t1; t++) {
                        float rrf = (float)rr, rif = (float)ri;
                        float *dp = dst4 + 4 * (i + t) * bin_step;
                        if (out0) {
                            float ar = out0[2 * (qm + t) + 0], ai = out0[2 * (qm + t) + 1];
                            dp[0] = ar * rrf - ai * rif; dp[1] = ar * rif + ai * rrf;
                        } else { dp[0] = 0.0f; dp[1] = 0.0f; }
                        if (out1) {
                            float br = out1[2 * (qm + t) + 0], bi = out1[2 * (qm + t) + 1];
                            dp[2] = br * rrf - bi * rif; dp[3] = br * rif + bi * rrf;
                        } else { dp[2] = 0.0f; dp[3] = 0.0f; }
                        double tr = rr * ekr - ri * eki; ri = rr * eki + ri * ekr; rr = tr;
                    }
                }
            }
            i += chunk;
        }
#else
        int64_t i = 0;
        while (i < n_out) {
            int64_t qm = (q_start + i) % M;
            if (qm < 0) qm += M;
            int64_t chunk = n_out - i;
            if (qm + chunk > M) chunk = M - qm;
            double rr = 1.0, ri = 0.0;
            for (int64_t t = 0; t < chunk; t++) {
                if ((t & 63) == 0) {
                    int64_t k = k_first + (i + t) * bin_step;
                    double cyc = -((double)k + u_fft) * df * u0; cyc -= floor(cyc);
                    rr = cos(VN_TWO_PI * cyc); ri = sin(VN_TWO_PI * cyc);
                }
                float rrf = (float)rr, rif = (float)ri;
                float *dp = dst4 + 4 * (i + t) * bin_step;
                if (out0) {
                    float ar = out0[2 * (qm + t) + 0], ai = out0[2 * (qm + t) + 1];
                    dp[0] = ar * rrf - ai * rif; dp[1] = ar * rif + ai * rrf;
                } else { dp[0] = 0.0f; dp[1] = 0.0f; }
                if (out1) {
                    float br = out1[2 * (qm + t) + 0], bi = out1[2 * (qm + t) + 1];
                    dp[2] = br * rrf - bi * rif; dp[3] = br * rif + bi * rrf;
                } else { dp[2] = 0.0f; dp[3] = 0.0f; }
                double tr = rr * ekr - ri * eki; ri = rr * eki + ri * ekr; rr = tr;
            }
            i += chunk;
        }
#endif
        return;
    }

    const double dph_step = -(double)bin_step * df * u0;
    double d1_cyc = dph_step; d1_cyc -= floor(d1_cyc);
    const double ekr = cos(VN_TWO_PI * d1_cyc), eki = sin(VN_TWO_PI * d1_cyc);

#if VN_USE_AVX2
    enum { EXT_BLK = 64 };
    double d8_cyc = 8.0 * dph_step; d8_cyc -= floor(d8_cyc);
    const __m256 ve8r = _mm256_set1_ps((float)cos(VN_TWO_PI * d8_cyc));
    const __m256 ve8i = _mm256_set1_ps((float)sin(VN_TWO_PI * d8_cyc));
    float lr[8], li[8];
    {
        double cr = 1.0, ci = 0.0;
        for (int l = 0; l < 8; l++) {
            lr[l] = (float)cr; li[l] = (float)ci;
            double tr = cr * ekr - ci * eki;
            ci = cr * eki + ci * ekr;
            cr = tr;
        }
    }
    const __m256 vlr = _mm256_loadu_ps(lr), vli = _mm256_loadu_ps(li);
    const __m256 vzero = _mm256_setzero_ps();
    const int64_t fstride = 4 * bin_step;

    int64_t i = 0;
    while (i < n_out) {
        int64_t qm = (q_start + i) % M;
        if (qm < 0) qm += M;
        int64_t chunk = n_out - i;
        if (qm + chunk > M) chunk = M - qm;

        for (int64_t t0 = 0; t0 < chunk; t0 += EXT_BLK) {
            int64_t t1 = (t0 + EXT_BLK < chunk) ? (t0 + EXT_BLK) : chunk;
            int64_t k0 = k_first + (i + t0) * bin_step;
            double cyc = -((double)k0 + u_fft) * df * u0;
            cyc -= floor(cyc);
            double b0r = cos(VN_TWO_PI * cyc), b0i = sin(VN_TWO_PI * cyc);
            __m256 vb0r = _mm256_set1_ps((float)b0r), vb0i = _mm256_set1_ps((float)b0i);
            __m256 vrr = _mm256_fnmadd_ps(vb0i, vli, _mm256_mul_ps(vb0r, vlr));
            __m256 vri = _mm256_fmadd_ps(vb0i, vlr, _mm256_mul_ps(vb0r, vli));

            int64_t t = t0;
            for (; t + 8 <= t1; t += 8) {
                __m256 far = vzero, fai = vzero, fbr = vzero, fbi = vzero;
                if (out0) {
                    __m256 a0 = _mm256_loadu_ps(out0 + 2 * (qm + t));
                    __m256 a1 = _mm256_loadu_ps(out0 + 2 * (qm + t) + 8);
                    __m256 alo = _mm256_permute2f128_ps(a0, a1, 0x20);
                    __m256 ahi = _mm256_permute2f128_ps(a0, a1, 0x31);
                    __m256 ar = _mm256_shuffle_ps(alo, ahi, 0x88);
                    __m256 ai = _mm256_shuffle_ps(alo, ahi, 0xDD);
                    far = _mm256_fnmadd_ps(ai, vri, _mm256_mul_ps(ar, vrr));
                    fai = _mm256_fmadd_ps(ai, vrr, _mm256_mul_ps(ar, vri));
                }
                if (out1) {
                    __m256 b0 = _mm256_loadu_ps(out1 + 2 * (qm + t));
                    __m256 b1 = _mm256_loadu_ps(out1 + 2 * (qm + t) + 8);
                    __m256 blo = _mm256_permute2f128_ps(b0, b1, 0x20);
                    __m256 bhi = _mm256_permute2f128_ps(b0, b1, 0x31);
                    __m256 br = _mm256_shuffle_ps(blo, bhi, 0x88);
                    __m256 bi = _mm256_shuffle_ps(blo, bhi, 0xDD);
                    fbr = _mm256_fnmadd_ps(bi, vri, _mm256_mul_ps(br, vrr));
                    fbi = _mm256_fmadd_ps(bi, vrr, _mm256_mul_ps(br, vri));
                }

                __m256d fa_lo = _mm256_castps_pd(_mm256_unpacklo_ps(far, fai));
                __m256d fa_hi = _mm256_castps_pd(_mm256_unpackhi_ps(far, fai));
                __m256d fb_lo = _mm256_castps_pd(_mm256_unpacklo_ps(fbr, fbi));
                __m256d fb_hi = _mm256_castps_pd(_mm256_unpackhi_ps(fbr, fbi));

                __m256 q04 = _mm256_castpd_ps(_mm256_unpacklo_pd(fa_lo, fb_lo));
                __m256 q15 = _mm256_castpd_ps(_mm256_unpackhi_pd(fa_lo, fb_lo));
                __m256 q26 = _mm256_castpd_ps(_mm256_unpacklo_pd(fa_hi, fb_hi));
                __m256 q37 = _mm256_castpd_ps(_mm256_unpackhi_pd(fa_hi, fb_hi));

                float *dp = dst4 + (i + t) * fstride;
                _mm_storeu_ps(dp + 0 * fstride, _mm256_castps256_ps128(q04));
                _mm_storeu_ps(dp + 1 * fstride, _mm256_castps256_ps128(q15));
                _mm_storeu_ps(dp + 2 * fstride, _mm256_castps256_ps128(q26));
                _mm_storeu_ps(dp + 3 * fstride, _mm256_castps256_ps128(q37));
                _mm_storeu_ps(dp + 4 * fstride, _mm256_extractf128_ps(q04, 1));
                _mm_storeu_ps(dp + 5 * fstride, _mm256_extractf128_ps(q15, 1));
                _mm_storeu_ps(dp + 6 * fstride, _mm256_extractf128_ps(q26, 1));
                _mm_storeu_ps(dp + 7 * fstride, _mm256_extractf128_ps(q37, 1));

                __m256 nrr = _mm256_fnmadd_ps(vri, ve8i, _mm256_mul_ps(vrr, ve8r));
                __m256 nri = _mm256_fmadd_ps(vri, ve8r, _mm256_mul_ps(vrr, ve8i));
                vrr = nrr; vri = nri;
            }
            if (t < t1) {
                int64_t kt = k_first + (i + t) * bin_step;
                double ct = -((double)kt + u_fft) * df * u0; ct -= floor(ct);
                double rr = cos(VN_TWO_PI * ct), ri = sin(VN_TWO_PI * ct);
                for (; t < t1; t++) {
                    float rrf = (float)rr, rif = (float)ri;
                    float *dp = dst4 + (i + t) * fstride;
                    if (out0) {
                        float ar = out0[2 * (qm + t) + 0], ai = out0[2 * (qm + t) + 1];
                        dp[0] = ar * rrf - ai * rif;
                        dp[1] = ar * rif + ai * rrf;
                    } else { dp[0] = 0.0f; dp[1] = 0.0f; }
                    if (out1) {
                        float br = out1[2 * (qm + t) + 0], bi = out1[2 * (qm + t) + 1];
                        dp[2] = br * rrf - bi * rif;
                        dp[3] = br * rif + bi * rrf;
                    } else { dp[2] = 0.0f; dp[3] = 0.0f; }
                    double tr = rr * ekr - ri * eki;
                    ri = rr * eki + ri * ekr;
                    rr = tr;
                }
            }
        }
        i += chunk;
    }
#else
    int64_t i = 0;
    while (i < n_out) {
        int64_t qm = (q_start + i) % M;
        if (qm < 0) qm += M;
        int64_t chunk = n_out - i;
        if (qm + chunk > M) chunk = M - qm;
        double rr = 1.0, ri = 0.0;
        for (int64_t t = 0; t < chunk; t++) {
            if ((t & 1023) == 0) {
                int64_t k = k_first + (i + t) * bin_step;
                double cyc = -((double)k + u_fft) * df * u0;
                cyc -= floor(cyc);
                rr = cos(VN_TWO_PI * cyc);
                ri = sin(VN_TWO_PI * cyc);
            }
            float rrf = (float)rr, rif = (float)ri;
            float *dp = dst4 + 4 * (i + t) * bin_step;
            if (out0) {
                float ar = out0[2 * (qm + t) + 0], ai = out0[2 * (qm + t) + 1];
                dp[0] = ar * rrf - ai * rif;
                dp[1] = ar * rif + ai * rrf;
            } else { dp[0] = 0.0f; dp[1] = 0.0f; }
            if (out1) {
                float br = out1[2 * (qm + t) + 0], bi = out1[2 * (qm + t) + 1];
                dp[2] = br * rrf - bi * rif;
                dp[3] = br * rif + bi * rrf;
            } else { dp[2] = 0.0f; dp[3] = 0.0f; }
            double tr = rr * ekr - ri * eki;
            ri = rr * eki + ri * ekr;
            rr = tr;
        }
        i += chunk;
    }
#endif
}

static vn_status fft_seg_ref(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                             vn_segspectra *out, vn_counters *cnt) {
    const int phase64 = spec->phase64;
    const int is_complex = (spec->emit == VN_EMIT_COMPLEX);
    const size_t elem_floats = is_complex ? 4u : 1u;
    fftwf_plan plan = NULL;
    vn_status st = vn_fft_plan_get(g->Nf, FFTW_FORWARD, &plan);
    if (st != VN_OK) return st;

    const int32_t n_seg = g->n_seg;
    const int32_t n_col = g->n_col;
    const int32_t n_det = bs->n_det;
    const int64_t Nf = g->Nf;
    const int64_t row_len = (int64_t)g->n_bins + 2 * (int64_t)g->pad_bins;
    uint64_t total_ffts = 0;
    int oom = 0;

    #pragma omp parallel reduction(+:total_ffts) reduction(|:oom)
    {
        vn_prec_thread_init();
        fftwf_complex *in = fftwf_alloc_complex((size_t)Nf);
        fftwf_complex *fftout0 = fftwf_alloc_complex((size_t)Nf);
        fftwf_complex *fftout1 = (is_complex && n_det == 2) ? fftwf_alloc_complex((size_t)Nf) : NULL;
        if (!in || !fftout0 || (is_complex && n_det == 2 && !fftout1)) {
            oom = 1;
        }

        #pragma omp for schedule(dynamic, 1)
        for (int32_t s = 0; s < n_seg; s++) {
            if (oom) continue;
            int64_t a = g->j0[s], b = g->j1[s];
            int64_t len = b - a;
            float *dst0 = out->data + ((size_t)s * (size_t)n_col) * (size_t)g->stride * elem_floats;

            if (is_complex) {
                int64_t nv0 = vn_bs_count_valid(bs, 0, a, len);
                int64_t nv1 = (n_det == 2) ? vn_bs_count_valid(bs, 1, a, len) : 0;
                int any_det = (nv0 > 0 || nv1 > 0);
                out->abc[s * 3 + 0] = (double)nv0;
                out->abc[s * 3 + 1] = (n_det == 2) ? (double)nv1 : (nv0 > 0 ? 1.0 : 0.0);
                out->abc[s * 3 + 2] = 0.0;
                out->seg_active[s] = (uint8_t)(any_det ? 1 : 0);
                if (!any_det) {
                    memset(dst0, 0, sizeof(float) * (size_t)g->stride * 4u);
                } else {
                    const float *p0 = NULL, *p1 = NULL;
                    if (nv0 > 0) {
                        vn_apply_subbin_ramp(vn_bs_re(bs, 0, 0) + a, vn_bs_im(bs, 0, 0) + a,
                                             len, Nf, g->u_fft[s], phase64, (float *)in);
                        fftwf_execute_dft(plan, in, fftout0);
                        p0 = (const float *)fftout0;
                        total_ffts += 1;
                    }
                    if (nv1 > 0) {
                        vn_apply_subbin_ramp(vn_bs_re(bs, 1, 0) + a, vn_bs_im(bs, 1, 0) + a,
                                             len, Nf, g->u_fft[s], phase64, (float *)in);
                        fftwf_execute_dft(plan, in, fftout1);
                        p1 = (const float *)fftout1;
                        total_ffts += 1;
                    }
                    double t_start = (bs->t0_gps + (double)a * bs->dt) - bs->ref_time_gps;
                    double u0 = t_start - out->t_mid[s];
                    int64_t k_start = out->k0[s] - (int64_t)g->pad_bins;
                    fft_seg_extract_complex_ref(p0, p1, Nf, k_start, row_len, g->df_out, u0,
                                                g->u_fft[s], phase64, dst0);
                    if (g->stride > row_len) {
                        memset(dst0 + (size_t)row_len * 4u, 0, sizeof(float) * (size_t)(g->stride - row_len) * 4u);
                    }
                }
            } else {
                memset(dst0, 0, sizeof(float) * (size_t)g->stride);
                int any_det = 0;
                for (int32_t d = 0; d < n_det; d++) {
                    int64_t n_valid = 0;
                    if (bs->valid) {
                        for (int64_t j = 0; j < len; j++) {
                            n_valid += vn_bs_is_valid(bs, d, a + j);
                        }
                    } else {
                        n_valid = len;
                    }
                    if (n_valid < vn_x_min_valid_samples(spec, g->n_seg_samp)) continue;   /* min_valid_frac mask */
                    if (!vn_x_term_kept(spec, s, d, n_det)) continue;                     /* term keep mask */
                    any_det = 1;

                    const float *re = vn_bs_re(bs, d, 0) + a;
                    const float *im = vn_bs_im(bs, d, 0) + a;
                    vn_apply_subbin_ramp(re, im, len, Nf, g->u_fft[s], phase64, (float *)in);
                    fftwf_execute_dft(plan, in, fftout0);
                    total_ffts += 1;

                    float scale = (float)(2.0 / (double)n_valid);
                    {   /* per-term weight (1 = off: unchanged) */
                        const float wt = vn_x_term_weight(spec, s, d, n_det);
                        if (wt != 1.0f) scale *= wt;
                    }
                    int64_t k_start = out->k0[s] - (int64_t)g->pad_bins;
                    const float *xf = (const float *)fftout0;

                    int64_t i = 0;
                    while (i < row_len) {
                        int64_t km = (k_start + i) % Nf;
                        if (km < 0) km += Nf;
                        int64_t chunk = row_len - i;
                        if (km + chunk > Nf) chunk = Nf - km;

                        int64_t t = 0;
#if VN_USE_AVX2
                        __m256 vsc = _mm256_set1_ps(scale);
                        for (; t + 8 <= chunk; t += 8) {
                            __m256 p0 = _mm256_loadu_ps(xf + 2 * (km + t));
                            __m256 p1 = _mm256_loadu_ps(xf + 2 * (km + t) + 8);
                            __m256 lo = _mm256_permute2f128_ps(p0, p1, 0x20);
                            __m256 hi = _mm256_permute2f128_ps(p0, p1, 0x31);
                            __m256 xr = _mm256_shuffle_ps(lo, hi, 0x88);
                            __m256 xi = _mm256_shuffle_ps(lo, hi, 0xDD);
                            __m256 pw = _mm256_fmadd_ps(xr, xr, _mm256_mul_ps(xi, xi));
                            __m256 cur = _mm256_loadu_ps(dst0 + i + t);
                            _mm256_storeu_ps(dst0 + i + t, _mm256_fmadd_ps(vsc, pw, cur));
                        }
#endif
                        for (; t < chunk; t++) {
                            float xr = xf[2 * (km + t) + 0];
                            float xi = xf[2 * (km + t) + 1];
                            dst0[i + t] += scale * (xr * xr + xi * xi);
                        }
                        i += chunk;
                    }
                }
                out->seg_active[s] = (uint8_t)(any_det ? 1 : 0);
            }
            for (int32_t c = 1; c < n_col; c++) {
                float *dstc = out->data + ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride * elem_floats;
                memcpy(dstc, dst0, sizeof(float) * (size_t)g->stride * elem_floats);
            }
        }

        if (in) fftwf_free(in);
        if (fftout0) fftwf_free(fftout0);
        if (fftout1) fftwf_free(fftout1);
    }

    if (oom) return VN_ENOMEM;
    if (total_ffts > 0) {
        st = vn_count_fft(cnt, Nf, total_ffts);
        if (st != VN_OK) return st;
    }
    return VN_OK;
}

static void pack_ramp_single(const float *re, const float *im, int64_t len, int64_t M, int64_t Nf,
                             double u_tot, int phase64, float *in) {
    int64_t n_init = (len < M) ? len : M;
    if (u_tot == 0.0) {
        int64_t j = 0;
#if VN_USE_AVX2
        for (; j + 8 <= n_init; j += 8) {
            __m256 r = _mm256_loadu_ps(re + j), i = _mm256_loadu_ps(im + j);
            __m256 lo = _mm256_unpacklo_ps(r, i), hi = _mm256_unpackhi_ps(r, i);
            _mm256_storeu_ps(in + 2 * j,     _mm256_permute2f128_ps(lo, hi, 0x20));
            _mm256_storeu_ps(in + 2 * j + 8, _mm256_permute2f128_ps(lo, hi, 0x31));
        }
#endif
        for (; j < n_init; j++) {
            in[2 * j + 0] = re[j]; in[2 * j + 1] = im[j];
        }
        for (int64_t jj = M; jj < len; jj++) {
            int64_t idx = jj % M;
            in[2 * idx + 0] += re[jj]; in[2 * idx + 1] += im[jj];
        }
    } else if (phase64) {
        const double slope = -u_tot / (double)Nf;
        double d1_cyc = slope - floor(slope);
        const double d1r = cos(VN_TWO_PI * d1_cyc), d1i = sin(VN_TWO_PI * d1_cyc);
#if VN_USE_AVX2
        enum { P64_RMP_BLK = 64 };
        double d4_cyc = 4.0 * slope; d4_cyc -= floor(d4_cyc);
        const __m256d vs4r = _mm256_set1_pd(cos(VN_TWO_PI * d4_cyc));
        const __m256d vs4i = _mm256_set1_pd(sin(VN_TWO_PI * d4_cyc));
        double lr[4], li[4];
        {
            double cr = 1.0, ci = 0.0;
            for (int l = 0; l < 4; l++) {
                lr[l] = cr; li[l] = ci;
                double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
            }
        }
        const __m256d vlr = _mm256_loadu_pd(lr), vli = _mm256_loadu_pd(li);
        for (int64_t j0 = 0; j0 < n_init; j0 += P64_RMP_BLK) {
            int64_t j1 = (j0 + P64_RMP_BLK < n_init) ? (j0 + P64_RMP_BLK) : n_init;
            double c0 = slope * (double)j0; c0 -= floor(c0);
            __m256d vb0r = _mm256_set1_pd(cos(VN_TWO_PI * c0));
            __m256d vb0i = _mm256_set1_pd(sin(VN_TWO_PI * c0));
            __m256d wr = _mm256_fnmadd_pd(vb0i, vli, _mm256_mul_pd(vb0r, vlr));
            __m256d wi = _mm256_fmadd_pd(vb0i, vlr, _mm256_mul_pd(vb0r, vli));
            int64_t j = j0;
            for (; j + 4 <= j1; j += 4) {
                __m256d xr = _mm256_cvtps_pd(_mm_loadu_ps(re + j));
                __m256d xi = _mm256_cvtps_pd(_mm_loadu_ps(im + j));
                __m256d yr = _mm256_fnmadd_pd(xi, wi, _mm256_mul_pd(xr, wr));
                __m256d yi = _mm256_fmadd_pd(xi, wr, _mm256_mul_pd(xr, wi));
                __m128 yrf = _mm256_cvtpd_ps(yr), yif = _mm256_cvtpd_ps(yi);
                _mm_storeu_ps(in + 2 * j + 0, _mm_unpacklo_ps(yrf, yif));
                _mm_storeu_ps(in + 2 * j + 4, _mm_unpackhi_ps(yrf, yif));
                __m256d nwr = _mm256_fnmadd_pd(wi, vs4i, _mm256_mul_pd(wr, vs4r));
                __m256d nwi = _mm256_fmadd_pd(wi, vs4r, _mm256_mul_pd(wr, vs4i));
                wr = nwr; wi = nwi;
            }
            if (j < j1) {
                double ct = slope * (double)j; ct -= floor(ct);
                double cr = cos(VN_TWO_PI * ct), ci = sin(VN_TWO_PI * ct);
                for (; j < j1; j++) {
                    double xr = (double)re[j], xi = (double)im[j];
                    in[2 * j + 0] = (float)(xr * cr - xi * ci);
                    in[2 * j + 1] = (float)(xr * ci + xi * cr);
                    double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
                }
            }
        }
#else
        double cr = 1.0, ci = 0.0;
        for (int64_t j = 0; j < n_init; j++) {
            if ((j & 63) == 0) {
                double ct = slope * (double)j; ct -= floor(ct);
                cr = cos(VN_TWO_PI * ct); ci = sin(VN_TWO_PI * ct);
            }
            double xr = (double)re[j], xi = (double)im[j];
            in[2 * j + 0] = (float)(xr * cr - xi * ci);
            in[2 * j + 1] = (float)(xr * ci + xi * cr);
            double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
        }
#endif
        for (int64_t jj = M; jj < len; jj++) {
            double cyc = slope * (double)jj; cyc -= floor(cyc);
            double ang = VN_TWO_PI * cyc;
            double rr = cos(ang), ri = sin(ang);
            double xr = (double)re[jj], xi = (double)im[jj];
            int64_t idx = jj % M;
            in[2 * idx + 0] += (float)(xr * rr - xi * ri);
            in[2 * idx + 1] += (float)(xr * ri + xi * rr);
        }
    } else {
        const double slope = -u_tot / (double)Nf;
#if VN_USE_AVX2
        enum { RMP_BLK = 256 };
        double d1_cyc = slope; d1_cyc -= floor(d1_cyc);
        double d1r = cos(VN_TWO_PI * d1_cyc), d1i = sin(VN_TWO_PI * d1_cyc);
        double d16_cyc = 16.0 * slope; d16_cyc -= floor(d16_cyc);
        const __m256 vstep_r = _mm256_set1_ps((float)cos(VN_TWO_PI * d16_cyc));
        const __m256 vstep_i = _mm256_set1_ps((float)sin(VN_TWO_PI * d16_cyc));
        double o8_cyc = 8.0 * slope; o8_cyc -= floor(o8_cyc);
        const __m256 vo8_r = _mm256_set1_ps((float)cos(VN_TWO_PI * o8_cyc));
        const __m256 vo8_i = _mm256_set1_ps((float)sin(VN_TWO_PI * o8_cyc));

        float lane_r[8], lane_i[8];
        {
            double cr = 1.0, ci = 0.0;
            for (int l = 0; l < 8; l++) {
                lane_r[l] = (float)cr; lane_i[l] = (float)ci;
                double tr = cr * d1r - ci * d1i;
                ci = cr * d1i + ci * d1r;
                cr = tr;
            }
        }
        const __m256 vlr = _mm256_loadu_ps(lane_r), vli = _mm256_loadu_ps(lane_i);

        double dblk_cyc = (double)RMP_BLK * slope; dblk_cyc -= floor(dblk_cyc);
        const double dbr = cos(VN_TWO_PI * dblk_cyc), dbi = sin(VN_TWO_PI * dblk_cyc);
        double b0r = 1.0, b0i = 0.0;

        for (int64_t j0 = 0; j0 < n_init; j0 += RMP_BLK) {
            int64_t j1 = (j0 + RMP_BLK < n_init) ? (j0 + RMP_BLK) : n_init;
            if ((j0 & 16383) == 0) {
                double c0 = slope * (double)j0; c0 -= floor(c0);
                b0r = cos(VN_TWO_PI * c0); b0i = sin(VN_TWO_PI * c0);
            }
            __m256 vb0r = _mm256_set1_ps((float)b0r), vb0i = _mm256_set1_ps((float)b0i);
            {
                double tr = b0r * dbr - b0i * dbi;
                b0i = b0r * dbi + b0i * dbr;
                b0r = tr;
            }
            __m256 wr0 = _mm256_fnmadd_ps(vb0i, vli, _mm256_mul_ps(vb0r, vlr));
            __m256 wi0 = _mm256_fmadd_ps(vb0i, vlr, _mm256_mul_ps(vb0r, vli));
            __m256 wr1 = _mm256_fnmadd_ps(wi0, vo8_i, _mm256_mul_ps(wr0, vo8_r));
            __m256 wi1 = _mm256_fmadd_ps(wi0, vo8_r, _mm256_mul_ps(wr0, vo8_i));

            int64_t j = j0;
            for (; j + 16 <= j1; j += 16) {
                __m256 xr0 = _mm256_loadu_ps(re + j),     xi0 = _mm256_loadu_ps(im + j);
                __m256 xr1 = _mm256_loadu_ps(re + j + 8), xi1 = _mm256_loadu_ps(im + j + 8);
                __m256 yr0 = _mm256_fnmadd_ps(xi0, wi0, _mm256_mul_ps(xr0, wr0));
                __m256 yi0 = _mm256_fmadd_ps(xi0, wr0, _mm256_mul_ps(xr0, wi0));
                __m256 lo0 = _mm256_unpacklo_ps(yr0, yi0), hi0 = _mm256_unpackhi_ps(yr0, yi0);
                _mm256_storeu_ps(in + 2 * j,      _mm256_permute2f128_ps(lo0, hi0, 0x20));
                _mm256_storeu_ps(in + 2 * j + 8,  _mm256_permute2f128_ps(lo0, hi0, 0x31));

                __m256 yr1 = _mm256_fnmadd_ps(xi1, wi1, _mm256_mul_ps(xr1, wr1));
                __m256 yi1 = _mm256_fmadd_ps(xi1, wr1, _mm256_mul_ps(xr1, wi1));
                __m256 lo1 = _mm256_unpacklo_ps(yr1, yi1), hi1 = _mm256_unpackhi_ps(yr1, yi1);
                _mm256_storeu_ps(in + 2 * j + 16, _mm256_permute2f128_ps(lo1, hi1, 0x20));
                _mm256_storeu_ps(in + 2 * j + 24, _mm256_permute2f128_ps(lo1, hi1, 0x31));

                __m256 nwr0 = _mm256_fnmadd_ps(wi0, vstep_i, _mm256_mul_ps(wr0, vstep_r));
                __m256 nwi0 = _mm256_fmadd_ps(wi0, vstep_r, _mm256_mul_ps(wr0, vstep_i));
                __m256 nwr1 = _mm256_fnmadd_ps(wi1, vstep_i, _mm256_mul_ps(wr1, vstep_r));
                __m256 nwi1 = _mm256_fmadd_ps(wi1, vstep_r, _mm256_mul_ps(wr1, vstep_i));
                wr0 = nwr0; wi0 = nwi0; wr1 = nwr1; wi1 = nwi1;
            }
            if (j < j1) {
                double ct = slope * (double)j; ct -= floor(ct);
                double cr = cos(VN_TWO_PI * ct), ci = sin(VN_TWO_PI * ct);
                for (; j < j1; j++) {
                    float crf = (float)cr, cif = (float)ci;
                    float xr = re[j], xi = im[j];
                    in[2 * j + 0] = xr * crf - xi * cif;
                    in[2 * j + 1] = xr * cif + xi * crf;
                    double tr = cr * d1r - ci * d1i;
                    ci = cr * d1i + ci * d1r;
                    cr = tr;
                }
            }
        }
#else
        double d1_cyc = slope; d1_cyc -= floor(d1_cyc);
        double d1r = cos(VN_TWO_PI * d1_cyc), d1i = sin(VN_TWO_PI * d1_cyc);
        double cr = 1.0, ci = 0.0;
        for (int64_t j = 0; j < n_init; j++) {
            if ((j & 1023) == 0) {
                double ct = slope * (double)j; ct -= floor(ct);
                cr = cos(VN_TWO_PI * ct); ci = sin(VN_TWO_PI * ct);
            }
            float crf = (float)cr, cif = (float)ci;
            float xr = re[j], xi = im[j];
            in[2 * j + 0] = xr * crf - xi * cif;
            in[2 * j + 1] = xr * cif + xi * crf;
            double tr = cr * d1r - ci * d1i;
            ci = cr * d1i + ci * d1r;
            cr = tr;
        }
#endif
        if (len > M) {
            double ct = slope * (double)M; ct -= floor(ct);
            double cr = cos(VN_TWO_PI * ct), ci = sin(VN_TWO_PI * ct);
            for (int64_t jj = M; jj < len; jj++) {
                if ((jj & 1023) == 0) {
                    double c2 = slope * (double)jj; c2 -= floor(c2);
                    cr = cos(VN_TWO_PI * c2); ci = sin(VN_TWO_PI * c2);
                }
                float crf = (float)cr, cif = (float)ci;
                float xr = re[jj], xi = im[jj];
                int64_t idx = jj % M;
                in[2 * idx + 0] += xr * crf - xi * cif;
                in[2 * idx + 1] += xr * cif + xi * crf;
                double tr = cr * d1r - ci * d1i;
                ci = cr * d1i + ci * d1r;
                cr = tr;
            }
        }
    }

    if (len < M) {
        memset(in + 2 * len, 0, sizeof(float) * 2 * (size_t)(M - len));
    }
}

static void extract_power_strided(const float *xf, int64_t M, int64_t q_start, int64_t n_out,
                                  float scale, float *dst, int64_t dst_stride, int overwrite) {
    int64_t i = 0;
    while (i < n_out) {
        int64_t qm = (q_start + i) % M;
        if (qm < 0) qm += M;
        int64_t chunk = n_out - i;
        if (qm + chunk > M) chunk = M - qm;
        int64_t t = 0;
#if VN_USE_AVX2
        __m256 vsc = _mm256_set1_ps(scale);
        if (dst_stride == 1) {
            if (overwrite) {
                for (; t + 8 <= chunk; t += 8) {
                    __m256 p0 = _mm256_loadu_ps(xf + 2 * (qm + t));
                    __m256 p1 = _mm256_loadu_ps(xf + 2 * (qm + t) + 8);
                    __m256 lo = _mm256_permute2f128_ps(p0, p1, 0x20);
                    __m256 hi = _mm256_permute2f128_ps(p0, p1, 0x31);
                    __m256 xr = _mm256_shuffle_ps(lo, hi, 0x88);
                    __m256 xi = _mm256_shuffle_ps(lo, hi, 0xDD);
                    __m256 pw = _mm256_fmadd_ps(xr, xr, _mm256_mul_ps(xi, xi));
                    _mm256_storeu_ps(dst + i + t, _mm256_mul_ps(vsc, pw));
                }
            } else {
                for (; t + 8 <= chunk; t += 8) {
                    __m256 p0 = _mm256_loadu_ps(xf + 2 * (qm + t));
                    __m256 p1 = _mm256_loadu_ps(xf + 2 * (qm + t) + 8);
                    __m256 lo = _mm256_permute2f128_ps(p0, p1, 0x20);
                    __m256 hi = _mm256_permute2f128_ps(p0, p1, 0x31);
                    __m256 xr = _mm256_shuffle_ps(lo, hi, 0x88);
                    __m256 xi = _mm256_shuffle_ps(lo, hi, 0xDD);
                    __m256 pw = _mm256_fmadd_ps(xr, xr, _mm256_mul_ps(xi, xi));
                    __m256 cur = _mm256_loadu_ps(dst + i + t);
                    _mm256_storeu_ps(dst + i + t, _mm256_fmadd_ps(vsc, pw, cur));
                }
            }
        } else {
            float tmp[8];
            for (; t + 8 <= chunk; t += 8) {
                __m256 p0 = _mm256_loadu_ps(xf + 2 * (qm + t));
                __m256 p1 = _mm256_loadu_ps(xf + 2 * (qm + t) + 8);
                __m256 lo = _mm256_permute2f128_ps(p0, p1, 0x20);
                __m256 hi = _mm256_permute2f128_ps(p0, p1, 0x31);
                __m256 xr = _mm256_shuffle_ps(lo, hi, 0x88);
                __m256 xi = _mm256_shuffle_ps(lo, hi, 0xDD);
                __m256 pw = _mm256_mul_ps(vsc, _mm256_fmadd_ps(xr, xr, _mm256_mul_ps(xi, xi)));
                _mm256_storeu_ps(tmp, pw);
                float *dp = dst + (i + t) * dst_stride;
                if (overwrite) {
                    dp[0 * dst_stride] = tmp[0]; dp[1 * dst_stride] = tmp[1];
                    dp[2 * dst_stride] = tmp[2]; dp[3 * dst_stride] = tmp[3];
                    dp[4 * dst_stride] = tmp[4]; dp[5 * dst_stride] = tmp[5];
                    dp[6 * dst_stride] = tmp[6]; dp[7 * dst_stride] = tmp[7];
                } else {
                    dp[0 * dst_stride] += tmp[0]; dp[1 * dst_stride] += tmp[1];
                    dp[2 * dst_stride] += tmp[2]; dp[3 * dst_stride] += tmp[3];
                    dp[4 * dst_stride] += tmp[4]; dp[5 * dst_stride] += tmp[5];
                    dp[6 * dst_stride] += tmp[6]; dp[7 * dst_stride] += tmp[7];
                }
            }
        }
#endif
        if (overwrite) {
            for (; t < chunk; t++) {
                float xr = xf[2 * (qm + t) + 0];
                float xi = xf[2 * (qm + t) + 1];
                dst[(i + t) * dst_stride] = scale * (xr * xr + xi * xi);
            }
        } else {
            for (; t < chunk; t++) {
                float xr = xf[2 * (qm + t) + 0];
                float xi = xf[2 * (qm + t) + 1];
                dst[(i + t) * dst_stride] += scale * (xr * xr + xi * xi);
            }
        }
        i += chunk;
    }
}

/* Multiply interleaved in[0..len-1] in-place by W1[j] = exp(-2 pi i j / Nf) using register-stepped phasors
 * (zero heap allocation, zero W1 table memory traffic). */
static void mul_inplace_w1_single_reg(float *in, int64_t len, int64_t Nf) {
    const double slope = -1.0 / (double)Nf;
    double d1_cyc = slope; d1_cyc -= floor(d1_cyc);
    const double d1r = cos(VN_TWO_PI * d1_cyc), d1i = sin(VN_TWO_PI * d1_cyc);
#if VN_USE_AVX2
    enum { W1_BLK = 64 };
    double d8_cyc = 8.0 * slope; d8_cyc -= floor(d8_cyc);
    const __m256 vs8r = _mm256_set1_ps((float)cos(VN_TWO_PI * d8_cyc));
    const __m256 vs8i = _mm256_set1_ps((float)sin(VN_TWO_PI * d8_cyc));
    double o4_cyc = 4.0 * slope; o4_cyc -= floor(o4_cyc);
    const __m256 vo4r = _mm256_set1_ps((float)cos(VN_TWO_PI * o4_cyc));
    const __m256 vo4i = _mm256_set1_ps((float)sin(VN_TWO_PI * o4_cyc));
    double dblk_cyc = (double)W1_BLK * slope; dblk_cyc -= floor(dblk_cyc);
    const double dbr = cos(VN_TWO_PI * dblk_cyc), dbi = sin(VN_TWO_PI * dblk_cyc);

    float lr[8], li[8];
    {
        double cr = 1.0, ci = 0.0;
        for (int l = 0; l < 4; l++) {
            lr[2 * l] = (float)cr; lr[2 * l + 1] = (float)cr;
            li[2 * l] = (float)ci; li[2 * l + 1] = (float)ci;
            double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
        }
    }
    const __m256 vlr = _mm256_loadu_ps(lr), vli = _mm256_loadu_ps(li);
    double b0r = 1.0, b0i = 0.0;
    for (int64_t j0 = 0; j0 < len; j0 += W1_BLK) {
        int64_t j1 = (j0 + W1_BLK < len) ? (j0 + W1_BLK) : len;
        if ((j0 & 16383) == 0) {
            double c0 = slope * (double)j0; c0 -= floor(c0);
            b0r = cos(VN_TWO_PI * c0); b0i = sin(VN_TWO_PI * c0);
        }
        __m256 vb0r = _mm256_set1_ps((float)b0r), vb0i = _mm256_set1_ps((float)b0i);
        {
            double tr = b0r * dbr - b0i * dbi; b0i = b0r * dbi + b0i * dbr; b0r = tr;
        }
        __m256 wr0 = _mm256_fnmadd_ps(vb0i, vli, _mm256_mul_ps(vb0r, vlr));
        __m256 wi0 = _mm256_fmadd_ps(vb0i, vlr, _mm256_mul_ps(vb0r, vli));
        __m256 wr1 = _mm256_fnmadd_ps(wi0, vo4i, _mm256_mul_ps(wr0, vo4r));
        __m256 wi1 = _mm256_fmadd_ps(wi0, vo4r, _mm256_mul_ps(wr0, vo4i));

        int64_t j = j0;
        for (; j + 8 <= j1; j += 8) {
            __m256 v0 = _mm256_loadu_ps(in + 2 * j);
            __m256 v0s = _mm256_shuffle_ps(v0, v0, 0xB1);
            _mm256_storeu_ps(in + 2 * j, _mm256_fmaddsub_ps(v0, wr0, _mm256_mul_ps(v0s, wi0)));

            __m256 v1 = _mm256_loadu_ps(in + 2 * j + 8);
            __m256 v1s = _mm256_shuffle_ps(v1, v1, 0xB1);
            _mm256_storeu_ps(in + 2 * j + 8, _mm256_fmaddsub_ps(v1, wr1, _mm256_mul_ps(v1s, wi1)));

            __m256 nwr0 = _mm256_fnmadd_ps(wi0, vs8i, _mm256_mul_ps(wr0, vs8r));
            __m256 nwi0 = _mm256_fmadd_ps(wi0, vs8r, _mm256_mul_ps(wr0, vs8i));
            __m256 nwr1 = _mm256_fnmadd_ps(wi1, vs8i, _mm256_mul_ps(wr1, vs8r));
            __m256 nwi1 = _mm256_fmadd_ps(wi1, vs8r, _mm256_mul_ps(wr1, vs8i));
            wr0 = nwr0; wi0 = nwi0; wr1 = nwr1; wi1 = nwi1;
        }
        if (j < j1) {
            double ct = slope * (double)j; ct -= floor(ct);
            double cr = cos(VN_TWO_PI * ct), ci = sin(VN_TWO_PI * ct);
            for (; j < j1; j++) {
                float wr = (float)cr, wi = (float)ci;
                float xr = in[2 * j + 0], xi = in[2 * j + 1];
                in[2 * j + 0] = xr * wr - xi * wi;
                in[2 * j + 1] = xr * wi + xi * wr;
                double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
            }
        }
    }
#else
    double cr = 1.0, ci = 0.0;
    for (int64_t j = 0; j < len; j++) {
        if ((j & 1023) == 0) {
            double ct = slope * (double)j; ct -= floor(ct);
            cr = cos(VN_TWO_PI * ct); ci = sin(VN_TWO_PI * ct);
        }
        float wr = (float)cr, wi = (float)ci;
        float xr = in[2 * j + 0], xi = in[2 * j + 1];
        in[2 * j + 0] = xr * wr - xi * wi;
        in[2 * j + 1] = xr * wi + xi * wr;
        double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
    }
#endif
}

static void extract_power_contig_p2(const float *xf0, const float *xf1, int64_t M,
                                    int64_t k_start, int64_t row_len, float scale, float *dst, int overwrite) {
    int64_t r0 = k_start & 1;
    int64_t i_align = r0 ? 1 : 0;
    if (i_align > row_len) i_align = row_len;
    if (i_align == 1) {
        int64_t q = ((k_start - 1) / 2) % M;
        if (q < 0) q += M;
        float xr = xf1[2 * q + 0], xi = xf1[2 * q + 1];
        float v = scale * (xr * xr + xi * xi);
        if (overwrite) dst[0] = v; else dst[0] += v;
    }

    int64_t i = i_align;
    int64_t n_groups = (row_len - i) / 2;
    int64_t g = 0;
#if VN_USE_AVX2
    const __m256 vsc = _mm256_set1_ps(scale);
#endif
    while (g < n_groups) {
        int64_t q0 = ((k_start + i) / 2) % M;
        if (q0 < 0) q0 += M;
        int64_t chunk = n_groups - g;
        if (q0 + chunk > M) chunk = M - q0;
        int64_t t = 0;
#if VN_USE_AVX2
        if (overwrite) {
            const int do_nt_p2 = ((size_t)row_len * 4u >= (16u << 20)) &&
                                 ((((uintptr_t)(dst + i)) & 31u) == 0);
            if (do_nt_p2) {
                for (; t + 8 <= chunk; t += 8) {
                    __m256 a0 = _mm256_loadu_ps(xf0 + 2 * (q0 + t)), a1 = _mm256_loadu_ps(xf0 + 2 * (q0 + t) + 8);
                    __m256 alo = _mm256_permute2f128_ps(a0, a1, 0x20), ahi = _mm256_permute2f128_ps(a0, a1, 0x31);
                    __m256 ar = _mm256_shuffle_ps(alo, ahi, 0x88), ai = _mm256_shuffle_ps(alo, ahi, 0xDD);
                    __m256 v0 = _mm256_mul_ps(vsc, _mm256_fmadd_ps(ar, ar, _mm256_mul_ps(ai, ai)));

                    __m256 b0 = _mm256_loadu_ps(xf1 + 2 * (q0 + t)), b1 = _mm256_loadu_ps(xf1 + 2 * (q0 + t) + 8);
                    __m256 blo = _mm256_permute2f128_ps(b0, b1, 0x20), bhi = _mm256_permute2f128_ps(b0, b1, 0x31);
                    __m256 br = _mm256_shuffle_ps(blo, bhi, 0x88), bi = _mm256_shuffle_ps(blo, bhi, 0xDD);
                    __m256 v1 = _mm256_mul_ps(vsc, _mm256_fmadd_ps(br, br, _mm256_mul_ps(bi, bi)));

                    __m256 lo = _mm256_unpacklo_ps(v0, v1), hi = _mm256_unpackhi_ps(v0, v1);
                    _mm256_stream_ps(dst + i + 2 * t,     _mm256_permute2f128_ps(lo, hi, 0x20));
                    _mm256_stream_ps(dst + i + 2 * t + 8, _mm256_permute2f128_ps(lo, hi, 0x31));
                }
                _mm_sfence();
            } else {
                for (; t + 8 <= chunk; t += 8) {
                    __m256 a0 = _mm256_loadu_ps(xf0 + 2 * (q0 + t)), a1 = _mm256_loadu_ps(xf0 + 2 * (q0 + t) + 8);
                    __m256 alo = _mm256_permute2f128_ps(a0, a1, 0x20), ahi = _mm256_permute2f128_ps(a0, a1, 0x31);
                    __m256 ar = _mm256_shuffle_ps(alo, ahi, 0x88), ai = _mm256_shuffle_ps(alo, ahi, 0xDD);
                    __m256 v0 = _mm256_mul_ps(vsc, _mm256_fmadd_ps(ar, ar, _mm256_mul_ps(ai, ai)));

                    __m256 b0 = _mm256_loadu_ps(xf1 + 2 * (q0 + t)), b1 = _mm256_loadu_ps(xf1 + 2 * (q0 + t) + 8);
                    __m256 blo = _mm256_permute2f128_ps(b0, b1, 0x20), bhi = _mm256_permute2f128_ps(b0, b1, 0x31);
                    __m256 br = _mm256_shuffle_ps(blo, bhi, 0x88), bi = _mm256_shuffle_ps(blo, bhi, 0xDD);
                    __m256 v1 = _mm256_mul_ps(vsc, _mm256_fmadd_ps(br, br, _mm256_mul_ps(bi, bi)));

                    __m256 lo = _mm256_unpacklo_ps(v0, v1), hi = _mm256_unpackhi_ps(v0, v1);
                    _mm256_storeu_ps(dst + i + 2 * t,     _mm256_permute2f128_ps(lo, hi, 0x20));
                    _mm256_storeu_ps(dst + i + 2 * t + 8, _mm256_permute2f128_ps(lo, hi, 0x31));
                }
            }
        } else {
            for (; t + 8 <= chunk; t += 8) {
                __m256 a0 = _mm256_loadu_ps(xf0 + 2 * (q0 + t)), a1 = _mm256_loadu_ps(xf0 + 2 * (q0 + t) + 8);
                __m256 alo = _mm256_permute2f128_ps(a0, a1, 0x20), ahi = _mm256_permute2f128_ps(a0, a1, 0x31);
                __m256 ar = _mm256_shuffle_ps(alo, ahi, 0x88), ai = _mm256_shuffle_ps(alo, ahi, 0xDD);
                __m256 v0 = _mm256_mul_ps(vsc, _mm256_fmadd_ps(ar, ar, _mm256_mul_ps(ai, ai)));

                __m256 b0 = _mm256_loadu_ps(xf1 + 2 * (q0 + t)), b1 = _mm256_loadu_ps(xf1 + 2 * (q0 + t) + 8);
                __m256 blo = _mm256_permute2f128_ps(b0, b1, 0x20), bhi = _mm256_permute2f128_ps(b0, b1, 0x31);
                __m256 br = _mm256_shuffle_ps(blo, bhi, 0x88), bi = _mm256_shuffle_ps(blo, bhi, 0xDD);
                __m256 v1 = _mm256_mul_ps(vsc, _mm256_fmadd_ps(br, br, _mm256_mul_ps(bi, bi)));

                __m256 lo = _mm256_unpacklo_ps(v0, v1), hi = _mm256_unpackhi_ps(v0, v1);
                __m256 p0 = _mm256_permute2f128_ps(lo, hi, 0x20);
                __m256 p1 = _mm256_permute2f128_ps(lo, hi, 0x31);
                _mm256_storeu_ps(dst + i + 2 * t,     _mm256_add_ps(_mm256_loadu_ps(dst + i + 2 * t), p0));
                _mm256_storeu_ps(dst + i + 2 * t + 8, _mm256_add_ps(_mm256_loadu_ps(dst + i + 2 * t + 8), p1));
            }
        }
#endif
        if (overwrite) {
            for (; t < chunk; t++) {
                float r0v = xf0[2 * (q0 + t)], i0v = xf0[2 * (q0 + t) + 1];
                float r1v = xf1[2 * (q0 + t)], i1v = xf1[2 * (q0 + t) + 1];
                dst[i + 2 * t + 0] = scale * (r0v * r0v + i0v * i0v);
                dst[i + 2 * t + 1] = scale * (r1v * r1v + i1v * i1v);
            }
        } else {
            for (; t < chunk; t++) {
                float r0v = xf0[2 * (q0 + t)], i0v = xf0[2 * (q0 + t) + 1];
                float r1v = xf1[2 * (q0 + t)], i1v = xf1[2 * (q0 + t) + 1];
                dst[i + 2 * t + 0] += scale * (r0v * r0v + i0v * i0v);
                dst[i + 2 * t + 1] += scale * (r1v * r1v + i1v * i1v);
            }
        }
        i += chunk * 2;
        g += chunk;
    }

    if (i < row_len) {
        int64_t q = ((k_start + i) / 2) % M;
        if (q < 0) q += M;
        float xr = xf0[2 * q + 0], xi = xf0[2 * q + 1];
        float v = scale * (xr * xr + xi * xi);
        if (overwrite) dst[i] = v; else dst[i] += v;
    }
}

#if VN_USE_AVX2
static inline void fftseg_store_r4_16c(float *s0, float *s1, float *s2, float *s3, int64_t q,
                                       __m256 yr0, __m256 yi0, __m256 yr1, __m256 yi1) {
    __m256d alo0 = _mm256_castps_pd(_mm256_unpacklo_ps(yr0, yi0));
    __m256d ahi0 = _mm256_castps_pd(_mm256_unpackhi_ps(yr0, yi0));
    __m256d alo1 = _mm256_castps_pd(_mm256_unpacklo_ps(yr1, yi1));
    __m256d ahi1 = _mm256_castps_pd(_mm256_unpackhi_ps(yr1, yi1));
    _mm256_storeu_ps(s0 + 2 * q, _mm256_castpd_ps(_mm256_permute4x64_pd(_mm256_unpacklo_pd(alo0, alo1), 0xD8)));
    _mm256_storeu_ps(s1 + 2 * q, _mm256_castpd_ps(_mm256_permute4x64_pd(_mm256_unpackhi_pd(alo0, alo1), 0xD8)));
    _mm256_storeu_ps(s2 + 2 * q, _mm256_castpd_ps(_mm256_permute4x64_pd(_mm256_unpacklo_pd(ahi0, ahi1), 0xD8)));
    _mm256_storeu_ps(s3 + 2 * q, _mm256_castpd_ps(_mm256_permute4x64_pd(_mm256_unpackhi_pd(ahi0, ahi1), 0xD8)));
}

/* Fused subbin ramp directly into 4-way split Radix-4 sub-buffers (eliminates 4 MB out0 round-trip on 131K P2!). */
static void pack_ramp_r4_split_fast(const float *re, const float *im, int64_t len,
                                    int64_t Q, int64_t Q_ld, int64_t Nf, double u_shift, float *sub) {
    float *s0 = sub + 2 * (0 * Q_ld), *s1 = sub + 2 * (1 * Q_ld);
    float *s2 = sub + 2 * (2 * Q_ld), *s3 = sub + 2 * (3 * Q_ld);
    int64_t n = (len < 4 * Q) ? len : (4 * Q);
    if (u_shift == 0.0) {
        int64_t j = 0;
        for (; j + 16 <= n; j += 16) {
            fftseg_store_r4_16c(s0, s1, s2, s3, j >> 2,
                                _mm256_loadu_ps(re + j), _mm256_loadu_ps(im + j),
                                _mm256_loadu_ps(re + j + 8), _mm256_loadu_ps(im + j + 8));
        }
        for (; j < n; j++) {
            float *p = sub + 2 * ((j & 3) * Q_ld + (j >> 2));
            p[0] = re[j]; p[1] = im[j];
        }
    } else {
        const double slope = -u_shift / (double)Nf;
        double d1_cyc = slope - floor(slope);
        const double d1r = cos(VN_TWO_PI * d1_cyc), d1i = sin(VN_TWO_PI * d1_cyc);
        enum { BLK = 256 };
        double d8_cyc = 8.0 * slope; d8_cyc -= floor(d8_cyc);
        const __m256 vo8r = _mm256_set1_ps((float)cos(VN_TWO_PI * d8_cyc));
        const __m256 vo8i = _mm256_set1_ps((float)sin(VN_TWO_PI * d8_cyc));
        double d16_cyc = 16.0 * slope; d16_cyc -= floor(d16_cyc);
        const __m256 vs16r = _mm256_set1_ps((float)cos(VN_TWO_PI * d16_cyc));
        const __m256 vs16i = _mm256_set1_ps((float)sin(VN_TWO_PI * d16_cyc));
        double db_cyc = (double)BLK * slope; db_cyc -= floor(db_cyc);
        const double dbr = cos(VN_TWO_PI * db_cyc), dbi = sin(VN_TWO_PI * db_cyc);
        float lr[8], li[8];
        {
            double cr = 1.0, ci = 0.0;
            for (int l = 0; l < 8; l++) {
                lr[l] = (float)cr; li[l] = (float)ci;
                double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
            }
        }
        const __m256 vlr = _mm256_loadu_ps(lr), vli = _mm256_loadu_ps(li);
        double zr = 1.0, zi = 0.0;
        for (int64_t j0 = 0; j0 < n; j0 += BLK) {
            int64_t j1 = (j0 + BLK < n) ? (j0 + BLK) : n;
            if ((j0 & 4095) == 0) {
                double c0 = slope * (double)j0; c0 -= floor(c0);
                zr = cos(VN_TWO_PI * c0); zi = sin(VN_TWO_PI * c0);
            }
            __m256 b0r = _mm256_set1_ps((float)zr), b0i = _mm256_set1_ps((float)zi);
            { double tr = zr * dbr - zi * dbi; zi = zr * dbi + zi * dbr; zr = tr; }
            __m256 vzr0 = _mm256_fnmadd_ps(b0i, vli, _mm256_mul_ps(b0r, vlr));
            __m256 vzi0 = _mm256_fmadd_ps(b0i, vlr, _mm256_mul_ps(b0r, vli));
            __m256 vzr1 = _mm256_fnmadd_ps(vzi0, vo8i, _mm256_mul_ps(vzr0, vo8r));
            __m256 vzi1 = _mm256_fmadd_ps(vzi0, vo8r, _mm256_mul_ps(vzr0, vo8i));
            int64_t j = j0;
            for (; j + 16 <= j1; j += 16) {
                __m256 ar0 = _mm256_loadu_ps(re + j), ai0 = _mm256_loadu_ps(im + j);
                __m256 ar1 = _mm256_loadu_ps(re + j + 8), ai1 = _mm256_loadu_ps(im + j + 8);
                __m256 yr0 = _mm256_fnmadd_ps(ai0, vzi0, _mm256_mul_ps(ar0, vzr0));
                __m256 yi0 = _mm256_fmadd_ps(ai0, vzr0, _mm256_mul_ps(ar0, vzi0));
                __m256 yr1 = _mm256_fnmadd_ps(ai1, vzi1, _mm256_mul_ps(ar1, vzr1));
                __m256 yi1 = _mm256_fmadd_ps(ai1, vzr1, _mm256_mul_ps(ar1, vzi1));
                fftseg_store_r4_16c(s0, s1, s2, s3, j >> 2, yr0, yi0, yr1, yi1);
                __m256 nzr0 = _mm256_fnmadd_ps(vzi0, vs16i, _mm256_mul_ps(vzr0, vs16r));
                __m256 nzi0 = _mm256_fmadd_ps(vzi0, vs16r, _mm256_mul_ps(vzr0, vs16i));
                vzr0 = nzr0; vzi0 = nzi0;
                __m256 nzr1 = _mm256_fnmadd_ps(vzi1, vs16i, _mm256_mul_ps(vzr1, vs16r));
                __m256 nzi1 = _mm256_fmadd_ps(vzi1, vs16r, _mm256_mul_ps(vzr1, vs16i));
                vzr1 = nzr1; vzi1 = nzi1;
            }
            if (j < j1) {
                double ct = slope * (double)j; ct -= floor(ct);
                double tzr = cos(VN_TWO_PI * ct), tzi = sin(VN_TWO_PI * ct);
                for (; j < j1; j++) {
                    float cr = (float)tzr, ci = (float)tzi;
                    float ar = re[j], ai = im[j];
                    float *p = sub + 2 * ((j & 3) * Q_ld + (j >> 2));
                    p[0] = ar * cr - ai * ci; p[1] = ar * ci + ai * cr;
                    double tr = tzr * d1r - tzi * d1i; tzi = tzr * d1i + tzi * d1r; tzr = tr;
                }
            }
        }
    }
    for (int phase = 0; phase < 4; phase++) {
        int64_t plen = (n > phase) ? ((n - 1 - phase) / 4 + 1) : 0;
        if (plen < Q) {
            memset(sub + 2 * ((int64_t)phase * Q_ld + plen), 0, sizeof(float) * 2u * (size_t)(Q - plen));
        }
    }
}

static inline void fftseg_c4x4_regs(const float *src, int64_t src_ld,
                                    __m256 *c0, __m256 *c1, __m256 *c2, __m256 *c3) {
    __m256d r0 = _mm256_castps_pd(_mm256_loadu_ps(src + 2 * (0 * src_ld)));
    __m256d r1 = _mm256_castps_pd(_mm256_loadu_ps(src + 2 * (1 * src_ld)));
    __m256d r2 = _mm256_castps_pd(_mm256_loadu_ps(src + 2 * (2 * src_ld)));
    __m256d r3 = _mm256_castps_pd(_mm256_loadu_ps(src + 2 * (3 * src_ld)));
    __m256d t0 = _mm256_unpacklo_pd(r0, r1);
    __m256d t1 = _mm256_unpackhi_pd(r0, r1);
    __m256d t2 = _mm256_unpacklo_pd(r2, r3);
    __m256d t3 = _mm256_unpackhi_pd(r2, r3);
    *c0 = _mm256_castpd_ps(_mm256_permute2f128_pd(t0, t2, 0x20));
    *c1 = _mm256_castpd_ps(_mm256_permute2f128_pd(t1, t3, 0x20));
    *c2 = _mm256_castpd_ps(_mm256_permute2f128_pd(t0, t2, 0x31));
    *c3 = _mm256_castpd_ps(_mm256_permute2f128_pd(t1, t3, 0x31));
}

static inline void fftseg_r4_b4(const float *X0, const float *X1, const float *X2, const float *X3,
                                __m256 w1r, __m256 w1i, __m256 vsign_m,
                                __m256 *y0, __m256 *y1, __m256 *y2, __m256 *y3) {
    __m256 w2r = _mm256_fnmadd_ps(w1i, w1i, _mm256_mul_ps(w1r, w1r));
    __m256 w2i = _mm256_mul_ps(_mm256_add_ps(w1r, w1r), w1i);
    __m256 w3r = _mm256_fnmadd_ps(w1i, w2i, _mm256_mul_ps(w1r, w2r));
    __m256 w3i = _mm256_fmadd_ps(w1i, w2r, _mm256_mul_ps(w1r, w2i));
    __m256 a0 = _mm256_loadu_ps(X0), a1 = _mm256_loadu_ps(X1);
    __m256 a2 = _mm256_loadu_ps(X2), a3 = _mm256_loadu_ps(X3);
    __m256 t1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
    __m256 t2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
    __m256 t3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));
    __m256 s02 = _mm256_add_ps(a0, t2), d02 = _mm256_sub_ps(a0, t2);
    __m256 s13 = _mm256_add_ps(t1, t3), d13 = _mm256_sub_ps(t1, t3);
    __m256 md13 = _mm256_mul_ps(_mm256_shuffle_ps(d13, d13, 0xB1), vsign_m);
    *y0 = _mm256_add_ps(s02, s13);
    *y2 = _mm256_sub_ps(s02, s13);
    *y1 = _mm256_add_ps(d02, md13);
    *y3 = _mm256_sub_ps(d02, md13);
}

static inline void fftseg_r4_eval_one(const fftwf_complex *sub, int64_t Q, int64_t Q_ld, int64_t q_mod,
                                      float *re_out, float *im_out) {
    int64_t m = q_mod / Q;
    int64_t q = q_mod - m * Q;
    double ang = (-VN_TWO_PI * (double)q) / (double)(4 * Q);
    double w1r = cos(ang), w1i = sin(ang);
    double w2r = w1r * w1r - w1i * w1i, w2i = 2.0 * w1r * w1i;
    double w3r = w1r * w2r - w1i * w2i, w3i = w1r * w2i + w1i * w2r;
    const float *X0 = (const float *)(sub + 0 * Q_ld) + 2 * q;
    const float *X1 = (const float *)(sub + 1 * Q_ld) + 2 * q;
    const float *X2 = (const float *)(sub + 2 * Q_ld) + 2 * q;
    const float *X3 = (const float *)(sub + 3 * Q_ld) + 2 * q;
    float a0r = X0[0], a0i = X0[1], a1r = X1[0], a1i = X1[1];
    float a2r = X2[0], a2i = X2[1], a3r = X3[0], a3i = X3[1];
    float t1r = a1r * (float)w1r - a1i * (float)w1i, t1i = a1r * (float)w1i + a1i * (float)w1r;
    float t2r = a2r * (float)w2r - a2i * (float)w2i, t2i = a2r * (float)w2i + a2i * (float)w2r;
    float t3r = a3r * (float)w3r - a3i * (float)w3i, t3i = a3r * (float)w3i + a3i * (float)w3r;
    float s02r = a0r + t2r, s02i = a0i + t2i, d02r = a0r - t2r, d02i = a0i - t2i;
    float s13r = t1r + t3r, s13i = t1i + t3i, d13r = t1r - t3r, d13i = t1i - t3i;
    if (m == 0)      { *re_out = s02r + s13r; *im_out = s02i + s13i; }
    else if (m == 1) { *re_out = d02r + d13i; *im_out = d02i - d13r; }
    else if (m == 2) { *re_out = s02r - s13r; *im_out = s02i - s13i; }
    else             { *re_out = d02r - d13i; *im_out = d02i + d13r; }
}

/* Fused L1-tiled Radix-4 combine + P=2 power directly from sub[2][4*Q_ld] -> dst (eliminates out0/out1!). */
static void fft_seg_r4_combine_power_p2(const vn_fft_r4 *r4, const fftwf_complex *sub_all,
                                        int64_t k_start, int64_t row_len, float scale,
                                        float *dst, int overwrite) {
    const int64_t Q = r4->Q, Q_ld = r4->Q_ld, M = 4 * Q;
    const size_t sub_ld = (size_t)(4 * Q_ld);
    int64_t i_align = (k_start & 1) ? 1 : 0;
    if (i_align > row_len) i_align = row_len;

    if (i_align == 1) {
        int64_t k = k_start, r = k & 1;
        int64_t qm = ((k - r) / 2) % M; if (qm < 0) qm += M;
        float xr, xi;
        fftseg_r4_eval_one(sub_all + (size_t)r * sub_ld, Q, Q_ld, qm, &xr, &xi);
        float v = scale * (xr * xr + xi * xi);
        if (overwrite) dst[0] = v; else dst[0] += v;
    }

    int64_t n_groups = (row_len - i_align) / 2;
    int64_t i_tail = i_align + n_groups * 2;
    if (i_tail < row_len) {
        int64_t k = k_start + i_tail, r = k & 1;
        int64_t qm = ((k - r) / 2) % M; if (qm < 0) qm += M;
        float xr, xi;
        fftseg_r4_eval_one(sub_all + (size_t)r * sub_ld, Q, Q_ld, qm, &xr, &xi);
        float v = scale * (xr * xr + xi * xi);
        if (overwrite) dst[i_tail] = v; else dst[i_tail] += v;
    }
    if (n_groups <= 0) return;

    int64_t s1_lo = ((k_start + i_align) / 2) % M; if (s1_lo < 0) s1_lo += M;
    int64_t s1_hi = (s1_lo + n_groups <= M) ? (s1_lo + n_groups) : M;
    int64_t s2_hi = (s1_lo + n_groups > M) ? (s1_lo + n_groups - M) : 0;

    const double d1 = -VN_TWO_PI / (double)M;
    const double d4 = 4.0 * d1;
    const __m256 vs4r = _mm256_set1_ps((float)cos(d4)), vs4i = _mm256_set1_ps((float)sin(d4));
    const __m256 vsign_m = _mm256_setr_ps(1.0f, -1.0f, 1.0f, -1.0f, 1.0f, -1.0f, 1.0f, -1.0f);
    const double dblk = 64.0 * d1;
    const double dbr = cos(dblk), dbi = sin(dblk);
    float r4_lr[8], r4_li[8];
    for (int l = 0; l < 4; l++) {
        r4_lr[2 * l] = r4_lr[2 * l + 1] = (float)cos(d1 * (double)l);
        r4_li[2 * l] = r4_li[2 * l + 1] = (float)sin(d1 * (double)l);
    }
    const __m256 vr4lr = _mm256_loadu_ps(r4_lr), vr4li = _mm256_loadu_ps(r4_li);
    const __m256 vsc = _mm256_set1_ps(scale);

    float qbuf[4][2][2 * 64];
    double br = 1.0, bi = 0.0;

    for (int64_t q0 = 0; q0 < Q; q0 += 64) {
        if ((q0 & 4095) == 0) { br = cos(d1 * (double)q0); bi = sin(d1 * (double)q0); }
        double cbr = br, cbi = bi;
        { double tr = br * dbr - bi * dbi; bi = br * dbi + bi * dbr; br = tr; }

        int any_m = 0;
        for (int m = 0; m < 4; m++) {
            int64_t blo = (int64_t)m * Q + q0, bhi = blo + 64;
            if ((bhi > s1_lo && blo < s1_hi) || (blo < s2_hi)) { any_m = 1; break; }
        }
        if (!any_m) continue;

        __m256 vb0r = _mm256_set1_ps((float)cbr), vb0i = _mm256_set1_ps((float)cbi);
        __m256 w1r_i = _mm256_fnmadd_ps(vb0i, vr4li, _mm256_mul_ps(vb0r, vr4lr));
        __m256 w1i_i = _mm256_fmadd_ps(vb0i, vr4lr, _mm256_mul_ps(vb0r, vr4li));

        for (int r = 0; r < 2; r++) {
            const float *X0 = (const float *)(sub_all + (size_t)r * sub_ld + 0 * Q_ld) + 2 * q0;
            const float *X1 = (const float *)(sub_all + (size_t)r * sub_ld + 1 * Q_ld) + 2 * q0;
            const float *X2 = (const float *)(sub_all + (size_t)r * sub_ld + 2 * Q_ld) + 2 * q0;
            const float *X3 = (const float *)(sub_all + (size_t)r * sub_ld + 3 * Q_ld) + 2 * q0;
            __m256 w1r = w1r_i, w1i = w1i_i;
            for (int64_t t = 0; t < 64; t += 4) {
                __m256 y0, y1, y2, y3;
                fftseg_r4_b4(X0 + 2 * t, X1 + 2 * t, X2 + 2 * t, X3 + 2 * t, w1r, w1i, vsign_m, &y0, &y1, &y2, &y3);
                _mm256_storeu_ps(&qbuf[0][r][2 * t], y0); _mm256_storeu_ps(&qbuf[1][r][2 * t], y1);
                _mm256_storeu_ps(&qbuf[2][r][2 * t], y2); _mm256_storeu_ps(&qbuf[3][r][2 * t], y3);
                __m256 nwr = _mm256_fnmadd_ps(w1i, vs4i, _mm256_mul_ps(w1r, vs4r));
                __m256 nwi = _mm256_fmadd_ps(w1i, vs4r, _mm256_mul_ps(w1r, vs4i));
                w1r = nwr; w1i = nwi;
            }
        }

        for (int m = 0; m < 4; m++) {
            int64_t qbase = (int64_t)m * Q + q0;
            for (int seg = 0; seg < 2; seg++) {
                int64_t slo = (seg == 0) ? s1_lo : 0;
                int64_t shi = (seg == 0) ? s1_hi : s2_hi;
                if (shi <= slo) continue;
                int64_t lo = (qbase < slo) ? (slo - qbase) : 0;
                int64_t hi = (qbase + 64 > shi) ? (shi - qbase) : 64;
                if (lo >= hi) continue;

                int64_t g0 = (seg == 0) ? (qbase + lo - s1_lo) : ((M - s1_lo) + qbase + lo);
                float *dp0 = dst + i_align + g0 * 2;
                int64_t t = lo;
                for (; t + 8 <= hi; t += 8) {
                    __m256 a0 = _mm256_loadu_ps(&qbuf[m][0][2 * t]), a1 = _mm256_loadu_ps(&qbuf[m][0][2 * t + 8]);
                    __m256 alo = _mm256_permute2f128_ps(a0, a1, 0x20), ahi = _mm256_permute2f128_ps(a0, a1, 0x31);
                    __m256 ar = _mm256_shuffle_ps(alo, ahi, 0x88), ai = _mm256_shuffle_ps(alo, ahi, 0xDD);
                    __m256 v0 = _mm256_mul_ps(vsc, _mm256_fmadd_ps(ar, ar, _mm256_mul_ps(ai, ai)));

                    __m256 b0 = _mm256_loadu_ps(&qbuf[m][1][2 * t]), b1 = _mm256_loadu_ps(&qbuf[m][1][2 * t + 8]);
                    __m256 blo = _mm256_permute2f128_ps(b0, b1, 0x20), bhi = _mm256_permute2f128_ps(b0, b1, 0x31);
                    __m256 br_v = _mm256_shuffle_ps(blo, bhi, 0x88), bi_v = _mm256_shuffle_ps(blo, bhi, 0xDD);
                    __m256 v1 = _mm256_mul_ps(vsc, _mm256_fmadd_ps(br_v, br_v, _mm256_mul_ps(bi_v, bi_v)));

                    __m256 lo_v = _mm256_unpacklo_ps(v0, v1), hi_v = _mm256_unpackhi_ps(v0, v1);
                    __m256 p0 = _mm256_permute2f128_ps(lo_v, hi_v, 0x20);
                    __m256 p1 = _mm256_permute2f128_ps(lo_v, hi_v, 0x31);
                    float *dp = dp0 + 2 * (t - lo);
                    if (overwrite) {
                        _mm256_storeu_ps(dp, p0);
                        _mm256_storeu_ps(dp + 8, p1);
                    } else {
                        _mm256_storeu_ps(dp,     _mm256_add_ps(_mm256_loadu_ps(dp), p0));
                        _mm256_storeu_ps(dp + 8, _mm256_add_ps(_mm256_loadu_ps(dp + 8), p1));
                    }
                }
                for (; t < hi; t++) {
                    float r0v = qbuf[m][0][2 * t], i0v = qbuf[m][0][2 * t + 1];
                    float r1v = qbuf[m][1][2 * t], i1v = qbuf[m][1][2 * t + 1];
                    float v0 = scale * (r0v * r0v + i0v * i0v);
                    float v1 = scale * (r1v * r1v + i1v * i1v);
                    float *dp = dp0 + 2 * (t - lo);
                    if (overwrite) { dp[0] = v0; dp[1] = v1; }
                    else           { dp[0] += v0; dp[1] += v1; }
                }
            }
        }
    }
}

/* Fused 2-detector L1-tiled Radix-4 combine + P=2 power directly from sub_all[4][4*Q_ld] -> dst.
 * Shares w1/w2/w3 twiddles across both detectors and writes dst ONCE (zero RMW on d=1, speeds up b1e12!). */
static void fft_seg_r4_combine_power_p2_2det(const vn_fft_r4 *r4, const fftwf_complex *sub_all,
                                             int64_t k_start, int64_t row_len,
                                             float scale0, float scale1, float *dst) {
    const int64_t Q = r4->Q, Q_ld = r4->Q_ld, M = 4 * Q;
    const size_t sub_ld = (size_t)(4 * Q_ld);
    int64_t i_align = (k_start & 1) ? 1 : 0;
    if (i_align > row_len) i_align = row_len;

    if (i_align == 1) {
        int64_t k = k_start, r = k & 1;
        int64_t qm = ((k - r) / 2) % M; if (qm < 0) qm += M;
        float r0, i0, r1, i1;
        fftseg_r4_eval_one(sub_all + (size_t)r * sub_ld, Q, Q_ld, qm, &r0, &i0);
        fftseg_r4_eval_one(sub_all + (size_t)(2 + r) * sub_ld, Q, Q_ld, qm, &r1, &i1);
        dst[0] = scale0 * (r0 * r0 + i0 * i0) + scale1 * (r1 * r1 + i1 * i1);
    }

    int64_t n_groups = (row_len - i_align) / 2;
    int64_t i_tail = i_align + n_groups * 2;
    if (i_tail < row_len) {
        int64_t k = k_start + i_tail, r = k & 1;
        int64_t qm = ((k - r) / 2) % M; if (qm < 0) qm += M;
        float r0, i0, r1, i1;
        fftseg_r4_eval_one(sub_all + (size_t)r * sub_ld, Q, Q_ld, qm, &r0, &i0);
        fftseg_r4_eval_one(sub_all + (size_t)(2 + r) * sub_ld, Q, Q_ld, qm, &r1, &i1);
        dst[i_tail] = scale0 * (r0 * r0 + i0 * i0) + scale1 * (r1 * r1 + i1 * i1);
    }
    if (n_groups <= 0) return;

    int64_t s1_lo = ((k_start + i_align) / 2) % M; if (s1_lo < 0) s1_lo += M;
    int64_t s1_hi = (s1_lo + n_groups <= M) ? (s1_lo + n_groups) : M;
    int64_t s2_hi = (s1_lo + n_groups > M) ? (s1_lo + n_groups - M) : 0;

    const double d1 = -VN_TWO_PI / (double)M;
    const double d4 = 4.0 * d1;
    const __m256 vs4r = _mm256_set1_ps((float)cos(d4)), vs4i = _mm256_set1_ps((float)sin(d4));
    const __m256 vsign_m = _mm256_setr_ps(1.0f, -1.0f, 1.0f, -1.0f, 1.0f, -1.0f, 1.0f, -1.0f);
    const double dblk = 64.0 * d1;
    const double dbr = cos(dblk), dbi = sin(dblk);
    float r4_lr[8], r4_li[8];
    for (int l = 0; l < 4; l++) {
        r4_lr[2 * l] = r4_lr[2 * l + 1] = (float)cos(d1 * (double)l);
        r4_li[2 * l] = r4_li[2 * l + 1] = (float)sin(d1 * (double)l);
    }
    const __m256 vr4lr = _mm256_loadu_ps(r4_lr), vr4li = _mm256_loadu_ps(r4_li);
    const __m256 vsc0 = _mm256_set1_ps(scale0), vsc1 = _mm256_set1_ps(scale1);

    _Alignas(32) float q0buf[4][2][2 * 64];
    _Alignas(32) float q1buf[4][2][2 * 64];
    double br = 1.0, bi = 0.0;

    for (int64_t q0 = 0; q0 < Q; q0 += 64) {
        if ((q0 & 4095) == 0) { br = cos(d1 * (double)q0); bi = sin(d1 * (double)q0); }
        double cbr = br, cbi = bi;
        { double tr = br * dbr - bi * dbi; bi = br * dbi + bi * dbr; br = tr; }

        int any_m = 0;
        for (int m = 0; m < 4; m++) {
            int64_t blo = (int64_t)m * Q + q0, bhi = blo + 64;
            if ((bhi > s1_lo && blo < s1_hi) || (blo < s2_hi)) { any_m = 1; break; }
        }
        if (!any_m) continue;

        __m256 vb0r = _mm256_set1_ps((float)cbr), vb0i = _mm256_set1_ps((float)cbi);
        __m256 w1r_i = _mm256_fnmadd_ps(vb0i, vr4li, _mm256_mul_ps(vb0r, vr4lr));
        __m256 w1i_i = _mm256_fmadd_ps(vb0i, vr4lr, _mm256_mul_ps(vb0r, vr4li));

        for (int r = 0; r < 2; r++) {
            const float *A0 = (const float *)(sub_all + (size_t)r * sub_ld + 0 * Q_ld) + 2 * q0;
            const float *A1 = (const float *)(sub_all + (size_t)r * sub_ld + 1 * Q_ld) + 2 * q0;
            const float *A2 = (const float *)(sub_all + (size_t)r * sub_ld + 2 * Q_ld) + 2 * q0;
            const float *A3 = (const float *)(sub_all + (size_t)r * sub_ld + 3 * Q_ld) + 2 * q0;
            const float *B0 = (const float *)(sub_all + (size_t)(2 + r) * sub_ld + 0 * Q_ld) + 2 * q0;
            const float *B1 = (const float *)(sub_all + (size_t)(2 + r) * sub_ld + 1 * Q_ld) + 2 * q0;
            const float *B2 = (const float *)(sub_all + (size_t)(2 + r) * sub_ld + 2 * Q_ld) + 2 * q0;
            const float *B3 = (const float *)(sub_all + (size_t)(2 + r) * sub_ld + 3 * Q_ld) + 2 * q0;
            __m256 w1r = w1r_i, w1i = w1i_i;
            for (int64_t t = 0; t < 64; t += 4) {
                __m256 w2r = _mm256_fnmadd_ps(w1i, w1i, _mm256_mul_ps(w1r, w1r));
                __m256 w2i = _mm256_mul_ps(_mm256_add_ps(w1r, w1r), w1i);
                __m256 w3r = _mm256_fnmadd_ps(w1i, w2i, _mm256_mul_ps(w1r, w2r));
                __m256 w3i = _mm256_fmadd_ps(w1i, w2r, _mm256_mul_ps(w1r, w2i));
                {
                    __m256 a0 = _mm256_loadu_ps(A0 + 2 * t), a1 = _mm256_loadu_ps(A1 + 2 * t);
                    __m256 a2 = _mm256_loadu_ps(A2 + 2 * t), a3 = _mm256_loadu_ps(A3 + 2 * t);
                    __m256 t1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                    __m256 t2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
                    __m256 t3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));
                    __m256 s02 = _mm256_add_ps(a0, t2), d02 = _mm256_sub_ps(a0, t2);
                    __m256 s13 = _mm256_add_ps(t1, t3), d13 = _mm256_sub_ps(t1, t3);
                    __m256 md13 = _mm256_mul_ps(_mm256_shuffle_ps(d13, d13, 0xB1), vsign_m);
                    _mm256_store_ps(&q0buf[0][r][2 * t], _mm256_add_ps(s02, s13));
                    _mm256_store_ps(&q0buf[2][r][2 * t], _mm256_sub_ps(s02, s13));
                    _mm256_store_ps(&q0buf[1][r][2 * t], _mm256_add_ps(d02, md13));
                    _mm256_store_ps(&q0buf[3][r][2 * t], _mm256_sub_ps(d02, md13));
                }
                {
                    __m256 a0 = _mm256_loadu_ps(B0 + 2 * t), a1 = _mm256_loadu_ps(B1 + 2 * t);
                    __m256 a2 = _mm256_loadu_ps(B2 + 2 * t), a3 = _mm256_loadu_ps(B3 + 2 * t);
                    __m256 t1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                    __m256 t2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
                    __m256 t3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));
                    __m256 s02 = _mm256_add_ps(a0, t2), d02 = _mm256_sub_ps(a0, t2);
                    __m256 s13 = _mm256_add_ps(t1, t3), d13 = _mm256_sub_ps(t1, t3);
                    __m256 md13 = _mm256_mul_ps(_mm256_shuffle_ps(d13, d13, 0xB1), vsign_m);
                    _mm256_store_ps(&q1buf[0][r][2 * t], _mm256_add_ps(s02, s13));
                    _mm256_store_ps(&q1buf[2][r][2 * t], _mm256_sub_ps(s02, s13));
                    _mm256_store_ps(&q1buf[1][r][2 * t], _mm256_add_ps(d02, md13));
                    _mm256_store_ps(&q1buf[3][r][2 * t], _mm256_sub_ps(d02, md13));
                }
                __m256 nwr = _mm256_fnmadd_ps(w1i, vs4i, _mm256_mul_ps(w1r, vs4r));
                __m256 nwi = _mm256_fmadd_ps(w1i, vs4r, _mm256_mul_ps(w1r, vs4i));
                w1r = nwr; w1i = nwi;
            }
        }

        for (int m = 0; m < 4; m++) {
            int64_t qbase = (int64_t)m * Q + q0;
            for (int seg = 0; seg < 2; seg++) {
                int64_t slo = (seg == 0) ? s1_lo : 0;
                int64_t shi = (seg == 0) ? s1_hi : s2_hi;
                if (shi <= slo) continue;
                int64_t lo = (qbase < slo) ? (slo - qbase) : 0;
                int64_t hi = (qbase + 64 > shi) ? (shi - qbase) : 64;
                if (lo >= hi) continue;

                int64_t g0 = (seg == 0) ? (qbase + lo - s1_lo) : ((M - s1_lo) + qbase + lo);
                float *dp0 = dst + i_align + g0 * 2;
                int64_t t = lo;
                for (; t + 8 <= hi; t += 8) {
                    __m256 a00 = _mm256_loadu_ps(&q0buf[m][0][2 * t]), a01 = _mm256_loadu_ps(&q0buf[m][0][2 * t + 8]);
                    __m256 alo0 = _mm256_permute2f128_ps(a00, a01, 0x20), ahi0 = _mm256_permute2f128_ps(a00, a01, 0x31);
                    __m256 ar0 = _mm256_shuffle_ps(alo0, ahi0, 0x88), ai0 = _mm256_shuffle_ps(alo0, ahi0, 0xDD);
                    __m256 b00 = _mm256_loadu_ps(&q1buf[m][0][2 * t]), b01 = _mm256_loadu_ps(&q1buf[m][0][2 * t + 8]);
                    __m256 blo0 = _mm256_permute2f128_ps(b00, b01, 0x20), bhi0 = _mm256_permute2f128_ps(b00, b01, 0x31);
                    __m256 br0 = _mm256_shuffle_ps(blo0, bhi0, 0x88), bi0 = _mm256_shuffle_ps(blo0, bhi0, 0xDD);
                    __m256 v0 = _mm256_fmadd_ps(vsc0, _mm256_fmadd_ps(ar0, ar0, _mm256_mul_ps(ai0, ai0)),
                                _mm256_mul_ps(vsc1, _mm256_fmadd_ps(br0, br0, _mm256_mul_ps(bi0, bi0))));

                    __m256 a10 = _mm256_loadu_ps(&q0buf[m][1][2 * t]), a11 = _mm256_loadu_ps(&q0buf[m][1][2 * t + 8]);
                    __m256 alo1 = _mm256_permute2f128_ps(a10, a11, 0x20), ahi1 = _mm256_permute2f128_ps(a10, a11, 0x31);
                    __m256 ar1 = _mm256_shuffle_ps(alo1, ahi1, 0x88), ai1 = _mm256_shuffle_ps(alo1, ahi1, 0xDD);
                    __m256 b10 = _mm256_loadu_ps(&q1buf[m][1][2 * t]), b11 = _mm256_loadu_ps(&q1buf[m][1][2 * t + 8]);
                    __m256 blo1 = _mm256_permute2f128_ps(b10, b11, 0x20), bhi1 = _mm256_permute2f128_ps(b10, b11, 0x31);
                    __m256 br1 = _mm256_shuffle_ps(blo1, bhi1, 0x88), bi1 = _mm256_shuffle_ps(blo1, bhi1, 0xDD);
                    __m256 v1 = _mm256_fmadd_ps(vsc0, _mm256_fmadd_ps(ar1, ar1, _mm256_mul_ps(ai1, ai1)),
                                _mm256_mul_ps(vsc1, _mm256_fmadd_ps(br1, br1, _mm256_mul_ps(bi1, bi1))));

                    __m256 lo_v = _mm256_unpacklo_ps(v0, v1), hi_v = _mm256_unpackhi_ps(v0, v1);
                    float *dp = dp0 + 2 * (t - lo);
                    _mm256_storeu_ps(dp,     _mm256_permute2f128_ps(lo_v, hi_v, 0x20));
                    _mm256_storeu_ps(dp + 8, _mm256_permute2f128_ps(lo_v, hi_v, 0x31));
                }
                for (; t < hi; t++) {
                    float a0r = q0buf[m][0][2 * t], a0i = q0buf[m][0][2 * t + 1];
                    float b0r = q1buf[m][0][2 * t], b0i = q1buf[m][0][2 * t + 1];
                    float a1r = q0buf[m][1][2 * t], a1i = q0buf[m][1][2 * t + 1];
                    float b1r = q1buf[m][1][2 * t], b1i = q1buf[m][1][2 * t + 1];
                    float *dp = dp0 + 2 * (t - lo);
                    dp[0] = scale0 * (a0r * a0r + a0i * a0i) + scale1 * (b0r * b0r + b0i * b0i);
                    dp[1] = scale0 * (a1r * a1r + a1i * a1i) + scale1 * (b1r * b1r + b1i * b1i);
                }
            }
        }
    }
}

/* Fused 4-step Pass 2+3 + P=2 power directly from work[2][R*C_pad] -> dst (eliminates out0/out1 DRAM traffic!). */
static void fft_seg_f4_pass23_power_p2(const vn_fft_4step *f4, fftwf_complex *work_all,
                                       fftwf_complex *strip_all,
                                       int64_t k_start, int64_t row_len, float scale,
                                       float *dst, int overwrite) {
    const int64_t R = f4->R, C = f4->C, C_pad = f4->C_pad, M = R * C;
    const size_t work_ld = (size_t)(R * C_pad);
    const size_t st_ld = (size_t)(8 * C_pad);

    int64_t i_align = (k_start & 1) ? 1 : 0;
    if (i_align > row_len) i_align = row_len;
    int64_t n_groups = (row_len - i_align) / 2;
    int64_t i_tail = i_align + n_groups * 2;

    struct { int64_t i, r, k1, k2; } bnd[2];
    int n_bnd = 0;
    if (i_align == 1) {
        int64_t k = k_start, r = k & 1;
        int64_t qm = ((k - r) / 2) % M; if (qm < 0) qm += M;
        bnd[n_bnd].i = 0; bnd[n_bnd].r = r; bnd[n_bnd].k1 = qm % R; bnd[n_bnd].k2 = qm / R; n_bnd++;
    }
    if (i_tail < row_len) {
        int64_t k = k_start + i_tail, r = k & 1;
        int64_t qm = ((k - r) / 2) % M; if (qm < 0) qm += M;
        bnd[n_bnd].i = i_tail; bnd[n_bnd].r = r; bnd[n_bnd].k1 = qm % R; bnd[n_bnd].k2 = qm / R; n_bnd++;
    }

    int64_t s1_lo = (n_groups > 0) ? (((k_start + i_align) / 2) % M) : 0;
    if (s1_lo < 0) s1_lo += M;
    int64_t s1_hi = (n_groups > 0) ? ((s1_lo + n_groups <= M) ? (s1_lo + n_groups) : M) : 0;
    int64_t s2_hi = (n_groups > 0 && s1_lo + n_groups > M) ? (s1_lo + n_groups - M) : 0;
    const __m256 vsc = _mm256_set1_ps(scale);

    for (int64_t k1_0 = 0; k1_0 < R; k1_0 += 8) {
        int64_t nr = (k1_0 + 8 <= R) ? 8 : (R - k1_0);
        for (int r = 0; r < 2; r++) {
            fftwf_complex *wk = work_all + (size_t)r * work_ld;
            fftwf_complex *st = strip_all + (size_t)r * st_ld;
            for (int64_t b = 0; b < nr; b++) {
                fftwf_execute_dft(f4->plan_C, wk + (k1_0 + b) * C_pad, st + b * C_pad);
            }
        }
        for (int bi = 0; bi < n_bnd; bi++) {
            if (bnd[bi].k1 >= k1_0 && bnd[bi].k1 < k1_0 + nr) {
                int64_t b = bnd[bi].k1 - k1_0;
                const float *px = (const float *)(strip_all + (size_t)bnd[bi].r * st_ld + b * C_pad + bnd[bi].k2);
                float v = scale * (px[0] * px[0] + px[1] * px[1]);
                if (overwrite) dst[bnd[bi].i] = v; else dst[bnd[bi].i] += v;
            }
        }
        if (n_groups <= 0) continue;

        const float *s0 = (const float *)(strip_all + 0 * st_ld);
        const float *s1 = (const float *)(strip_all + 1 * st_ld);

        for (int64_t k2_0 = 0; k2_0 < C; k2_0 += 4) {
            int64_t blo = k2_0 * R + k1_0;
            int64_t bhi = (k2_0 + 3) * R + k1_0 + nr;
            if (!((bhi > s1_lo && blo < s1_hi) || (blo < s2_hi))) continue;

            for (int64_t rb = 0; rb < nr; rb += 4) {
                __m256 a0[4], a1[4];
                fftseg_c4x4_regs(s0 + 2 * (rb * C_pad + k2_0), C_pad, &a0[0], &a0[1], &a0[2], &a0[3]);
                fftseg_c4x4_regs(s1 + 2 * (rb * C_pad + k2_0), C_pad, &a1[0], &a1[1], &a1[2], &a1[3]);

                for (int dk = 0; dk < 4; dk++) {
                    int64_t q = (k2_0 + dk) * R + k1_0 + rb;
                    int in_s1 = (q >= s1_lo && q + 4 <= s1_hi);
                    int in_s2 = (!in_s1 && q + 4 <= s2_hi);
                    if (in_s1 || in_s2) {
                        int64_t g_idx = in_s1 ? (q - s1_lo) : ((M - s1_lo) + q);
                        __m256 alo = _mm256_permute2f128_ps(a0[dk], a1[dk], 0x20);
                        __m256 ahi = _mm256_permute2f128_ps(a0[dk], a1[dk], 0x31);
                        __m256 ar = _mm256_shuffle_ps(alo, ahi, 0x88), ai = _mm256_shuffle_ps(alo, ahi, 0xDD);
                        __m256 v = _mm256_mul_ps(vsc, _mm256_fmadd_ps(ar, ar, _mm256_mul_ps(ai, ai)));
                        __m128 v0_128 = _mm256_castps256_ps128(v);
                        __m128 v1_128 = _mm256_extractf128_ps(v, 1);
                        __m128 p0 = _mm_unpacklo_ps(v0_128, v1_128);
                        __m128 p1 = _mm_unpackhi_ps(v0_128, v1_128);
                        float *dp = dst + i_align + 2 * g_idx;
                        if (overwrite) {
                            _mm_storeu_ps(dp, p0);
                            _mm_storeu_ps(dp + 4, p1);
                        } else {
                            _mm_storeu_ps(dp,     _mm_add_ps(_mm_loadu_ps(dp), p0));
                            _mm_storeu_ps(dp + 4, _mm_add_ps(_mm_loadu_ps(dp + 4), p1));
                        }
                    } else if ((q + 4 > s1_lo && q < s1_hi) || (q < s2_hi)) {
                        float ta0[8], ta1[8];
                        _mm256_storeu_ps(ta0, a0[dk]); _mm256_storeu_ps(ta1, a1[dk]);
                        for (int l = 0; l < 4; l++) {
                            int64_t ql = q + l;
                            int64_t g_idx = -1;
                            if (ql >= s1_lo && ql < s1_hi) g_idx = ql - s1_lo;
                            else if (ql < s2_hi) g_idx = (M - s1_lo) + ql;
                            if (g_idx < 0) continue;
                            float *dp = dst + i_align + 2 * g_idx;
                            float v0 = scale * (ta0[2 * l] * ta0[2 * l] + ta0[2 * l + 1] * ta0[2 * l + 1]);
                            float v1 = scale * (ta1[2 * l] * ta1[2 * l] + ta1[2 * l + 1] * ta1[2 * l + 1]);
                            if (overwrite) { dp[0] = v0; dp[1] = v1; }
                            else           { dp[0] += v0; dp[1] += v1; }
                        }
                    }
                }
            }
        }
    }
}

/* Fused 2-detector 4-step Pass 2+3 + P=2 power: BLK_K1=16 writes 128B (2 full cache lines) per k2
 * with NT stores for large outputs (eliminates out0/out1, dst RMW, and split-line RFO!). */
static void fft_seg_f4_pass23_power_p2_2det(const vn_fft_4step *f4, fftwf_complex *work_all,
                                            fftwf_complex *strip_all,
                                            int64_t k_start, int64_t row_len,
                                            float scale0, float scale1, float *dst) {
    enum { BLK_K1 = 16 };
    const int64_t R = f4->R, C = f4->C, C_pad = f4->C_pad, M = R * C;
    const size_t work_ld = (size_t)(R * C_pad);
    const size_t st_ld = (size_t)(BLK_K1 * C_pad);

    int64_t i_align = (k_start & 1) ? 1 : 0;
    if (i_align > row_len) i_align = row_len;
    int64_t n_groups = (row_len - i_align) / 2;
    int64_t i_tail = i_align + n_groups * 2;

    struct { int64_t i, r, k1, k2; } bnd[2];
    int n_bnd = 0;
    if (i_align == 1) {
        int64_t k = k_start, r = k & 1;
        int64_t qm = ((k - r) / 2) % M; if (qm < 0) qm += M;
        bnd[n_bnd].i = 0; bnd[n_bnd].r = r; bnd[n_bnd].k1 = qm % R; bnd[n_bnd].k2 = qm / R; n_bnd++;
    }
    if (i_tail < row_len) {
        int64_t k = k_start + i_tail, r = k & 1;
        int64_t qm = ((k - r) / 2) % M; if (qm < 0) qm += M;
        bnd[n_bnd].i = i_tail; bnd[n_bnd].r = r; bnd[n_bnd].k1 = qm % R; bnd[n_bnd].k2 = qm / R; n_bnd++;
    }

    int64_t s1_lo = (n_groups > 0) ? (((k_start + i_align) / 2) % M) : 0;
    if (s1_lo < 0) s1_lo += M;
    int64_t s1_hi = (n_groups > 0) ? ((s1_lo + n_groups <= M) ? (s1_lo + n_groups) : M) : 0;
    int64_t s2_hi = (n_groups > 0 && s1_lo + n_groups > M) ? (s1_lo + n_groups - M) : 0;
    const __m256 vsc0 = _mm256_set1_ps(scale0), vsc1 = _mm256_set1_ps(scale1);
    const int want_nt = ((size_t)row_len * sizeof(float) >= (8u << 20));
    int any_nt = 0;
    _Alignas(32) float out128[4][32];

    for (int64_t k1_0 = 0; k1_0 < R; k1_0 += BLK_K1) {
        for (int s = 0; s < 4; s++) {
            fftwf_complex *wk = work_all + (size_t)s * work_ld;
            fftwf_complex *st = strip_all + (size_t)s * st_ld;
            for (int b = 0; b < BLK_K1; b++) {
                fftwf_execute_dft(f4->plan_C, wk + (k1_0 + b) * C_pad, st + b * C_pad);
            }
        }
        for (int bi = 0; bi < n_bnd; bi++) {
            if (bnd[bi].k1 >= k1_0 && bnd[bi].k1 < k1_0 + BLK_K1) {
                int64_t b = bnd[bi].k1 - k1_0;
                const float *p0 = (const float *)(strip_all + (size_t)bnd[bi].r * st_ld + b * C_pad + bnd[bi].k2);
                const float *p1 = (const float *)(strip_all + (size_t)(2 + bnd[bi].r) * st_ld + b * C_pad + bnd[bi].k2);
                dst[bnd[bi].i] = scale0 * (p0[0] * p0[0] + p0[1] * p0[1]) +
                                 scale1 * (p1[0] * p1[0] + p1[1] * p1[1]);
            }
        }
        if (n_groups <= 0) continue;

        const float *s0 = (const float *)(strip_all + 0 * st_ld);
        const float *s1 = (const float *)(strip_all + 1 * st_ld);
        const float *s2 = (const float *)(strip_all + 2 * st_ld);
        const float *s3 = (const float *)(strip_all + 3 * st_ld);

        for (int64_t k2_0 = 0; k2_0 < C; k2_0 += 4) {
            int64_t blo = k2_0 * R + k1_0;
            int64_t bhi = (k2_0 + 3) * R + k1_0 + BLK_K1;
            if (!((bhi > s1_lo && blo < s1_hi) || (blo < s2_hi))) continue;

            for (int rb_i = 0; rb_i < 4; rb_i++) {
                int64_t rb = (int64_t)rb_i * 4;
                __m256 a0[4], a1[4], b0[4], b1[4];
                fftseg_c4x4_regs(s0 + 2 * (rb * C_pad + k2_0), C_pad, &a0[0], &a0[1], &a0[2], &a0[3]);
                fftseg_c4x4_regs(s1 + 2 * (rb * C_pad + k2_0), C_pad, &a1[0], &a1[1], &a1[2], &a1[3]);
                fftseg_c4x4_regs(s2 + 2 * (rb * C_pad + k2_0), C_pad, &b0[0], &b0[1], &b0[2], &b0[3]);
                fftseg_c4x4_regs(s3 + 2 * (rb * C_pad + k2_0), C_pad, &b1[0], &b1[1], &b1[2], &b1[3]);
                for (int dk = 0; dk < 4; dk++) {
                    __m256 alo = _mm256_permute2f128_ps(a0[dk], a1[dk], 0x20);
                    __m256 ahi = _mm256_permute2f128_ps(a0[dk], a1[dk], 0x31);
                    __m256 ar = _mm256_shuffle_ps(alo, ahi, 0x88), ai = _mm256_shuffle_ps(alo, ahi, 0xDD);
                    __m256 blo_v = _mm256_permute2f128_ps(b0[dk], b1[dk], 0x20);
                    __m256 bhi_v = _mm256_permute2f128_ps(b0[dk], b1[dk], 0x31);
                    __m256 br = _mm256_shuffle_ps(blo_v, bhi_v, 0x88), bi_v = _mm256_shuffle_ps(blo_v, bhi_v, 0xDD);
                    __m256 v = _mm256_fmadd_ps(vsc0, _mm256_fmadd_ps(ar, ar, _mm256_mul_ps(ai, ai)),
                               _mm256_mul_ps(vsc1, _mm256_fmadd_ps(br, br, _mm256_mul_ps(bi_v, bi_v))));
                    __m128 v0_128 = _mm256_castps256_ps128(v);
                    __m128 v1_128 = _mm256_extractf128_ps(v, 1);
                    _mm_store_ps(&out128[dk][8 * rb_i + 0], _mm_unpacklo_ps(v0_128, v1_128));
                    _mm_store_ps(&out128[dk][8 * rb_i + 4], _mm_unpackhi_ps(v0_128, v1_128));
                }
            }

            for (int dk = 0; dk < 4; dk++) {
                int64_t q = (k2_0 + dk) * R + k1_0;
                int in_s1 = (q >= s1_lo && q + BLK_K1 <= s1_hi);
                int in_s2 = (!in_s1 && q + BLK_K1 <= s2_hi);
                if (in_s1 || in_s2) {
                    int64_t g_idx = in_s1 ? (q - s1_lo) : ((M - s1_lo) + q);
                    float *dp = dst + i_align + 2 * g_idx;
                    __m256 v0 = _mm256_load_ps(&out128[dk][0]);
                    __m256 v1 = _mm256_load_ps(&out128[dk][8]);
                    __m256 v2 = _mm256_load_ps(&out128[dk][16]);
                    __m256 v3 = _mm256_load_ps(&out128[dk][24]);
                    uintptr_t rem = ((uintptr_t)dp) & 31u;
                    if (want_nt && rem == 0u) {
                        any_nt = 1;
                        _mm256_stream_ps(dp +  0, v0);
                        _mm256_stream_ps(dp +  8, v1);
                        _mm256_stream_ps(dp + 16, v2);
                        _mm256_stream_ps(dp + 24, v3);
                    } else if (want_nt && rem == 16u) {
                        any_nt = 1;
                        _mm_stream_ps(dp +  0, _mm256_castps256_ps128(v0));
                        _mm256_stream_ps(dp +  4, _mm256_permute2f128_ps(v0, v1, 0x21));
                        _mm256_stream_ps(dp + 12, _mm256_permute2f128_ps(v1, v2, 0x21));
                        _mm256_stream_ps(dp + 20, _mm256_permute2f128_ps(v2, v3, 0x21));
                        _mm_stream_ps(dp + 28, _mm256_extractf128_ps(v3, 1));
                    } else {
                        _mm256_storeu_ps(dp +  0, v0);
                        _mm256_storeu_ps(dp +  8, v1);
                        _mm256_storeu_ps(dp + 16, v2);
                        _mm256_storeu_ps(dp + 24, v3);
                    }
                } else if ((q + BLK_K1 > s1_lo && q < s1_hi) || (q < s2_hi)) {
                    for (int l = 0; l < BLK_K1; l++) {
                        int64_t ql = q + l;
                        int64_t g_idx = -1;
                        if (ql >= s1_lo && ql < s1_hi) g_idx = ql - s1_lo;
                        else if (ql < s2_hi) g_idx = (M - s1_lo) + ql;
                        if (g_idx < 0) continue;
                        float *dp = dst + i_align + 2 * g_idx;
                        dp[0] = out128[dk][2 * l + 0];
                        dp[1] = out128[dk][2 * l + 1];
                    }
                }
            }
        }
    }
    if (any_nt) _mm_sfence();
}
#endif

static vn_status fft_seg_fast(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                              vn_segspectra *out, vn_counters *cnt) {
    const int phase64 = spec->phase64;
    const int is_complex = (spec->emit == VN_EMIT_COMPLEX);
    const size_t elem_floats = is_complex ? 4u : 1u;
    const int32_t n_seg = g->n_seg;
    const int32_t n_col = g->n_col;
    const int32_t n_det = bs->n_det;
    const int64_t Nf = g->Nf;
    const int64_t P = (int64_t)g->out_P;
    const int64_t row_len = (int64_t)g->n_bins + 2 * (int64_t)g->pad_bins;

    const int use_pruned = (P >= 2 && (Nf % P) == 0 && (Nf / P) >= 16 && vn_fft_class(Nf / P) >= 0);
    const int64_t fft_len = use_pruned ? (Nf / P) : Nf;

    int64_t max_len = 1;
    for (int32_t s = 0; s < n_seg; s++) {
        int64_t len = g->j1[s] - g->j0[s];
        if (len > max_len) max_len = len;
    }

    vn_fft_4step f4 = {0};
    vn_status st = VN_OK;
    /* For P=2 power where zero-transpose fused Radix-4 applies (81920..163840), r4 beats 2-transpose 4-step
     * (1.47x on e1700_smooth) while keeping 65536 bit-identical to main's 4-step path. Respect VERNIER_FFT_4STEP_MIN. */
    const int prefer_r4 = (use_pruned && !is_complex && P == 2 && row_len <= 2 * fft_len &&
                           max_len <= fft_len && fft_len > 65536 && fft_len < 196608 &&
                           (fft_len & 255) == 0 && vn_fft_class(fft_len / 4) >= 0 &&
                           !getenv("VERNIER_FFT_4STEP_MIN"));
    if (prefer_r4) {
        st = vn_fft_4step_init_min(fft_len, FFTW_FORWARD, 196608, &f4);
    } else {
        st = vn_fft_4step_init(fft_len, FFTW_FORWARD, &f4);
    }
    if (st != VN_OK) return st;

    vn_fft_r4 r4 = {0};
    if (!f4.enabled &&
#if !VN_USE_AVX2
        !phase64 &&
#endif
        max_len <= fft_len &&
        (!use_pruned || (P <= 16 && row_len >= P))) {
        const int64_t r4_min = (use_pruned && !is_complex && P == 2 && row_len <= P * fft_len) ? 16384 : 65536;
        st = vn_fft_r4_init_min(fft_len, FFTW_FORWARD, r4_min, &r4);
        if (st != VN_OK) return st;
    }

    int max_thr = 1;
#ifdef _OPENMP
    max_thr = omp_get_max_threads();
    if (max_thr < 1) max_thr = 1;
#endif
    const int n_thr = (n_seg < max_thr) ? ((n_seg > 0) ? n_seg : 1) : max_thr;
    /* OOP W1-step for M <= 65536 (1D), r4.enabled (16384..163840), and f4.enabled (M >= 196608).
     * Note: fft_seg has no chirp (fd=fdd=0); u_fft + r <= P <= 16 cycles << VN_FP32_PHASE_MAX_CYCLES,
     * and complex output midpoint phase uses exact fp64 block stepping when phase64 != 0. */
    const int can_w1_step = (use_pruned && (f4.enabled || r4.enabled || fft_len <= 65536) &&
#if !VN_USE_AVX2
                             !phase64 &&
#endif
                             P <= 16 && row_len >= P && max_len <= fft_len);
    const int use_inplace = (!can_w1_step && !f4.enabled && !r4.enabled && fft_len >= 131072);
    const int share_in_out = (use_inplace || (f4.enabled && !can_w1_step));

    fftwf_plan plan = NULL;
    if (!f4.enabled && !r4.enabled) {
        if (can_w1_step) {
            st = vn_fft_plan_get_preserve(fft_len, FFTW_FORWARD, &plan);
        } else if (use_inplace) {
            st = vn_fft_plan_get_inplace(fft_len, FFTW_FORWARD, &plan);
        } else {
            st = vn_fft_plan_get(fft_len, FFTW_FORWARD, &plan);
        }
        if (st != VN_OK) return st;
    }

    const int64_t out0_ld = fft_len + 40; /* +320B = 5 cache lines: eliminates L1/L2 set aliasing */
    const size_t r4_sub_n = r4.enabled ? (size_t)(4 * r4.Q_ld) : 0u;
    const size_t contig_est_bytes =
        sizeof(fftwf_complex) * ((r4.enabled ? r4_sub_n : (size_t)fft_len) + (size_t)(2 * out0_ld)) +
        (r4.enabled ? sizeof(fftwf_complex) * r4_sub_n : vn_fft_4step_ws_bytes(&f4));
    const int can_contig_p2 = (can_w1_step && !is_complex && P == 2 &&
                               ((f4.enabled || r4.enabled)
                                    ? ((size_t)n_thr * contig_est_bytes <= (512u << 20))
                                    : ((P * fft_len) <= 262144)));
#if VN_USE_AVX2
    const int use_r4_fused = (can_contig_p2 && r4.enabled && row_len <= 2 * fft_len);
    const int use_r4_2det = (use_r4_fused && n_det == 2);
    const int use_f4_fused = (can_contig_p2 && f4.enabled && row_len <= 2 * fft_len);
    const int use_f4_2det = (use_f4_fused && n_det == 2 &&
                             ((size_t)n_thr * (size_t)(4 * f4.R * f4.C_pad) * sizeof(fftwf_complex) <= (384u << 20)));
#else
    const int use_r4_fused = 0;
    const int use_r4_2det = 0;
    const int use_f4_fused = 0;
    const int use_f4_2det = 0;
#endif
    const size_t f4_work_ld = f4.enabled ? (size_t)(f4.R * f4.C_pad) : 0u;
    const size_t f4_strip_p1 = f4.enabled ? (size_t)(64 * (f4.R_pad > f4.C_pad ? f4.R_pad : f4.C_pad)) : 0u;
    const size_t f4_strip_p2 = f4.enabled ? (size_t)((use_f4_2det ? 64 : 16) * f4.C_pad) : 0u;
    const size_t f4_strip_n = use_f4_fused ? (f4_strip_p1 > f4_strip_p2 ? f4_strip_p1 : f4_strip_p2) : 0u;
    const size_t in_n = r4.enabled ? r4_sub_n : (size_t)fft_len;
    const size_t out0_n = use_r4_2det ? (4u * r4_sub_n)
                          : use_r4_fused ? (2u * r4_sub_n)
                          : use_f4_2det ? (4u * f4_work_ld)
                          : use_f4_fused ? (2u * f4_work_ld)
                          : can_contig_p2 ? (size_t)(2 * out0_ld)
                                          : (size_t)fft_len;
    const size_t b_in = ((sizeof(fftwf_complex) * in_n + 63u) & ~63u);
    const size_t b_out0 = share_in_out ? 0u : ((sizeof(fftwf_complex) * out0_n + 63u) & ~63u);
    const int need_det1 = (is_complex && n_det == 2);
    const size_t b_out1 = (!need_det1 || share_in_out) ? 0u : ((sizeof(fftwf_complex) * (size_t)fft_len + 63u) & ~63u);
    const size_t b_r4sub = (r4.enabled && !use_r4_fused) ? ((sizeof(fftwf_complex) * r4_sub_n + 63u) & ~63u) : 0u;
    const size_t b_f4ws = use_f4_fused ? ((sizeof(fftwf_complex) * f4_strip_n + 63u) & ~63u)
                                       : vn_fft_4step_ws_bytes(&f4);
    const size_t slab_bytes = b_in + b_out0 + (need_det1 ? b_in : 0u) + b_out1 + b_r4sub + b_f4ws;

    uint64_t total_ffts = 0;
    int oom = 0;

    #pragma omp parallel if(n_thr > 1) num_threads(n_thr) reduction(+:total_ffts) reduction(|:oom)
    {
        vn_prec_thread_init();
        vn_spec_scratch sc = {0};
        fftwf_complex *in0 = NULL, *out0 = NULL, *in1 = NULL, *out1 = NULL, *r4_sub_out = NULL, *f4_strip = NULL;
        vn_fft_4step_ws ws4 = {0};
        if (!vn_spec_scratch_begin(&sc, slab_bytes)) {
            oom = 1;
        } else {
            in0 = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * in_n);
            out0 = share_in_out ? in0 : (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * out0_n);
            if (need_det1) {
                in1 = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * in_n);
                out1 = share_in_out ? in1 : (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)fft_len);
            }
            if (r4.enabled && !use_r4_fused) {
                r4_sub_out = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * r4_sub_n);
                if (!r4_sub_out) oom = 1;
            }
            if (use_f4_fused) {
                f4_strip = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * f4_strip_n);
                if (!f4_strip) oom = 1;
            } else if (f4.enabled && !vn_fft_4step_ws_bind(&f4, &sc, &ws4)) {
                oom = 1;
            }
            if (!in0 || !out0 || (need_det1 && (!in1 || !out1))) oom = 1;
        }

        #pragma omp for schedule(dynamic, 1)
        for (int32_t s = 0; s < n_seg; s++) {
            if (oom) continue;
            int64_t a = g->j0[s], b = g->j1[s];
            int64_t len = b - a;
            float *dst0 = out->data + ((size_t)s * (size_t)n_col) * (size_t)g->stride * elem_floats;
            int64_t k_start = out->k0[s] - (int64_t)g->pad_bins;

            if (is_complex) {
                int64_t nv0 = vn_bs_count_valid(bs, 0, a, len);
                int64_t nv1 = (n_det == 2) ? vn_bs_count_valid(bs, 1, a, len) : 0;
                int any_det = (nv0 > 0 || nv1 > 0);
                out->abc[s * 3 + 0] = (double)nv0;
                out->abc[s * 3 + 1] = (n_det == 2) ? (double)nv1 : (nv0 > 0 ? 1.0 : 0.0);
                out->abc[s * 3 + 2] = 0.0;
                out->seg_active[s] = (uint8_t)(any_det ? 1 : 0);

                if (!any_det) {
                    memset(dst0, 0, sizeof(float) * (size_t)g->stride * 4u);
                } else {
                    const float *re0 = vn_bs_re(bs, 0, 0) + a;
                    const float *im0 = vn_bs_im(bs, 0, 0) + a;
                    const float *re1 = (n_det == 2) ? (vn_bs_re(bs, 1, 0) + a) : NULL;
                    const float *im1 = (n_det == 2) ? (vn_bs_im(bs, 1, 0) + a) : NULL;
                    double t_start = (bs->t0_gps + (double)a * bs->dt) - bs->ref_time_gps;
                    double u0 = t_start - out->t_mid[s];

                    if (use_pruned) {
                        int64_t r0 = k_start % P;
                        if (r0 < 0) r0 += P;
                        for (int64_t r = 0; r < P; r++) {
                            int64_t i0 = (r >= r0) ? (r - r0) : (r - r0 + P);
                            if (i0 >= row_len) continue;
                            int64_t n_r = (row_len - 1 - i0) / P + 1;
                            int64_t k_first = k_start + i0;
                            int64_t q_start = (k_first - r) / P;

                            const float *p0 = NULL, *p1 = NULL;
                            if (nv0 > 0) {
                                if (r4.enabled) {
                                    if (r > 0) {
                                        vn_fft_r4_step_w1((float *)in0, len, r4.Q, r4.Q_ld, Nf);
                                    } else {
                                        pack_ramp_single(re0, im0, len, fft_len, Nf, g->u_fft[s], phase64, (float *)out0);
                                        vn_fft_r4_split((const float *)out0, len, r4.Q, r4.Q_ld, (float *)in0);
                                    }
                                    vn_fft_r4_exec_sub(&r4, in0, r4_sub_out, out0);
                                } else if (f4.enabled && can_w1_step) {
                                    if (r == 0) {
                                        pack_ramp_single(re0, im0, len, fft_len, Nf, g->u_fft[s], phase64, (float *)in0);
                                    }
                                    vn_fft_4step_exec_oop_w1(&f4, in0, out0, &ws4, r, P, q_start, n_r, (fft_len >= 1048576));
                                } else {
                                    if (can_w1_step && (r & 7) != 0) {
                                        mul_inplace_w1_single_reg((float *)in0, len, Nf);
                                    } else {
                                        pack_ramp_single(re0, im0, len, fft_len, Nf, g->u_fft[s] + (double)r, phase64, (float *)in0);
                                    }
                                    if (f4.enabled) vn_fft_4step_exec_oop_w1(&f4, in0, out0, &ws4, 0, 1, q_start, n_r, (fft_len >= 1048576));
                                    else fftwf_execute_dft(plan, in0, out0);
                                }
                                p0 = (const float *)out0;
                            }
                            if (nv1 > 0) {
                                if (r4.enabled) {
                                    if (r > 0) {
                                        vn_fft_r4_step_w1((float *)in1, len, r4.Q, r4.Q_ld, Nf);
                                    } else {
                                        pack_ramp_single(re1, im1, len, fft_len, Nf, g->u_fft[s], phase64, (float *)out1);
                                        vn_fft_r4_split((const float *)out1, len, r4.Q, r4.Q_ld, (float *)in1);
                                    }
                                    vn_fft_r4_exec_sub(&r4, in1, r4_sub_out, out1);
                                } else if (f4.enabled && can_w1_step) {
                                    if (r == 0) {
                                        pack_ramp_single(re1, im1, len, fft_len, Nf, g->u_fft[s], phase64, (float *)in1);
                                    }
                                    vn_fft_4step_exec_oop_w1(&f4, in1, out1, &ws4, r, P, q_start, n_r, (fft_len >= 1048576));
                                } else {
                                    if (can_w1_step && (r & 7) != 0) {
                                        mul_inplace_w1_single_reg((float *)in1, len, Nf);
                                    } else {
                                        pack_ramp_single(re1, im1, len, fft_len, Nf, g->u_fft[s] + (double)r, phase64, (float *)in1);
                                    }
                                    if (f4.enabled) vn_fft_4step_exec_oop_w1(&f4, in1, out1, &ws4, 0, 1, q_start, n_r, (fft_len >= 1048576));
                                    else fftwf_execute_dft(plan, in1, out1);
                                }
                                p1 = (const float *)out1;
                            }
                            fft_seg_extract_complex_strided(p0, p1, fft_len, q_start, k_first, P, n_r,
                                                            g->df_out, u0, g->u_fft[s], phase64, dst0 + 4 * i0);
                        }
                    } else {
                        const float *p0 = NULL, *p1 = NULL;
                        if (nv0 > 0) {
                            if (r4.enabled) {
                                pack_ramp_single(re0, im0, len, Nf, Nf, g->u_fft[s], 0, (float *)out0);
                                vn_fft_r4_split((const float *)out0, len, r4.Q, r4.Q_ld, (float *)in0);
                                vn_fft_r4_exec_sub(&r4, in0, r4_sub_out, out0);
                            } else {
                                pack_ramp_single(re0, im0, len, Nf, Nf, g->u_fft[s], phase64, (float *)in0);
                                if (f4.enabled) vn_fft_4step_exec(&f4, in0, &ws4);
                                else fftwf_execute_dft(plan, in0, out0);
                            }
                            p0 = (const float *)out0;
                        }
                        if (nv1 > 0) {
                            if (r4.enabled) {
                                pack_ramp_single(re1, im1, len, Nf, Nf, g->u_fft[s], 0, (float *)out1);
                                vn_fft_r4_split((const float *)out1, len, r4.Q, r4.Q_ld, (float *)in1);
                                vn_fft_r4_exec_sub(&r4, in1, r4_sub_out, out1);
                            } else {
                                pack_ramp_single(re1, im1, len, Nf, Nf, g->u_fft[s], phase64, (float *)in1);
                                if (f4.enabled) vn_fft_4step_exec(&f4, in1, &ws4);
                                else fftwf_execute_dft(plan, in1, out1);
                            }
                            p1 = (const float *)out1;
                        }
                        fft_seg_extract_complex_strided(p0, p1, Nf, k_start, k_start, 1, row_len,
                                                        g->df_out, u0, g->u_fft[s], phase64, dst0);
                    }
                    if (nv0 > 0) total_ffts += 1;
                    if (nv1 > 0) total_ffts += 1;
                    if (g->stride > row_len) {
                        memset(dst0 + (size_t)row_len * 4u, 0, sizeof(float) * (size_t)(g->stride - row_len) * 4u);
                    }
                }
            } else {
                int any_det = 0;
                const int64_t pw_need = vn_x_min_valid_samples(spec, g->n_seg_samp);
#if VN_USE_AVX2
                if (use_r4_2det) {
                    int64_t nv0 = vn_bs_count_valid(bs, 0, a, len);
                    int64_t nv1 = vn_bs_count_valid(bs, 1, a, len);
                    if (nv0 >= pw_need && nv1 >= pw_need && vn_x_term_kept(spec, s, 0, n_det) &&
                        vn_x_term_kept(spec, s, 1, n_det) && vn_x_term_weight(spec, s, 0, n_det) == 1.0f &&
                        vn_x_term_weight(spec, s, 1, n_det) == 1.0f) {
                        any_det = 1;
                        pack_ramp_r4_split_fast(vn_bs_re(bs, 0, 0) + a, vn_bs_im(bs, 0, 0) + a,
                                                len, r4.Q, r4.Q_ld, Nf, g->u_fft[s], (float *)in0);
                        vn_fft_r4_exec_p2_sub_only(&r4, in0, out0, out0 + r4_sub_n, len, Nf);
                        pack_ramp_r4_split_fast(vn_bs_re(bs, 1, 0) + a, vn_bs_im(bs, 1, 0) + a,
                                                len, r4.Q, r4.Q_ld, Nf, g->u_fft[s], (float *)in0);
                        vn_fft_r4_exec_p2_sub_only(&r4, in0, out0 + 2u * r4_sub_n, out0 + 3u * r4_sub_n, len, Nf);
                        fft_seg_r4_combine_power_p2_2det(&r4, out0, k_start, row_len,
                                                         (float)(2.0 / (double)nv0), (float)(2.0 / (double)nv1), dst0);
                        total_ffts += 2;
                        goto fft_seg_power_done;
                    }
                }
                if (use_f4_2det) {
                    int64_t nv0 = vn_bs_count_valid(bs, 0, a, len);
                    int64_t nv1 = vn_bs_count_valid(bs, 1, a, len);
                    if (nv0 >= pw_need && nv1 >= pw_need && vn_x_term_kept(spec, s, 0, n_det) &&
                        vn_x_term_kept(spec, s, 1, n_det) && vn_x_term_weight(spec, s, 0, n_det) == 1.0f &&
                        vn_x_term_weight(spec, s, 1, n_det) == 1.0f) {
                        any_det = 1;
                        const int do_nt_w = (fft_len >= 1048576);
                        if (f4.R <= 4096 && (!phase64 || g->u_fft[s] == 0.0)) {
                            vn_fft_4step_pass1_w1_multi_split(&f4, vn_bs_re(bs, 0, 0) + a, vn_bs_im(bs, 0, 0) + a,
                                                              len, 0.0, 0.0, 0.0, g->u_fft[s], out0, f4_work_ld, f4_strip, 2, do_nt_w);
                            vn_fft_4step_pass1_w1_multi_split(&f4, vn_bs_re(bs, 1, 0) + a, vn_bs_im(bs, 1, 0) + a,
                                                              len, 0.0, 0.0, 0.0, g->u_fft[s], out0 + 2u * f4_work_ld, f4_work_ld, f4_strip, 2, do_nt_w);
                        } else {
                            pack_ramp_single(vn_bs_re(bs, 0, 0) + a, vn_bs_im(bs, 0, 0) + a,
                                             len, fft_len, Nf, g->u_fft[s], phase64, (float *)in0);
                            vn_fft_4step_pass1_w1_multi(&f4, in0, out0, f4_work_ld, f4_strip, 2, do_nt_w);
                            pack_ramp_single(vn_bs_re(bs, 1, 0) + a, vn_bs_im(bs, 1, 0) + a,
                                             len, fft_len, Nf, g->u_fft[s], phase64, (float *)in0);
                            vn_fft_4step_pass1_w1_multi(&f4, in0, out0 + 2u * f4_work_ld, f4_work_ld, f4_strip, 2, do_nt_w);
                        }
                        fft_seg_f4_pass23_power_p2_2det(&f4, out0, f4_strip, k_start, row_len,
                                                        (float)(2.0 / (double)nv0), (float)(2.0 / (double)nv1), dst0);
                        total_ffts += 2;
                        goto fft_seg_power_done;
                    }
                }
#endif
                for (int32_t d = 0; d < n_det; d++) {
                    int64_t n_valid = vn_bs_count_valid(bs, d, a, len);
                    if (n_valid < pw_need) continue;   /* min_valid_frac mask (1 = any valid sample) */
                    if (!vn_x_term_kept(spec, s, d, n_det)) continue;   /* term keep mask */
                    int overwrite = !any_det;
                    any_det = 1;

                    const float *re = vn_bs_re(bs, d, 0) + a;
                    const float *im = vn_bs_im(bs, d, 0) + a;
                    float scale = (float)(2.0 / (double)n_valid);
                    {   /* per-term weight (1 = off: unchanged) */
                        const float wt = vn_x_term_weight(spec, s, d, n_det);
                        if (wt != 1.0f) scale *= wt;
                    }

                    if (can_contig_p2) {
                        if (use_r4_fused) {
#if VN_USE_AVX2
                            pack_ramp_r4_split_fast(re, im, len, r4.Q, r4.Q_ld, Nf, g->u_fft[s], (float *)in0);
                            vn_fft_r4_exec_p2_sub_only(&r4, in0, out0, out0 + r4_sub_n, len, Nf);
                            fft_seg_r4_combine_power_p2(&r4, out0, k_start, row_len, scale, dst0, overwrite);
#endif
                        } else if (use_f4_fused) {
#if VN_USE_AVX2
                            const int do_nt_w = (fft_len >= 2097152);
                            if (f4.R <= 4096 && (!phase64 || g->u_fft[s] == 0.0)) {
                                vn_fft_4step_pass1_w1_multi_split(&f4, re, im, len, 0.0, 0.0, 0.0, g->u_fft[s],
                                                                  out0, f4_work_ld, f4_strip, 2, do_nt_w);
                            } else {
                                pack_ramp_single(re, im, len, fft_len, Nf, g->u_fft[s], phase64, (float *)in0);
                                vn_fft_4step_pass1_w1_multi(&f4, in0, out0, f4_work_ld, f4_strip, 2, do_nt_w);
                            }
                            fft_seg_f4_pass23_power_p2(&f4, out0, f4_strip, k_start, row_len, scale, dst0, overwrite);
#endif
                        } else if (r4.enabled) {
                            pack_ramp_single(re, im, len, fft_len, Nf, g->u_fft[s], 0, (float *)out0);
                            vn_fft_r4_split((const float *)out0, len, r4.Q, r4.Q_ld, (float *)in0);
                            vn_fft_r4_exec_sub(&r4, in0, r4_sub_out, out0);
                            vn_fft_r4_step_exec_sub(&r4, in0, r4_sub_out, out0 + out0_ld, len, Nf);
                            extract_power_contig_p2((const float *)out0, (const float *)(out0 + out0_ld),
                                                    fft_len, k_start, row_len, scale, dst0, overwrite);
                        } else if (f4.enabled) {
                            int64_t r0_k = k_start & 1;
                            int64_t q_min = (k_start - r0_k) / 2;
                            int64_t k_last = k_start + row_len - 1;
                            int64_t rl_k = k_last & 1;
                            int64_t q_cnt = ((k_last - rl_k) / 2) - q_min + 1;
                            const int f4_nt = (fft_len >= 1048576);
                            pack_ramp_single(re, im, len, fft_len, Nf, g->u_fft[s], 0, (float *)in0);
                            vn_fft_4step_exec_oop_w1(&f4, in0, out0, &ws4, 0, 2, q_min, q_cnt, f4_nt);
                            vn_fft_4step_exec_oop_w1(&f4, in0, out0 + out0_ld, &ws4, 1, 2, q_min, q_cnt, f4_nt);
                            extract_power_contig_p2((const float *)out0, (const float *)(out0 + out0_ld),
                                                    fft_len, k_start, row_len, scale, dst0, overwrite);
                        } else {
                            pack_ramp_single(re, im, len, fft_len, Nf, g->u_fft[s], 0, (float *)in0);
                            fftwf_execute_dft(plan, in0, out0);
                            mul_inplace_w1_single_reg((float *)in0, len, Nf);
                            fftwf_execute_dft(plan, in0, out0 + out0_ld);
                            extract_power_contig_p2((const float *)out0, (const float *)(out0 + out0_ld),
                                                    fft_len, k_start, row_len, scale, dst0, overwrite);
                        }
                    } else if (use_pruned) {
                        int64_t r0 = k_start % P;
                        if (r0 < 0) r0 += P;
                        for (int64_t r = 0; r < P; r++) {
                            int64_t i0 = (r >= r0) ? (r - r0) : (r - r0 + P);
                            if (i0 >= row_len) continue;
                            int64_t n_r = (row_len - 1 - i0) / P + 1;
                            int64_t k_first = k_start + i0;
                            int64_t q_start = (k_first - r) / P;

                            if (r4.enabled) {
                                if (r > 0) {
                                    vn_fft_r4_step_w1((float *)in0, len, r4.Q, r4.Q_ld, Nf);
                                } else {
                                    pack_ramp_single(re, im, len, fft_len, Nf, g->u_fft[s], phase64, (float *)out0);
                                    vn_fft_r4_split((const float *)out0, len, r4.Q, r4.Q_ld, (float *)in0);
                                }
                                vn_fft_r4_exec_sub(&r4, in0, r4_sub_out, out0);
                            } else if (f4.enabled && can_w1_step) {
                                if (r == 0) {
                                    pack_ramp_single(re, im, len, fft_len, Nf, g->u_fft[s], phase64, (float *)in0);
                                }
                                vn_fft_4step_exec_oop_w1(&f4, in0, out0, &ws4, r, P, q_start, n_r, (fft_len >= 1048576));
                            } else {
                                if (can_w1_step && (r & 7) != 0) {
                                    mul_inplace_w1_single_reg((float *)in0, len, Nf);
                                } else {
                                    pack_ramp_single(re, im, len, fft_len, Nf, g->u_fft[s] + (double)r, phase64, (float *)in0);
                                }
                                if (f4.enabled) vn_fft_4step_exec_oop_w1(&f4, in0, out0, &ws4, 0, 1, q_start, n_r, (fft_len >= 1048576));
                                else fftwf_execute_dft(plan, in0, out0);
                            }
                            extract_power_strided((const float *)out0, fft_len, q_start, n_r,
                                                  scale, dst0 + i0, P, overwrite);
                        }
                    } else {
                        if (r4.enabled) {
                            pack_ramp_single(re, im, len, Nf, Nf, g->u_fft[s], 0, (float *)out0);
                            vn_fft_r4_split((const float *)out0, len, r4.Q, r4.Q_ld, (float *)in0);
                            vn_fft_r4_exec_sub(&r4, in0, r4_sub_out, out0);
                        } else {
                            pack_ramp_single(re, im, len, Nf, Nf, g->u_fft[s], phase64, (float *)in0);
                            if (f4.enabled) vn_fft_4step_exec(&f4, in0, &ws4);
                            else fftwf_execute_dft(plan, in0, out0);
                        }
                        extract_power_strided((const float *)out0, Nf, k_start, row_len,
                                              scale, dst0, 1, overwrite);
                    }
                    total_ffts += 1;
                }
#if VN_USE_AVX2
fft_seg_power_done:
#endif
                out->seg_active[s] = (uint8_t)(any_det ? 1 : 0);
                if (!any_det) {
                    memset(dst0, 0, sizeof(float) * (size_t)g->stride);
                } else if (g->stride > row_len) {
                    memset(dst0 + row_len, 0, sizeof(float) * (size_t)(g->stride - row_len));
                }
            }
            for (int32_t c = 1; c < n_col; c++) {
                float *dstc = out->data + ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride * elem_floats;
                memcpy(dstc, dst0, sizeof(float) * (size_t)g->stride * elem_floats);
            }
        }

        vn_spec_scratch_end(&sc);
    }

    if (oom) return VN_ENOMEM;
    if (total_ffts > 0) {
        st = vn_count_fft(cnt, Nf, total_ffts);
        if (st != VN_OK) return st;
    }
    return VN_OK;
}

#endif /* VN_HAVE_FFTW */

vn_status vn_spec_run_fft_seg(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                              vn_segspectra *out, vn_counters *cnt) {
#ifndef VN_HAVE_FFTW
    (void)spec; (void)bs; (void)g; (void)out; (void)cnt;
    return VN_EBACKEND;
#else
    if (spec->impl == 1) {
        return fft_seg_ref(spec, bs, g, out, cnt);
    }
    if (spec->impl == 0) {
        const char *env = getenv("VERNIER_SPECTRA_FFTSEG_IMPL");
        if (env && strcmp(env, "ref") == 0) {
            return fft_seg_ref(spec, bs, g, out, cnt);
        }
        return fft_seg_fast(spec, bs, g, out, cnt);
    }
    return VN_EINVAL;
#endif
}
