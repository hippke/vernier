/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * dib_h4.c -- VN_SPEC_DIB (DIB_DET 2-tap interbin) and VN_SPEC_H4 (N1 Lemma FI 4-tap half-bin).
 * Exact gap-aware variance normalization: E_bin = sum valid_j, E_half = sum valid_j |W_half(j)|^2.
 *
 * impl == 0 (default, EXACT): closed-form exact Dirichlet half-bin energy when gap-free, lazy prefix-sum
 *   gap window when gaps exist, popcount valid count, direct first-det store, tail zeroing.
 * impl == 1 ("ref", or VERNIER_SPECTRA_DIBH4_IMPL=ref): original reference implementation.
 */
#include <math.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#include "spectra_internal.h"

/* Copy circular slice [k_lo - left_halo, k_lo + nk + right_halo) of fftout into split arrays xr, xi. */
static void extract_split_circular(const float *xf, int64_t Nf, int64_t k_start, int64_t total_len,
                                   float *xr, float *xi) {
    int64_t i = 0;
    while (i < total_len) {
        int64_t km = (k_start + i) % Nf;
        if (km < 0) km += Nf;
        int64_t chunk = total_len - i;
        if (km + chunk > Nf) chunk = Nf - km;
        int64_t t = 0;
#if VN_USE_AVX2
        for (; t + 8 <= chunk; t += 8) {
            __m256 a = _mm256_loadu_ps(xf + 2 * (km + t));
            __m256 b = _mm256_loadu_ps(xf + 2 * (km + t) + 8);
            __m256 lo = _mm256_permute2f128_ps(a, b, 0x20);
            __m256 hi = _mm256_permute2f128_ps(a, b, 0x31);
            _mm256_storeu_ps(xr + i + t, _mm256_shuffle_ps(lo, hi, 0x88));
            _mm256_storeu_ps(xi + i + t, _mm256_shuffle_ps(lo, hi, 0xDD));
        }
#endif
        for (; t < chunk; t++) {
            xr[i + t] = xf[2 * (km + t) + 0];
            xi[i + t] = xf[2 * (km + t) + 1];
        }
        i += chunk;
    }
}

/* Exact closed-form sum_{j=0}^{len-1} cos(2 pi k j / Nf) in O(1). */
static inline double dib_dirichlet_cos_sum(int64_t len, int64_t k, int64_t Nf) {
    if (len <= 0) return 0.0;
    int64_t km = k % Nf;
    if (km < 0) km += Nf;
    if (km == 0) return (double)len;
    int64_t rem = len % Nf;
    if (rem == 0) return 0.0;
    double half_th = VN_PI * (double)km / (double)Nf;
    return (sin((double)rem * half_th) / sin(half_th)) * cos((double)(rem - 1) * half_th);
}

#ifdef VN_HAVE_FFTW

static vn_status run_dib_or_h4_ref(const vn_bandseries *bs, const vn_spec_geom *g,
                                   vn_segspectra *out, vn_counters *cnt, int is_h4, int phase64) {
    fftwf_plan plan = NULL;
    vn_status st = vn_fft_plan_get(g->Nf, FFTW_FORWARD, &plan);
    if (st != VN_OK) return st;

    const int32_t n_seg = g->n_seg;
    const int32_t n_col = g->n_col;
    const int32_t n_det = bs->n_det;
    const int64_t Nf = g->Nf;
    const int64_t row_len = (int64_t)g->n_bins + 2 * (int64_t)g->pad_bins;
    const int64_t n_pairs = (row_len + 1) / 2;
    const int64_t halo_l = is_h4 ? 1 : 0;
    const int64_t halo_r = is_h4 ? 2 : 1;
    const int64_t buf_len = n_pairs + halo_l + halo_r + 8;

    double *wh2 = (double *)malloc(sizeof(double) * (size_t)Nf);
    if (!wh2) return VN_ENOMEM;
    for (int64_t j = 0; j < Nf; j++) {
        if (is_h4) {
            double s1 = sin(VN_PI * (double)j / (double)Nf);
            double s3 = sin(3.0 * VN_PI * (double)j / (double)Nf);
            double v = s3 + 3.0 * s1;
            wh2[j] = 0.2 * v * v;
        } else {
            double s1 = sin(VN_PI * (double)j / (double)Nf);
            wh2[j] = 2.0 * s1 * s1;
        }
    }

    uint64_t total_ffts = 0;
    uint64_t total_taps = 0;
    int oom = 0;

    #pragma omp parallel reduction(+:total_ffts, total_taps) reduction(|:oom)
    {
        vn_prec_thread_init();
        fftwf_complex *in = fftwf_alloc_complex((size_t)Nf);
        fftwf_complex *fftout = fftwf_alloc_complex((size_t)Nf);
        float *xr = (float *)malloc(sizeof(float) * (size_t)buf_len);
        float *xi = (float *)malloc(sizeof(float) * (size_t)buf_len);
        if (!in || !fftout || !xr || !xi) oom = 1;

        #pragma omp for schedule(dynamic, 1)
        for (int32_t s = 0; s < n_seg; s++) {
            if (oom) continue;
            int64_t a = g->j0[s], b = g->j1[s];
            int64_t len = b - a;
            float *dst0 = out->data + ((size_t)s * (size_t)n_col) * (size_t)g->stride;
            memset(dst0, 0, sizeof(float) * (size_t)g->stride);

            int64_t carry = (g->u_fft[s] >= 0.5) ? 1 : 0;
            int64_t k_fft_0 = (out->k0[s] - carry) / 2;
            int64_t pad_even = (int64_t)g->pad_bins / 2;
            int64_t pad_odd = (int64_t)g->pad_bins & 1;
            int64_t k_fft_lo = k_fft_0 - pad_even - pad_odd;
            int64_t n_p = (row_len + pad_odd + 1) / 2;

            int any_det = 0;
            for (int32_t d = 0; d < n_det; d++) {
                double e_bin = 0.0, e_half = 0.0;
                if (bs->valid) {
                    for (int64_t j = 0; j < len; j++) {
                        if (vn_bs_is_valid(bs, d, a + j)) {
                            e_bin += 1.0;
                            e_half += wh2[j % Nf];
                        }
                    }
                } else {
                    e_bin = (double)len;
                    for (int64_t j = 0; j < len; j++) e_half += wh2[j % Nf];
                }
                if (e_bin <= 0.0) continue;
                any_det = 1;

                const float *re = vn_bs_re(bs, d, 0) + a;
                const float *im = vn_bs_im(bs, d, 0) + a;
                vn_apply_subbin_ramp(re, im, len, Nf, g->u_fft[s], phase64, (float *)in);
                fftwf_execute_dft(plan, in, fftout);
                total_ffts += 1;

                extract_split_circular((const float *)fftout, Nf, k_fft_lo - halo_l,
                                       n_p + halo_l + halo_r, xr, xi);

                const float gb = (float)(2.0 / e_bin);
                const float gh = (e_half > 1e-12)
                                     ? (float)(is_h4 ? (2.0 / (20.0 * e_half)) : (2.0 / (2.0 * e_half)))
                                     : 0.0f;

                if (pad_odd == 0) {
                    int64_t k = 0;
                    const float *pr = xr + halo_l;
                    const float *pi = xi + halo_l;
#if VN_USE_AVX2
                    __m256 vgb = _mm256_set1_ps(gb);
                    __m256 vgh = _mm256_set1_ps(gh);
                    if (is_h4) {
                        __m256 v3 = _mm256_set1_ps(3.0f);
                        for (; k + 8 <= n_p && 2 * (k + 8) <= row_len; k += 8) {
                            __m256 rm1 = _mm256_loadu_ps(pr + k - 1);
                            __m256 r0  = _mm256_loadu_ps(pr + k);
                            __m256 r1  = _mm256_loadu_ps(pr + k + 1);
                            __m256 r2  = _mm256_loadu_ps(pr + k + 2);
                            __m256 im1 = _mm256_loadu_ps(pi + k - 1);
                            __m256 i0  = _mm256_loadu_ps(pi + k);
                            __m256 i1  = _mm256_loadu_ps(pi + k + 1);
                            __m256 i2  = _mm256_loadu_ps(pi + k + 2);
                            __m256 pe = _mm256_mul_ps(vgb, _mm256_fmadd_ps(r0, r0, _mm256_mul_ps(i0, i0)));
                            __m256 ur = _mm256_sub_ps(_mm256_fmadd_ps(v3, _mm256_sub_ps(r0, r1), rm1), r2);
                            __m256 ui = _mm256_sub_ps(_mm256_fmadd_ps(v3, _mm256_sub_ps(i0, i1), im1), i2);
                            __m256 po = _mm256_mul_ps(vgh, _mm256_fmadd_ps(ur, ur, _mm256_mul_ps(ui, ui)));
                            __m256 u0 = _mm256_unpacklo_ps(pe, po);
                            __m256 u1 = _mm256_unpackhi_ps(pe, po);
                            __m256 lo = _mm256_permute2f128_ps(u0, u1, 0x20);
                            __m256 hi = _mm256_permute2f128_ps(u0, u1, 0x31);
                            _mm256_storeu_ps(dst0 + 2 * k,     _mm256_add_ps(_mm256_loadu_ps(dst0 + 2 * k), lo));
                            _mm256_storeu_ps(dst0 + 2 * k + 8, _mm256_add_ps(_mm256_loadu_ps(dst0 + 2 * k + 8), hi));
                        }
                    } else {
                        for (; k + 8 <= n_p && 2 * (k + 8) <= row_len; k += 8) {
                            __m256 r0 = _mm256_loadu_ps(pr + k);
                            __m256 r1 = _mm256_loadu_ps(pr + k + 1);
                            __m256 i0 = _mm256_loadu_ps(pi + k);
                            __m256 i1 = _mm256_loadu_ps(pi + k + 1);
                            __m256 pe = _mm256_mul_ps(vgb, _mm256_fmadd_ps(r0, r0, _mm256_mul_ps(i0, i0)));
                            __m256 ur = _mm256_sub_ps(r0, r1);
                            __m256 ui = _mm256_sub_ps(i0, i1);
                            __m256 po = _mm256_mul_ps(vgh, _mm256_fmadd_ps(ur, ur, _mm256_mul_ps(ui, ui)));
                            __m256 u0 = _mm256_unpacklo_ps(pe, po);
                            __m256 u1 = _mm256_unpackhi_ps(pe, po);
                            __m256 lo = _mm256_permute2f128_ps(u0, u1, 0x20);
                            __m256 hi = _mm256_permute2f128_ps(u0, u1, 0x31);
                            _mm256_storeu_ps(dst0 + 2 * k,     _mm256_add_ps(_mm256_loadu_ps(dst0 + 2 * k), lo));
                            _mm256_storeu_ps(dst0 + 2 * k + 8, _mm256_add_ps(_mm256_loadu_ps(dst0 + 2 * k + 8), hi));
                        }
                    }
#endif
                    for (; k < n_p; k++) {
                        float r0 = pr[k], i0 = pi[k];
                        if (2 * k < row_len) {
                            dst0[2 * k] += gb * (r0 * r0 + i0 * i0);
                        }
                        if (2 * k + 1 < row_len) {
                            float ur, ui;
                            if (is_h4) {
                                ur = pr[k - 1] + 3.0f * (r0 - pr[k + 1]) - pr[k + 2];
                                ui = pi[k - 1] + 3.0f * (i0 - pi[k + 1]) - pi[k + 2];
                            } else {
                                ur = r0 - pr[k + 1];
                                ui = i0 - pi[k + 1];
                            }
                            dst0[2 * k + 1] += gh * (ur * ur + ui * ui);
                        }
                    }
                } else {
                    const float *pr = xr + halo_l;
                    const float *pi = xi + halo_l;
                    for (int64_t j = 0; j < row_len; j++) {
                        int64_t pos = j + 1;
                        int64_t k = pos >> 1;
                        if ((pos & 1) == 0) {
                            float r0 = pr[k], i0 = pi[k];
                            dst0[j] += gb * (r0 * r0 + i0 * i0);
                        } else {
                            float ur, ui;
                            if (is_h4) {
                                ur = pr[k - 1] + 3.0f * (pr[k] - pr[k + 1]) - pr[k + 2];
                                ui = pi[k - 1] + 3.0f * (pi[k] - pi[k + 1]) - pi[k + 2];
                            } else {
                                ur = pr[k] - pr[k + 1];
                                ui = pi[k] - pi[k + 1];
                            }
                            dst0[j] += gh * (ur * ur + ui * ui);
                        }
                    }
                }
                total_taps += (uint64_t)n_p * (uint64_t)(is_h4 ? 4 : 2);
            }
            out->seg_active[s] = (uint8_t)(any_det ? 1 : 0);
            for (int32_t c = 1; c < n_col; c++) {
                float *dstc = out->data + ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride;
                memcpy(dstc, dst0, sizeof(float) * (size_t)g->stride);
            }
        }

        if (in) fftwf_free(in);
        if (fftout) fftwf_free(fftout);
        free(xr);
        free(xi);
    }

    free(wh2);
    if (oom) return VN_ENOMEM;
    if (total_ffts > 0) {
        st = vn_count_fft(cnt, Nf, total_ffts);
        if (st != VN_OK) return st;
    }
    vn_count(cnt, VN_U_SC_TAP, total_taps);
    return VN_OK;
}

#if VN_USE_AVX2
/* Direct interleaved AVX2 DIB filter from FFTW output xf[0..Nf-1] -> dst[0..row_len-1] (pad_odd == 0).
 * Eliminates xr/xi de-interleave buffer completely (6 AVX2 ops per 8 output bins). */
static void dib_interleaved_avx2(const float *xf, int64_t Nf, int64_t k_fft_lo, int64_t n_p,
                                 int64_t row_len, float gb, float gh, float *dst, int overwrite) {
    const __m256 vsc = _mm256_setr_ps(gb, gh, gb, gh, gb, gh, gb, gh);
    int64_t k = 0;
    while (k < n_p) {
        int64_t km = (k_fft_lo + k) % Nf;
        if (km < 0) km += Nf;
        /* Ensure km + t + 1 < Nf for every bin in the contiguous chunk (no circular wrap). */
        int64_t chunk = n_p - k;
        if (km + chunk + 1 > Nf) chunk = Nf - 1 - km;
        if (chunk > 0) {
            int64_t max_vec = (row_len - 2 * k) / 2;
            if (max_vec > chunk) max_vec = chunk;
            int64_t t = 0;
            if (overwrite) {
                for (; t + 4 <= max_vec; t += 4) {
                    __m256 a0 = _mm256_loadu_ps(xf + 2 * (km + t));
                    __m256 b0 = _mm256_loadu_ps(xf + 2 * (km + t + 1));
                    __m256 d0 = _mm256_sub_ps(a0, b0);
                    __m256 e0 = _mm256_mul_ps(a0, a0);
                    __m256 o0 = _mm256_mul_ps(d0, d0);
                    __m256 h0 = _mm256_hadd_ps(e0, o0);
                    __m256 p0 = _mm256_shuffle_ps(h0, h0, 0xD8);
                    _mm256_storeu_ps(dst + 2 * (k + t), _mm256_mul_ps(p0, vsc));
                }
            } else {
                for (; t + 4 <= max_vec; t += 4) {
                    __m256 a0 = _mm256_loadu_ps(xf + 2 * (km + t));
                    __m256 b0 = _mm256_loadu_ps(xf + 2 * (km + t + 1));
                    __m256 d0 = _mm256_sub_ps(a0, b0);
                    __m256 e0 = _mm256_mul_ps(a0, a0);
                    __m256 o0 = _mm256_mul_ps(d0, d0);
                    __m256 h0 = _mm256_hadd_ps(e0, o0);
                    __m256 p0 = _mm256_shuffle_ps(h0, h0, 0xD8);
                    __m256 cur = _mm256_loadu_ps(dst + 2 * (k + t));
                    _mm256_storeu_ps(dst + 2 * (k + t), _mm256_fmadd_ps(p0, vsc, cur));
                }
            }
            for (; t < chunk; t++) {
                float r0 = xf[2 * (km + t) + 0], i0 = xf[2 * (km + t) + 1];
                float r1 = xf[2 * (km + t + 1) + 0], i1 = xf[2 * (km + t + 1) + 1];
                if (2 * (k + t) < row_len) {
                    float v = gb * (r0 * r0 + i0 * i0);
                    if (overwrite) dst[2 * (k + t)] = v; else dst[2 * (k + t)] += v;
                }
                if (2 * (k + t) + 1 < row_len) {
                    float ur = r0 - r1, ui = i0 - i1;
                    float v = gh * (ur * ur + ui * ui);
                    if (overwrite) dst[2 * (k + t) + 1] = v; else dst[2 * (k + t) + 1] += v;
                }
            }
            k += chunk;
        } else {
            /* Single wrap bin at km == Nf - 1: neighbor is bin 0. */
            float r0 = xf[2 * km + 0], i0 = xf[2 * km + 1];
            float r1 = xf[0], i1 = xf[1];
            if (2 * k < row_len) {
                float v = gb * (r0 * r0 + i0 * i0);
                if (overwrite) dst[2 * k] = v; else dst[2 * k] += v;
            }
            if (2 * k + 1 < row_len) {
                float ur = r0 - r1, ui = i0 - i1;
                float v = gh * (ur * ur + ui * ui);
                if (overwrite) dst[2 * k + 1] = v; else dst[2 * k + 1] += v;
            }
            k += 1;
        }
    }
}

/* Fused 2-detector direct interleaved AVX2 DIB filter: writes dst ONCE (zero RMW on d=1). */
static void dib_interleaved_2det_avx2(const float *xf0, const float *xf1, int64_t Nf,
                                      int64_t k_fft_lo, int64_t n_p, int64_t row_len,
                                      float gb0, float gh0, float gb1, float gh1, float *dst) {
    const __m256 vsc0 = _mm256_setr_ps(gb0, gh0, gb0, gh0, gb0, gh0, gb0, gh0);
    const __m256 vsc1 = _mm256_setr_ps(gb1, gh1, gb1, gh1, gb1, gh1, gb1, gh1);
    int64_t k = 0;
    while (k < n_p) {
        int64_t km = (k_fft_lo + k) % Nf;
        if (km < 0) km += Nf;
        int64_t chunk = n_p - k;
        if (km + chunk + 1 > Nf) chunk = Nf - 1 - km;
        if (chunk > 0) {
            int64_t max_vec = (row_len - 2 * k) / 2;
            if (max_vec > chunk) max_vec = chunk;
            int64_t t = 0;
            for (; t + 4 <= max_vec; t += 4) {
                __m256 a0 = _mm256_loadu_ps(xf0 + 2 * (km + t));
                __m256 b0 = _mm256_loadu_ps(xf0 + 2 * (km + t + 1));
                __m256 d0 = _mm256_sub_ps(a0, b0);
                __m256 h0 = _mm256_hadd_ps(_mm256_mul_ps(a0, a0), _mm256_mul_ps(d0, d0));
                __m256 p0 = _mm256_shuffle_ps(h0, h0, 0xD8);

                __m256 a1 = _mm256_loadu_ps(xf1 + 2 * (km + t));
                __m256 b1 = _mm256_loadu_ps(xf1 + 2 * (km + t + 1));
                __m256 d1 = _mm256_sub_ps(a1, b1);
                __m256 h1 = _mm256_hadd_ps(_mm256_mul_ps(a1, a1), _mm256_mul_ps(d1, d1));
                __m256 p1 = _mm256_shuffle_ps(h1, h1, 0xD8);

                _mm256_storeu_ps(dst + 2 * (k + t), _mm256_fmadd_ps(p1, vsc1, _mm256_mul_ps(p0, vsc0)));
            }
            for (; t < chunk; t++) {
                float r0 = xf0[2 * (km + t) + 0], i0 = xf0[2 * (km + t) + 1];
                float r1 = xf0[2 * (km + t + 1) + 0], i1 = xf0[2 * (km + t + 1) + 1];
                float s0 = xf1[2 * (km + t) + 0], t0 = xf1[2 * (km + t) + 1];
                float s1 = xf1[2 * (km + t + 1) + 0], t1 = xf1[2 * (km + t + 1) + 1];
                if (2 * (k + t) < row_len) {
                    dst[2 * (k + t)] = gb0 * (r0 * r0 + i0 * i0) + gb1 * (s0 * s0 + t0 * t0);
                }
                if (2 * (k + t) + 1 < row_len) {
                    float ur0 = r0 - r1, ui0 = i0 - i1, ur1 = s0 - s1, ui1 = t0 - t1;
                    dst[2 * (k + t) + 1] = gh0 * (ur0 * ur0 + ui0 * ui0) + gh1 * (ur1 * ur1 + ui1 * ui1);
                }
            }
            k += chunk;
        } else {
            float r0 = xf0[2 * km + 0], i0 = xf0[2 * km + 1], r1 = xf0[0], i1 = xf0[1];
            float s0 = xf1[2 * km + 0], t0 = xf1[2 * km + 1], s1 = xf1[0], t1 = xf1[1];
            if (2 * k < row_len) {
                dst[2 * k] = gb0 * (r0 * r0 + i0 * i0) + gb1 * (s0 * s0 + t0 * t0);
            }
            if (2 * k + 1 < row_len) {
                float ur0 = r0 - r1, ui0 = i0 - i1, ur1 = s0 - s1, ui1 = t0 - t1;
                dst[2 * k + 1] = gh0 * (ur0 * ur0 + ui0 * ui0) + gh1 * (ur1 * ur1 + ui1 * ui1);
            }
            k += 1;
        }
    }
}
#endif

static void dib_apply_subbin_ramp_fast(const float *re, const float *im, int64_t len, int64_t Nf,
                                       double u_fft, int phase64, float *out_interleaved) {
    if (!phase64 || u_fft == 0.0) {
        vn_apply_subbin_ramp(re, im, len, Nf, u_fft, 0, out_interleaved);
        return;
    }
    const int64_t n_init = (len < Nf) ? len : Nf;
    const double slope = -u_fft / (double)Nf;
    double d1_cyc = slope - floor(slope);
    const double d1r = cos(VN_TWO_PI * d1_cyc), d1i = sin(VN_TWO_PI * d1_cyc);
#if VN_USE_AVX2
    enum { P64_BLK = 64 };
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
    for (int64_t j0 = 0; j0 < n_init; j0 += P64_BLK) {
        int64_t j1 = (j0 + P64_BLK < n_init) ? (j0 + P64_BLK) : n_init;
        double c0 = slope * (double)j0; c0 -= floor(c0);
        double b0r = cos(VN_TWO_PI * c0), b0i = sin(VN_TWO_PI * c0);
        __m256d vb0r = _mm256_set1_pd(b0r), vb0i = _mm256_set1_pd(b0i);
        __m256d wr = _mm256_fnmadd_pd(vb0i, vli, _mm256_mul_pd(vb0r, vlr));
        __m256d wi = _mm256_fmadd_pd(vb0i, vlr, _mm256_mul_pd(vb0r, vli));
        int64_t j = j0;
        for (; j + 4 <= j1; j += 4) {
            __m256d xr = _mm256_cvtps_pd(_mm_loadu_ps(re + j));
            __m256d xi = _mm256_cvtps_pd(_mm_loadu_ps(im + j));
            __m256d yr = _mm256_fnmadd_pd(xi, wi, _mm256_mul_pd(xr, wr));
            __m256d yi = _mm256_fmadd_pd(xi, wr, _mm256_mul_pd(xr, wi));
            __m128 yrf = _mm256_cvtpd_ps(yr), yif = _mm256_cvtpd_ps(yi);
            _mm_storeu_ps(out_interleaved + 2 * j + 0, _mm_unpacklo_ps(yrf, yif));
            _mm_storeu_ps(out_interleaved + 2 * j + 4, _mm_unpackhi_ps(yrf, yif));
            __m256d nwr = _mm256_fnmadd_pd(wi, vs4i, _mm256_mul_pd(wr, vs4r));
            __m256d nwi = _mm256_fmadd_pd(wi, vs4r, _mm256_mul_pd(wr, vs4i));
            wr = nwr; wi = nwi;
        }
        if (j < j1) {
            double ct = slope * (double)j; ct -= floor(ct);
            double cr = cos(VN_TWO_PI * ct), ci = sin(VN_TWO_PI * ct);
            for (; j < j1; j++) {
                double xr = (double)re[j], xi = (double)im[j];
                out_interleaved[2 * j + 0] = (float)(xr * cr - xi * ci);
                out_interleaved[2 * j + 1] = (float)(xr * ci + xi * cr);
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
        out_interleaved[2 * j + 0] = (float)(xr * cr - xi * ci);
        out_interleaved[2 * j + 1] = (float)(xr * ci + xi * cr);
        double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
    }
#endif
    if (len < Nf) {
        memset(out_interleaved + 2 * len, 0, sizeof(float) * 2u * (size_t)(Nf - len));
    } else {
        const double invNf = 1.0 / (double)Nf;
        for (int64_t j = Nf; j < len; j++) {
            double cyc = -u_fft * (double)j * invNf; cyc -= floor(cyc);
            double ang = VN_TWO_PI * cyc;
            double rr = cos(ang), ri = sin(ang);
            double xr = (double)re[j], xi = (double)im[j];
            int64_t r = j % Nf;
            out_interleaved[2 * r + 0] += (float)(xr * rr - xi * ri);
            out_interleaved[2 * r + 1] += (float)(xr * ri + xi * rr);
        }
    }
}

static vn_status run_dib_or_h4_fast(const vn_bandseries *bs, const vn_spec_geom *g,
                                    vn_segspectra *out, vn_counters *cnt, int is_h4, int phase64) {
    const int32_t n_seg = g->n_seg;
    const int32_t n_col = g->n_col;
    const int32_t n_det = bs->n_det;
    const int64_t Nf = g->Nf;

    vn_fft_4step f4 = {0};
    vn_status st = vn_fft_4step_init_min(Nf, FFTW_FORWARD, 131072, &f4);
    if (st != VN_OK) return st;

    const int use_inplace = (!f4.enabled && Nf >= 131072);
    fftwf_plan plan = NULL;
    if (!f4.enabled) {
        st = use_inplace
                 ? vn_fft_plan_get_inplace(Nf, FFTW_FORWARD, &plan)
                 : vn_fft_plan_get(Nf, FFTW_FORWARD, &plan);
        if (st != VN_OK) return st;
    }

    const int64_t row_len = (int64_t)g->n_bins + 2 * (int64_t)g->pad_bins;
    const int64_t n_pairs = (row_len + 1) / 2;
    const int64_t halo_l = is_h4 ? 1 : 0;
    const int64_t halo_r = is_h4 ? 2 : 1;
    const int64_t buf_len = n_pairs + halo_l + halo_r + 8;

    /* Lazily build |W_half(j)|^2 + prefix sum ONLY if at least one (seg, det) has gaps. */
    int has_gaps = 0;
    if (bs->valid) {
        for (int32_t s = 0; s < n_seg && !has_gaps; s++) {
            int64_t a = g->j0[s], len = g->j1[s] - a;
            for (int32_t d = 0; d < n_det; d++) {
                if (vn_bs_range_valid_state(bs, d, a, len) == -1) {
                    has_gaps = 1;
                    break;
                }
            }
        }
    }

    double *wh2 = NULL;
    double *wh2_pref = NULL;
    if (has_gaps) {
        wh2 = (double *)malloc(sizeof(double) * (size_t)Nf);
        wh2_pref = (double *)malloc(sizeof(double) * (size_t)(Nf + 1));
        if (!wh2 || !wh2_pref) {
            free(wh2);
            free(wh2_pref);
            return VN_ENOMEM;
        }
        double acc = 0.0;
        wh2_pref[0] = 0.0;
        double d1 = VN_PI / (double)Nf;
        double c1 = cos(d1), s1_step = sin(d1);
        double cs = 1.0, sn = 0.0;
        for (int64_t j = 0; j < Nf; j++) {
            if ((j & 1023) == 0) {
                double ang = d1 * (double)j;
                cs = cos(ang); sn = sin(ang);
            }
            double wv;
            if (is_h4) {
                /* sin(3x) + 3 sin(x) = 3 sin(x) - 4 sin^3(x) + 3 sin(x) = 2 sin(x) * (3 - 2 sin^2(x)) */
                double s2 = sn * sn;
                double v = 2.0 * sn * (3.0 - 2.0 * s2);
                wv = 0.2 * v * v;
            } else {
                wv = 2.0 * sn * sn;
            }
            wh2[j] = wv;
            acc += wv;
            wh2_pref[j + 1] = acc;
            double ncs = cs * c1 - sn * s1_step;
            sn = cs * s1_step + sn * c1;
            cs = ncs;
        }
    }

    const int64_t n_words = bs->valid ? ((bs->n_samp + 63) / 64) : 0;
    const int use_direct_dib =
#if VN_USE_AVX2
        (!is_h4 && (((int64_t)g->pad_bins & 1) == 0));
#else
        0;
#endif
    const int use_2det_dib = (use_direct_dib && n_det == 2 && !has_gaps && Nf >= 32768 && Nf <= 262144);
    const size_t b_fft = ((sizeof(fftwf_complex) * (size_t)Nf + 63u) & ~63u);
    const size_t b_xr = use_direct_dib ? 0u : ((sizeof(float) * (size_t)buf_len + 63u) & ~63u);
    const size_t slab_bytes = b_fft + ((use_inplace || f4.enabled) ? 0u : b_fft) +
                              (use_2det_dib ? b_fft : 0u) +
                              vn_fft_4step_ws_bytes(&f4) + 2u * b_xr;
    uint64_t total_ffts = 0;
    uint64_t total_taps = 0;
    int oom = 0;
    int max_thr = 1;
#ifdef _OPENMP
    max_thr = omp_get_max_threads();
    if (max_thr < 1) max_thr = 1;
#endif
    const int n_thr = (n_seg < max_thr) ? ((n_seg > 0) ? n_seg : 1) : max_thr;

    #pragma omp parallel if(n_thr > 1) num_threads(n_thr) reduction(+:total_ffts, total_taps) reduction(|:oom)
    {
        vn_prec_thread_init();
        vn_spec_scratch sc = {0};
        fftwf_complex *in = NULL, *fftout = NULL, *fftout1 = NULL;
        vn_fft_4step_ws ws4 = {0};
        float *xr = NULL, *xi = NULL;
        if (!vn_spec_scratch_begin(&sc, slab_bytes)) {
            oom = 1;
        } else {
            in = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)Nf);
            fftout = (use_inplace || f4.enabled)
                         ? in
                         : (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)Nf);
            if (use_2det_dib) {
                fftout1 = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)Nf);
                if (!fftout1) oom = 1;
            }
            if (f4.enabled && !vn_fft_4step_ws_bind(&f4, &sc, &ws4)) oom = 1;
            if (!use_direct_dib) {
                xr = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)buf_len);
                xi = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)buf_len);
                if (!xr || !xi) oom = 1;
            }
            if (!in || !fftout) oom = 1;
        }

        #pragma omp for schedule(dynamic, 1)
        for (int32_t s = 0; s < n_seg; s++) {
            if (oom) continue;
            int64_t a = g->j0[s], b = g->j1[s];
            int64_t len = b - a;
            float *dst0 = out->data + ((size_t)s * (size_t)n_col) * (size_t)g->stride;

            int64_t carry = (g->u_fft[s] >= 0.5) ? 1 : 0;
            int64_t k_fft_0 = (out->k0[s] - carry) / 2;
            int64_t pad_even = (int64_t)g->pad_bins / 2;
            int64_t pad_odd = (int64_t)g->pad_bins & 1;
            int64_t k_fft_lo = k_fft_0 - pad_even - pad_odd;
            int64_t n_p = (row_len + pad_odd + 1) / 2;

            int any_det = 0;
#if VN_USE_AVX2
            if (use_2det_dib &&
                vn_bs_range_valid_state(bs, 0, a, len) == 1 &&
                vn_bs_range_valid_state(bs, 1, a, len) == 1 && len > 0) {
                double e_bin = (double)len;
                double e_half = (double)len - dib_dirichlet_cos_sum(len, 1, Nf);
                const float gb = (float)(2.0 / e_bin);
                const float gh = (e_half > 1e-12) ? (float)(2.0 / (2.0 * e_half)) : 0.0f;

                dib_apply_subbin_ramp_fast(vn_bs_re(bs, 0, 0) + a, vn_bs_im(bs, 0, 0) + a, len, Nf, g->u_fft[s], phase64, (float *)in);
                if (f4.enabled) vn_fft_4step_exec_oop(&f4, in, fftout1, &ws4);
                else fftwf_execute_dft(plan, in, fftout1);

                dib_apply_subbin_ramp_fast(vn_bs_re(bs, 1, 0) + a, vn_bs_im(bs, 1, 0) + a, len, Nf, g->u_fft[s], phase64, (float *)in);
                if (f4.enabled) vn_fft_4step_exec(&f4, in, &ws4);
                else fftwf_execute_dft(plan, in, fftout);

                dib_interleaved_2det_avx2((const float *)fftout1, (const float *)fftout, Nf,
                                          k_fft_lo, n_p, row_len, gb, gh, gb, gh, dst0);
                total_ffts += 2;
                total_taps += (uint64_t)n_p * 4u;
                any_det = 1;
                goto dib_seg_done;
            }
#endif
            for (int32_t d = 0; d < n_det; d++) {
                int vstate = vn_bs_range_valid_state(bs, d, a, len);
                if (vstate == 0) continue;

                double e_bin = 0.0, e_half = 0.0;
                if (vstate == 1) {
                    e_bin = (double)len;
                    if (is_h4) {
                        e_half = (double)len
                                 - 0.3 * dib_dirichlet_cos_sum(len, 1, Nf)
                                 - 0.6 * dib_dirichlet_cos_sum(len, 2, Nf)
                                 - 0.1 * dib_dirichlet_cos_sum(len, 3, Nf);
                    } else {
                        e_half = (double)len - dib_dirichlet_cos_sum(len, 1, Nf);
                    }
                } else {
                    const uint64_t *vrow = bs->valid + (size_t)d * (size_t)n_words;
                    int64_t j = 0;
                    int64_t jm = 0;
                    while (j < len) {
                        int64_t pos = a + j;
                        int64_t wi = pos >> 6;
                        int bit = (int)(pos & 63);
                        int64_t rem = len - j;
                        int64_t take = 64 - bit;
                        if (take > rem) take = rem;
                        uint64_t w = vrow[wi] >> bit;
                        if (take < 64) w &= (1ULL << take) - 1ULL;
                        if (w == 0ULL) {
                            j += take;
                            jm += take;
                            if (jm >= Nf) jm %= Nf;
                            continue;
                        }
                        if (take == 64 && w == ~0ULL && jm + 64 <= Nf) {
                            e_bin += 64.0;
                            e_half += wh2_pref[jm + 64] - wh2_pref[jm];
                            j += 64;
                            jm += 64;
                            if (jm == Nf) jm = 0;
                        } else {
                            while (w) {
                                int b0 = __builtin_ctzll(w);
                                int64_t idx = jm + b0;
                                if (idx >= Nf) idx %= Nf;
                                e_bin += 1.0;
                                e_half += wh2[idx];
                                w &= w - 1ULL;
                            }
                            j += take;
                            jm += take;
                            if (jm >= Nf) jm %= Nf;
                        }
                    }
                }
                if (e_bin <= 0.0) continue;
                int overwrite = !any_det;
                any_det = 1;

                const float *re = vn_bs_re(bs, d, 0) + a;
                const float *im = vn_bs_im(bs, d, 0) + a;
                dib_apply_subbin_ramp_fast(re, im, len, Nf, g->u_fft[s], phase64, (float *)in);
                if (f4.enabled) vn_fft_4step_exec(&f4, in, &ws4);
                else fftwf_execute_dft(plan, in, fftout);
                total_ffts += 1;

                const float gb = (float)(2.0 / e_bin);
                const float gh = (e_half > 1e-12)
                                     ? (float)(is_h4 ? (2.0 / (20.0 * e_half)) : (2.0 / (2.0 * e_half)))
                                     : 0.0f;

#if VN_USE_AVX2
                if (use_direct_dib) {
                    dib_interleaved_avx2((const float *)fftout, Nf, k_fft_lo, n_p, row_len, gb, gh, dst0, overwrite);
                    total_taps += (uint64_t)n_p * 2u;
                    continue;
                }
#endif
                extract_split_circular((const float *)fftout, Nf, k_fft_lo - halo_l,
                                       n_p + halo_l + halo_r, xr, xi);

                if (pad_odd == 0) {
                    int64_t k = 0;
                    const float *pr = xr + halo_l;
                    const float *pi = xi + halo_l;
#if VN_USE_AVX2
                    __m256 vgb = _mm256_set1_ps(gb);
                    __m256 vgh = _mm256_set1_ps(gh);
                    if (is_h4) {
                        __m256 v3 = _mm256_set1_ps(3.0f);
                        for (; k + 8 <= n_p && 2 * (k + 8) <= row_len; k += 8) {
                            __m256 rm1 = _mm256_loadu_ps(pr + k - 1);
                            __m256 r0  = _mm256_loadu_ps(pr + k);
                            __m256 r1  = _mm256_loadu_ps(pr + k + 1);
                            __m256 r2  = _mm256_loadu_ps(pr + k + 2);
                            __m256 im1 = _mm256_loadu_ps(pi + k - 1);
                            __m256 i0  = _mm256_loadu_ps(pi + k);
                            __m256 i1  = _mm256_loadu_ps(pi + k + 1);
                            __m256 i2  = _mm256_loadu_ps(pi + k + 2);
                            __m256 pe = _mm256_mul_ps(vgb, _mm256_fmadd_ps(r0, r0, _mm256_mul_ps(i0, i0)));
                            __m256 ur = _mm256_sub_ps(_mm256_fmadd_ps(v3, _mm256_sub_ps(r0, r1), rm1), r2);
                            __m256 ui = _mm256_sub_ps(_mm256_fmadd_ps(v3, _mm256_sub_ps(i0, i1), im1), i2);
                            __m256 po = _mm256_mul_ps(vgh, _mm256_fmadd_ps(ur, ur, _mm256_mul_ps(ui, ui)));
                            __m256 u0 = _mm256_unpacklo_ps(pe, po);
                            __m256 u1 = _mm256_unpackhi_ps(pe, po);
                            __m256 lo = _mm256_permute2f128_ps(u0, u1, 0x20);
                            __m256 hi = _mm256_permute2f128_ps(u0, u1, 0x31);
                            if (overwrite) {
                                _mm256_storeu_ps(dst0 + 2 * k,     lo);
                                _mm256_storeu_ps(dst0 + 2 * k + 8, hi);
                            } else {
                                _mm256_storeu_ps(dst0 + 2 * k,     _mm256_add_ps(_mm256_loadu_ps(dst0 + 2 * k), lo));
                                _mm256_storeu_ps(dst0 + 2 * k + 8, _mm256_add_ps(_mm256_loadu_ps(dst0 + 2 * k + 8), hi));
                            }
                        }
                    } else {
                        for (; k + 8 <= n_p && 2 * (k + 8) <= row_len; k += 8) {
                            __m256 r0 = _mm256_loadu_ps(pr + k);
                            __m256 r1 = _mm256_loadu_ps(pr + k + 1);
                            __m256 i0 = _mm256_loadu_ps(pi + k);
                            __m256 i1 = _mm256_loadu_ps(pi + k + 1);
                            __m256 pe = _mm256_mul_ps(vgb, _mm256_fmadd_ps(r0, r0, _mm256_mul_ps(i0, i0)));
                            __m256 ur = _mm256_sub_ps(r0, r1);
                            __m256 ui = _mm256_sub_ps(i0, i1);
                            __m256 po = _mm256_mul_ps(vgh, _mm256_fmadd_ps(ur, ur, _mm256_mul_ps(ui, ui)));
                            __m256 u0 = _mm256_unpacklo_ps(pe, po);
                            __m256 u1 = _mm256_unpackhi_ps(pe, po);
                            __m256 lo = _mm256_permute2f128_ps(u0, u1, 0x20);
                            __m256 hi = _mm256_permute2f128_ps(u0, u1, 0x31);
                            if (overwrite) {
                                _mm256_storeu_ps(dst0 + 2 * k,     lo);
                                _mm256_storeu_ps(dst0 + 2 * k + 8, hi);
                            } else {
                                _mm256_storeu_ps(dst0 + 2 * k,     _mm256_add_ps(_mm256_loadu_ps(dst0 + 2 * k), lo));
                                _mm256_storeu_ps(dst0 + 2 * k + 8, _mm256_add_ps(_mm256_loadu_ps(dst0 + 2 * k + 8), hi));
                            }
                        }
                    }
#endif
                    for (; k < n_p; k++) {
                        float r0 = pr[k], i0 = pi[k];
                        if (2 * k < row_len) {
                            float v = gb * (r0 * r0 + i0 * i0);
                            if (overwrite) dst0[2 * k] = v;
                            else dst0[2 * k] += v;
                        }
                        if (2 * k + 1 < row_len) {
                            float ur, ui;
                            if (is_h4) {
                                ur = pr[k - 1] + 3.0f * (r0 - pr[k + 1]) - pr[k + 2];
                                ui = pi[k - 1] + 3.0f * (i0 - pi[k + 1]) - pi[k + 2];
                            } else {
                                ur = r0 - pr[k + 1];
                                ui = i0 - pi[k + 1];
                            }
                            float v = gh * (ur * ur + ui * ui);
                            if (overwrite) dst0[2 * k + 1] = v;
                            else dst0[2 * k + 1] += v;
                        }
                    }
                } else {
                    const float *pr = xr + halo_l;
                    const float *pi = xi + halo_l;
                    for (int64_t j = 0; j < row_len; j++) {
                        int64_t pos = j + 1;
                        int64_t k = pos >> 1;
                        float v;
                        if ((pos & 1) == 0) {
                            float r0 = pr[k], i0 = pi[k];
                            v = gb * (r0 * r0 + i0 * i0);
                        } else {
                            float ur, ui;
                            if (is_h4) {
                                ur = pr[k - 1] + 3.0f * (pr[k] - pr[k + 1]) - pr[k + 2];
                                ui = pi[k - 1] + 3.0f * (pi[k] - pi[k + 1]) - pi[k + 2];
                            } else {
                                ur = pr[k] - pr[k + 1];
                                ui = pi[k] - pi[k + 1];
                            }
                            v = gh * (ur * ur + ui * ui);
                        }
                        if (overwrite) dst0[j] = v;
                        else dst0[j] += v;
                    }
                }
                total_taps += (uint64_t)n_p * (uint64_t)(is_h4 ? 4 : 2);
            }
#if VN_USE_AVX2
dib_seg_done:
#endif
            out->seg_active[s] = (uint8_t)(any_det ? 1 : 0);
            if (!any_det) {
                memset(dst0, 0, sizeof(float) * (size_t)g->stride);
            } else if (g->stride > row_len) {
                memset(dst0 + row_len, 0, sizeof(float) * (size_t)(g->stride - row_len));
            }
            for (int32_t c = 1; c < n_col; c++) {
                float *dstc = out->data + ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride;
                memcpy(dstc, dst0, sizeof(float) * (size_t)g->stride);
            }
        }

        vn_spec_scratch_end(&sc);
    }

    free(wh2);
    free(wh2_pref);
    if (oom) return VN_ENOMEM;
    if (total_ffts > 0) {
        st = vn_count_fft(cnt, Nf, total_ffts);
        if (st != VN_OK) return st;
    }
    vn_count(cnt, VN_U_SC_TAP, total_taps);
    return VN_OK;
}

#endif /* VN_HAVE_FFTW */

static vn_status run_dib_or_h4_dispatch(const vn_spectra_spec *spec, const vn_bandseries *bs,
                                        const vn_spec_geom *g, vn_segspectra *out, vn_counters *cnt,
                                        int is_h4) {
#ifndef VN_HAVE_FFTW
    (void)spec; (void)bs; (void)g; (void)out; (void)cnt; (void)is_h4;
    return VN_EBACKEND;
#else
    if (spec->impl == 1) {
        return run_dib_or_h4_ref(bs, g, out, cnt, is_h4, spec->phase64);
    }
    if (spec->impl == 0) {
        const char *env = getenv("VERNIER_SPECTRA_DIBH4_IMPL");
        if (env && strcmp(env, "ref") == 0) {
            return run_dib_or_h4_ref(bs, g, out, cnt, is_h4, spec->phase64);
        }
        return run_dib_or_h4_fast(bs, g, out, cnt, is_h4, spec->phase64);
    }
    return VN_EINVAL;
#endif
}

vn_status vn_spec_run_dib(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                          vn_segspectra *out, vn_counters *cnt) {
    return run_dib_or_h4_dispatch(spec, bs, g, out, cnt, 0);
}

vn_status vn_spec_run_h4(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                         vn_segspectra *out, vn_counters *cnt) {
    return run_dib_or_h4_dispatch(spec, bs, g, out, cnt, 1);
}
