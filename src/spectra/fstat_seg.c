/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * fstat_seg.c -- VN_SPEC_FSTAT_SEG: multi-detector F-statistic segment spectra (POWER and COMPLEX).
 * Midpoint-referenced chirp demodulation (fd, fdd) + optional sub-bin shift + FFTW3f + exact A, B, C.
 *
 * impl == 0 (default, EXACT): zero-copy / word-wise valid load, 8-wide AVX2 quadratic chirp demod,
 *   zero-padded pruned P x M FFTs:
 *     - M <= 65536 (oop, FFTW_PRESERVE_INPUT): fused direct interleaved demod + in-place W1 multiply (no ya_buf)
 *     - M == 131072..393216 (L2 in-place): split A-then-B pack_twiddle_1 -> FFT
 *     - M >= 524288 (4-step Bailey FFT): L1-resident R x C sub-FFTs + 4x4 AVX2 tiled transposes
 *   and vectorized AVX2 2F/complex extraction.
 * impl == 1 ("ref", or VERNIER_SPECTRA_FSTAT_IMPL=ref): original full-Nf reference implementation.
 */
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE 1
#endif
#include <math.h>
#include <stdlib.h>
#include <string.h>
#ifdef __linux__
#include <sys/mman.h>
#endif
#ifdef _OPENMP
#include <omp.h>
#endif

#include "spectra_internal.h"

/* ========================== Reference implementation (impl == 1) ========================== */

static void load_segment_ab_ref(const vn_bandseries *bs, int64_t a, int64_t len,
                                float *xa_r, float *xa_i, float *xb_r, float *xb_i) {
    memset(xa_r, 0, sizeof(float) * (size_t)len);
    memset(xa_i, 0, sizeof(float) * (size_t)len);
    memset(xb_r, 0, sizeof(float) * (size_t)len);
    memset(xb_i, 0, sizeof(float) * (size_t)len);

    for (int32_t d = 0; d < bs->n_det; d++) {
        if (bs->n_chan == 2) {
            const float *ar = vn_bs_re(bs, d, 0) + a;
            const float *ai = vn_bs_im(bs, d, 0) + a;
            const float *br = vn_bs_re(bs, d, 1) + a;
            const float *bi = vn_bs_im(bs, d, 1) + a;
            if (!bs->valid) {
                int64_t j = 0;
#if VN_USE_AVX2
                for (; j + 8 <= len; j += 8) {
                    _mm256_storeu_ps(xa_r + j, _mm256_add_ps(_mm256_loadu_ps(xa_r + j), _mm256_loadu_ps(ar + j)));
                    _mm256_storeu_ps(xa_i + j, _mm256_add_ps(_mm256_loadu_ps(xa_i + j), _mm256_loadu_ps(ai + j)));
                    _mm256_storeu_ps(xb_r + j, _mm256_add_ps(_mm256_loadu_ps(xb_r + j), _mm256_loadu_ps(br + j)));
                    _mm256_storeu_ps(xb_i + j, _mm256_add_ps(_mm256_loadu_ps(xb_i + j), _mm256_loadu_ps(bi + j)));
                }
#endif
                for (; j < len; j++) {
                    xa_r[j] += ar[j]; xa_i[j] += ai[j];
                    xb_r[j] += br[j]; xb_i[j] += bi[j];
                }
            } else {
                for (int64_t j = 0; j < len; j++) {
                    if (!vn_bs_is_valid(bs, d, a + j)) continue;
                    xa_r[j] += ar[j]; xa_i[j] += ai[j];
                    xb_r[j] += br[j]; xb_i[j] += bi[j];
                }
            }
        } else {
            const float *zr = vn_bs_re(bs, d, 0) + a;
            const float *zi = vn_bs_im(bs, d, 0) + a;
            const float *wa = vn_bs_wa(bs, d) + a;
            const float *wb = vn_bs_wb(bs, d) + a;
            for (int64_t j = 0; j < len; j++) {
                if (bs->valid && !vn_bs_is_valid(bs, d, a + j)) continue;
                float a_w = wa[j], b_w = wb[j];
                xa_r[j] += a_w * zr[j]; xa_i[j] += a_w * zi[j];
                xb_r[j] += b_w * zr[j]; xb_i[j] += b_w * zi[j];
            }
        }
    }
}

/* Chirp phasors exp(2 pi i c(j)), c(j) = -(fd/2 + fdd/6 u) u^2 - u_fft j / Nf, u = u0 + j dt, for
 * j = j0 .. j0+n-1 (n <= 256) by a cubic phasor recurrence in fp64 (constant third difference -fdd dt^3), exactly
 * resynchronised from the closed form at j0. Replaces one cos + sin per sample on the fdd != 0 paths (2.3x per
 * seg_col at I100's stage 0). Drift over 256 steps ~1e-13 rad; outputs fp32 as before. */
static void vn_cubic_phasor_block(int64_t j0, int64_t n, double u0, double dt, double fd, double fdd, double u_fft,
                                  double invNf, float *cr, float *ci) {
    const double u = u0 + (double)j0 * dt;
    double c0 = -(0.5 * fd + (fdd / 6.0) * u) * u * u - u_fft * (double)j0 * invNf;
    double d1 = -0.5 * fd * (2.0 * u * dt + dt * dt) - (fdd / 6.0) * (3.0 * u * u * dt + 3.0 * u * dt * dt + dt * dt * dt)
                - u_fft * invNf;
    double d2 = -fd * dt * dt - fdd * dt * dt * (u + dt);
    double d3 = -fdd * dt * dt * dt;
    c0 -= floor(c0); d1 -= floor(d1); d2 -= floor(d2); d3 -= floor(d3);
    double zr = cos(VN_TWO_PI * c0), zi = sin(VN_TWO_PI * c0);
    double e1r = cos(VN_TWO_PI * d1), e1i = sin(VN_TWO_PI * d1);
    double e2r = cos(VN_TWO_PI * d2), e2i = sin(VN_TWO_PI * d2);
    const double e3r = cos(VN_TWO_PI * d3), e3i = sin(VN_TWO_PI * d3);
    for (int64_t k = 0; k < n; k++) {
        cr[k] = (float)zr;
        ci[k] = (float)zi;
        double tr = zr * e1r - zi * e1i; zi = zr * e1i + zi * e1r; zr = tr;
        tr = e1r * e2r - e1i * e2i; e1i = e1r * e2i + e1i * e2r; e1r = tr;
        tr = e2r * e3r - e2i * e3i; e2i = e2r * e3i + e2i * e3r; e2r = tr;
    }
}
#define VN_CUBIC_BLK 256

static int vn_x_cubic_off(void) {
    static int v = -1;
    if (v < 0) {
        const char *e = getenv("VERNIER_CUBIC_PHASOR");
        __atomic_store_n(&v, (e && strcmp(e, "0") == 0) ? 1 : 0, __ATOMIC_RELAXED);
    }
    return v;
}

static void demod_fill_ab_ref(const float *xa_r, const float *xa_i, const float *xb_r, const float *xb_i,
                              int64_t len, int64_t Nf, double u0, double dt, double fd, double fdd, double u_fft,
                              int phase64, float *in_a, float *in_b, float *ch_r, float *ch_i) {
    int64_t n_init = (len < Nf) ? len : Nf;
    if (fd == 0.0 && fdd == 0.0 && u_fft == 0.0) {
        int64_t j = 0;
#if VN_USE_AVX2
        for (; j + 8 <= n_init; j += 8) {
            __m256 ar = _mm256_loadu_ps(xa_r + j), ai = _mm256_loadu_ps(xa_i + j);
            __m256 br = _mm256_loadu_ps(xb_r + j), bi = _mm256_loadu_ps(xb_i + j);
            __m256 alo = _mm256_unpacklo_ps(ar, ai), ahi = _mm256_unpackhi_ps(ar, ai);
            __m256 blo = _mm256_unpacklo_ps(br, bi), bhi = _mm256_unpackhi_ps(br, bi);
            _mm256_storeu_ps(in_a + 2 * j,     _mm256_permute2f128_ps(alo, ahi, 0x20));
            _mm256_storeu_ps(in_a + 2 * j + 8, _mm256_permute2f128_ps(alo, ahi, 0x31));
            _mm256_storeu_ps(in_b + 2 * j,     _mm256_permute2f128_ps(blo, bhi, 0x20));
            _mm256_storeu_ps(in_b + 2 * j + 8, _mm256_permute2f128_ps(blo, bhi, 0x31));
        }
#endif
        for (; j < n_init; j++) {
            in_a[2 * j + 0] = xa_r[j]; in_a[2 * j + 1] = xa_i[j];
            in_b[2 * j + 0] = xb_r[j]; in_b[2 * j + 1] = xb_i[j];
        }
        for (int64_t jj = Nf; jj < len; jj++) {
            int64_t r = jj % Nf;
            in_a[2 * r + 0] += xa_r[jj]; in_a[2 * r + 1] += xa_i[jj];
            in_b[2 * r + 0] += xb_r[jj]; in_b[2 * r + 1] += xb_i[jj];
        }
    } else {
        const double invNf = 1.0 / (double)Nf;
        if (!phase64 && fdd == 0.0) {
            double d2_cyc = -fd * dt * dt;
            d2_cyc -= floor(d2_cyc);
            double e2r = cos(VN_TWO_PI * d2_cyc), e2i = sin(VN_TWO_PI * d2_cyc);
            double zr = 1.0, zi = 0.0, e1r = 1.0, e1i = 0.0;
            for (int64_t j = 0; j < len; j++) {
                if ((j & 1023) == 0) {
                    double u = u0 + (double)j * dt;
                    double cyc = -0.5 * fd * u * u - u_fft * (double)j * invNf;
                    cyc -= floor(cyc);
                    double d1 = -fd * dt * (u + 0.5 * dt) - u_fft * invNf;
                    d1 -= floor(d1);
                    zr = cos(VN_TWO_PI * cyc); zi = sin(VN_TWO_PI * cyc);
                    e1r = cos(VN_TWO_PI * d1); e1i = sin(VN_TWO_PI * d1);
                }
                ch_r[j] = (float)zr;
                ch_i[j] = (float)zi;
                double tr = zr * e1r - zi * e1i;
                zi = zr * e1i + zi * e1r;
                zr = tr;
                tr = e1r * e2r - e1i * e2i;
                e1i = e1r * e2i + e1i * e2r;
                e1r = tr;
            }
        } else if (!phase64 && !vn_x_cubic_off()) {
            for (int64_t jb = 0; jb < len; jb += VN_CUBIC_BLK) {
                int64_t nb = (len - jb < VN_CUBIC_BLK) ? (len - jb) : VN_CUBIC_BLK;
                vn_cubic_phasor_block(jb, nb, u0, dt, fd, fdd, u_fft, invNf, ch_r + jb, ch_i + jb);
            }
        } else {
            for (int64_t j = 0; j < len; j++) {
                double u = u0 + (double)j * dt;
                double cyc = -(0.5 * fd + (fdd / 6.0) * u) * u * u - u_fft * (double)j * invNf;
                cyc -= floor(cyc);
                double ang = VN_TWO_PI * cyc;
                ch_r[j] = (float)cos(ang);
                ch_i[j] = (float)sin(ang);
            }
        }
        int64_t j = 0;
#if VN_USE_AVX2
        for (; j + 8 <= n_init; j += 8) {
            __m256 cr = _mm256_loadu_ps(ch_r + j), ci = _mm256_loadu_ps(ch_i + j);
            __m256 ar = _mm256_loadu_ps(xa_r + j), ai = _mm256_loadu_ps(xa_i + j);
            __m256 br = _mm256_loadu_ps(xb_r + j), bi = _mm256_loadu_ps(xb_i + j);
            __m256 yar = _mm256_fnmadd_ps(ai, ci, _mm256_mul_ps(ar, cr));
            __m256 yai = _mm256_fmadd_ps(ai, cr, _mm256_mul_ps(ar, ci));
            __m256 ybr = _mm256_fnmadd_ps(bi, ci, _mm256_mul_ps(br, cr));
            __m256 ybi = _mm256_fmadd_ps(bi, cr, _mm256_mul_ps(br, ci));
            __m256 alo = _mm256_unpacklo_ps(yar, yai), ahi = _mm256_unpackhi_ps(yar, yai);
            __m256 blo = _mm256_unpacklo_ps(ybr, ybi), bhi = _mm256_unpackhi_ps(ybr, ybi);
            _mm256_storeu_ps(in_a + 2 * j,     _mm256_permute2f128_ps(alo, ahi, 0x20));
            _mm256_storeu_ps(in_a + 2 * j + 8, _mm256_permute2f128_ps(alo, ahi, 0x31));
            _mm256_storeu_ps(in_b + 2 * j,     _mm256_permute2f128_ps(blo, bhi, 0x20));
            _mm256_storeu_ps(in_b + 2 * j + 8, _mm256_permute2f128_ps(blo, bhi, 0x31));
        }
#endif
        for (; j < n_init; j++) {
            float cr = ch_r[j], ci = ch_i[j];
            float ar = xa_r[j], ai = xa_i[j];
            float br = xb_r[j], bi = xb_i[j];
            in_a[2 * j + 0] = ar * cr - ai * ci;
            in_a[2 * j + 1] = ar * ci + ai * cr;
            in_b[2 * j + 0] = br * cr - bi * ci;
            in_b[2 * j + 1] = br * ci + bi * cr;
        }
        for (int64_t jj = Nf; jj < len; jj++) {
            int64_t r = jj % Nf;
            float cr = ch_r[jj], ci = ch_i[jj];
            float ar = xa_r[jj], ai = xa_i[jj];
            float br = xb_r[jj], bi = xb_i[jj];
            in_a[2 * r + 0] += ar * cr - ai * ci;
            in_a[2 * r + 1] += ar * ci + ai * cr;
            in_b[2 * r + 0] += br * cr - bi * ci;
            in_b[2 * r + 1] += br * ci + bi * cr;
        }
    }

    if (len < Nf) {
        memset(in_a + 2 * len, 0, sizeof(float) * 2 * (size_t)(Nf - len));
        memset(in_b + 2 * len, 0, sizeof(float) * 2 * (size_t)(Nf - len));
    }
}

static void assemble_2f_row_strided(const float *outA, const float *outB, int64_t M,
                                    int64_t q_start, int64_t n_out,
                                    float fA, float fB, float f2C,
                                    float *dst, int64_t dst_stride) {
    int64_t i = 0;
    while (i < n_out) {
        int64_t qm = (q_start + i) % M;
        if (qm < 0) qm += M;
        int64_t chunk = n_out - i;
        if (qm + chunk > M) chunk = M - qm;
        int64_t t = 0;
#if VN_USE_AVX2
        __m256 vfA = _mm256_set1_ps(fA);
        __m256 vfB = _mm256_set1_ps(fB);
        __m256 vf2C = _mm256_set1_ps(f2C);
        if (dst_stride == 1) {
            for (; t + 8 <= chunk; t += 8) {
                __m256 a0 = _mm256_loadu_ps(outA + 2 * (qm + t));
                __m256 a1 = _mm256_loadu_ps(outA + 2 * (qm + t) + 8);
                __m256 alo = _mm256_permute2f128_ps(a0, a1, 0x20);
                __m256 ahi = _mm256_permute2f128_ps(a0, a1, 0x31);
                __m256 ar = _mm256_shuffle_ps(alo, ahi, 0x88);
                __m256 ai = _mm256_shuffle_ps(alo, ahi, 0xDD);

                __m256 b0 = _mm256_loadu_ps(outB + 2 * (qm + t));
                __m256 b1 = _mm256_loadu_ps(outB + 2 * (qm + t) + 8);
                __m256 blo = _mm256_permute2f128_ps(b0, b1, 0x20);
                __m256 bhi = _mm256_permute2f128_ps(b0, b1, 0x31);
                __m256 br = _mm256_shuffle_ps(blo, bhi, 0x88);
                __m256 bi = _mm256_shuffle_ps(blo, bhi, 0xDD);

                __m256 aa = _mm256_fmadd_ps(ar, ar, _mm256_mul_ps(ai, ai));
                __m256 bb = _mm256_fmadd_ps(br, br, _mm256_mul_ps(bi, bi));
                __m256 ab = _mm256_fmadd_ps(ar, br, _mm256_mul_ps(ai, bi));
                __m256 v = _mm256_fmadd_ps(vfB, aa, _mm256_fmadd_ps(vfA, bb, _mm256_mul_ps(vf2C, ab)));
                _mm256_storeu_ps(dst + i + t, v);
            }
        } else {
            float tmp[8];
            for (; t + 8 <= chunk; t += 8) {
                __m256 a0 = _mm256_loadu_ps(outA + 2 * (qm + t));
                __m256 a1 = _mm256_loadu_ps(outA + 2 * (qm + t) + 8);
                __m256 alo = _mm256_permute2f128_ps(a0, a1, 0x20);
                __m256 ahi = _mm256_permute2f128_ps(a0, a1, 0x31);
                __m256 ar = _mm256_shuffle_ps(alo, ahi, 0x88);
                __m256 ai = _mm256_shuffle_ps(alo, ahi, 0xDD);

                __m256 b0 = _mm256_loadu_ps(outB + 2 * (qm + t));
                __m256 b1 = _mm256_loadu_ps(outB + 2 * (qm + t) + 8);
                __m256 blo = _mm256_permute2f128_ps(b0, b1, 0x20);
                __m256 bhi = _mm256_permute2f128_ps(b0, b1, 0x31);
                __m256 br = _mm256_shuffle_ps(blo, bhi, 0x88);
                __m256 bi = _mm256_shuffle_ps(blo, bhi, 0xDD);

                __m256 aa = _mm256_fmadd_ps(ar, ar, _mm256_mul_ps(ai, ai));
                __m256 bb = _mm256_fmadd_ps(br, br, _mm256_mul_ps(bi, bi));
                __m256 ab = _mm256_fmadd_ps(ar, br, _mm256_mul_ps(ai, bi));
                __m256 v = _mm256_fmadd_ps(vfB, aa, _mm256_fmadd_ps(vfA, bb, _mm256_mul_ps(vf2C, ab)));
                _mm256_storeu_ps(tmp, v);
                float *dp = dst + (i + t) * dst_stride;
                dp[0 * dst_stride] = tmp[0];
                dp[1 * dst_stride] = tmp[1];
                dp[2 * dst_stride] = tmp[2];
                dp[3 * dst_stride] = tmp[3];
                dp[4 * dst_stride] = tmp[4];
                dp[5 * dst_stride] = tmp[5];
                dp[6 * dst_stride] = tmp[6];
                dp[7 * dst_stride] = tmp[7];
            }
        }
#endif
        for (; t < chunk; t++) {
            float ar = outA[2 * (qm + t) + 0], ai = outA[2 * (qm + t) + 1];
            float br = outB[2 * (qm + t) + 0], bi = outB[2 * (qm + t) + 1];
            dst[(i + t) * dst_stride] = fB * (ar * ar + ai * ai) + fA * (br * br + bi * bi) + f2C * (ar * br + ai * bi);
        }
        i += chunk;
    }
}

static void extract_complex_row_ref(const float *outA, const float *outB, int64_t Nf,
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
        float ar = outA[2 * km + 0], ai = outA[2 * km + 1];
        float br = outB[2 * km + 0], bi = outB[2 * km + 1];
        float rrf = (float)rr, rif = (float)ri;
        dst4[4 * i + 0] = ar * rrf - ai * rif;
        dst4[4 * i + 1] = ar * rif + ai * rrf;
        dst4[4 * i + 2] = br * rrf - bi * rif;
        dst4[4 * i + 3] = br * rif + bi * rrf;

        if (!phase64) {
            double tr = rr * ekr - ri * eki;
            ri = rr * eki + ri * ekr;
            rr = tr;
        }
    }
}

#ifdef VN_HAVE_FFTW

static vn_status fstat_seg_ref(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                               vn_segspectra *out, vn_counters *cnt) {
    fftwf_plan plan = NULL;
    vn_status st = vn_fft_plan_get(g->Nf, FFTW_FORWARD, &plan);
    if (st != VN_OK) return st;

    const int32_t n_seg = g->n_seg;
    const int32_t n_col = g->n_col;
    const int64_t Nf = g->Nf;
    const int64_t row_len = (int64_t)g->n_bins + 2 * (int64_t)g->pad_bins;
    const int is_complex = (spec->emit == VN_EMIT_COMPLEX);
    const size_t elem_floats = is_complex ? 4u : 1u;

    for (int32_t s = 0; s < n_seg; s++) {
        double A = 0.0, B = 0.0, C = 0.0;
        int64_t a = g->j0[s], b = g->j1[s];
        int64_t len = b - a;
        vn_segment_abc(bs, a, b, &A, &B, &C);
        out->abc[s * 3 + 0] = A;
        out->abc[s * 3 + 1] = B;
        out->abc[s * 3 + 2] = C;
        double D = A * B - C * C;
        if (is_complex) {
            out->seg_active[s] = (uint8_t)(len > 0 && (A > 0.0 || B > 0.0));
        } else {
            out->seg_active[s] = (uint8_t)(len > 0 && D > 1.0e-6 * (A * B + 1.0e-300));
        }
    }

    int64_t max_len = 0;
    for (int32_t s = 0; s < n_seg; s++) {
        int64_t len = g->j1[s] - g->j0[s];
        if (len > max_len) max_len = len;
    }
    if (max_len < 1) max_len = 1;

    uint64_t total_ffts = 0;
    uint64_t total_demod = 0;
    uint64_t total_fstat = 0;
    int oom = 0;
    int64_t total_tasks = (int64_t)n_seg * (int64_t)n_col;

    #pragma omp parallel reduction(+:total_ffts, total_demod, total_fstat) reduction(|:oom)
    {
        vn_prec_thread_init();
        fftwf_complex *in_a = fftwf_alloc_complex((size_t)Nf);
        fftwf_complex *in_b = fftwf_alloc_complex((size_t)Nf);
        fftwf_complex *out_a = fftwf_alloc_complex((size_t)Nf);
        fftwf_complex *out_b = fftwf_alloc_complex((size_t)Nf);
        float *xa_r = (float *)malloc(sizeof(float) * (size_t)max_len);
        float *xa_i = (float *)malloc(sizeof(float) * (size_t)max_len);
        float *xb_r = (float *)malloc(sizeof(float) * (size_t)max_len);
        float *xb_i = (float *)malloc(sizeof(float) * (size_t)max_len);
        float *ch_r = (float *)malloc(sizeof(float) * (size_t)max_len);
        float *ch_i = (float *)malloc(sizeof(float) * (size_t)max_len);
        if (!in_a || !in_b || !out_a || !out_b || !xa_r || !xa_i || !xb_r || !xb_i || !ch_r || !ch_i) {
            oom = 1;
        }
        int32_t cached_s = -1;

        #pragma omp for schedule(dynamic, 1)
        for (int64_t task = 0; task < total_tasks; task++) {
            if (oom) continue;
            int32_t s = (int32_t)(task / n_col);
            int32_t c = (int32_t)(task % n_col);
            float *row_base = out->data + (((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride) * elem_floats;
            if (!out->seg_active[s]) {
                memset(row_base, 0, sizeof(float) * (size_t)g->stride * elem_floats);
                continue;
            }

            int64_t a = g->j0[s], b = g->j1[s];
            int64_t len = b - a;
            if (s != cached_s) {
                load_segment_ab_ref(bs, a, len, xa_r, xa_i, xb_r, xb_i);
                cached_s = s;
            }

            double t_start = (bs->t0_gps + (double)a * bs->dt) - bs->ref_time_gps;
            double u0 = t_start - out->t_mid[s];
            double fdc = out->col_fd[c] + (out->col_fd_u ? out->col_fd_u[s] * out->col_dfd : 0.0);
            double fddc = out->col_fdd[c];
            double u_fft = g->u_fft[s];

            demod_fill_ab_ref(xa_r, xa_i, xb_r, xb_i, len, Nf, u0, bs->dt, fdc, fddc, u_fft,
                              spec->phase64, (float *)in_a, (float *)in_b, ch_r, ch_i);
            if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) {
                total_demod += (uint64_t)len;
            }

            fftwf_execute_dft(plan, in_a, out_a);
            fftwf_execute_dft(plan, in_b, out_b);
            total_ffts += 2;

            int64_t k_start = out->k0[s] - (int64_t)g->pad_bins;
            if (is_complex) {
                extract_complex_row_ref((const float *)out_a, (const float *)out_b, Nf,
                                        k_start, row_len, g->df_out, u0, u_fft, spec->phase64, row_base);
            } else {
                double A = out->abc[s * 3 + 0];
                double B = out->abc[s * 3 + 1];
                double C = out->abc[s * 3 + 2];
                double D = A * B - C * C;
                float fA = (float)(2.0 * A / D);
                float fB = (float)(2.0 * B / D);
                float f2C = (float)(-4.0 * C / D);
                assemble_2f_row_strided((const float *)out_a, (const float *)out_b, Nf,
                                        k_start, row_len, fA, fB, f2C, row_base, 1);
                total_fstat += (uint64_t)row_len;
            }
            if (g->stride > row_len) {
                memset(row_base + (size_t)row_len * elem_floats, 0,
                       sizeof(float) * (size_t)(g->stride - row_len) * elem_floats);
            }
        }

        if (in_a) fftwf_free(in_a);
        if (in_b) fftwf_free(in_b);
        if (out_a) fftwf_free(out_a);
        if (out_b) fftwf_free(out_b);
        free(xa_r); free(xa_i); free(xb_r); free(xb_i); free(ch_r); free(ch_i);
    }

    if (oom) return VN_ENOMEM;
    if (total_ffts > 0) {
        st = vn_count_fft(cnt, Nf, total_ffts);
        if (st != VN_OK) return st;
    }
    vn_count(cnt, VN_U_DEMOD_SAMPLE, total_demod);
    vn_count(cnt, VN_U_FSTAT_BIN, total_fstat);
    return VN_OK;
}

/* ========================== Fast EXACT implementation (impl == 0) ========================== */

static void load_segment_ab_fast(const vn_bandseries *bs, int64_t a, int64_t len,
                                 float *buf_ar, float *buf_ai, float *buf_br, float *buf_bi,
                                 const float **xa_r_p, const float **xa_i_p,
                                 const float **xb_r_p, const float **xb_i_p) {
    if (bs->n_det == 1 && bs->n_chan == 2 && vn_bs_range_valid_state(bs, 0, a, len) == 1) {
        *xa_r_p = vn_bs_re(bs, 0, 0) + a;
        *xa_i_p = vn_bs_im(bs, 0, 0) + a;
        *xb_r_p = vn_bs_re(bs, 0, 1) + a;
        *xb_i_p = vn_bs_im(bs, 0, 1) + a;
        return;
    }
    if (bs->n_det == 2 &&
        vn_bs_range_valid_state(bs, 0, a, len) == 1 &&
        vn_bs_range_valid_state(bs, 1, a, len) == 1) {
        if (bs->n_chan == 2) {
            const float *ar0 = vn_bs_re(bs, 0, 0) + a, *ai0 = vn_bs_im(bs, 0, 0) + a;
            const float *br0 = vn_bs_re(bs, 0, 1) + a, *bi0 = vn_bs_im(bs, 0, 1) + a;
            const float *ar1 = vn_bs_re(bs, 1, 0) + a, *ai1 = vn_bs_im(bs, 1, 0) + a;
            const float *br1 = vn_bs_re(bs, 1, 1) + a, *bi1 = vn_bs_im(bs, 1, 1) + a;
            int64_t j = 0;
#if VN_USE_AVX2
            for (; j + 8 <= len; j += 8) {
                _mm256_storeu_ps(buf_ar + j, _mm256_add_ps(_mm256_loadu_ps(ar0 + j), _mm256_loadu_ps(ar1 + j)));
                _mm256_storeu_ps(buf_ai + j, _mm256_add_ps(_mm256_loadu_ps(ai0 + j), _mm256_loadu_ps(ai1 + j)));
                _mm256_storeu_ps(buf_br + j, _mm256_add_ps(_mm256_loadu_ps(br0 + j), _mm256_loadu_ps(br1 + j)));
                _mm256_storeu_ps(buf_bi + j, _mm256_add_ps(_mm256_loadu_ps(bi0 + j), _mm256_loadu_ps(bi1 + j)));
            }
#endif
            for (; j < len; j++) {
                buf_ar[j] = ar0[j] + ar1[j]; buf_ai[j] = ai0[j] + ai1[j];
                buf_br[j] = br0[j] + br1[j]; buf_bi[j] = bi0[j] + bi1[j];
            }
        } else {
            const float *zr0 = vn_bs_re(bs, 0, 0) + a, *zi0 = vn_bs_im(bs, 0, 0) + a;
            const float *wa0 = vn_bs_wa(bs, 0) + a,    *wb0 = vn_bs_wb(bs, 0) + a;
            const float *zr1 = vn_bs_re(bs, 1, 0) + a, *zi1 = vn_bs_im(bs, 1, 0) + a;
            const float *wa1 = vn_bs_wa(bs, 1) + a,    *wb1 = vn_bs_wb(bs, 1) + a;
            int64_t j = 0;
#if VN_USE_AVX2
            for (; j + 8 <= len; j += 8) {
                __m256 r0 = _mm256_loadu_ps(zr0 + j), i0 = _mm256_loadu_ps(zi0 + j);
                __m256 a0 = _mm256_loadu_ps(wa0 + j), b0 = _mm256_loadu_ps(wb0 + j);
                __m256 r1 = _mm256_loadu_ps(zr1 + j), i1 = _mm256_loadu_ps(zi1 + j);
                __m256 a1 = _mm256_loadu_ps(wa1 + j), b1 = _mm256_loadu_ps(wb1 + j);
                _mm256_storeu_ps(buf_ar + j, _mm256_fmadd_ps(a1, r1, _mm256_mul_ps(a0, r0)));
                _mm256_storeu_ps(buf_ai + j, _mm256_fmadd_ps(a1, i1, _mm256_mul_ps(a0, i0)));
                _mm256_storeu_ps(buf_br + j, _mm256_fmadd_ps(b1, r1, _mm256_mul_ps(b0, r0)));
                _mm256_storeu_ps(buf_bi + j, _mm256_fmadd_ps(b1, i1, _mm256_mul_ps(b0, i0)));
            }
#endif
            for (; j < len; j++) {
                buf_ar[j] = wa0[j] * zr0[j] + wa1[j] * zr1[j];
                buf_ai[j] = wa0[j] * zi0[j] + wa1[j] * zi1[j];
                buf_br[j] = wb0[j] * zr0[j] + wb1[j] * zr1[j];
                buf_bi[j] = wb0[j] * zi0[j] + wb1[j] * zi1[j];
            }
        }
        *xa_r_p = buf_ar; *xa_i_p = buf_ai;
        *xb_r_p = buf_br; *xb_i_p = buf_bi;
        return;
    }

    int initialized = 0;
    const int64_t n_words = bs->valid ? ((bs->n_samp + 63) / 64) : 0;

    for (int32_t d = 0; d < bs->n_det; d++) {
        int vstate = vn_bs_range_valid_state(bs, d, a, len);
        if (vstate == 0) continue;

        if (bs->n_chan == 2) {
            const float *ar = vn_bs_re(bs, d, 0) + a;
            const float *ai = vn_bs_im(bs, d, 0) + a;
            const float *br = vn_bs_re(bs, d, 1) + a;
            const float *bi = vn_bs_im(bs, d, 1) + a;
            if (vstate == 1) {
                if (!initialized) {
                    memcpy(buf_ar, ar, sizeof(float) * (size_t)len);
                    memcpy(buf_ai, ai, sizeof(float) * (size_t)len);
                    memcpy(buf_br, br, sizeof(float) * (size_t)len);
                    memcpy(buf_bi, bi, sizeof(float) * (size_t)len);
                    initialized = 1;
                } else {
                    int64_t j = 0;
#if VN_USE_AVX2
                    for (; j + 8 <= len; j += 8) {
                        _mm256_storeu_ps(buf_ar + j, _mm256_add_ps(_mm256_loadu_ps(buf_ar + j), _mm256_loadu_ps(ar + j)));
                        _mm256_storeu_ps(buf_ai + j, _mm256_add_ps(_mm256_loadu_ps(buf_ai + j), _mm256_loadu_ps(ai + j)));
                        _mm256_storeu_ps(buf_br + j, _mm256_add_ps(_mm256_loadu_ps(buf_br + j), _mm256_loadu_ps(br + j)));
                        _mm256_storeu_ps(buf_bi + j, _mm256_add_ps(_mm256_loadu_ps(buf_bi + j), _mm256_loadu_ps(bi + j)));
                    }
#endif
                    for (; j < len; j++) {
                        buf_ar[j] += ar[j]; buf_ai[j] += ai[j];
                        buf_br[j] += br[j]; buf_bi[j] += bi[j];
                    }
                }
            } else {
                if (!initialized) {
                    memset(buf_ar, 0, sizeof(float) * (size_t)len);
                    memset(buf_ai, 0, sizeof(float) * (size_t)len);
                    memset(buf_br, 0, sizeof(float) * (size_t)len);
                    memset(buf_bi, 0, sizeof(float) * (size_t)len);
                    initialized = 1;
                }
                const uint64_t *vrow = bs->valid + (size_t)d * (size_t)n_words;
                int64_t j = 0;
                while (j < len) {
                    int64_t pos = a + j;
                    int64_t wi = pos >> 6;
                    int bit = (int)(pos & 63);
                    int64_t rem = len - j;
                    int64_t take = 64 - bit;
                    if (take > rem) take = rem;
                    uint64_t w = vrow[wi] >> bit;
                    if (take < 64) w &= (1ULL << take) - 1ULL;
                    if (w == 0ULL) { j += take; continue; }
                    if (take == 64 && w == ~0ULL) {
                        int64_t k = 0;
#if VN_USE_AVX2
                        for (; k < 64; k += 8) {
                            _mm256_storeu_ps(buf_ar + j + k, _mm256_add_ps(_mm256_loadu_ps(buf_ar + j + k), _mm256_loadu_ps(ar + j + k)));
                            _mm256_storeu_ps(buf_ai + j + k, _mm256_add_ps(_mm256_loadu_ps(buf_ai + j + k), _mm256_loadu_ps(ai + j + k)));
                            _mm256_storeu_ps(buf_br + j + k, _mm256_add_ps(_mm256_loadu_ps(buf_br + j + k), _mm256_loadu_ps(br + j + k)));
                            _mm256_storeu_ps(buf_bi + j + k, _mm256_add_ps(_mm256_loadu_ps(buf_bi + j + k), _mm256_loadu_ps(bi + j + k)));
                        }
#else
                        for (; k < 64; k++) {
                            buf_ar[j + k] += ar[j + k]; buf_ai[j + k] += ai[j + k];
                            buf_br[j + k] += br[j + k]; buf_bi[j + k] += bi[j + k];
                        }
#endif
                    } else {
                        while (w) {
                            int b0 = __builtin_ctzll(w);
                            int64_t idx = j + b0;
                            buf_ar[idx] += ar[idx]; buf_ai[idx] += ai[idx];
                            buf_br[idx] += br[idx]; buf_bi[idx] += bi[idx];
                            w &= w - 1ULL;
                        }
                    }
                    j += take;
                }
            }
        } else {
            const float *zr = vn_bs_re(bs, d, 0) + a;
            const float *zi = vn_bs_im(bs, d, 0) + a;
            const float *wa = vn_bs_wa(bs, d) + a;
            const float *wb = vn_bs_wb(bs, d) + a;
            if (!initialized) {
                memset(buf_ar, 0, sizeof(float) * (size_t)len);
                memset(buf_ai, 0, sizeof(float) * (size_t)len);
                memset(buf_br, 0, sizeof(float) * (size_t)len);
                memset(buf_bi, 0, sizeof(float) * (size_t)len);
                initialized = 1;
            }
            if (vstate == 1) {
                int64_t j = 0;
#if VN_USE_AVX2
                for (; j + 8 <= len; j += 8) {
                    __m256 vr = _mm256_loadu_ps(zr + j), vi = _mm256_loadu_ps(zi + j);
                    __m256 va = _mm256_loadu_ps(wa + j), vb = _mm256_loadu_ps(wb + j);
                    _mm256_storeu_ps(buf_ar + j, _mm256_fmadd_ps(va, vr, _mm256_loadu_ps(buf_ar + j)));
                    _mm256_storeu_ps(buf_ai + j, _mm256_fmadd_ps(va, vi, _mm256_loadu_ps(buf_ai + j)));
                    _mm256_storeu_ps(buf_br + j, _mm256_fmadd_ps(vb, vr, _mm256_loadu_ps(buf_br + j)));
                    _mm256_storeu_ps(buf_bi + j, _mm256_fmadd_ps(vb, vi, _mm256_loadu_ps(buf_bi + j)));
                }
#endif
                for (; j < len; j++) {
                    float aw = wa[j], bw = wb[j];
                    buf_ar[j] += aw * zr[j]; buf_ai[j] += aw * zi[j];
                    buf_br[j] += bw * zr[j]; buf_bi[j] += bw * zi[j];
                }
            } else {
                const uint64_t *vrow = bs->valid + (size_t)d * (size_t)n_words;
                int64_t j = 0;
                while (j < len) {
                    int64_t pos = a + j;
                    int64_t wi = pos >> 6;
                    int bit = (int)(pos & 63);
                    int64_t rem = len - j;
                    int64_t take = 64 - bit;
                    if (take > rem) take = rem;
                    uint64_t w = vrow[wi] >> bit;
                    if (take < 64) w &= (1ULL << take) - 1ULL;
                    if (w == 0ULL) { j += take; continue; }
                    if (take == 64 && w == ~0ULL) {
                        int64_t k = 0;
#if VN_USE_AVX2
                        for (; k < 64; k += 8) {
                            __m256 vr = _mm256_loadu_ps(zr + j + k), vi = _mm256_loadu_ps(zi + j + k);
                            __m256 va = _mm256_loadu_ps(wa + j + k), vb = _mm256_loadu_ps(wb + j + k);
                            _mm256_storeu_ps(buf_ar + j + k, _mm256_fmadd_ps(va, vr, _mm256_loadu_ps(buf_ar + j + k)));
                            _mm256_storeu_ps(buf_ai + j + k, _mm256_fmadd_ps(va, vi, _mm256_loadu_ps(buf_ai + j + k)));
                            _mm256_storeu_ps(buf_br + j + k, _mm256_fmadd_ps(vb, vr, _mm256_loadu_ps(buf_br + j + k)));
                            _mm256_storeu_ps(buf_bi + j + k, _mm256_fmadd_ps(vb, vi, _mm256_loadu_ps(buf_bi + j + k)));
                        }
#else
                        for (; k < 64; k++) {
                            float aw = wa[j + k], bw = wb[j + k];
                            buf_ar[j + k] += aw * zr[j + k]; buf_ai[j + k] += aw * zi[j + k];
                            buf_br[j + k] += bw * zr[j + k]; buf_bi[j + k] += bw * zi[j + k];
                        }
#endif
                    } else {
                        while (w) {
                            int b0 = __builtin_ctzll(w);
                            int64_t idx = j + b0;
                            float aw = wa[idx], bw = wb[idx];
                            buf_ar[idx] += aw * zr[idx]; buf_ai[idx] += aw * zi[idx];
                            buf_br[idx] += bw * zr[idx]; buf_bi[idx] += bw * zi[idx];
                            w &= w - 1ULL;
                        }
                    }
                    j += take;
                }
            }
        }
    }

    if (!initialized) {
        memset(buf_ar, 0, sizeof(float) * (size_t)len);
        memset(buf_ai, 0, sizeof(float) * (size_t)len);
        memset(buf_br, 0, sizeof(float) * (size_t)len);
        memset(buf_bi, 0, sizeof(float) * (size_t)len);
    }
    *xa_r_p = buf_ar;
    *xa_i_p = buf_ai;
    *xb_r_p = buf_br;
    *xb_i_p = buf_bi;
}

/* Multiply interleaved in[0..len-1] in-place by W1[j] = exp(-2 pi i j / Nf) using register-stepped phasors
 * (zero heap allocation, zero W1 table memory traffic, fp64 block stepping with periodic re-anchor). */
static void mul_single_inplace_w1_reg(float *in, int64_t len, int64_t Nf) {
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

/* Multiply interleaved in_a[0..len-1] and in_b[0..len-1] in-place by W1[j] = exp(-2 pi i j / Nf). */
static void mul_ab_inplace_w1_reg(float *in_a, float *in_b, int64_t len, int64_t Nf) {
    const double slope = -1.0 / (double)Nf;
    double d1_cyc = slope; d1_cyc -= floor(d1_cyc);
    const double d1r = cos(VN_TWO_PI * d1_cyc), d1i = sin(VN_TWO_PI * d1_cyc);
#if VN_USE_AVX2
    enum { W1_BLK = 64 };
    double d4_cyc = 4.0 * slope; d4_cyc -= floor(d4_cyc);
    const __m256 vs4r = _mm256_set1_ps((float)cos(VN_TWO_PI * d4_cyc));
    const __m256 vs4i = _mm256_set1_ps((float)sin(VN_TWO_PI * d4_cyc));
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
        __m256 wr = _mm256_fnmadd_ps(vb0i, vli, _mm256_mul_ps(vb0r, vlr));
        __m256 wi = _mm256_fmadd_ps(vb0i, vlr, _mm256_mul_ps(vb0r, vli));

        int64_t j = j0;
        for (; j + 4 <= j1; j += 4) {
            __m256 va = _mm256_loadu_ps(in_a + 2 * j);
            __m256 vas = _mm256_shuffle_ps(va, va, 0xB1);
            _mm256_storeu_ps(in_a + 2 * j, _mm256_fmaddsub_ps(va, wr, _mm256_mul_ps(vas, wi)));
            __m256 vb = _mm256_loadu_ps(in_b + 2 * j);
            __m256 vbs = _mm256_shuffle_ps(vb, vb, 0xB1);
            _mm256_storeu_ps(in_b + 2 * j, _mm256_fmaddsub_ps(vb, wr, _mm256_mul_ps(vbs, wi)));
            __m256 nwr = _mm256_fnmadd_ps(wi, vs4i, _mm256_mul_ps(wr, vs4r));
            __m256 nwi = _mm256_fmadd_ps(wi, vs4r, _mm256_mul_ps(wr, vs4i));
            wr = nwr; wi = nwi;
        }
        if (j < j1) {
            double ct = slope * (double)j; ct -= floor(ct);
            double cr = cos(VN_TWO_PI * ct), ci = sin(VN_TWO_PI * ct);
            for (; j < j1; j++) {
                float wrf = (float)cr, wif = (float)ci;
                float ar = in_a[2 * j + 0], ai = in_a[2 * j + 1];
                in_a[2 * j + 0] = ar * wrf - ai * wif;
                in_a[2 * j + 1] = ar * wif + ai * wrf;
                float br = in_b[2 * j + 0], bi = in_b[2 * j + 1];
                in_b[2 * j + 0] = br * wrf - bi * wif;
                in_b[2 * j + 1] = br * wif + bi * wrf;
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
        float wrf = (float)cr, wif = (float)ci;
        float ar = in_a[2 * j + 0], ai = in_a[2 * j + 1];
        in_a[2 * j + 0] = ar * wrf - ai * wif;
        in_a[2 * j + 1] = ar * wif + ai * wrf;
        float br = in_b[2 * j + 0], bi = in_b[2 * j + 1];
        in_b[2 * j + 0] = br * wrf - bi * wif;
        in_b[2 * j + 1] = br * wif + bi * wrf;
        double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
    }
#endif
}

/* Direct demodulation from split (xa, xb) into interleaved (in_a, in_b)[0..M-1] (len <= M), zero-padding [len, M).
 * When phase64 != 0, evaluates linear/quadratic/cubic phases in fp64 (4-wide AVX2 or scalar, re-anchored every 64). */
static void demod_interleaved_ab_fast(const float *xa_r, const float *xa_i, const float *xb_r, const float *xb_i,
                                      int64_t len, int64_t M, int64_t Nf, double u0, double dt,
                                      double fd, double fdd, double u_fft, int phase64,
                                      float *in_a, float *in_b) {
    if (fd == 0.0 && fdd == 0.0 && u_fft == 0.0) {
        int64_t j = 0;
#if VN_USE_AVX2
        for (; j + 8 <= len; j += 8) {
            __m256 ar = _mm256_loadu_ps(xa_r + j), ai = _mm256_loadu_ps(xa_i + j);
            __m256 br = _mm256_loadu_ps(xb_r + j), bi = _mm256_loadu_ps(xb_i + j);
            __m256 alo = _mm256_unpacklo_ps(ar, ai), ahi = _mm256_unpackhi_ps(ar, ai);
            __m256 blo = _mm256_unpacklo_ps(br, bi), bhi = _mm256_unpackhi_ps(br, bi);
            _mm256_storeu_ps(in_a + 2 * j,     _mm256_permute2f128_ps(alo, ahi, 0x20));
            _mm256_storeu_ps(in_a + 2 * j + 8, _mm256_permute2f128_ps(alo, ahi, 0x31));
            _mm256_storeu_ps(in_b + 2 * j,     _mm256_permute2f128_ps(blo, bhi, 0x20));
            _mm256_storeu_ps(in_b + 2 * j + 8, _mm256_permute2f128_ps(blo, bhi, 0x31));
        }
#endif
        for (; j < len; j++) {
            in_a[2 * j + 0] = xa_r[j]; in_a[2 * j + 1] = xa_i[j];
            in_b[2 * j + 0] = xb_r[j]; in_b[2 * j + 1] = xb_i[j];
        }
    } else if (phase64 && fd == 0.0 && fdd == 0.0) {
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
        for (int64_t j0 = 0; j0 < len; j0 += P64_BLK) {
            int64_t j1 = (j0 + P64_BLK < len) ? (j0 + P64_BLK) : len;
            double c0 = slope * (double)j0; c0 -= floor(c0);
            __m256d vb0r = _mm256_set1_pd(cos(VN_TWO_PI * c0));
            __m256d vb0i = _mm256_set1_pd(sin(VN_TWO_PI * c0));
            __m256d wr = _mm256_fnmadd_pd(vb0i, vli, _mm256_mul_pd(vb0r, vlr));
            __m256d wi = _mm256_fmadd_pd(vb0i, vlr, _mm256_mul_pd(vb0r, vli));
            int64_t j = j0;
            for (; j + 4 <= j1; j += 4) {
                __m128 crf = _mm256_cvtpd_ps(wr), cif = _mm256_cvtpd_ps(wi);
                __m128 ar = _mm_loadu_ps(xa_r + j), ai = _mm_loadu_ps(xa_i + j);
                __m128 br = _mm_loadu_ps(xb_r + j), bi = _mm_loadu_ps(xb_i + j);
                __m128 yar = _mm_fnmadd_ps(ai, cif, _mm_mul_ps(ar, crf));
                __m128 yai = _mm_fmadd_ps(ai, crf, _mm_mul_ps(ar, cif));
                __m128 ybr = _mm_fnmadd_ps(bi, cif, _mm_mul_ps(br, crf));
                __m128 ybi = _mm_fmadd_ps(bi, crf, _mm_mul_ps(br, cif));
                _mm_storeu_ps(in_a + 2 * j + 0, _mm_unpacklo_ps(yar, yai));
                _mm_storeu_ps(in_a + 2 * j + 4, _mm_unpackhi_ps(yar, yai));
                _mm_storeu_ps(in_b + 2 * j + 0, _mm_unpacklo_ps(ybr, ybi));
                _mm_storeu_ps(in_b + 2 * j + 4, _mm_unpackhi_ps(ybr, ybi));
                __m256d nwr = _mm256_fnmadd_pd(wi, vs4i, _mm256_mul_pd(wr, vs4r));
                __m256d nwi = _mm256_fmadd_pd(wi, vs4r, _mm256_mul_pd(wr, vs4i));
                wr = nwr; wi = nwi;
            }
            if (j < j1) {
                double ct = slope * (double)j; ct -= floor(ct);
                double cr = cos(VN_TWO_PI * ct), ci = sin(VN_TWO_PI * ct);
                for (; j < j1; j++) {
                    float crf = (float)cr, cif = (float)ci;
                    float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
                    in_a[2 * j + 0] = ar * crf - ai * cif; in_a[2 * j + 1] = ar * cif + ai * crf;
                    in_b[2 * j + 0] = br * crf - bi * cif; in_b[2 * j + 1] = br * cif + bi * crf;
                    double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
                }
            }
        }
#else
        double cr = 1.0, ci = 0.0;
        for (int64_t j = 0; j < len; j++) {
            if ((j & 63) == 0) {
                double ct = slope * (double)j; ct -= floor(ct);
                cr = cos(VN_TWO_PI * ct); ci = sin(VN_TWO_PI * ct);
            }
            float crf = (float)cr, cif = (float)ci;
            float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
            in_a[2 * j + 0] = ar * crf - ai * cif; in_a[2 * j + 1] = ar * cif + ai * crf;
            in_b[2 * j + 0] = br * crf - bi * cif; in_b[2 * j + 1] = br * cif + bi * crf;
            double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
        }
#endif
    } else if (phase64 && fdd == 0.0) {
        const double invNf = 1.0 / (double)Nf;
        double d2_1_cyc = -fd * dt * dt; d2_1_cyc -= floor(d2_1_cyc);
        const double d2_1r = cos(VN_TWO_PI * d2_1_cyc), d2_1i = sin(VN_TWO_PI * d2_1_cyc);
#if VN_USE_AVX2
        enum { P64_QBLK = 64 };
        double d2_4_cyc = -4.0 * fd * dt * dt; d2_4_cyc -= floor(d2_4_cyc);
        const double d2_4r = cos(VN_TWO_PI * d2_4_cyc), d2_4i = sin(VN_TWO_PI * d2_4_cyc);
        double d2_6_cyc = -6.0 * fd * dt * dt; d2_6_cyc -= floor(d2_6_cyc);
        const double d2_6r = cos(VN_TWO_PI * d2_6_cyc), d2_6i = sin(VN_TWO_PI * d2_6_cyc);
        double d2_16_cyc = -16.0 * fd * dt * dt; d2_16_cyc -= floor(d2_16_cyc);
        const __m256d ve2r = _mm256_set1_pd(cos(VN_TWO_PI * d2_16_cyc));
        const __m256d ve2i = _mm256_set1_pd(sin(VN_TWO_PI * d2_16_cyc));
        for (int64_t j0 = 0; j0 < len; j0 += P64_QBLK) {
            int64_t j1 = (j0 + P64_QBLK < len) ? (j0 + P64_QBLK) : len;
            double u = u0 + (double)j0 * dt;
            double cyc = -0.5 * fd * u * u - u_fft * (double)j0 * invNf; cyc -= floor(cyc);
            double zr = cos(VN_TWO_PI * cyc), zi = sin(VN_TWO_PI * cyc);
            double d1_1 = -fd * dt * (u + 0.5 * dt) - u_fft * invNf; d1_1 -= floor(d1_1);
            double e1r = cos(VN_TWO_PI * d1_1), e1i = sin(VN_TWO_PI * d1_1);
            if (j0 + 4 <= j1) {
                double p2r = e1r * e1r - e1i * e1i, p2i = 2.0 * e1r * e1i;
                double p4r = p2r * p2r - p2i * p2i, p4i = 2.0 * p2r * p2i;
                double e1_4r = p4r * d2_6r - p4i * d2_6i, e1_4i = p4r * d2_6i + p4i * d2_6r;
                double zr4[4], zi4[4], er4[4], ei4[4];
                double czr = zr, czi = zi, cd1r = e1r, cd1i = e1i, ce4r = e1_4r, ce4i = e1_4i;
                for (int l = 0; l < 4; l++) {
                    zr4[l] = czr; zi4[l] = czi; er4[l] = ce4r; ei4[l] = ce4i;
                    double tr = czr * cd1r - czi * cd1i; czi = czr * cd1i + czi * cd1r; czr = tr;
                    tr = cd1r * d2_1r - cd1i * d2_1i; cd1i = cd1r * d2_1i + cd1i * d2_1r; cd1r = tr;
                    tr = ce4r * d2_4r - ce4i * d2_4i; ce4i = ce4r * d2_4i + ce4i * d2_4r; ce4r = tr;
                }
                __m256d vzr = _mm256_loadu_pd(zr4), vzi = _mm256_loadu_pd(zi4);
                __m256d ve1r = _mm256_loadu_pd(er4), ve1i = _mm256_loadu_pd(ei4);
                int64_t j = j0;
                for (; j + 4 <= j1; j += 4) {
                    __m128 crf = _mm256_cvtpd_ps(vzr), cif = _mm256_cvtpd_ps(vzi);
                    __m128 ar = _mm_loadu_ps(xa_r + j), ai = _mm_loadu_ps(xa_i + j);
                    __m128 br = _mm_loadu_ps(xb_r + j), bi = _mm_loadu_ps(xb_i + j);
                    __m128 yar = _mm_fnmadd_ps(ai, cif, _mm_mul_ps(ar, crf));
                    __m128 yai = _mm_fmadd_ps(ai, crf, _mm_mul_ps(ar, cif));
                    __m128 ybr = _mm_fnmadd_ps(bi, cif, _mm_mul_ps(br, crf));
                    __m128 ybi = _mm_fmadd_ps(bi, crf, _mm_mul_ps(br, cif));
                    _mm_storeu_ps(in_a + 2 * j + 0, _mm_unpacklo_ps(yar, yai));
                    _mm_storeu_ps(in_a + 2 * j + 4, _mm_unpackhi_ps(yar, yai));
                    _mm_storeu_ps(in_b + 2 * j + 0, _mm_unpacklo_ps(ybr, ybi));
                    _mm_storeu_ps(in_b + 2 * j + 4, _mm_unpackhi_ps(ybr, ybi));
                    __m256d nzr = _mm256_fnmadd_pd(vzi, ve1i, _mm256_mul_pd(vzr, ve1r));
                    __m256d nzi = _mm256_fmadd_pd(vzi, ve1r, _mm256_mul_pd(vzr, ve1i));
                    vzr = nzr; vzi = nzi;
                    __m256d ner = _mm256_fnmadd_pd(ve1i, ve2i, _mm256_mul_pd(ve1r, ve2r));
                    __m256d nei = _mm256_fmadd_pd(ve1i, ve2r, _mm256_mul_pd(ve1r, ve2i));
                    ve1r = ner; ve1i = nei;
                }
                if (j < j1) {
                    double ut = u0 + (double)j * dt;
                    double ct = -0.5 * fd * ut * ut - u_fft * (double)j * invNf; ct -= floor(ct);
                    double tzr = cos(VN_TWO_PI * ct), tzi = sin(VN_TWO_PI * ct);
                    double td1 = -fd * dt * (ut + 0.5 * dt) - u_fft * invNf; td1 -= floor(td1);
                    double te1r = cos(VN_TWO_PI * td1), te1i = sin(VN_TWO_PI * td1);
                    for (; j < j1; j++) {
                        float crf = (float)tzr, cif = (float)tzi;
                        float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
                        in_a[2 * j + 0] = ar * crf - ai * cif; in_a[2 * j + 1] = ar * cif + ai * crf;
                        in_b[2 * j + 0] = br * crf - bi * cif; in_b[2 * j + 1] = br * cif + bi * crf;
                        double tr = tzr * te1r - tzi * te1i; tzi = tzr * te1i + tzi * te1r; tzr = tr;
                        tr = te1r * d2_1r - te1i * d2_1i; te1i = te1r * d2_1i + te1i * d2_1r; te1r = tr;
                    }
                }
            } else {
                for (int64_t j = j0; j < j1; j++) {
                    float crf = (float)zr, cif = (float)zi;
                    float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
                    in_a[2 * j + 0] = ar * crf - ai * cif; in_a[2 * j + 1] = ar * cif + ai * crf;
                    in_b[2 * j + 0] = br * crf - bi * cif; in_b[2 * j + 1] = br * cif + bi * crf;
                    double tr = zr * e1r - zi * e1i; zi = zr * e1i + zi * e1r; zr = tr;
                    tr = e1r * d2_1r - e1i * d2_1i; e1i = e1r * d2_1i + e1i * d2_1r; e1r = tr;
                }
            }
        }
#else
        double zr = 1.0, zi = 0.0, e1r = 1.0, e1i = 0.0;
        for (int64_t j = 0; j < len; j++) {
            if ((j & 63) == 0) {
                double u = u0 + (double)j * dt;
                double cyc = -0.5 * fd * u * u - u_fft * (double)j * invNf; cyc -= floor(cyc);
                double d1 = -fd * dt * (u + 0.5 * dt) - u_fft * invNf; d1 -= floor(d1);
                zr = cos(VN_TWO_PI * cyc); zi = sin(VN_TWO_PI * cyc);
                e1r = cos(VN_TWO_PI * d1); e1i = sin(VN_TWO_PI * d1);
            }
            float crf = (float)zr, cif = (float)zi;
            float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
            in_a[2 * j + 0] = ar * crf - ai * cif; in_a[2 * j + 1] = ar * cif + ai * crf;
            in_b[2 * j + 0] = br * crf - bi * cif; in_b[2 * j + 1] = br * cif + bi * crf;
            double tr = zr * e1r - zi * e1i; zi = zr * e1i + zi * e1r; zr = tr;
            tr = e1r * d2_1r - e1i * d2_1i; e1i = e1r * d2_1i + e1i * d2_1r; e1r = tr;
        }
#endif
    } else if (fd == 0.0 && fdd == 0.0) {
        const double slope = -u_fft / (double)Nf;
        double d1_cyc = slope - floor(slope);
        const double d1r = cos(VN_TWO_PI * d1_cyc), d1i = sin(VN_TWO_PI * d1_cyc);
#if VN_USE_AVX2
        enum { LIN_BLK = 256 };
        double d8_cyc = 8.0 * slope; d8_cyc -= floor(d8_cyc);
        const __m256 vo8r = _mm256_set1_ps((float)cos(VN_TWO_PI * d8_cyc));
        const __m256 vo8i = _mm256_set1_ps((float)sin(VN_TWO_PI * d8_cyc));
        double d16_cyc = 16.0 * slope; d16_cyc -= floor(d16_cyc);
        const __m256 vs16r = _mm256_set1_ps((float)cos(VN_TWO_PI * d16_cyc));
        const __m256 vs16i = _mm256_set1_ps((float)sin(VN_TWO_PI * d16_cyc));
        double db_cyc = (double)LIN_BLK * slope; db_cyc -= floor(db_cyc);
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
        const int do_nt_in = (M >= 4194304 && ((((uintptr_t)in_a) & 31u) == 0u) && ((((uintptr_t)in_b) & 31u) == 0u));
        for (int64_t j0 = 0; j0 < len; j0 += LIN_BLK) {
            int64_t j1 = (j0 + LIN_BLK < len) ? (j0 + LIN_BLK) : len;
            if ((j0 & 4095) == 0) {
                double c0 = slope * (double)j0; c0 -= floor(c0);
                zr = cos(VN_TWO_PI * c0); zi = sin(VN_TWO_PI * c0);
            }
            __m256 b0r = _mm256_set1_ps((float)zr), b0i = _mm256_set1_ps((float)zi);
            {
                double tr = zr * dbr - zi * dbi; zi = zr * dbi + zi * dbr; zr = tr;
            }
            __m256 vzr0 = _mm256_fnmadd_ps(b0i, vli, _mm256_mul_ps(b0r, vlr));
            __m256 vzi0 = _mm256_fmadd_ps(b0i, vlr, _mm256_mul_ps(b0r, vli));
            __m256 vzr1 = _mm256_fnmadd_ps(vzi0, vo8i, _mm256_mul_ps(vzr0, vo8r));
            __m256 vzi1 = _mm256_fmadd_ps(vzi0, vo8r, _mm256_mul_ps(vzr0, vo8i));
            int64_t j = j0;
            if (do_nt_in) {
                for (; j + 16 <= j1; j += 16) {
                    __m256 ar0 = _mm256_loadu_ps(xa_r + j), ai0 = _mm256_loadu_ps(xa_i + j);
                    __m256 br0 = _mm256_loadu_ps(xb_r + j), bi0 = _mm256_loadu_ps(xb_i + j);
                    __m256 yar0 = _mm256_fnmadd_ps(ai0, vzi0, _mm256_mul_ps(ar0, vzr0));
                    __m256 yai0 = _mm256_fmadd_ps(ai0, vzr0, _mm256_mul_ps(ar0, vzi0));
                    __m256 ybr0 = _mm256_fnmadd_ps(bi0, vzi0, _mm256_mul_ps(br0, vzr0));
                    __m256 ybi0 = _mm256_fmadd_ps(bi0, vzr0, _mm256_mul_ps(br0, vzi0));
                    __m256 alo0 = _mm256_unpacklo_ps(yar0, yai0), ahi0 = _mm256_unpackhi_ps(yar0, yai0);
                    __m256 blo0 = _mm256_unpacklo_ps(ybr0, ybi0), bhi0 = _mm256_unpackhi_ps(ybr0, ybi0);
                    _mm256_stream_ps(in_a + 2 * j,     _mm256_permute2f128_ps(alo0, ahi0, 0x20));
                    _mm256_stream_ps(in_a + 2 * j + 8, _mm256_permute2f128_ps(alo0, ahi0, 0x31));
                    _mm256_stream_ps(in_b + 2 * j,     _mm256_permute2f128_ps(blo0, bhi0, 0x20));
                    _mm256_stream_ps(in_b + 2 * j + 8, _mm256_permute2f128_ps(blo0, bhi0, 0x31));

                    __m256 ar1 = _mm256_loadu_ps(xa_r + j + 8), ai1 = _mm256_loadu_ps(xa_i + j + 8);
                    __m256 br1 = _mm256_loadu_ps(xb_r + j + 8), bi1 = _mm256_loadu_ps(xb_i + j + 8);
                    __m256 yar1 = _mm256_fnmadd_ps(ai1, vzi1, _mm256_mul_ps(ar1, vzr1));
                    __m256 yai1 = _mm256_fmadd_ps(ai1, vzr1, _mm256_mul_ps(ar1, vzi1));
                    __m256 ybr1 = _mm256_fnmadd_ps(bi1, vzi1, _mm256_mul_ps(br1, vzr1));
                    __m256 ybi1 = _mm256_fmadd_ps(bi1, vzr1, _mm256_mul_ps(br1, vzi1));
                    __m256 alo1 = _mm256_unpacklo_ps(yar1, yai1), ahi1 = _mm256_unpackhi_ps(yar1, yai1);
                    __m256 blo1 = _mm256_unpacklo_ps(ybr1, ybi1), bhi1 = _mm256_unpackhi_ps(ybr1, ybi1);
                    _mm256_stream_ps(in_a + 2 * j + 16, _mm256_permute2f128_ps(alo1, ahi1, 0x20));
                    _mm256_stream_ps(in_a + 2 * j + 24, _mm256_permute2f128_ps(alo1, ahi1, 0x31));
                    _mm256_stream_ps(in_b + 2 * j + 16, _mm256_permute2f128_ps(blo1, bhi1, 0x20));
                    _mm256_stream_ps(in_b + 2 * j + 24, _mm256_permute2f128_ps(blo1, bhi1, 0x31));

                    __m256 nzr0 = _mm256_fnmadd_ps(vzi0, vs16i, _mm256_mul_ps(vzr0, vs16r));
                    __m256 nzi0 = _mm256_fmadd_ps(vzi0, vs16r, _mm256_mul_ps(vzr0, vs16i));
                    vzr0 = nzr0; vzi0 = nzi0;
                    __m256 nzr1 = _mm256_fnmadd_ps(vzi1, vs16i, _mm256_mul_ps(vzr1, vs16r));
                    __m256 nzi1 = _mm256_fmadd_ps(vzi1, vs16r, _mm256_mul_ps(vzr1, vs16i));
                    vzr1 = nzr1; vzi1 = nzi1;
                }
            } else {
                for (; j + 16 <= j1; j += 16) {
                    __m256 ar0 = _mm256_loadu_ps(xa_r + j), ai0 = _mm256_loadu_ps(xa_i + j);
                    __m256 br0 = _mm256_loadu_ps(xb_r + j), bi0 = _mm256_loadu_ps(xb_i + j);
                    __m256 yar0 = _mm256_fnmadd_ps(ai0, vzi0, _mm256_mul_ps(ar0, vzr0));
                    __m256 yai0 = _mm256_fmadd_ps(ai0, vzr0, _mm256_mul_ps(ar0, vzi0));
                    __m256 ybr0 = _mm256_fnmadd_ps(bi0, vzi0, _mm256_mul_ps(br0, vzr0));
                    __m256 ybi0 = _mm256_fmadd_ps(bi0, vzr0, _mm256_mul_ps(br0, vzi0));
                    __m256 alo0 = _mm256_unpacklo_ps(yar0, yai0), ahi0 = _mm256_unpackhi_ps(yar0, yai0);
                    __m256 blo0 = _mm256_unpacklo_ps(ybr0, ybi0), bhi0 = _mm256_unpackhi_ps(ybr0, ybi0);
                    _mm256_storeu_ps(in_a + 2 * j,     _mm256_permute2f128_ps(alo0, ahi0, 0x20));
                    _mm256_storeu_ps(in_a + 2 * j + 8, _mm256_permute2f128_ps(alo0, ahi0, 0x31));
                    _mm256_storeu_ps(in_b + 2 * j,     _mm256_permute2f128_ps(blo0, bhi0, 0x20));
                    _mm256_storeu_ps(in_b + 2 * j + 8, _mm256_permute2f128_ps(blo0, bhi0, 0x31));

                    __m256 ar1 = _mm256_loadu_ps(xa_r + j + 8), ai1 = _mm256_loadu_ps(xa_i + j + 8);
                    __m256 br1 = _mm256_loadu_ps(xb_r + j + 8), bi1 = _mm256_loadu_ps(xb_i + j + 8);
                    __m256 yar1 = _mm256_fnmadd_ps(ai1, vzi1, _mm256_mul_ps(ar1, vzr1));
                    __m256 yai1 = _mm256_fmadd_ps(ai1, vzr1, _mm256_mul_ps(ar1, vzi1));
                    __m256 ybr1 = _mm256_fnmadd_ps(bi1, vzi1, _mm256_mul_ps(br1, vzr1));
                    __m256 ybi1 = _mm256_fmadd_ps(bi1, vzr1, _mm256_mul_ps(br1, vzi1));
                    __m256 alo1 = _mm256_unpacklo_ps(yar1, yai1), ahi1 = _mm256_unpackhi_ps(yar1, yai1);
                    __m256 blo1 = _mm256_unpacklo_ps(ybr1, ybi1), bhi1 = _mm256_unpackhi_ps(ybr1, ybi1);
                    _mm256_storeu_ps(in_a + 2 * j + 16, _mm256_permute2f128_ps(alo1, ahi1, 0x20));
                    _mm256_storeu_ps(in_a + 2 * j + 24, _mm256_permute2f128_ps(alo1, ahi1, 0x31));
                    _mm256_storeu_ps(in_b + 2 * j + 16, _mm256_permute2f128_ps(blo1, bhi1, 0x20));
                    _mm256_storeu_ps(in_b + 2 * j + 24, _mm256_permute2f128_ps(blo1, bhi1, 0x31));

                    __m256 nzr0 = _mm256_fnmadd_ps(vzi0, vs16i, _mm256_mul_ps(vzr0, vs16r));
                    __m256 nzi0 = _mm256_fmadd_ps(vzi0, vs16r, _mm256_mul_ps(vzr0, vs16i));
                    vzr0 = nzr0; vzi0 = nzi0;
                    __m256 nzr1 = _mm256_fnmadd_ps(vzi1, vs16i, _mm256_mul_ps(vzr1, vs16r));
                    __m256 nzi1 = _mm256_fmadd_ps(vzi1, vs16r, _mm256_mul_ps(vzr1, vs16i));
                    vzr1 = nzr1; vzi1 = nzi1;
                }
            }
            if (j < j1) {
                double ct = slope * (double)j; ct -= floor(ct);
                double tzr = cos(VN_TWO_PI * ct), tzi = sin(VN_TWO_PI * ct);
                for (; j < j1; j++) {
                    float cr = (float)tzr, ci = (float)tzi;
                    float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
                    in_a[2 * j + 0] = ar * cr - ai * ci; in_a[2 * j + 1] = ar * ci + ai * cr;
                    in_b[2 * j + 0] = br * cr - bi * ci; in_b[2 * j + 1] = br * ci + bi * cr;
                    double tr = tzr * d1r - tzi * d1i; tzi = tzr * d1i + tzi * d1r; tzr = tr;
                }
            }
        }
        if (do_nt_in) _mm_sfence();
#else
        double zr = 1.0, zi = 0.0;
        for (int64_t j = 0; j < len; j++) {
            if ((j & 1023) == 0) {
                double ct = slope * (double)j; ct -= floor(ct);
                zr = cos(VN_TWO_PI * ct); zi = sin(VN_TWO_PI * ct);
            }
            float cr = (float)zr, ci = (float)zi;
            float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
            in_a[2 * j + 0] = ar * cr - ai * ci; in_a[2 * j + 1] = ar * ci + ai * cr;
            in_b[2 * j + 0] = br * cr - bi * ci; in_b[2 * j + 1] = br * ci + bi * cr;
            double tr = zr * d1r - zi * d1i; zi = zr * d1i + zi * d1r; zr = tr;
        }
#endif
    } else if (fdd == 0.0) {
        const double invNf = 1.0 / (double)Nf;
#if VN_USE_AVX2
        enum { DEMOD_BLK = 128 };
        double d2_1_cyc = -fd * dt * dt; d2_1_cyc -= floor(d2_1_cyc);
        const double d2_1r = cos(VN_TWO_PI * d2_1_cyc), d2_1i = sin(VN_TWO_PI * d2_1_cyc);
        double d2_8_cyc = -8.0 * fd * dt * dt; d2_8_cyc -= floor(d2_8_cyc);
        const double d2_8r = cos(VN_TWO_PI * d2_8_cyc), d2_8i = sin(VN_TWO_PI * d2_8_cyc);
        double d2_16_cyc = -16.0 * fd * dt * dt; d2_16_cyc -= floor(d2_16_cyc);
        const double d2_16r = cos(VN_TWO_PI * d2_16_cyc), d2_16i = sin(VN_TWO_PI * d2_16_cyc);
        double d2_28_cyc = -28.0 * fd * dt * dt; d2_28_cyc -= floor(d2_28_cyc);
        const double d2_28r = cos(VN_TWO_PI * d2_28_cyc), d2_28i = sin(VN_TWO_PI * d2_28_cyc);
        double d2_120_cyc = -120.0 * fd * dt * dt; d2_120_cyc -= floor(d2_120_cyc);
        const double d2_120r = cos(VN_TWO_PI * d2_120_cyc), d2_120i = sin(VN_TWO_PI * d2_120_cyc);
        double d2_128_cyc = -128.0 * fd * dt * dt; d2_128_cyc -= floor(d2_128_cyc);
        const double d2_128r = cos(VN_TWO_PI * d2_128_cyc), d2_128i = sin(VN_TWO_PI * d2_128_cyc);
        double d2_256_cyc = -256.0 * fd * dt * dt; d2_256_cyc -= floor(d2_256_cyc);
        const double d2_256r = cos(VN_TWO_PI * d2_256_cyc), d2_256i = sin(VN_TWO_PI * d2_256_cyc);
        double d2_8128_cyc = -8128.0 * fd * dt * dt; d2_8128_cyc -= floor(d2_8128_cyc);
        const double d2_8128r = cos(VN_TWO_PI * d2_8128_cyc), d2_8128i = sin(VN_TWO_PI * d2_8128_cyc);

        const __m256 ve2r = _mm256_set1_ps((float)d2_256r);
        const __m256 ve2i = _mm256_set1_ps((float)d2_256i);
        const __m256 vd128r = _mm256_set1_ps((float)d2_128r);
        const __m256 vd128i = _mm256_set1_ps((float)d2_128i);

        float d2_8l_r[8], d2_8l_i[8];
        {
            double cr = 1.0, ci = 0.0;
            for (int l = 0; l < 8; l++) {
                d2_8l_r[l] = (float)cr; d2_8l_i[l] = (float)ci;
                double tr = cr * d2_8r - ci * d2_8i; ci = cr * d2_8i + ci * d2_8r; cr = tr;
            }
        }
        const __m256 vd2_8lr = _mm256_loadu_ps(d2_8l_r), vd2_8li = _mm256_loadu_ps(d2_8l_i);

        double zr = 1.0, zi = 0.0, e1_1r = 1.0, e1_1i = 0.0;

        for (int64_t j0 = 0; j0 < len; j0 += DEMOD_BLK) {
            int64_t j1 = (j0 + DEMOD_BLK < len) ? (j0 + DEMOD_BLK) : len;
            if ((j0 & 4095) == 0) {
                double u = u0 + (double)j0 * dt;
                double cyc = -0.5 * fd * u * u - u_fft * (double)j0 * invNf; cyc -= floor(cyc);
                zr = cos(VN_TWO_PI * cyc); zi = sin(VN_TWO_PI * cyc);
                double d1_1 = -fd * dt * (u + 0.5 * dt) - u_fft * invNf; d1_1 -= floor(d1_1);
                e1_1r = cos(VN_TWO_PI * d1_1); e1_1i = sin(VN_TWO_PI * d1_1);
            }

            /* Squaring chain for e1_8, e1_16, e1_128: ZERO trig calls! */
            double p2r = e1_1r * e1_1r - e1_1i * e1_1i, p2i = 2.0 * e1_1r * e1_1i;
            double p4r = p2r * p2r - p2i * p2i, p4i = 2.0 * p2r * p2i;
            double p8r = p4r * p4r - p4i * p4i, p8i = 2.0 * p4r * p4i;
            double p16r = p8r * p8r - p8i * p8i, p16i = 2.0 * p8r * p8i;

            if (j0 + 16 <= j1) {
                double e1_8r = p8r * d2_28r - p8i * d2_28i;
                double e1_8i = p8r * d2_28i + p8i * d2_28r;
                double e1_16r = p16r * d2_120r - p16i * d2_120i;
                double e1_16i = p16r * d2_120i + p16i * d2_120r;
                float zr8[8], zi8[8], er8[8], ei8[8];
                double cur_zr = zr, cur_zi = zi, cur_d1r = e1_1r, cur_d1i = e1_1i;
                double cur_e16r = e1_16r, cur_e16i = e1_16i;
                for (int l = 0; l < 8; l++) {
                    zr8[l] = (float)cur_zr; zi8[l] = (float)cur_zi;
                    er8[l] = (float)cur_e16r; ei8[l] = (float)cur_e16i;
                    double tr = cur_zr * cur_d1r - cur_zi * cur_d1i;
                    cur_zi = cur_zr * cur_d1i + cur_zi * cur_d1r; cur_zr = tr;
                    tr = cur_d1r * d2_1r - cur_d1i * d2_1i;
                    cur_d1i = cur_d1r * d2_1i + cur_d1i * d2_1r; cur_d1r = tr;
                    tr = cur_e16r * d2_16r - cur_e16i * d2_16i;
                    cur_e16i = cur_e16r * d2_16i + cur_e16i * d2_16r; cur_e16r = tr;
                }
                __m256 vzr0 = _mm256_loadu_ps(zr8), vzi0 = _mm256_loadu_ps(zi8);
                __m256 ve1r0 = _mm256_loadu_ps(er8), ve1i0 = _mm256_loadu_ps(ei8);
                __m256 b8r = _mm256_set1_ps((float)e1_8r), b8i = _mm256_set1_ps((float)e1_8i);
                __m256 ve8r = _mm256_fnmadd_ps(b8i, vd2_8li, _mm256_mul_ps(b8r, vd2_8lr));
                __m256 ve8i = _mm256_fmadd_ps(b8i, vd2_8lr, _mm256_mul_ps(b8r, vd2_8li));
                __m256 vzr1 = _mm256_fnmadd_ps(vzi0, ve8i, _mm256_mul_ps(vzr0, ve8r));
                __m256 vzi1 = _mm256_fmadd_ps(vzi0, ve8r, _mm256_mul_ps(vzr0, ve8i));
                __m256 ve1r1 = _mm256_fnmadd_ps(ve1i0, vd128i, _mm256_mul_ps(ve1r0, vd128r));
                __m256 ve1i1 = _mm256_fmadd_ps(ve1i0, vd128r, _mm256_mul_ps(ve1r0, vd128i));

                int64_t j = j0;
                for (; j + 16 <= j1; j += 16) {
                    __m256 ar0 = _mm256_loadu_ps(xa_r + j), ai0 = _mm256_loadu_ps(xa_i + j);
                    __m256 br0 = _mm256_loadu_ps(xb_r + j), bi0 = _mm256_loadu_ps(xb_i + j);
                    __m256 yar0 = _mm256_fnmadd_ps(ai0, vzi0, _mm256_mul_ps(ar0, vzr0));
                    __m256 yai0 = _mm256_fmadd_ps(ai0, vzr0, _mm256_mul_ps(ar0, vzi0));
                    __m256 ybr0 = _mm256_fnmadd_ps(bi0, vzi0, _mm256_mul_ps(br0, vzr0));
                    __m256 ybi0 = _mm256_fmadd_ps(bi0, vzr0, _mm256_mul_ps(br0, vzi0));
                    __m256 alo0 = _mm256_unpacklo_ps(yar0, yai0), ahi0 = _mm256_unpackhi_ps(yar0, yai0);
                    __m256 blo0 = _mm256_unpacklo_ps(ybr0, ybi0), bhi0 = _mm256_unpackhi_ps(ybr0, ybi0);
                    _mm256_storeu_ps(in_a + 2 * j,     _mm256_permute2f128_ps(alo0, ahi0, 0x20));
                    _mm256_storeu_ps(in_a + 2 * j + 8, _mm256_permute2f128_ps(alo0, ahi0, 0x31));
                    _mm256_storeu_ps(in_b + 2 * j,     _mm256_permute2f128_ps(blo0, bhi0, 0x20));
                    _mm256_storeu_ps(in_b + 2 * j + 8, _mm256_permute2f128_ps(blo0, bhi0, 0x31));

                    __m256 ar1 = _mm256_loadu_ps(xa_r + j + 8), ai1 = _mm256_loadu_ps(xa_i + j + 8);
                    __m256 br1 = _mm256_loadu_ps(xb_r + j + 8), bi1 = _mm256_loadu_ps(xb_i + j + 8);
                    __m256 yar1 = _mm256_fnmadd_ps(ai1, vzi1, _mm256_mul_ps(ar1, vzr1));
                    __m256 yai1 = _mm256_fmadd_ps(ai1, vzr1, _mm256_mul_ps(ar1, vzi1));
                    __m256 ybr1 = _mm256_fnmadd_ps(bi1, vzi1, _mm256_mul_ps(br1, vzr1));
                    __m256 ybi1 = _mm256_fmadd_ps(bi1, vzr1, _mm256_mul_ps(br1, vzi1));
                    __m256 alo1 = _mm256_unpacklo_ps(yar1, yai1), ahi1 = _mm256_unpackhi_ps(yar1, yai1);
                    __m256 blo1 = _mm256_unpacklo_ps(ybr1, ybi1), bhi1 = _mm256_unpackhi_ps(ybr1, ybi1);
                    _mm256_storeu_ps(in_a + 2 * j + 16, _mm256_permute2f128_ps(alo1, ahi1, 0x20));
                    _mm256_storeu_ps(in_a + 2 * j + 24, _mm256_permute2f128_ps(alo1, ahi1, 0x31));
                    _mm256_storeu_ps(in_b + 2 * j + 16, _mm256_permute2f128_ps(blo1, bhi1, 0x20));
                    _mm256_storeu_ps(in_b + 2 * j + 24, _mm256_permute2f128_ps(blo1, bhi1, 0x31));

                    __m256 nzr0 = _mm256_fnmadd_ps(vzi0, ve1i0, _mm256_mul_ps(vzr0, ve1r0));
                    __m256 nzi0 = _mm256_fmadd_ps(vzi0, ve1r0, _mm256_mul_ps(vzr0, ve1i0));
                    vzr0 = nzr0; vzi0 = nzi0;
                    __m256 ner0 = _mm256_fnmadd_ps(ve1i0, ve2i, _mm256_mul_ps(ve1r0, ve2r));
                    __m256 nei0 = _mm256_fmadd_ps(ve1i0, ve2r, _mm256_mul_ps(ve1r0, ve2i));
                    ve1r0 = ner0; ve1i0 = nei0;

                    __m256 nzr1 = _mm256_fnmadd_ps(vzi1, ve1i1, _mm256_mul_ps(vzr1, ve1r1));
                    __m256 nzi1 = _mm256_fmadd_ps(vzi1, ve1r1, _mm256_mul_ps(vzr1, ve1i1));
                    vzr1 = nzr1; vzi1 = nzi1;
                    __m256 ner1 = _mm256_fnmadd_ps(ve1i1, ve2i, _mm256_mul_ps(ve1r1, ve2r));
                    __m256 nei1 = _mm256_fmadd_ps(ve1i1, ve2r, _mm256_mul_ps(ve1r1, ve2i));
                    ve1r1 = ner1; ve1i1 = nei1;
                }
                if (j < j1) {
                    double ut = u0 + (double)j * dt;
                    double ct = -0.5 * fd * ut * ut - u_fft * (double)j * invNf; ct -= floor(ct);
                    double tzr = cos(VN_TWO_PI * ct), tzi = sin(VN_TWO_PI * ct);
                    double td1 = -fd * dt * (ut + 0.5 * dt) - u_fft * invNf; td1 -= floor(td1);
                    double te1r = cos(VN_TWO_PI * td1), te1i = sin(VN_TWO_PI * td1);
                    for (; j < j1; j++) {
                        float cr = (float)tzr, ci = (float)tzi;
                        float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
                        in_a[2 * j + 0] = ar * cr - ai * ci; in_a[2 * j + 1] = ar * ci + ai * cr;
                        in_b[2 * j + 0] = br * cr - bi * ci; in_b[2 * j + 1] = br * ci + bi * cr;
                        double tr = tzr * te1r - tzi * te1i; tzi = tzr * te1i + tzi * te1r; tzr = tr;
                        tr = te1r * d2_1r - te1i * d2_1i; te1i = te1r * d2_1i + te1i * d2_1r; te1r = tr;
                    }
                }
            } else {
                double tzr = zr, tzi = zi, te1r = e1_1r, te1i = e1_1i;
                for (int64_t j = j0; j < j1; j++) {
                    float cr = (float)tzr, ci = (float)tzi;
                    float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
                    in_a[2 * j + 0] = ar * cr - ai * ci; in_a[2 * j + 1] = ar * ci + ai * cr;
                    in_b[2 * j + 0] = br * cr - bi * ci; in_b[2 * j + 1] = br * ci + bi * cr;
                    double tr = tzr * te1r - tzi * te1i; tzi = tzr * te1i + tzi * te1r; tzr = tr;
                    tr = te1r * d2_1r - te1i * d2_1i; te1i = te1r * d2_1i + te1i * d2_1r; te1r = tr;
                }
            }
            if (j0 + DEMOD_BLK < len) {
                /* Advance fp64 (zr, zi) and (e1_1r, e1_1i) by DEMOD_BLK = 128 samples with zero trig! */
                double p32r = p16r * p16r - p16i * p16i, p32i = 2.0 * p16r * p16i;
                double p64r = p32r * p32r - p32i * p32i, p64i = 2.0 * p32r * p32i;
                double p128r = p64r * p64r - p64i * p64i, p128i = 2.0 * p64r * p64i;
                double e128r = p128r * d2_8128r - p128i * d2_8128i;
                double e128i = p128r * d2_8128i + p128i * d2_8128r;
                double nzr = zr * e128r - zi * e128i;
                zi = zr * e128i + zi * e128r;
                zr = nzr;
                double ne1r = e1_1r * d2_128r - e1_1i * d2_128i;
                e1_1i = e1_1r * d2_128i + e1_1i * d2_128r;
                e1_1r = ne1r;
            }
        }
#else
        double d2_cyc = -fd * dt * dt; d2_cyc -= floor(d2_cyc);
        double e2r = cos(VN_TWO_PI * d2_cyc), e2i = sin(VN_TWO_PI * d2_cyc);
        double zr = 1.0, zi = 0.0, e1r = 1.0, e1i = 0.0;
        for (int64_t j = 0; j < len; j++) {
            if ((j & 1023) == 0) {
                double u = u0 + (double)j * dt;
                double cyc = -0.5 * fd * u * u - u_fft * (double)j * invNf; cyc -= floor(cyc);
                double d1 = -fd * dt * (u + 0.5 * dt) - u_fft * invNf; d1 -= floor(d1);
                zr = cos(VN_TWO_PI * cyc); zi = sin(VN_TWO_PI * cyc);
                e1r = cos(VN_TWO_PI * d1); e1i = sin(VN_TWO_PI * d1);
            }
            float cr = (float)zr, ci = (float)zi;
            float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
            in_a[2 * j + 0] = ar * cr - ai * ci; in_a[2 * j + 1] = ar * ci + ai * cr;
            in_b[2 * j + 0] = br * cr - bi * ci; in_b[2 * j + 1] = br * ci + bi * cr;
            double tr = zr * e1r - zi * e1i; zi = zr * e1i + zi * e1r; zr = tr;
            tr = e1r * e2r - e1i * e2i; e1i = e1r * e2i + e1i * e2r; e1r = tr;
        }
#endif
    } else {
        const double invNf = 1.0 / (double)Nf;
        if (!vn_x_cubic_off()) {
            float cb_r[VN_CUBIC_BLK], cb_i[VN_CUBIC_BLK];
            for (int64_t jb = 0; jb < len; jb += VN_CUBIC_BLK) {
                int64_t nb = (len - jb < VN_CUBIC_BLK) ? (len - jb) : VN_CUBIC_BLK;
                vn_cubic_phasor_block(jb, nb, u0, dt, fd, fdd, u_fft, invNf, cb_r, cb_i);
                for (int64_t j = jb; j < jb + nb; j++) {
                    float cr = cb_r[j - jb], ci = cb_i[j - jb];
                    float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
                    in_a[2 * j + 0] = ar * cr - ai * ci; in_a[2 * j + 1] = ar * ci + ai * cr;
                    in_b[2 * j + 0] = br * cr - bi * ci; in_b[2 * j + 1] = br * ci + bi * cr;
                }
            }
        } else {
            for (int64_t j = 0; j < len; j++) {
                double u = u0 + (double)j * dt;
                double cyc = -(0.5 * fd + (fdd / 6.0) * u) * u * u - u_fft * (double)j * invNf;
                cyc -= floor(cyc);
                double ang = VN_TWO_PI * cyc;
                float cr = (float)cos(ang), ci = (float)sin(ang);
                float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
                in_a[2 * j + 0] = ar * cr - ai * ci; in_a[2 * j + 1] = ar * ci + ai * cr;
                in_b[2 * j + 0] = br * cr - bi * ci; in_b[2 * j + 1] = br * ci + bi * cr;
            }
        }
    }
    if (len < M) {
        memset(in_a + 2 * len, 0, sizeof(float) * 2 * (size_t)(M - len));
        memset(in_b + 2 * len, 0, sizeof(float) * 2 * (size_t)(M - len));
    }
}

/* Fused unmerged 2-det load (n_chan == 1, all valid) + zero-chirp interleaved pack into in_a/in_b. */
static void load_zero_interleaved_2det_ab(const vn_bandseries *bs, int64_t a, int64_t len, int64_t M,
                                          float *in_a, float *in_b) {
    const float *zr0 = vn_bs_re(bs, 0, 0) + a, *zi0 = vn_bs_im(bs, 0, 0) + a;
    const float *wa0 = vn_bs_wa(bs, 0) + a,    *wb0 = vn_bs_wb(bs, 0) + a;
    const float *zr1 = vn_bs_re(bs, 1, 0) + a, *zi1 = vn_bs_im(bs, 1, 0) + a;
    const float *wa1 = vn_bs_wa(bs, 1) + a,    *wb1 = vn_bs_wb(bs, 1) + a;
    int64_t j = 0;
#if VN_USE_AVX2
    for (; j + 8 <= len; j += 8) {
        __m256 r0 = _mm256_loadu_ps(zr0 + j), i0 = _mm256_loadu_ps(zi0 + j);
        __m256 a0 = _mm256_loadu_ps(wa0 + j), b0 = _mm256_loadu_ps(wb0 + j);
        __m256 r1 = _mm256_loadu_ps(zr1 + j), i1 = _mm256_loadu_ps(zi1 + j);
        __m256 a1 = _mm256_loadu_ps(wa1 + j), b1 = _mm256_loadu_ps(wb1 + j);
        __m256 ar = _mm256_fmadd_ps(a1, r1, _mm256_mul_ps(a0, r0));
        __m256 ai = _mm256_fmadd_ps(a1, i1, _mm256_mul_ps(a0, i0));
        __m256 br = _mm256_fmadd_ps(b1, r1, _mm256_mul_ps(b0, r0));
        __m256 bi = _mm256_fmadd_ps(b1, i1, _mm256_mul_ps(b0, i0));
        __m256 alo = _mm256_unpacklo_ps(ar, ai), ahi = _mm256_unpackhi_ps(ar, ai);
        __m256 blo = _mm256_unpacklo_ps(br, bi), bhi = _mm256_unpackhi_ps(br, bi);
        _mm256_storeu_ps(in_a + 2 * j,     _mm256_permute2f128_ps(alo, ahi, 0x20));
        _mm256_storeu_ps(in_a + 2 * j + 8, _mm256_permute2f128_ps(alo, ahi, 0x31));
        _mm256_storeu_ps(in_b + 2 * j,     _mm256_permute2f128_ps(blo, bhi, 0x20));
        _mm256_storeu_ps(in_b + 2 * j + 8, _mm256_permute2f128_ps(blo, bhi, 0x31));
    }
#endif
    for (; j < len; j++) {
        in_a[2 * j + 0] = wa0[j] * zr0[j] + wa1[j] * zr1[j];
        in_a[2 * j + 1] = wa0[j] * zi0[j] + wa1[j] * zi1[j];
        in_b[2 * j + 0] = wb0[j] * zr0[j] + wb1[j] * zr1[j];
        in_b[2 * j + 1] = wb0[j] * zi0[j] + wb1[j] * zi1[j];
    }
    if (len < M) {
        memset(in_a + 2 * len, 0, sizeof(float) * 2u * (size_t)(M - len));
        memset(in_b + 2 * len, 0, sizeof(float) * 2u * (size_t)(M - len));
    }
}

#if VN_USE_AVX2
static inline void store_r4_16c(float *s0, float *s1, float *s2, float *s3, int64_t q,
                                __m256 yr0, __m256 yi0, __m256 yr1, __m256 yi1) {
    __m256d alo0 = _mm256_castps_pd(_mm256_unpacklo_ps(yr0, yi0)); /* [c0, c1 | c4, c5] */
    __m256d ahi0 = _mm256_castps_pd(_mm256_unpackhi_ps(yr0, yi0)); /* [c2, c3 | c6, c7] */
    __m256d alo1 = _mm256_castps_pd(_mm256_unpacklo_ps(yr1, yi1)); /* [c8, c9 | c12, c13] */
    __m256d ahi1 = _mm256_castps_pd(_mm256_unpackhi_ps(yr1, yi1)); /* [c10, c11 | c14, c15] */
    _mm256_storeu_ps(s0 + 2 * q, _mm256_castpd_ps(_mm256_permute4x64_pd(_mm256_unpacklo_pd(alo0, alo1), 0xD8)));
    _mm256_storeu_ps(s1 + 2 * q, _mm256_castpd_ps(_mm256_permute4x64_pd(_mm256_unpackhi_pd(alo0, alo1), 0xD8)));
    _mm256_storeu_ps(s2 + 2 * q, _mm256_castpd_ps(_mm256_permute4x64_pd(_mm256_unpacklo_pd(ahi0, ahi1), 0xD8)));
    _mm256_storeu_ps(s3 + 2 * q, _mm256_castpd_ps(_mm256_permute4x64_pd(_mm256_unpackhi_pd(ahi0, ahi1), 0xD8)));
}

/* Fused unmerged 2-det load (n_chan == 1, all valid) + zero-chirp 4-way Radix-4 split into sub_a/sub_b. */
static void load_zero_r4_split_2det_ab(const vn_bandseries *bs, int64_t a, int64_t len, int64_t Q, int64_t Q_ld,
                                       float *sub_a, float *sub_b) {
    const float *zr0 = vn_bs_re(bs, 0, 0) + a, *zi0 = vn_bs_im(bs, 0, 0) + a;
    const float *wa0 = vn_bs_wa(bs, 0) + a,    *wb0 = vn_bs_wb(bs, 0) + a;
    const float *zr1 = vn_bs_re(bs, 1, 0) + a, *zi1 = vn_bs_im(bs, 1, 0) + a;
    const float *wa1 = vn_bs_wa(bs, 1) + a,    *wb1 = vn_bs_wb(bs, 1) + a;
    float *sa0 = sub_a + 2 * (0 * Q_ld), *sa1 = sub_a + 2 * (1 * Q_ld);
    float *sa2 = sub_a + 2 * (2 * Q_ld), *sa3 = sub_a + 2 * (3 * Q_ld);
    float *sb0 = sub_b + 2 * (0 * Q_ld), *sb1 = sub_b + 2 * (1 * Q_ld);
    float *sb2 = sub_b + 2 * (2 * Q_ld), *sb3 = sub_b + 2 * (3 * Q_ld);
    int64_t j = 0;
    for (; j + 16 <= len; j += 16) {
        int64_t q = j >> 2;
        __m256 r00 = _mm256_loadu_ps(zr0 + j),     i00 = _mm256_loadu_ps(zi0 + j);
        __m256 a00 = _mm256_loadu_ps(wa0 + j),     b00 = _mm256_loadu_ps(wb0 + j);
        __m256 r10 = _mm256_loadu_ps(zr1 + j),     i10 = _mm256_loadu_ps(zi1 + j);
        __m256 a10 = _mm256_loadu_ps(wa1 + j),     b10 = _mm256_loadu_ps(wb1 + j);
        __m256 r01 = _mm256_loadu_ps(zr0 + j + 8), i01 = _mm256_loadu_ps(zi0 + j + 8);
        __m256 a01 = _mm256_loadu_ps(wa0 + j + 8), b01 = _mm256_loadu_ps(wb0 + j + 8);
        __m256 r11 = _mm256_loadu_ps(zr1 + j + 8), i11 = _mm256_loadu_ps(zi1 + j + 8);
        __m256 a11 = _mm256_loadu_ps(wa1 + j + 8), b11 = _mm256_loadu_ps(wb1 + j + 8);
        store_r4_16c(sa0, sa1, sa2, sa3, q,
                     _mm256_fmadd_ps(a10, r10, _mm256_mul_ps(a00, r00)),
                     _mm256_fmadd_ps(a10, i10, _mm256_mul_ps(a00, i00)),
                     _mm256_fmadd_ps(a11, r11, _mm256_mul_ps(a01, r01)),
                     _mm256_fmadd_ps(a11, i11, _mm256_mul_ps(a01, i01)));
        store_r4_16c(sb0, sb1, sb2, sb3, q,
                     _mm256_fmadd_ps(b10, r10, _mm256_mul_ps(b00, r00)),
                     _mm256_fmadd_ps(b10, i10, _mm256_mul_ps(b00, i00)),
                     _mm256_fmadd_ps(b11, r11, _mm256_mul_ps(b01, r01)),
                     _mm256_fmadd_ps(b11, i11, _mm256_mul_ps(b01, i01)));
    }
    for (; j < len; j++) {
        int64_t q = j >> 2, p = j & 3;
        float *pa = sub_a + 2 * (p * Q_ld + q), *pb = sub_b + 2 * (p * Q_ld + q);
        pa[0] = wa0[j] * zr0[j] + wa1[j] * zr1[j];
        pa[1] = wa0[j] * zi0[j] + wa1[j] * zi1[j];
        pb[0] = wb0[j] * zr0[j] + wb1[j] * zr1[j];
        pb[1] = wb0[j] * zi0[j] + wb1[j] * zi1[j];
    }
    for (int p = 0; p < 4; p++) {
        int64_t plen = (len > p) ? ((len - 1 - p) / 4 + 1) : 0;
        if (plen < Q) {
            memset(sub_a + 2 * ((int64_t)p * Q_ld + plen), 0, sizeof(float) * 2u * (size_t)(Q - plen));
            memset(sub_b + 2 * ((int64_t)p * Q_ld + plen), 0, sizeof(float) * 2u * (size_t)(Q - plen));
        }
    }
}

/* Fused demodulation directly into 4-way split Radix-4 buffers sub_a/sub_b (eliminates 4 MB round-trip!). */
static void demod_r4_split_ab_fast(const float *xa_r, const float *xa_i, const float *xb_r, const float *xb_i,
                                   int64_t len, int64_t Q, int64_t Q_ld, int64_t Nf,
                                   double u0, double dt, double fd, double fdd, double u_fft, int phase64,
                                   float *sub_a, float *sub_b, float *tmp_a, float *tmp_b) {
    if (fdd != 0.0 || len > 4 * Q || (phase64 && (fd != 0.0 || u_fft != 0.0))) {
        demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, 4 * Q, Nf, u0, dt, fd, fdd, u_fft, phase64, tmp_a, tmp_b);
        vn_fft_r4_split(tmp_a, len, Q, Q_ld, sub_a);
        vn_fft_r4_split(tmp_b, len, Q, Q_ld, sub_b);
        return;
    }
    float *sa0 = sub_a + 2 * (0 * Q_ld), *sa1 = sub_a + 2 * (1 * Q_ld);
    float *sa2 = sub_a + 2 * (2 * Q_ld), *sa3 = sub_a + 2 * (3 * Q_ld);
    float *sb0 = sub_b + 2 * (0 * Q_ld), *sb1 = sub_b + 2 * (1 * Q_ld);
    float *sb2 = sub_b + 2 * (2 * Q_ld), *sb3 = sub_b + 2 * (3 * Q_ld);

    if (fd == 0.0 && u_fft == 0.0) {
        int64_t j = 0;
        for (; j + 16 <= len; j += 16) {
            int64_t q = j >> 2;
            store_r4_16c(sa0, sa1, sa2, sa3, q,
                         _mm256_loadu_ps(xa_r + j), _mm256_loadu_ps(xa_i + j),
                         _mm256_loadu_ps(xa_r + j + 8), _mm256_loadu_ps(xa_i + j + 8));
            store_r4_16c(sb0, sb1, sb2, sb3, q,
                         _mm256_loadu_ps(xb_r + j), _mm256_loadu_ps(xb_i + j),
                         _mm256_loadu_ps(xb_r + j + 8), _mm256_loadu_ps(xb_i + j + 8));
        }
        for (; j < len; j++) {
            int64_t q = j >> 2, p = j & 3;
            float *pa = sub_a + 2 * (p * Q_ld + q), *pb = sub_b + 2 * (p * Q_ld + q);
            pa[0] = xa_r[j]; pa[1] = xa_i[j]; pb[0] = xb_r[j]; pb[1] = xb_i[j];
        }
    } else {
        const double invNf = 1.0 / (double)Nf;
        enum { DEMOD_BLK = 128 };
        double d2_1_cyc = -fd * dt * dt; d2_1_cyc -= floor(d2_1_cyc);
        const double d2_1r = cos(VN_TWO_PI * d2_1_cyc), d2_1i = sin(VN_TWO_PI * d2_1_cyc);
        double d2_8_cyc = -8.0 * fd * dt * dt; d2_8_cyc -= floor(d2_8_cyc);
        const double d2_8r = cos(VN_TWO_PI * d2_8_cyc), d2_8i = sin(VN_TWO_PI * d2_8_cyc);
        double d2_16_cyc = -16.0 * fd * dt * dt; d2_16_cyc -= floor(d2_16_cyc);
        const double d2_16r = cos(VN_TWO_PI * d2_16_cyc), d2_16i = sin(VN_TWO_PI * d2_16_cyc);
        double d2_28_cyc = -28.0 * fd * dt * dt; d2_28_cyc -= floor(d2_28_cyc);
        const double d2_28r = cos(VN_TWO_PI * d2_28_cyc), d2_28i = sin(VN_TWO_PI * d2_28_cyc);
        double d2_120_cyc = -120.0 * fd * dt * dt; d2_120_cyc -= floor(d2_120_cyc);
        const double d2_120r = cos(VN_TWO_PI * d2_120_cyc), d2_120i = sin(VN_TWO_PI * d2_120_cyc);
        double d2_128_cyc = -128.0 * fd * dt * dt; d2_128_cyc -= floor(d2_128_cyc);
        const double d2_128r = cos(VN_TWO_PI * d2_128_cyc), d2_128i = sin(VN_TWO_PI * d2_128_cyc);
        double d2_256_cyc = -256.0 * fd * dt * dt; d2_256_cyc -= floor(d2_256_cyc);
        const double d2_256r = cos(VN_TWO_PI * d2_256_cyc), d2_256i = sin(VN_TWO_PI * d2_256_cyc);
        double d2_8128_cyc = -8128.0 * fd * dt * dt; d2_8128_cyc -= floor(d2_8128_cyc);
        const double d2_8128r = cos(VN_TWO_PI * d2_8128_cyc), d2_8128i = sin(VN_TWO_PI * d2_8128_cyc);

        const __m256 ve2r = _mm256_set1_ps((float)d2_256r), ve2i = _mm256_set1_ps((float)d2_256i);
        const __m256 vd128r = _mm256_set1_ps((float)d2_128r), vd128i = _mm256_set1_ps((float)d2_128i);
        float d2_8l_r[8], d2_8l_i[8];
        {
            double cr = 1.0, ci = 0.0;
            for (int l = 0; l < 8; l++) {
                d2_8l_r[l] = (float)cr; d2_8l_i[l] = (float)ci;
                double tr = cr * d2_8r - ci * d2_8i; ci = cr * d2_8i + ci * d2_8r; cr = tr;
            }
        }
        const __m256 vd2_8lr = _mm256_loadu_ps(d2_8l_r), vd2_8li = _mm256_loadu_ps(d2_8l_i);
        double zr = 1.0, zi = 0.0, e1_1r = 1.0, e1_1i = 0.0;

        for (int64_t j0 = 0; j0 < len; j0 += DEMOD_BLK) {
            int64_t j1 = (j0 + DEMOD_BLK < len) ? (j0 + DEMOD_BLK) : len;
            if ((j0 & 4095) == 0) {
                double u = u0 + (double)j0 * dt;
                double cyc = -0.5 * fd * u * u - u_fft * (double)j0 * invNf; cyc -= floor(cyc);
                zr = cos(VN_TWO_PI * cyc); zi = sin(VN_TWO_PI * cyc);
                double d1_1 = -fd * dt * (u + 0.5 * dt) - u_fft * invNf; d1_1 -= floor(d1_1);
                e1_1r = cos(VN_TWO_PI * d1_1); e1_1i = sin(VN_TWO_PI * d1_1);
            }
            double p2r = e1_1r * e1_1r - e1_1i * e1_1i, p2i = 2.0 * e1_1r * e1_1i;
            double p4r = p2r * p2r - p2i * p2i, p4i = 2.0 * p2r * p2i;
            double p8r = p4r * p4r - p4i * p4i, p8i = 2.0 * p4r * p4i;
            double p16r = p8r * p8r - p8i * p8i, p16i = 2.0 * p8r * p8i;

            if (j0 + 16 <= j1) {
                double e1_8r = p8r * d2_28r - p8i * d2_28i, e1_8i = p8r * d2_28i + p8i * d2_28r;
                double e1_16r = p16r * d2_120r - p16i * d2_120i, e1_16i = p16r * d2_120i + p16i * d2_120r;
                float zr8[8], zi8[8], er8[8], ei8[8];
                double cur_zr = zr, cur_zi = zi, cur_d1r = e1_1r, cur_d1i = e1_1i;
                double cur_e16r = e1_16r, cur_e16i = e1_16i;
                for (int l = 0; l < 8; l++) {
                    zr8[l] = (float)cur_zr; zi8[l] = (float)cur_zi;
                    er8[l] = (float)cur_e16r; ei8[l] = (float)cur_e16i;
                    double tr = cur_zr * cur_d1r - cur_zi * cur_d1i; cur_zi = cur_zr * cur_d1i + cur_zi * cur_d1r; cur_zr = tr;
                    tr = cur_d1r * d2_1r - cur_d1i * d2_1i; cur_d1i = cur_d1r * d2_1i + cur_d1i * d2_1r; cur_d1r = tr;
                    tr = cur_e16r * d2_16r - cur_e16i * d2_16i; cur_e16i = cur_e16r * d2_16i + cur_e16i * d2_16r; cur_e16r = tr;
                }
                __m256 vzr0 = _mm256_loadu_ps(zr8), vzi0 = _mm256_loadu_ps(zi8);
                __m256 ve1r0 = _mm256_loadu_ps(er8), ve1i0 = _mm256_loadu_ps(ei8);
                __m256 b8r = _mm256_set1_ps((float)e1_8r), b8i = _mm256_set1_ps((float)e1_8i);
                __m256 ve8r = _mm256_fnmadd_ps(b8i, vd2_8li, _mm256_mul_ps(b8r, vd2_8lr));
                __m256 ve8i = _mm256_fmadd_ps(b8i, vd2_8lr, _mm256_mul_ps(b8r, vd2_8li));
                __m256 vzr1 = _mm256_fnmadd_ps(vzi0, ve8i, _mm256_mul_ps(vzr0, ve8r));
                __m256 vzi1 = _mm256_fmadd_ps(vzi0, ve8r, _mm256_mul_ps(vzr0, ve8i));
                __m256 ve1r1 = _mm256_fnmadd_ps(ve1i0, vd128i, _mm256_mul_ps(ve1r0, vd128r));
                __m256 ve1i1 = _mm256_fmadd_ps(ve1i0, vd128r, _mm256_mul_ps(ve1r0, vd128i));

                int64_t j = j0;
                for (; j + 16 <= j1; j += 16) {
                    int64_t q = j >> 2;
                    __m256 ar0 = _mm256_loadu_ps(xa_r + j), ai0 = _mm256_loadu_ps(xa_i + j);
                    __m256 ar1 = _mm256_loadu_ps(xa_r + j + 8), ai1 = _mm256_loadu_ps(xa_i + j + 8);
                    __m256 yar0 = _mm256_fnmadd_ps(ai0, vzi0, _mm256_mul_ps(ar0, vzr0));
                    __m256 yai0 = _mm256_fmadd_ps(ai0, vzr0, _mm256_mul_ps(ar0, vzi0));
                    __m256 yar1 = _mm256_fnmadd_ps(ai1, vzi1, _mm256_mul_ps(ar1, vzr1));
                    __m256 yai1 = _mm256_fmadd_ps(ai1, vzr1, _mm256_mul_ps(ar1, vzi1));
                    store_r4_16c(sa0, sa1, sa2, sa3, q, yar0, yai0, yar1, yai1);

                    __m256 br0 = _mm256_loadu_ps(xb_r + j), bi0 = _mm256_loadu_ps(xb_i + j);
                    __m256 br1 = _mm256_loadu_ps(xb_r + j + 8), bi1 = _mm256_loadu_ps(xb_i + j + 8);
                    __m256 ybr0 = _mm256_fnmadd_ps(bi0, vzi0, _mm256_mul_ps(br0, vzr0));
                    __m256 ybi0 = _mm256_fmadd_ps(bi0, vzr0, _mm256_mul_ps(br0, vzi0));
                    __m256 ybr1 = _mm256_fnmadd_ps(bi1, vzi1, _mm256_mul_ps(br1, vzr1));
                    __m256 ybi1 = _mm256_fmadd_ps(bi1, vzr1, _mm256_mul_ps(br1, vzi1));
                    store_r4_16c(sb0, sb1, sb2, sb3, q, ybr0, ybi0, ybr1, ybi1);

                    __m256 nzr0 = _mm256_fnmadd_ps(vzi0, ve1i0, _mm256_mul_ps(vzr0, ve1r0));
                    __m256 nzi0 = _mm256_fmadd_ps(vzi0, ve1r0, _mm256_mul_ps(vzr0, ve1i0));
                    vzr0 = nzr0; vzi0 = nzi0;
                    __m256 ner0 = _mm256_fnmadd_ps(ve1i0, ve2i, _mm256_mul_ps(ve1r0, ve2r));
                    __m256 nei0 = _mm256_fmadd_ps(ve1i0, ve2r, _mm256_mul_ps(ve1r0, ve2i));
                    ve1r0 = ner0; ve1i0 = nei0;

                    __m256 nzr1 = _mm256_fnmadd_ps(vzi1, ve1i1, _mm256_mul_ps(vzr1, ve1r1));
                    __m256 nzi1 = _mm256_fmadd_ps(vzi1, ve1r1, _mm256_mul_ps(vzr1, ve1i1));
                    vzr1 = nzr1; vzi1 = nzi1;
                    __m256 ner1 = _mm256_fnmadd_ps(ve1i1, ve2i, _mm256_mul_ps(ve1r1, ve2r));
                    __m256 nei1 = _mm256_fmadd_ps(ve1i1, ve2r, _mm256_mul_ps(ve1r1, ve2i));
                    ve1r1 = ner1; ve1i1 = nei1;
                }
                if (j < j1) {
                    double ut = u0 + (double)j * dt;
                    double ct = -0.5 * fd * ut * ut - u_fft * (double)j * invNf; ct -= floor(ct);
                    double tzr = cos(VN_TWO_PI * ct), tzi = sin(VN_TWO_PI * ct);
                    double td1 = -fd * dt * (ut + 0.5 * dt) - u_fft * invNf; td1 -= floor(td1);
                    double te1r = cos(VN_TWO_PI * td1), te1i = sin(VN_TWO_PI * td1);
                    for (; j < j1; j++) {
                        float cr = (float)tzr, ci = (float)tzi;
                        float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
                        int64_t q = j >> 2, p = j & 3;
                        float *pa = sub_a + 2 * (p * Q_ld + q), *pb = sub_b + 2 * (p * Q_ld + q);
                        pa[0] = ar * cr - ai * ci; pa[1] = ar * ci + ai * cr;
                        pb[0] = br * cr - bi * ci; pb[1] = br * ci + bi * cr;
                        double tr = tzr * te1r - tzi * te1i; tzi = tzr * te1i + tzi * te1r; tzr = tr;
                        tr = te1r * d2_1r - te1i * d2_1i; te1i = te1r * d2_1i + te1i * d2_1r; te1r = tr;
                    }
                }
            } else {
                double tzr = zr, tzi = zi, te1r = e1_1r, te1i = e1_1i;
                for (int64_t j = j0; j < j1; j++) {
                    float cr = (float)tzr, ci = (float)tzi;
                    float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
                    int64_t q = j >> 2, p = j & 3;
                    float *pa = sub_a + 2 * (p * Q_ld + q), *pb = sub_b + 2 * (p * Q_ld + q);
                    pa[0] = ar * cr - ai * ci; pa[1] = ar * ci + ai * cr;
                    pb[0] = br * cr - bi * ci; pb[1] = br * ci + bi * cr;
                    double tr = tzr * te1r - tzi * te1i; tzi = tzr * te1i + tzi * te1r; tzr = tr;
                    tr = te1r * d2_1r - te1i * d2_1i; te1i = te1r * d2_1i + te1i * d2_1r; te1r = tr;
                }
            }
            if (j0 + DEMOD_BLK < len) {
                double p32r = p16r * p16r - p16i * p16i, p32i = 2.0 * p16r * p16i;
                double p64r = p32r * p32r - p32i * p32i, p64i = 2.0 * p32r * p32i;
                double p128r = p64r * p64r - p64i * p64i, p128i = 2.0 * p64r * p64i;
                double e128r = p128r * d2_8128r - p128i * d2_8128i;
                double e128i = p128r * d2_8128i + p128i * d2_8128r;
                double nzr = zr * e128r - zi * e128i; zi = zr * e128i + zi * e128r; zr = nzr;
                double ne1r = e1_1r * d2_128r - e1_1i * d2_128i; e1_1i = e1_1r * d2_128i + e1_1i * d2_128r; e1_1r = ne1r;
            }
        }
    }
    for (int p = 0; p < 4; p++) {
        int64_t plen = (len > p) ? ((len - 1 - p) / 4 + 1) : 0;
        if (plen < Q) {
            memset(sub_a + 2 * ((int64_t)p * Q_ld + plen), 0, sizeof(float) * 2u * (size_t)(Q - plen));
            memset(sub_b + 2 * ((int64_t)p * Q_ld + plen), 0, sizeof(float) * 2u * (size_t)(Q - plen));
        }
    }
}
#endif

static void demod_split_ab_fast(const float *xa_r, const float *xa_i, const float *xb_r, const float *xb_i,
                                int64_t len, int64_t Nf, double u0, double dt, double fd, double fdd,
                                double u_fft, int phase64,
                                float *ya_r, float *ya_i, float *yb_r, float *yb_i) {
    const double invNf = 1.0 / (double)Nf;
    if (!phase64 && fdd == 0.0) {
#if VN_USE_AVX2
        enum { DEMOD_BLK = 64 };
        double d2_1_cyc = -fd * dt * dt; d2_1_cyc -= floor(d2_1_cyc);
        const double d2_1r = cos(VN_TWO_PI * d2_1_cyc), d2_1i = sin(VN_TWO_PI * d2_1_cyc);
        double d2_8_cyc = -8.0 * fd * dt * dt; d2_8_cyc -= floor(d2_8_cyc);
        const double d2_8r = cos(VN_TWO_PI * d2_8_cyc), d2_8i = sin(VN_TWO_PI * d2_8_cyc);
        double d2_28_cyc = -28.0 * fd * dt * dt; d2_28_cyc -= floor(d2_28_cyc);
        const double d2_28r = cos(VN_TWO_PI * d2_28_cyc), d2_28i = sin(VN_TWO_PI * d2_28_cyc);
        double d2_64_cyc = -64.0 * fd * dt * dt; d2_64_cyc -= floor(d2_64_cyc);
        const double d2_64r = cos(VN_TWO_PI * d2_64_cyc), d2_64i = sin(VN_TWO_PI * d2_64_cyc);
        const __m256 ve2r = _mm256_set1_ps((float)d2_64r);
        const __m256 ve2i = _mm256_set1_ps((float)d2_64i);

        double d1_0 = -fd * dt * (u0 + 0.5 * dt) - u_fft * invNf; d1_0 -= floor(d1_0);
        double e1_1r = cos(VN_TWO_PI * d1_0), e1_1i = sin(VN_TWO_PI * d1_0);

        for (int64_t j0 = 0; j0 < len; j0 += DEMOD_BLK) {
            int64_t j1 = (j0 + DEMOD_BLK < len) ? (j0 + DEMOD_BLK) : len;
            double u = u0 + (double)j0 * dt;
            double cyc = -0.5 * fd * u * u - u_fft * (double)j0 * invNf; cyc -= floor(cyc);
            double zr = cos(VN_TWO_PI * cyc), zi = sin(VN_TWO_PI * cyc);
            if ((j0 & 4095) == 0 && j0 > 0) {
                double d1_1 = -fd * dt * (u + 0.5 * dt) - u_fft * invNf; d1_1 -= floor(d1_1);
                e1_1r = cos(VN_TWO_PI * d1_1); e1_1i = sin(VN_TWO_PI * d1_1);
            }

            if (j0 + 8 <= j1) {
                /* e1_8 = e1_1^8 * exp(-2pi i * 28 * fd * dt^2): zero trig calls! */
                double p2r = e1_1r * e1_1r - e1_1i * e1_1i, p2i = 2.0 * e1_1r * e1_1i;
                double p4r = p2r * p2r - p2i * p2i, p4i = 2.0 * p2r * p2i;
                double p8r = p4r * p4r - p4i * p4i, p8i = 2.0 * p4r * p4i;
                double e1_8r = p8r * d2_28r - p8i * d2_28i;
                double e1_8i = p8r * d2_28i + p8i * d2_28r;
                float zr8[8], zi8[8], er8[8], ei8[8];
                double cur_zr = zr, cur_zi = zi, cur_d1r = e1_1r, cur_d1i = e1_1i;
                double cur_e8r = e1_8r, cur_e8i = e1_8i;
                for (int l = 0; l < 8; l++) {
                    zr8[l] = (float)cur_zr; zi8[l] = (float)cur_zi;
                    er8[l] = (float)cur_e8r; ei8[l] = (float)cur_e8i;
                    double tr = cur_zr * cur_d1r - cur_zi * cur_d1i;
                    cur_zi = cur_zr * cur_d1i + cur_zi * cur_d1r; cur_zr = tr;
                    tr = cur_d1r * d2_1r - cur_d1i * d2_1i;
                    cur_d1i = cur_d1r * d2_1i + cur_d1i * d2_1r; cur_d1r = tr;
                    tr = cur_e8r * d2_8r - cur_e8i * d2_8i;
                    cur_e8i = cur_e8r * d2_8i + cur_e8i * d2_8r; cur_e8r = tr;
                }
                __m256 vzr = _mm256_loadu_ps(zr8), vzi = _mm256_loadu_ps(zi8);
                __m256 ve1r = _mm256_loadu_ps(er8), ve1i = _mm256_loadu_ps(ei8);
                int64_t j = j0;
                for (; j + 8 <= j1; j += 8) {
                    __m256 ar = _mm256_loadu_ps(xa_r + j), ai = _mm256_loadu_ps(xa_i + j);
                    __m256 br = _mm256_loadu_ps(xb_r + j), bi = _mm256_loadu_ps(xb_i + j);
                    _mm256_storeu_ps(ya_r + j, _mm256_fnmadd_ps(ai, vzi, _mm256_mul_ps(ar, vzr)));
                    _mm256_storeu_ps(ya_i + j, _mm256_fmadd_ps(ai, vzr, _mm256_mul_ps(ar, vzi)));
                    _mm256_storeu_ps(yb_r + j, _mm256_fnmadd_ps(bi, vzi, _mm256_mul_ps(br, vzr)));
                    _mm256_storeu_ps(yb_i + j, _mm256_fmadd_ps(bi, vzr, _mm256_mul_ps(br, vzi)));
                    __m256 nzr = _mm256_fnmadd_ps(vzi, ve1i, _mm256_mul_ps(vzr, ve1r));
                    __m256 nzi = _mm256_fmadd_ps(vzi, ve1r, _mm256_mul_ps(vzr, ve1i));
                    vzr = nzr; vzi = nzi;
                    __m256 ner = _mm256_fnmadd_ps(ve1i, ve2i, _mm256_mul_ps(ve1r, ve2r));
                    __m256 nei = _mm256_fmadd_ps(ve1i, ve2r, _mm256_mul_ps(ve1r, ve2i));
                    ve1r = ner; ve1i = nei;
                }
                if (j < j1) {
                    double ut = u0 + (double)j * dt;
                    double ct = -0.5 * fd * ut * ut - u_fft * (double)j * invNf; ct -= floor(ct);
                    double tzr = cos(VN_TWO_PI * ct), tzi = sin(VN_TWO_PI * ct);
                    double td1 = -fd * dt * (ut + 0.5 * dt) - u_fft * invNf; td1 -= floor(td1);
                    double te1r = cos(VN_TWO_PI * td1), te1i = sin(VN_TWO_PI * td1);
                    for (; j < j1; j++) {
                        float cr = (float)tzr, ci = (float)tzi;
                        float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
                        ya_r[j] = ar * cr - ai * ci; ya_i[j] = ar * ci + ai * cr;
                        yb_r[j] = br * cr - bi * ci; yb_i[j] = br * ci + bi * cr;
                        double tr = tzr * te1r - tzi * te1i; tzi = tzr * te1i + tzi * te1r; tzr = tr;
                        tr = te1r * d2_1r - te1i * d2_1i; te1i = te1r * d2_1i + te1i * d2_1r; te1r = tr;
                    }
                }
            } else {
                for (int64_t j = j0; j < j1; j++) {
                    float cr = (float)zr, ci = (float)zi;
                    float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
                    ya_r[j] = ar * cr - ai * ci; ya_i[j] = ar * ci + ai * cr;
                    yb_r[j] = br * cr - bi * ci; yb_i[j] = br * ci + bi * cr;
                    double tr = zr * e1_1r - zi * e1_1i; zi = zr * e1_1i + zi * e1_1r; zr = tr;
                    tr = e1_1r * d2_1r - e1_1i * d2_1i; e1_1i = e1_1r * d2_1i + e1_1i * d2_1r; e1_1r = tr;
                }
            }
            {
                double tr = e1_1r * d2_64r - e1_1i * d2_64i;
                e1_1i = e1_1r * d2_64i + e1_1i * d2_64r;
                e1_1r = tr;
            }
        }
#else
        double d2_cyc = -fd * dt * dt; d2_cyc -= floor(d2_cyc);
        double e2r = cos(VN_TWO_PI * d2_cyc), e2i = sin(VN_TWO_PI * d2_cyc);
        double zr = 1.0, zi = 0.0, e1r = 1.0, e1i = 0.0;
        for (int64_t j = 0; j < len; j++) {
            if ((j & 1023) == 0) {
                double u = u0 + (double)j * dt;
                double cyc = -0.5 * fd * u * u - u_fft * (double)j * invNf; cyc -= floor(cyc);
                double d1 = -fd * dt * (u + 0.5 * dt) - u_fft * invNf; d1 -= floor(d1);
                zr = cos(VN_TWO_PI * cyc); zi = sin(VN_TWO_PI * cyc);
                e1r = cos(VN_TWO_PI * d1); e1i = sin(VN_TWO_PI * d1);
            }
            float cr = (float)zr, ci = (float)zi;
            float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
            ya_r[j] = ar * cr - ai * ci; ya_i[j] = ar * ci + ai * cr;
            yb_r[j] = br * cr - bi * ci; yb_i[j] = br * ci + bi * cr;
            double tr = zr * e1r - zi * e1i; zi = zr * e1i + zi * e1r; zr = tr;
            tr = e1r * e2r - e1i * e2i; e1i = e1r * e2i + e1i * e2r; e1r = tr;
        }
#endif
    } else {
        if (!phase64 && !vn_x_cubic_off()) {
            float cb_r[VN_CUBIC_BLK], cb_i[VN_CUBIC_BLK];
            for (int64_t jb = 0; jb < len; jb += VN_CUBIC_BLK) {
                int64_t nb = (len - jb < VN_CUBIC_BLK) ? (len - jb) : VN_CUBIC_BLK;
                vn_cubic_phasor_block(jb, nb, u0, dt, fd, fdd, u_fft, invNf, cb_r, cb_i);
                for (int64_t j = jb; j < jb + nb; j++) {
                    float cr = cb_r[j - jb], ci = cb_i[j - jb];
                    float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
                    ya_r[j] = ar * cr - ai * ci; ya_i[j] = ar * ci + ai * cr;
                    yb_r[j] = br * cr - bi * ci; yb_i[j] = br * ci + bi * cr;
                }
            }
        } else {
            for (int64_t j = 0; j < len; j++) {
                double u = u0 + (double)j * dt;
                double cyc = -(0.5 * fd + (fdd / 6.0) * u) * u * u - u_fft * (double)j * invNf;
                cyc -= floor(cyc);
                double ang = VN_TWO_PI * cyc;
                float cr = (float)cos(ang), ci = (float)sin(ang);
                float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
                ya_r[j] = ar * cr - ai * ci; ya_i[j] = ar * ci + ai * cr;
                yb_r[j] = br * cr - bi * ci; yb_i[j] = br * ci + bi * cr;
            }
        }
    }
}

static void pack_twiddle_1(const float *yr, const float *yi,
                           int64_t len, int64_t M, int64_t Nf, int64_t r, int phase64,
                           float *in) {
    int64_t n_init = (len < M) ? len : M;
    if (r == 0) {
        int64_t j = 0;
#if VN_USE_AVX2
        for (; j + 8 <= n_init; j += 8) {
            __m256 ar = _mm256_loadu_ps(yr + j), ai = _mm256_loadu_ps(yi + j);
            __m256 alo = _mm256_unpacklo_ps(ar, ai), ahi = _mm256_unpackhi_ps(ar, ai);
            _mm256_storeu_ps(in + 2 * j,     _mm256_permute2f128_ps(alo, ahi, 0x20));
            _mm256_storeu_ps(in + 2 * j + 8, _mm256_permute2f128_ps(alo, ahi, 0x31));
        }
#endif
        for (; j < n_init; j++) {
            in[2 * j + 0] = yr[j]; in[2 * j + 1] = yi[j];
        }
        for (int64_t jj = M; jj < len; jj++) {
            int64_t idx = jj % M;
            in[2 * idx + 0] += yr[jj]; in[2 * idx + 1] += yi[jj];
        }
    } else if (phase64) {
        const double slope = -(double)r / (double)Nf;
        double d1_cyc = slope - floor(slope);
        const double d1r = cos(VN_TWO_PI * d1_cyc), d1i = sin(VN_TWO_PI * d1_cyc);
        double cr_d = 1.0, ci_d = 0.0;
        for (int64_t j = 0; j < n_init; j++) {
            if ((j & 63) == 0) {
                double cyc = slope * (double)j; cyc -= floor(cyc);
                double ang = VN_TWO_PI * cyc;
                cr_d = cos(ang); ci_d = sin(ang);
            }
            float cr = (float)cr_d, ci = (float)ci_d;
            float ar = yr[j], ai = yi[j];
            in[2 * j + 0] = ar * cr - ai * ci;
            in[2 * j + 1] = ar * ci + ai * cr;
            double tr = cr_d * d1r - ci_d * d1i; ci_d = cr_d * d1i + ci_d * d1r; cr_d = tr;
        }
        for (int64_t jj = M; jj < len; jj++) {
            double cyc = slope * (double)jj; cyc -= floor(cyc);
            double ang = VN_TWO_PI * cyc;
            float cr = (float)cos(ang), ci = (float)sin(ang);
            float ar = yr[jj], ai = yi[jj];
            int64_t idx = jj % M;
            in[2 * idx + 0] += ar * cr - ai * ci;
            in[2 * idx + 1] += ar * ci + ai * cr;
        }
    } else {
        const double slope = -(double)r / (double)Nf;
#if VN_USE_AVX2
        enum { TW_BLK = 256 };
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
                double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
            }
        }
        const __m256 vlr = _mm256_loadu_ps(lane_r), vli = _mm256_loadu_ps(lane_i);

        double dblk_cyc = (double)TW_BLK * slope; dblk_cyc -= floor(dblk_cyc);
        const double dbr = cos(VN_TWO_PI * dblk_cyc), dbi = sin(VN_TWO_PI * dblk_cyc);
        double b0r = 1.0, b0i = 0.0;

        for (int64_t j0 = 0; j0 < n_init; j0 += TW_BLK) {
            int64_t j1 = (j0 + TW_BLK < n_init) ? (j0 + TW_BLK) : n_init;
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
                __m256 ar0 = _mm256_loadu_ps(yr + j),     ai0 = _mm256_loadu_ps(yi + j);
                __m256 ar1 = _mm256_loadu_ps(yr + j + 8), ai1 = _mm256_loadu_ps(yi + j + 8);
                __m256 tar0 = _mm256_fnmadd_ps(ai0, wi0, _mm256_mul_ps(ar0, wr0));
                __m256 tai0 = _mm256_fmadd_ps(ai0, wr0, _mm256_mul_ps(ar0, wi0));
                __m256 alo0 = _mm256_unpacklo_ps(tar0, tai0), ahi0 = _mm256_unpackhi_ps(tar0, tai0);
                _mm256_storeu_ps(in + 2 * j,      _mm256_permute2f128_ps(alo0, ahi0, 0x20));
                _mm256_storeu_ps(in + 2 * j + 8,  _mm256_permute2f128_ps(alo0, ahi0, 0x31));

                __m256 tar1 = _mm256_fnmadd_ps(ai1, wi1, _mm256_mul_ps(ar1, wr1));
                __m256 tai1 = _mm256_fmadd_ps(ai1, wr1, _mm256_mul_ps(ar1, wi1));
                __m256 alo1 = _mm256_unpacklo_ps(tar1, tai1), ahi1 = _mm256_unpackhi_ps(tar1, tai1);
                _mm256_storeu_ps(in + 2 * j + 16, _mm256_permute2f128_ps(alo1, ahi1, 0x20));
                _mm256_storeu_ps(in + 2 * j + 24, _mm256_permute2f128_ps(alo1, ahi1, 0x31));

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
                    float ar = yr[j], ai = yi[j];
                    in[2 * j + 0] = ar * crf - ai * cif;
                    in[2 * j + 1] = ar * cif + ai * crf;
                    double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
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
            float ar = yr[j], ai = yi[j];
            in[2 * j + 0] = ar * crf - ai * cif;
            in[2 * j + 1] = ar * cif + ai * crf;
            double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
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
                float ar = yr[jj], ai = yi[jj];
                int64_t idx = jj % M;
                in[2 * idx + 0] += ar * crf - ai * cif;
                in[2 * idx + 1] += ar * cif + ai * crf;
                double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
            }
        }
    }

    if (len < M) {
        memset(in + 2 * len, 0, sizeof(float) * 2 * (size_t)(M - len));
    }
}

static void extract_complex_row_strided(const float *outA, const float *outB, int64_t M,
                                        int64_t q_start, int64_t k_first, int64_t bin_step, int64_t n_out,
                                        double df, double u0, double u_fft, int phase64,
                                        float *dst4) {
    const double dph_step = -(double)bin_step * df * u0;
    double d1_cyc = dph_step; d1_cyc -= floor(d1_cyc);
    const double ekr = cos(VN_TWO_PI * d1_cyc), eki = sin(VN_TWO_PI * d1_cyc);

#if VN_USE_AVX2
    const int64_t ext_blk = phase64 ? 16 : 64;
    const int64_t reanc_mask = phase64 ? 63 : 4095;
    double d4_cyc = 4.0 * dph_step; d4_cyc -= floor(d4_cyc);
    const __m256 ve4r = _mm256_set1_ps((float)cos(VN_TWO_PI * d4_cyc));
    const __m256 ve4i = _mm256_set1_ps((float)sin(VN_TWO_PI * d4_cyc));
    float lr[8], li[8];
    {
        double cr = 1.0, ci = 0.0;
        for (int l = 0; l < 4; l++) {
            lr[2 * l] = (float)cr; lr[2 * l + 1] = (float)cr;
            li[2 * l] = (float)ci; li[2 * l + 1] = (float)ci;
            double tr = cr * ekr - ci * eki; ci = cr * eki + ci * ekr; cr = tr;
        }
    }
    const __m256 vlr = _mm256_loadu_ps(lr), vli = _mm256_loadu_ps(li);
    const int64_t fstride = 4 * bin_step;
    double dblk_cyc = (double)ext_blk * dph_step; dblk_cyc -= floor(dblk_cyc);
    const double dbr = cos(VN_TWO_PI * dblk_cyc), dbi = sin(VN_TWO_PI * dblk_cyc);

    int64_t i = 0;
    while (i < n_out) {
        int64_t qm = (q_start + i) % M;
        if (qm < 0) qm += M;
        int64_t chunk = n_out - i;
        if (qm + chunk > M) chunk = M - qm;

        double b0r = 1.0, b0i = 0.0;
        for (int64_t t0 = 0; t0 < chunk; t0 += ext_blk) {
            int64_t t1 = (t0 + ext_blk < chunk) ? (t0 + ext_blk) : chunk;
            if ((t0 & reanc_mask) == 0) {
                int64_t k0 = k_first + (i + t0) * bin_step;
                double cyc = -((double)k0 + u_fft) * df * u0; cyc -= floor(cyc);
                b0r = cos(VN_TWO_PI * cyc); b0i = sin(VN_TWO_PI * cyc);
            }
            __m256 vb0r = _mm256_set1_ps((float)b0r);
            __m256 vb0i = _mm256_set1_ps((float)b0i);
            {
                double tr = b0r * dbr - b0i * dbi;
                b0i = b0r * dbi + b0i * dbr;
                b0r = tr;
            }
            __m256 vrr = _mm256_fnmadd_ps(vb0i, vli, _mm256_mul_ps(vb0r, vlr));
            __m256 vri = _mm256_fmadd_ps(vb0i, vlr, _mm256_mul_ps(vb0r, vli));

            int64_t t = t0;
            for (; t + 4 <= t1; t += 4) {
                __m256 a = _mm256_loadu_ps(outA + 2 * (qm + t));
                __m256 as = _mm256_shuffle_ps(a, a, 0xB1);
                __m256 fa = _mm256_fmaddsub_ps(a, vrr, _mm256_mul_ps(as, vri));

                __m256 b = _mm256_loadu_ps(outB + 2 * (qm + t));
                __m256 bs = _mm256_shuffle_ps(b, b, 0xB1);
                __m256 fb = _mm256_fmaddsub_ps(b, vrr, _mm256_mul_ps(bs, vri));

                __m256d da = _mm256_castps_pd(fa), db = _mm256_castps_pd(fb);
                __m256 c02 = _mm256_castpd_ps(_mm256_unpacklo_pd(da, db));
                __m256 c13 = _mm256_castpd_ps(_mm256_unpackhi_pd(da, db));

                float *dp = dst4 + (i + t) * fstride;
                _mm_storeu_ps(dp + 0 * fstride, _mm256_castps256_ps128(c02));
                _mm_storeu_ps(dp + 1 * fstride, _mm256_castps256_ps128(c13));
                _mm_storeu_ps(dp + 2 * fstride, _mm256_extractf128_ps(c02, 1));
                _mm_storeu_ps(dp + 3 * fstride, _mm256_extractf128_ps(c13, 1));

                __m256 nrr = _mm256_fnmadd_ps(vri, ve4i, _mm256_mul_ps(vrr, ve4r));
                __m256 nri = _mm256_fmadd_ps(vri, ve4r, _mm256_mul_ps(vrr, ve4i));
                vrr = nrr; vri = nri;
            }
            if (t < t1) {
                int64_t kt = k_first + (i + t) * bin_step;
                double ct = -((double)kt + u_fft) * df * u0; ct -= floor(ct);
                double rr = cos(VN_TWO_PI * ct), ri = sin(VN_TWO_PI * ct);
                for (; t < t1; t++) {
                    float rrf = (float)rr, rif = (float)ri;
                    float ar = outA[2 * (qm + t) + 0], ai = outA[2 * (qm + t) + 1];
                    float br = outB[2 * (qm + t) + 0], bi = outB[2 * (qm + t) + 1];
                    float *dp = dst4 + (i + t) * fstride;
                    dp[0] = ar * rrf - ai * rif; dp[1] = ar * rif + ai * rrf;
                    dp[2] = br * rrf - bi * rif; dp[3] = br * rif + bi * rrf;
                    double tr = rr * ekr - ri * eki; ri = rr * eki + ri * ekr; rr = tr;
                }
            }
        }
        i += chunk;
    }
#else
    const int64_t reanc_mask = phase64 ? 63 : 1023;
    int64_t i = 0;
    while (i < n_out) {
        int64_t qm = (q_start + i) % M;
        if (qm < 0) qm += M;
        int64_t chunk = n_out - i;
        if (qm + chunk > M) chunk = M - qm;
        double rr = 1.0, ri = 0.0;
        for (int64_t t = 0; t < chunk; t++) {
            if ((t & reanc_mask) == 0) {
                int64_t k = k_first + (i + t) * bin_step;
                double cyc = -((double)k + u_fft) * df * u0; cyc -= floor(cyc);
                rr = cos(VN_TWO_PI * cyc); ri = sin(VN_TWO_PI * cyc);
            }
            float rrf = (float)rr, rif = (float)ri;
            float ar = outA[2 * (qm + t) + 0], ai = outA[2 * (qm + t) + 1];
            float br = outB[2 * (qm + t) + 0], bi = outB[2 * (qm + t) + 1];
            float *dp = dst4 + 4 * (i + t) * bin_step;
            dp[0] = ar * rrf - ai * rif; dp[1] = ar * rif + ai * rrf;
            dp[2] = br * rrf - bi * rif; dp[3] = br * rif + bi * rrf;
            double tr = rr * ekr - ri * eki; ri = rr * eki + ri * ekr; rr = tr;
        }
        i += chunk;
    }
#endif
}

static void assemble_2f_row_contig(const float *outA_all, const float *outB_all, int64_t M, int64_t M_ld, int64_t P,
                                   int64_t k_start, int64_t row_len,
                                   float fA, float fB, float f2C, int want_nt, float *dst) {
    int64_t r0 = k_start % P;
    if (r0 < 0) r0 += P;
    int64_t i_align = (r0 == 0) ? 0 : (P - r0);
    if (i_align > row_len) i_align = row_len;

    for (int64_t i = 0; i < i_align; i++) {
        int64_t k = k_start + i;
        int64_t r = k % P;
        if (r < 0) r += P;
        int64_t q = ((k - r) / P) % M;
        if (q < 0) q += M;
        const float *oa = outA_all + 2 * (r * M_ld + q);
        const float *ob = outB_all + 2 * (r * M_ld + q);
        float ar = oa[0], ai = oa[1], br = ob[0], bi = ob[1];
        dst[i] = fB * (ar * ar + ai * ai) + fA * (br * br + bi * bi) + f2C * (ar * br + ai * bi);
    }

    int64_t i = i_align;
    int64_t n_groups = (row_len - i) / P;
    int64_t g = 0;
#if VN_USE_AVX2
    const __m256 vfA = _mm256_set1_ps(fA);
    const __m256 vfB = _mm256_set1_ps(fB);
    const __m256 vf2C = _mm256_set1_ps(f2C);
    int any_nt = 0;
#else
    (void)want_nt;
#endif
    while (g < n_groups) {
        int64_t q0 = ((k_start + i) / P) % M;
        if (q0 < 0) q0 += M;
        int64_t chunk = n_groups - g;
        if (q0 + chunk > M) chunk = M - q0;
        int64_t t = 0;
#if VN_USE_AVX2
        if (P == 2) {
            const float *oa0 = outA_all, *oa1 = outA_all + 2 * M_ld;
            const float *ob0 = outB_all, *ob1 = outB_all + 2 * M_ld;
            const int do_nt_p2 = (want_nt > 0) && (((uintptr_t)(dst + i) & 31u) == 0u);
            if (do_nt_p2) any_nt = 1;
            for (; t + 8 <= chunk; t += 8) {
                __m256 a00 = _mm256_loadu_ps(oa0 + 2 * (q0 + t)), a01 = _mm256_loadu_ps(oa0 + 2 * (q0 + t) + 8);
                __m256 alo0 = _mm256_permute2f128_ps(a00, a01, 0x20), ahi0 = _mm256_permute2f128_ps(a00, a01, 0x31);
                __m256 ar0 = _mm256_shuffle_ps(alo0, ahi0, 0x88), ai0 = _mm256_shuffle_ps(alo0, ahi0, 0xDD);
                __m256 b00 = _mm256_loadu_ps(ob0 + 2 * (q0 + t)), b01 = _mm256_loadu_ps(ob0 + 2 * (q0 + t) + 8);
                __m256 blo0 = _mm256_permute2f128_ps(b00, b01, 0x20), bhi0 = _mm256_permute2f128_ps(b00, b01, 0x31);
                __m256 br0 = _mm256_shuffle_ps(blo0, bhi0, 0x88), bi0 = _mm256_shuffle_ps(blo0, bhi0, 0xDD);
                __m256 v0 = _mm256_fmadd_ps(vfB, _mm256_fmadd_ps(ar0, ar0, _mm256_mul_ps(ai0, ai0)),
                            _mm256_fmadd_ps(vfA, _mm256_fmadd_ps(br0, br0, _mm256_mul_ps(bi0, bi0)),
                                            _mm256_mul_ps(vf2C, _mm256_fmadd_ps(ar0, br0, _mm256_mul_ps(ai0, bi0)))));

                __m256 a10 = _mm256_loadu_ps(oa1 + 2 * (q0 + t)), a11 = _mm256_loadu_ps(oa1 + 2 * (q0 + t) + 8);
                __m256 alo1 = _mm256_permute2f128_ps(a10, a11, 0x20), ahi1 = _mm256_permute2f128_ps(a10, a11, 0x31);
                __m256 ar1 = _mm256_shuffle_ps(alo1, ahi1, 0x88), ai1 = _mm256_shuffle_ps(alo1, ahi1, 0xDD);
                __m256 b10 = _mm256_loadu_ps(ob1 + 2 * (q0 + t)), b11 = _mm256_loadu_ps(ob1 + 2 * (q0 + t) + 8);
                __m256 blo1 = _mm256_permute2f128_ps(b10, b11, 0x20), bhi1 = _mm256_permute2f128_ps(b10, b11, 0x31);
                __m256 br1 = _mm256_shuffle_ps(blo1, bhi1, 0x88), bi1 = _mm256_shuffle_ps(blo1, bhi1, 0xDD);
                __m256 v1 = _mm256_fmadd_ps(vfB, _mm256_fmadd_ps(ar1, ar1, _mm256_mul_ps(ai1, ai1)),
                            _mm256_fmadd_ps(vfA, _mm256_fmadd_ps(br1, br1, _mm256_mul_ps(bi1, bi1)),
                                            _mm256_mul_ps(vf2C, _mm256_fmadd_ps(ar1, br1, _mm256_mul_ps(ai1, bi1)))));

                __m256 lo = _mm256_unpacklo_ps(v0, v1);
                __m256 hi = _mm256_unpackhi_ps(v0, v1);
                __m256 r0 = _mm256_permute2f128_ps(lo, hi, 0x20);
                __m256 r1 = _mm256_permute2f128_ps(lo, hi, 0x31);
                float *dp = dst + i + 2 * t;
                if (do_nt_p2) {
                    _mm256_stream_ps(dp, r0);
                    _mm256_stream_ps(dp + 8, r1);
                } else {
                    _mm256_storeu_ps(dp, r0);
                    _mm256_storeu_ps(dp + 8, r1);
                }
            }
        } else {
            float tmp[8];
            for (; t + 8 <= chunk; t += 8) {
                float *dp = dst + i + t * P;
                for (int64_t r = 0; r < P; r++) {
                    const float *oa = outA_all + 2 * (r * M_ld + q0 + t);
                    const float *ob = outB_all + 2 * (r * M_ld + q0 + t);
                    __m256 a0 = _mm256_loadu_ps(oa), a1 = _mm256_loadu_ps(oa + 8);
                    __m256 alo = _mm256_permute2f128_ps(a0, a1, 0x20), ahi = _mm256_permute2f128_ps(a0, a1, 0x31);
                    __m256 ar = _mm256_shuffle_ps(alo, ahi, 0x88), ai = _mm256_shuffle_ps(alo, ahi, 0xDD);
                    __m256 b0 = _mm256_loadu_ps(ob), b1 = _mm256_loadu_ps(ob + 8);
                    __m256 blo = _mm256_permute2f128_ps(b0, b1, 0x20), bhi = _mm256_permute2f128_ps(b0, b1, 0x31);
                    __m256 br = _mm256_shuffle_ps(blo, bhi, 0x88), bi = _mm256_shuffle_ps(blo, bhi, 0xDD);
                    __m256 v = _mm256_fmadd_ps(vfB, _mm256_fmadd_ps(ar, ar, _mm256_mul_ps(ai, ai)),
                               _mm256_fmadd_ps(vfA, _mm256_fmadd_ps(br, br, _mm256_mul_ps(bi, bi)),
                                               _mm256_mul_ps(vf2C, _mm256_fmadd_ps(ar, br, _mm256_mul_ps(ai, bi)))));
                    _mm256_storeu_ps(tmp, v);
                    for (int64_t l = 0; l < 8; l++) dp[l * P + r] = tmp[l];
                }
            }
        }
#endif
        for (; t < chunk; t++) {
            float *dp = dst + i + t * P;
            for (int64_t r = 0; r < P; r++) {
                const float *oa = outA_all + 2 * (r * M_ld + q0 + t);
                const float *ob = outB_all + 2 * (r * M_ld + q0 + t);
                float ar = oa[0], ai = oa[1], br = ob[0], bi = ob[1];
                dp[r] = fB * (ar * ar + ai * ai) + fA * (br * br + bi * bi) + f2C * (ar * br + ai * bi);
            }
        }
        i += chunk * P;
        g += chunk;
    }

    for (; i < row_len; i++) {
        int64_t k = k_start + i;
        int64_t r = k % P;
        if (r < 0) r += P;
        int64_t q = ((k - r) / P) % M;
        if (q < 0) q += M;
        const float *oa = outA_all + 2 * (r * M_ld + q);
        const float *ob = outB_all + 2 * (r * M_ld + q);
        float ar = oa[0], ai = oa[1], br = ob[0], bi = ob[1];
        dst[i] = fB * (ar * ar + ai * ai) + fA * (br * br + bi * bi) + f2C * (ar * br + ai * bi);
    }
#if VN_USE_AVX2
    if (any_nt) _mm_sfence();
#endif
}

static inline int bin_mask_any(const uint64_t *bm, int64_t lo, int64_t hi) {
    if (lo >= hi) return 0;
    int64_t w0 = lo >> 6, w1 = (hi - 1) >> 6;
    if (w0 == w1) {
        uint64_t m = (~0ull << (unsigned)(lo & 63)) & (~0ull >> (unsigned)(63 - ((hi - 1) & 63)));
        return (bm[w0] & m) != 0;
    }
    if (bm[w0] & (~0ull << (unsigned)(lo & 63))) return 1;
    for (int64_t w = w0 + 1; w < w1; w++) {
        if (bm[w]) return 1;
    }
    if (bm[w1] & (~0ull >> (unsigned)(63 - ((hi - 1) & 63)))) return 1;
    return 0;
}

/* Single-pass contiguous P-way interleaved complex extraction (eliminates P-pass cache-line RFO). */
static void extract_complex_row_contig_range(const float *outA_all, const float *outB_all, int64_t M, int64_t M_ld, int64_t P,
                                             int64_t k_start, int64_t row_len, int64_t act_lo, int64_t act_hi,
                                             const uint64_t *bin_mask,
                                             double df, double u0, double u_fft,
                                             int phase64, int want_nt, float *dst4) {
    if (act_lo < 0) act_lo = 0;
    if (act_hi > row_len) act_hi = row_len;
    if (act_lo >= act_hi) return;
    int64_t r0 = k_start % P;
    if (r0 < 0) r0 += P;
    int64_t i_align = (r0 == 0) ? 0 : (P - r0);
    if (i_align > row_len) i_align = row_len;

    for (int64_t i = 0; i < i_align; i++) {
        if (i < act_lo || i >= act_hi) continue;
        if (bin_mask && !((bin_mask[i >> 6] >> (unsigned)(i & 63)) & 1ull)) continue;
        int64_t k = k_start + i;
        int64_t r = k % P;
        if (r < 0) r += P;
        int64_t q = ((k - r) / P) % M;
        if (q < 0) q += M;
        double cyc = -((double)k + u_fft) * df * u0; cyc -= floor(cyc);
        float rrf = (float)cos(VN_TWO_PI * cyc), rif = (float)sin(VN_TWO_PI * cyc);
        const float *oa = outA_all + 2 * (r * M_ld + q);
        const float *ob = outB_all + 2 * (r * M_ld + q);
        float ar = oa[0], ai = oa[1], br = ob[0], bi = ob[1];
        float *dp = dst4 + 4 * i;
        dp[0] = ar * rrf - ai * rif; dp[1] = ar * rif + ai * rrf;
        dp[2] = br * rrf - bi * rif; dp[3] = br * rif + bi * rrf;
    }

    int64_t i = i_align;
    int64_t n_groups = (row_len - i) / P;
    const double dph1 = -df * u0;
    double d1_cyc = dph1; d1_cyc -= floor(d1_cyc);
    const double e1r = cos(VN_TWO_PI * d1_cyc), e1i = sin(VN_TWO_PI * d1_cyc);

#if VN_USE_AVX2
    const int64_t gblk = phase64 ? 16 : 64;
    const double dphP = (double)P * dph1;
    double dP_cyc = dphP; dP_cyc -= floor(dP_cyc);
    const double ePr = cos(VN_TWO_PI * dP_cyc), ePi = sin(VN_TWO_PI * dP_cyc);
    double d4P_cyc = 4.0 * dphP; d4P_cyc -= floor(d4P_cyc);
    const __m256 ve4Pr = _mm256_set1_ps((float)cos(VN_TWO_PI * d4P_cyc));
    const __m256 ve4Pi = _mm256_set1_ps((float)sin(VN_TWO_PI * d4P_cyc));
    const __m256 ve1r = _mm256_set1_ps((float)e1r);
    const __m256 ve1i = _mm256_set1_ps((float)e1i);
    const double e2r = e1r * e1r - e1i * e1i, e2i = 2.0 * e1r * e1i;
    const double e3r = e2r * e1r - e2i * e1i, e3i = e2r * e1i + e2i * e1r;
    const __m256 ve2r = _mm256_set1_ps((float)e2r);
    const __m256 ve2i = _mm256_set1_ps((float)e2i);
    const __m256 ve3r = _mm256_set1_ps((float)e3r);
    const __m256 ve3i = _mm256_set1_ps((float)e3i);

    float lr[8], li[8];
    {
        double cr = 1.0, ci = 0.0;
        for (int l = 0; l < 4; l++) {
            lr[2 * l] = (float)cr; lr[2 * l + 1] = (float)cr;
            li[2 * l] = (float)ci; li[2 * l + 1] = (float)ci;
            double tr = cr * ePr - ci * ePi;
            ci = cr * ePi + ci * ePr;
            cr = tr;
        }
    }
    const __m256 vlr = _mm256_loadu_ps(lr), vli = _mm256_loadu_ps(li);
    double dblk_cyc = (double)gblk * dphP; dblk_cyc -= floor(dblk_cyc);
    const double dbr = cos(VN_TWO_PI * dblk_cyc), dbi = sin(VN_TWO_PI * dblk_cyc);

    int any_nt = 0;
    int64_t g = 0;
    while (g < n_groups) {
        int64_t q0 = ((k_start + i) / P) % M;
        if (q0 < 0) q0 += M;
        int64_t chunk = n_groups - g;
        if (q0 + chunk > M) chunk = M - q0;

        double br = 1.0, bi = 0.0;
        for (int64_t t0 = 0; t0 < chunk; t0 += gblk) {
            int64_t t1 = (t0 + gblk < chunk) ? (t0 + gblk) : chunk;
            if (phase64 || (t0 & 4095) == 0) {
                int64_t k0 = k_start + i + t0 * P;
                double cyc = -((double)k0 + u_fft) * df * u0; cyc -= floor(cyc);
                br = cos(VN_TWO_PI * cyc); bi = sin(VN_TWO_PI * cyc);
            }
            const int64_t blk_lo = i + t0 * P;
            const int64_t blk_hi = i + t1 * P;
            if (blk_hi <= act_lo || blk_lo >= act_hi || (bin_mask && !bin_mask_any(bin_mask, blk_lo, blk_hi))) {
                if (!phase64) {
                    double tr = br * dbr - bi * dbi;
                    bi = br * dbi + bi * dbr;
                    br = tr;
                }
                continue;
            }
            __m256 b0r = _mm256_set1_ps((float)br);
            __m256 b0i = _mm256_set1_ps((float)bi);
            if (!phase64) {
                double tr = br * dbr - bi * dbi;
                bi = br * dbi + bi * dbr;
                br = tr;
            }
            __m256 w0r = _mm256_fnmadd_ps(b0i, vli, _mm256_mul_ps(b0r, vlr));
            __m256 w0i = _mm256_fmadd_ps(b0i, vlr, _mm256_mul_ps(b0r, vli));

            int64_t t = t0;
            if (P == 4) {
                const float *oa0 = outA_all + 2 * (0 * M_ld + q0);
                const float *oa1 = outA_all + 2 * (1 * M_ld + q0);
                const float *oa2 = outA_all + 2 * (2 * M_ld + q0);
                const float *oa3 = outA_all + 2 * (3 * M_ld + q0);
                const float *ob0 = outB_all + 2 * (0 * M_ld + q0);
                const float *ob1 = outB_all + 2 * (1 * M_ld + q0);
                const float *ob2 = outB_all + 2 * (2 * M_ld + q0);
                const float *ob3 = outB_all + 2 * (3 * M_ld + q0);
                const uintptr_t dp_rem = ((uintptr_t)(dst4 + 4 * (i + t * 4))) & 31u;
                const int want_nt_p4 = (want_nt > 0) || (want_nt == 0 && (size_t)row_len * 16u >= (4u << 20));
                if (want_nt_p4 && dp_rem == 0u) {
                    any_nt = 1;
                    for (; t + 4 <= t1; t += 4) {
                        __m256 a0 = _mm256_loadu_ps(oa0 + 2 * t), b0 = _mm256_loadu_ps(ob0 + 2 * t);
                        __m256 fa0 = _mm256_fmaddsub_ps(a0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(a0, a0, 0xB1), w0i));
                        __m256 fb0 = _mm256_fmaddsub_ps(b0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(b0, b0, 0xB1), w0i));
                        __m256 c0_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));
                        __m256 c0_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));

                        __m256 w1r = _mm256_fnmadd_ps(w0i, ve1i, _mm256_mul_ps(w0r, ve1r));
                        __m256 w1i = _mm256_fmadd_ps(w0i, ve1r, _mm256_mul_ps(w0r, ve1i));
                        __m256 a1 = _mm256_loadu_ps(oa1 + 2 * t), b1 = _mm256_loadu_ps(ob1 + 2 * t);
                        __m256 fa1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                        __m256 fb1 = _mm256_fmaddsub_ps(b1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(b1, b1, 0xB1), w1i));
                        __m256 c1_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));
                        __m256 c1_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));

                        __m256 w2r = _mm256_fnmadd_ps(w0i, ve2i, _mm256_mul_ps(w0r, ve2r));
                        __m256 w2i = _mm256_fmadd_ps(w0i, ve2r, _mm256_mul_ps(w0r, ve2i));
                        __m256 a2 = _mm256_loadu_ps(oa2 + 2 * t), b2 = _mm256_loadu_ps(ob2 + 2 * t);
                        __m256 fa2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
                        __m256 fb2 = _mm256_fmaddsub_ps(b2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(b2, b2, 0xB1), w2i));
                        __m256 c2_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa2), _mm256_castps_pd(fb2)));
                        __m256 c2_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa2), _mm256_castps_pd(fb2)));

                        __m256 w3r = _mm256_fnmadd_ps(w0i, ve3i, _mm256_mul_ps(w0r, ve3r));
                        __m256 w3i = _mm256_fmadd_ps(w0i, ve3r, _mm256_mul_ps(w0r, ve3i));
                        __m256 a3 = _mm256_loadu_ps(oa3 + 2 * t), b3 = _mm256_loadu_ps(ob3 + 2 * t);
                        __m256 fa3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));
                        __m256 fb3 = _mm256_fmaddsub_ps(b3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(b3, b3, 0xB1), w3i));
                        __m256 c3_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa3), _mm256_castps_pd(fb3)));
                        __m256 c3_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa3), _mm256_castps_pd(fb3)));

                        float *dp = dst4 + 4 * (i + t * 4);
                        _mm256_stream_ps(dp +  0, _mm256_permute2f128_ps(c0_02, c1_02, 0x20));
                        _mm256_stream_ps(dp +  8, _mm256_permute2f128_ps(c2_02, c3_02, 0x20));
                        _mm256_stream_ps(dp + 16, _mm256_permute2f128_ps(c0_13, c1_13, 0x20));
                        _mm256_stream_ps(dp + 24, _mm256_permute2f128_ps(c2_13, c3_13, 0x20));
                        _mm256_stream_ps(dp + 32, _mm256_permute2f128_ps(c0_02, c1_02, 0x31));
                        _mm256_stream_ps(dp + 40, _mm256_permute2f128_ps(c2_02, c3_02, 0x31));
                        _mm256_stream_ps(dp + 48, _mm256_permute2f128_ps(c0_13, c1_13, 0x31));
                        _mm256_stream_ps(dp + 56, _mm256_permute2f128_ps(c2_13, c3_13, 0x31));

                        __m256 nw0r = _mm256_fnmadd_ps(w0i, ve4Pi, _mm256_mul_ps(w0r, ve4Pr));
                        __m256 nw0i = _mm256_fmadd_ps(w0i, ve4Pr, _mm256_mul_ps(w0r, ve4Pi));
                        w0r = nw0r; w0i = nw0i;
                    }
                } else if (want_nt_p4 && dp_rem == 16u) {
                    any_nt = 1;
                    int has_prev = 0;
                    __m256 prev_c3_13 = _mm256_setzero_ps();
                    for (; t + 4 <= t1; t += 4) {
                        __m256 w1r = _mm256_fnmadd_ps(w0i, ve1i, _mm256_mul_ps(w0r, ve1r));
                        __m256 w1i = _mm256_fmadd_ps(w0i, ve1r, _mm256_mul_ps(w0r, ve1i));
                        __m256 w2r = _mm256_fnmadd_ps(w0i, ve2i, _mm256_mul_ps(w0r, ve2r));
                        __m256 w2i = _mm256_fmadd_ps(w0i, ve2r, _mm256_mul_ps(w0r, ve2i));
                        __m256 w3r = _mm256_fnmadd_ps(w0i, ve3i, _mm256_mul_ps(w0r, ve3r));
                        __m256 w3i = _mm256_fmadd_ps(w0i, ve3r, _mm256_mul_ps(w0r, ve3i));

                        __m256 a0 = _mm256_loadu_ps(oa0 + 2 * t), b0 = _mm256_loadu_ps(ob0 + 2 * t);
                        __m256 fa0 = _mm256_fmaddsub_ps(a0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(a0, a0, 0xB1), w0i));
                        __m256 fb0 = _mm256_fmaddsub_ps(b0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(b0, b0, 0xB1), w0i));
                        __m256 c0_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));
                        __m256 c0_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));

                        __m256 a1 = _mm256_loadu_ps(oa1 + 2 * t), b1 = _mm256_loadu_ps(ob1 + 2 * t);
                        __m256 fa1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                        __m256 fb1 = _mm256_fmaddsub_ps(b1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(b1, b1, 0xB1), w1i));
                        __m256 c1_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));
                        __m256 c1_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));

                        __m256 a2 = _mm256_loadu_ps(oa2 + 2 * t), b2 = _mm256_loadu_ps(ob2 + 2 * t);
                        __m256 fa2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
                        __m256 fb2 = _mm256_fmaddsub_ps(b2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(b2, b2, 0xB1), w2i));
                        __m256 c2_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa2), _mm256_castps_pd(fb2)));
                        __m256 c2_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa2), _mm256_castps_pd(fb2)));

                        __m256 a3 = _mm256_loadu_ps(oa3 + 2 * t), b3 = _mm256_loadu_ps(ob3 + 2 * t);
                        __m256 fa3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));
                        __m256 fb3 = _mm256_fmaddsub_ps(b3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(b3, b3, 0xB1), w3i));
                        __m256 c3_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa3), _mm256_castps_pd(fb3)));
                        __m256 c3_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa3), _mm256_castps_pd(fb3)));

                        float *dp = dst4 + 4 * (i + t * 4);
                        if (!has_prev) {
                            _mm_store_ps(dp, _mm256_castps256_ps128(c0_02));
                            has_prev = 1;
                        } else {
                            _mm256_stream_ps(dp - 4, _mm256_permute2f128_ps(prev_c3_13, c0_02, 0x21));
                        }
                        _mm256_stream_ps(dp +  4, _mm256_permute2f128_ps(c1_02, c2_02, 0x20));
                        _mm256_stream_ps(dp + 12, _mm256_permute2f128_ps(c3_02, c0_13, 0x20));
                        _mm256_stream_ps(dp + 20, _mm256_permute2f128_ps(c1_13, c2_13, 0x20));
                        _mm256_stream_ps(dp + 28, _mm256_permute2f128_ps(c3_13, c0_02, 0x30));
                        _mm256_stream_ps(dp + 36, _mm256_permute2f128_ps(c1_02, c2_02, 0x31));
                        _mm256_stream_ps(dp + 44, _mm256_permute2f128_ps(c3_02, c0_13, 0x31));
                        _mm256_stream_ps(dp + 52, _mm256_permute2f128_ps(c1_13, c2_13, 0x31));
                        prev_c3_13 = c3_13;

                        __m256 nw0r = _mm256_fnmadd_ps(w0i, ve4Pi, _mm256_mul_ps(w0r, ve4Pr));
                        __m256 nw0i = _mm256_fmadd_ps(w0i, ve4Pr, _mm256_mul_ps(w0r, ve4Pi));
                        w0r = nw0r; w0i = nw0i;
                    }
                    if (has_prev) {
                        _mm_store_ps(dst4 + 4 * (i + t * 4) - 4, _mm256_extractf128_ps(prev_c3_13, 1));
                    }
                } else {
                    for (; t + 4 <= t1; t += 4) {
                        __m256 a0 = _mm256_loadu_ps(oa0 + 2 * t), b0 = _mm256_loadu_ps(ob0 + 2 * t);
                        __m256 fa0 = _mm256_fmaddsub_ps(a0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(a0, a0, 0xB1), w0i));
                        __m256 fb0 = _mm256_fmaddsub_ps(b0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(b0, b0, 0xB1), w0i));
                        __m256 c0_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));
                        __m256 c0_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));

                        __m256 w1r = _mm256_fnmadd_ps(w0i, ve1i, _mm256_mul_ps(w0r, ve1r));
                        __m256 w1i = _mm256_fmadd_ps(w0i, ve1r, _mm256_mul_ps(w0r, ve1i));
                        __m256 a1 = _mm256_loadu_ps(oa1 + 2 * t), b1 = _mm256_loadu_ps(ob1 + 2 * t);
                        __m256 fa1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                        __m256 fb1 = _mm256_fmaddsub_ps(b1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(b1, b1, 0xB1), w1i));
                        __m256 c1_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));
                        __m256 c1_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));

                        __m256 w2r = _mm256_fnmadd_ps(w0i, ve2i, _mm256_mul_ps(w0r, ve2r));
                        __m256 w2i = _mm256_fmadd_ps(w0i, ve2r, _mm256_mul_ps(w0r, ve2i));
                        __m256 a2 = _mm256_loadu_ps(oa2 + 2 * t), b2 = _mm256_loadu_ps(ob2 + 2 * t);
                        __m256 fa2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
                        __m256 fb2 = _mm256_fmaddsub_ps(b2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(b2, b2, 0xB1), w2i));
                        __m256 c2_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa2), _mm256_castps_pd(fb2)));
                        __m256 c2_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa2), _mm256_castps_pd(fb2)));

                        __m256 w3r = _mm256_fnmadd_ps(w0i, ve3i, _mm256_mul_ps(w0r, ve3r));
                        __m256 w3i = _mm256_fmadd_ps(w0i, ve3r, _mm256_mul_ps(w0r, ve3i));
                        __m256 a3 = _mm256_loadu_ps(oa3 + 2 * t), b3 = _mm256_loadu_ps(ob3 + 2 * t);
                        __m256 fa3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));
                        __m256 fb3 = _mm256_fmaddsub_ps(b3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(b3, b3, 0xB1), w3i));
                        __m256 c3_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa3), _mm256_castps_pd(fb3)));
                        __m256 c3_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa3), _mm256_castps_pd(fb3)));

                        float *dp = dst4 + 4 * (i + t * 4);
                        _mm256_storeu_ps(dp +  0, _mm256_permute2f128_ps(c0_02, c1_02, 0x20));
                        _mm256_storeu_ps(dp +  8, _mm256_permute2f128_ps(c2_02, c3_02, 0x20));
                        _mm256_storeu_ps(dp + 16, _mm256_permute2f128_ps(c0_13, c1_13, 0x20));
                        _mm256_storeu_ps(dp + 24, _mm256_permute2f128_ps(c2_13, c3_13, 0x20));
                        _mm256_storeu_ps(dp + 32, _mm256_permute2f128_ps(c0_02, c1_02, 0x31));
                        _mm256_storeu_ps(dp + 40, _mm256_permute2f128_ps(c2_02, c3_02, 0x31));
                        _mm256_storeu_ps(dp + 48, _mm256_permute2f128_ps(c0_13, c1_13, 0x31));
                        _mm256_storeu_ps(dp + 56, _mm256_permute2f128_ps(c2_13, c3_13, 0x31));

                        __m256 nw0r = _mm256_fnmadd_ps(w0i, ve4Pi, _mm256_mul_ps(w0r, ve4Pr));
                        __m256 nw0i = _mm256_fmadd_ps(w0i, ve4Pr, _mm256_mul_ps(w0r, ve4Pi));
                        w0r = nw0r; w0i = nw0i;
                    }
                }
            } else if (P == 2) {
                const float *oa0 = outA_all + 2 * (0 * M_ld + q0);
                const float *oa1 = outA_all + 2 * (1 * M_ld + q0);
                const float *ob0 = outB_all + 2 * (0 * M_ld + q0);
                const float *ob1 = outB_all + 2 * (1 * M_ld + q0);
                const uintptr_t dp_rem = ((uintptr_t)(dst4 + 4 * (i + t * 2))) & 31u;
                const int do_nt_p2c = (want_nt > 0) || (want_nt == 0 && (size_t)row_len * 16u >= (4u << 20));
                const int nt_m = (do_nt_p2c && dp_rem == 0u) ? 1 : ((do_nt_p2c && dp_rem == 16u) ? 2 : 0);
                if (nt_m) any_nt = 1;
                for (; t + 4 <= t1; t += 4) {
                    __m256 a0 = _mm256_loadu_ps(oa0 + 2 * t), b0 = _mm256_loadu_ps(ob0 + 2 * t);
                    __m256 fa0 = _mm256_fmaddsub_ps(a0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(a0, a0, 0xB1), w0i));
                    __m256 fb0 = _mm256_fmaddsub_ps(b0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(b0, b0, 0xB1), w0i));
                    __m256 c0_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));
                    __m256 c0_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));

                    __m256 w1r = _mm256_fnmadd_ps(w0i, ve1i, _mm256_mul_ps(w0r, ve1r));
                    __m256 w1i = _mm256_fmadd_ps(w0i, ve1r, _mm256_mul_ps(w0r, ve1i));
                    __m256 a1 = _mm256_loadu_ps(oa1 + 2 * t), b1 = _mm256_loadu_ps(ob1 + 2 * t);
                    __m256 fa1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                    __m256 fb1 = _mm256_fmaddsub_ps(b1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(b1, b1, 0xB1), w1i));
                    __m256 c1_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));
                    __m256 c1_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));

                    float *dp = dst4 + 4 * (i + t * 2);
                    __m256 v0 = _mm256_permute2f128_ps(c0_02, c1_02, 0x20);
                    __m256 v1 = _mm256_permute2f128_ps(c0_13, c1_13, 0x20);
                    __m256 v2 = _mm256_permute2f128_ps(c0_02, c1_02, 0x31);
                    __m256 v3 = _mm256_permute2f128_ps(c0_13, c1_13, 0x31);
                    if (nt_m == 1) {
                        _mm256_stream_ps(dp +  0, v0);
                        _mm256_stream_ps(dp +  8, v1);
                        _mm256_stream_ps(dp + 16, v2);
                        _mm256_stream_ps(dp + 24, v3);
                    } else if (nt_m == 2) {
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

                    __m256 nw0r = _mm256_fnmadd_ps(w0i, ve4Pi, _mm256_mul_ps(w0r, ve4Pr));
                    __m256 nw0i = _mm256_fmadd_ps(w0i, ve4Pr, _mm256_mul_ps(w0r, ve4Pi));
                    w0r = nw0r; w0i = nw0i;
                }
            } else {
                const int do_nt_gen = (want_nt > 0 && P <= 16);
                _Alignas(32) float nt_tmp[4 * 16 * 4];
                for (; t + 4 <= t1; t += 4) {
                    __m256 wr = w0r, wi = w0i;
                    float *dp = dst4 + 4 * (i + t * P);
                    float *wb = do_nt_gen ? nt_tmp : dp;
                    for (int64_t r = 0; r < P; r++) {
                        __m256 a = _mm256_loadu_ps(outA_all + 2 * (r * M_ld + q0 + t));
                        __m256 as = _mm256_shuffle_ps(a, a, 0xB1);
                        __m256 fa = _mm256_fmaddsub_ps(a, wr, _mm256_mul_ps(as, wi));

                        __m256 b = _mm256_loadu_ps(outB_all + 2 * (r * M_ld + q0 + t));
                        __m256 bs = _mm256_shuffle_ps(b, b, 0xB1);
                        __m256 fb = _mm256_fmaddsub_ps(b, wr, _mm256_mul_ps(bs, wi));

                        __m256d da = _mm256_castps_pd(fa), db = _mm256_castps_pd(fb);
                        __m256 c02 = _mm256_castpd_ps(_mm256_unpacklo_pd(da, db));
                        __m256 c13 = _mm256_castpd_ps(_mm256_unpackhi_pd(da, db));
                        _mm_storeu_ps(wb + 4 * (0 * P + r), _mm256_castps256_ps128(c02));
                        _mm_storeu_ps(wb + 4 * (1 * P + r), _mm256_castps256_ps128(c13));
                        _mm_storeu_ps(wb + 4 * (2 * P + r), _mm256_extractf128_ps(c02, 1));
                        _mm_storeu_ps(wb + 4 * (3 * P + r), _mm256_extractf128_ps(c13, 1));

                        __m256 nwr = _mm256_fnmadd_ps(wi, ve1i, _mm256_mul_ps(wr, ve1r));
                        __m256 nwi = _mm256_fmadd_ps(wi, ve1r, _mm256_mul_ps(wr, ve1i));
                        wr = nwr; wi = nwi;
                    }
                    if (do_nt_gen) {
                        const int64_t nf = 16 * P;
                        uintptr_t rem = ((uintptr_t)dp) & 31u;
                        if (rem == 0u) {
                            any_nt = 1;
                            for (int64_t f = 0; f < nf; f += 8) _mm256_stream_ps(dp + f, _mm256_load_ps(nt_tmp + f));
                        } else if (rem == 16u) {
                            any_nt = 1;
                            _mm_stream_ps(dp, _mm_load_ps(nt_tmp));
                            for (int64_t f = 4; f + 8 <= nf; f += 8) _mm256_stream_ps(dp + f, _mm256_loadu_ps(nt_tmp + f));
                            _mm_stream_ps(dp + nf - 4, _mm_load_ps(nt_tmp + nf - 4));
                        } else {
                            for (int64_t f = 0; f < nf; f += 8) _mm256_storeu_ps(dp + f, _mm256_load_ps(nt_tmp + f));
                        }
                    }
                    __m256 nw0r = _mm256_fnmadd_ps(w0i, ve4Pi, _mm256_mul_ps(w0r, ve4Pr));
                    __m256 nw0i = _mm256_fmadd_ps(w0i, ve4Pr, _mm256_mul_ps(w0r, ve4Pi));
                    w0r = nw0r; w0i = nw0i;
                }
            }
            if (t < t1) {
                int64_t kt = k_start + i + t * P;
                double ct = -((double)kt + u_fft) * df * u0; ct -= floor(ct);
                double rr = cos(VN_TWO_PI * ct), ri = sin(VN_TWO_PI * ct);
                for (; t < t1; t++) {
                    float *dp = dst4 + 4 * (i + t * P);
                    for (int64_t r = 0; r < P; r++) {
                        float rrf = (float)rr, rif = (float)ri;
                        const float *oa = outA_all + 2 * (r * M_ld + q0 + t);
                        const float *ob = outB_all + 2 * (r * M_ld + q0 + t);
                        float ar = oa[0], ai = oa[1], br = ob[0], bi = ob[1];
                        dp[4 * r + 0] = ar * rrf - ai * rif;
                        dp[4 * r + 1] = ar * rif + ai * rrf;
                        dp[4 * r + 2] = br * rrf - bi * rif;
                        dp[4 * r + 3] = br * rif + bi * rrf;
                        double tr = rr * e1r - ri * e1i; ri = rr * e1i + ri * e1r; rr = tr;
                    }
                }
            }
        }
        i += chunk * P;
        g += chunk;
    }
    if (any_nt) _mm_sfence();
#else
    (void)want_nt;
    (void)bin_mask;
    int64_t g = 0;
    const int64_t reanc_mask = phase64 ? 63 : 255;
    while (g < n_groups) {
        int64_t q0 = ((k_start + i) / P) % M;
        if (q0 < 0) q0 += M;
        int64_t chunk = n_groups - g;
        if (q0 + chunk > M) chunk = M - q0;
        double rr = 1.0, ri = 0.0;
        for (int64_t t = 0; t < chunk; t++) {
            if ((t & reanc_mask) == 0) {
                int64_t kt = k_start + i + t * P;
                double ct = -((double)kt + u_fft) * df * u0; ct -= floor(ct);
                rr = cos(VN_TWO_PI * ct); ri = sin(VN_TWO_PI * ct);
            }
            float *dp = dst4 + 4 * (i + t * P);
            for (int64_t r = 0; r < P; r++) {
                float rrf = (float)rr, rif = (float)ri;
                const float *oa = outA_all + 2 * (r * M_ld + q0 + t);
                const float *ob = outB_all + 2 * (r * M_ld + q0 + t);
                float ar = oa[0], ai = oa[1], br = ob[0], bi = ob[1];
                dp[4 * r + 0] = ar * rrf - ai * rif;
                dp[4 * r + 1] = ar * rif + ai * rrf;
                dp[4 * r + 2] = br * rrf - bi * rif;
                dp[4 * r + 3] = br * rif + bi * rrf;
                double tr = rr * e1r - ri * e1i; ri = rr * e1i + ri * e1r; rr = tr;
            }
        }
        i += chunk * P;
        g += chunk;
    }
#endif

    for (; i < row_len; i++) {
        if (i < act_lo || i >= act_hi) continue;
        int64_t k = k_start + i;
        int64_t r = k % P;
        if (r < 0) r += P;
        int64_t q = ((k - r) / P) % M;
        if (q < 0) q += M;
        double cyc = -((double)k + u_fft) * df * u0; cyc -= floor(cyc);
        float rrf = (float)cos(VN_TWO_PI * cyc), rif = (float)sin(VN_TWO_PI * cyc);
        const float *oa = outA_all + 2 * (r * M_ld + q);
        const float *ob = outB_all + 2 * (r * M_ld + q);
        float ar = oa[0], ai = oa[1], br = ob[0], bi = ob[1];
        float *dp = dst4 + 4 * i;
        dp[0] = ar * rrf - ai * rif; dp[1] = ar * rif + ai * rrf;
        dp[2] = br * rrf - bi * rif; dp[3] = br * rif + bi * rrf;
    }
}

static void extract_complex_row_contig(const float *outA_all, const float *outB_all, int64_t M, int64_t M_ld, int64_t P,
                                       int64_t k_start, int64_t row_len, double df, double u0, double u_fft,
                                       int phase64, int want_nt, float *dst4) {
    extract_complex_row_contig_range(outA_all, outB_all, M, M_ld, P, k_start, row_len, 0, row_len, NULL,
                                     df, u0, u_fft, phase64, want_nt, dst4);
}

#if VN_USE_AVX2
static inline void fstat_c4x4_regs(const float *src, int64_t src_ld,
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

static inline void fstat_r4_b4(const float *X0, const float *X1, const float *X2, const float *X3,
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

static inline void fstat_r4_eval_one(const fftwf_complex *sub, int64_t Q, int64_t Q_ld, int64_t q_mod,
                                     int64_t r_sub, int64_t P_sub,
                                     float *re_out, float *im_out) {
    int64_t m = q_mod / Q;
    int64_t q = q_mod - m * Q;
    double ang = (-VN_TWO_PI * ((double)q + (double)r_sub / (double)P_sub)) / (double)(4 * Q);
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

/* Fused L1-tiled Radix-4 combine + P=2 power assemble directly from sub_a/sub_b -> dst. */
static void fstat_r4_combine_assemble_p2(const vn_fft_r4 *r4,
                                         const fftwf_complex *sub_a, const fftwf_complex *sub_b,
                                         int64_t k_start, int64_t row_len,
                                         float fA, float fB, float f2C, int want_nt, float *dst) {
    const int64_t Q = r4->Q, Q_ld = r4->Q_ld, M = 4 * Q;
    const size_t sub_ld = (size_t)(4 * Q_ld);
    int64_t r0 = k_start & 1;
    int64_t i_align = (r0 == 0) ? 0 : 1;
    if (i_align > row_len) i_align = row_len;

    if (i_align == 1) {
        int64_t k = k_start;
        int64_t r = k & 1;
        int64_t qm = ((k - r) / 2) % M;
        if (qm < 0) qm += M;
        float ar, ai, br, bi;
        fstat_r4_eval_one(sub_a + (size_t)r * sub_ld, Q, Q_ld, qm, r, 2, &ar, &ai);
        fstat_r4_eval_one(sub_b + (size_t)r * sub_ld, Q, Q_ld, qm, r, 2, &br, &bi);
        dst[0] = fB * (ar * ar + ai * ai) + fA * (br * br + bi * bi) + f2C * (ar * br + ai * bi);
    }

    int64_t n_groups = (row_len - i_align) / 2;
    int64_t i_tail = i_align + n_groups * 2;
    if (i_tail < row_len) {
        int64_t k = k_start + i_tail;
        int64_t r = k & 1;
        int64_t qm = ((k - r) / 2) % M;
        if (qm < 0) qm += M;
        float ar, ai, br, bi;
        fstat_r4_eval_one(sub_a + (size_t)r * sub_ld, Q, Q_ld, qm, r, 2, &ar, &ai);
        fstat_r4_eval_one(sub_b + (size_t)r * sub_ld, Q, Q_ld, qm, r, 2, &br, &bi);
        dst[i_tail] = fB * (ar * ar + ai * ai) + fA * (br * br + bi * bi) + f2C * (ar * br + ai * bi);
    }
    if (n_groups <= 0) return;

    int64_t s1_lo = ((k_start + i_align) / 2) % M;
    if (s1_lo < 0) s1_lo += M;
    int64_t s1_hi = (s1_lo + n_groups <= M) ? (s1_lo + n_groups) : M;
    int64_t s2_hi = (s1_lo + n_groups > M) ? (s1_lo + n_groups - M) : 0;

    const double d1 = -VN_TWO_PI / (double)M;
    const double d4 = 4.0 * d1;
    const __m256 vs4r = _mm256_set1_ps((float)cos(d4)), vs4i = _mm256_set1_ps((float)sin(d4));
    const __m256 vsign_m = _mm256_setr_ps(1.0f, -1.0f, 1.0f, -1.0f, 1.0f, -1.0f, 1.0f, -1.0f);
    const double dblk_r4 = 64.0 * d1;
    const double dbr_r4 = cos(dblk_r4), dbi_r4 = sin(dblk_r4);
    float r4_lr[8], r4_li[8];
    for (int l = 0; l < 4; l++) {
        r4_lr[2 * l] = r4_lr[2 * l + 1] = (float)cos(d1 * (double)l);
        r4_li[2 * l] = r4_li[2 * l + 1] = (float)sin(d1 * (double)l);
    }
    const __m256 vr4lr = _mm256_loadu_ps(r4_lr), vr4li = _mm256_loadu_ps(r4_li);
    const __m256 vfA = _mm256_set1_ps(fA), vfB = _mm256_set1_ps(fB), vf2C = _mm256_set1_ps(f2C);

    const double ang_r1 = -VN_TWO_PI / (double)(2 * M);
    const __m256 ver1r = _mm256_set1_ps((float)cos(ang_r1)), ver1i = _mm256_set1_ps((float)sin(ang_r1));
    float qa[4][2][2 * 64];
    float qb[4][2][2 * 64];
    double br_r4 = 1.0, bi_r4 = 0.0;
    int any_nt = 0;

    for (int64_t q0 = 0; q0 < Q; q0 += 64) {
        if ((q0 & 4095) == 0) { br_r4 = cos(d1 * (double)q0); bi_r4 = sin(d1 * (double)q0); }
        double cur_br = br_r4, cur_bi = bi_r4;
        {
            double tr = br_r4 * dbr_r4 - bi_r4 * dbi_r4;
            bi_r4 = br_r4 * dbi_r4 + bi_r4 * dbr_r4;
            br_r4 = tr;
        }
        int any_m = 0;
        for (int m = 0; m < 4; m++) {
            int64_t blo = (int64_t)m * Q + q0, bhi = blo + 64;
            if ((bhi > s1_lo && blo < s1_hi) || (blo < s2_hi)) { any_m = 1; break; }
        }
        if (!any_m) continue;

        __m256 vb0r = _mm256_set1_ps((float)cur_br), vb0i = _mm256_set1_ps((float)cur_bi);
        __m256 w1r_init0 = _mm256_fnmadd_ps(vb0i, vr4li, _mm256_mul_ps(vb0r, vr4lr));
        __m256 w1i_init0 = _mm256_fmadd_ps(vb0i, vr4lr, _mm256_mul_ps(vb0r, vr4li));

        for (int r = 0; r < 2; r++) {
            const float *Xa0 = (const float *)(sub_a + (size_t)r * sub_ld + 0 * Q_ld) + 2 * q0;
            const float *Xa1 = (const float *)(sub_a + (size_t)r * sub_ld + 1 * Q_ld) + 2 * q0;
            const float *Xa2 = (const float *)(sub_a + (size_t)r * sub_ld + 2 * Q_ld) + 2 * q0;
            const float *Xa3 = (const float *)(sub_a + (size_t)r * sub_ld + 3 * Q_ld) + 2 * q0;
            const float *Xb0 = (const float *)(sub_b + (size_t)r * sub_ld + 0 * Q_ld) + 2 * q0;
            const float *Xb1 = (const float *)(sub_b + (size_t)r * sub_ld + 1 * Q_ld) + 2 * q0;
            const float *Xb2 = (const float *)(sub_b + (size_t)r * sub_ld + 2 * Q_ld) + 2 * q0;
            const float *Xb3 = (const float *)(sub_b + (size_t)r * sub_ld + 3 * Q_ld) + 2 * q0;
            __m256 w1r = (r == 0) ? w1r_init0 : _mm256_fnmadd_ps(w1i_init0, ver1i, _mm256_mul_ps(w1r_init0, ver1r));
            __m256 w1i = (r == 0) ? w1i_init0 : _mm256_fmadd_ps(w1i_init0, ver1r, _mm256_mul_ps(w1r_init0, ver1i));
            for (int64_t t = 0; t < 64; t += 4) {
                __m256 y0, y1, y2, y3;
                fstat_r4_b4(Xa0 + 2 * t, Xa1 + 2 * t, Xa2 + 2 * t, Xa3 + 2 * t, w1r, w1i, vsign_m, &y0, &y1, &y2, &y3);
                _mm256_storeu_ps(&qa[0][r][2 * t], y0); _mm256_storeu_ps(&qa[1][r][2 * t], y1);
                _mm256_storeu_ps(&qa[2][r][2 * t], y2); _mm256_storeu_ps(&qa[3][r][2 * t], y3);
                fstat_r4_b4(Xb0 + 2 * t, Xb1 + 2 * t, Xb2 + 2 * t, Xb3 + 2 * t, w1r, w1i, vsign_m, &y0, &y1, &y2, &y3);
                _mm256_storeu_ps(&qb[0][r][2 * t], y0); _mm256_storeu_ps(&qb[1][r][2 * t], y1);
                _mm256_storeu_ps(&qb[2][r][2 * t], y2); _mm256_storeu_ps(&qb[3][r][2 * t], y3);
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
                const int do_nt_seg = (want_nt > 0) && (((uintptr_t)dp0 & 31u) == 0u);
                if (do_nt_seg) any_nt = 1;
                int64_t t = lo;
                for (; t + 8 <= hi; t += 8) {
                    __m256 a00 = _mm256_loadu_ps(&qa[m][0][2 * t]), a01 = _mm256_loadu_ps(&qa[m][0][2 * t + 8]);
                    __m256 alo0 = _mm256_permute2f128_ps(a00, a01, 0x20), ahi0 = _mm256_permute2f128_ps(a00, a01, 0x31);
                    __m256 ar0 = _mm256_shuffle_ps(alo0, ahi0, 0x88), ai0 = _mm256_shuffle_ps(alo0, ahi0, 0xDD);
                    __m256 b00 = _mm256_loadu_ps(&qb[m][0][2 * t]), b01 = _mm256_loadu_ps(&qb[m][0][2 * t + 8]);
                    __m256 blo0 = _mm256_permute2f128_ps(b00, b01, 0x20), bhi0 = _mm256_permute2f128_ps(b00, b01, 0x31);
                    __m256 br0 = _mm256_shuffle_ps(blo0, bhi0, 0x88), bi0 = _mm256_shuffle_ps(blo0, bhi0, 0xDD);
                    __m256 v0 = _mm256_fmadd_ps(vfB, _mm256_fmadd_ps(ar0, ar0, _mm256_mul_ps(ai0, ai0)),
                                _mm256_fmadd_ps(vfA, _mm256_fmadd_ps(br0, br0, _mm256_mul_ps(bi0, bi0)),
                                                _mm256_mul_ps(vf2C, _mm256_fmadd_ps(ar0, br0, _mm256_mul_ps(ai0, bi0)))));

                    __m256 a10 = _mm256_loadu_ps(&qa[m][1][2 * t]), a11 = _mm256_loadu_ps(&qa[m][1][2 * t + 8]);
                    __m256 alo1 = _mm256_permute2f128_ps(a10, a11, 0x20), ahi1 = _mm256_permute2f128_ps(a10, a11, 0x31);
                    __m256 ar1 = _mm256_shuffle_ps(alo1, ahi1, 0x88), ai1 = _mm256_shuffle_ps(alo1, ahi1, 0xDD);
                    __m256 b10 = _mm256_loadu_ps(&qb[m][1][2 * t]), b11 = _mm256_loadu_ps(&qb[m][1][2 * t + 8]);
                    __m256 blo1 = _mm256_permute2f128_ps(b10, b11, 0x20), bhi1 = _mm256_permute2f128_ps(b10, b11, 0x31);
                    __m256 br1 = _mm256_shuffle_ps(blo1, bhi1, 0x88), bi1 = _mm256_shuffle_ps(blo1, bhi1, 0xDD);
                    __m256 v1 = _mm256_fmadd_ps(vfB, _mm256_fmadd_ps(ar1, ar1, _mm256_mul_ps(ai1, ai1)),
                                _mm256_fmadd_ps(vfA, _mm256_fmadd_ps(br1, br1, _mm256_mul_ps(bi1, bi1)),
                                                _mm256_mul_ps(vf2C, _mm256_fmadd_ps(ar1, br1, _mm256_mul_ps(ai1, bi1)))));

                    __m256 vlo = _mm256_unpacklo_ps(v0, v1), vhi = _mm256_unpackhi_ps(v0, v1);
                    __m256 r0 = _mm256_permute2f128_ps(vlo, vhi, 0x20);
                    __m256 r1 = _mm256_permute2f128_ps(vlo, vhi, 0x31);
                    float *dp = dp0 + 2 * (t - lo);
                    if (do_nt_seg) {
                        _mm256_stream_ps(dp, r0);
                        _mm256_stream_ps(dp + 8, r1);
                    } else {
                        _mm256_storeu_ps(dp, r0);
                        _mm256_storeu_ps(dp + 8, r1);
                    }
                }
                for (; t < hi; t++) {
                    for (int r = 0; r < 2; r++) {
                        float ar = qa[m][r][2 * t], ai = qa[m][r][2 * t + 1];
                        float br = qb[m][r][2 * t], bi = qb[m][r][2 * t + 1];
                        dp0[2 * (t - lo) + r] = fB * (ar * ar + ai * ai) + fA * (br * br + bi * bi) + f2C * (ar * br + ai * bi);
                    }
                }
            }
        }
    }
    if (any_nt) _mm_sfence();
}

/* Fused L1-tiled Radix-4 combine + P=2 complex extract directly from sub_a/sub_b -> dst4.
 * Eliminates out_a/out_b round-trip (up to 4 MB) and DRAM RFO on P=2 complex designs (e1100..e1500, g1e13..g1e14)! */
static void fstat_r4_combine_extract_complex_p2(const vn_fft_r4 *r4,
                                                const fftwf_complex *sub_a, const fftwf_complex *sub_b,
                                                int64_t k_start, int64_t row_len,
                                                double df, double u0, double u_fft,
                                                int phase64, int want_nt, float *dst4) {
    const int64_t Q = r4->Q, Q_ld = r4->Q_ld, M = 4 * Q;
    const size_t sub_ld = (size_t)(4 * Q_ld);

    int64_t r0 = k_start & 1;
    int64_t i_align = (r0 == 0) ? 0 : 1;
    if (i_align > row_len) i_align = row_len;

    if (i_align == 1) {
        int64_t k = k_start, r = k & 1;
        int64_t qm = ((k - r) / 2) % M; if (qm < 0) qm += M;
        float ar, ai, br, bi;
        fstat_r4_eval_one(sub_a + (size_t)r * sub_ld, Q, Q_ld, qm, r, 2, &ar, &ai);
        fstat_r4_eval_one(sub_b + (size_t)r * sub_ld, Q, Q_ld, qm, r, 2, &br, &bi);
        double cyc = -((double)k + u_fft) * df * u0; cyc -= floor(cyc);
        float rrf = (float)cos(VN_TWO_PI * cyc), rif = (float)sin(VN_TWO_PI * cyc);
        dst4[0] = ar * rrf - ai * rif; dst4[1] = ar * rif + ai * rrf;
        dst4[2] = br * rrf - bi * rif; dst4[3] = br * rif + bi * rrf;
    }

    int64_t n_groups = (row_len - i_align) / 2;
    int64_t i_tail = i_align + n_groups * 2;
    if (i_tail < row_len) {
        int64_t k = k_start + i_tail, r = k & 1;
        int64_t qm = ((k - r) / 2) % M; if (qm < 0) qm += M;
        float ar, ai, br, bi;
        fstat_r4_eval_one(sub_a + (size_t)r * sub_ld, Q, Q_ld, qm, r, 2, &ar, &ai);
        fstat_r4_eval_one(sub_b + (size_t)r * sub_ld, Q, Q_ld, qm, r, 2, &br, &bi);
        double cyc = -((double)k + u_fft) * df * u0; cyc -= floor(cyc);
        float rrf = (float)cos(VN_TWO_PI * cyc), rif = (float)sin(VN_TWO_PI * cyc);
        float *dp = dst4 + 4 * i_tail;
        dp[0] = ar * rrf - ai * rif; dp[1] = ar * rif + ai * rrf;
        dp[2] = br * rrf - bi * rif; dp[3] = br * rif + bi * rrf;
    }
    if (n_groups <= 0) return;

    int64_t s1_lo = ((k_start + i_align) / 2) % M;
    if (s1_lo < 0) s1_lo += M;
    int64_t s1_hi = (s1_lo + n_groups <= M) ? (s1_lo + n_groups) : M;
    int64_t s2_hi = (s1_lo + n_groups > M) ? (s1_lo + n_groups - M) : 0;

    enum { Q_BLK = 64 };
    const double d1 = -VN_TWO_PI / (double)M;
    const double d4 = 4.0 * d1;
    const __m256 vs4r = _mm256_set1_ps((float)cos(d4)), vs4i = _mm256_set1_ps((float)sin(d4));
    const __m256 vsign_m = _mm256_setr_ps(1.0f, -1.0f, 1.0f, -1.0f, 1.0f, -1.0f, 1.0f, -1.0f);
    const double dblk_r4 = (double)Q_BLK * d1;
    const double dbr_r4 = cos(dblk_r4), dbi_r4 = sin(dblk_r4);
    float r4_lr[8], r4_li[8];
    for (int l = 0; l < 4; l++) {
        r4_lr[2 * l] = r4_lr[2 * l + 1] = (float)cos(d1 * (double)l);
        r4_li[2 * l] = r4_li[2 * l + 1] = (float)sin(d1 * (double)l);
    }
    const __m256 vr4lr = _mm256_loadu_ps(r4_lr), vr4li = _mm256_loadu_ps(r4_li);
    const double ang_r1 = -VN_TWO_PI / (double)(2 * M);
    const __m256 ver1r = _mm256_set1_ps((float)cos(ang_r1)), ver1i = _mm256_set1_ps((float)sin(ang_r1));

    const double dph1 = -df * u0;
    double d1_cyc = dph1 - floor(dph1);
    const double e1r = cos(VN_TWO_PI * d1_cyc), e1i = sin(VN_TWO_PI * d1_cyc);
    const __m256 ve1r = _mm256_set1_ps((float)e1r), ve1i = _mm256_set1_ps((float)e1i);
    double d2_cyc = 2.0 * dph1 - floor(2.0 * dph1);
    const double ePr = cos(VN_TWO_PI * d2_cyc), ePi = sin(VN_TWO_PI * d2_cyc);
    double d8_cyc = 8.0 * dph1 - floor(8.0 * dph1);
    const __m256 ve8r = _mm256_set1_ps((float)cos(VN_TWO_PI * d8_cyc));
    const __m256 ve8i = _mm256_set1_ps((float)sin(VN_TWO_PI * d8_cyc));
    double dblk_ext = (double)(2 * Q_BLK) * dph1; dblk_ext -= floor(dblk_ext);
    const double dbr_ext = cos(VN_TWO_PI * dblk_ext), dbi_ext = sin(VN_TWO_PI * dblk_ext);
    float ext_lr[8], ext_li[8];
    {
        double cr = 1.0, ci = 0.0;
        for (int l = 0; l < 4; l++) {
            ext_lr[2 * l] = ext_lr[2 * l + 1] = (float)cr;
            ext_li[2 * l] = ext_li[2 * l + 1] = (float)ci;
            double tr = cr * ePr - ci * ePi; ci = cr * ePi + ci * ePr; cr = tr;
        }
    }
    const __m256 vext_lr = _mm256_loadu_ps(ext_lr), vext_li = _mm256_loadu_ps(ext_li);
    const int do_nt = (want_nt > 0) || (want_nt == 0 && (size_t)row_len * 16u >= (4u << 20));
    int any_nt = 0;

    _Alignas(32) float qa[4][2][2 * Q_BLK];
    _Alignas(32) float qb[4][2][2 * Q_BLK];
    double br_r4 = 1.0, bi_r4 = 0.0;
    double ext_br1[4] = {1.0, 1.0, 1.0, 1.0}, ext_bi1[4] = {0.0, 0.0, 0.0, 0.0};
    double ext_br2[4] = {1.0, 1.0, 1.0, 1.0}, ext_bi2[4] = {0.0, 0.0, 0.0, 0.0};
    const int64_t k_align = k_start + i_align;
    const int64_t k_base1 = k_align - s1_lo * 2;
    const int64_t k_base2 = k_align + (M - s1_lo) * 2;

    for (int64_t q0 = 0; q0 < Q; q0 += Q_BLK) {
        int64_t qn = (q0 + Q_BLK <= Q) ? Q_BLK : (Q - q0);
        if (phase64 || (q0 & 4095) == 0) {
            br_r4 = cos(d1 * (double)q0); bi_r4 = sin(d1 * (double)q0);
            for (int m = 0; m < 4; m++) {
                int64_t qbase = (int64_t)m * Q + q0;
                double c1 = ((double)(k_base1 + qbase * 2) + u_fft) * dph1; c1 -= floor(c1);
                ext_br1[m] = cos(VN_TWO_PI * c1); ext_bi1[m] = sin(VN_TWO_PI * c1);
                if (s2_hi > 0) {
                    double c2 = ((double)(k_base2 + qbase * 2) + u_fft) * dph1; c2 -= floor(c2);
                    ext_br2[m] = cos(VN_TWO_PI * c2); ext_bi2[m] = sin(VN_TWO_PI * c2);
                }
            }
        }
        double cur_br = br_r4, cur_bi = bi_r4;
        if (!phase64) {
            double tr = br_r4 * dbr_r4 - bi_r4 * dbi_r4;
            bi_r4 = br_r4 * dbi_r4 + bi_r4 * dbr_r4;
            br_r4 = tr;
        }
        double cur_ebr1[4], cur_ebi1[4], cur_ebr2[4], cur_ebi2[4];
        for (int m = 0; m < 4; m++) {
            cur_ebr1[m] = ext_br1[m]; cur_ebi1[m] = ext_bi1[m];
            if (!phase64) {
                double tr = ext_br1[m] * dbr_ext - ext_bi1[m] * dbi_ext;
                ext_bi1[m] = ext_br1[m] * dbi_ext + ext_bi1[m] * dbr_ext;
                ext_br1[m] = tr;
            }
            if (s2_hi > 0) {
                cur_ebr2[m] = ext_br2[m]; cur_ebi2[m] = ext_bi2[m];
                if (!phase64) {
                    double tr2 = ext_br2[m] * dbr_ext - ext_bi2[m] * dbi_ext;
                    ext_bi2[m] = ext_br2[m] * dbi_ext + ext_bi2[m] * dbr_ext;
                    ext_br2[m] = tr2;
                }
            }
        }
        int any_m = 0;
        for (int m = 0; m < 4; m++) {
            int64_t blo = (int64_t)m * Q + q0, bhi = blo + qn;
            if ((bhi > s1_lo && blo < s1_hi) || (blo < s2_hi)) { any_m = 1; break; }
        }
        if (!any_m) continue;

        __m256 vb0r = _mm256_set1_ps((float)cur_br), vb0i = _mm256_set1_ps((float)cur_bi);
        __m256 w1r_init0 = _mm256_fnmadd_ps(vb0i, vr4li, _mm256_mul_ps(vb0r, vr4lr));
        __m256 w1i_init0 = _mm256_fmadd_ps(vb0i, vr4lr, _mm256_mul_ps(vb0r, vr4li));

        for (int r = 0; r < 2; r++) {
            const float *Xa0 = (const float *)(sub_a + (size_t)r * sub_ld + 0 * Q_ld) + 2 * q0;
            const float *Xa1 = (const float *)(sub_a + (size_t)r * sub_ld + 1 * Q_ld) + 2 * q0;
            const float *Xa2 = (const float *)(sub_a + (size_t)r * sub_ld + 2 * Q_ld) + 2 * q0;
            const float *Xa3 = (const float *)(sub_a + (size_t)r * sub_ld + 3 * Q_ld) + 2 * q0;
            const float *Xb0 = (const float *)(sub_b + (size_t)r * sub_ld + 0 * Q_ld) + 2 * q0;
            const float *Xb1 = (const float *)(sub_b + (size_t)r * sub_ld + 1 * Q_ld) + 2 * q0;
            const float *Xb2 = (const float *)(sub_b + (size_t)r * sub_ld + 2 * Q_ld) + 2 * q0;
            const float *Xb3 = (const float *)(sub_b + (size_t)r * sub_ld + 3 * Q_ld) + 2 * q0;
            __m256 w1r = (r == 0) ? w1r_init0 : _mm256_fnmadd_ps(w1i_init0, ver1i, _mm256_mul_ps(w1r_init0, ver1r));
            __m256 w1i = (r == 0) ? w1i_init0 : _mm256_fmadd_ps(w1i_init0, ver1r, _mm256_mul_ps(w1r_init0, ver1i));
            for (int64_t t = 0; t < qn; t += 4) {
                __m256 w2r = _mm256_fnmadd_ps(w1i, w1i, _mm256_mul_ps(w1r, w1r));
                __m256 w2i = _mm256_mul_ps(_mm256_add_ps(w1r, w1r), w1i);
                __m256 w3r = _mm256_fnmadd_ps(w1i, w2i, _mm256_mul_ps(w1r, w2r));
                __m256 w3i = _mm256_fmadd_ps(w1i, w2r, _mm256_mul_ps(w1r, w2i));
                {
                    __m256 a0 = _mm256_loadu_ps(Xa0 + 2 * t), a1 = _mm256_loadu_ps(Xa1 + 2 * t);
                    __m256 a2 = _mm256_loadu_ps(Xa2 + 2 * t), a3 = _mm256_loadu_ps(Xa3 + 2 * t);
                    __m256 t1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                    __m256 t2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
                    __m256 t3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));
                    __m256 s02 = _mm256_add_ps(a0, t2), d02 = _mm256_sub_ps(a0, t2);
                    __m256 s13 = _mm256_add_ps(t1, t3), d13 = _mm256_sub_ps(t1, t3);
                    __m256 md13 = _mm256_mul_ps(_mm256_shuffle_ps(d13, d13, 0xB1), vsign_m);
                    _mm256_store_ps(&qa[0][r][2 * t], _mm256_add_ps(s02, s13));
                    _mm256_store_ps(&qa[2][r][2 * t], _mm256_sub_ps(s02, s13));
                    _mm256_store_ps(&qa[1][r][2 * t], _mm256_add_ps(d02, md13));
                    _mm256_store_ps(&qa[3][r][2 * t], _mm256_sub_ps(d02, md13));
                }
                {
                    __m256 a0 = _mm256_loadu_ps(Xb0 + 2 * t), a1 = _mm256_loadu_ps(Xb1 + 2 * t);
                    __m256 a2 = _mm256_loadu_ps(Xb2 + 2 * t), a3 = _mm256_loadu_ps(Xb3 + 2 * t);
                    __m256 t1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                    __m256 t2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
                    __m256 t3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));
                    __m256 s02 = _mm256_add_ps(a0, t2), d02 = _mm256_sub_ps(a0, t2);
                    __m256 s13 = _mm256_add_ps(t1, t3), d13 = _mm256_sub_ps(t1, t3);
                    __m256 md13 = _mm256_mul_ps(_mm256_shuffle_ps(d13, d13, 0xB1), vsign_m);
                    _mm256_store_ps(&qb[0][r][2 * t], _mm256_add_ps(s02, s13));
                    _mm256_store_ps(&qb[2][r][2 * t], _mm256_sub_ps(s02, s13));
                    _mm256_store_ps(&qb[1][r][2 * t], _mm256_add_ps(d02, md13));
                    _mm256_store_ps(&qb[3][r][2 * t], _mm256_sub_ps(d02, md13));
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
                int64_t hi = (qbase + qn > shi) ? (shi - qbase) : qn;
                if (lo >= hi) continue;

                int64_t g0 = (seg == 0) ? (qbase + lo - s1_lo) : ((M - s1_lo) + qbase + lo);
                int64_t k_base = k_start + i_align + g0 * 2;
                __m256 b0r, b0i;
                if (lo == 0) {
                    b0r = _mm256_set1_ps((float)((seg == 0) ? cur_ebr1[m] : cur_ebr2[m]));
                    b0i = _mm256_set1_ps((float)((seg == 0) ? cur_ebi1[m] : cur_ebi2[m]));
                } else {
                    double cyc0 = -((double)k_base + u_fft) * df * u0; cyc0 -= floor(cyc0);
                    b0r = _mm256_set1_ps((float)cos(VN_TWO_PI * cyc0));
                    b0i = _mm256_set1_ps((float)sin(VN_TWO_PI * cyc0));
                }
                __m256 w0r = _mm256_fnmadd_ps(b0i, vext_li, _mm256_mul_ps(b0r, vext_lr));
                __m256 w0i = _mm256_fmadd_ps(b0i, vext_lr, _mm256_mul_ps(b0r, vext_li));

                float *dp0 = dst4 + 4 * (i_align + g0 * 2);
                uintptr_t dp_rem = ((uintptr_t)dp0) & 31u;
                const int nt_m = (do_nt && dp_rem == 0u) ? 1 : ((do_nt && dp_rem == 16u) ? 2 : 0);
                if (nt_m) any_nt = 1;
                int64_t t = lo;
                for (; t + 4 <= hi; t += 4) {
                    __m256 a0 = _mm256_loadu_ps(&qa[m][0][2 * t]), b0 = _mm256_loadu_ps(&qb[m][0][2 * t]);
                    __m256 fa0 = _mm256_fmaddsub_ps(a0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(a0, a0, 0xB1), w0i));
                    __m256 fb0 = _mm256_fmaddsub_ps(b0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(b0, b0, 0xB1), w0i));
                    __m256 c0_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));
                    __m256 c0_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));

                    __m256 w1r = _mm256_fnmadd_ps(w0i, ve1i, _mm256_mul_ps(w0r, ve1r));
                    __m256 w1i = _mm256_fmadd_ps(w0i, ve1r, _mm256_mul_ps(w0r, ve1i));
                    __m256 a1 = _mm256_loadu_ps(&qa[m][1][2 * t]), b1 = _mm256_loadu_ps(&qb[m][1][2 * t]);
                    __m256 fa1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                    __m256 fb1 = _mm256_fmaddsub_ps(b1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(b1, b1, 0xB1), w1i));
                    __m256 c1_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));
                    __m256 c1_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));

                    float *dp = dp0 + 8 * (t - lo);
                    __m256 v0 = _mm256_permute2f128_ps(c0_02, c1_02, 0x20);
                    __m256 v1 = _mm256_permute2f128_ps(c0_13, c1_13, 0x20);
                    __m256 v2 = _mm256_permute2f128_ps(c0_02, c1_02, 0x31);
                    __m256 v3 = _mm256_permute2f128_ps(c0_13, c1_13, 0x31);
                    if (nt_m == 1) {
                        _mm256_stream_ps(dp +  0, v0);
                        _mm256_stream_ps(dp +  8, v1);
                        _mm256_stream_ps(dp + 16, v2);
                        _mm256_stream_ps(dp + 24, v3);
                    } else if (nt_m == 2) {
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
                    __m256 nw0r = _mm256_fnmadd_ps(w0i, ve8i, _mm256_mul_ps(w0r, ve8r));
                    __m256 nw0i = _mm256_fmadd_ps(w0i, ve8r, _mm256_mul_ps(w0r, ve8i));
                    w0r = nw0r; w0i = nw0i;
                }
                if (t < hi) {
                    int64_t kt = k_base + 2 * (t - lo);
                    double ct = -((double)kt + u_fft) * df * u0; ct -= floor(ct);
                    double rr = cos(VN_TWO_PI * ct), ri = sin(VN_TWO_PI * ct);
                    for (; t < hi; t++) {
                        float *dp = dp0 + 8 * (t - lo);
                        for (int r = 0; r < 2; r++) {
                            float rrf = (float)rr, rif = (float)ri;
                            float ar = qa[m][r][2 * t], ai = qa[m][r][2 * t + 1];
                            float br = qb[m][r][2 * t], bi = qb[m][r][2 * t + 1];
                            dp[4 * r + 0] = ar * rrf - ai * rif;
                            dp[4 * r + 1] = ar * rif + ai * rrf;
                            dp[4 * r + 2] = br * rrf - bi * rif;
                            dp[4 * r + 3] = br * rif + bi * rrf;
                            double tr = rr * e1r - ri * e1i; ri = rr * e1i + ri * e1r; rr = tr;
                        }
                    }
                }
            }
        }
    }
    if (any_nt) _mm_sfence();
}

/* Fused L1-tiled Radix-4 combine + P=4 complex extract directly from sub_a/sub_b -> dst4.
 * Processes 1 phase (4 read streams) at a time into 16 KB L1D-hot qa/qb, then streams aligned NT stores to dst4:
 * eliminates 16 MB L3 traffic of out_a/out_b + 6.7 MB DRAM RFO on 131K P4 (b1e12)! */
static void fstat_r4_combine_extract_complex_p4(const vn_fft_r4 *r4,
                                                const fftwf_complex *sub_a, const fftwf_complex *sub_b,
                                                int64_t k_start, int64_t row_len,
                                                double df, double u0, double u_fft,
                                                int phase64, int want_nt_in, float *dst4) {
    const int64_t Q = r4->Q, Q_ld = r4->Q_ld, M = 4 * Q;
    const size_t sub_ld = (size_t)(4 * Q_ld);

    int64_t r0 = k_start % 4;
    if (r0 < 0) r0 += 4;
    int64_t i_align = (r0 == 0) ? 0 : (4 - r0);
    if (i_align > row_len) i_align = row_len;

    for (int64_t i = 0; i < i_align; i++) {
        int64_t k = k_start + i, r = k & 3;
        int64_t qm = ((k - r) / 4) % M; if (qm < 0) qm += M;
        float ar, ai, br, bi;
        fstat_r4_eval_one(sub_a + (size_t)r * sub_ld, Q, Q_ld, qm, r, 4, &ar, &ai);
        fstat_r4_eval_one(sub_b + (size_t)r * sub_ld, Q, Q_ld, qm, r, 4, &br, &bi);
        double cyc = -((double)k + u_fft) * df * u0; cyc -= floor(cyc);
        float rrf = (float)cos(VN_TWO_PI * cyc), rif = (float)sin(VN_TWO_PI * cyc);
        float *dp = dst4 + 4 * i;
        dp[0] = ar * rrf - ai * rif; dp[1] = ar * rif + ai * rrf;
        dp[2] = br * rrf - bi * rif; dp[3] = br * rif + bi * rrf;
    }

    int64_t n_groups = (row_len - i_align) / 4;
    int64_t i_tail = i_align + n_groups * 4;
    for (int64_t i = i_tail; i < row_len; i++) {
        int64_t k = k_start + i, r = k & 3;
        int64_t qm = ((k - r) / 4) % M; if (qm < 0) qm += M;
        float ar, ai, br, bi;
        fstat_r4_eval_one(sub_a + (size_t)r * sub_ld, Q, Q_ld, qm, r, 4, &ar, &ai);
        fstat_r4_eval_one(sub_b + (size_t)r * sub_ld, Q, Q_ld, qm, r, 4, &br, &bi);
        double cyc = -((double)k + u_fft) * df * u0; cyc -= floor(cyc);
        float rrf = (float)cos(VN_TWO_PI * cyc), rif = (float)sin(VN_TWO_PI * cyc);
        float *dp = dst4 + 4 * i;
        dp[0] = ar * rrf - ai * rif; dp[1] = ar * rif + ai * rrf;
        dp[2] = br * rrf - bi * rif; dp[3] = br * rif + bi * rrf;
    }
    if (n_groups <= 0) return;

    int64_t s1_lo = ((k_start + i_align) / 4) % M;
    if (s1_lo < 0) s1_lo += M;
    int64_t s1_hi = (s1_lo + n_groups <= M) ? (s1_lo + n_groups) : M;
    int64_t s2_hi = (s1_lo + n_groups > M) ? (s1_lo + n_groups - M) : 0;

    enum { Q_BLK = 64 };
    const double d1 = -VN_TWO_PI / (double)M;
    const double d4 = 4.0 * d1;
    const __m256 vs4r = _mm256_set1_ps((float)cos(d4)), vs4i = _mm256_set1_ps((float)sin(d4));
    const __m256 vsign_m = _mm256_setr_ps(1.0f, -1.0f, 1.0f, -1.0f, 1.0f, -1.0f, 1.0f, -1.0f);
    const double dblk_r4 = (double)Q_BLK * d1;
    const double dbr_r4 = cos(dblk_r4), dbi_r4 = sin(dblk_r4);
    float r4_lr[8], r4_li[8];
    for (int l = 0; l < 4; l++) {
        r4_lr[2 * l] = r4_lr[2 * l + 1] = (float)cos(d1 * (double)l);
        r4_li[2 * l] = r4_li[2 * l + 1] = (float)sin(d1 * (double)l);
    }
    const __m256 vr4lr = _mm256_loadu_ps(r4_lr), vr4li = _mm256_loadu_ps(r4_li);

    __m256 verr[4], veri[4];
    for (int r = 0; r < 4; r++) {
        double ang_r = -VN_TWO_PI * (double)r / (double)(4 * M);
        verr[r] = _mm256_set1_ps((float)cos(ang_r));
        veri[r] = _mm256_set1_ps((float)sin(ang_r));
    }

    const double dph1 = -df * u0;
    double d1_cyc = dph1 - floor(dph1);
    const double e1r = cos(VN_TWO_PI * d1_cyc), e1i = sin(VN_TWO_PI * d1_cyc);
    const double e2r = e1r * e1r - e1i * e1i, e2i = 2.0 * e1r * e1i;
    const double e3r = e2r * e1r - e2i * e1i, e3i = e2r * e1i + e2i * e1r;
    const __m256 ve1r = _mm256_set1_ps((float)e1r), ve1i = _mm256_set1_ps((float)e1i);
    const __m256 ve2r = _mm256_set1_ps((float)e2r), ve2i = _mm256_set1_ps((float)e2i);
    const __m256 ve3r = _mm256_set1_ps((float)e3r), ve3i = _mm256_set1_ps((float)e3i);
    double d4_cyc = 4.0 * dph1; d4_cyc -= floor(d4_cyc);
    const double ePr = cos(VN_TWO_PI * d4_cyc), ePi = sin(VN_TWO_PI * d4_cyc);
    double d16_cyc = 16.0 * dph1; d16_cyc -= floor(d16_cyc);
    const __m256 ve16r = _mm256_set1_ps((float)cos(VN_TWO_PI * d16_cyc));
    const __m256 ve16i = _mm256_set1_ps((float)sin(VN_TWO_PI * d16_cyc));
    double dblk_ext = (double)(4 * Q_BLK) * dph1; dblk_ext -= floor(dblk_ext);
    const double dbr_ext = cos(VN_TWO_PI * dblk_ext), dbi_ext = sin(VN_TWO_PI * dblk_ext);
    float ext_lr[8], ext_li[8];
    {
        double cr = 1.0, ci = 0.0;
        for (int l = 0; l < 4; l++) {
            ext_lr[2 * l] = ext_lr[2 * l + 1] = (float)cr;
            ext_li[2 * l] = ext_li[2 * l + 1] = (float)ci;
            double tr = cr * ePr - ci * ePi; ci = cr * ePi + ci * ePr; cr = tr;
        }
    }
    const __m256 vext_lr = _mm256_loadu_ps(ext_lr), vext_li = _mm256_loadu_ps(ext_li);
    const int want_nt = (want_nt_in > 0) || (want_nt_in == 0 && (size_t)row_len * 16u >= (4u << 20));
    int any_nt = 0;

    _Alignas(32) float qa[4][4][2 * Q_BLK];
    _Alignas(32) float qb[4][4][2 * Q_BLK];
    double br_r4 = 1.0, bi_r4 = 0.0;
    double ext_br1[4] = {1.0, 1.0, 1.0, 1.0}, ext_bi1[4] = {0.0, 0.0, 0.0, 0.0};
    double ext_br2[4] = {1.0, 1.0, 1.0, 1.0}, ext_bi2[4] = {0.0, 0.0, 0.0, 0.0};
    const int64_t k_align = k_start + i_align;
    const int64_t k_base1 = k_align - s1_lo * 4;
    const int64_t k_base2 = k_align + (M - s1_lo) * 4;

    for (int64_t q0 = 0; q0 < Q; q0 += Q_BLK) {
        int64_t qn = (q0 + Q_BLK <= Q) ? Q_BLK : (Q - q0);
        if (phase64 || (q0 & 4095) == 0) {
            br_r4 = cos(d1 * (double)q0); bi_r4 = sin(d1 * (double)q0);
            for (int m = 0; m < 4; m++) {
                int64_t qbase = (int64_t)m * Q + q0;
                double c1 = ((double)(k_base1 + qbase * 4) + u_fft) * dph1; c1 -= floor(c1);
                ext_br1[m] = cos(VN_TWO_PI * c1); ext_bi1[m] = sin(VN_TWO_PI * c1);
                if (s2_hi > 0) {
                    double c2 = ((double)(k_base2 + qbase * 4) + u_fft) * dph1; c2 -= floor(c2);
                    ext_br2[m] = cos(VN_TWO_PI * c2); ext_bi2[m] = sin(VN_TWO_PI * c2);
                }
            }
        }
        double cur_br = br_r4, cur_bi = bi_r4;
        if (!phase64) {
            double tr = br_r4 * dbr_r4 - bi_r4 * dbi_r4;
            bi_r4 = br_r4 * dbi_r4 + bi_r4 * dbr_r4;
            br_r4 = tr;
        }
        double cur_ebr1[4], cur_ebi1[4], cur_ebr2[4], cur_ebi2[4];
        for (int m = 0; m < 4; m++) {
            cur_ebr1[m] = ext_br1[m]; cur_ebi1[m] = ext_bi1[m];
            if (!phase64) {
                double tr = ext_br1[m] * dbr_ext - ext_bi1[m] * dbi_ext;
                ext_bi1[m] = ext_br1[m] * dbi_ext + ext_bi1[m] * dbr_ext;
                ext_br1[m] = tr;
            }
            if (s2_hi > 0) {
                cur_ebr2[m] = ext_br2[m]; cur_ebi2[m] = ext_bi2[m];
                if (!phase64) {
                    double tr2 = ext_br2[m] * dbr_ext - ext_bi2[m] * dbi_ext;
                    ext_bi2[m] = ext_br2[m] * dbi_ext + ext_bi2[m] * dbr_ext;
                    ext_br2[m] = tr2;
                }
            }
        }
        int any_m = 0;
        for (int m = 0; m < 4; m++) {
            int64_t blo = (int64_t)m * Q + q0, bhi = blo + qn;
            if ((bhi > s1_lo && blo < s1_hi) || (blo < s2_hi)) { any_m = 1; break; }
        }
        if (!any_m) continue;

        __m256 vb0r = _mm256_set1_ps((float)cur_br), vb0i = _mm256_set1_ps((float)cur_bi);
        __m256 w1r_init0 = _mm256_fnmadd_ps(vb0i, vr4li, _mm256_mul_ps(vb0r, vr4lr));
        __m256 w1i_init0 = _mm256_fmadd_ps(vb0i, vr4lr, _mm256_mul_ps(vb0r, vr4li));

        /* Combine 1 phase (A+B sharing w1/w2/w3, 8 read streams) into L1D-hot qa/qb! */
        for (int r = 0; r < 4; r++) {
            const float *Xa0 = (const float *)(sub_a + (size_t)r * sub_ld + 0 * Q_ld) + 2 * q0;
            const float *Xa1 = (const float *)(sub_a + (size_t)r * sub_ld + 1 * Q_ld) + 2 * q0;
            const float *Xa2 = (const float *)(sub_a + (size_t)r * sub_ld + 2 * Q_ld) + 2 * q0;
            const float *Xa3 = (const float *)(sub_a + (size_t)r * sub_ld + 3 * Q_ld) + 2 * q0;
            const float *Xb0 = (const float *)(sub_b + (size_t)r * sub_ld + 0 * Q_ld) + 2 * q0;
            const float *Xb1 = (const float *)(sub_b + (size_t)r * sub_ld + 1 * Q_ld) + 2 * q0;
            const float *Xb2 = (const float *)(sub_b + (size_t)r * sub_ld + 2 * Q_ld) + 2 * q0;
            const float *Xb3 = (const float *)(sub_b + (size_t)r * sub_ld + 3 * Q_ld) + 2 * q0;
            __m256 w1r = (r == 0) ? w1r_init0 : _mm256_fnmadd_ps(w1i_init0, veri[r], _mm256_mul_ps(w1r_init0, verr[r]));
            __m256 w1i = (r == 0) ? w1i_init0 : _mm256_fmadd_ps(w1i_init0, verr[r], _mm256_mul_ps(w1r_init0, veri[r]));
            for (int64_t t = 0; t < qn; t += 4) {
                __m256 w2r = _mm256_fnmadd_ps(w1i, w1i, _mm256_mul_ps(w1r, w1r));
                __m256 w2i = _mm256_mul_ps(_mm256_add_ps(w1r, w1r), w1i);
                __m256 w3r = _mm256_fnmadd_ps(w1i, w2i, _mm256_mul_ps(w1r, w2r));
                __m256 w3i = _mm256_fmadd_ps(w1i, w2r, _mm256_mul_ps(w1r, w2i));
                {
                    __m256 a0 = _mm256_loadu_ps(Xa0 + 2 * t), a1 = _mm256_loadu_ps(Xa1 + 2 * t);
                    __m256 a2 = _mm256_loadu_ps(Xa2 + 2 * t), a3 = _mm256_loadu_ps(Xa3 + 2 * t);
                    __m256 t1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                    __m256 t2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
                    __m256 t3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));
                    __m256 s02 = _mm256_add_ps(a0, t2), d02 = _mm256_sub_ps(a0, t2);
                    __m256 s13 = _mm256_add_ps(t1, t3), d13 = _mm256_sub_ps(t1, t3);
                    __m256 md13 = _mm256_mul_ps(_mm256_shuffle_ps(d13, d13, 0xB1), vsign_m);
                    _mm256_store_ps(&qa[0][r][2 * t], _mm256_add_ps(s02, s13));
                    _mm256_store_ps(&qa[2][r][2 * t], _mm256_sub_ps(s02, s13));
                    _mm256_store_ps(&qa[1][r][2 * t], _mm256_add_ps(d02, md13));
                    _mm256_store_ps(&qa[3][r][2 * t], _mm256_sub_ps(d02, md13));
                }
                {
                    __m256 a0 = _mm256_loadu_ps(Xb0 + 2 * t), a1 = _mm256_loadu_ps(Xb1 + 2 * t);
                    __m256 a2 = _mm256_loadu_ps(Xb2 + 2 * t), a3 = _mm256_loadu_ps(Xb3 + 2 * t);
                    __m256 t1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                    __m256 t2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
                    __m256 t3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));
                    __m256 s02 = _mm256_add_ps(a0, t2), d02 = _mm256_sub_ps(a0, t2);
                    __m256 s13 = _mm256_add_ps(t1, t3), d13 = _mm256_sub_ps(t1, t3);
                    __m256 md13 = _mm256_mul_ps(_mm256_shuffle_ps(d13, d13, 0xB1), vsign_m);
                    _mm256_store_ps(&qb[0][r][2 * t], _mm256_add_ps(s02, s13));
                    _mm256_store_ps(&qb[2][r][2 * t], _mm256_sub_ps(s02, s13));
                    _mm256_store_ps(&qb[1][r][2 * t], _mm256_add_ps(d02, md13));
                    _mm256_store_ps(&qb[3][r][2 * t], _mm256_sub_ps(d02, md13));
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
                int64_t hi = (qbase + qn > shi) ? (shi - qbase) : qn;
                if (lo >= hi) continue;

                int64_t g0 = (seg == 0) ? (qbase + lo - s1_lo) : ((M - s1_lo) + qbase + lo);
                int64_t k_base = k_start + i_align + g0 * 4;
                __m256 b0r, b0i;
                if (lo == 0) {
                    b0r = _mm256_set1_ps((float)((seg == 0) ? cur_ebr1[m] : cur_ebr2[m]));
                    b0i = _mm256_set1_ps((float)((seg == 0) ? cur_ebi1[m] : cur_ebi2[m]));
                } else {
                    double cyc0 = -((double)k_base + u_fft) * df * u0; cyc0 -= floor(cyc0);
                    b0r = _mm256_set1_ps((float)cos(VN_TWO_PI * cyc0));
                    b0i = _mm256_set1_ps((float)sin(VN_TWO_PI * cyc0));
                }
                __m256 w0r = _mm256_fnmadd_ps(b0i, vext_li, _mm256_mul_ps(b0r, vext_lr));
                __m256 w0i = _mm256_fmadd_ps(b0i, vext_lr, _mm256_mul_ps(b0r, vext_li));

                float *dp0 = dst4 + 4 * (i_align + g0 * 4);
                uintptr_t dp_rem = ((uintptr_t)dp0) & 31u;
                int64_t t = lo;
                if (want_nt && dp_rem == 0u) {
                    for (; t + 4 <= hi; t += 4) {
                        __m256 a0 = _mm256_loadu_ps(&qa[m][0][2 * t]), b0 = _mm256_loadu_ps(&qb[m][0][2 * t]);
                        __m256 fa0 = _mm256_fmaddsub_ps(a0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(a0, a0, 0xB1), w0i));
                        __m256 fb0 = _mm256_fmaddsub_ps(b0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(b0, b0, 0xB1), w0i));
                        __m256 c0_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));
                        __m256 c0_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));

                        __m256 w1r = _mm256_fnmadd_ps(w0i, ve1i, _mm256_mul_ps(w0r, ve1r));
                        __m256 w1i = _mm256_fmadd_ps(w0i, ve1r, _mm256_mul_ps(w0r, ve1i));
                        __m256 a1 = _mm256_loadu_ps(&qa[m][1][2 * t]), b1 = _mm256_loadu_ps(&qb[m][1][2 * t]);
                        __m256 fa1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                        __m256 fb1 = _mm256_fmaddsub_ps(b1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(b1, b1, 0xB1), w1i));
                        __m256 c1_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));
                        __m256 c1_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));

                        __m256 w2r = _mm256_fnmadd_ps(w0i, ve2i, _mm256_mul_ps(w0r, ve2r));
                        __m256 w2i = _mm256_fmadd_ps(w0i, ve2r, _mm256_mul_ps(w0r, ve2i));
                        __m256 a2 = _mm256_loadu_ps(&qa[m][2][2 * t]), b2 = _mm256_loadu_ps(&qb[m][2][2 * t]);
                        __m256 fa2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
                        __m256 fb2 = _mm256_fmaddsub_ps(b2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(b2, b2, 0xB1), w2i));
                        __m256 c2_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa2), _mm256_castps_pd(fb2)));
                        __m256 c2_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa2), _mm256_castps_pd(fb2)));

                        __m256 w3r = _mm256_fnmadd_ps(w0i, ve3i, _mm256_mul_ps(w0r, ve3r));
                        __m256 w3i = _mm256_fmadd_ps(w0i, ve3r, _mm256_mul_ps(w0r, ve3i));
                        __m256 a3 = _mm256_loadu_ps(&qa[m][3][2 * t]), b3 = _mm256_loadu_ps(&qb[m][3][2 * t]);
                        __m256 fa3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));
                        __m256 fb3 = _mm256_fmaddsub_ps(b3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(b3, b3, 0xB1), w3i));
                        __m256 c3_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa3), _mm256_castps_pd(fb3)));
                        __m256 c3_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa3), _mm256_castps_pd(fb3)));

                        float *dp = dp0 + 16 * (t - lo);
                        any_nt = 1;
                        _mm256_stream_ps(dp +  0, _mm256_permute2f128_ps(c0_02, c1_02, 0x20));
                        _mm256_stream_ps(dp +  8, _mm256_permute2f128_ps(c2_02, c3_02, 0x20));
                        _mm256_stream_ps(dp + 16, _mm256_permute2f128_ps(c0_13, c1_13, 0x20));
                        _mm256_stream_ps(dp + 24, _mm256_permute2f128_ps(c2_13, c3_13, 0x20));
                        _mm256_stream_ps(dp + 32, _mm256_permute2f128_ps(c0_02, c1_02, 0x31));
                        _mm256_stream_ps(dp + 40, _mm256_permute2f128_ps(c2_02, c3_02, 0x31));
                        _mm256_stream_ps(dp + 48, _mm256_permute2f128_ps(c0_13, c1_13, 0x31));
                        _mm256_stream_ps(dp + 56, _mm256_permute2f128_ps(c2_13, c3_13, 0x31));

                        __m256 nw0r = _mm256_fnmadd_ps(w0i, ve16i, _mm256_mul_ps(w0r, ve16r));
                        __m256 nw0i = _mm256_fmadd_ps(w0i, ve16r, _mm256_mul_ps(w0r, ve16i));
                        w0r = nw0r; w0i = nw0i;
                    }
                } else if (want_nt && dp_rem == 16u) {
                    int has_prev = 0;
                    __m256 prev_c3_13 = _mm256_setzero_ps();
                    for (; t + 4 <= hi; t += 4) {
                        __m256 a0 = _mm256_loadu_ps(&qa[m][0][2 * t]), b0 = _mm256_loadu_ps(&qb[m][0][2 * t]);
                        __m256 fa0 = _mm256_fmaddsub_ps(a0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(a0, a0, 0xB1), w0i));
                        __m256 fb0 = _mm256_fmaddsub_ps(b0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(b0, b0, 0xB1), w0i));
                        __m256 c0_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));
                        __m256 c0_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));

                        __m256 w1r = _mm256_fnmadd_ps(w0i, ve1i, _mm256_mul_ps(w0r, ve1r));
                        __m256 w1i = _mm256_fmadd_ps(w0i, ve1r, _mm256_mul_ps(w0r, ve1i));
                        __m256 a1 = _mm256_loadu_ps(&qa[m][1][2 * t]), b1 = _mm256_loadu_ps(&qb[m][1][2 * t]);
                        __m256 fa1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                        __m256 fb1 = _mm256_fmaddsub_ps(b1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(b1, b1, 0xB1), w1i));
                        __m256 c1_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));
                        __m256 c1_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));

                        __m256 w2r = _mm256_fnmadd_ps(w0i, ve2i, _mm256_mul_ps(w0r, ve2r));
                        __m256 w2i = _mm256_fmadd_ps(w0i, ve2r, _mm256_mul_ps(w0r, ve2i));
                        __m256 a2 = _mm256_loadu_ps(&qa[m][2][2 * t]), b2 = _mm256_loadu_ps(&qb[m][2][2 * t]);
                        __m256 fa2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
                        __m256 fb2 = _mm256_fmaddsub_ps(b2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(b2, b2, 0xB1), w2i));
                        __m256 c2_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa2), _mm256_castps_pd(fb2)));
                        __m256 c2_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa2), _mm256_castps_pd(fb2)));

                        __m256 w3r = _mm256_fnmadd_ps(w0i, ve3i, _mm256_mul_ps(w0r, ve3r));
                        __m256 w3i = _mm256_fmadd_ps(w0i, ve3r, _mm256_mul_ps(w0r, ve3i));
                        __m256 a3 = _mm256_loadu_ps(&qa[m][3][2 * t]), b3 = _mm256_loadu_ps(&qb[m][3][2 * t]);
                        __m256 fa3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));
                        __m256 fb3 = _mm256_fmaddsub_ps(b3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(b3, b3, 0xB1), w3i));
                        __m256 c3_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa3), _mm256_castps_pd(fb3)));
                        __m256 c3_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa3), _mm256_castps_pd(fb3)));

                        float *dp = dp0 + 16 * (t - lo);
                        any_nt = 1;
                        if (!has_prev) {
                            _mm_store_ps(dp, _mm256_castps256_ps128(c0_02));
                            has_prev = 1;
                        } else {
                            _mm256_stream_ps(dp - 4, _mm256_permute2f128_ps(prev_c3_13, c0_02, 0x21));
                        }
                        _mm256_stream_ps(dp +  4, _mm256_permute2f128_ps(c1_02, c2_02, 0x20));
                        _mm256_stream_ps(dp + 12, _mm256_permute2f128_ps(c3_02, c0_13, 0x20));
                        _mm256_stream_ps(dp + 20, _mm256_permute2f128_ps(c1_13, c2_13, 0x20));
                        _mm256_stream_ps(dp + 28, _mm256_permute2f128_ps(c3_13, c0_02, 0x30));
                        _mm256_stream_ps(dp + 36, _mm256_permute2f128_ps(c1_02, c2_02, 0x31));
                        _mm256_stream_ps(dp + 44, _mm256_permute2f128_ps(c3_02, c0_13, 0x31));
                        _mm256_stream_ps(dp + 52, _mm256_permute2f128_ps(c1_13, c2_13, 0x31));
                        prev_c3_13 = c3_13;

                        __m256 nw0r = _mm256_fnmadd_ps(w0i, ve16i, _mm256_mul_ps(w0r, ve16r));
                        __m256 nw0i = _mm256_fmadd_ps(w0i, ve16r, _mm256_mul_ps(w0r, ve16i));
                        w0r = nw0r; w0i = nw0i;
                    }
                    if (has_prev) {
                        _mm_store_ps(dp0 + 16 * (t - lo) - 4, _mm256_extractf128_ps(prev_c3_13, 1));
                    }
                } else {
                    for (; t + 4 <= hi; t += 4) {
                        __m256 a0 = _mm256_loadu_ps(&qa[m][0][2 * t]), b0 = _mm256_loadu_ps(&qb[m][0][2 * t]);
                        __m256 fa0 = _mm256_fmaddsub_ps(a0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(a0, a0, 0xB1), w0i));
                        __m256 fb0 = _mm256_fmaddsub_ps(b0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(b0, b0, 0xB1), w0i));
                        __m256 c0_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));
                        __m256 c0_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));

                        __m256 w1r = _mm256_fnmadd_ps(w0i, ve1i, _mm256_mul_ps(w0r, ve1r));
                        __m256 w1i = _mm256_fmadd_ps(w0i, ve1r, _mm256_mul_ps(w0r, ve1i));
                        __m256 a1 = _mm256_loadu_ps(&qa[m][1][2 * t]), b1 = _mm256_loadu_ps(&qb[m][1][2 * t]);
                        __m256 fa1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                        __m256 fb1 = _mm256_fmaddsub_ps(b1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(b1, b1, 0xB1), w1i));
                        __m256 c1_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));
                        __m256 c1_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));

                        __m256 w2r = _mm256_fnmadd_ps(w0i, ve2i, _mm256_mul_ps(w0r, ve2r));
                        __m256 w2i = _mm256_fmadd_ps(w0i, ve2r, _mm256_mul_ps(w0r, ve2i));
                        __m256 a2 = _mm256_loadu_ps(&qa[m][2][2 * t]), b2 = _mm256_loadu_ps(&qb[m][2][2 * t]);
                        __m256 fa2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
                        __m256 fb2 = _mm256_fmaddsub_ps(b2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(b2, b2, 0xB1), w2i));
                        __m256 c2_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa2), _mm256_castps_pd(fb2)));
                        __m256 c2_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa2), _mm256_castps_pd(fb2)));

                        __m256 w3r = _mm256_fnmadd_ps(w0i, ve3i, _mm256_mul_ps(w0r, ve3r));
                        __m256 w3i = _mm256_fmadd_ps(w0i, ve3r, _mm256_mul_ps(w0r, ve3i));
                        __m256 a3 = _mm256_loadu_ps(&qa[m][3][2 * t]), b3 = _mm256_loadu_ps(&qb[m][3][2 * t]);
                        __m256 fa3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));
                        __m256 fb3 = _mm256_fmaddsub_ps(b3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(b3, b3, 0xB1), w3i));
                        __m256 c3_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa3), _mm256_castps_pd(fb3)));
                        __m256 c3_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa3), _mm256_castps_pd(fb3)));

                        float *dp = dp0 + 16 * (t - lo);
                        _mm256_storeu_ps(dp +  0, _mm256_permute2f128_ps(c0_02, c1_02, 0x20));
                        _mm256_storeu_ps(dp +  8, _mm256_permute2f128_ps(c2_02, c3_02, 0x20));
                        _mm256_storeu_ps(dp + 16, _mm256_permute2f128_ps(c0_13, c1_13, 0x20));
                        _mm256_storeu_ps(dp + 24, _mm256_permute2f128_ps(c2_13, c3_13, 0x20));
                        _mm256_storeu_ps(dp + 32, _mm256_permute2f128_ps(c0_02, c1_02, 0x31));
                        _mm256_storeu_ps(dp + 40, _mm256_permute2f128_ps(c2_02, c3_02, 0x31));
                        _mm256_storeu_ps(dp + 48, _mm256_permute2f128_ps(c0_13, c1_13, 0x31));
                        _mm256_storeu_ps(dp + 56, _mm256_permute2f128_ps(c2_13, c3_13, 0x31));

                        __m256 nw0r = _mm256_fnmadd_ps(w0i, ve16i, _mm256_mul_ps(w0r, ve16r));
                        __m256 nw0i = _mm256_fmadd_ps(w0i, ve16r, _mm256_mul_ps(w0r, ve16i));
                        w0r = nw0r; w0i = nw0i;
                    }
                }
                if (t < hi) {
                    int64_t kt = k_base + 4 * (t - lo);
                    double ct = -((double)kt + u_fft) * df * u0; ct -= floor(ct);
                    double rr = cos(VN_TWO_PI * ct), ri = sin(VN_TWO_PI * ct);
                    for (; t < hi; t++) {
                        float *dp = dp0 + 16 * (t - lo);
                        for (int r = 0; r < 4; r++) {
                            float rrf = (float)rr, rif = (float)ri;
                            float ar = qa[m][r][2 * t], ai = qa[m][r][2 * t + 1];
                            float br = qb[m][r][2 * t], bi = qb[m][r][2 * t + 1];
                            dp[4 * r + 0] = ar * rrf - ai * rif;
                            dp[4 * r + 1] = ar * rif + ai * rrf;
                            dp[4 * r + 2] = br * rrf - bi * rif;
                            dp[4 * r + 3] = br * rif + bi * rrf;
                            double tr = rr * e1r - ri * e1i; ri = rr * e1i + ri * e1r; rr = tr;
                        }
                    }
                }
            }
        }
    }
    if (any_nt) _mm_sfence();
}

/* Fused 4-step Pass 2+3 + P=2 complex extract directly from work_a/work_b -> dst4 (eliminates out_a/out_b traffic!). */
static void fstat_f4_pass23_extract_complex_p2(const vn_fft_4step *f4,
                                               fftwf_complex *work_a, fftwf_complex *work_b,
                                               fftwf_complex *strip_all,
                                               int64_t k_start, int64_t row_len,
                                               double df, double u0, double u_fft,
                                               int want_nt_in, float *dst4) {
    const int64_t R = f4->R, C = f4->C, C_pad = f4->C_pad, M = R * C;
    const size_t work_ld = (size_t)(R * C_pad);
    enum { BLK_K1 = 8 };
    const size_t st_ld = (size_t)(BLK_K1 * C_pad);

    int64_t r0 = k_start & 1;
    int64_t i_align = (r0 == 0) ? 0 : 1;
    if (i_align > row_len) i_align = row_len;
    int64_t n_groups = (row_len - i_align) / 2;
    int64_t i_tail = i_align + n_groups * 2;

    struct { int64_t i, k, r, k1, k2; } bnd[4];
    int n_bnd = 0;
    if (i_align == 1) {
        int64_t k = k_start, r = k & 1;
        int64_t qm = ((k - r) / 2) % M; if (qm < 0) qm += M;
        bnd[n_bnd].i = 0; bnd[n_bnd].k = k; bnd[n_bnd].r = r;
        bnd[n_bnd].k1 = qm % R; bnd[n_bnd].k2 = qm / R; n_bnd++;
    }
    if (i_tail < row_len) {
        int64_t k = k_start + i_tail, r = k & 1;
        int64_t qm = ((k - r) / 2) % M; if (qm < 0) qm += M;
        bnd[n_bnd].i = i_tail; bnd[n_bnd].k = k; bnd[n_bnd].r = r;
        bnd[n_bnd].k1 = qm % R; bnd[n_bnd].k2 = qm / R; n_bnd++;
    }

    int64_t s1_lo = (n_groups > 0) ? (((k_start + i_align) / 2) % M) : 0;
    if (s1_lo < 0) s1_lo += M;
    int64_t s1_hi = (n_groups > 0) ? ((s1_lo + n_groups <= M) ? (s1_lo + n_groups) : M) : 0;
    int64_t s2_hi = (n_groups > 0 && s1_lo + n_groups > M) ? (s1_lo + n_groups - M) : 0;
    const int64_t k_align = k_start + i_align;
    const int64_t k_base1 = k_align - s1_lo * 2;
    const int64_t k_base2 = k_align + (M - s1_lo) * 2;

    const double dph1 = -df * u0;
    double d1_cyc = dph1 - floor(dph1);
    const double e1r = cos(VN_TWO_PI * d1_cyc), e1i = sin(VN_TWO_PI * d1_cyc);
    const __m256 ve1r = _mm256_set1_ps((float)e1r), ve1i = _mm256_set1_ps((float)e1i);
    double d2_cyc = 2.0 * dph1 - floor(2.0 * dph1);
    const double e2r = cos(VN_TWO_PI * d2_cyc), e2i = sin(VN_TWO_PI * d2_cyc);
    float wlr[8], wli[8];
    {
        double cr = 1.0, ci = 0.0;
        for (int l = 0; l < 4; l++) {
            wlr[2 * l] = wlr[2 * l + 1] = (float)cr;
            wli[2 * l] = wli[2 * l + 1] = (float)ci;
            double tr = cr * e2r - ci * e2i; ci = cr * e2i + ci * e2r; cr = tr;
        }
    }
    const __m256 vwlr = _mm256_loadu_ps(wlr), vwli = _mm256_loadu_ps(wli);

    float tab_k2_r[4096], tab_k2_i[4096];
    {
        double dR = (double)(2 * R) * dph1;
        double dR_c = dR - floor(dR);
        double sr = cos(VN_TWO_PI * dR_c), si = sin(VN_TWO_PI * dR_c);
        double cr = 1.0, ci = 0.0;
        for (int64_t k2 = 0; k2 < C; k2++) {
            if ((k2 & 63) == 0) {
                double c0 = (double)k2 * dR; c0 -= floor(c0);
                cr = cos(VN_TWO_PI * c0); ci = sin(VN_TWO_PI * c0);
            }
            tab_k2_r[k2] = (float)cr; tab_k2_i[k2] = (float)ci;
            double tr = cr * sr - ci * si; ci = cr * si + ci * sr; cr = tr;
        }
    }

    const uintptr_t dp_rem = ((uintptr_t)(dst4 + 4 * i_align)) & 31u;
    const int want_nt = (want_nt_in > 0) || (want_nt_in == 0 && (size_t)row_len * 16u >= (4u << 20));
    const int nt_mode = (want_nt && dp_rem == 0u) ? 1 : ((want_nt && dp_rem == 16u) ? 2 : 0);
    _Alignas(32) float buf_a[4][2][2][8];
    _Alignas(32) float buf_b[4][2][2][8];

    for (int64_t k1_0 = 0; k1_0 < R; k1_0 += BLK_K1) {
        for (int r = 0; r < 2; r++) {
            fftwf_complex *wa = work_a + (size_t)r * work_ld;
            fftwf_complex *sa = strip_all + (size_t)r * st_ld;
            for (int b = 0; b < BLK_K1; b++) {
                fftwf_execute_dft(f4->plan_C, wa + (k1_0 + b) * C_pad, sa + b * C_pad);
            }
        }
        for (int r = 0; r < 2; r++) {
            fftwf_complex *wb = work_b + (size_t)r * work_ld;
            fftwf_complex *sb = strip_all + (size_t)(2 + r) * st_ld;
            for (int b = 0; b < BLK_K1; b++) {
                fftwf_execute_dft(f4->plan_C, wb + (k1_0 + b) * C_pad, sb + b * C_pad);
            }
        }

        for (int bi = 0; bi < n_bnd; bi++) {
            if (bnd[bi].k1 >= k1_0 && bnd[bi].k1 < k1_0 + BLK_K1) {
                int64_t b = bnd[bi].k1 - k1_0;
                const float *pa = (const float *)(strip_all + (size_t)bnd[bi].r * st_ld + b * C_pad + bnd[bi].k2);
                const float *pb = (const float *)(strip_all + (size_t)(2 + bnd[bi].r) * st_ld + b * C_pad + bnd[bi].k2);
                double cyc = -((double)bnd[bi].k + u_fft) * df * u0; cyc -= floor(cyc);
                float rrf = (float)cos(VN_TWO_PI * cyc), rif = (float)sin(VN_TWO_PI * cyc);
                float ar = pa[0], ai = pa[1], br = pb[0], bi_v = pb[1];
                float *dp = dst4 + 4 * bnd[bi].i;
                dp[0] = ar * rrf - ai * rif; dp[1] = ar * rif + ai * rrf;
                dp[2] = br * rrf - bi_v * rif; dp[3] = br * rif + bi_v * rrf;
            }
        }
        if (n_groups <= 0) continue;

        __m256 vk1_r1[2], vk1_i1[2], vk1_r2[2], vk1_i2[2];
        for (int rb_i = 0; rb_i < 2; rb_i++) {
            double c1 = ((double)(k_base1 + 2 * (k1_0 + rb_i * 4)) + u_fft) * dph1; c1 -= floor(c1);
            __m256 b1r = _mm256_set1_ps((float)cos(VN_TWO_PI * c1)), b1i = _mm256_set1_ps((float)sin(VN_TWO_PI * c1));
            vk1_r1[rb_i] = _mm256_fnmadd_ps(b1i, vwli, _mm256_mul_ps(b1r, vwlr));
            vk1_i1[rb_i] = _mm256_fmadd_ps(b1i, vwlr, _mm256_mul_ps(b1r, vwli));
            vk1_r2[rb_i] = vk1_r1[rb_i]; vk1_i2[rb_i] = vk1_i1[rb_i];
            if (s2_hi > 0) {
                double c2 = ((double)(k_base2 + 2 * (k1_0 + rb_i * 4)) + u_fft) * dph1; c2 -= floor(c2);
                __m256 b2r = _mm256_set1_ps((float)cos(VN_TWO_PI * c2)), b2i = _mm256_set1_ps((float)sin(VN_TWO_PI * c2));
                vk1_r2[rb_i] = _mm256_fnmadd_ps(b2i, vwli, _mm256_mul_ps(b2r, vwlr));
                vk1_i2[rb_i] = _mm256_fmadd_ps(b2i, vwlr, _mm256_mul_ps(b2r, vwli));
            }
        }

        const float *sa_p[2] = { (const float *)(strip_all + 0 * st_ld), (const float *)(strip_all + 1 * st_ld) };
        const float *sb_p[2] = { (const float *)(strip_all + 2 * st_ld), (const float *)(strip_all + 3 * st_ld) };

        for (int64_t k2_0 = 0; k2_0 < C; k2_0 += 4) {
            int64_t blo = k2_0 * R + k1_0;
            int64_t bhi = (k2_0 + 3) * R + k1_0 + BLK_K1;
            if (!((bhi > s1_lo && blo < s1_hi) || (blo < s2_hi))) continue;

            for (int rb_i = 0; rb_i < 2; rb_i++) {
                int64_t rb_off = (int64_t)(rb_i * 4) * C_pad + k2_0;
                for (int r = 0; r < 2; r++) {
                    __m256 t0, t1, t2, t3;
                    fstat_c4x4_regs(sa_p[r] + 2 * rb_off, C_pad, &t0, &t1, &t2, &t3);
                    _mm256_store_ps(buf_a[0][rb_i][r], t0); _mm256_store_ps(buf_a[1][rb_i][r], t1);
                    _mm256_store_ps(buf_a[2][rb_i][r], t2); _mm256_store_ps(buf_a[3][rb_i][r], t3);
                    fstat_c4x4_regs(sb_p[r] + 2 * rb_off, C_pad, &t0, &t1, &t2, &t3);
                    _mm256_store_ps(buf_b[0][rb_i][r], t0); _mm256_store_ps(buf_b[1][rb_i][r], t1);
                    _mm256_store_ps(buf_b[2][rb_i][r], t2); _mm256_store_ps(buf_b[3][rb_i][r], t3);
                }
            }

            for (int dk = 0; dk < 4; dk++) {
                int64_t k2 = k2_0 + dk;
                __m256 tk2r = _mm256_set1_ps(tab_k2_r[k2]), tk2i = _mm256_set1_ps(tab_k2_i[k2]);
                for (int rb_i = 0; rb_i < 2; rb_i++) {
                    int64_t q = k2 * R + k1_0 + rb_i * 4;
                    int in_s1 = (q >= s1_lo && q + 4 <= s1_hi);
                    int in_s2 = (!in_s1 && q + 4 <= s2_hi);
                    if (in_s1 || in_s2) {
                        int64_t g_idx = in_s1 ? (q - s1_lo) : ((M - s1_lo) + q);
                        __m256 vr = in_s1 ? vk1_r1[rb_i] : vk1_r2[rb_i];
                        __m256 vi = in_s1 ? vk1_i1[rb_i] : vk1_i2[rb_i];
                        __m256 w0r = _mm256_fnmadd_ps(vi, tk2i, _mm256_mul_ps(vr, tk2r));
                        __m256 w0i = _mm256_fmadd_ps(vi, tk2r, _mm256_mul_ps(vr, tk2i));

                        __m256 a0 = _mm256_load_ps(buf_a[dk][rb_i][0]), b0 = _mm256_load_ps(buf_b[dk][rb_i][0]);
                        __m256 fa0 = _mm256_fmaddsub_ps(a0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(a0, a0, 0xB1), w0i));
                        __m256 fb0 = _mm256_fmaddsub_ps(b0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(b0, b0, 0xB1), w0i));
                        __m256 c0_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));
                        __m256 c0_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));

                        __m256 w1r = _mm256_fnmadd_ps(w0i, ve1i, _mm256_mul_ps(w0r, ve1r));
                        __m256 w1i = _mm256_fmadd_ps(w0i, ve1r, _mm256_mul_ps(w0r, ve1i));
                        __m256 a1 = _mm256_load_ps(buf_a[dk][rb_i][1]), b1 = _mm256_load_ps(buf_b[dk][rb_i][1]);
                        __m256 fa1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                        __m256 fb1 = _mm256_fmaddsub_ps(b1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(b1, b1, 0xB1), w1i));
                        __m256 c1_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));
                        __m256 c1_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));

                        float *dp = dst4 + 4 * (i_align + g_idx * 2);
                        __m256 v0 = _mm256_permute2f128_ps(c0_02, c1_02, 0x20);
                        __m256 v1 = _mm256_permute2f128_ps(c0_13, c1_13, 0x20);
                        __m256 v2 = _mm256_permute2f128_ps(c0_02, c1_02, 0x31);
                        __m256 v3 = _mm256_permute2f128_ps(c0_13, c1_13, 0x31);
                        if (nt_mode == 1) {
                            _mm256_stream_ps(dp +  0, v0);
                            _mm256_stream_ps(dp +  8, v1);
                            _mm256_stream_ps(dp + 16, v2);
                            _mm256_stream_ps(dp + 24, v3);
                        } else if (nt_mode == 2) {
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
                    } else if ((q + 4 > s1_lo && q < s1_hi) || (q < s2_hi)) {
                        for (int l = 0; l < 4; l++) {
                            int64_t ql = q + l;
                            int64_t g_idx = -1;
                            if (ql >= s1_lo && ql < s1_hi) g_idx = ql - s1_lo;
                            else if (ql < s2_hi) g_idx = (M - s1_lo) + ql;
                            if (g_idx < 0) continue;
                            int64_t i_out = i_align + g_idx * 2;
                            float *dp = dst4 + 4 * i_out;
                            for (int r = 0; r < 2; r++) {
                                int64_t k = k_start + i_out + r;
                                double cyc = -((double)k + u_fft) * df * u0; cyc -= floor(cyc);
                                float rrf = (float)cos(VN_TWO_PI * cyc), rif = (float)sin(VN_TWO_PI * cyc);
                                float ar = buf_a[dk][rb_i][r][2 * l], ai = buf_a[dk][rb_i][r][2 * l + 1];
                                float br = buf_b[dk][rb_i][r][2 * l], bi_v = buf_b[dk][rb_i][r][2 * l + 1];
                                dp[4 * r + 0] = ar * rrf - ai * rif;
                                dp[4 * r + 1] = ar * rif + ai * rrf;
                                dp[4 * r + 2] = br * rrf - bi_v * rif;
                                dp[4 * r + 3] = br * rif + bi_v * rrf;
                            }
                        }
                    }
                }
            }
        }
    }
    if (nt_mode) _mm_sfence();
}

/* Fused 4-step Pass 2+3 + P=4 complex extract directly from work_a/work_b -> dst4 (eliminates out_a/out_b DRAM traffic!). */
static void fstat_f4_pass23_extract_complex_p4(const vn_fft_4step *f4,
                                               fftwf_complex *work_a, fftwf_complex *work_b,
                                               fftwf_complex *strip_all,
                                               int64_t k_start, int64_t row_len,
                                               double df, double u0, double u_fft,
                                               int want_nt_in, float *dst4) {
    const int64_t R = f4->R, C = f4->C, C_pad = f4->C_pad, M = R * C;
    const size_t work_ld = (size_t)(R * C_pad);
    enum { BLK_K1 = 8 };
    const size_t st_ld = (size_t)(BLK_K1 * C_pad);

    int64_t r0 = k_start % 4;
    if (r0 < 0) r0 += 4;
    int64_t i_align = (r0 == 0) ? 0 : (4 - r0);
    if (i_align > row_len) i_align = row_len;
    int64_t n_groups = (row_len - i_align) / 4;
    int64_t i_tail = i_align + n_groups * 4;

    /* Record <= 6 prefix/suffix boundary bins to emit directly when their k1_0 slab runs. */
    struct { int64_t i, k, r, k1, k2; } bnd[8];
    int n_bnd = 0;
    for (int64_t i = 0; i < i_align; i++) {
        int64_t k = k_start + i, r = k & 3;
        int64_t qm = ((k - r) / 4) % M; if (qm < 0) qm += M;
        bnd[n_bnd].i = i; bnd[n_bnd].k = k; bnd[n_bnd].r = r;
        bnd[n_bnd].k1 = qm % R; bnd[n_bnd].k2 = qm / R;
        n_bnd++;
    }
    for (int64_t i = i_tail; i < row_len; i++) {
        int64_t k = k_start + i, r = k & 3;
        int64_t qm = ((k - r) / 4) % M; if (qm < 0) qm += M;
        bnd[n_bnd].i = i; bnd[n_bnd].k = k; bnd[n_bnd].r = r;
        bnd[n_bnd].k1 = qm % R; bnd[n_bnd].k2 = qm / R;
        n_bnd++;
    }

    int64_t s1_lo = (n_groups > 0) ? (((k_start + i_align) / 4) % M) : 0;
    if (s1_lo < 0) s1_lo += M;
    int64_t s1_hi = (n_groups > 0) ? ((s1_lo + n_groups <= M) ? (s1_lo + n_groups) : M) : 0;
    int64_t s2_hi = (n_groups > 0 && s1_lo + n_groups > M) ? (s1_lo + n_groups - M) : 0;
    const int64_t k_align = k_start + i_align;
    const int64_t k_base1 = k_align - s1_lo * 4;
    const int64_t k_base2 = k_align + (M - s1_lo) * 4;

    const double dph1 = -df * u0;
    double d1_cyc = dph1 - floor(dph1);
    const double e1r = cos(VN_TWO_PI * d1_cyc), e1i = sin(VN_TWO_PI * d1_cyc);
    const double e2r = e1r * e1r - e1i * e1i, e2i = 2.0 * e1r * e1i;
    const double e3r = e2r * e1r - e2i * e1i, e3i = e2r * e1i + e2i * e1r;
    const __m256 ve1r = _mm256_set1_ps((float)e1r), ve1i = _mm256_set1_ps((float)e1i);
    const __m256 ve2r = _mm256_set1_ps((float)e2r), ve2i = _mm256_set1_ps((float)e2i);
    const __m256 ve3r = _mm256_set1_ps((float)e3r), ve3i = _mm256_set1_ps((float)e3i);
    double d4_cyc = 4.0 * dph1 - floor(4.0 * dph1);
    const double e4r = cos(VN_TWO_PI * d4_cyc), e4i = sin(VN_TWO_PI * d4_cyc);
    float wlr[8], wli[8];
    {
        double cr = 1.0, ci = 0.0;
        for (int l = 0; l < 4; l++) {
            wlr[2 * l] = wlr[2 * l + 1] = (float)cr;
            wli[2 * l] = wli[2 * l + 1] = (float)ci;
            double tr = cr * e4r - ci * e4i; ci = cr * e4i + ci * e4r; cr = tr;
        }
    }
    const __m256 vwlr = _mm256_loadu_ps(wlr), vwli = _mm256_loadu_ps(wli);

    /* Precompute k2 phase factor exp(-2*pi*i * (4*R*k2) * df * u0) once (C <= 4096). */
    float tab_k2_r[4096], tab_k2_i[4096];
    {
        double dR = (double)(4 * R) * dph1;
        double dR_c = dR - floor(dR);
        double sr = cos(VN_TWO_PI * dR_c), si = sin(VN_TWO_PI * dR_c);
        double cr = 1.0, ci = 0.0;
        for (int64_t k2 = 0; k2 < C; k2++) {
            if ((k2 & 255) == 0) {
                double c0 = (double)k2 * dR; c0 -= floor(c0);
                cr = cos(VN_TWO_PI * c0); ci = sin(VN_TWO_PI * c0);
            }
            tab_k2_r[k2] = (float)cr; tab_k2_i[k2] = (float)ci;
            double tr = cr * sr - ci * si; ci = cr * si + ci * sr; cr = tr;
        }
    }

    const uintptr_t dp_rem = ((uintptr_t)(dst4 + 4 * i_align)) & 31u;
    const int want_nt = (want_nt_in > 0) || (want_nt_in == 0 && (size_t)row_len * 16u >= (4u << 20));
    const int nt_mode = (want_nt && dp_rem == 0u) ? 1 : ((want_nt && dp_rem == 16u) ? 2 : 0);
    _Alignas(32) float buf_a[4][2][4][8];
    _Alignas(32) float buf_b[4][2][4][8];

    for (int64_t k1_0 = 0; k1_0 < R; k1_0 += BLK_K1) {
        for (int r = 0; r < 4; r++) {
            fftwf_complex *wa = work_a + (size_t)r * work_ld;
            fftwf_complex *sa = strip_all + (size_t)r * st_ld;
            for (int b = 0; b < BLK_K1; b++) {
                fftwf_execute_dft(f4->plan_C, wa + (k1_0 + b) * C_pad, sa + b * C_pad);
            }
        }
        for (int r = 0; r < 4; r++) {
            fftwf_complex *wb = work_b + (size_t)r * work_ld;
            fftwf_complex *sb = strip_all + (size_t)(4 + r) * st_ld;
            for (int b = 0; b < BLK_K1; b++) {
                fftwf_execute_dft(f4->plan_C, wb + (k1_0 + b) * C_pad, sb + b * C_pad);
            }
        }

        /* Emit any boundary bins falling in [k1_0, k1_0 + BLK_K1). */
        for (int bi = 0; bi < n_bnd; bi++) {
            if (bnd[bi].k1 >= k1_0 && bnd[bi].k1 < k1_0 + BLK_K1) {
                int64_t b = bnd[bi].k1 - k1_0;
                const float *pa = (const float *)(strip_all + (size_t)bnd[bi].r * st_ld + b * C_pad + bnd[bi].k2);
                const float *pb = (const float *)(strip_all + (size_t)(4 + bnd[bi].r) * st_ld + b * C_pad + bnd[bi].k2);
                double cyc = -((double)bnd[bi].k + u_fft) * df * u0; cyc -= floor(cyc);
                float rrf = (float)cos(VN_TWO_PI * cyc), rif = (float)sin(VN_TWO_PI * cyc);
                float ar = pa[0], ai = pa[1], br = pb[0], bi_v = pb[1];
                float *dp = dst4 + 4 * bnd[bi].i;
                dp[0] = ar * rrf - ai * rif; dp[1] = ar * rif + ai * rrf;
                dp[2] = br * rrf - bi_v * rif; dp[3] = br * rif + bi_v * rrf;
            }
        }
        if (n_groups <= 0) continue;

        __m256 vk1_r1[2], vk1_i1[2], vk1_r2[2], vk1_i2[2];
        for (int rb_i = 0; rb_i < 2; rb_i++) {
            double c1 = ((double)(k_base1 + 4 * (k1_0 + rb_i * 4)) + u_fft) * dph1; c1 -= floor(c1);
            __m256 b1r = _mm256_set1_ps((float)cos(VN_TWO_PI * c1)), b1i = _mm256_set1_ps((float)sin(VN_TWO_PI * c1));
            vk1_r1[rb_i] = _mm256_fnmadd_ps(b1i, vwli, _mm256_mul_ps(b1r, vwlr));
            vk1_i1[rb_i] = _mm256_fmadd_ps(b1i, vwlr, _mm256_mul_ps(b1r, vwli));
            vk1_r2[rb_i] = vk1_r1[rb_i]; vk1_i2[rb_i] = vk1_i1[rb_i];
            if (s2_hi > 0) {
                double c2 = ((double)(k_base2 + 4 * (k1_0 + rb_i * 4)) + u_fft) * dph1; c2 -= floor(c2);
                __m256 b2r = _mm256_set1_ps((float)cos(VN_TWO_PI * c2)), b2i = _mm256_set1_ps((float)sin(VN_TWO_PI * c2));
                vk1_r2[rb_i] = _mm256_fnmadd_ps(b2i, vwli, _mm256_mul_ps(b2r, vwlr));
                vk1_i2[rb_i] = _mm256_fmadd_ps(b2i, vwlr, _mm256_mul_ps(b2r, vwli));
            }
        }

        const float *sa_p[4] = {
            (const float *)(strip_all + 0 * st_ld), (const float *)(strip_all + 1 * st_ld),
            (const float *)(strip_all + 2 * st_ld), (const float *)(strip_all + 3 * st_ld)
        };
        const float *sb_p[4] = {
            (const float *)(strip_all + 4 * st_ld), (const float *)(strip_all + 5 * st_ld),
            (const float *)(strip_all + 6 * st_ld), (const float *)(strip_all + 7 * st_ld)
        };

        for (int64_t k2_0 = 0; k2_0 < C; k2_0 += 4) {
            int64_t blo = k2_0 * R + k1_0;
            int64_t bhi = (k2_0 + 3) * R + k1_0 + BLK_K1;
            if (!((bhi > s1_lo && blo < s1_hi) || (blo < s2_hi))) continue;

            for (int rb_i = 0; rb_i < 2; rb_i++) {
                int64_t rb_off = (int64_t)(rb_i * 4) * C_pad + k2_0;
                for (int r = 0; r < 4; r++) {
                    __m256 t0, t1, t2, t3;
                    fstat_c4x4_regs(sa_p[r] + 2 * rb_off, C_pad, &t0, &t1, &t2, &t3);
                    _mm256_store_ps(buf_a[0][rb_i][r], t0); _mm256_store_ps(buf_a[1][rb_i][r], t1);
                    _mm256_store_ps(buf_a[2][rb_i][r], t2); _mm256_store_ps(buf_a[3][rb_i][r], t3);
                    fstat_c4x4_regs(sb_p[r] + 2 * rb_off, C_pad, &t0, &t1, &t2, &t3);
                    _mm256_store_ps(buf_b[0][rb_i][r], t0); _mm256_store_ps(buf_b[1][rb_i][r], t1);
                    _mm256_store_ps(buf_b[2][rb_i][r], t2); _mm256_store_ps(buf_b[3][rb_i][r], t3);
                }
            }

            for (int dk = 0; dk < 4; dk++) {
                int64_t k2 = k2_0 + dk;
                __m256 tk2r = _mm256_set1_ps(tab_k2_r[k2]), tk2i = _mm256_set1_ps(tab_k2_i[k2]);
                for (int rb_i = 0; rb_i < 2; rb_i++) {
                    int64_t q = k2 * R + k1_0 + rb_i * 4;
                    int in_s1 = (q >= s1_lo && q + 4 <= s1_hi);
                    int in_s2 = (!in_s1 && q + 4 <= s2_hi);
                    if (in_s1 || in_s2) {
                        int64_t g_idx = in_s1 ? (q - s1_lo) : ((M - s1_lo) + q);
                        __m256 vr = in_s1 ? vk1_r1[rb_i] : vk1_r2[rb_i];
                        __m256 vi = in_s1 ? vk1_i1[rb_i] : vk1_i2[rb_i];
                        __m256 w0r = _mm256_fnmadd_ps(vi, tk2i, _mm256_mul_ps(vr, tk2r));
                        __m256 w0i = _mm256_fmadd_ps(vi, tk2r, _mm256_mul_ps(vr, tk2i));

                        __m256 a0 = _mm256_load_ps(buf_a[dk][rb_i][0]), b0 = _mm256_load_ps(buf_b[dk][rb_i][0]);
                        __m256 fa0 = _mm256_fmaddsub_ps(a0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(a0, a0, 0xB1), w0i));
                        __m256 fb0 = _mm256_fmaddsub_ps(b0, w0r, _mm256_mul_ps(_mm256_shuffle_ps(b0, b0, 0xB1), w0i));
                        __m256 c0_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));
                        __m256 c0_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa0), _mm256_castps_pd(fb0)));

                        __m256 w1r = _mm256_fnmadd_ps(w0i, ve1i, _mm256_mul_ps(w0r, ve1r));
                        __m256 w1i = _mm256_fmadd_ps(w0i, ve1r, _mm256_mul_ps(w0r, ve1i));
                        __m256 a1 = _mm256_load_ps(buf_a[dk][rb_i][1]), b1 = _mm256_load_ps(buf_b[dk][rb_i][1]);
                        __m256 fa1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
                        __m256 fb1 = _mm256_fmaddsub_ps(b1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(b1, b1, 0xB1), w1i));
                        __m256 c1_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));
                        __m256 c1_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa1), _mm256_castps_pd(fb1)));

                        __m256 w2r = _mm256_fnmadd_ps(w0i, ve2i, _mm256_mul_ps(w0r, ve2r));
                        __m256 w2i = _mm256_fmadd_ps(w0i, ve2r, _mm256_mul_ps(w0r, ve2i));
                        __m256 a2 = _mm256_load_ps(buf_a[dk][rb_i][2]), b2 = _mm256_load_ps(buf_b[dk][rb_i][2]);
                        __m256 fa2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
                        __m256 fb2 = _mm256_fmaddsub_ps(b2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(b2, b2, 0xB1), w2i));
                        __m256 c2_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa2), _mm256_castps_pd(fb2)));
                        __m256 c2_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa2), _mm256_castps_pd(fb2)));

                        __m256 w3r = _mm256_fnmadd_ps(w0i, ve3i, _mm256_mul_ps(w0r, ve3r));
                        __m256 w3i = _mm256_fmadd_ps(w0i, ve3r, _mm256_mul_ps(w0r, ve3i));
                        __m256 a3 = _mm256_load_ps(buf_a[dk][rb_i][3]), b3 = _mm256_load_ps(buf_b[dk][rb_i][3]);
                        __m256 fa3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));
                        __m256 fb3 = _mm256_fmaddsub_ps(b3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(b3, b3, 0xB1), w3i));
                        __m256 c3_02 = _mm256_castpd_ps(_mm256_unpacklo_pd(_mm256_castps_pd(fa3), _mm256_castps_pd(fb3)));
                        __m256 c3_13 = _mm256_castpd_ps(_mm256_unpackhi_pd(_mm256_castps_pd(fa3), _mm256_castps_pd(fb3)));

                        float *dp = dst4 + 4 * (i_align + g_idx * 4);
                        __m256 v0 = _mm256_permute2f128_ps(c0_02, c1_02, 0x20);
                        __m256 v1 = _mm256_permute2f128_ps(c2_02, c3_02, 0x20);
                        __m256 v2 = _mm256_permute2f128_ps(c0_13, c1_13, 0x20);
                        __m256 v3 = _mm256_permute2f128_ps(c2_13, c3_13, 0x20);
                        __m256 v4 = _mm256_permute2f128_ps(c0_02, c1_02, 0x31);
                        __m256 v5 = _mm256_permute2f128_ps(c2_02, c3_02, 0x31);
                        __m256 v6 = _mm256_permute2f128_ps(c0_13, c1_13, 0x31);
                        __m256 v7 = _mm256_permute2f128_ps(c2_13, c3_13, 0x31);
                        if (nt_mode == 1) {
                            _mm256_stream_ps(dp + 0,  v0);
                            _mm256_stream_ps(dp + 8,  v1);
                            _mm256_stream_ps(dp + 16, v2);
                            _mm256_stream_ps(dp + 24, v3);
                            _mm256_stream_ps(dp + 32, v4);
                            _mm256_stream_ps(dp + 40, v5);
                            _mm256_stream_ps(dp + 48, v6);
                            _mm256_stream_ps(dp + 56, v7);
                        } else if (nt_mode == 2) {
                            _mm_stream_ps(dp + 0,  _mm256_castps256_ps128(v0));
                            _mm256_stream_ps(dp + 4,  _mm256_permute2f128_ps(v0, v1, 0x21));
                            _mm256_stream_ps(dp + 12, _mm256_permute2f128_ps(v1, v2, 0x21));
                            _mm256_stream_ps(dp + 20, _mm256_permute2f128_ps(v2, v3, 0x21));
                            _mm256_stream_ps(dp + 28, _mm256_permute2f128_ps(v3, v4, 0x21));
                            _mm256_stream_ps(dp + 36, _mm256_permute2f128_ps(v4, v5, 0x21));
                            _mm256_stream_ps(dp + 44, _mm256_permute2f128_ps(v5, v6, 0x21));
                            _mm256_stream_ps(dp + 52, _mm256_permute2f128_ps(v6, v7, 0x21));
                            _mm_stream_ps(dp + 60, _mm256_extractf128_ps(v7, 1));
                        } else {
                            _mm256_storeu_ps(dp + 0,  v0);
                            _mm256_storeu_ps(dp + 8,  v1);
                            _mm256_storeu_ps(dp + 16, v2);
                            _mm256_storeu_ps(dp + 24, v3);
                            _mm256_storeu_ps(dp + 32, v4);
                            _mm256_storeu_ps(dp + 40, v5);
                            _mm256_storeu_ps(dp + 48, v6);
                            _mm256_storeu_ps(dp + 56, v7);
                        }
                    } else if ((q + 4 > s1_lo && q < s1_hi) || (q < s2_hi)) {
                        for (int l = 0; l < 4; l++) {
                            int64_t ql = q + l;
                            int64_t g_idx = -1;
                            if (ql >= s1_lo && ql < s1_hi) g_idx = ql - s1_lo;
                            else if (ql < s2_hi) g_idx = (M - s1_lo) + ql;
                            if (g_idx < 0) continue;
                            int64_t i_out = i_align + g_idx * 4;
                            float *dp = dst4 + 4 * i_out;
                            for (int r = 0; r < 4; r++) {
                                int64_t k = k_start + i_out + r;
                                double cyc = -((double)k + u_fft) * df * u0; cyc -= floor(cyc);
                                float rrf = (float)cos(VN_TWO_PI * cyc), rif = (float)sin(VN_TWO_PI * cyc);
                                float ar = buf_a[dk][rb_i][r][2 * l], ai = buf_a[dk][rb_i][r][2 * l + 1];
                                float br = buf_b[dk][rb_i][r][2 * l], bi_v = buf_b[dk][rb_i][r][2 * l + 1];
                                dp[4 * r + 0] = ar * rrf - ai * rif;
                                dp[4 * r + 1] = ar * rif + ai * rrf;
                                dp[4 * r + 2] = br * rrf - bi_v * rif;
                                dp[4 * r + 3] = br * rif + bi_v * rrf;
                            }
                        }
                    }
                }
            }
        }
    }
    if (nt_mode) _mm_sfence();
}

/* Fused 4-step Pass 2+3 + P=2 power assemble: BLK_K1=16 writes 128B (2 full cache lines) per k2 with NT stores! */
static void fstat_f4_pass23_assemble_p2(const vn_fft_4step *f4,
                                        fftwf_complex *work_a, fftwf_complex *work_b,
                                        fftwf_complex *strip_all,
                                        int64_t k_start, int64_t row_len,
                                        float fA, float fB, float f2C, int want_nt_in, float *dst) {
    enum { BLK_K1 = 16 };
    const int64_t R = f4->R, C = f4->C, C_pad = f4->C_pad, M = R * C;
    const size_t work_ld = (size_t)(R * C_pad);
    const size_t st_ld = (size_t)(BLK_K1 * C_pad);

    int64_t r0 = k_start & 1;
    int64_t i_align = (r0 == 0) ? 0 : 1;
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
    const __m256 vfA = _mm256_set1_ps(fA), vfB = _mm256_set1_ps(fB), vf2C = _mm256_set1_ps(f2C);
    const int want_nt = (want_nt_in > 0) || (want_nt_in == 0 && (size_t)row_len * sizeof(float) >= (8u << 20));
    int any_nt = 0;
    _Alignas(32) float out128[4][32];

    for (int64_t k1_0 = 0; k1_0 < R; k1_0 += BLK_K1) {
        for (int r = 0; r < 2; r++) {
            fftwf_complex *wa = work_a + (size_t)r * work_ld;
            fftwf_complex *sa = strip_all + (size_t)r * st_ld;
            for (int b = 0; b < BLK_K1; b++) {
                fftwf_execute_dft(f4->plan_C, wa + (k1_0 + b) * C_pad, sa + b * C_pad);
            }
        }
        for (int r = 0; r < 2; r++) {
            fftwf_complex *wb = work_b + (size_t)r * work_ld;
            fftwf_complex *sb = strip_all + (size_t)(2 + r) * st_ld;
            for (int b = 0; b < BLK_K1; b++) {
                fftwf_execute_dft(f4->plan_C, wb + (k1_0 + b) * C_pad, sb + b * C_pad);
            }
        }
        for (int bi = 0; bi < n_bnd; bi++) {
            if (bnd[bi].k1 >= k1_0 && bnd[bi].k1 < k1_0 + BLK_K1) {
                int64_t b = bnd[bi].k1 - k1_0;
                const float *pa = (const float *)(strip_all + (size_t)bnd[bi].r * st_ld + b * C_pad + bnd[bi].k2);
                const float *pb = (const float *)(strip_all + (size_t)(2 + bnd[bi].r) * st_ld + b * C_pad + bnd[bi].k2);
                float ar = pa[0], ai = pa[1], br = pb[0], bi_v = pb[1];
                dst[bnd[bi].i] = fB * (ar * ar + ai * ai) + fA * (br * br + bi_v * bi_v) + f2C * (ar * br + ai * bi_v);
            }
        }
        if (n_groups <= 0) continue;

        const float *sa0 = (const float *)(strip_all + 0 * st_ld);
        const float *sa1 = (const float *)(strip_all + 1 * st_ld);
        const float *sb0 = (const float *)(strip_all + 2 * st_ld);
        const float *sb1 = (const float *)(strip_all + 3 * st_ld);

        for (int64_t k2_0 = 0; k2_0 < C; k2_0 += 4) {
            int64_t blo = k2_0 * R + k1_0;
            int64_t bhi = (k2_0 + 3) * R + k1_0 + BLK_K1;
            if (!((bhi > s1_lo && blo < s1_hi) || (blo < s2_hi))) continue;

            for (int rb_i = 0; rb_i < 4; rb_i++) {
                int64_t rb = (int64_t)rb_i * 4;
                __m256 a0[4], a1[4], b0[4], b1[4];
                fstat_c4x4_regs(sa0 + 2 * (rb * C_pad + k2_0), C_pad, &a0[0], &a0[1], &a0[2], &a0[3]);
                fstat_c4x4_regs(sa1 + 2 * (rb * C_pad + k2_0), C_pad, &a1[0], &a1[1], &a1[2], &a1[3]);
                fstat_c4x4_regs(sb0 + 2 * (rb * C_pad + k2_0), C_pad, &b0[0], &b0[1], &b0[2], &b0[3]);
                fstat_c4x4_regs(sb1 + 2 * (rb * C_pad + k2_0), C_pad, &b1[0], &b1[1], &b1[2], &b1[3]);
                for (int dk = 0; dk < 4; dk++) {
                    __m256 alo = _mm256_permute2f128_ps(a0[dk], a1[dk], 0x20);
                    __m256 ahi = _mm256_permute2f128_ps(a0[dk], a1[dk], 0x31);
                    __m256 ar = _mm256_shuffle_ps(alo, ahi, 0x88), ai = _mm256_shuffle_ps(alo, ahi, 0xDD);
                    __m256 blo_v = _mm256_permute2f128_ps(b0[dk], b1[dk], 0x20);
                    __m256 bhi_v = _mm256_permute2f128_ps(b0[dk], b1[dk], 0x31);
                    __m256 br = _mm256_shuffle_ps(blo_v, bhi_v, 0x88), bi_v = _mm256_shuffle_ps(blo_v, bhi_v, 0xDD);
                    __m256 v = _mm256_fmadd_ps(vfB, _mm256_fmadd_ps(ar, ar, _mm256_mul_ps(ai, ai)),
                               _mm256_fmadd_ps(vfA, _mm256_fmadd_ps(br, br, _mm256_mul_ps(bi_v, bi_v)),
                                               _mm256_mul_ps(vf2C, _mm256_fmadd_ps(ar, br, _mm256_mul_ps(ai, bi_v)))));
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

static vn_status fstat_seg_fast(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                                vn_segspectra *out, vn_counters *cnt) {
    const int32_t n_seg = g->n_seg;
    const int32_t n_col = g->n_col;
    const int64_t Nf = g->Nf;
    const int64_t P = (int64_t)g->out_P;
    const int64_t row_len = (int64_t)g->n_bins + 2 * (int64_t)g->pad_bins;
    const int is_complex = (spec->emit == VN_EMIT_COMPLEX);
    const size_t elem_floats = is_complex ? 4u : 1u;

    const int use_pruned = (P >= 2 && (Nf % P) == 0 && (Nf / P) >= 16 && vn_fft_class(Nf / P) >= 0);
    const int64_t fft_len = use_pruned ? (Nf / P) : Nf;

    int64_t max_len = 1;
    for (int32_t s = 0; s < n_seg; s++) {
        double A = 0.0, B = 0.0, C = 0.0;
        int64_t a = g->j0[s], b = g->j1[s];
        int64_t len = b - a;
        if (len > max_len) max_len = len;
        vn_segment_abc(bs, a, b, &A, &B, &C);
        out->abc[s * 3 + 0] = A;
        out->abc[s * 3 + 1] = B;
        out->abc[s * 3 + 2] = C;
        double D = A * B - C * C;
        if (is_complex) {
            out->seg_active[s] = (uint8_t)(len > 0 && (A > 0.0 || B > 0.0));
        } else {
            out->seg_active[s] = (uint8_t)(len > 0 && D > 1.0e-6 * (A * B + 1.0e-300));
        }
    }

    const int r4_fused_shape = (use_pruned && row_len <= P * fft_len &&
                                ((is_complex && (P == 2 || P == 4)) || (!is_complex && P == 2)));
    const int prefer_r4 = ((r4_fused_shape || (use_pruned && fft_len >= 65536)) && max_len <= fft_len &&
                           fft_len >= 16384 && fft_len < 196608 && (fft_len & 255) == 0 &&
                           vn_fft_class(fft_len / 4) >= 0 && !getenv("VERNIER_FFT_4STEP_MIN"));
    vn_fft_4step f4 = {0};
    vn_status st = prefer_r4 ? vn_fft_4step_init_min(fft_len, FFTW_FORWARD, 196608, &f4)
                             : vn_fft_4step_init(fft_len, FFTW_FORWARD, &f4);
    if (st != VN_OK) return st;

    vn_fft_r4 r4 = {0};
    if (!f4.enabled &&
#if !VN_USE_AVX2
        !spec->phase64 &&
#endif
        max_len <= fft_len &&
        (!use_pruned || (P <= 16 && row_len >= P))) {
        const int64_t r4_min = r4_fused_shape ? 16384 : 32768;
        st = vn_fft_r4_init_min(fft_len, FFTW_FORWARD, r4_min, &r4);
        if (st != VN_OK) return st;
    }

    const int64_t total_tasks = (int64_t)n_seg * (int64_t)n_col;
    int max_thr = 1;
#ifdef _OPENMP
    max_thr = omp_get_max_threads();
    if (max_thr < 1) max_thr = 1;
#endif
    const int n_thr = (total_tasks < (int64_t)max_thr) ? ((total_tasks > 0) ? (int)total_tasks : 1) : max_thr;
    /* Fast OOP W1-step path when:
     * - M <= 65536 (1D FFTW_PRESERVE_INPUT), OR
     * - r4.enabled (16384 <= M < 196608: 4x L2-resident Q=M/4 FFTs preserve split input at zero cost!), OR
     * - f4.enabled (M >= 196608 or 65536: 4-step OOP preserves in at zero extra cost!). */
    const int can_w1_step = (use_pruned && (f4.enabled || r4.enabled || fft_len <= 65536) &&
#if !VN_USE_AVX2
                             !spec->phase64 &&
#endif
                             P <= 16 && row_len >= P && max_len <= fft_len);
    const int64_t out_ld = fft_len + 40; /* +320B = 5 cache lines: eliminates L1/L2 power-of-2 set aliasing */
    const size_t r4_sub_n = r4.enabled ? (size_t)(4 * r4.Q_ld) : 0u;
    const size_t contig_est_bytes =
        2u * sizeof(fftwf_complex) * ((r4.enabled ? r4_sub_n : (size_t)fft_len) + (size_t)(P * out_ld)) +
        (r4.enabled ? sizeof(fftwf_complex) * r4_sub_n : vn_fft_4step_ws_bytes(&f4)) +
        4u * sizeof(float) * (size_t)max_len;
    /* Contiguous 1-pass P-way interleaved extract:
     * - 1D FFT: P*M <= 262144 (<= 4 MB out buffers);
     * - r4 or 4-step OOP: total per-thread scratch * n_thr <= 512 MB (eliminates P-pass output RFO!). */
    const int can_contig_extract = (can_w1_step &&
                                    ((f4.enabled || r4.enabled)
                                         ? ((size_t)n_thr * contig_est_bytes <= (512u << 20))
                                         : ((P * fft_len) <= 262144)));
#if VN_USE_AVX2
    const int use_r4_fused = (can_contig_extract && r4.enabled && r4_fused_shape);
    const int use_f4_fused = (can_contig_extract && f4.enabled && f4.C <= 4096 && r4_fused_shape);
#else
    const int use_r4_fused = 0;
    const int use_f4_fused = 0;
#endif
    const size_t total_out_bytes = (size_t)n_seg * (size_t)n_col * (size_t)g->stride * elem_floats * sizeof(float);
    const char *nt_env = getenv("VERNIER_SPECTRA_NT");
    const int nt_off = (nt_env && strcmp(nt_env, "0") == 0);
    const int nt_force = (nt_env && strcmp(nt_env, "force") == 0);
    const int nt_eligible = (!nt_off) && (total_out_bytes >= (16ULL << 20));
    const size_t data_pf_bytes = nt_force ? total_out_bytes : g->data_prefaulted_bytes;
    const int use_inplace = (!can_w1_step && !f4.enabled && !r4.enabled && fft_len >= 131072);
    const int share_in_out = (use_inplace || (f4.enabled && !can_w1_step));
    const int use_w1_lut = (can_contig_extract && !r4.enabled && !f4.enabled && max_len <= 8192 && P >= 8);
    const int use_r4_lut = (use_r4_fused && P >= 2);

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

    int any_demod = (out->col_fd_u != NULL) ? 1 : 0;
    for (int32_t c = 0; !any_demod && c < n_col; c++) {
        if (out->col_fd[c] != 0.0 || out->col_fdd[c] != 0.0) { any_demod = 1; break; }
    }
    if (!any_demod) {
        for (int32_t s = 0; s < n_seg; s++) {
            if (g->u_fft[s] != 0.0) { any_demod = 1; break; }
        }
    }
    const int need_xa_buf = !(bs->n_det == 1 && bs->n_chan == 2 && !bs->valid);
    const int need_ya_buf = (any_demod && !can_contig_extract && !can_w1_step &&
                             !(!use_pruned && max_len <= Nf));
    const size_t f4_work_ld = f4.enabled ? (size_t)(f4.R * f4.C_pad) : 0u;
    const size_t f4_strip_p1 = f4.enabled ? (size_t)(64 * (f4.R_pad > f4.C_pad ? f4.R_pad : f4.C_pad)) : 0u;
    const size_t f4_strip_p2 = f4.enabled ? (size_t)((is_complex ? (2 * P * 8) : 64) * f4.C_pad) : 0u;
    const size_t f4_strip_n = use_f4_fused ? (f4_strip_p1 > f4_strip_p2 ? f4_strip_p1 : f4_strip_p2) : 0u;
    const size_t in_n = r4.enabled ? r4_sub_n : (size_t)fft_len;
    const size_t out_n = use_r4_fused ? (size_t)P * r4_sub_n
                         : use_f4_fused ? (size_t)P * f4_work_ld
                         : can_contig_extract ? (size_t)(P * out_ld)
                                              : (size_t)fft_len;
    const size_t b_in = ((sizeof(fftwf_complex) * in_n + 63u) & ~63u);
    const size_t b_out = share_in_out ? 0u : ((sizeof(fftwf_complex) * out_n + 63u) & ~63u);
    const size_t b_r4sub = (r4.enabled && !use_r4_fused) ? ((sizeof(fftwf_complex) * r4_sub_n + 63u) & ~63u) : 0u;
    const size_t b_f4ws = use_f4_fused ? ((sizeof(fftwf_complex) * f4_strip_n + 63u) & ~63u)
                                       : vn_fft_4step_ws_bytes(&f4);
    const size_t w1_lut_len = use_r4_lut ? (size_t)r4.Q : (use_w1_lut ? (size_t)max_len : 0u);
    const size_t b_w1lut = (w1_lut_len > 0) ? ((sizeof(float) * 2u * w1_lut_len + 63u) & ~63u) : 0u;
    const size_t b_f = ((sizeof(float) * (size_t)max_len + 63u) & ~63u);
    const size_t slab_bytes = 2u * b_in + 2u * b_out + b_r4sub + b_f4ws + b_w1lut +
                              (need_xa_buf ? 4u * b_f : 0u) + (need_ya_buf ? 4u * b_f : 0u);

    uint64_t total_ffts = 0;
    uint64_t total_demod = 0;
    uint64_t total_fstat = 0;
    int oom = 0;

    #pragma omp parallel if(n_thr > 1) num_threads(n_thr) reduction(+:total_ffts, total_demod, total_fstat) reduction(|:oom)
    {
        vn_prec_thread_init();
        vn_spec_scratch sc = {0};
        fftwf_complex *in_a = NULL, *in_b = NULL, *out_a = NULL, *out_b = NULL, *r4_sub_out = NULL;
        fftwf_complex *f4_strip = NULL;
        vn_fft_4step_ws ws4 = {0};
        float *w1_lut = NULL;
        float *xa_buf_r = NULL, *xa_buf_i = NULL, *xb_buf_r = NULL, *xb_buf_i = NULL;
        float *ya_buf_r = NULL, *ya_buf_i = NULL, *yb_buf_r = NULL, *yb_buf_i = NULL;

        if (!vn_spec_scratch_begin(&sc, slab_bytes)) {
            oom = 1;
        } else {
            in_a = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * in_n);
            in_b = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * in_n);
            out_a = share_in_out ? in_a : (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * out_n);
            out_b = share_in_out ? in_b : (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * out_n);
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
            if (w1_lut_len > 0) {
                w1_lut = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * 2u * w1_lut_len);
                if (!w1_lut) oom = 1;
            }
            if (need_xa_buf) {
                xa_buf_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
                xa_buf_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
                xb_buf_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
                xb_buf_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
            }
            if (need_ya_buf) {
                ya_buf_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
                ya_buf_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
                yb_buf_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
                yb_buf_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
            }
            if (!in_a || !in_b || !out_a || !out_b ||
                (need_xa_buf && (!xa_buf_r || !xa_buf_i || !xb_buf_r || !xb_buf_i)) ||
                (need_ya_buf && (!ya_buf_r || !ya_buf_i || !yb_buf_r || !yb_buf_i))) {
                oom = 1;
            }
        }

        int32_t cached_s = -1;
        const float *xa_r = NULL, *xa_i = NULL, *xb_r = NULL, *xb_i = NULL;

        /* Precompute compact L1/L2-resident interleaved W1 table once per thread (1D or Radix-4 Q-LUT). */
        if (w1_lut_len > 0 && w1_lut && !oom) {
            const double slope = use_r4_lut ? (-4.0 / (double)Nf) : (-1.0 / (double)Nf);
            double d1_cyc = slope - floor(slope);
            double d1r = cos(VN_TWO_PI * d1_cyc), d1i = sin(VN_TWO_PI * d1_cyc);
            double cr = 1.0, ci = 0.0;
            for (size_t j = 0; j < w1_lut_len; j++) {
                if ((j & 255u) == 0) {
                    double ct = slope * (double)j; ct -= floor(ct);
                    cr = cos(VN_TWO_PI * ct); ci = sin(VN_TWO_PI * ct);
                }
                w1_lut[2 * j + 0] = (float)cr;
                w1_lut[2 * j + 1] = (float)ci;
                double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
            }
        }

        #pragma omp for schedule(dynamic, 1)
        for (int64_t task = 0; task < total_tasks; task++) {
            if (oom) continue;
            int32_t s = (int32_t)(task / n_col);
            int32_t c = (int32_t)(task % n_col);
            const size_t row_off_floats = (((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride) * elem_floats;
            const size_t row_bytes = (size_t)g->stride * elem_floats * sizeof(float);
            const int want_nt = nt_off ? -1 : ((nt_eligible && (row_off_floats * sizeof(float) + row_bytes <= data_pf_bytes)) ? 1 : 0);
            float *row_base = out->data + row_off_floats;
            if (!out->seg_active[s]) {
#if VN_USE_AVX2
                if (want_nt > 0 && (((uintptr_t)row_base & 31u) == 0u) && (row_bytes >= 32u)) {
                    __m256 vz = _mm256_setzero_ps();
                    size_t i = 0;
                    for (; i + 128u <= row_bytes; i += 128u) {
                        _mm256_stream_ps((float *)((uint8_t *)row_base + i),      vz);
                        _mm256_stream_ps((float *)((uint8_t *)row_base + i + 32), vz);
                        _mm256_stream_ps((float *)((uint8_t *)row_base + i + 64), vz);
                        _mm256_stream_ps((float *)((uint8_t *)row_base + i + 96), vz);
                    }
                    for (; i + 32u <= row_bytes; i += 32u) _mm256_stream_ps((float *)((uint8_t *)row_base + i), vz);
                    _mm_sfence();
                    if (i < row_bytes) memset((uint8_t *)row_base + i, 0, row_bytes - i);
                } else
#endif
                memset(row_base, 0, row_bytes);
                continue;
            }

            int64_t a = g->j0[s], b = g->j1[s];
            int64_t len = b - a;
            double t_start = (bs->t0_gps + (double)a * bs->dt) - bs->ref_time_gps;
            double u0 = t_start - out->t_mid[s];
            double fdc = out->col_fd[c] + (out->col_fd_u ? out->col_fd_u[s] * out->col_dfd : 0.0);
            double fddc = out->col_fdd[c];
            double u_fft = g->u_fft[s];

            const int direct_2det_ok =
                (can_contig_extract && !use_f4_fused && n_col == 1 &&
                 fdc == 0.0 && fddc == 0.0 && u_fft == 0.0 &&
                 bs->n_det == 2 && bs->n_chan == 1 &&
                 (VN_USE_AVX2 || !r4.enabled) &&
                 vn_bs_range_valid_state(bs, 0, a, len) == 1 &&
                 vn_bs_range_valid_state(bs, 1, a, len) == 1);

            if (!direct_2det_ok && s != cached_s) {
                if (bs->n_det == 1 && bs->n_chan == 2 && vn_bs_range_valid_state(bs, 0, a, len) == 1) {
                    xa_r = vn_bs_re(bs, 0, 0) + a;
                    xa_i = vn_bs_im(bs, 0, 0) + a;
                    xb_r = vn_bs_re(bs, 0, 1) + a;
                    xb_i = vn_bs_im(bs, 0, 1) + a;
                } else {
                    load_segment_ab_fast(bs, a, len, xa_buf_r, xa_buf_i, xb_buf_r, xb_buf_i,
                                         &xa_r, &xa_i, &xb_r, &xb_i);
                }
                cached_s = s;
            }

            int64_t k_start = out->k0[s] - (int64_t)g->pad_bins;
            float fA = 0.0f, fB = 0.0f, f2C = 0.0f;
            if (!is_complex) {
                double A = out->abc[s * 3 + 0];
                double B = out->abc[s * 3 + 1];
                double C = out->abc[s * 3 + 2];
                double D = A * B - C * C;
                fA = (float)(2.0 * A / D);
                fB = (float)(2.0 * B / D);
                f2C = (float)(-4.0 * C / D);
            }

            if (can_contig_extract) {
                if (use_r4_fused) {
#if VN_USE_AVX2
                    if (direct_2det_ok) {
                        load_zero_r4_split_2det_ab(bs, a, len, r4.Q, r4.Q_ld, (float *)in_a, (float *)in_b);
                    } else {
                        demod_r4_split_ab_fast(xa_r, xa_i, xb_r, xb_i, len, r4.Q, r4.Q_ld, Nf, u0, bs->dt,
                                               fdc, fddc, u_fft, spec->phase64, (float *)in_a, (float *)in_b,
                                               (float *)out_a, (float *)out_b);
                        if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) total_demod += (uint64_t)len;
                    }
                    vn_fft_r4_exec_multi_lut_sub_only(&r4, in_a, out_a, r4_sub_n, P, w1_lut, len);
                    vn_fft_r4_exec_multi_lut_sub_only(&r4, in_b, out_b, r4_sub_n, P, w1_lut, len);
                    if (is_complex) {
                        if (P == 2) {
                            fstat_r4_combine_extract_complex_p2(&r4, out_a, out_b, k_start, row_len,
                                                                g->df_out, u0, u_fft, spec->phase64, want_nt, row_base);
                        } else {
                            fstat_r4_combine_extract_complex_p4(&r4, out_a, out_b, k_start, row_len,
                                                                g->df_out, u0, u_fft, spec->phase64, want_nt, row_base);
                        }
                    } else {
                        fstat_r4_combine_assemble_p2(&r4, out_a, out_b, k_start, row_len,
                                                     fA, fB, f2C, want_nt, row_base);
                    }
#endif
                } else if (use_f4_fused) {
#if VN_USE_AVX2
                    /* out_a + out_b = 16 * P * fft_len bytes: spills 24 MB L3 when P * fft_len >= 2M -> use NT stores! */
                    const int do_nt_w = ((size_t)P * (size_t)fft_len >= 2097152u);
                    if (fddc == 0.0 && f4.R <= 4096 && P >= 2 && P <= 4 &&
                        (!spec->phase64 || (fdc == 0.0 && u_fft == 0.0))) {
                        if (fdc != 0.0 || u_fft != 0.0) total_demod += (uint64_t)len;
                        vn_fft_4step_pass1_w1_multi_split(&f4, xa_r, xa_i, len, u0, bs->dt, fdc, u_fft,
                                                          out_a, f4_work_ld, f4_strip, P, do_nt_w);
                        vn_fft_4step_pass1_w1_multi_split(&f4, xb_r, xb_i, len, u0, bs->dt, fdc, u_fft,
                                                          out_b, f4_work_ld, f4_strip, P, do_nt_w);
                    } else {
                        demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, fft_len, Nf, u0, bs->dt,
                                                  fdc, fddc, u_fft, spec->phase64, (float *)in_a, (float *)in_b);
                        if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) total_demod += (uint64_t)len;
                        vn_fft_4step_pass1_w1_multi(&f4, in_a, out_a, f4_work_ld, f4_strip, P, do_nt_w);
                        vn_fft_4step_pass1_w1_multi(&f4, in_b, out_b, f4_work_ld, f4_strip, P, do_nt_w);
                    }
                    if (is_complex) {
                        if (P == 2) {
                            fstat_f4_pass23_extract_complex_p2(&f4, out_a, out_b, f4_strip, k_start, row_len,
                                                               g->df_out, u0, u_fft, want_nt, row_base);
                        } else {
                            fstat_f4_pass23_extract_complex_p4(&f4, out_a, out_b, f4_strip, k_start, row_len,
                                                               g->df_out, u0, u_fft, want_nt, row_base);
                        }
                    } else {
                        fstat_f4_pass23_assemble_p2(&f4, out_a, out_b, f4_strip, k_start, row_len,
                                                    fA, fB, f2C, want_nt, row_base);
                    }
#endif
                } else if (r4.enabled) {
#if VN_USE_AVX2
                    if (direct_2det_ok) {
                        load_zero_r4_split_2det_ab(bs, a, len, r4.Q, r4.Q_ld, (float *)in_a, (float *)in_b);
                    } else {
                        demod_r4_split_ab_fast(xa_r, xa_i, xb_r, xb_i, len, r4.Q, r4.Q_ld, Nf, u0, bs->dt,
                                               fdc, fddc, u_fft, spec->phase64, (float *)in_a, (float *)in_b,
                                               (float *)out_a, (float *)out_b);
                        if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) total_demod += (uint64_t)len;
                    }
#else
                    /* Demodulate directly into unused out_a/out_b, then 4-way split into L2-resident in_a/in_b. */
                    demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, fft_len, Nf, u0, bs->dt,
                                              fdc, fddc, u_fft, spec->phase64, (float *)out_a, (float *)out_b);
                    if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) total_demod += (uint64_t)len;
                    vn_fft_r4_split((const float *)out_a, len, r4.Q, r4.Q_ld, (float *)in_a);
                    vn_fft_r4_split((const float *)out_b, len, r4.Q, r4.Q_ld, (float *)in_b);
#endif
                    for (int64_t r = 0; r < P; r++) {
                        if (r > 0) vn_fft_r4_step_exec_sub(&r4, in_a, r4_sub_out, out_a + r * out_ld, len, Nf);
                        else       vn_fft_r4_exec_sub(&r4, in_a, r4_sub_out, out_a + r * out_ld);
                    }
                    for (int64_t r = 0; r < P; r++) {
                        if (r > 0) vn_fft_r4_step_exec_sub(&r4, in_b, r4_sub_out, out_b + r * out_ld, len, Nf);
                        else       vn_fft_r4_exec_sub(&r4, in_b, r4_sub_out, out_b + r * out_ld);
                    }
                } else {
                    if (direct_2det_ok) {
                        load_zero_interleaved_2det_ab(bs, a, len, fft_len, (float *)in_a, (float *)in_b);
                    } else {
                        demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, fft_len, Nf, u0, bs->dt,
                                                  fdc, fddc, u_fft, spec->phase64, (float *)in_a, (float *)in_b);
                        if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) total_demod += (uint64_t)len;
                    }

                    /* Split A-then-B keeps in_a hot in L2/L3 across all P FFTs, then in_b hot! */
                    if (f4.enabled) {
                        int64_t r0_k = k_start % P; if (r0_k < 0) r0_k += P;
                        int64_t q_min = (k_start - r0_k) / P;
                        int64_t k_last = k_start + row_len - 1;
                        int64_t rl_k = k_last % P; if (rl_k < 0) rl_k += P;
                        int64_t q_cnt = ((k_last - rl_k) / P) - q_min + 1;
                        const int f4_nt = (fft_len >= 1048576);
                        for (int64_t r = 0; r < P; r++) {
                            vn_fft_4step_exec_oop_w1(&f4, in_a, out_a + r * out_ld, &ws4, r, P, q_min, q_cnt, f4_nt);
                        }
                        for (int64_t r = 0; r < P; r++) {
                            vn_fft_4step_exec_oop_w1(&f4, in_b, out_b + r * out_ld, &ws4, r, P, q_min, q_cnt, f4_nt);
                        }
                    } else if (use_w1_lut) {
                        for (int64_t r = 0; r < P; r++) {
                            if (r > 0) {
                                float *p_in = (float *)in_a;
                                int64_t j = 0;
#if VN_USE_AVX2
                                for (; j + 8 <= len; j += 8) {
                                    __m256 v0 = _mm256_loadu_ps(p_in + 2 * j);
                                    __m256 v0s = _mm256_shuffle_ps(v0, v0, 0xB1);
                                    __m256 w0 = _mm256_loadu_ps(w1_lut + 2 * j);
                                    _mm256_storeu_ps(p_in + 2 * j, _mm256_fmaddsub_ps(v0, _mm256_moveldup_ps(w0),
                                                     _mm256_mul_ps(v0s, _mm256_movehdup_ps(w0))));
                                    __m256 v1 = _mm256_loadu_ps(p_in + 2 * j + 8);
                                    __m256 v1s = _mm256_shuffle_ps(v1, v1, 0xB1);
                                    __m256 w1 = _mm256_loadu_ps(w1_lut + 2 * j + 8);
                                    _mm256_storeu_ps(p_in + 2 * j + 8, _mm256_fmaddsub_ps(v1, _mm256_moveldup_ps(w1),
                                                     _mm256_mul_ps(v1s, _mm256_movehdup_ps(w1))));
                                }
#endif
                                for (; j < len; j++) {
                                    float wr = w1_lut[2 * j], wi = w1_lut[2 * j + 1];
                                    float xr = p_in[2 * j], xi = p_in[2 * j + 1];
                                    p_in[2 * j + 0] = xr * wr - xi * wi;
                                    p_in[2 * j + 1] = xr * wi + xi * wr;
                                }
                            }
                            fftwf_execute_dft(plan, in_a, out_a + r * out_ld);
                        }
                        for (int64_t r = 0; r < P; r++) {
                            if (r > 0) {
                                float *p_in = (float *)in_b;
                                int64_t j = 0;
#if VN_USE_AVX2
                                for (; j + 8 <= len; j += 8) {
                                    __m256 v0 = _mm256_loadu_ps(p_in + 2 * j);
                                    __m256 v0s = _mm256_shuffle_ps(v0, v0, 0xB1);
                                    __m256 w0 = _mm256_loadu_ps(w1_lut + 2 * j);
                                    _mm256_storeu_ps(p_in + 2 * j, _mm256_fmaddsub_ps(v0, _mm256_moveldup_ps(w0),
                                                     _mm256_mul_ps(v0s, _mm256_movehdup_ps(w0))));
                                    __m256 v1 = _mm256_loadu_ps(p_in + 2 * j + 8);
                                    __m256 v1s = _mm256_shuffle_ps(v1, v1, 0xB1);
                                    __m256 w1 = _mm256_loadu_ps(w1_lut + 2 * j + 8);
                                    _mm256_storeu_ps(p_in + 2 * j + 8, _mm256_fmaddsub_ps(v1, _mm256_moveldup_ps(w1),
                                                     _mm256_mul_ps(v1s, _mm256_movehdup_ps(w1))));
                                }
#endif
                                for (; j < len; j++) {
                                    float wr = w1_lut[2 * j], wi = w1_lut[2 * j + 1];
                                    float xr = p_in[2 * j], xi = p_in[2 * j + 1];
                                    p_in[2 * j + 0] = xr * wr - xi * wi;
                                    p_in[2 * j + 1] = xr * wi + xi * wr;
                                }
                            }
                            fftwf_execute_dft(plan, in_b, out_b + r * out_ld);
                        }
                    } else {
                        for (int64_t r = 0; r < P; r++) {
                            if (r > 0) mul_single_inplace_w1_reg((float *)in_a, len, Nf);
                            fftwf_execute_dft(plan, in_a, out_a + r * out_ld);
                        }
                        for (int64_t r = 0; r < P; r++) {
                            if (r > 0) mul_single_inplace_w1_reg((float *)in_b, len, Nf);
                            fftwf_execute_dft(plan, in_b, out_b + r * out_ld);
                        }
                    }
                }

                if (!use_r4_fused && !use_f4_fused) {
                    if (is_complex) {
                        extract_complex_row_contig((const float *)out_a, (const float *)out_b, fft_len, out_ld, P,
                                                   k_start, row_len, g->df_out, u0, u_fft,
                                                   spec->phase64, want_nt, row_base);
                    } else {
                        assemble_2f_row_contig((const float *)out_a, (const float *)out_b, fft_len, out_ld, P,
                                               k_start, row_len, fA, fB, f2C, want_nt, row_base);
                    }
                }
            } else if (can_w1_step) {
                if (r4.enabled) {
                    demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, fft_len, Nf, u0, bs->dt,
                                              fdc, fddc, u_fft, spec->phase64, (float *)out_a, (float *)out_b);
                    if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) total_demod += (uint64_t)len;
                    vn_fft_r4_split((const float *)out_a, len, r4.Q, r4.Q_ld, (float *)in_a);
                    vn_fft_r4_split((const float *)out_b, len, r4.Q, r4.Q_ld, (float *)in_b);
                } else {
                    demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, fft_len, Nf, u0, bs->dt,
                                              fdc, fddc, u_fft, spec->phase64, (float *)in_a, (float *)in_b);
                    if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) total_demod += (uint64_t)len;
                }

                int64_t r0 = k_start % P;
                if (r0 < 0) r0 += P;
                const int f4_nt = (fft_len >= 1048576);
                for (int64_t r = 0; r < P; r++) {
                    int64_t i0 = (r >= r0) ? (r - r0) : (r - r0 + P);
                    int64_t n_r = (row_len - 1 - i0) / P + 1;
                    int64_t k_first = k_start + i0;
                    int64_t q_start = (k_first - r) / P;

                    if (r4.enabled) {
                        if (r > 0) {
                            vn_fft_r4_step_exec_sub(&r4, in_a, r4_sub_out, out_a, len, Nf);
                            vn_fft_r4_step_exec_sub(&r4, in_b, r4_sub_out, out_b, len, Nf);
                        } else {
                            vn_fft_r4_exec_sub(&r4, in_a, r4_sub_out, out_a);
                            vn_fft_r4_exec_sub(&r4, in_b, r4_sub_out, out_b);
                        }
                    } else if (f4.enabled) {
                        vn_fft_4step_exec_oop_w1(&f4, in_a, out_a, &ws4, r, P, q_start, n_r, f4_nt);
                        vn_fft_4step_exec_oop_w1(&f4, in_b, out_b, &ws4, r, P, q_start, n_r, f4_nt);
                    } else {
                        if (r > 0) mul_ab_inplace_w1_reg((float *)in_a, (float *)in_b, len, Nf);
                        fftwf_execute_dft(plan, in_a, out_a);
                        fftwf_execute_dft(plan, in_b, out_b);
                    }

                    if (is_complex) {
                        extract_complex_row_strided((const float *)out_a, (const float *)out_b, fft_len,
                                                    q_start, k_first, P, n_r, g->df_out, u0, u_fft,
                                                    spec->phase64, row_base + 4 * i0);
                    } else {
                        assemble_2f_row_strided((const float *)out_a, (const float *)out_b, fft_len,
                                                q_start, n_r, fA, fB, f2C, row_base + i0, P);
                    }
                }
            } else if (!use_pruned && len <= Nf) {
                if (r4.enabled) {
                    demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, Nf, Nf, u0, bs->dt,
                                              fdc, fddc, u_fft, spec->phase64, (float *)out_a, (float *)out_b);
                    if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) total_demod += (uint64_t)len;
                    vn_fft_r4_split((const float *)out_a, len, r4.Q, r4.Q_ld, (float *)in_a);
                    vn_fft_r4_split((const float *)out_b, len, r4.Q, r4.Q_ld, (float *)in_b);
                    vn_fft_r4_exec_sub(&r4, in_a, r4_sub_out, out_a);
                    vn_fft_r4_exec_sub(&r4, in_b, r4_sub_out, out_b);
                } else {
                    demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, Nf, Nf, u0, bs->dt,
                                              fdc, fddc, u_fft, spec->phase64, (float *)in_a, (float *)in_b);
                    if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) total_demod += (uint64_t)len;

                    if (f4.enabled) vn_fft_4step_exec(&f4, in_a, &ws4);
                    else fftwf_execute_dft(plan, in_a, out_a);

                    if (f4.enabled) vn_fft_4step_exec(&f4, in_b, &ws4);
                    else fftwf_execute_dft(plan, in_b, out_b);
                }

                if (is_complex) {
                    extract_complex_row_strided((const float *)out_a, (const float *)out_b, Nf,
                                                k_start, k_start, 1, row_len, g->df_out, u0, u_fft,
                                                spec->phase64, row_base);
                } else {
                    assemble_2f_row_strided((const float *)out_a, (const float *)out_b, Nf,
                                            k_start, row_len, fA, fB, f2C, row_base, 1);
                }
            } else {
                const float *ya_r, *ya_i, *yb_r, *yb_i;
                if (fdc == 0.0 && fddc == 0.0 && u_fft == 0.0) {
                    ya_r = xa_r; ya_i = xa_i; yb_r = xb_r; yb_i = xb_i;
                } else {
                    demod_split_ab_fast(xa_r, xa_i, xb_r, xb_i, len, Nf, u0, bs->dt, fdc, fddc, u_fft,
                                        spec->phase64, ya_buf_r, ya_buf_i, yb_buf_r, yb_buf_i);
                    ya_r = ya_buf_r; ya_i = ya_buf_i; yb_r = yb_buf_r; yb_i = yb_buf_i;
                    total_demod += (uint64_t)len;
                }

                if (use_pruned) {
                    int64_t r0 = k_start % P;
                    if (r0 < 0) r0 += P;
                    for (int64_t r = 0; r < P; r++) {
                        int64_t i0 = (r >= r0) ? (r - r0) : (r - r0 + P);
                        if (i0 >= row_len) continue;
                        int64_t n_r = (row_len - 1 - i0) / P + 1;
                        int64_t k_first = k_start + i0;
                        int64_t q_start = (k_first - r) / P;

                        pack_twiddle_1(ya_r, ya_i, len, fft_len, Nf, r, spec->phase64, (float *)in_a);
                        if (f4.enabled) vn_fft_4step_exec(&f4, in_a, &ws4);
                        else fftwf_execute_dft(plan, in_a, out_a);

                        pack_twiddle_1(yb_r, yb_i, len, fft_len, Nf, r, spec->phase64, (float *)in_b);
                        if (f4.enabled) vn_fft_4step_exec(&f4, in_b, &ws4);
                        else fftwf_execute_dft(plan, in_b, out_b);

                        if (is_complex) {
                            extract_complex_row_strided((const float *)out_a, (const float *)out_b, fft_len,
                                                        q_start, k_first, P, n_r, g->df_out, u0, u_fft,
                                                        spec->phase64, row_base + 4 * i0);
                        } else {
                            assemble_2f_row_strided((const float *)out_a, (const float *)out_b, fft_len,
                                                    q_start, n_r, fA, fB, f2C, row_base + i0, P);
                        }
                    }
                } else {
                    pack_twiddle_1(ya_r, ya_i, len, Nf, Nf, 0, spec->phase64, (float *)in_a);
                    if (f4.enabled) vn_fft_4step_exec(&f4, in_a, &ws4);
                    else fftwf_execute_dft(plan, in_a, out_a);

                    pack_twiddle_1(yb_r, yb_i, len, Nf, Nf, 0, spec->phase64, (float *)in_b);
                    if (f4.enabled) vn_fft_4step_exec(&f4, in_b, &ws4);
                    else fftwf_execute_dft(plan, in_b, out_b);

                    if (is_complex) {
                        extract_complex_row_strided((const float *)out_a, (const float *)out_b, Nf,
                                                    k_start, k_start, 1, row_len, g->df_out, u0, u_fft,
                                                    spec->phase64, row_base);
                    } else {
                        assemble_2f_row_strided((const float *)out_a, (const float *)out_b, Nf,
                                                k_start, row_len, fA, fB, f2C, row_base, 1);
                    }
                }
            }

            total_ffts += 2;
            if (!is_complex) total_fstat += (uint64_t)row_len;

            if (g->stride > row_len) {
                memset(row_base + (size_t)row_len * elem_floats, 0,
                       sizeof(float) * (size_t)(g->stride - row_len) * elem_floats);
            }
        }

        vn_spec_scratch_end(&sc);
    }

    if (oom) return VN_ENOMEM;
    if (total_ffts > 0) {
        st = vn_count_fft(cnt, Nf, total_ffts);
        if (st != VN_OK) return st;
    }
    vn_count(cnt, VN_U_DEMOD_SAMPLE, total_demod);
    vn_count(cnt, VN_U_FSTAT_BIN, total_fstat);
    return VN_OK;
}

#endif /* VN_HAVE_FFTW */

vn_status vn_spec_run_fstat_seg(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                                vn_segspectra *out, vn_counters *cnt) {
#ifndef VN_HAVE_FFTW
    (void)spec; (void)bs; (void)g; (void)out; (void)cnt;
    return VN_EBACKEND;
#else
    if (spec->impl == 1) {
        return fstat_seg_ref(spec, bs, g, out, cnt);
    }
    if (spec->impl == 0) {
        const char *env = getenv("VERNIER_SPECTRA_FSTAT_IMPL");
        if (env && strcmp(env, "ref") == 0) {
            return fstat_seg_ref(spec, bs, g, out, cnt);
        }
        return fstat_seg_fast(spec, bs, g, out, cnt);
    }
    return VN_EINVAL;
#endif
}

/* ==================== F-stat stream: Group-Streamed fstat_seg in L3 ==================== */

#ifdef VN_HAVE_FFTW

struct vn_fstat_stream_ctx {
    const vn_spectra_spec *spec;
    const vn_bandseries *bs;
    vn_spec_geom g;
    vn_segspectra *meta;
    int32_t max_blk_segs;
    int64_t row_len;
    int64_t P;
    int64_t fft_len;
    int64_t max_len;
    int64_t out_ld;
    int use_pruned;
    int can_w1_step;
    int can_contig_extract;
    int use_r4_fused;
    int use_f4_fused;
    int use_inplace;
    int share_in_out;
    int use_w1_lut;
    int use_r4_lut;
    int need_xa_buf;
    int need_ya_buf;
    vn_fft_4step f4;
    vn_fft_r4 r4;
    fftwf_plan plan;
    size_t r4_sub_n;
    size_t f4_work_ld;
    size_t f4_strip_n;
    size_t in_n;
    size_t out_n;
    size_t w1_lut_len;
    size_t slab_bytes;
    int max_thr;
    /* Persistent single-thread scratch slab & W1 LUT (zero per-block setup overhead for nthreads=1). */
    uint8_t *st_slab;
    fftwf_complex *st_in_a, *st_in_b, *st_out_a, *st_out_b, *st_r4_sub_out, *st_f4_strip;
    vn_fft_4step_ws st_ws4;
    float *st_w1_lut;
    float *st_xa_r, *st_xa_i, *st_xb_r, *st_xb_i;
    float *st_ya_r, *st_ya_i, *st_yb_r, *st_yb_i;
    /* Single reusable L3-resident block buffer (2 MB aligned + MADV_HUGEPAGE when >= 2 MB). */
    float *blk_data;
    size_t blk_bytes;
};

static inline void fstat_w1_mul_lut(float *p_in, const float *w1_lut, int64_t len) {
    int64_t j = 0;
#if VN_USE_AVX2
    for (; j + 8 <= len; j += 8) {
        __m256 v0 = _mm256_loadu_ps(p_in + 2 * j);
        __m256 v0s = _mm256_shuffle_ps(v0, v0, 0xB1);
        __m256 w0 = _mm256_loadu_ps(w1_lut + 2 * j);
        _mm256_storeu_ps(p_in + 2 * j, _mm256_fmaddsub_ps(v0, _mm256_moveldup_ps(w0),
                         _mm256_mul_ps(v0s, _mm256_movehdup_ps(w0))));
        __m256 v1 = _mm256_loadu_ps(p_in + 2 * j + 8);
        __m256 v1s = _mm256_shuffle_ps(v1, v1, 0xB1);
        __m256 w1 = _mm256_loadu_ps(w1_lut + 2 * j + 8);
        _mm256_storeu_ps(p_in + 2 * j + 8, _mm256_fmaddsub_ps(v1, _mm256_moveldup_ps(w1),
                         _mm256_mul_ps(v1s, _mm256_movehdup_ps(w1))));
    }
#endif
    for (; j < len; j++) {
        float wr = w1_lut[2 * j], wi = w1_lut[2 * j + 1];
        float xr = p_in[2 * j], xi = p_in[2 * j + 1];
        p_in[2 * j + 0] = xr * wr - xi * wi;
        p_in[2 * j + 1] = xr * wi + xi * wr;
    }
}

static void fstat_stream_eval_task(const vn_fstat_stream_ctx *ctx,
                                   int32_t s, int32_t c, int32_t s_lo,
                                   int64_t act_lo, int64_t act_hi, const uint64_t *bin_mask,
                                   fftwf_complex *in_a, fftwf_complex *in_b,
                                   fftwf_complex *out_a, fftwf_complex *out_b,
                                   fftwf_complex *r4_sub_out, fftwf_complex *f4_strip,
                                   vn_fft_4step_ws *ws4, const float *w1_lut,
                                   float *xa_buf_r, float *xa_buf_i, float *xb_buf_r, float *xb_buf_i,
                                   float *ya_buf_r, float *ya_buf_i, float *yb_buf_r, float *yb_buf_i,
                                   int32_t *cached_s,
                                   const float **xa_r_io, const float **xa_i_io,
                                   const float **xb_r_io, const float **xb_i_io,
                                   float *blk_data,
                                   uint64_t *total_ffts, uint64_t *total_demod) {
    const vn_spectra_spec *spec = ctx->spec;
    const vn_bandseries *bs = ctx->bs;
    const vn_spec_geom *g = &ctx->g;
    const vn_segspectra *out = ctx->meta;
    const int32_t n_col = g->n_col;
    const int64_t Nf = g->Nf;
    const int64_t P = ctx->P;
    const int64_t fft_len = ctx->fft_len;
    const int64_t row_len = ctx->row_len;
    const int64_t out_ld = ctx->out_ld;
    const int want_nt = 0; /* L3-resident streaming buffer: always cacheable stores */
    (void)f4_strip;

    float *row_base = blk_data + (((size_t)(s - s_lo) * (size_t)n_col + (size_t)c) * (size_t)g->stride) * 4u;
    if (!out->seg_active[s]) {
        memset(row_base, 0, sizeof(float) * (size_t)g->stride * 4u);
        return;
    }

    int64_t a = g->j0[s], b = g->j1[s];
    int64_t len = b - a;
    double t_start = (bs->t0_gps + (double)a * bs->dt) - bs->ref_time_gps;
    double u0 = t_start - out->t_mid[s];
    double fdc = out->col_fd[c];
    double fddc = out->col_fdd[c];
    double u_fft = g->u_fft[s];

    const int direct_2det_ok =
        (ctx->can_contig_extract && !ctx->use_f4_fused && n_col == 1 &&
         fdc == 0.0 && fddc == 0.0 && u_fft == 0.0 &&
         bs->n_det == 2 && bs->n_chan == 1 &&
         (VN_USE_AVX2 || !ctx->r4.enabled) &&
         vn_bs_range_valid_state(bs, 0, a, len) == 1 &&
         vn_bs_range_valid_state(bs, 1, a, len) == 1);

    if (!direct_2det_ok && s != *cached_s) {
        if (bs->n_det == 1 && bs->n_chan == 2 && vn_bs_range_valid_state(bs, 0, a, len) == 1) {
            *xa_r_io = vn_bs_re(bs, 0, 0) + a;
            *xa_i_io = vn_bs_im(bs, 0, 0) + a;
            *xb_r_io = vn_bs_re(bs, 0, 1) + a;
            *xb_i_io = vn_bs_im(bs, 0, 1) + a;
        } else {
            load_segment_ab_fast(bs, a, len, xa_buf_r, xa_buf_i, xb_buf_r, xb_buf_i,
                                 xa_r_io, xa_i_io, xb_r_io, xb_i_io);
        }
        *cached_s = s;
    }
    const float *xa_r = *xa_r_io, *xa_i = *xa_i_io, *xb_r = *xb_r_io, *xb_i = *xb_i_io;

    int64_t k_start = out->k0[s] - (int64_t)g->pad_bins;

    /* Compute active sub-bin offset bitmask r_mask (0-ULP bit-identical FFT skip). */
    uint32_t r_mask = ~0u;
    int64_t r_max = P - 1;
    if (ctx->use_pruned && P <= 32 && act_lo < act_hi) {
        if (bin_mask) {
            const uint32_t full_mask = (P == 32) ? ~0u : ((1u << (unsigned)P) - 1u);
            r_mask = 0u;
            r_max = -1;
            int64_t w0 = act_lo >> 6, w1 = (act_hi - 1) >> 6;
            for (int64_t w = w0; w <= w1; w++) {
                uint64_t bits = bin_mask[w];
                while (bits) {
                    int bit = __builtin_ctzll(bits);
                    bits &= bits - 1;
                    int64_t idx = (w << 6) + bit;
                    if (idx < act_lo || idx >= act_hi) continue;
                    int64_t r = (k_start + idx) % P;
                    if (r < 0) r += P;
                    r_mask |= (1u << (unsigned)r);
                    if (r > r_max) r_max = r;
                }
                if (r_mask == full_mask) { r_max = P - 1; break; }
            }
            if (r_max < 0) return;
        } else if ((act_hi - act_lo) < P) {
            r_mask = 0u;
            r_max = -1;
            for (int64_t i = act_lo; i < act_hi; i++) {
                int64_t r = (k_start + i) % P;
                if (r < 0) r += P;
                r_mask |= (1u << (unsigned)r);
                if (r > r_max) r_max = r;
            }
            if (r_max < 0) return;
        }
    }

    if (ctx->can_contig_extract) {
        if (ctx->use_r4_fused) {
#if VN_USE_AVX2
            if (direct_2det_ok) {
                load_zero_r4_split_2det_ab(bs, a, len, ctx->r4.Q, ctx->r4.Q_ld, (float *)in_a, (float *)in_b);
            } else {
                demod_r4_split_ab_fast(xa_r, xa_i, xb_r, xb_i, len, ctx->r4.Q, ctx->r4.Q_ld, Nf, u0, bs->dt,
                                       fdc, fddc, u_fft, spec->phase64, (float *)in_a, (float *)in_b,
                                       (float *)out_a, (float *)out_b);
                if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) *total_demod += (uint64_t)len;
            }
            vn_fft_r4_exec_multi_lut_sub_only(&ctx->r4, in_a, out_a, ctx->r4_sub_n, P, w1_lut, len);
            vn_fft_r4_exec_multi_lut_sub_only(&ctx->r4, in_b, out_b, ctx->r4_sub_n, P, w1_lut, len);
            if (P == 2) {
                fstat_r4_combine_extract_complex_p2(&ctx->r4, out_a, out_b, k_start, row_len,
                                                    g->df_out, u0, u_fft, spec->phase64, want_nt, row_base);
            } else {
                fstat_r4_combine_extract_complex_p4(&ctx->r4, out_a, out_b, k_start, row_len,
                                                    g->df_out, u0, u_fft, spec->phase64, want_nt, row_base);
            }
#endif
        } else if (ctx->use_f4_fused) {
#if VN_USE_AVX2
            const int do_nt_w = ((size_t)P * (size_t)fft_len >= 2097152u);
            if (fddc == 0.0 && ctx->f4.R <= 4096 && P >= 2 && P <= 4 &&
                (!spec->phase64 || (fdc == 0.0 && u_fft == 0.0))) {
                if (fdc != 0.0 || u_fft != 0.0) *total_demod += (uint64_t)len;
                vn_fft_4step_pass1_w1_multi_split(&ctx->f4, xa_r, xa_i, len, u0, bs->dt, fdc, u_fft,
                                                  out_a, ctx->f4_work_ld, f4_strip, P, do_nt_w);
                vn_fft_4step_pass1_w1_multi_split(&ctx->f4, xb_r, xb_i, len, u0, bs->dt, fdc, u_fft,
                                                  out_b, ctx->f4_work_ld, f4_strip, P, do_nt_w);
            } else {
                demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, fft_len, Nf, u0, bs->dt,
                                          fdc, fddc, u_fft, spec->phase64, (float *)in_a, (float *)in_b);
                if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) *total_demod += (uint64_t)len;
                vn_fft_4step_pass1_w1_multi(&ctx->f4, in_a, out_a, ctx->f4_work_ld, f4_strip, P, do_nt_w);
                vn_fft_4step_pass1_w1_multi(&ctx->f4, in_b, out_b, ctx->f4_work_ld, f4_strip, P, do_nt_w);
            }
            if (P == 2) {
                fstat_f4_pass23_extract_complex_p2(&ctx->f4, out_a, out_b, f4_strip, k_start, row_len,
                                                   g->df_out, u0, u_fft, want_nt, row_base);
            } else {
                fstat_f4_pass23_extract_complex_p4(&ctx->f4, out_a, out_b, f4_strip, k_start, row_len,
                                                   g->df_out, u0, u_fft, want_nt, row_base);
            }
#endif
        } else if (ctx->r4.enabled) {
#if VN_USE_AVX2
            if (direct_2det_ok) {
                load_zero_r4_split_2det_ab(bs, a, len, ctx->r4.Q, ctx->r4.Q_ld, (float *)in_a, (float *)in_b);
            } else {
                demod_r4_split_ab_fast(xa_r, xa_i, xb_r, xb_i, len, ctx->r4.Q, ctx->r4.Q_ld, Nf, u0, bs->dt,
                                       fdc, fddc, u_fft, spec->phase64, (float *)in_a, (float *)in_b,
                                       (float *)out_a, (float *)out_b);
                if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) *total_demod += (uint64_t)len;
            }
#else
            demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, fft_len, Nf, u0, bs->dt,
                                      fdc, fddc, u_fft, spec->phase64, (float *)out_a, (float *)out_b);
            if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) *total_demod += (uint64_t)len;
            vn_fft_r4_split((const float *)out_a, len, ctx->r4.Q, ctx->r4.Q_ld, (float *)in_a);
            vn_fft_r4_split((const float *)out_b, len, ctx->r4.Q, ctx->r4.Q_ld, (float *)in_b);
#endif
            for (int64_t r = 0; r <= r_max; r++) {
                if (r > 0) vn_fft_r4_step_exec_sub(&ctx->r4, in_a, r4_sub_out, out_a + r * out_ld, len, Nf);
                else       vn_fft_r4_exec_sub(&ctx->r4, in_a, r4_sub_out, out_a + r * out_ld);
            }
            for (int64_t r = 0; r <= r_max; r++) {
                if (r > 0) vn_fft_r4_step_exec_sub(&ctx->r4, in_b, r4_sub_out, out_b + r * out_ld, len, Nf);
                else       vn_fft_r4_exec_sub(&ctx->r4, in_b, r4_sub_out, out_b + r * out_ld);
            }
        } else {
            if (direct_2det_ok) {
                load_zero_interleaved_2det_ab(bs, a, len, fft_len, (float *)in_a, (float *)in_b);
            } else {
                demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, fft_len, Nf, u0, bs->dt,
                                          fdc, fddc, u_fft, spec->phase64, (float *)in_a, (float *)in_b);
                if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) *total_demod += (uint64_t)len;
            }
            if (ctx->f4.enabled) {
                int64_t r0_k = k_start % P; if (r0_k < 0) r0_k += P;
                int64_t q_min = (k_start - r0_k) / P;
                int64_t k_last = k_start + row_len - 1;
                int64_t rl_k = k_last % P; if (rl_k < 0) rl_k += P;
                int64_t q_cnt = ((k_last - rl_k) / P) - q_min + 1;
                const int f4_nt = (fft_len >= 1048576);
                for (int64_t r = 0; r <= r_max; r++) {
                    if ((r_mask >> (unsigned)r) & 1u)
                        vn_fft_4step_exec_oop_w1(&ctx->f4, in_a, out_a + r * out_ld, ws4, r, P, q_min, q_cnt, f4_nt);
                }
                for (int64_t r = 0; r <= r_max; r++) {
                    if ((r_mask >> (unsigned)r) & 1u)
                        vn_fft_4step_exec_oop_w1(&ctx->f4, in_b, out_b + r * out_ld, ws4, r, P, q_min, q_cnt, f4_nt);
                }
            } else if (ctx->use_w1_lut) {
                for (int64_t r = 0; r <= r_max; r++) {
                    if (r > 0) fstat_w1_mul_lut((float *)in_a, w1_lut, len);
                    if ((r_mask >> (unsigned)r) & 1u) fftwf_execute_dft(ctx->plan, in_a, out_a + r * out_ld);
                }
                for (int64_t r = 0; r <= r_max; r++) {
                    if (r > 0) fstat_w1_mul_lut((float *)in_b, w1_lut, len);
                    if ((r_mask >> (unsigned)r) & 1u) fftwf_execute_dft(ctx->plan, in_b, out_b + r * out_ld);
                }
            } else {
                for (int64_t r = 0; r <= r_max; r++) {
                    if (r > 0) mul_single_inplace_w1_reg((float *)in_a, len, Nf);
                    if ((r_mask >> (unsigned)r) & 1u) fftwf_execute_dft(ctx->plan, in_a, out_a + r * out_ld);
                }
                for (int64_t r = 0; r <= r_max; r++) {
                    if (r > 0) mul_single_inplace_w1_reg((float *)in_b, len, Nf);
                    if ((r_mask >> (unsigned)r) & 1u) fftwf_execute_dft(ctx->plan, in_b, out_b + r * out_ld);
                }
            }
        }

        if (!ctx->use_r4_fused && !ctx->use_f4_fused) {
            extract_complex_row_contig_range((const float *)out_a, (const float *)out_b, fft_len, out_ld, P,
                                             k_start, row_len, act_lo, act_hi, bin_mask, g->df_out, u0, u_fft,
                                             spec->phase64, want_nt, row_base);
        }
    } else if (ctx->can_w1_step) {
        if (ctx->r4.enabled) {
            demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, fft_len, Nf, u0, bs->dt,
                                      fdc, fddc, u_fft, spec->phase64, (float *)out_a, (float *)out_b);
            if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) *total_demod += (uint64_t)len;
            vn_fft_r4_split((const float *)out_a, len, ctx->r4.Q, ctx->r4.Q_ld, (float *)in_a);
            vn_fft_r4_split((const float *)out_b, len, ctx->r4.Q, ctx->r4.Q_ld, (float *)in_b);
        } else {
            demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, fft_len, Nf, u0, bs->dt,
                                      fdc, fddc, u_fft, spec->phase64, (float *)in_a, (float *)in_b);
            if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) *total_demod += (uint64_t)len;
        }
        int64_t r0 = k_start % P;
        if (r0 < 0) r0 += P;
        const int f4_nt = (fft_len >= 1048576);
        for (int64_t r = 0; r <= r_max; r++) {
            int64_t i0 = (r >= r0) ? (r - r0) : (r - r0 + P);
            int64_t n_r = (row_len - 1 - i0) / P + 1;
            int64_t k_first = k_start + i0;
            int64_t q_start = (k_first - r) / P;
            if (ctx->r4.enabled) {
                if (r > 0) {
                    vn_fft_r4_step_exec_sub(&ctx->r4, in_a, r4_sub_out, out_a, len, Nf);
                    vn_fft_r4_step_exec_sub(&ctx->r4, in_b, r4_sub_out, out_b, len, Nf);
                } else {
                    vn_fft_r4_exec_sub(&ctx->r4, in_a, r4_sub_out, out_a);
                    vn_fft_r4_exec_sub(&ctx->r4, in_b, r4_sub_out, out_b);
                }
            } else if (ctx->f4.enabled) {
                if (!((r_mask >> (unsigned)r) & 1u)) continue;
                vn_fft_4step_exec_oop_w1(&ctx->f4, in_a, out_a, ws4, r, P, q_start, n_r, f4_nt);
                vn_fft_4step_exec_oop_w1(&ctx->f4, in_b, out_b, ws4, r, P, q_start, n_r, f4_nt);
            } else {
                if (r > 0) mul_ab_inplace_w1_reg((float *)in_a, (float *)in_b, len, Nf);
                if (!((r_mask >> (unsigned)r) & 1u)) continue;
                fftwf_execute_dft(ctx->plan, in_a, out_a);
                fftwf_execute_dft(ctx->plan, in_b, out_b);
            }
            if ((r_mask >> (unsigned)r) & 1u) {
                extract_complex_row_strided((const float *)out_a, (const float *)out_b, fft_len,
                                            q_start, k_first, P, n_r, g->df_out, u0, u_fft,
                                            spec->phase64, row_base + 4 * i0);
            }
        }
    } else if (!ctx->use_pruned && len <= Nf) {
        if (ctx->r4.enabled) {
            demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, Nf, Nf, u0, bs->dt,
                                      fdc, fddc, u_fft, spec->phase64, (float *)out_a, (float *)out_b);
            if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) *total_demod += (uint64_t)len;
            vn_fft_r4_split((const float *)out_a, len, ctx->r4.Q, ctx->r4.Q_ld, (float *)in_a);
            vn_fft_r4_split((const float *)out_b, len, ctx->r4.Q, ctx->r4.Q_ld, (float *)in_b);
            vn_fft_r4_exec_sub(&ctx->r4, in_a, r4_sub_out, out_a);
            vn_fft_r4_exec_sub(&ctx->r4, in_b, r4_sub_out, out_b);
        } else {
            demod_interleaved_ab_fast(xa_r, xa_i, xb_r, xb_i, len, Nf, Nf, u0, bs->dt,
                                      fdc, fddc, u_fft, spec->phase64, (float *)in_a, (float *)in_b);
            if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) *total_demod += (uint64_t)len;
            if (ctx->f4.enabled) vn_fft_4step_exec(&ctx->f4, in_a, ws4);
            else fftwf_execute_dft(ctx->plan, in_a, out_a);
            if (ctx->f4.enabled) vn_fft_4step_exec(&ctx->f4, in_b, ws4);
            else fftwf_execute_dft(ctx->plan, in_b, out_b);
        }
        extract_complex_row_strided((const float *)out_a, (const float *)out_b, Nf,
                                    k_start, k_start, 1, row_len, g->df_out, u0, u_fft,
                                    spec->phase64, row_base);
    } else {
        const float *ya_r, *ya_i, *yb_r, *yb_i;
        if (fdc == 0.0 && fddc == 0.0 && u_fft == 0.0) {
            ya_r = xa_r; ya_i = xa_i; yb_r = xb_r; yb_i = xb_i;
        } else {
            demod_split_ab_fast(xa_r, xa_i, xb_r, xb_i, len, Nf, u0, bs->dt, fdc, fddc, u_fft,
                                spec->phase64, ya_buf_r, ya_buf_i, yb_buf_r, yb_buf_i);
            ya_r = ya_buf_r; ya_i = ya_buf_i; yb_r = yb_buf_r; yb_i = yb_buf_i;
            *total_demod += (uint64_t)len;
        }
        if (ctx->use_pruned) {
            int64_t r0 = k_start % P;
            if (r0 < 0) r0 += P;
            for (int64_t r = 0; r <= r_max; r++) {
                if (!((r_mask >> (unsigned)r) & 1u)) continue;
                int64_t i0 = (r >= r0) ? (r - r0) : (r - r0 + P);
                if (i0 >= row_len) continue;
                int64_t n_r = (row_len - 1 - i0) / P + 1;
                int64_t k_first = k_start + i0;
                int64_t q_start = (k_first - r) / P;
                pack_twiddle_1(ya_r, ya_i, len, fft_len, Nf, r, spec->phase64, (float *)in_a);
                if (ctx->f4.enabled) vn_fft_4step_exec(&ctx->f4, in_a, ws4);
                else fftwf_execute_dft(ctx->plan, in_a, out_a);
                pack_twiddle_1(yb_r, yb_i, len, fft_len, Nf, r, spec->phase64, (float *)in_b);
                if (ctx->f4.enabled) vn_fft_4step_exec(&ctx->f4, in_b, ws4);
                else fftwf_execute_dft(ctx->plan, in_b, out_b);
                extract_complex_row_strided((const float *)out_a, (const float *)out_b, fft_len,
                                            q_start, k_first, P, n_r, g->df_out, u0, u_fft,
                                            spec->phase64, row_base + 4 * i0);
            }
        } else {
            pack_twiddle_1(ya_r, ya_i, len, Nf, Nf, 0, spec->phase64, (float *)in_a);
            if (ctx->f4.enabled) vn_fft_4step_exec(&ctx->f4, in_a, ws4);
            else fftwf_execute_dft(ctx->plan, in_a, out_a);
            pack_twiddle_1(yb_r, yb_i, len, Nf, Nf, 0, spec->phase64, (float *)in_b);
            if (ctx->f4.enabled) vn_fft_4step_exec(&ctx->f4, in_b, ws4);
            else fftwf_execute_dft(ctx->plan, in_b, out_b);
            extract_complex_row_strided((const float *)out_a, (const float *)out_b, Nf,
                                        k_start, k_start, 1, row_len, g->df_out, u0, u_fft,
                                        spec->phase64, row_base);
        }
    }

    *total_ffts += 2;
    if (act_lo == 0 && act_hi >= row_len && g->stride > row_len) {
        memset(row_base + (size_t)row_len * 4u, 0, sizeof(float) * (size_t)(g->stride - row_len) * 4u);
    }
}

static void fstat_init_w1_lut(float *w1_lut, size_t w1_lut_len, int use_r4_lut, int64_t Nf) {
    const double slope = use_r4_lut ? (-4.0 / (double)Nf) : (-1.0 / (double)Nf);
    double d1_cyc = slope - floor(slope);
    double d1r = cos(VN_TWO_PI * d1_cyc), d1i = sin(VN_TWO_PI * d1_cyc);
    double cr = 1.0, ci = 0.0;
    for (size_t j = 0; j < w1_lut_len; j++) {
        if ((j & 255u) == 0) {
            double ct = slope * (double)j; ct -= floor(ct);
            cr = cos(VN_TWO_PI * ct); ci = sin(VN_TWO_PI * ct);
        }
        w1_lut[2 * j + 0] = (float)cr;
        w1_lut[2 * j + 1] = (float)ci;
        double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
    }
}

vn_status vn_spec_fstat_stream_init(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                                    const vn_rng_stream *rng, vn_arena *meta_arena, vn_segspectra *sp_meta,
                                    int32_t max_blk_segs, vn_fstat_stream_ctx **ctx_out,
                                    float **blk_data_out, size_t *blk_bytes_out) {
    if (!spec || !bs || !tile || !meta_arena || !sp_meta || !ctx_out || !blk_data_out || max_blk_segs < 1)
        return VN_EINVAL;
    *ctx_out = NULL;
    *blk_data_out = NULL;
    if (blk_bytes_out) *blk_bytes_out = 0;
    if (spec->kind != VN_SPEC_FSTAT_SEG || spec->emit != VN_EMIT_COMPLEX ||
        spec->antenna != VN_ANT_PER_DETECTOR || spec->impl != 0)
        return VN_ENOTIMPL;
    const char *env = getenv("VERNIER_SPECTRA_FSTAT_IMPL");
    if (env && strcmp(env, "ref") == 0) return VN_ENOTIMPL;

    vn_fstat_stream_ctx *ctx = (vn_fstat_stream_ctx *)calloc(1, sizeof *ctx);
    if (!ctx) return VN_ENOMEM;
    ctx->spec = spec;
    ctx->bs = bs;
    ctx->meta = sp_meta;

    vn_status st = vn_spec_prepare_meta(spec, bs, tile, rng, meta_arena, sp_meta, &ctx->g);
    if (st != VN_OK) { free(ctx); return st; }

    const vn_spec_geom *g = &ctx->g;
    const int32_t n_seg = g->n_seg;
    const int32_t n_col = g->n_col;
    const int64_t Nf = g->Nf;
    const int64_t P = (int64_t)g->out_P;
    const int64_t row_len = (int64_t)g->n_bins + 2 * (int64_t)g->pad_bins;
    ctx->P = P;
    ctx->row_len = row_len;
    if (max_blk_segs > n_seg) max_blk_segs = n_seg;
    ctx->max_blk_segs = max_blk_segs;

    ctx->use_pruned = (P >= 2 && (Nf % P) == 0 && (Nf / P) >= 16 && vn_fft_class(Nf / P) >= 0);
    ctx->fft_len = ctx->use_pruned ? (Nf / P) : Nf;
    const int64_t fft_len = ctx->fft_len;

    int64_t max_len = 1;
    for (int32_t s = 0; s < n_seg; s++) {
        double A = 0.0, B = 0.0, C = 0.0;
        int64_t a = g->j0[s], b = g->j1[s];
        int64_t len = b - a;
        if (len > max_len) max_len = len;
        vn_segment_abc(bs, a, b, &A, &B, &C);
        sp_meta->abc[s * 3 + 0] = A;
        sp_meta->abc[s * 3 + 1] = B;
        sp_meta->abc[s * 3 + 2] = C;
        sp_meta->seg_active[s] = (uint8_t)(len > 0 && (A > 0.0 || B > 0.0));
    }
    ctx->max_len = max_len;

    const int r4_fused_shape = (ctx->use_pruned && row_len <= P * fft_len && (P == 2 || P == 4));
    const int prefer_r4 = ((r4_fused_shape || (ctx->use_pruned && fft_len >= 65536)) && max_len <= fft_len &&
                           fft_len >= 16384 && fft_len < 196608 && (fft_len & 255) == 0 &&
                           vn_fft_class(fft_len / 4) >= 0 && !getenv("VERNIER_FFT_4STEP_MIN"));
    st = prefer_r4 ? vn_fft_4step_init_min(fft_len, FFTW_FORWARD, 196608, &ctx->f4)
                   : vn_fft_4step_init(fft_len, FFTW_FORWARD, &ctx->f4);
    if (st != VN_OK) { vn_spec_fstat_stream_free(ctx); return st; }

    if (!ctx->f4.enabled &&
#if !VN_USE_AVX2
        !spec->phase64 &&
#endif
        max_len <= fft_len &&
        (!ctx->use_pruned || (P <= 16 && row_len >= P))) {
        const int64_t r4_min = r4_fused_shape ? 16384 : 32768;
        st = vn_fft_r4_init_min(fft_len, FFTW_FORWARD, r4_min, &ctx->r4);
        if (st != VN_OK) { vn_spec_fstat_stream_free(ctx); return st; }
    }

    int max_thr = 1;
#ifdef _OPENMP
    max_thr = omp_get_max_threads();
    if (max_thr < 1) max_thr = 1;
#endif
    ctx->max_thr = max_thr;
    const int64_t total_tasks = (int64_t)n_seg * (int64_t)n_col;
    const int n_thr = (total_tasks < (int64_t)max_thr) ? ((total_tasks > 0) ? (int)total_tasks : 1) : max_thr;

    ctx->can_w1_step = (ctx->use_pruned && (ctx->f4.enabled || ctx->r4.enabled || fft_len <= 65536) &&
#if !VN_USE_AVX2
                        !spec->phase64 &&
#endif
                        P <= 16 && row_len >= P && max_len <= fft_len);
    ctx->out_ld = fft_len + 40;
    ctx->r4_sub_n = ctx->r4.enabled ? (size_t)(4 * ctx->r4.Q_ld) : 0u;
    const size_t contig_est_bytes =
        2u * sizeof(fftwf_complex) * ((ctx->r4.enabled ? ctx->r4_sub_n : (size_t)fft_len) + (size_t)(P * ctx->out_ld)) +
        (ctx->r4.enabled ? sizeof(fftwf_complex) * ctx->r4_sub_n : vn_fft_4step_ws_bytes(&ctx->f4)) +
        4u * sizeof(float) * (size_t)max_len;
    ctx->can_contig_extract = (ctx->can_w1_step &&
                               ((ctx->f4.enabled || ctx->r4.enabled)
                                    ? ((size_t)n_thr * contig_est_bytes <= (512u << 20))
                                    : ((P * fft_len) <= 262144)));
#if VN_USE_AVX2
    ctx->use_r4_fused = (ctx->can_contig_extract && ctx->r4.enabled && r4_fused_shape);
    ctx->use_f4_fused = (ctx->can_contig_extract && ctx->f4.enabled && ctx->f4.C <= 4096 && r4_fused_shape);
#else
    ctx->use_r4_fused = 0;
    ctx->use_f4_fused = 0;
#endif
    ctx->use_inplace = (!ctx->can_w1_step && !ctx->f4.enabled && !ctx->r4.enabled && fft_len >= 131072);
    ctx->share_in_out = (ctx->use_inplace || (ctx->f4.enabled && !ctx->can_w1_step));
    ctx->use_w1_lut = (ctx->can_contig_extract && !ctx->r4.enabled && !ctx->f4.enabled && max_len <= 8192 && P >= 8);
    ctx->use_r4_lut = (ctx->use_r4_fused && P >= 2);

    if (!ctx->f4.enabled && !ctx->r4.enabled) {
        if (ctx->can_w1_step) st = vn_fft_plan_get_preserve(fft_len, FFTW_FORWARD, &ctx->plan);
        else if (ctx->use_inplace) st = vn_fft_plan_get_inplace(fft_len, FFTW_FORWARD, &ctx->plan);
        else st = vn_fft_plan_get(fft_len, FFTW_FORWARD, &ctx->plan);
        if (st != VN_OK) { vn_spec_fstat_stream_free(ctx); return st; }
    }

    int any_demod = 0;
    for (int32_t c = 0; c < n_col; c++) {
        if (sp_meta->col_fd[c] != 0.0 || sp_meta->col_fdd[c] != 0.0) { any_demod = 1; break; }
    }
    if (!any_demod) {
        for (int32_t s = 0; s < n_seg; s++) {
            if (g->u_fft[s] != 0.0) { any_demod = 1; break; }
        }
    }
    ctx->need_xa_buf = !(bs->n_det == 1 && bs->n_chan == 2 && !bs->valid);
    ctx->need_ya_buf = (any_demod && !ctx->can_contig_extract && !ctx->can_w1_step && !(!ctx->use_pruned && max_len <= Nf));
    ctx->f4_work_ld = ctx->f4.enabled ? (size_t)(ctx->f4.R * ctx->f4.C_pad) : 0u;
    size_t f4_strip_p1 = ctx->f4.enabled ? (size_t)(64 * (ctx->f4.R_pad > ctx->f4.C_pad ? ctx->f4.R_pad : ctx->f4.C_pad)) : 0u;
    size_t f4_strip_p2 = ctx->f4.enabled ? (size_t)((2 * P * 8) * ctx->f4.C_pad) : 0u;
    ctx->f4_strip_n = ctx->use_f4_fused ? (f4_strip_p1 > f4_strip_p2 ? f4_strip_p1 : f4_strip_p2) : 0u;
    ctx->in_n = ctx->r4.enabled ? ctx->r4_sub_n : (size_t)fft_len;
    ctx->out_n = ctx->use_r4_fused ? (size_t)P * ctx->r4_sub_n
                 : ctx->use_f4_fused ? (size_t)P * ctx->f4_work_ld
                 : ctx->can_contig_extract ? (size_t)(P * ctx->out_ld)
                                           : (size_t)fft_len;
    size_t b_in = ((sizeof(fftwf_complex) * ctx->in_n + 63u) & ~63u);
    size_t b_out = ctx->share_in_out ? 0u : ((sizeof(fftwf_complex) * ctx->out_n + 63u) & ~63u);
    size_t b_r4sub = (ctx->r4.enabled && !ctx->use_r4_fused) ? ((sizeof(fftwf_complex) * ctx->r4_sub_n + 63u) & ~63u) : 0u;
    size_t b_f4ws = ctx->use_f4_fused ? ((sizeof(fftwf_complex) * ctx->f4_strip_n + 63u) & ~63u)
                                      : vn_fft_4step_ws_bytes(&ctx->f4);
    ctx->w1_lut_len = ctx->use_r4_lut ? (size_t)ctx->r4.Q : (ctx->use_w1_lut ? (size_t)max_len : 0u);
    size_t b_w1lut = (ctx->w1_lut_len > 0) ? ((sizeof(float) * 2u * ctx->w1_lut_len + 63u) & ~63u) : 0u;
    size_t b_f = ((sizeof(float) * (size_t)max_len + 63u) & ~63u);
    ctx->slab_bytes = 2u * b_in + 2u * b_out + b_r4sub + b_f4ws + b_w1lut +
                      (ctx->need_xa_buf ? 4u * b_f : 0u) + (ctx->need_ya_buf ? 4u * b_f : 0u) + 16384u;

    /* Allocate persistent single-thread scratch slab once for the tile. */
    if (ctx->max_thr == 1) {
        void *sl = NULL;
        if (posix_memalign(&sl, 64, ctx->slab_bytes) != 0 || !sl) {
            vn_spec_fstat_stream_free(ctx);
            return VN_ENOMEM;
        }
        ctx->st_slab = (uint8_t *)sl;
        vn_spec_scratch sc = { ctx->st_slab, ctx->slab_bytes, 0, 0 };
        ctx->st_in_a = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * ctx->in_n);
        ctx->st_in_b = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * ctx->in_n);
        ctx->st_out_a = ctx->share_in_out ? ctx->st_in_a : (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * ctx->out_n);
        ctx->st_out_b = ctx->share_in_out ? ctx->st_in_b : (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * ctx->out_n);
        int st_ok = (ctx->st_in_a && ctx->st_in_b && ctx->st_out_a && ctx->st_out_b);
        if (ctx->r4.enabled && !ctx->use_r4_fused) {
            ctx->st_r4_sub_out = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * ctx->r4_sub_n);
            if (!ctx->st_r4_sub_out) st_ok = 0;
        }
        if (ctx->use_f4_fused) {
            ctx->st_f4_strip = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * ctx->f4_strip_n);
            if (!ctx->st_f4_strip) st_ok = 0;
        } else if (ctx->f4.enabled) {
            if (!vn_fft_4step_ws_bind(&ctx->f4, &sc, &ctx->st_ws4)) st_ok = 0;
        }
        if (ctx->w1_lut_len > 0) {
            ctx->st_w1_lut = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * 2u * ctx->w1_lut_len);
            if (!ctx->st_w1_lut) st_ok = 0;
            else fstat_init_w1_lut(ctx->st_w1_lut, ctx->w1_lut_len, ctx->use_r4_lut, Nf);
        }
        if (ctx->need_xa_buf) {
            ctx->st_xa_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
            ctx->st_xa_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
            ctx->st_xb_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
            ctx->st_xb_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
            if (!ctx->st_xa_r || !ctx->st_xa_i || !ctx->st_xb_r || !ctx->st_xb_i) st_ok = 0;
        }
        if (ctx->need_ya_buf) {
            ctx->st_ya_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
            ctx->st_ya_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
            ctx->st_yb_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
            ctx->st_yb_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
            if (!ctx->st_ya_r || !ctx->st_ya_i || !ctx->st_yb_r || !ctx->st_yb_i) st_ok = 0;
        }
        if (!st_ok) {
            vn_spec_fstat_stream_free(ctx);
            return VN_ENOMEM;
        }
    }

    size_t blk_floats = (size_t)max_blk_segs * (size_t)n_col * (size_t)g->stride * 4u;
    size_t blk_bytes = blk_floats * sizeof(float);
    if (blk_bytes < 64u) blk_bytes = 64u;
    size_t blk_align = (blk_bytes >= (2u << 20)) ? (2u << 20) : 64u;
    size_t blk_alloc = (blk_align == (2u << 20)) ? ((blk_bytes + (2u << 20) - 1u) & ~((size_t)(2u << 20) - 1u)) : blk_bytes;
    void *bm = NULL;
    if (posix_memalign(&bm, blk_align, blk_alloc) != 0 || !bm) {
        vn_spec_fstat_stream_free(ctx);
        return VN_ENOMEM;
    }
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    if (blk_align == (2u << 20)) (void)madvise(bm, blk_alloc, MADV_HUGEPAGE);
#endif
    ctx->blk_data = (float *)bm;
    ctx->blk_bytes = blk_alloc;

    *ctx_out = ctx;
    *blk_data_out = ctx->blk_data;
    if (blk_bytes_out) *blk_bytes_out = ctx->blk_bytes;
    return VN_OK;
}

vn_status vn_spec_fstat_stream_fill(vn_fstat_stream_ctx *ctx, int32_t s_lo, int32_t s_hi,
                                    const uint8_t *col_mask, const int64_t *slot_lo, const int64_t *slot_hi,
                                    const uint64_t *bin_mask_all, int64_t bin_mask_words,
                                    float *blk_data, vn_counters *cnt) {
    if (!ctx || !blk_data || s_lo < 0 || s_hi < s_lo || s_hi > ctx->g.n_seg || (s_hi - s_lo) > ctx->max_blk_segs)
        return VN_EINVAL;
    const int32_t n_blk = s_hi - s_lo;
    if (n_blk == 0) return VN_OK;
    const int32_t n_col = ctx->g.n_col;
    const int64_t row_len = ctx->row_len;
    const int64_t total_tasks = (int64_t)n_blk * (int64_t)n_col;

    const unsigned int csr = vn_prec_save();
    VN_CG_ON;

    uint64_t total_ffts = 0;
    uint64_t total_demod = 0;
    int oom = 0;

    if (ctx->max_thr == 1 && ctx->st_slab) {
        int32_t cached_s = -1;
        const float *xa_r = NULL, *xa_i = NULL, *xb_r = NULL, *xb_i = NULL;
        for (int32_t ds = 0; ds < n_blk; ds++) {
            int32_t s = s_lo + ds;
            int64_t alo = slot_lo ? slot_lo[ds] : 0;
            int64_t ahi = slot_hi ? slot_hi[ds] : row_len;
            if (alo < 0) alo = 0;
            if (ahi > row_len) ahi = row_len;
            if (slot_lo && alo >= ahi) continue;
            const uint64_t *bm = (bin_mask_all && bin_mask_words > 0)
                                     ? (bin_mask_all + (size_t)ds * (size_t)bin_mask_words) : NULL;
            for (int32_t c = 0; c < n_col; c++) {
                if (col_mask && !col_mask[c]) continue;
                fstat_stream_eval_task(ctx, s, c, s_lo, alo, ahi, bm,
                                       ctx->st_in_a, ctx->st_in_b, ctx->st_out_a, ctx->st_out_b,
                                       ctx->st_r4_sub_out, ctx->st_f4_strip, &ctx->st_ws4, ctx->st_w1_lut,
                                       ctx->st_xa_r, ctx->st_xa_i, ctx->st_xb_r, ctx->st_xb_i,
                                       ctx->st_ya_r, ctx->st_ya_i, ctx->st_yb_r, ctx->st_yb_i,
                                       &cached_s, &xa_r, &xa_i, &xb_r, &xb_i,
                                       blk_data, &total_ffts, &total_demod);
            }
        }
    } else {
        int n_thr = (total_tasks < (int64_t)ctx->max_thr) ? ((total_tasks > 0) ? (int)total_tasks : 1) : ctx->max_thr;
        #pragma omp parallel if(n_thr > 1) num_threads(n_thr) reduction(+:total_ffts, total_demod) reduction(|:oom)
        {
            vn_prec_thread_init();
            vn_spec_scratch sc = {0};
            fftwf_complex *in_a = NULL, *in_b = NULL, *out_a = NULL, *out_b = NULL, *r4_sub_out = NULL, *f4_strip = NULL;
            vn_fft_4step_ws ws4 = {0};
            float *w1_lut = NULL;
            float *xa_buf_r = NULL, *xa_buf_i = NULL, *xb_buf_r = NULL, *xb_buf_i = NULL;
            float *ya_buf_r = NULL, *ya_buf_i = NULL, *yb_buf_r = NULL, *yb_buf_i = NULL;
            if (!vn_spec_scratch_begin(&sc, ctx->slab_bytes)) {
                oom = 1;
            } else {
                in_a = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * ctx->in_n);
                in_b = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * ctx->in_n);
                out_a = ctx->share_in_out ? in_a : (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * ctx->out_n);
                out_b = ctx->share_in_out ? in_b : (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * ctx->out_n);
                if (ctx->r4.enabled && !ctx->use_r4_fused)
                    r4_sub_out = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * ctx->r4_sub_n);
                if (ctx->use_f4_fused)
                    f4_strip = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * ctx->f4_strip_n);
                else if (ctx->f4.enabled && !vn_fft_4step_ws_bind(&ctx->f4, &sc, &ws4))
                    oom = 1;
                if (ctx->w1_lut_len > 0) {
                    w1_lut = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * 2u * ctx->w1_lut_len);
                    if (w1_lut) fstat_init_w1_lut(w1_lut, ctx->w1_lut_len, ctx->use_r4_lut, ctx->g.Nf);
                }
                if (ctx->need_xa_buf) {
                    xa_buf_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)ctx->max_len);
                    xa_buf_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)ctx->max_len);
                    xb_buf_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)ctx->max_len);
                    xb_buf_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)ctx->max_len);
                }
                if (ctx->need_ya_buf) {
                    ya_buf_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)ctx->max_len);
                    ya_buf_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)ctx->max_len);
                    yb_buf_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)ctx->max_len);
                    yb_buf_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)ctx->max_len);
                }
                if (!in_a || !in_b || !out_a || !out_b) oom = 1;
            }
            int32_t cached_s = -1;
            const float *xa_r = NULL, *xa_i = NULL, *xb_r = NULL, *xb_i = NULL;
            #pragma omp for schedule(dynamic, 1)
            for (int64_t task = 0; task < total_tasks; task++) {
                if (oom) continue;
                int32_t ds = (int32_t)(task / n_col);
                int32_t c = (int32_t)(task % n_col);
                if (col_mask && !col_mask[c]) continue;
                int64_t alo = slot_lo ? slot_lo[ds] : 0;
                int64_t ahi = slot_hi ? slot_hi[ds] : row_len;
                if (alo < 0) alo = 0;
                if (ahi > row_len) ahi = row_len;
                if (slot_lo && alo >= ahi) continue;
                const uint64_t *bm = (bin_mask_all && bin_mask_words > 0)
                                         ? (bin_mask_all + (size_t)ds * (size_t)bin_mask_words) : NULL;
                fstat_stream_eval_task(ctx, s_lo + ds, c, s_lo, alo, ahi, bm,
                                       in_a, in_b, out_a, out_b, r4_sub_out, f4_strip, &ws4, w1_lut,
                                       xa_buf_r, xa_buf_i, xb_buf_r, xb_buf_i,
                                       ya_buf_r, ya_buf_i, yb_buf_r, yb_buf_i,
                                       &cached_s, &xa_r, &xa_i, &xb_r, &xb_i,
                                       blk_data, &total_ffts, &total_demod);
            }
            vn_spec_scratch_end(&sc);
        }
    }

    VN_CG_OFF;
    vn_prec_restore(csr);
    if (oom) return VN_ENOMEM;
    if (total_ffts > 0) {
        vn_status st = vn_count_fft(cnt, ctx->g.Nf, total_ffts);
        if (st != VN_OK) return st;
    }
    vn_count(cnt, VN_U_DEMOD_SAMPLE, total_demod);
    return VN_OK;
}

void vn_spec_fstat_stream_free(vn_fstat_stream_ctx *ctx) {
    if (!ctx) return;
    free(ctx->blk_data);
    free(ctx->st_slab);
    vn_spec_geom_free(&ctx->g);
    free(ctx);
}

#else

vn_status vn_spec_fstat_stream_init(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                                    const vn_rng_stream *rng, vn_arena *meta_arena, vn_segspectra *sp_meta,
                                    int32_t max_blk_segs, vn_fstat_stream_ctx **ctx_out,
                                    float **blk_data_out, size_t *blk_bytes_out) {
    (void)spec; (void)bs; (void)tile; (void)rng; (void)meta_arena; (void)sp_meta;
    (void)max_blk_segs; (void)ctx_out; (void)blk_data_out; (void)blk_bytes_out;
    return VN_ENOTIMPL;
}
vn_status vn_spec_fstat_stream_fill(vn_fstat_stream_ctx *ctx, int32_t s_lo, int32_t s_hi,
                                    const uint8_t *col_mask, const int64_t *slot_lo, const int64_t *slot_hi,
                                    const uint64_t *bin_mask_all, int64_t bin_mask_words,
                                    float *blk_data, vn_counters *cnt) {
    (void)ctx; (void)s_lo; (void)s_hi; (void)col_mask; (void)slot_lo; (void)slot_hi;
    (void)bin_mask_all; (void)bin_mask_words; (void)blk_data; (void)cnt;
    return VN_ENOTIMPL;
}
void vn_spec_fstat_stream_free(vn_fstat_stream_ctx *ctx) { (void)ctx; }

#endif /* VN_HAVE_FFTW */
