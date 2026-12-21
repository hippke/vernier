/* SPDX-License-Identifier: GPL-3.0-or-later */
/* COH_SEGCOMB combiner: coherent combination of G fine complex segments into N blocks.
 * Variants:
 *   - rec    : cubic midpoint phase recurrence (fp64 state, re-anchored per block, prec.h R6)
 *   - sincos : 4-lane AVX2 double octant polynomial sincos + scalar twin
 *   - d4     : N2 D4 / C2-SC 4-tap matched Dirichlet extraction from P=1 spectra (exact unit noise gain)
 *   - xfft   : cross-segment FFT on the global block partition (R10 Lemma H6, FFTW3f / DFT fallback) */
#include "combine_internal.h"

#ifdef VN_HAVE_FFTW
#include <fftw3.h>
#include "../core/vn_fftw_wisdom.h"
#endif

/* ---------- Scalar octant polynomial sincos on cycles x in [-0.5, 0.5] (matches AVX2 twin to < 2e-16) ---------- */
static inline void scalar_sincos_cycles(double cyc, double *sin_out, double *cos_out) {
    double qd = floor(cyc * 4.0 + 0.5);
    double r = (cyc - qd * 0.25) * (2.0 * M_PI);
    double r2 = r * r;
    double sp = -7.6471637318198165e-13;
    sp = sp * r2 +  1.6059043836821614e-10;
    sp = sp * r2 + -2.5052108385441719e-8;
    sp = sp * r2 +  2.7557319223985891e-6;
    sp = sp * r2 + -1.9841269841269841e-4;
    sp = sp * r2 +  8.3333333333333333e-3;
    sp = sp * r2 + -1.6666666666666667e-1;
    double sr = r + (r * r2) * sp;

    double cp = -1.1470745597729725e-11;
    cp = cp * r2 +  2.0876756987868099e-9;
    cp = cp * r2 + -2.7557319223985891e-7;
    cp = cp * r2 +  2.4801587301587302e-5;
    cp = cp * r2 + -1.3888888888888889e-3;
    cp = cp * r2 +  4.1666666666666667e-2;
    cp = cp * r2 + -5.0000000000000000e-1;
    double cr = 1.0 + r2 * cp;

    int32_t q = (int32_t)qd;
    double s_sw = (q & 1) ? cr : sr;
    double c_sw = (q & 1) ? sr : cr;
    if (q & 2) s_sw = -s_sw;
    if ((q + 1) & 2) c_sw = -c_sw;
    *sin_out = s_sw;
    *cos_out = c_sw;
}

#if VN_COMB_AVX2
static inline __m256d cmulr_pd(__m256d ar, __m256d ai, __m256d br, __m256d bi) {
    return _mm256_fmsub_pd(ar, br, _mm256_mul_pd(ai, bi));
}
static inline __m256d cmuli_pd(__m256d ar, __m256d ai, __m256d br, __m256d bi) {
    return _mm256_fmadd_pd(ar, bi, _mm256_mul_pd(ai, br));
}

/* 4-lane double octant sincos on reduced cycles x in [-0.5, 0.5] (< 2e-16 error). */
static inline void avx2_sincos_cycles(__m256d cyc, __m256d *sin_out, __m256d *cos_out) {
    const __m256d c4 = _mm256_set1_pd(4.0);
    const __m256d c_qtr = _mm256_set1_pd(0.25);
    const __m256d c_2pi = _mm256_set1_pd(6.283185307179586476925286766559);
    __m256d q = _mm256_round_pd(_mm256_mul_pd(cyc, c4), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m256d r = _mm256_mul_pd(_mm256_fnmadd_pd(q, c_qtr, cyc), c_2pi);
    __m256d r2 = _mm256_mul_pd(r, r);
    __m256d sp = _mm256_set1_pd(-7.6471637318198165e-13);
    sp = _mm256_fmadd_pd(sp, r2, _mm256_set1_pd( 1.6059043836821614e-10));
    sp = _mm256_fmadd_pd(sp, r2, _mm256_set1_pd(-2.5052108385441719e-8));
    sp = _mm256_fmadd_pd(sp, r2, _mm256_set1_pd( 2.7557319223985891e-6));
    sp = _mm256_fmadd_pd(sp, r2, _mm256_set1_pd(-1.9841269841269841e-4));
    sp = _mm256_fmadd_pd(sp, r2, _mm256_set1_pd( 8.3333333333333333e-3));
    sp = _mm256_fmadd_pd(sp, r2, _mm256_set1_pd(-1.6666666666666667e-1));
    __m256d sr = _mm256_fmadd_pd(_mm256_mul_pd(r, r2), sp, r);

    __m256d cp = _mm256_set1_pd(-1.1470745597729725e-11);
    cp = _mm256_fmadd_pd(cp, r2, _mm256_set1_pd( 2.0876756987868099e-9));
    cp = _mm256_fmadd_pd(cp, r2, _mm256_set1_pd(-2.7557319223985891e-7));
    cp = _mm256_fmadd_pd(cp, r2, _mm256_set1_pd( 2.4801587301587302e-5));
    cp = _mm256_fmadd_pd(cp, r2, _mm256_set1_pd(-1.3888888888888889e-3));
    cp = _mm256_fmadd_pd(cp, r2, _mm256_set1_pd( 4.1666666666666667e-2));
    cp = _mm256_fmadd_pd(cp, r2, _mm256_set1_pd(-5.0000000000000000e-1));
    __m256d cr = _mm256_fmadd_pd(r2, cp, _mm256_set1_pd(1.0));

    __m128i qi32 = _mm256_cvtpd_epi32(q);
    __m256i qi = _mm256_cvtepi32_epi64(qi32);
    __m256d swap_mask = _mm256_castsi256_pd(_mm256_slli_epi64(qi, 63));
    __m256d s_sw = _mm256_blendv_pd(sr, cr, swap_mask);
    __m256d c_sw = _mm256_blendv_pd(cr, sr, swap_mask);
    __m256i s_neg = _mm256_slli_epi64(_mm256_and_si256(qi, _mm256_set1_epi64x(2)), 62);
    __m256i c_neg =
        _mm256_slli_epi64(_mm256_and_si256(_mm256_add_epi64(qi, _mm256_set1_epi64x(1)), _mm256_set1_epi64x(2)), 62);
    *sin_out = _mm256_xor_pd(s_sw, _mm256_castsi256_pd(s_neg));
    *cos_out = _mm256_xor_pd(c_sw, _mm256_castsi256_pd(c_neg));
}

/* 8-lane fp32 complex multiply helpers (explicit FMA, prec.h R8). */
static inline __m256 cmulr_ps(__m256 ar, __m256 ai, __m256 br, __m256 bi) {
    return _mm256_fmsub_ps(ar, br, _mm256_mul_ps(ai, bi));
}
static inline __m256 cmuli_ps(__m256 ar, __m256 ai, __m256 br, __m256 bi) {
    return _mm256_fmadd_ps(ar, bi, _mm256_mul_ps(ai, br));
}

/* Reduce two 4-lane fp64 cycle vectors modulo 1 into [-0.5, 0.5], negate, and pack into 8-lane fp32.
 * Span-referenced phase reduction happens strictly in fp64 (prec.h R1/R2/R6). */
static inline __m256 reduce_neg_pd2_to_ps(__m256d a, __m256d b) {
    a = _mm256_sub_pd(_mm256_round_pd(a, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC), a);
    b = _mm256_sub_pd(_mm256_round_pd(b, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC), b);
    return _mm256_insertf128_ps(_mm256_castps128_ps256(_mm256_cvtpd_ps(a)), _mm256_cvtpd_ps(b), 1);
}

/* 8-lane fp32 octant polynomial sincos on reduced cycles x in [-0.5, 0.5] (< 2 ULP error). */
static inline void avx2_sincos_cycles_ps(__m256 cyc, __m256 *sin_out, __m256 *cos_out) {
    const __m256 c4 = _mm256_set1_ps(4.0f);
    const __m256 c_qtr = _mm256_set1_ps(0.25f);
    const __m256 c_2pi = _mm256_set1_ps(6.283185307179586476925286766559f);
    __m256 q = _mm256_round_ps(_mm256_mul_ps(cyc, c4), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m256 r = _mm256_mul_ps(_mm256_fnmadd_ps(q, c_qtr, cyc), c_2pi);
    __m256 r2 = _mm256_mul_ps(r, r);

    __m256 sp = _mm256_set1_ps(2.7557319223985891e-6f);
    sp = _mm256_fmadd_ps(sp, r2, _mm256_set1_ps(-1.9841269841269841e-4f));
    sp = _mm256_fmadd_ps(sp, r2, _mm256_set1_ps( 8.3333333333333333e-3f));
    sp = _mm256_fmadd_ps(sp, r2, _mm256_set1_ps(-1.6666666666666667e-1f));
    __m256 sr = _mm256_fmadd_ps(_mm256_mul_ps(r, r2), sp, r);

    __m256 cp = _mm256_set1_ps(2.4801587301587302e-5f);
    cp = _mm256_fmadd_ps(cp, r2, _mm256_set1_ps(-1.3888888888888889e-3f));
    cp = _mm256_fmadd_ps(cp, r2, _mm256_set1_ps( 4.1666666666666667e-2f));
    cp = _mm256_fmadd_ps(cp, r2, _mm256_set1_ps(-5.0000000000000000e-1f));
    __m256 cr = _mm256_fmadd_ps(r2, cp, _mm256_set1_ps(1.0f));

    __m256i qi = _mm256_cvtps_epi32(q);
    __m256 swap_mask = _mm256_castsi256_ps(_mm256_slli_epi32(qi, 31));
    __m256 s_sw = _mm256_blendv_ps(sr, cr, swap_mask);
    __m256 c_sw = _mm256_blendv_ps(cr, sr, swap_mask);
    __m256i s_neg = _mm256_slli_epi32(_mm256_and_si256(qi, _mm256_set1_epi32(2)), 30);
    __m256i c_neg =
        _mm256_slli_epi32(_mm256_and_si256(_mm256_add_epi32(qi, _mm256_set1_epi32(1)), _mm256_set1_epi32(2)), 30);
    *sin_out = _mm256_xor_ps(s_sw, _mm256_castsi256_ps(s_neg));
    *cos_out = _mm256_xor_ps(c_sw, _mm256_castsi256_ps(c_neg));
}

/* Interleaved 2x8-lane fp32 octant polynomial sincos: hides serial FMA latency on dual-FMA cores (EXACT). */
static inline void avx2_sincos_cycles_ps_x2(__m256 cyc0, __m256 cyc1,
                                            __m256 *s0, __m256 *c0, __m256 *s1, __m256 *c1) {
    const __m256 c4 = _mm256_set1_ps(4.0f);
    const __m256 c_qtr = _mm256_set1_ps(0.25f);
    const __m256 c_2pi = _mm256_set1_ps(6.283185307179586476925286766559f);
    __m256 q0 = _mm256_round_ps(_mm256_mul_ps(cyc0, c4), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m256 q1 = _mm256_round_ps(_mm256_mul_ps(cyc1, c4), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m256 r0 = _mm256_mul_ps(_mm256_fnmadd_ps(q0, c_qtr, cyc0), c_2pi);
    __m256 r1 = _mm256_mul_ps(_mm256_fnmadd_ps(q1, c_qtr, cyc1), c_2pi);
    __m256 r2_0 = _mm256_mul_ps(r0, r0);
    __m256 r2_1 = _mm256_mul_ps(r1, r1);

    const __m256 ks3 = _mm256_set1_ps(2.7557319223985891e-6f);
    const __m256 ks2 = _mm256_set1_ps(-1.9841269841269841e-4f);
    const __m256 ks1 = _mm256_set1_ps( 8.3333333333333333e-3f);
    const __m256 ks0 = _mm256_set1_ps(-1.6666666666666667e-1f);
    __m256 sp0 = _mm256_fmadd_ps(ks3, r2_0, ks2);
    __m256 sp1 = _mm256_fmadd_ps(ks3, r2_1, ks2);
    sp0 = _mm256_fmadd_ps(sp0, r2_0, ks1);
    sp1 = _mm256_fmadd_ps(sp1, r2_1, ks1);
    sp0 = _mm256_fmadd_ps(sp0, r2_0, ks0);
    sp1 = _mm256_fmadd_ps(sp1, r2_1, ks0);
    __m256 sr0 = _mm256_fmadd_ps(_mm256_mul_ps(r0, r2_0), sp0, r0);
    __m256 sr1 = _mm256_fmadd_ps(_mm256_mul_ps(r1, r2_1), sp1, r1);

    const __m256 kc3 = _mm256_set1_ps(2.4801587301587302e-5f);
    const __m256 kc2 = _mm256_set1_ps(-1.3888888888888889e-3f);
    const __m256 kc1 = _mm256_set1_ps( 4.1666666666666667e-2f);
    const __m256 kc0 = _mm256_set1_ps(-5.0000000000000000e-1f);
    const __m256 kone = _mm256_set1_ps(1.0f);
    __m256 cp0 = _mm256_fmadd_ps(kc3, r2_0, kc2);
    __m256 cp1 = _mm256_fmadd_ps(kc3, r2_1, kc2);
    cp0 = _mm256_fmadd_ps(cp0, r2_0, kc1);
    cp1 = _mm256_fmadd_ps(cp1, r2_1, kc1);
    cp0 = _mm256_fmadd_ps(cp0, r2_0, kc0);
    cp1 = _mm256_fmadd_ps(cp1, r2_1, kc0);
    __m256 cr0 = _mm256_fmadd_ps(r2_0, cp0, kone);
    __m256 cr1 = _mm256_fmadd_ps(r2_1, cp1, kone);

    const __m256i i1 = _mm256_set1_epi32(1);
    const __m256i i2 = _mm256_set1_epi32(2);
    __m256i qi0 = _mm256_cvtps_epi32(q0);
    __m256i qi1 = _mm256_cvtps_epi32(q1);
    __m256 sw0 = _mm256_castsi256_ps(_mm256_slli_epi32(qi0, 31));
    __m256 sw1 = _mm256_castsi256_ps(_mm256_slli_epi32(qi1, 31));
    __m256 s_sw0 = _mm256_blendv_ps(sr0, cr0, sw0);
    __m256 c_sw0 = _mm256_blendv_ps(cr0, sr0, sw0);
    __m256 s_sw1 = _mm256_blendv_ps(sr1, cr1, sw1);
    __m256 c_sw1 = _mm256_blendv_ps(cr1, sr1, sw1);
    __m256i sn0 = _mm256_slli_epi32(_mm256_and_si256(qi0, i2), 30);
    __m256i cn0 = _mm256_slli_epi32(_mm256_and_si256(_mm256_add_epi32(qi0, i1), i2), 30);
    __m256i sn1 = _mm256_slli_epi32(_mm256_and_si256(qi1, i2), 30);
    __m256i cn1 = _mm256_slli_epi32(_mm256_and_si256(_mm256_add_epi32(qi1, i1), i2), 30);
    *s0 = _mm256_xor_ps(s_sw0, _mm256_castsi256_ps(sn0));
    *c0 = _mm256_xor_ps(c_sw0, _mm256_castsi256_ps(cn0));
    *s1 = _mm256_xor_ps(s_sw1, _mm256_castsi256_ps(sn1));
    *c1 = _mm256_xor_ps(c_sw1, _mm256_castsi256_ps(cn1));
}

/* Load 8 bins of (Fa_re, Fa_im, Fb_re, Fb_im) and transpose in-register to 4 SoA 8-lane vectors. */
static inline void load8_fab_ps(const float *p0, const float *p1, const float *p2, const float *p3,
                                const float *p4, const float *p5, const float *p6, const float *p7,
                                __m256 *zar, __m256 *zai, __m256 *zbr, __m256 *zbi) {
    __m256 v04 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(p0)), _mm_loadu_ps(p4), 1);
    __m256 v15 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(p1)), _mm_loadu_ps(p5), 1);
    __m256 v26 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(p2)), _mm_loadu_ps(p6), 1);
    __m256 v37 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(p3)), _mm_loadu_ps(p7), 1);
    __m256 t0 = _mm256_unpacklo_ps(v04, v15);
    __m256 t1 = _mm256_unpackhi_ps(v04, v15);
    __m256 t2 = _mm256_unpacklo_ps(v26, v37);
    __m256 t3 = _mm256_unpackhi_ps(v26, v37);
    *zar = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(1, 0, 1, 0));
    *zai = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(3, 2, 3, 2));
    *zbr = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(1, 0, 1, 0));
    *zbi = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(3, 2, 3, 2));
}

static inline void load8_fab_multidet_ps(const float *ptrs[8], int32_t n_det, size_t det_stride, const float *zero4,
                                         __m256 *zar, __m256 *zai, __m256 *zbr, __m256 *zbi) {
    __m128 m[8];
    for (int i = 0; i < 8; i++) {
        const float *p = ptrs[i];
        __m128 v = _mm_loadu_ps(p);
        if (p != zero4) {
            for (int32_t d = 1; d < n_det; d++) {
                v = _mm_add_ps(v, _mm_loadu_ps(p + (size_t)d * det_stride));
            }
        }
        m[i] = v;
    }
    __m256 v04 = _mm256_insertf128_ps(_mm256_castps128_ps256(m[0]), m[4], 1);
    __m256 v15 = _mm256_insertf128_ps(_mm256_castps128_ps256(m[1]), m[5], 1);
    __m256 v26 = _mm256_insertf128_ps(_mm256_castps128_ps256(m[2]), m[6], 1);
    __m256 v37 = _mm256_insertf128_ps(_mm256_castps128_ps256(m[3]), m[7], 1);
    __m256 t0 = _mm256_unpacklo_ps(v04, v15);
    __m256 t1 = _mm256_unpackhi_ps(v04, v15);
    __m256 t2 = _mm256_unpacklo_ps(v26, v37);
    __m256 t3 = _mm256_unpackhi_ps(v26, v37);
    *zar = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(1, 0, 1, 0));
    *zai = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(3, 2, 3, 2));
    *zbr = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(1, 0, 1, 0));
    *zbi = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(3, 2, 3, 2));
}

static inline void flush_ps_to_pd8(double dst[8], __m256 v) {
    __m256d lo = _mm256_cvtps_pd(_mm256_castps256_ps128(v));
    __m256d hi = _mm256_cvtps_pd(_mm256_extractf128_ps(v, 1));
    _mm256_storeu_pd(dst + 0, _mm256_add_pd(_mm256_loadu_pd(dst + 0), lo));
    _mm256_storeu_pd(dst + 4, _mm256_add_pd(_mm256_loadu_pd(dst + 4), hi));
}
#endif

/* Helper: load detector-summed complex (Fa, Fb) at (s, ci, b). */
static inline void load_fab(const vn_segspectra *sp, size_t det_stride, size_t seg_stride, size_t col_stride,
                            int32_t s, int32_t ci, int64_t b, double *far, double *fai, double *fbr, double *fbi) {
    size_t base = (size_t)s * seg_stride + (size_t)ci * col_stride + (size_t)b * 4u;
    const float *p = sp->data + base;
    double ar = p[0], ai = p[1], br = p[2], bi = p[3];
    for (int32_t d = 1; d < sp->n_det_out; d++) {
        const float *pd = sp->data + (size_t)d * det_stride + base;
        ar += pd[0];
        ai += pd[1];
        br += pd[2];
        bi += pd[3];
    }
    *far = ar;
    *fai = ai;
    *fbr = br;
    *fbi = bi;
}

static inline double assemble_2f(double far, double fai, double fbr, double fbi, double A, double B, double C) {
    double D = A * B - C * C;
    if (D <= 1.0e-12 * (A * B + 1.0e-300)) return 0.0;
    return 2.0 * (B * (far * far + fai * fai) + A * (fbr * fbr + fbi * fbi) - 2.0 * C * (far * fbr + fai * fbi)) / D;
}

/* Check if segment midpoints inside [s0, s1) are uniformly spaced with step h. */
static inline int block_is_uniform(const double *t_mid, int32_t s0, int32_t s1, double *h_out) {
    if (s1 - s0 <= 1) {
        *h_out = 0.0;
        return 1;
    }
    double h = t_mid[s0 + 1] - t_mid[s0];
    if (h == 0.0) return 0;
    double tol = fabs(h) * 1.0e-8 + 1.0e-12;
    for (int32_t s = s0 + 2; s < s1; s++) {
        double expected = t_mid[s0] + (double)(s - s0) * h;
        if (fabs(t_mid[s] - expected) > tol) return 0;
    }
    *h_out = h;
    return 1;
}

static inline double sinc_val(double x) {
    if (fabs(x) < 1.0e-12) return 1.0;
    double px = M_PI * x;
    return sin(px) / px;
}

/* Evaluate one template with VN_VAR_SEG_REC (cubic midpoint recurrence, re-anchored per block and every 256 segs). */
static float eval_one_rec(const vn_segspectra *sp, const vn_col_lookup *col_lk, const double *col_cr,
                          const double *col_sr, int32_t s_start, int32_t N, int32_t G, double m2, double inv_df,
                          const int *blk_unif, const double *blk_h, double f, double fd, double fdd) {
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t col_stride = (size_t)sp->stride * 4u;
    const size_t seg_stride = (size_t)sp->n_col * col_stride;
    const size_t det_stride = (size_t)sp->n_seg * seg_stride;
    double S = 0.0;

    for (int32_t g = 0; g < N; g++) {
        int32_t s0 = s_start + g * G;
        int32_t s1 = s0 + G;
        double far = 0.0, fai = 0.0, fbr = 0.0, fbi = 0.0;
        double A = 0.0, B = 0.0, C = 0.0;

        if (blk_unif[g] && G >= 4) {
            double h = blk_h[g];
            double zr = 1.0, zi = 0.0, e1r = 1.0, e1i = 0.0, e2r = 1.0, e2i = 0.0, e3r = 1.0, e3i = 0.0;
            for (int32_t s = s0; s < s1; s++) {
                if (((s - s0) & 255) == 0) {
                    /* Re-anchor cubic forward-difference recurrence in fp64 (prec.h R6). */
                    double a = sp->t_mid[s];
                    double ph0 = f * a + 0.5 * fd * a * a + (fdd / 6.0) * a * a * a + 0.5 * (fd + fdd * a) * m2;
                    double d1 = f * h + fd * (a + 0.5 * h) * h +
                                fdd * (3.0 * a * a + 3.0 * a * h + h * h) * (h / 6.0) + 0.5 * fdd * h * m2;
                    double d2 = fd * h * h + fdd * (a + h) * h * h;
                    double d3 = fdd * h * h * h;
                    ph0 -= floor(ph0 + 0.5);
                    d1 -= floor(d1 + 0.5);
                    d2 -= floor(d2 + 0.5);
                    d3 -= floor(d3 + 0.5);
                    zr = cos(2.0 * M_PI * ph0);
                    zi = -sin(2.0 * M_PI * ph0);
                    e1r = cos(2.0 * M_PI * d1);
                    e1i = -sin(2.0 * M_PI * d1);
                    e2r = cos(2.0 * M_PI * d2);
                    e2i = -sin(2.0 * M_PI * d2);
                    e3r = cos(2.0 * M_PI * d3);
                    e3i = -sin(2.0 * M_PI * d3);
                }
                if (!sp->seg_active || sp->seg_active[s]) {
                    double t = sp->t_mid[s];
                    double fds = fd + fdd * t;
                    int32_t ci = vn_col_lookup_find(col_lk, fds, fdd);
                    double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                    int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                    double nu = f + fd * t + 0.5 * fdd * t * t;
                    int64_t b = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                    if (b >= 0 && b < row_len) {
                        double cfr = col_cr[ci], cfi = col_sr[ci];
                        double cr = zr * cfr - zi * cfi;
                        double sr = zr * cfi + zi * cfr;
                        double zar, zai, zbr, zbi;
                        load_fab(sp, det_stride, seg_stride, col_stride, s, ci, b, &zar, &zai, &zbr, &zbi);
                        far += zar * cr - zai * sr;
                        fai += zar * sr + zai * cr;
                        fbr += zbr * cr - zbi * sr;
                        fbi += zbr * sr + zbi * cr;
                        A += sp->abc[(size_t)s * 3u + 0u];
                        B += sp->abc[(size_t)s * 3u + 1u];
                        C += sp->abc[(size_t)s * 3u + 2u];
                    }
                }
                double tr = zr * e1r - zi * e1i;
                zi = zr * e1i + zi * e1r;
                zr = tr;
                tr = e1r * e2r - e1i * e2i;
                e1i = e1r * e2i + e1i * e2r;
                e1r = tr;
                tr = e2r * e3r - e2i * e3i;
                e2i = e2r * e3i + e2i * e3r;
                e2r = tr;
            }
        } else {
            for (int32_t s = s0; s < s1; s++) {
                if (sp->seg_active && !sp->seg_active[s]) continue;
                double t = sp->t_mid[s];
                double fds = fd + fdd * t;
                int32_t ci = vn_col_lookup_find(col_lk, fds, fdd);
                double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                double nu = f + fd * t + 0.5 * fdd * t * t;
                int64_t b = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                if (b < 0 || b >= row_len) continue;
                double col_fd = sp->col_fd ? sp->col_fd[ci] : 0.0;
                double cyc = f * t + 0.5 * fd * t * t + (fdd / 6.0) * t * t * t + 0.5 * (fds - col_fd) * m2;
                cyc -= floor(cyc + 0.5);
                double ang = -2.0 * M_PI * cyc;
                double cr = cos(ang), sr = sin(ang);
                double zar, zai, zbr, zbi;
                load_fab(sp, det_stride, seg_stride, col_stride, s, ci, b, &zar, &zai, &zbr, &zbi);
                far += zar * cr - zai * sr;
                fai += zar * sr + zai * cr;
                fbr += zbr * cr - zbi * sr;
                fbi += zbr * sr + zbi * cr;
                A += sp->abc[(size_t)s * 3u + 0u];
                B += sp->abc[(size_t)s * 3u + 1u];
                C += sp->abc[(size_t)s * 3u + 2u];
            }
        }
        S += assemble_2f(far, fai, fbr, fbi, A, B, C);
    }
    return (float)S;
}

/* Evaluate one template with VN_VAR_SEG_D4 (4-tap matched Dirichlet filter, unit noise gain). */
static float eval_one_d4(const vn_segspectra *sp, const vn_col_lookup *col_lk, const double *col_cr,
                         const double *col_sr, int32_t s_start, int32_t N, int32_t G, double m2, double inv_df,
                         const int *blk_unif, const double *blk_h, double f, double fd, double fdd) {
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t col_stride = (size_t)sp->stride * 4u;
    const size_t seg_stride = (size_t)sp->n_col * col_stride;
    const size_t det_stride = (size_t)sp->n_seg * seg_stride;
    double S = 0.0;

    for (int32_t g = 0; g < N; g++) {
        int32_t s0 = s_start + g * G;
        int32_t s1 = s0 + G;
        double far = 0.0, fai = 0.0, fbr = 0.0, fbi = 0.0;
        double A = 0.0, B = 0.0, C = 0.0;
        double h = blk_h[g];
        int use_rec = blk_unif[g] && (G >= 4);
        double zr = 1.0, zi = 0.0, e1r = 1.0, e1i = 0.0, e2r = 1.0, e2i = 0.0, e3r = 1.0, e3i = 0.0;

        for (int32_t s = s0; s < s1; s++) {
            double cr, sr;
            double t = sp->t_mid[s];
            double fds = fd + fdd * t;
            int32_t ci = vn_col_lookup_find(col_lk, fds, fdd);

            if (use_rec) {
                if (((s - s0) & 255) == 0) {
                    double a = sp->t_mid[s];
                    double ph0 = f * a + 0.5 * fd * a * a + (fdd / 6.0) * a * a * a + 0.5 * (fd + fdd * a) * m2;
                    double d1 = f * h + fd * (a + 0.5 * h) * h +
                                fdd * (3.0 * a * a + 3.0 * a * h + h * h) * (h / 6.0) + 0.5 * fdd * h * m2;
                    double d2 = fd * h * h + fdd * (a + h) * h * h;
                    double d3 = fdd * h * h * h;
                    ph0 -= floor(ph0 + 0.5);
                    d1 -= floor(d1 + 0.5);
                    d2 -= floor(d2 + 0.5);
                    d3 -= floor(d3 + 0.5);
                    zr = cos(2.0 * M_PI * ph0);
                    zi = -sin(2.0 * M_PI * ph0);
                    e1r = cos(2.0 * M_PI * d1);
                    e1i = -sin(2.0 * M_PI * d1);
                    e2r = cos(2.0 * M_PI * d2);
                    e2i = -sin(2.0 * M_PI * d2);
                    e3r = cos(2.0 * M_PI * d3);
                    e3i = -sin(2.0 * M_PI * d3);
                }
                double cfr = col_cr[ci], cfi = col_sr[ci];
                cr = zr * cfr - zi * cfi;
                sr = zr * cfi + zi * cfr;
            } else {
                double col_fd = sp->col_fd ? sp->col_fd[ci] : 0.0;
                double cyc = f * t + 0.5 * fd * t * t + (fdd / 6.0) * t * t * t + 0.5 * (fds - col_fd) * m2;
                cyc -= floor(cyc + 0.5);
                double ang = -2.0 * M_PI * cyc;
                cr = cos(ang);
                sr = sin(ang);
            }

            if (!sp->seg_active || sp->seg_active[s]) {
                double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                double nu = f + fd * t + 0.5 * fdd * t * t;
                double x = nu * inv_df - u_s - (double)k0s + (double)sp->pad_bins;
                int64_t kf = (int64_t)floor(x);
                double del = x - (double)kf;
                double sar = 0.0, sai = 0.0, sbr = 0.0, sbi = 0.0;
                int valid = 0;
                if (kf - 1 >= 0 && kf + 2 < row_len) {
                    double wm[4], wsum = 0.0;
                    for (int m = 0; m < 4; m++) {
                        wm[m] = sinc_val(del - (double)(m - 1));
                        wsum += wm[m] * wm[m];
                    }
                    double inorm = 1.0 / sqrt(wsum);
                    for (int m = 0; m < 4; m++) {
                        double w = wm[m] * inorm;
                        double zar, zai, zbr, zbi;
                        load_fab(sp, det_stride, seg_stride, col_stride, s, ci, kf + m - 1, &zar, &zai, &zbr, &zbi);
                        sar += w * zar;
                        sai += w * zai;
                        sbr += w * zbr;
                        sbi += w * zbi;
                    }
                    valid = 1;
                } else {
                    int64_t b = (int64_t)floor(x + 0.5);
                    if (b >= 0 && b < row_len) {
                        load_fab(sp, det_stride, seg_stride, col_stride, s, ci, b, &sar, &sai, &sbr, &sbi);
                        valid = 1;
                    }
                }
                if (valid) {
                    far += sar * cr - sai * sr;
                    fai += sar * sr + sai * cr;
                    fbr += sbr * cr - sbi * sr;
                    fbi += sbr * sr + sbi * cr;
                    A += sp->abc[(size_t)s * 3u + 0u];
                    B += sp->abc[(size_t)s * 3u + 1u];
                    C += sp->abc[(size_t)s * 3u + 2u];
                }
            }

            if (use_rec) {
                double tr = zr * e1r - zi * e1i;
                zi = zr * e1i + zi * e1r;
                zr = tr;
                tr = e1r * e2r - e1i * e2i;
                e1i = e1r * e2i + e1i * e2r;
                e1r = tr;
                tr = e2r * e3r - e2i * e3i;
                e2i = e2r * e3i + e2i * e3r;
                e2r = tr;
            }
        }
        S += assemble_2f(far, fai, fbr, fbi, A, B, C);
    }
    return (float)S;
}

/* Evaluate 4 templates simultaneously using VN_VAR_SEG_SINCOS (AVX2 4-lane octant sincos + exact scalar twin). */
static void eval_four_sincos(const vn_segspectra *sp, const vn_col_lookup *col_lk, const double *col_cr,
                             const double *col_sr, int32_t s_start, int32_t N, int32_t G, double m2, double inv_df,
                             const int *blk_unif, const double *blk_h, const double f4[4], const double fd4[4],
                             const double fdd4[4], int use_avx2, float out4[4]) {
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t col_stride = (size_t)sp->stride * 4u;
    const size_t seg_stride = (size_t)sp->n_col * col_stride;
    const size_t det_stride = (size_t)sp->n_seg * seg_stride;

#if VN_COMB_AVX2
    if (use_avx2) {
        const __m256d vf = _mm256_loadu_pd(f4);
        const __m256d vfd = _mm256_loadu_pd(fd4);
        const __m256d vfdd = _mm256_loadu_pd(fdd4);
        const __m256d vm2h = _mm256_set1_pd(0.5 * m2);
        const __m256d vinv_df = _mm256_set1_pd(inv_df);
        const __m256d vneg0 = _mm256_set1_pd(-0.0);
        const __m256d vhalf = _mm256_set1_pd(0.5);
        double S[4] = {0.0, 0.0, 0.0, 0.0};

        for (int32_t g = 0; g < N; g++) {
            int32_t s0 = s_start + g * G;
            int32_t s1 = s0 + G;
            __m256d far = _mm256_setzero_pd(), fai = far, fbr = far, fbi = far;
            double A[4] = {0, 0, 0, 0}, B[4] = {0, 0, 0, 0}, C[4] = {0, 0, 0, 0};
            int use_rec = blk_unif[g] && (G >= 4);
            double h = blk_h[g];
            __m256d Zr = _mm256_setzero_pd(), Zi = Zr;
            __m256d W1r = Zr, W1i = Zr, W2r = Zr, W2i = Zr, W3r = Zr, W3i = Zr;

            for (int32_t s = s0; s < s1; s++) {
                double t = sp->t_mid[s];
                __m256d vt = _mm256_set1_pd(t);
                if (use_rec) {
                    if (((s - s0) & 255) == 0) {
                        double a = t;
                        __m256d va = _mm256_set1_pd(a), vh = _mm256_set1_pd(h);
                        __m256d c_a2h = _mm256_set1_pd(0.5 * a * a);
                        __m256d c_a3s = _mm256_set1_pd(a * a * a / 6.0);
                        __m256d c_d1fd = _mm256_set1_pd((a + 0.5 * h) * h);
                        __m256d c_d1fdd = _mm256_set1_pd((3.0 * a * a + 3.0 * a * h + h * h) * (h / 6.0));
                        __m256d c_h2 = _mm256_set1_pd(h * h);
                        __m256d c_d2fdd = _mm256_set1_pd((a + h) * h * h);
                        __m256d c_h3 = _mm256_set1_pd(h * h * h);
                        __m256d fds0 = _mm256_fmadd_pd(vfdd, va, vfd);
                        __m256d ph0 = _mm256_fmadd_pd(vm2h, fds0,
                                      _mm256_fmadd_pd(c_a3s, vfdd, _mm256_fmadd_pd(c_a2h, vfd, _mm256_mul_pd(va, vf))));
                        __m256d d1 = _mm256_fmadd_pd(_mm256_mul_pd(vm2h, vh), vfdd,
                                     _mm256_fmadd_pd(c_d1fdd, vfdd, _mm256_fmadd_pd(c_d1fd, vfd, _mm256_mul_pd(vh, vf))));
                        __m256d d2 = _mm256_fmadd_pd(c_d2fdd, vfdd, _mm256_mul_pd(c_h2, vfd));
                        __m256d d3 = _mm256_mul_pd(c_h3, vfdd);
                        ph0 = _mm256_xor_pd(_mm256_sub_pd(ph0, _mm256_round_pd(ph0, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC)), vneg0);
                        d1  = _mm256_xor_pd(_mm256_sub_pd(d1,  _mm256_round_pd(d1,  _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC)), vneg0);
                        d2  = _mm256_xor_pd(_mm256_sub_pd(d2,  _mm256_round_pd(d2,  _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC)), vneg0);
                        d3  = _mm256_xor_pd(_mm256_sub_pd(d3,  _mm256_round_pd(d3,  _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC)), vneg0);
                        avx2_sincos_cycles(ph0, &Zi, &Zr);
                        avx2_sincos_cycles(d1, &W1i, &W1r);
                        avx2_sincos_cycles(d2, &W2i, &W2r);
                        avx2_sincos_cycles(d3, &W3i, &W3r);
                    }
                } else {
                    __m256d fds = _mm256_fmadd_pd(vfdd, vt, vfd);
                    __m256d ph = _mm256_fmadd_pd(vm2h, fds,
                                 _mm256_fmadd_pd(_mm256_set1_pd(t * t * t / 6.0), vfdd,
                                 _mm256_fmadd_pd(_mm256_set1_pd(0.5 * t * t), vfd, _mm256_mul_pd(vt, vf))));
                    ph = _mm256_xor_pd(_mm256_sub_pd(ph, _mm256_round_pd(ph, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC)), vneg0);
                    avx2_sincos_cycles(ph, &Zi, &Zr);
                }

                if (!sp->seg_active || sp->seg_active[s]) {
                    double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                    int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                    __m256d vnu = _mm256_fmadd_pd(_mm256_set1_pd(0.5 * t * t), vfdd,
                                  _mm256_fmadd_pd(vt, vfd, vf));
                    __m256d vb_d = _mm256_floor_pd(_mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(vnu, vinv_df), _mm256_set1_pd(u_s)), vhalf));
                    double bd[4];
                    _mm256_storeu_pd(bd, vb_d);

                    double zar4[4] = {0, 0, 0, 0}, zai4[4] = {0, 0, 0, 0};
                    double zbr4[4] = {0, 0, 0, 0}, zbi4[4] = {0, 0, 0, 0};
                    double cfr4[4] = {1, 1, 1, 1}, cfi4[4] = {0, 0, 0, 0};
                    double As = sp->abc[(size_t)s * 3u + 0u];
                    double Bs = sp->abc[(size_t)s * 3u + 1u];
                    double Cs = sp->abc[(size_t)s * 3u + 2u];

                    for (int lane = 0; lane < 4; lane++) {
                        int64_t b = (int64_t)bd[lane] - k0s + (int64_t)sp->pad_bins;
                        if (b >= 0 && b < row_len) {
                            double fds_l = fd4[lane] + fdd4[lane] * t;
                            int32_t ci = vn_col_lookup_find(col_lk, fds_l, fdd4[lane]);
                            cfr4[lane] = col_cr[ci];
                            cfi4[lane] = col_sr[ci];
                            load_fab(sp, det_stride, seg_stride, col_stride, s, ci, b,
                                     &zar4[lane], &zai4[lane], &zbr4[lane], &zbi4[lane]);
                            A[lane] += As;
                            B[lane] += Bs;
                            C[lane] += Cs;
                        }
                    }
                    __m256d cfr = _mm256_loadu_pd(cfr4), cfi = _mm256_loadu_pd(cfi4);
                    __m256d cr = cmulr_pd(Zr, Zi, cfr, cfi);
                    __m256d sr = cmuli_pd(Zr, Zi, cfr, cfi);
                    __m256d zar = _mm256_loadu_pd(zar4), zai = _mm256_loadu_pd(zai4);
                    __m256d zbr = _mm256_loadu_pd(zbr4), zbi = _mm256_loadu_pd(zbi4);
                    far = _mm256_add_pd(far, cmulr_pd(zar, zai, cr, sr));
                    fai = _mm256_add_pd(fai, cmuli_pd(zar, zai, cr, sr));
                    fbr = _mm256_add_pd(fbr, cmulr_pd(zbr, zbi, cr, sr));
                    fbi = _mm256_add_pd(fbi, cmuli_pd(zbr, zbi, cr, sr));
                }

                if (use_rec) {
                    __m256d tr;
                    tr = cmulr_pd(Zr, Zi, W1r, W1i);   Zi  = cmuli_pd(Zr, Zi, W1r, W1i);   Zr  = tr;
                    tr = cmulr_pd(W1r, W1i, W2r, W2i); W1i = cmuli_pd(W1r, W1i, W2r, W2i); W1r = tr;
                    tr = cmulr_pd(W2r, W2i, W3r, W3i); W2i = cmuli_pd(W2r, W2i, W3r, W3i); W2r = tr;
                }
            }

            double far4[4], fai4[4], fbr4[4], fbi4[4];
            _mm256_storeu_pd(far4, far);
            _mm256_storeu_pd(fai4, fai);
            _mm256_storeu_pd(fbr4, fbr);
            _mm256_storeu_pd(fbi4, fbi);
            for (int lane = 0; lane < 4; lane++) {
                S[lane] += assemble_2f(far4[lane], fai4[lane], fbr4[lane], fbi4[lane], A[lane], B[lane], C[lane]);
            }
        }
        for (int lane = 0; lane < 4; lane++) out4[lane] = (float)S[lane];
        return;
    }
#else
    (void)use_avx2;
#endif

    /* Scalar twin using scalar_sincos_cycles. */
    for (int lane = 0; lane < 4; lane++) {
        double f = f4[lane], fd = fd4[lane], fdd = fdd4[lane];
        double S = 0.0;
        for (int32_t g = 0; g < N; g++) {
            int32_t s0 = s_start + g * G;
            int32_t s1 = s0 + G;
            double far = 0.0, fai = 0.0, fbr = 0.0, fbi = 0.0;
            double A = 0.0, B = 0.0, C = 0.0;
            int use_rec = blk_unif[g] && (G >= 4);
            double h = blk_h[g];
            double zr = 1.0, zi = 0.0, e1r = 1.0, e1i = 0.0, e2r = 1.0, e2i = 0.0, e3r = 1.0, e3i = 0.0;

            for (int32_t s = s0; s < s1; s++) {
                double t = sp->t_mid[s];
                if (use_rec) {
                    if (((s - s0) & 255) == 0) {
                        double a = t;
                        double ph0 = f * a + 0.5 * fd * a * a + (fdd / 6.0) * a * a * a + 0.5 * (fd + fdd * a) * m2;
                        double d1 = f * h + fd * (a + 0.5 * h) * h +
                                    fdd * (3.0 * a * a + 3.0 * a * h + h * h) * (h / 6.0) + 0.5 * fdd * h * m2;
                        double d2 = fd * h * h + fdd * (a + h) * h * h;
                        double d3 = fdd * h * h * h;
                        ph0 = -(ph0 - floor(ph0 + 0.5));
                        d1 = -(d1 - floor(d1 + 0.5));
                        d2 = -(d2 - floor(d2 + 0.5));
                        d3 = -(d3 - floor(d3 + 0.5));
                        scalar_sincos_cycles(ph0, &zi, &zr);
                        scalar_sincos_cycles(d1, &e1i, &e1r);
                        scalar_sincos_cycles(d2, &e2i, &e2r);
                        scalar_sincos_cycles(d3, &e3i, &e3r);
                    }
                } else {
                    double fds = fd + fdd * t;
                    double ph = f * t + 0.5 * fd * t * t + (fdd / 6.0) * t * t * t + 0.5 * fds * m2;
                    ph = -(ph - floor(ph + 0.5));
                    scalar_sincos_cycles(ph, &zi, &zr);
                }
                if (!sp->seg_active || sp->seg_active[s]) {
                    double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                    int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                    double nu = f + fd * t + 0.5 * fdd * t * t;
                    int64_t b = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                    if (b >= 0 && b < row_len) {
                        int32_t ci = vn_col_lookup_find(col_lk, fd + fdd * t, fdd);
                        double cfr = col_cr[ci], cfi = col_sr[ci];
                        double cr = zr * cfr - zi * cfi;
                        double sr = zr * cfi + zi * cfr;
                        double zar, zai, zbr, zbi;
                        load_fab(sp, det_stride, seg_stride, col_stride, s, ci, b, &zar, &zai, &zbr, &zbi);
                        far += zar * cr - zai * sr;
                        fai += zar * sr + zai * cr;
                        fbr += zbr * cr - zbi * sr;
                        fbi += zbr * sr + zbi * cr;
                        A += sp->abc[(size_t)s * 3u + 0u];
                        B += sp->abc[(size_t)s * 3u + 1u];
                        C += sp->abc[(size_t)s * 3u + 2u];
                    }
                }
                if (use_rec) {
                    double tr = zr * e1r - zi * e1i;
                    zi = zr * e1i + zi * e1r;
                    zr = tr;
                    tr = e1r * e2r - e1i * e2i;
                    e1i = e1r * e2i + e1i * e2r;
                    e1r = tr;
                    tr = e2r * e3r - e2i * e3i;
                    e2i = e2r * e3i + e2i * e3r;
                    e2r = tr;
                }
            }
            S += assemble_2f(far, fai, fbr, fbi, A, B, C);
        }
        out4[lane] = (float)S;
    }
}

/* ---------- xFFT (R10 Lemma H6): cross-segment FFT on global block partition ---------- */
typedef struct {
    double fd, fdd;
    int64_t blk_id;
    double f;
    int64_t orig_idx;
} vn_xfft_item;

static int cmp_xfft_item(const void *pa, const void *pb) {
    const vn_xfft_item *a = (const vn_xfft_item *)pa;
    const vn_xfft_item *b = (const vn_xfft_item *)pb;
    if (a->fdd < b->fdd) return -1;
    if (a->fdd > b->fdd) return 1;
    if (a->fd < b->fd) return -1;
    if (a->fd > b->fd) return 1;
    if (a->blk_id < b->blk_id) return -1;
    if (a->blk_id > b->blk_id) return 1;
    if (a->f < b->f) return -1;
    if (a->f > b->f) return 1;
    return (a->orig_idx > b->orig_idx) - (a->orig_idx < b->orig_idx);
}

#ifndef VN_HAVE_FFTW
/* Portable radix-2 forward DFT fallback (when FFTW is unavailable or size is power-of-2). */
static void dft_forward_fallback(const float *in_re, const float *in_im, float *out_re, float *out_im, int32_t n) {
    if ((n & (n - 1)) == 0) {
        /* Iterative Cooley-Tukey radix-2 FFT. */
        for (int32_t i = 0; i < n; i++) {
            int32_t j = 0, x = i;
            for (int32_t b = n >> 1; b > 0; b >>= 1) {
                j = (j << 1) | (x & 1);
                x >>= 1;
            }
            out_re[j] = in_re[i];
            out_im[j] = in_im[i];
        }
        for (int32_t len = 2; len <= n; len <<= 1) {
            double ang = -2.0 * M_PI / (double)len;
            double wlr = cos(ang), wli = sin(ang);
            int32_t half = len >> 1;
            for (int32_t i = 0; i < n; i += len) {
                double wr = 1.0, wi = 0.0;
                for (int32_t j = 0; j < half; j++) {
                    double ur = out_re[i + j], ui = out_im[i + j];
                    double vr = out_re[i + j + half] * wr - out_im[i + j + half] * wi;
                    double vi = out_re[i + j + half] * wi + out_im[i + j + half] * wr;
                    out_re[i + j] = (float)(ur + vr);
                    out_im[i + j] = (float)(ui + vi);
                    out_re[i + j + half] = (float)(ur - vr);
                    out_im[i + j + half] = (float)(ui - vi);
                    double nwr = wr * wlr - wi * wli;
                    wi = wr * wli + wi * wlr;
                    wr = nwr;
                }
            }
        }
        return;
    }
    for (int32_t k = 0; k < n; k++) {
        double sr = 0.0, si = 0.0;
        double base = -2.0 * M_PI * (double)k / (double)n;
        for (int32_t j = 0; j < n; j++) {
            double a = base * (double)j;
            double c = cos(a), s = sin(a);
            sr += (double)in_re[j] * c - (double)in_im[j] * s;
            si += (double)in_re[j] * s + (double)in_im[j] * c;
        }
        out_re[k] = (float)sr;
        out_im[k] = (float)si;
    }
}
#endif

static vn_status eval_list_xfft(const vn_segspectra *sp, const vn_col_lookup *col_lk, const double *col_cr,
                                const double *col_sr, int32_t s_start, int32_t N, int32_t G, double m2, double inv_df,
                                const int *blk_unif, const double *blk_h, const vn_templates *tpl, float *stat,
                                vn_counters *cnt) {
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t col_stride = (size_t)sp->stride * 4u;
    const size_t seg_stride = (size_t)sp->n_col * col_stride;
    const size_t det_stride = (size_t)sp->n_seg * seg_stride;
    const double w_blk = 1.0 / (2.0 * (double)sp->P * sp->T_seg);
    const double inv_w = 1.0 / w_blk;

    vn_xfft_item *items = (vn_xfft_item *)malloc((size_t)tpl->n * sizeof *items);
    if (!items) return VN_ENOMEM;
    int same_fdfdd = 1;
    double fd0_all = tpl->lam[1][0], fdd0_all = tpl->lam[2][0];
    int64_t blk_min = (int64_t)floor(tpl->lam[0][0] * inv_w);
    int64_t blk_max = blk_min;
    for (int64_t i = 0; i < tpl->n; i++) {
        double f_i = tpl->lam[0][i], fd_i = tpl->lam[1][i], fdd_i = tpl->lam[2][i];
        int64_t bid = (int64_t)floor(f_i * inv_w);
        if (fd_i != fd0_all || fdd_i != fdd0_all) same_fdfdd = 0;
        if (bid < blk_min) blk_min = bid;
        if (bid > blk_max) blk_max = bid;
        items[i].fd = fd_i;
        items[i].fdd = fdd_i;
        items[i].f = f_i;
        items[i].blk_id = bid;
        items[i].orig_idx = i;
    }

    int64_t n_blocks = 0;
    int64_t *blk_start = NULL;
    if (same_fdfdd && (blk_max - blk_min) >= 0 && (blk_max - blk_min) <= 65536) {
        /* O(n) counting sort by blk_id + in-bucket insertion sort by f (replaces O(n log n) qsort). */
        int64_t R = (blk_max - blk_min) + 1;
        int64_t *cnt_b = (int64_t *)calloc((size_t)R, sizeof(int64_t));
        int64_t *pos_b = (int64_t *)malloc((size_t)(R + 1) * sizeof(int64_t));
        vn_xfft_item *sorted = (vn_xfft_item *)malloc((size_t)tpl->n * sizeof *sorted);
        if (!cnt_b || !pos_b || !sorted) {
            free(cnt_b); free(pos_b); free(sorted); free(items);
            return VN_ENOMEM;
        }
        for (int64_t i = 0; i < tpl->n; i++) cnt_b[items[i].blk_id - blk_min]++;
        int64_t acc = 0;
        for (int64_t r = 0; r < R; r++) {
            pos_b[r] = acc;
            if (cnt_b[r] > 0) n_blocks++;
            acc += cnt_b[r];
        }
        pos_b[R] = acc;
        blk_start = (int64_t *)malloc((size_t)(n_blocks + 1) * sizeof(int64_t));
        if (!blk_start) {
            free(cnt_b); free(pos_b); free(sorted); free(items);
            return VN_ENOMEM;
        }
        int64_t bc = 0;
        for (int64_t r = 0; r < R; r++) {
            if (cnt_b[r] > 0) blk_start[bc++] = pos_b[r];
        }
        blk_start[n_blocks] = tpl->n;
        for (int64_t i = 0; i < tpl->n; i++) {
            int64_t r = items[i].blk_id - blk_min;
            sorted[pos_b[r]++] = items[i];
        }
        free(cnt_b);
        free(pos_b);
        free(items);
        items = sorted;
        /* Sort small buckets by f (then orig_idx) via inline insertion sort (no indirect calls). */
        for (int64_t b = 0; b < n_blocks; b++) {
            int64_t lo = blk_start[b], hi = blk_start[b + 1];
            if (hi - lo <= 1) continue;
            if (hi - lo <= 64) {
                for (int64_t i = lo + 1; i < hi; i++) {
                    vn_xfft_item key = items[i];
                    int64_t j = i - 1;
                    while (j >= lo && (items[j].f > key.f || (items[j].f == key.f && items[j].orig_idx > key.orig_idx))) {
                        items[j + 1] = items[j];
                        j--;
                    }
                    items[j + 1] = key;
                }
            } else {
                qsort(items + lo, (size_t)(hi - lo), sizeof *items, cmp_xfft_item);
            }
        }
    } else if (tpl->n <= 0x7FFFFFFFLL) {
        /* O(n) hash-table grouping by exact (fd, fdd) bits (replaces O(n log n) 40-byte qsort / cmp_xfft_item).
         * Preserves c0-ascending input order from children.c so each class is already sorted by (blk_id, f)! */
        typedef struct { uint64_t ufd, ufdd; int32_t hd, tl, cnt; } xcls_rec;
        int64_t H = 64;
        while (H < tpl->n * 2) H <<= 1;
        uint32_t hmask = (uint32_t)(H - 1);
        uint64_t *ht = (uint64_t *)calloc((size_t)H, sizeof(uint64_t));
        xcls_rec *crec = (xcls_rec *)malloc((size_t)tpl->n * sizeof(xcls_rec));
        int32_t *next_ix = (int32_t *)malloc((size_t)tpl->n * sizeof(int32_t));
        vn_xfft_item *sorted = (vn_xfft_item *)malloc((size_t)tpl->n * sizeof *sorted);
        int64_t *bs_tmp = (int64_t *)malloc((size_t)(tpl->n + 1) * sizeof(int64_t));
        if (!ht || !crec || !next_ix || !sorted || !bs_tmp) {
            free(ht); free(crec); free(next_ix); free(sorted); free(bs_tmp);
            free(items);
            return VN_ENOMEM;
        }
        int32_t n_cls = 0;
        for (int64_t i = 0; i < tpl->n; i++) {
            uint64_t u1 = 0, u2 = 0;
            memcpy(&u1, &items[i].fd, 8);
            memcpy(&u2, &items[i].fdd, 8);
            if ((u1 << 1) == 0ull) u1 = 0ull;
            if ((u2 << 1) == 0ull) u2 = 0ull;
            uint64_t hv = (u1 * 0x9E3779B97F4A7C15ull) ^ (u2 * 0xBF58476D1CE4E5B9ull);
            hv ^= hv >> 33;
            uint64_t tag = hv & 0xFFFFFFFF00000000ull;
            uint32_t pos = (uint32_t)hv & hmask;
            int32_t cid;
            for (;;) {
                uint64_t sl = ht[pos];
                if (sl == 0ull) {
                    cid = n_cls++;
                    ht[pos] = tag | (uint64_t)(uint32_t)(cid + 1);
                    crec[cid].ufd = u1;
                    crec[cid].ufdd = u2;
                    crec[cid].hd = (int32_t)i;
                    crec[cid].tl = (int32_t)i;
                    crec[cid].cnt = 1;
                    next_ix[i] = -1;
                    goto xcls_ins_done;
                }
                if ((sl & 0xFFFFFFFF00000000ull) == tag) {
                    cid = (int32_t)((uint32_t)sl) - 1;
                    if (crec[cid].ufd == u1 && crec[cid].ufdd == u2) break;
                }
                pos = (pos + 1u) & hmask;
            }
            next_ix[crec[cid].tl] = (int32_t)i;
            crec[cid].tl = (int32_t)i;
            next_ix[i] = -1;
            crec[cid].cnt++;
        xcls_ins_done:;
        }
        free(ht);

        int64_t w = 0;
        int64_t bc = 0;
        for (int32_t c = 0; c < n_cls; c++) {
            int64_t c_lo = w;
            int32_t cur = crec[c].hd;
            int is_ord = 1;
            int64_t prev_bid = 0;
            double prev_f = -1e300;
            int first = 1;
            while (cur >= 0) {
                vn_xfft_item it = items[cur];
                if (!first) {
                    if (it.blk_id < prev_bid || (it.blk_id == prev_bid && it.f < prev_f)) is_ord = 0;
                }
                first = 0;
                prev_bid = it.blk_id;
                prev_f = it.f;
                sorted[w++] = it;
                cur = next_ix[cur];
            }
            int64_t c_hi = w;
            if (!is_ord) {
                if (c_hi - c_lo <= 64) {
                    for (int64_t i = c_lo + 1; i < c_hi; i++) {
                        vn_xfft_item key = sorted[i];
                        int64_t j = i - 1;
                        while (j >= c_lo && (sorted[j].blk_id > key.blk_id ||
                               (sorted[j].blk_id == key.blk_id && (sorted[j].f > key.f ||
                               (sorted[j].f == key.f && sorted[j].orig_idx > key.orig_idx))))) {
                            sorted[j + 1] = sorted[j];
                            j--;
                        }
                        sorted[j + 1] = key;
                    }
                } else {
                    qsort(sorted + c_lo, (size_t)(c_hi - c_lo), sizeof *sorted, cmp_xfft_item);
                }
            }
            for (int64_t i = c_lo; i < c_hi; i++) {
                if (i == c_lo || sorted[i].blk_id != sorted[i - 1].blk_id) {
                    bs_tmp[bc++] = i;
                }
            }
        }
        bs_tmp[bc] = tpl->n;
        n_blocks = bc;
        free(crec);
        free(next_ix);
        free(items);
        items = sorted;
        blk_start = bs_tmp;
    } else {
        qsort(items, (size_t)tpl->n, sizeof *items, cmp_xfft_item);
        for (int64_t i = 0; i < tpl->n; i++) {
            if (i == 0 || items[i].fd != items[i - 1].fd || items[i].fdd != items[i - 1].fdd ||
                items[i].blk_id != items[i - 1].blk_id) {
                n_blocks++;
            }
        }
        blk_start = (int64_t *)malloc((size_t)(n_blocks + 1) * sizeof(int64_t));
        if (!blk_start) {
            free(items);
            return VN_ENOMEM;
        }
        int64_t bc = 0;
        for (int64_t i = 0; i < tpl->n; i++) {
            if (i == 0 || items[i].fd != items[i - 1].fd || items[i].fdd != items[i - 1].fdd ||
                items[i].blk_id != items[i - 1].blk_id) {
                blk_start[bc++] = i;
            }
        }
        blk_start[n_blocks] = tpl->n;
    }

    /* Determine whether all blocks share a common FFT grid size N_fft (from f-spacing inside blocks). */
    int all_unif = 1;
    double h_common = (N > 0 && G > 1) ? blk_h[0] : sp->T_seg;
    for (int32_t g = 0; g < N; g++) {
        if (!blk_unif[g] || (G > 1 && fabs(blk_h[g] - h_common) > fabs(h_common) * 1.0e-8 + 1.0e-12)) all_unif = 0;
    }
    if (h_common <= 0.0) h_common = sp->T_seg;

    int32_t N_fft = 1;
    while (N_fft < G) N_fft <<= 1;
    /* Try to detect child frequency step df_child = 1 / (N_cand * h_common) for FFT alignment. */
    int use_fft_grid = 0;
    if (all_unif && G >= 2) {
        double df_min = 0.0;
        for (int64_t b = 0; b < n_blocks; b++) {
            for (int64_t k = blk_start[b] + 1; k < blk_start[b + 1]; k++) {
                double d = items[k].f - items[k - 1].f;
                if (d > 1.0e-15 && (df_min == 0.0 || d < df_min)) df_min = d;
            }
        }
        if (df_min > 0.0) {
            double n_est = 1.0 / (df_min * h_common);
            int64_t n_cand = (int64_t)floor(n_est + 0.5);
            if (n_cand >= G && n_cand <= 65536 && vn_fft_class(n_cand) >= 0 &&
                fabs(n_est - (double)n_cand) <= 1.0e-5 * (double)n_cand) {
                /* Verify all children in every block sit on integer multiples of 1 / (n_cand * h_common) from f_b. */
                int grid_ok = 1;
                double scale = (double)n_cand * h_common;
                for (int64_t b = 0; b < n_blocks && grid_ok; b++) {
                    double f_b = items[blk_start[b]].f;
                    for (int64_t k = blk_start[b]; k < blk_start[b + 1]; k++) {
                        double m = (items[k].f - f_b) * scale;
                        if (fabs(m - floor(m + 0.5)) > 1.0e-4) {
                            grid_ok = 0;
                            break;
                        }
                    }
                }
                if (grid_ok) {
                    N_fft = (int32_t)n_cand;
                    use_fft_grid = 1;
                }
            }
        }
    }

#ifdef VN_HAVE_FFTW
    fftwf_plan plan = NULL;
    if (use_fft_grid) {
        fftwf_complex *tmp_in = (fftwf_complex *)fftwf_malloc((size_t)N_fft * sizeof(fftwf_complex));
        fftwf_complex *tmp_out = (fftwf_complex *)fftwf_malloc((size_t)N_fft * sizeof(fftwf_complex));
        if (!tmp_in || !tmp_out) {
            fftwf_free(tmp_in);
            fftwf_free(tmp_out);
            free(blk_start);
            free(items);
            return VN_ENOMEM;
        }
        #pragma omp critical(vn_fftw_plan)
        {
            /* Process-wide wisdom (if loaded) turns this ESTIMATE request into its PATIENT plan; the
             * problem is recorded for the wisdom generator. Do NOT acquire vn_x_fftw_lock here:
             * In a tile pool exec.c already holds the (non-recursive) planner mutex around the whole xfft
             * combine_list (lock_xfft), so taking it again self-deadlocked; outside a tile pool this region is
             * serialised by the omp critical as on main (test_combine: xfft under the planner lock). */
            (void)vn_x_fftw_wisdom_has_locked(N_fft, FFTW_FORWARD, 0, 0u);
            plan = fftwf_plan_dft_1d(N_fft, tmp_in, tmp_out, FFTW_FORWARD, FFTW_ESTIMATE);
        }
        fftwf_free(tmp_in);
        fftwf_free(tmp_out);
    }
#endif

    int oom_flag = 0;
    uint64_t total_fft_calls = 0;
    uint64_t total_active_terms = 0;

    #pragma omp parallel reduction(+ : total_fft_calls, total_active_terms)
    {
        vn_prec_thread_init();
        double *va_r = (double *)malloc((size_t)G * sizeof(double));
        double *va_i = (double *)malloc((size_t)G * sizeof(double));
        double *vb_r = (double *)malloc((size_t)G * sizeof(double));
        double *vb_i = (double *)malloc((size_t)G * sizeof(double));
#ifdef VN_HAVE_FFTW
        fftwf_complex *fft_in = use_fft_grid ? (fftwf_complex *)fftwf_malloc((size_t)N_fft * sizeof(fftwf_complex)) : NULL;
        fftwf_complex *fft_oa = use_fft_grid ? (fftwf_complex *)fftwf_malloc((size_t)N_fft * sizeof(fftwf_complex)) : NULL;
        fftwf_complex *fft_ob = use_fft_grid ? (fftwf_complex *)fftwf_malloc((size_t)N_fft * sizeof(fftwf_complex)) : NULL;
#else
        float *fft_ir = use_fft_grid ? (float *)malloc((size_t)N_fft * sizeof(float)) : NULL;
        float *fft_ii = use_fft_grid ? (float *)malloc((size_t)N_fft * sizeof(float)) : NULL;
        float *fft_oar = use_fft_grid ? (float *)malloc((size_t)N_fft * sizeof(float)) : NULL;
        float *fft_oai = use_fft_grid ? (float *)malloc((size_t)N_fft * sizeof(float)) : NULL;
        float *fft_obr = use_fft_grid ? (float *)malloc((size_t)N_fft * sizeof(float)) : NULL;
        float *fft_obi = use_fft_grid ? (float *)malloc((size_t)N_fft * sizeof(float)) : NULL;
#endif
        int ok_alloc = (va_r && va_i && vb_r && vb_i);
#ifdef VN_HAVE_FFTW
        if (use_fft_grid && (!fft_in || !fft_oa || !fft_ob)) ok_alloc = 0;
#else
        if (use_fft_grid && (!fft_ir || !fft_ii || !fft_oar || !fft_oai || !fft_obr || !fft_obi)) ok_alloc = 0;
#endif
        if (!ok_alloc) {
            #pragma omp atomic write
            oom_flag = 1;
        } else {
            #pragma omp for schedule(dynamic, 4)
            for (int64_t b = 0; b < n_blocks; b++) {
                int64_t a_idx = blk_start[b], e_idx = blk_start[b + 1];
                double fd = items[a_idx].fd, fdd = items[a_idx].fdd;
                /* Anchor frequency f_b: first child when on FFT grid, midpoint of block otherwise. */
                double f_b = use_fft_grid ? items[a_idx].f : (0.5 * (items[a_idx].f + items[e_idx - 1].f));
                for (int64_t k = a_idx; k < e_idx; k++) stat[items[k].orig_idx] = 0.0f;

                for (int32_t g = 0; g < N; g++) {
                    int32_t s0 = s_start + g * G;
                    double A = 0.0, B = 0.0, C = 0.0;
                    for (int32_t j = 0; j < G; j++) {
                        int32_t s = s0 + j;
                        va_r[j] = va_i[j] = vb_r[j] = vb_i[j] = 0.0;
                        if (sp->seg_active && !sp->seg_active[s]) continue;
                        total_active_terms++;
                        double t = sp->t_mid[s];
                        double fds = fd + fdd * t;
                        int32_t ci = vn_col_lookup_find(col_lk, fds, fdd);
                        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                        int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                        double nu = f_b + fd * t + 0.5 * fdd * t * t;
                        int64_t bin = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                        if (bin < 0 || bin >= row_len) continue;
                        double ph = f_b * t + 0.5 * fd * t * t + (fdd / 6.0) * t * t * t + 0.5 * fds * m2;
                        ph -= floor(ph + 0.5);
                        double zr = cos(2.0 * M_PI * ph), zi = -sin(2.0 * M_PI * ph);
                        double cr = zr * col_cr[ci] - zi * col_sr[ci];
                        double sr = zr * col_sr[ci] + zi * col_cr[ci];
                        double zar, zai, zbr, zbi;
                        load_fab(sp, det_stride, seg_stride, col_stride, s, ci, bin, &zar, &zai, &zbr, &zbi);
                        va_r[j] = zar * cr - zai * sr;
                        va_i[j] = zar * sr + zai * cr;
                        vb_r[j] = zbr * cr - zbi * sr;
                        vb_i[j] = zbr * sr + zbi * cr;
                        A += sp->abc[(size_t)s * 3u + 0u];
                        B += sp->abc[(size_t)s * 3u + 1u];
                        C += sp->abc[(size_t)s * 3u + 2u];
                    }

                    if (A * B - C * C <= 1.0e-12 * (A * B + 1.0e-300)) continue;

                    if (use_fft_grid) {
#ifdef VN_HAVE_FFTW
                        for (int32_t j = 0; j < G; j++) {
                            fft_in[j][0] = (float)va_r[j];
                            fft_in[j][1] = (float)va_i[j];
                        }
                        for (int32_t j = G; j < N_fft; j++) {
                            fft_in[j][0] = 0.0f;
                            fft_in[j][1] = 0.0f;
                        }
                        fftwf_execute_dft(plan, fft_in, fft_oa);
                        for (int32_t j = 0; j < G; j++) {
                            fft_in[j][0] = (float)vb_r[j];
                            fft_in[j][1] = (float)vb_i[j];
                        }
                        for (int32_t j = G; j < N_fft; j++) {
                            fft_in[j][0] = 0.0f;
                            fft_in[j][1] = 0.0f;
                        }
                        fftwf_execute_dft(plan, fft_in, fft_ob);
#else
                        for (int32_t j = 0; j < G; j++) {
                            fft_ir[j] = (float)va_r[j];
                            fft_ii[j] = (float)va_i[j];
                        }
                        for (int32_t j = G; j < N_fft; j++) {
                            fft_ir[j] = 0.0f;
                            fft_ii[j] = 0.0f;
                        }
                        dft_forward_fallback(fft_ir, fft_ii, fft_oar, fft_oai, N_fft);
                        for (int32_t j = 0; j < G; j++) {
                            fft_ir[j] = (float)vb_r[j];
                            fft_ii[j] = (float)vb_i[j];
                        }
                        for (int32_t j = G; j < N_fft; j++) {
                            fft_ir[j] = 0.0f;
                            fft_ii[j] = 0.0f;
                        }
                        dft_forward_fallback(fft_ir, fft_ii, fft_obr, fft_obi, N_fft);
#endif
                        total_fft_calls += 2u;
                        double scale = (double)N_fft * h_common;
                        for (int64_t k = a_idx; k < e_idx; k++) {
                            int64_t m = (int64_t)floor((items[k].f - f_b) * scale + 0.5);
                            int32_t km = (int32_t)(m % N_fft);
                            if (km < 0) km += N_fft;
#ifdef VN_HAVE_FFTW
                            double far = fft_oa[km][0], fai = fft_oa[km][1];
                            double fbr = fft_ob[km][0], fbi = fft_ob[km][1];
#else
                            double far = fft_oar[km], fai = fft_oai[km];
                            double fbr = fft_obr[km], fbi = fft_obi[km];
#endif
                            stat[items[k].orig_idx] += (float)assemble_2f(far, fai, fbr, fbi, A, B, C);
                        }
                    } else {
                        /* Off-grid Lemma H6 block evaluation: share v_a, v_b across all children in block. */
                        double t_g0 = sp->t_mid[s0];
                        for (int64_t k = a_idx; k < e_idx; k++) {
                            double dfc = items[k].f - f_b;
                            double far = 0.0, fai = 0.0, fbr = 0.0, fbi = 0.0;
                            if (blk_unif[g] && G >= 2) {
                                double dcyc = dfc * blk_h[g];
                                dcyc -= floor(dcyc + 0.5);
                                double wr = cos(2.0 * M_PI * dcyc), wi = -sin(2.0 * M_PI * dcyc);
                                double zr = 1.0, zi = 0.0;
                                for (int32_t j = 0; j < G; j++) {
                                    far += va_r[j] * zr - va_i[j] * zi;
                                    fai += va_r[j] * zi + va_i[j] * zr;
                                    fbr += vb_r[j] * zr - vb_i[j] * zi;
                                    fbi += vb_r[j] * zi + vb_i[j] * zr;
                                    double tr = zr * wr - zi * wi;
                                    zi = zr * wi + zi * wr;
                                    zr = tr;
                                }
                            } else {
                                for (int32_t j = 0; j < G; j++) {
                                    double dt = sp->t_mid[s0 + j] - t_g0;
                                    double cyc = dfc * dt;
                                    cyc -= floor(cyc + 0.5);
                                    double zr = cos(2.0 * M_PI * cyc), zi = -sin(2.0 * M_PI * cyc);
                                    far += va_r[j] * zr - va_i[j] * zi;
                                    fai += va_r[j] * zi + va_i[j] * zr;
                                    fbr += vb_r[j] * zr - vb_i[j] * zi;
                                    fbi += vb_r[j] * zi + vb_i[j] * zr;
                                }
                            }
                            stat[items[k].orig_idx] += (float)assemble_2f(far, fai, fbr, fbi, A, B, C);
                        }
                    }
                }
            }
        }
        free(va_r);
        free(va_i);
        free(vb_r);
        free(vb_i);
#ifdef VN_HAVE_FFTW
        if (fft_in) fftwf_free(fft_in);
        if (fft_oa) fftwf_free(fft_oa);
        if (fft_ob) fftwf_free(fft_ob);
#else
        free(fft_ir);
        free(fft_ii);
        free(fft_oar);
        free(fft_oai);
        free(fft_obr);
        free(fft_obi);
#endif
    }

#ifdef VN_HAVE_FFTW
    if (plan) {
        #pragma omp critical(vn_fftw_plan)
        fftwf_destroy_plan(plan);
    }
#endif
    free(blk_start);
    free(items);

    if (oom_flag) return VN_ENOMEM;
    vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
    vn_count(cnt, VN_U_CHILD_TERM, total_active_terms);
    vn_count(cnt, VN_U_SEGCOMB_FLOP,
             total_active_terms * 52u + (uint64_t)n_blocks * 300u + (uint64_t)tpl->n * (8u * (uint64_t)N + 20u));
    if (use_fft_grid && total_fft_calls > 0) {
        vn_count_fft(cnt, N_fft, total_fft_calls);
    }
    return VN_OK;
}

#if VN_COMB_AVX2
/* Cache-blocked segment-outer 8-wide AVX2 fp32-phasor COH_SEGCOMB evaluator (EXACT class).
 * - Processes L2-friendly chunks of up to SEGCOMB_BLK_TPL (4096) templates in a segment-outer loop so
 *   each segment's spectra row stays hot in L1D/L2 cache and sp->data is streamed once per chunk.
 * - Re-anchors phases in fp64 relative to block start t_mid[s0] every K_SEG segments (PREC R1/R2/R6).
 *   Because 2F is invariant to any unit-modulus global block phase exp(i*phi_g), block starts seed zr=1, zi=0
 *   directly (zero per-block sincos calls and zero s0 complex multiply).
 * - Fast Path A uses 4-segment register blocking in YMM registers + fused AVX2 2F assembly / fp64 strip flush. */
/* L2-friendly template chunk size (backed by bounded 1 MiB TLS scratch slab -> zero mmap/page faults). */
#define SEGCOMB_BLK_TPL 4096

static inline void assemble_2f_add_ps_to_pd8(double *restrict acc_S, __m256 far, __m256 fai, __m256 fbr, __m256 fbi,
                                             __m256d vB2, __m256d vA2, __m256d vC4) {
    __m256d fr0 = _mm256_cvtps_pd(_mm256_castps256_ps128(far));
    __m256d fi0 = _mm256_cvtps_pd(_mm256_castps256_ps128(fai));
    __m256d br0 = _mm256_cvtps_pd(_mm256_castps256_ps128(fbr));
    __m256d bi0 = _mm256_cvtps_pd(_mm256_castps256_ps128(fbi));
    __m256d n2a0 = _mm256_fmadd_pd(fr0, fr0, _mm256_mul_pd(fi0, fi0));
    __m256d n2b0 = _mm256_fmadd_pd(br0, br0, _mm256_mul_pd(bi0, bi0));
    __m256d dot0 = _mm256_fmadd_pd(fr0, br0, _mm256_mul_pd(fi0, bi0));
    __m256d s0 = _mm256_fmadd_pd(vC4, dot0, _mm256_fmadd_pd(vA2, n2b0, _mm256_mul_pd(vB2, n2a0)));
    _mm256_store_pd(acc_S + 0, _mm256_add_pd(_mm256_load_pd(acc_S + 0), s0));

    __m256d fr1 = _mm256_cvtps_pd(_mm256_extractf128_ps(far, 1));
    __m256d fi1 = _mm256_cvtps_pd(_mm256_extractf128_ps(fai, 1));
    __m256d br1 = _mm256_cvtps_pd(_mm256_extractf128_ps(fbr, 1));
    __m256d bi1 = _mm256_cvtps_pd(_mm256_extractf128_ps(fbi, 1));
    __m256d n2a1 = _mm256_fmadd_pd(fr1, fr1, _mm256_mul_pd(fi1, fi1));
    __m256d n2b1 = _mm256_fmadd_pd(br1, br1, _mm256_mul_pd(bi1, bi1));
    __m256d dot1 = _mm256_fmadd_pd(fr1, br1, _mm256_mul_pd(fi1, bi1));
    __m256d s1 = _mm256_fmadd_pd(vC4, dot1, _mm256_fmadd_pd(vA2, n2b1, _mm256_mul_pd(vB2, n2a1)));
    _mm256_store_pd(acc_S + 4, _mm256_add_pd(_mm256_load_pd(acc_S + 4), s1));
}

static inline void assemble_2f_add_ps_f8(float *restrict acc_S, __m256 far, __m256 fai, __m256 fbr, __m256 fbi,
                                         __m256 vB2, __m256 vA2, __m256 vC4) {
    __m256 n2a = _mm256_fmadd_ps(far, far, _mm256_mul_ps(fai, fai));
    __m256 n2b = _mm256_fmadd_ps(fbr, fbr, _mm256_mul_ps(fbi, fbi));
    __m256 dot = _mm256_fmadd_ps(far, fbr, _mm256_mul_ps(fai, fbi));
    __m256 s = _mm256_fmadd_ps(vC4, dot, _mm256_fmadd_ps(vA2, n2b, _mm256_mul_ps(vB2, n2a)));
    _mm256_storeu_ps(acc_S, _mm256_add_ps(_mm256_loadu_ps(acc_S), s));
}

typedef struct {
    float far[8], fai[8], fbr[8], fbi[8];
    float zr[8], zi[8];
    float e1r[8], e1i[8];
} seg_v8_hot;

typedef struct {
    float e2r[8], e2i[8];
    float e3r[8], e3i[8];
} seg_v8_hi;

static void *seg_aligned_alloc(size_t bytes) {
    void *p = NULL;
    if (posix_memalign(&p, 64, bytes ? bytes : 64) != 0) return NULL;
    return p;
}

/* Bounded thread-local 64-byte-aligned scratch slabs (<= 1 MiB per slot):
 * eliminates per-call mmap/munmap, brk()-trim syscalls, and kernel minor page faults
 * on COH_SEGCOMB/{rec,xfft} calls while falling back cleanly to heap for huge inputs. */
typedef struct {
    unsigned char *ptr;
    size_t cap;
} seg_tls_buf;

static _Thread_local seg_tls_buf g_seg_tls_gsort = {NULL, 0};
static _Thread_local seg_tls_buf g_seg_tls_blk   = {NULL, 0};
static _Thread_local seg_tls_buf g_seg_tls_xfft  = {NULL, 0};
static _Thread_local seg_tls_buf g_seg_tls_cohrow = {NULL, 0};

static inline unsigned char *seg_tls_acquire(seg_tls_buf *b, size_t need, size_t max_cache, int *used_tls) {
    if (need <= max_cache) {
        if (b->cap < need) {
            void *np = NULL;
            size_t ncap = (need < (64u << 10)) ? (64u << 10) : VN_ROUND_UP(need, 4096u);
            if (posix_memalign(&np, 64, ncap) != 0) return NULL;
            free(b->ptr);
            b->ptr = (unsigned char *)np;
            b->cap = ncap;
        }
        *used_tls = 1;
        return b->ptr;
    }
    *used_tls = 0;
    return (unsigned char *)seg_aligned_alloc(need);
}

#define SEG_LEAF_STEP(SPX) do { \
    load8_fab_ps((SPX)+o0,(SPX)+o1,(SPX)+o2,(SPX)+o3,(SPX)+o4,(SPX)+o5,(SPX)+o6,(SPX)+o7,&zar,&zai,&zbr,&zbi); \
    far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far)); \
    fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai)); \
    fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr)); \
    fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi)); \
    nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr; \
} while (0)

#define SEG_LEAF_STEP_LAST(SPX) do { \
    load8_fab_ps((SPX)+o0,(SPX)+o1,(SPX)+o2,(SPX)+o3,(SPX)+o4,(SPX)+o5,(SPX)+o6,(SPX)+o7,&zar,&zai,&zbr,&zbi); \
    far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far)); \
    fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai)); \
    fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr)); \
    fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi)); \
} while (0)

/* Outlined zero-spill leaf kernels for Fast Path A (!dense_bins): keeps all 8 offsets o0..o7 in GPRs
 * and fits completely inside the Golden Cove DSB uop cache (eliminates 56 stack reloads/vec). */
static __attribute__((noinline)) void segcomb_a8_m0_store(
    const float *sp0, const float *sp1, const float *sp2, const float *sp3,
    const float *sp4, const float *sp5, const float *sp6, const float *sp7,
    const uint32_t *restrict off0_u32, seg_v8_hot *restrict hot, int64_t v0, int64_t n_vec) {
    for (int64_t v = v0; v < n_vec; v++) {
        const uint32_t *o = off0_u32 + v * 8;
        const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
        const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
        const __m256 e1r = _mm256_load_ps(hot[v].e1r);
        const __m256 e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far, fai, fbr, fbi, zr = e1r, zi = e1i, zar, zai, zbr, zbi, nzr;
        load8_fab_ps(sp0+o0, sp0+o1, sp0+o2, sp0+o3, sp0+o4, sp0+o5, sp0+o6, sp0+o7, &far, &fai, &fbr, &fbi);
        SEG_LEAF_STEP(sp1); SEG_LEAF_STEP(sp2); SEG_LEAF_STEP(sp3);
        SEG_LEAF_STEP(sp4); SEG_LEAF_STEP(sp5); SEG_LEAF_STEP(sp6);
        SEG_LEAF_STEP(sp7);
        _mm256_store_ps(hot[v].far, far); _mm256_store_ps(hot[v].fai, fai);
        _mm256_store_ps(hot[v].fbr, fbr); _mm256_store_ps(hot[v].fbi, fbi);
        _mm256_store_ps(hot[v].zr, zr);   _mm256_store_ps(hot[v].zi, zi);
    }
}

static __attribute__((noinline)) void segcomb_a8_m2_store(
    const float *sp0, const float *sp1, const float *sp2, const float *sp3,
    const float *sp4, const float *sp5, const float *sp6, const float *sp7,
    const uint32_t *restrict off0_u32, seg_v8_hot *restrict hot, int64_t v0, int64_t n_vec) {
    for (int64_t v = v0; v < n_vec; v++) {
        const uint32_t *o = off0_u32 + v * 8;
        const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
        const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
        const __m256 e1r = _mm256_load_ps(hot[v].e1r);
        const __m256 e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far = _mm256_load_ps(hot[v].far), fai = _mm256_load_ps(hot[v].fai);
        __m256 fbr = _mm256_load_ps(hot[v].fbr), fbi = _mm256_load_ps(hot[v].fbi);
        __m256 zr = _mm256_load_ps(hot[v].zr), zi = _mm256_load_ps(hot[v].zi);
        __m256 zar, zai, zbr, zbi, nzr;
        SEG_LEAF_STEP(sp0); SEG_LEAF_STEP(sp1); SEG_LEAF_STEP(sp2); SEG_LEAF_STEP(sp3);
        SEG_LEAF_STEP(sp4); SEG_LEAF_STEP(sp5); SEG_LEAF_STEP(sp6); SEG_LEAF_STEP(sp7);
        _mm256_store_ps(hot[v].far, far); _mm256_store_ps(hot[v].fai, fai);
        _mm256_store_ps(hot[v].fbr, fbr); _mm256_store_ps(hot[v].fbi, fbi);
        _mm256_store_ps(hot[v].zr, zr);   _mm256_store_ps(hot[v].zi, zi);
    }
}

static __attribute__((noinline)) void segcomb_a8_gen_leaf(
    const float *sp0, const float *sp1, const float *sp2, const float *sp3,
    const float *sp4, const float *sp5, const float *sp6, const float *sp7,
    const uint32_t *restrict off0_u32, seg_v8_hot *restrict hot, double *restrict acc_S,
    double *restrict acc_far, double *restrict acc_fai, double *restrict acc_fbr, double *restrict acc_fbi,
    double B2, double A2, double C4, int64_t v0, int64_t n_vec,
    int is_first_grp, int is_first_strip, int fuse_2f, int fuse_flush, int do_pf) {
    for (int64_t v = v0; v < n_vec; v++) {
        if (do_pf && v + 4 < n_vec) {
            uint32_t opf = off0_u32[(v + 4) * 8];
            _mm_prefetch((const char *)(sp0 + opf), _MM_HINT_T0);
            _mm_prefetch((const char *)(sp1 + opf), _MM_HINT_T0);
            _mm_prefetch((const char *)(sp2 + opf), _MM_HINT_T0);
            _mm_prefetch((const char *)(sp3 + opf), _MM_HINT_T0);
            _mm_prefetch((const char *)(sp4 + opf), _MM_HINT_T0);
            _mm_prefetch((const char *)(sp5 + opf), _MM_HINT_T0);
            _mm_prefetch((const char *)(sp6 + opf), _MM_HINT_T0);
            _mm_prefetch((const char *)(sp7 + opf), _MM_HINT_T0);
        }
        const uint32_t *o = off0_u32 + v * 8;
        const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
        const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
        const __m256 e1r = _mm256_load_ps(hot[v].e1r);
        const __m256 e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far, fai, fbr, fbi, zr, zi, zar, zai, zbr, zbi, nzr;
        load8_fab_ps(sp0+o0, sp0+o1, sp0+o2, sp0+o3, sp0+o4, sp0+o5, sp0+o6, sp0+o7, &zar, &zai, &zbr, &zbi);
        if (is_first_grp && is_first_strip) {
            far = zar; fai = zai; fbr = zbr; fbi = zbi;
            zr = e1r; zi = e1i;
        } else {
            zr = _mm256_load_ps(hot[v].zr);
            zi = _mm256_load_ps(hot[v].zi);
            if (is_first_grp) {
                far = cmulr_ps(zar, zai, zr, zi); fai = cmuli_ps(zar, zai, zr, zi);
                fbr = cmulr_ps(zbr, zbi, zr, zi); fbi = cmuli_ps(zbr, zbi, zr, zi);
            } else {
                far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, _mm256_load_ps(hot[v].far)));
                fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, _mm256_load_ps(hot[v].fai)));
                fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, _mm256_load_ps(hot[v].fbr)));
                fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, _mm256_load_ps(hot[v].fbi)));
            }
            nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
        }
        SEG_LEAF_STEP(sp1); SEG_LEAF_STEP(sp2); SEG_LEAF_STEP(sp3);
        SEG_LEAF_STEP(sp4); SEG_LEAF_STEP(sp5); SEG_LEAF_STEP(sp6);
        SEG_LEAF_STEP_LAST(sp7);
        if (fuse_2f) {
            assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        } else if (fuse_flush) {
            int64_t base = v * 8;
            flush_ps_to_pd8(acc_far + base, far);
            flush_ps_to_pd8(acc_fai + base, fai);
            flush_ps_to_pd8(acc_fbr + base, fbr);
            flush_ps_to_pd8(acc_fbi + base, fbi);
        } else {
            _mm256_store_ps(hot[v].far, far); _mm256_store_ps(hot[v].fai, fai);
            _mm256_store_ps(hot[v].fbr, fbr); _mm256_store_ps(hot[v].fbi, fbi);
            _mm256_store_ps(hot[v].zr, cmulr_ps(zr, zi, e1r, e1i));
            _mm256_store_ps(hot[v].zi, cmuli_ps(zr, zi, e1r, e1i));
        }
    }
}

static __attribute__((noinline)) void segcomb_a7_m2_2f(
    const float *const sp_g[7], const uint32_t *restrict off0_u32,
    const seg_v8_hot *restrict hot, double *restrict acc_S,
    double B2, double A2, double C4, int64_t v0, int64_t n_vec) {
    const float *sp0 = sp_g[0], *sp1 = sp_g[1], *sp2 = sp_g[2], *sp3 = sp_g[3];
    const float *sp4 = sp_g[4], *sp5 = sp_g[5], *sp6 = sp_g[6];
    for (int64_t v = v0; v < n_vec; v++) {
        const uint32_t *o = off0_u32 + v * 8;
        const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
        const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
        const __m256 e1r = _mm256_load_ps(hot[v].e1r);
        const __m256 e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far = _mm256_load_ps(hot[v].far), fai = _mm256_load_ps(hot[v].fai);
        __m256 fbr = _mm256_load_ps(hot[v].fbr), fbi = _mm256_load_ps(hot[v].fbi);
        __m256 zr = _mm256_load_ps(hot[v].zr), zi = _mm256_load_ps(hot[v].zi);
        __m256 zar, zai, zbr, zbi, nzr;
        SEG_LEAF_STEP(sp0); SEG_LEAF_STEP(sp1); SEG_LEAF_STEP(sp2); SEG_LEAF_STEP(sp3);
        SEG_LEAF_STEP(sp4); SEG_LEAF_STEP(sp5); SEG_LEAF_STEP_LAST(sp6);
        assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                  _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
    }
}

static __attribute__((noinline)) void segcomb_a6_m2_2f(
    const float *const sp_g[7], const uint32_t *restrict off0_u32,
    const seg_v8_hot *restrict hot, double *restrict acc_S,
    double B2, double A2, double C4, int64_t v0, int64_t n_vec) {
    const float *sp0 = sp_g[0], *sp1 = sp_g[1], *sp2 = sp_g[2];
    const float *sp3 = sp_g[3], *sp4 = sp_g[4], *sp5 = sp_g[5];
    for (int64_t v = v0; v < n_vec; v++) {
        const uint32_t *o = off0_u32 + v * 8;
        const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
        const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
        const __m256 e1r = _mm256_load_ps(hot[v].e1r);
        const __m256 e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far = _mm256_load_ps(hot[v].far), fai = _mm256_load_ps(hot[v].fai);
        __m256 fbr = _mm256_load_ps(hot[v].fbr), fbi = _mm256_load_ps(hot[v].fbi);
        __m256 zr = _mm256_load_ps(hot[v].zr), zi = _mm256_load_ps(hot[v].zi);
        __m256 zar, zai, zbr, zbi, nzr;
        SEG_LEAF_STEP(sp0); SEG_LEAF_STEP(sp1); SEG_LEAF_STEP(sp2);
        SEG_LEAF_STEP(sp3); SEG_LEAF_STEP(sp4); SEG_LEAF_STEP_LAST(sp5);
        assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                  _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
    }
}
static __attribute__((noinline)) void segcomb_a8_m1_store(
    const float *sp0, const float *sp1, const float *sp2, const float *sp3,
    const float *sp4, const float *sp5, const float *sp6, const float *sp7,
    const uint32_t *restrict off0_u32, seg_v8_hot *restrict hot, int64_t v0, int64_t n_vec) {
    for (int64_t v = v0; v < n_vec; v++) {
        const uint32_t *o = off0_u32 + v * 8;
        const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
        const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
        const __m256 e1r = _mm256_load_ps(hot[v].e1r);
        const __m256 e1i = _mm256_load_ps(hot[v].e1i);
        __m256 zr = _mm256_load_ps(hot[v].zr), zi = _mm256_load_ps(hot[v].zi);
        __m256 zar, zai, zbr, zbi, nzr;
        load8_fab_ps(sp0+o0, sp0+o1, sp0+o2, sp0+o3, sp0+o4, sp0+o5, sp0+o6, sp0+o7, &zar, &zai, &zbr, &zbi);
        __m256 far = cmulr_ps(zar, zai, zr, zi), fai = cmuli_ps(zar, zai, zr, zi);
        __m256 fbr = cmulr_ps(zbr, zbi, zr, zi), fbi = cmuli_ps(zbr, zbi, zr, zi);
        nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
        SEG_LEAF_STEP(sp1); SEG_LEAF_STEP(sp2); SEG_LEAF_STEP(sp3);
        SEG_LEAF_STEP(sp4); SEG_LEAF_STEP(sp5); SEG_LEAF_STEP(sp6);
        SEG_LEAF_STEP(sp7);
        _mm256_store_ps(hot[v].far, far); _mm256_store_ps(hot[v].fai, fai);
        _mm256_store_ps(hot[v].fbr, fbr); _mm256_store_ps(hot[v].fbi, fbi);
        _mm256_store_ps(hot[v].zr, zr);   _mm256_store_ps(hot[v].zi, zi);
    }
}

static inline void load8_fab_mdet_off_ps(const float *seg_p, uint32_t o0, uint32_t o1, uint32_t o2, uint32_t o3,
                                         uint32_t o4, uint32_t o5, uint32_t o6, uint32_t o7,
                                         int32_t n_det, size_t det_stride,
                                         __m256 *ar, __m256 *ai, __m256 *br, __m256 *bi) {
    __m128 m0 = _mm_loadu_ps(seg_p + o0), m1 = _mm_loadu_ps(seg_p + o1);
    __m128 m2 = _mm_loadu_ps(seg_p + o2), m3 = _mm_loadu_ps(seg_p + o3);
    __m128 m4 = _mm_loadu_ps(seg_p + o4), m5 = _mm_loadu_ps(seg_p + o5);
    __m128 m6 = _mm_loadu_ps(seg_p + o6), m7 = _mm_loadu_ps(seg_p + o7);
    if (__builtin_expect(n_det == 2, 1)) {
        const float *sd = seg_p + det_stride;
        m0 = _mm_add_ps(m0, _mm_loadu_ps(sd + o0)); m1 = _mm_add_ps(m1, _mm_loadu_ps(sd + o1));
        m2 = _mm_add_ps(m2, _mm_loadu_ps(sd + o2)); m3 = _mm_add_ps(m3, _mm_loadu_ps(sd + o3));
        m4 = _mm_add_ps(m4, _mm_loadu_ps(sd + o4)); m5 = _mm_add_ps(m5, _mm_loadu_ps(sd + o5));
        m6 = _mm_add_ps(m6, _mm_loadu_ps(sd + o6)); m7 = _mm_add_ps(m7, _mm_loadu_ps(sd + o7));
    } else {
        for (int32_t d = 1; d < n_det; d++) {
            const float *sd = seg_p + (size_t)d * det_stride;
            m0 = _mm_add_ps(m0, _mm_loadu_ps(sd + o0)); m1 = _mm_add_ps(m1, _mm_loadu_ps(sd + o1));
            m2 = _mm_add_ps(m2, _mm_loadu_ps(sd + o2)); m3 = _mm_add_ps(m3, _mm_loadu_ps(sd + o3));
            m4 = _mm_add_ps(m4, _mm_loadu_ps(sd + o4)); m5 = _mm_add_ps(m5, _mm_loadu_ps(sd + o5));
            m6 = _mm_add_ps(m6, _mm_loadu_ps(sd + o6)); m7 = _mm_add_ps(m7, _mm_loadu_ps(sd + o7));
        }
    }
    __m256 a0 = _mm256_insertf128_ps(_mm256_castps128_ps256(m0), m4, 1);
    __m256 a1 = _mm256_insertf128_ps(_mm256_castps128_ps256(m1), m5, 1);
    __m256 a2 = _mm256_insertf128_ps(_mm256_castps128_ps256(m2), m6, 1);
    __m256 a3 = _mm256_insertf128_ps(_mm256_castps128_ps256(m3), m7, 1);
    __m256 t0 = _mm256_unpacklo_ps(a0, a1), t1 = _mm256_unpackhi_ps(a0, a1);
    __m256 t2 = _mm256_unpacklo_ps(a2, a3), t3 = _mm256_unpackhi_ps(a2, a3);
    *ar = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(1, 0, 1, 0));
    *ai = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(3, 2, 3, 2));
    *br = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(1, 0, 1, 0));
    *bi = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(3, 2, 3, 2));
}

static inline void load8_fab_mdet_bcast_ps(const float *seg_p, uint32_t ob, int32_t n_det, size_t det_stride,
                                           __m256 *ar, __m256 *ai, __m256 *br, __m256 *bi) {
    __m128 m = _mm_loadu_ps(seg_p + ob);
    if (__builtin_expect(n_det == 2, 1)) {
        m = _mm_add_ps(m, _mm_loadu_ps(seg_p + det_stride + ob));
    } else {
        for (int32_t d = 1; d < n_det; d++) m = _mm_add_ps(m, _mm_loadu_ps(seg_p + (size_t)d * det_stride + ob));
    }
    float f4[4];
    _mm_storeu_ps(f4, m);
    *ar = _mm256_set1_ps(f4[0]); *ai = _mm256_set1_ps(f4[1]);
    *br = _mm256_set1_ps(f4[2]); *bi = _mm256_set1_ps(f4[3]);
}

/* Outlined 4-segment multi-detector (n_det >= 2, e.g. H1+L1) Mode-0 Fast Path leaf kernel. */
static __attribute__((noinline)) void segcomb_a4_mdet_leaf(
    const float *const sp_g[4], int32_t cnt, int32_t n_det, size_t det_stride,
    const uint32_t *restrict off0_u32, seg_v8_hot *restrict hot, double *restrict acc_S,
    double *restrict acc_far, double *restrict acc_fai, double *restrict acc_fbr, double *restrict acc_fbi,
    double B2, double A2, double C4, int64_t n_vec,
    int is_first_grp, int is_first_strip, int fuse_2f, int fuse_flush) {
    const int is_last_grp = (fuse_2f || fuse_flush);
    const __m256d vB2 = _mm256_set1_pd(B2), vA2 = _mm256_set1_pd(A2), vC4 = _mm256_set1_pd(C4);
    for (int64_t v = 0; v < n_vec; v++) {
        const uint32_t *o = off0_u32 + v * 8;
        const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
        const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
        const int same_bin = (o0 == o7);
        const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far, fai, fbr, fbi, zr, zi, zar, zai, zbr, zbi, nzr;
        if (same_bin) load8_fab_mdet_bcast_ps(sp_g[0], o0, n_det, det_stride, &zar, &zai, &zbr, &zbi);
        else load8_fab_mdet_off_ps(sp_g[0], o0, o1, o2, o3, o4, o5, o6, o7, n_det, det_stride, &zar, &zai, &zbr, &zbi);
        if (is_first_grp && is_first_strip) {
            far = zar; fai = zai; fbr = zbr; fbi = zbi;
            zr = e1r; zi = e1i;
        } else {
            zr = _mm256_load_ps(hot[v].zr); zi = _mm256_load_ps(hot[v].zi);
            if (is_first_grp) {
                far = cmulr_ps(zar, zai, zr, zi); fai = cmuli_ps(zar, zai, zr, zi);
                fbr = cmulr_ps(zbr, zbi, zr, zi); fbi = cmuli_ps(zbr, zbi, zr, zi);
            } else {
                far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, _mm256_load_ps(hot[v].far)));
                fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, _mm256_load_ps(hot[v].fai)));
                fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, _mm256_load_ps(hot[v].fbr)));
                fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, _mm256_load_ps(hot[v].fbi)));
            }
            if (cnt > 1 || !is_last_grp) {
                nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
            }
        }
        if (same_bin) {
            for (int32_t k = 1; k < cnt; k++) {
                load8_fab_mdet_bcast_ps(sp_g[k], o0, n_det, det_stride, &zar, &zai, &zbr, &zbi);
                far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far));
                fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai));
                fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr));
                fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi));
                if (k + 1 < cnt || !is_last_grp) {
                    nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
                }
            }
        } else {
            for (int32_t k = 1; k < cnt; k++) {
                load8_fab_mdet_off_ps(sp_g[k], o0, o1, o2, o3, o4, o5, o6, o7, n_det, det_stride, &zar, &zai, &zbr, &zbi);
                far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far));
                fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai));
                fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr));
                fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi));
                if (k + 1 < cnt || !is_last_grp) {
                    nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
                }
            }
        }
        int64_t base = v * 8;
        if (fuse_2f) {
            assemble_2f_add_ps_to_pd8(acc_S + base, far, fai, fbr, fbi, vB2, vA2, vC4);
        } else if (fuse_flush) {
            flush_ps_to_pd8(acc_far + base, far); flush_ps_to_pd8(acc_fai + base, fai);
            flush_ps_to_pd8(acc_fbr + base, fbr); flush_ps_to_pd8(acc_fbi + base, fbi);
        } else {
            _mm256_store_ps(hot[v].far, far); _mm256_store_ps(hot[v].fai, fai);
            _mm256_store_ps(hot[v].fbr, fbr); _mm256_store_ps(hot[v].fbi, fbi);
            _mm256_store_ps(hot[v].zr, zr);   _mm256_store_ps(hot[v].zi, zi);
        }
    }
}

static __attribute__((noinline)) void segcomb_a8_m0_2f(
    const float *sp0, const float *sp1, const float *sp2, const float *sp3,
    const float *sp4, const float *sp5, const float *sp6, const float *sp7,
    const uint32_t *restrict off0_u32, const seg_v8_hot *restrict hot, double *restrict acc_S,
    double B2, double A2, double C4, int64_t v0, int64_t n_vec) {
    const __m256d vB2 = _mm256_set1_pd(B2), vA2 = _mm256_set1_pd(A2), vC4 = _mm256_set1_pd(C4);
    for (int64_t v = v0; v < n_vec; v++) {
        const uint32_t *o = off0_u32 + v * 8;
        const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
        const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
        const __m256 e1r = _mm256_load_ps(hot[v].e1r);
        const __m256 e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far, fai, fbr, fbi, zr = e1r, zi = e1i, zar, zai, zbr, zbi, nzr;
        load8_fab_ps(sp0+o0,sp0+o1,sp0+o2,sp0+o3,sp0+o4,sp0+o5,sp0+o6,sp0+o7,&far,&fai,&fbr,&fbi);
        SEG_LEAF_STEP(sp1); SEG_LEAF_STEP(sp2); SEG_LEAF_STEP(sp3);
        SEG_LEAF_STEP(sp4); SEG_LEAF_STEP(sp5); SEG_LEAF_STEP(sp6); SEG_LEAF_STEP_LAST(sp7);
        assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi, vB2, vA2, vC4);
    }
}

static __attribute__((noinline)) void segcomb_a8_m2_2f(
    const float *sp0, const float *sp1, const float *sp2, const float *sp3,
    const float *sp4, const float *sp5, const float *sp6, const float *sp7,
    const uint32_t *restrict off0_u32, const seg_v8_hot *restrict hot, double *restrict acc_S,
    double B2, double A2, double C4, int64_t v0, int64_t n_vec) {
    const __m256d vB2 = _mm256_set1_pd(B2), vA2 = _mm256_set1_pd(A2), vC4 = _mm256_set1_pd(C4);
    for (int64_t v = v0; v < n_vec; v++) {
        const uint32_t *o = off0_u32 + v * 8;
        const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
        const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
        const __m256 e1r = _mm256_load_ps(hot[v].e1r);
        const __m256 e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far = _mm256_load_ps(hot[v].far), fai = _mm256_load_ps(hot[v].fai);
        __m256 fbr = _mm256_load_ps(hot[v].fbr), fbi = _mm256_load_ps(hot[v].fbi);
        __m256 zr = _mm256_load_ps(hot[v].zr), zi = _mm256_load_ps(hot[v].zi);
        __m256 zar, zai, zbr, zbi, nzr;
        SEG_LEAF_STEP(sp0); SEG_LEAF_STEP(sp1); SEG_LEAF_STEP(sp2); SEG_LEAF_STEP(sp3);
        SEG_LEAF_STEP(sp4); SEG_LEAF_STEP(sp5); SEG_LEAF_STEP(sp6); SEG_LEAF_STEP_LAST(sp7);
        assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi, vB2, vA2, vC4);
    }
}

static __attribute__((noinline)) void segcomb_a8_m2_flush(
    const float *sp0, const float *sp1, const float *sp2, const float *sp3,
    const float *sp4, const float *sp5, const float *sp6, const float *sp7,
    const uint32_t *restrict off0_u32, const seg_v8_hot *restrict hot,
    double *restrict acc_far, double *restrict acc_fai, double *restrict acc_fbr, double *restrict acc_fbi,
    int64_t v0, int64_t n_vec) {
    for (int64_t v = v0; v < n_vec; v++) {
        const uint32_t *o = off0_u32 + v * 8;
        const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
        const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
        const __m256 e1r = _mm256_load_ps(hot[v].e1r);
        const __m256 e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far = _mm256_load_ps(hot[v].far), fai = _mm256_load_ps(hot[v].fai);
        __m256 fbr = _mm256_load_ps(hot[v].fbr), fbi = _mm256_load_ps(hot[v].fbi);
        __m256 zr = _mm256_load_ps(hot[v].zr), zi = _mm256_load_ps(hot[v].zi);
        __m256 zar, zai, zbr, zbi, nzr;
        SEG_LEAF_STEP(sp0); SEG_LEAF_STEP(sp1); SEG_LEAF_STEP(sp2); SEG_LEAF_STEP(sp3);
        SEG_LEAF_STEP(sp4); SEG_LEAF_STEP(sp5); SEG_LEAF_STEP(sp6); SEG_LEAF_STEP_LAST(sp7);
        int64_t base = v * 8;
        flush_ps_to_pd8(acc_far + base, far);
        flush_ps_to_pd8(acc_fai + base, fai);
        flush_ps_to_pd8(acc_fbr + base, fbr);
        flush_ps_to_pd8(acc_fbi + base, fbi);
    }
}

#define SEG_BCAST_LEAF_STEP(SPX) do { \
    const float *_px = (SPX) + o0; \
    zar = _mm256_broadcast_ss(_px + 0); zai = _mm256_broadcast_ss(_px + 1); \
    zbr = _mm256_broadcast_ss(_px + 2); zbi = _mm256_broadcast_ss(_px + 3); \
    far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far)); \
    fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai)); \
    fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr)); \
    fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi)); \
    nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr; \
} while (0)

#define SEG_BCAST_LEAF_LAST(SPX) do { \
    const float *_px = (SPX) + o0; \
    zar = _mm256_broadcast_ss(_px + 0); zai = _mm256_broadcast_ss(_px + 1); \
    zbr = _mm256_broadcast_ss(_px + 2); zbi = _mm256_broadcast_ss(_px + 3); \
    far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far)); \
    fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai)); \
    fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr)); \
    fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi)); \
} while (0)

static __attribute__((noinline)) void segcomb_a8_bcast_leaf(
    const float *sp0, const float *sp1, const float *sp2, const float *sp3,
    const float *sp4, const float *sp5, const float *sp6, const float *sp7,
    const uint32_t *restrict off0_u32, seg_v8_hot *restrict hot, double *restrict acc_S,
    double *restrict acc_far, double *restrict acc_fai, double *restrict acc_fbr, double *restrict acc_fbi,
    double B2, double A2, double C4, int64_t n_vec_1bin,
    int is_first_grp, int is_first_strip, int fuse_2f, int fuse_flush) {
    if (is_first_grp && is_first_strip && !fuse_2f && !fuse_flush) {
        for (int64_t v = 0; v < n_vec_1bin; v++) {
            const uint32_t o0 = off0_u32[v * 8];
            const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
            const float *p0 = sp0 + o0;
            __m256 far = _mm256_broadcast_ss(p0 + 0), fai = _mm256_broadcast_ss(p0 + 1);
            __m256 fbr = _mm256_broadcast_ss(p0 + 2), fbi = _mm256_broadcast_ss(p0 + 3);
            __m256 zr = e1r, zi = e1i, zar, zai, zbr, zbi, nzr;
            SEG_BCAST_LEAF_STEP(sp1); SEG_BCAST_LEAF_STEP(sp2); SEG_BCAST_LEAF_STEP(sp3);
            SEG_BCAST_LEAF_STEP(sp4); SEG_BCAST_LEAF_STEP(sp5); SEG_BCAST_LEAF_STEP(sp6);
            SEG_BCAST_LEAF_STEP(sp7);
            _mm256_store_ps(hot[v].far, far); _mm256_store_ps(hot[v].fai, fai);
            _mm256_store_ps(hot[v].fbr, fbr); _mm256_store_ps(hot[v].fbi, fbi);
            _mm256_store_ps(hot[v].zr, zr);   _mm256_store_ps(hot[v].zi, zi);
        }
        return;
    }
    if (!is_first_grp && !fuse_2f && !fuse_flush) {
        for (int64_t v = 0; v < n_vec_1bin; v++) {
            const uint32_t o0 = off0_u32[v * 8];
            const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
            __m256 far = _mm256_load_ps(hot[v].far), fai = _mm256_load_ps(hot[v].fai);
            __m256 fbr = _mm256_load_ps(hot[v].fbr), fbi = _mm256_load_ps(hot[v].fbi);
            __m256 zr = _mm256_load_ps(hot[v].zr), zi = _mm256_load_ps(hot[v].zi);
            __m256 zar, zai, zbr, zbi, nzr;
            SEG_BCAST_LEAF_STEP(sp0); SEG_BCAST_LEAF_STEP(sp1); SEG_BCAST_LEAF_STEP(sp2); SEG_BCAST_LEAF_STEP(sp3);
            SEG_BCAST_LEAF_STEP(sp4); SEG_BCAST_LEAF_STEP(sp5); SEG_BCAST_LEAF_STEP(sp6); SEG_BCAST_LEAF_STEP(sp7);
            _mm256_store_ps(hot[v].far, far); _mm256_store_ps(hot[v].fai, fai);
            _mm256_store_ps(hot[v].fbr, fbr); _mm256_store_ps(hot[v].fbi, fbi);
            _mm256_store_ps(hot[v].zr, zr);   _mm256_store_ps(hot[v].zi, zi);
        }
        return;
    }
    for (int64_t v = 0; v < n_vec_1bin; v++) {
        const uint32_t o0 = off0_u32[v * 8];
        const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
        const float *p0 = sp0 + o0;
        __m256 far, fai, fbr, fbi, zr, zi, nzr;
        __m256 zar = _mm256_broadcast_ss(p0 + 0), zai = _mm256_broadcast_ss(p0 + 1);
        __m256 zbr = _mm256_broadcast_ss(p0 + 2), zbi = _mm256_broadcast_ss(p0 + 3);
        if (is_first_grp && is_first_strip) {
            far = zar; fai = zai; fbr = zbr; fbi = zbi;
            zr = e1r; zi = e1i;
        } else {
            zr = _mm256_load_ps(hot[v].zr); zi = _mm256_load_ps(hot[v].zi);
            if (is_first_grp) {
                far = cmulr_ps(zar, zai, zr, zi); fai = cmuli_ps(zar, zai, zr, zi);
                fbr = cmulr_ps(zbr, zbi, zr, zi); fbi = cmuli_ps(zbr, zbi, zr, zi);
            } else {
                far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, _mm256_load_ps(hot[v].far)));
                fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, _mm256_load_ps(hot[v].fai)));
                fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, _mm256_load_ps(hot[v].fbr)));
                fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, _mm256_load_ps(hot[v].fbi)));
            }
            nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
        }
        SEG_BCAST_LEAF_STEP(sp1); SEG_BCAST_LEAF_STEP(sp2); SEG_BCAST_LEAF_STEP(sp3);
        SEG_BCAST_LEAF_STEP(sp4); SEG_BCAST_LEAF_STEP(sp5); SEG_BCAST_LEAF_STEP(sp6);
        SEG_BCAST_LEAF_LAST(sp7);
        if (fuse_2f) {
            assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        } else if (fuse_flush) {
            int64_t base = v * 8;
            flush_ps_to_pd8(acc_far + base, far);
            flush_ps_to_pd8(acc_fai + base, fai);
            flush_ps_to_pd8(acc_fbr + base, fbr);
            flush_ps_to_pd8(acc_fbi + base, fbi);
        } else {
            _mm256_store_ps(hot[v].far, far); _mm256_store_ps(hot[v].fai, fai);
            _mm256_store_ps(hot[v].fbr, fbr); _mm256_store_ps(hot[v].fbi, fbi);
            _mm256_store_ps(hot[v].zr, cmulr_ps(zr, zi, e1r, e1i));
            _mm256_store_ps(hot[v].zi, cmuli_ps(zr, zi, e1r, e1i));
        }
    }
}

static __attribute__((noinline)) void segcomb_ak_bcast_leaf(
    const float *const sp_g[7], int32_t cnt, const uint32_t *restrict off0_u32,
    const seg_v8_hot *restrict hot, double *restrict acc_S,
    double *restrict acc_far, double *restrict acc_fai, double *restrict acc_fbr, double *restrict acc_fbi,
    double B2, double A2, double C4, int64_t n_vec_1bin,
    int is_first_grp, int is_first_strip, int fuse_2f) {
    const float *sp0 = sp_g[0];
    if (fuse_2f && is_first_grp && is_first_strip && cnt == 3) {
        const float *sp1 = sp_g[1], *sp2 = sp_g[2];
        for (int64_t v = 0; v < n_vec_1bin; v++) {
            const uint32_t o0 = off0_u32[v * 8];
            const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
            const float *p0 = sp0 + o0;
            __m256 far = _mm256_broadcast_ss(p0 + 0), fai = _mm256_broadcast_ss(p0 + 1);
            __m256 fbr = _mm256_broadcast_ss(p0 + 2), fbi = _mm256_broadcast_ss(p0 + 3);
            __m256 zr = e1r, zi = e1i, zar, zai, zbr, zbi, nzr;
            SEG_BCAST_LEAF_STEP(sp1);
            SEG_BCAST_LEAF_LAST(sp2);
            assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        }
        return;
    }
    if (fuse_2f && !is_first_grp && cnt == 4) {
        const float *sp1 = sp_g[1], *sp2 = sp_g[2], *sp3 = sp_g[3];
        for (int64_t v = 0; v < n_vec_1bin; v++) {
            const uint32_t o0 = off0_u32[v * 8];
            const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
            __m256 far = _mm256_load_ps(hot[v].far), fai = _mm256_load_ps(hot[v].fai);
            __m256 fbr = _mm256_load_ps(hot[v].fbr), fbi = _mm256_load_ps(hot[v].fbi);
            __m256 zr = _mm256_load_ps(hot[v].zr), zi = _mm256_load_ps(hot[v].zi);
            __m256 zar, zai, zbr, zbi, nzr;
            SEG_BCAST_LEAF_STEP(sp0); SEG_BCAST_LEAF_STEP(sp1);
            SEG_BCAST_LEAF_STEP(sp2); SEG_BCAST_LEAF_LAST(sp3);
            assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        }
        return;
    }
    if (fuse_2f && is_first_grp && is_first_strip && cnt == 4) {
        const float *sp1 = sp_g[1], *sp2 = sp_g[2], *sp3 = sp_g[3];
        for (int64_t v = 0; v < n_vec_1bin; v++) {
            const uint32_t o0 = off0_u32[v * 8];
            const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
            const float *p0 = sp0 + o0;
            __m256 far = _mm256_broadcast_ss(p0 + 0), fai = _mm256_broadcast_ss(p0 + 1);
            __m256 fbr = _mm256_broadcast_ss(p0 + 2), fbi = _mm256_broadcast_ss(p0 + 3);
            __m256 zr = e1r, zi = e1i, zar, zai, zbr, zbi, nzr;
            SEG_BCAST_LEAF_STEP(sp1); SEG_BCAST_LEAF_STEP(sp2); SEG_BCAST_LEAF_LAST(sp3);
            assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        }
        return;
    }
    if (fuse_2f && is_first_grp && is_first_strip && cnt == 6) {
        const float *sp1 = sp_g[1], *sp2 = sp_g[2], *sp3 = sp_g[3], *sp4 = sp_g[4], *sp5 = sp_g[5];
        for (int64_t v = 0; v < n_vec_1bin; v++) {
            const uint32_t o0 = off0_u32[v * 8];
            const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
            const float *p0 = sp0 + o0;
            __m256 far = _mm256_broadcast_ss(p0 + 0), fai = _mm256_broadcast_ss(p0 + 1);
            __m256 fbr = _mm256_broadcast_ss(p0 + 2), fbi = _mm256_broadcast_ss(p0 + 3);
            __m256 zr = e1r, zi = e1i, zar, zai, zbr, zbi, nzr;
            SEG_BCAST_LEAF_STEP(sp1); SEG_BCAST_LEAF_STEP(sp2); SEG_BCAST_LEAF_STEP(sp3);
            SEG_BCAST_LEAF_STEP(sp4); SEG_BCAST_LEAF_LAST(sp5);
            assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        }
        return;
    }
    for (int64_t v = 0; v < n_vec_1bin; v++) {
        const uint32_t o0 = off0_u32[v * 8];
        const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
        const float *p0 = sp0 + o0;
        __m256 far, fai, fbr, fbi, zr, zi, nzr;
        __m256 zar = _mm256_broadcast_ss(p0 + 0), zai = _mm256_broadcast_ss(p0 + 1);
        __m256 zbr = _mm256_broadcast_ss(p0 + 2), zbi = _mm256_broadcast_ss(p0 + 3);
        if (is_first_grp && is_first_strip) {
            far = zar; fai = zai; fbr = zbr; fbi = zbi;
            zr = e1r; zi = e1i;
        } else {
            zr = _mm256_load_ps(hot[v].zr); zi = _mm256_load_ps(hot[v].zi);
            if (is_first_grp) {
                far = cmulr_ps(zar, zai, zr, zi); fai = cmuli_ps(zar, zai, zr, zi);
                fbr = cmulr_ps(zbr, zbi, zr, zi); fbi = cmuli_ps(zbr, zbi, zr, zi);
            } else {
                far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, _mm256_load_ps(hot[v].far)));
                fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, _mm256_load_ps(hot[v].fai)));
                fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, _mm256_load_ps(hot[v].fbr)));
                fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, _mm256_load_ps(hot[v].fbi)));
            }
            if (cnt > 1) {
                nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
            }
        }
        if (cnt > 1) {
            for (int32_t k = 1; k < cnt - 1; k++) {
                SEG_BCAST_LEAF_STEP(sp_g[k]);
            }
            SEG_BCAST_LEAF_LAST(sp_g[cnt - 1]);
        }
        if (fuse_2f) {
            assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        } else {
            int64_t base = v * 8;
            flush_ps_to_pd8(acc_far + base, far);
            flush_ps_to_pd8(acc_fai + base, fai);
            flush_ps_to_pd8(acc_fbr + base, fbr);
            flush_ps_to_pd8(acc_fbi + base, fbi);
        }
    }
}

static __attribute__((noinline)) void segcomb_ak_gen_leaf(
    const float *const sp_g[7], int32_t cnt, const uint32_t *restrict off0_u32,
    const seg_v8_hot *restrict hot, double *restrict acc_S,
    double *restrict acc_far, double *restrict acc_fai, double *restrict acc_fbr, double *restrict acc_fbi,
    double B2, double A2, double C4, int64_t v0, int64_t n_vec,
    int is_first_grp, int is_first_strip, int fuse_2f, int do_pf) {
    const float *sp0 = sp_g[0];
    if (!do_pf && fuse_2f && is_first_grp && is_first_strip && cnt == 3) {
        const float *sp1 = sp_g[1], *sp2 = sp_g[2];
        for (int64_t v = v0; v < n_vec; v++) {
            const uint32_t *o = off0_u32 + v * 8;
            const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
            const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
            const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
            __m256 far, fai, fbr, fbi, zr = e1r, zi = e1i, zar, zai, zbr, zbi, nzr;
            load8_fab_ps(sp0+o0, sp0+o1, sp0+o2, sp0+o3, sp0+o4, sp0+o5, sp0+o6, sp0+o7, &far, &fai, &fbr, &fbi);
            SEG_LEAF_STEP(sp1);
            SEG_LEAF_STEP_LAST(sp2);
            assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        }
        return;
    }
    if (!do_pf && fuse_2f && !is_first_grp && cnt == 4) {
        const float *sp1 = sp_g[1], *sp2 = sp_g[2], *sp3 = sp_g[3];
        for (int64_t v = v0; v < n_vec; v++) {
            const uint32_t *o = off0_u32 + v * 8;
            const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
            const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
            const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
            __m256 far = _mm256_load_ps(hot[v].far), fai = _mm256_load_ps(hot[v].fai);
            __m256 fbr = _mm256_load_ps(hot[v].fbr), fbi = _mm256_load_ps(hot[v].fbi);
            __m256 zr = _mm256_load_ps(hot[v].zr), zi = _mm256_load_ps(hot[v].zi);
            __m256 zar, zai, zbr, zbi, nzr;
            SEG_LEAF_STEP(sp0); SEG_LEAF_STEP(sp1); SEG_LEAF_STEP(sp2); SEG_LEAF_STEP_LAST(sp3);
            assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        }
        return;
    }
    if (!do_pf && fuse_2f && is_first_grp && is_first_strip && cnt == 4) {
        const float *sp1 = sp_g[1], *sp2 = sp_g[2], *sp3 = sp_g[3];
        for (int64_t v = v0; v < n_vec; v++) {
            const uint32_t *o = off0_u32 + v * 8;
            const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
            const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
            const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
            __m256 far, fai, fbr, fbi, zr = e1r, zi = e1i, zar, zai, zbr, zbi, nzr;
            load8_fab_ps(sp0+o0, sp0+o1, sp0+o2, sp0+o3, sp0+o4, sp0+o5, sp0+o6, sp0+o7, &far, &fai, &fbr, &fbi);
            SEG_LEAF_STEP(sp1); SEG_LEAF_STEP(sp2); SEG_LEAF_STEP_LAST(sp3);
            assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        }
        return;
    }
    if (!do_pf && fuse_2f && is_first_grp && is_first_strip && cnt == 6) {
        const float *sp1 = sp_g[1], *sp2 = sp_g[2], *sp3 = sp_g[3], *sp4 = sp_g[4], *sp5 = sp_g[5];
        for (int64_t v = v0; v < n_vec; v++) {
            const uint32_t *o = off0_u32 + v * 8;
            const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
            const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
            const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
            __m256 far, fai, fbr, fbi, zr = e1r, zi = e1i, zar, zai, zbr, zbi, nzr;
            load8_fab_ps(sp0+o0, sp0+o1, sp0+o2, sp0+o3, sp0+o4, sp0+o5, sp0+o6, sp0+o7, &far, &fai, &fbr, &fbi);
            SEG_LEAF_STEP(sp1); SEG_LEAF_STEP(sp2); SEG_LEAF_STEP(sp3);
            SEG_LEAF_STEP(sp4); SEG_LEAF_STEP_LAST(sp5);
            assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        }
        return;
    }
    for (int64_t v = v0; v < n_vec; v++) {
        if (do_pf && v + 4 < n_vec) {
            uint32_t opf = off0_u32[(v + 4) * 8];
            for (int32_t k = 0; k < cnt; k++) _mm_prefetch((const char *)(sp_g[k] + opf), _MM_HINT_T0);
        }
        const uint32_t *o = off0_u32 + v * 8;
        const uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
        const uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
        const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far, fai, fbr, fbi, zr, zi, zar, zai, zbr, zbi, nzr;
        load8_fab_ps(sp0+o0, sp0+o1, sp0+o2, sp0+o3, sp0+o4, sp0+o5, sp0+o6, sp0+o7, &zar, &zai, &zbr, &zbi);
        if (is_first_grp && is_first_strip) {
            far = zar; fai = zai; fbr = zbr; fbi = zbi;
            zr = e1r; zi = e1i;
        } else {
            zr = _mm256_load_ps(hot[v].zr); zi = _mm256_load_ps(hot[v].zi);
            if (is_first_grp) {
                far = cmulr_ps(zar, zai, zr, zi); fai = cmuli_ps(zar, zai, zr, zi);
                fbr = cmulr_ps(zbr, zbi, zr, zi); fbi = cmuli_ps(zbr, zbi, zr, zi);
            } else {
                far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, _mm256_load_ps(hot[v].far)));
                fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, _mm256_load_ps(hot[v].fai)));
                fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, _mm256_load_ps(hot[v].fbr)));
                fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, _mm256_load_ps(hot[v].fbi)));
            }
            if (cnt > 1) {
                nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
            }
        }
        if (cnt > 1) {
            for (int32_t k = 1; k < cnt - 1; k++) {
                SEG_LEAF_STEP(sp_g[k]);
            }
            SEG_LEAF_STEP_LAST(sp_g[cnt - 1]);
        }
        if (fuse_2f) {
            assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        } else {
            int64_t base = v * 8;
            flush_ps_to_pd8(acc_far + base, far);
            flush_ps_to_pd8(acc_fai + base, fai);
            flush_ps_to_pd8(acc_fbr + base, fbr);
            flush_ps_to_pd8(acc_fbi + base, fbi);
        }
    }
}

static __attribute__((noinline)) void segcomb_a8_dense_leaf(
    const float *sp0, const float *sp1, const float *sp2, const float *sp3,
    const float *sp4, const float *sp5, const float *sp6, const float *sp7,
    const uint32_t *restrict off0_u32, seg_v8_hot *restrict hot, double *restrict acc_S,
    double *restrict acc_far, double *restrict acc_fai, double *restrict acc_fbr, double *restrict acc_fbi,
    double B2, double A2, double C4, int64_t v0, int64_t n_vec,
    int is_first_grp, int is_first_strip, int fuse_2f, int fuse_flush, int do_pf) {
    for (int64_t v = v0; v < n_vec; v++) {
        if (do_pf && v + 4 < n_vec) {
            uint32_t opf = off0_u32[(v + 4) * 8];
            _mm_prefetch((const char *)(sp0 + opf), _MM_HINT_T0);
            _mm_prefetch((const char *)(sp1 + opf), _MM_HINT_T0);
            _mm_prefetch((const char *)(sp2 + opf), _MM_HINT_T0);
            _mm_prefetch((const char *)(sp3 + opf), _MM_HINT_T0);
            _mm_prefetch((const char *)(sp4 + opf), _MM_HINT_T0);
            _mm_prefetch((const char *)(sp5 + opf), _MM_HINT_T0);
            _mm_prefetch((const char *)(sp6 + opf), _MM_HINT_T0);
            _mm_prefetch((const char *)(sp7 + opf), _MM_HINT_T0);
        }
        const uint32_t *o = off0_u32 + v * 8;
        const uint32_t o0 = o[0], o7 = o[7];
        const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far, fai, fbr, fbi, zr, zi, zar, zai, zbr, zbi, nzr;
        if (o0 == o7) {
            const float *p0 = sp0 + o0;
            zar = _mm256_broadcast_ss(p0 + 0); zai = _mm256_broadcast_ss(p0 + 1);
            zbr = _mm256_broadcast_ss(p0 + 2); zbi = _mm256_broadcast_ss(p0 + 3);
            if (is_first_grp && is_first_strip) {
                far = zar; fai = zai; fbr = zbr; fbi = zbi;
                zr = e1r; zi = e1i;
            } else {
                zr = _mm256_load_ps(hot[v].zr); zi = _mm256_load_ps(hot[v].zi);
                if (is_first_grp) {
                    far = cmulr_ps(zar, zai, zr, zi); fai = cmuli_ps(zar, zai, zr, zi);
                    fbr = cmulr_ps(zbr, zbi, zr, zi); fbi = cmuli_ps(zbr, zbi, zr, zi);
                } else {
                    far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, _mm256_load_ps(hot[v].far)));
                    fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, _mm256_load_ps(hot[v].fai)));
                    fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, _mm256_load_ps(hot[v].fbr)));
                    fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, _mm256_load_ps(hot[v].fbi)));
                }
                nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
            }
            SEG_BCAST_LEAF_STEP(sp1); SEG_BCAST_LEAF_STEP(sp2); SEG_BCAST_LEAF_STEP(sp3);
            SEG_BCAST_LEAF_STEP(sp4); SEG_BCAST_LEAF_STEP(sp5); SEG_BCAST_LEAF_STEP(sp6);
            SEG_BCAST_LEAF_LAST(sp7);
        } else if (o0 == o[3] && o[4] == o7) {
            #define LOAD_2BIN_D(SPX) do { \
                __m256 _v2 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps((SPX) + o0)), _mm_loadu_ps((SPX) + o7), 1); \
                zar = _mm256_permute_ps(_v2, 0x00); zai = _mm256_permute_ps(_v2, 0x55); \
                zbr = _mm256_permute_ps(_v2, 0xAA); zbi = _mm256_permute_ps(_v2, 0xFF); \
            } while (0)
            LOAD_2BIN_D(sp0);
            if (is_first_grp && is_first_strip) {
                far = zar; fai = zai; fbr = zbr; fbi = zbi;
                zr = e1r; zi = e1i;
            } else {
                zr = _mm256_load_ps(hot[v].zr); zi = _mm256_load_ps(hot[v].zi);
                if (is_first_grp) {
                    far = cmulr_ps(zar, zai, zr, zi); fai = cmuli_ps(zar, zai, zr, zi);
                    fbr = cmulr_ps(zbr, zbi, zr, zi); fbi = cmuli_ps(zbr, zbi, zr, zi);
                } else {
                    far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, _mm256_load_ps(hot[v].far)));
                    fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, _mm256_load_ps(hot[v].fai)));
                    fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, _mm256_load_ps(hot[v].fbr)));
                    fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, _mm256_load_ps(hot[v].fbi)));
                }
                nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
            }
            #define SEG_STEP_2BIN_D(SPX) do { \
                LOAD_2BIN_D(SPX); \
                far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far)); \
                fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai)); \
                fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr)); \
                fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi)); \
                nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr; \
            } while (0)
            SEG_STEP_2BIN_D(sp1); SEG_STEP_2BIN_D(sp2); SEG_STEP_2BIN_D(sp3);
            SEG_STEP_2BIN_D(sp4); SEG_STEP_2BIN_D(sp5); SEG_STEP_2BIN_D(sp6);
            #undef SEG_STEP_2BIN_D
            LOAD_2BIN_D(sp7);
            #undef LOAD_2BIN_D
            far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far));
            fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai));
            fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr));
            fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi));
        } else if (o7 == o0 + 4u) {
            const __m256 m_hi = _mm256_castsi256_ps(_mm256_cmpeq_epi32(
                _mm256_loadu_si256((const __m256i *)o), _mm256_set1_epi32((int32_t)o7)));
            #define LOAD_2ADJ_D(SPX) do { \
                const float *_pa = (SPX) + o0; \
                zar = _mm256_blendv_ps(_mm256_broadcast_ss(_pa + 0), _mm256_broadcast_ss(_pa + 4), m_hi); \
                zai = _mm256_blendv_ps(_mm256_broadcast_ss(_pa + 1), _mm256_broadcast_ss(_pa + 5), m_hi); \
                zbr = _mm256_blendv_ps(_mm256_broadcast_ss(_pa + 2), _mm256_broadcast_ss(_pa + 6), m_hi); \
                zbi = _mm256_blendv_ps(_mm256_broadcast_ss(_pa + 3), _mm256_broadcast_ss(_pa + 7), m_hi); \
            } while (0)
            LOAD_2ADJ_D(sp0);
            if (is_first_grp && is_first_strip) {
                far = zar; fai = zai; fbr = zbr; fbi = zbi;
                zr = e1r; zi = e1i;
            } else {
                zr = _mm256_load_ps(hot[v].zr); zi = _mm256_load_ps(hot[v].zi);
                if (is_first_grp) {
                    far = cmulr_ps(zar, zai, zr, zi); fai = cmuli_ps(zar, zai, zr, zi);
                    fbr = cmulr_ps(zbr, zbi, zr, zi); fbi = cmuli_ps(zbr, zbi, zr, zi);
                } else {
                    far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, _mm256_load_ps(hot[v].far)));
                    fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, _mm256_load_ps(hot[v].fai)));
                    fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, _mm256_load_ps(hot[v].fbr)));
                    fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, _mm256_load_ps(hot[v].fbi)));
                }
                nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
            }
            #define SEG_STEP_2ADJ_D(SPX) do { \
                LOAD_2ADJ_D(SPX); \
                far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far)); \
                fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai)); \
                fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr)); \
                fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi)); \
                nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr; \
            } while (0)
            SEG_STEP_2ADJ_D(sp1); SEG_STEP_2ADJ_D(sp2); SEG_STEP_2ADJ_D(sp3);
            SEG_STEP_2ADJ_D(sp4); SEG_STEP_2ADJ_D(sp5); SEG_STEP_2ADJ_D(sp6);
            #undef SEG_STEP_2ADJ_D
            LOAD_2ADJ_D(sp7);
            #undef LOAD_2ADJ_D
            far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far));
            fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai));
            fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr));
            fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi));
        } else {
            const uint32_t o1 = o[1], o2 = o[2], o3 = o[3];
            const uint32_t o4 = o[4], o5 = o[5], o6 = o[6];
            load8_fab_ps(sp0+o0, sp0+o1, sp0+o2, sp0+o3, sp0+o4, sp0+o5, sp0+o6, sp0+o7, &zar, &zai, &zbr, &zbi);
            if (is_first_grp && is_first_strip) {
                far = zar; fai = zai; fbr = zbr; fbi = zbi;
                zr = e1r; zi = e1i;
            } else {
                zr = _mm256_load_ps(hot[v].zr); zi = _mm256_load_ps(hot[v].zi);
                if (is_first_grp) {
                    far = cmulr_ps(zar, zai, zr, zi); fai = cmuli_ps(zar, zai, zr, zi);
                    fbr = cmulr_ps(zbr, zbi, zr, zi); fbi = cmuli_ps(zbr, zbi, zr, zi);
                } else {
                    far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, _mm256_load_ps(hot[v].far)));
                    fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, _mm256_load_ps(hot[v].fai)));
                    fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, _mm256_load_ps(hot[v].fbr)));
                    fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, _mm256_load_ps(hot[v].fbi)));
                }
                nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
            }
            SEG_LEAF_STEP(sp1); SEG_LEAF_STEP(sp2); SEG_LEAF_STEP(sp3);
            SEG_LEAF_STEP(sp4); SEG_LEAF_STEP(sp5); SEG_LEAF_STEP(sp6);
            SEG_LEAF_STEP_LAST(sp7);
        }
        if (fuse_2f) {
            assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        } else if (fuse_flush) {
            int64_t base = v * 8;
            flush_ps_to_pd8(acc_far + base, far);
            flush_ps_to_pd8(acc_fai + base, fai);
            flush_ps_to_pd8(acc_fbr + base, fbr);
            flush_ps_to_pd8(acc_fbi + base, fbi);
        } else {
            _mm256_store_ps(hot[v].far, far); _mm256_store_ps(hot[v].fai, fai);
            _mm256_store_ps(hot[v].fbr, fbr); _mm256_store_ps(hot[v].fbi, fbi);
            _mm256_store_ps(hot[v].zr, cmulr_ps(zr, zi, e1r, e1i));
            _mm256_store_ps(hot[v].zi, cmuli_ps(zr, zi, e1r, e1i));
        }
    }
}

static __attribute__((noinline)) void segcomb_ak_dense_leaf(
    const float *const sp_g[7], int32_t cnt, const uint32_t *restrict off0_u32,
    const seg_v8_hot *restrict hot, double *restrict acc_S,
    double *restrict acc_far, double *restrict acc_fai, double *restrict acc_fbr, double *restrict acc_fbi,
    double B2, double A2, double C4, int64_t v0, int64_t n_vec,
    int is_first_grp, int is_first_strip, int fuse_2f, int do_pf) {
    const float *sp0 = sp_g[0];
    for (int64_t v = v0; v < n_vec; v++) {
        if (do_pf && v + 4 < n_vec) {
            uint32_t opf = off0_u32[(v + 4) * 8];
            for (int32_t k = 0; k < cnt; k++) _mm_prefetch((const char *)(sp_g[k] + opf), _MM_HINT_T0);
        }
        const uint32_t *o = off0_u32 + v * 8;
        const uint32_t o0 = o[0], o7 = o[7];
        const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far, fai, fbr, fbi, zr, zi, zar, zai, zbr, zbi, nzr;
        if (o0 == o7) {
            const float *p0 = sp0 + o0;
            zar = _mm256_broadcast_ss(p0 + 0); zai = _mm256_broadcast_ss(p0 + 1);
            zbr = _mm256_broadcast_ss(p0 + 2); zbi = _mm256_broadcast_ss(p0 + 3);
            if (is_first_grp && is_first_strip) {
                far = zar; fai = zai; fbr = zbr; fbi = zbi;
                zr = e1r; zi = e1i;
            } else {
                zr = _mm256_load_ps(hot[v].zr); zi = _mm256_load_ps(hot[v].zi);
                if (is_first_grp) {
                    far = cmulr_ps(zar, zai, zr, zi); fai = cmuli_ps(zar, zai, zr, zi);
                    fbr = cmulr_ps(zbr, zbi, zr, zi); fbi = cmuli_ps(zbr, zbi, zr, zi);
                } else {
                    far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, _mm256_load_ps(hot[v].far)));
                    fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, _mm256_load_ps(hot[v].fai)));
                    fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, _mm256_load_ps(hot[v].fbr)));
                    fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, _mm256_load_ps(hot[v].fbi)));
                }
                if (cnt > 1) { nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr; }
            }
            if (cnt > 1) {
                for (int32_t k = 1; k < cnt - 1; k++) SEG_BCAST_LEAF_STEP(sp_g[k]);
                SEG_BCAST_LEAF_LAST(sp_g[cnt - 1]);
            }
        } else if (o7 == o0 + 4u) {
            const __m256 m_hi = _mm256_castsi256_ps(_mm256_cmpeq_epi32(
                _mm256_loadu_si256((const __m256i *)o), _mm256_set1_epi32((int32_t)o7)));
            const float *p0 = sp0 + o0;
            zar = _mm256_blendv_ps(_mm256_broadcast_ss(p0 + 0), _mm256_broadcast_ss(p0 + 4), m_hi);
            zai = _mm256_blendv_ps(_mm256_broadcast_ss(p0 + 1), _mm256_broadcast_ss(p0 + 5), m_hi);
            zbr = _mm256_blendv_ps(_mm256_broadcast_ss(p0 + 2), _mm256_broadcast_ss(p0 + 6), m_hi);
            zbi = _mm256_blendv_ps(_mm256_broadcast_ss(p0 + 3), _mm256_broadcast_ss(p0 + 7), m_hi);
            if (is_first_grp && is_first_strip) {
                far = zar; fai = zai; fbr = zbr; fbi = zbi;
                zr = e1r; zi = e1i;
            } else {
                zr = _mm256_load_ps(hot[v].zr); zi = _mm256_load_ps(hot[v].zi);
                if (is_first_grp) {
                    far = cmulr_ps(zar, zai, zr, zi); fai = cmuli_ps(zar, zai, zr, zi);
                    fbr = cmulr_ps(zbr, zbi, zr, zi); fbi = cmuli_ps(zbr, zbi, zr, zi);
                } else {
                    far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, _mm256_load_ps(hot[v].far)));
                    fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, _mm256_load_ps(hot[v].fai)));
                    fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, _mm256_load_ps(hot[v].fbr)));
                    fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, _mm256_load_ps(hot[v].fbi)));
                }
                if (cnt > 1) { nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr; }
            }
            if (cnt > 1) {
                for (int32_t k = 1; k < cnt - 1; k++) {
                    const float *px = sp_g[k] + o0;
                    zar = _mm256_blendv_ps(_mm256_broadcast_ss(px + 0), _mm256_broadcast_ss(px + 4), m_hi);
                    zai = _mm256_blendv_ps(_mm256_broadcast_ss(px + 1), _mm256_broadcast_ss(px + 5), m_hi);
                    zbr = _mm256_blendv_ps(_mm256_broadcast_ss(px + 2), _mm256_broadcast_ss(px + 6), m_hi);
                    zbi = _mm256_blendv_ps(_mm256_broadcast_ss(px + 3), _mm256_broadcast_ss(px + 7), m_hi);
                    far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far));
                    fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai));
                    fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr));
                    fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi));
                    nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
                }
                const float *px = sp_g[cnt - 1] + o0;
                zar = _mm256_blendv_ps(_mm256_broadcast_ss(px + 0), _mm256_broadcast_ss(px + 4), m_hi);
                zai = _mm256_blendv_ps(_mm256_broadcast_ss(px + 1), _mm256_broadcast_ss(px + 5), m_hi);
                zbr = _mm256_blendv_ps(_mm256_broadcast_ss(px + 2), _mm256_broadcast_ss(px + 6), m_hi);
                zbi = _mm256_blendv_ps(_mm256_broadcast_ss(px + 3), _mm256_broadcast_ss(px + 7), m_hi);
                far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far));
                fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai));
                fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr));
                fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi));
            }
        } else {
            const uint32_t o1 = o[1], o2 = o[2], o3 = o[3];
            const uint32_t o4 = o[4], o5 = o[5], o6 = o[6];
            load8_fab_ps(sp0+o0, sp0+o1, sp0+o2, sp0+o3, sp0+o4, sp0+o5, sp0+o6, sp0+o7, &zar, &zai, &zbr, &zbi);
            if (is_first_grp && is_first_strip) {
                far = zar; fai = zai; fbr = zbr; fbi = zbi;
                zr = e1r; zi = e1i;
            } else {
                zr = _mm256_load_ps(hot[v].zr); zi = _mm256_load_ps(hot[v].zi);
                if (is_first_grp) {
                    far = cmulr_ps(zar, zai, zr, zi); fai = cmuli_ps(zar, zai, zr, zi);
                    fbr = cmulr_ps(zbr, zbi, zr, zi); fbi = cmuli_ps(zbr, zbi, zr, zi);
                } else {
                    far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, _mm256_load_ps(hot[v].far)));
                    fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, _mm256_load_ps(hot[v].fai)));
                    fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, _mm256_load_ps(hot[v].fbr)));
                    fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, _mm256_load_ps(hot[v].fbi)));
                }
                if (cnt > 1) { nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr; }
            }
            if (cnt > 1) {
                for (int32_t k = 1; k < cnt - 1; k++) SEG_LEAF_STEP(sp_g[k]);
                SEG_LEAF_STEP_LAST(sp_g[cnt - 1]);
            }
        }
        if (fuse_2f) {
            assemble_2f_add_ps_to_pd8(acc_S + v * 8, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        } else {
            int64_t base = v * 8;
            flush_ps_to_pd8(acc_far + base, far);
            flush_ps_to_pd8(acc_fai + base, fai);
            flush_ps_to_pd8(acc_fbr + base, fbr);
            flush_ps_to_pd8(acc_fbi + base, fbi);
        }
    }
}

static __attribute__((noinline)) void segcomb_mode1_4seg_leaf(
    const float *sp0, const float *sp1, const float *sp2, const float *sp3,
    double t0, double t1, double t2, double t3,
    double p0, double p1, double p2, double p3,
    const double *restrict fi_c, const double *restrict fdi_c, const size_t *restrict col_off_c,
    seg_v8_hot *restrict hot, const seg_v8_hi *restrict hi, double *restrict acc_S,
    double B2, double A2, double C4, int64_t n_vec, int is_last_grp, int fuse_2f) {
    for (int64_t v = 0; v < n_vec; v++) {
        int64_t base = v * 8;
        const size_t *co = col_off_c + base;
        __m256d fi0 = _mm256_load_pd(fi_c + base + 0), fi1 = _mm256_load_pd(fi_c + base + 4);
        __m256d fd0 = _mm256_load_pd(fdi_c + base + 0), fd1 = _mm256_load_pd(fdi_c + base + 4);
        __m256 far = _mm256_load_ps(hot[v].far), fai = _mm256_load_ps(hot[v].fai);
        __m256 fbr = _mm256_load_ps(hot[v].fbr), fbi = _mm256_load_ps(hot[v].fbi);
        __m256 zr  = _mm256_load_ps(hot[v].zr),  zi  = _mm256_load_ps(hot[v].zi);
        __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
        __m256 e2r = _mm256_load_ps(hi[v].e2r),  e2i = _mm256_load_ps(hi[v].e2i);
        int32_t b8[8];
        __m256 zar, zai, zbr, zbi, nzr, nzi, ne1r, ne1i;

        #define M1_LEAF_STEP(SP, TS, PS, ADV) do { \
            __m256d _vt = _mm256_set1_pd((TS)), _vp = _mm256_set1_pd((PS)); \
            _mm_storeu_si128((__m128i *)(b8 + 0), _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fd0, _vt, fi0)), _vp))); \
            _mm_storeu_si128((__m128i *)(b8 + 4), _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fd1, _vt, fi1)), _vp))); \
            load8_fab_ps((SP) + co[0] + (size_t)b8[0] * 4u, (SP) + co[1] + (size_t)b8[1] * 4u, \
                         (SP) + co[2] + (size_t)b8[2] * 4u, (SP) + co[3] + (size_t)b8[3] * 4u, \
                         (SP) + co[4] + (size_t)b8[4] * 4u, (SP) + co[5] + (size_t)b8[5] * 4u, \
                         (SP) + co[6] + (size_t)b8[6] * 4u, (SP) + co[7] + (size_t)b8[7] * 4u, \
                         &zar, &zai, &zbr, &zbi); \
            far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far)); \
            fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai)); \
            fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr)); \
            fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi)); \
            if (ADV) { \
                nzr = cmulr_ps(zr, zi, e1r, e1i); nzi = cmuli_ps(zr, zi, e1r, e1i); \
                ne1r = cmulr_ps(e1r, e1i, e2r, e2i); ne1i = cmuli_ps(e1r, e1i, e2r, e2i); \
                zr = nzr; zi = nzi; e1r = ne1r; e1i = ne1i; \
            } \
        } while (0)

        M1_LEAF_STEP(sp0, t0, p0, 1);
        M1_LEAF_STEP(sp1, t1, p1, 1);
        M1_LEAF_STEP(sp2, t2, p2, 1);
        M1_LEAF_STEP(sp3, t3, p3, !is_last_grp);
        #undef M1_LEAF_STEP

        if (fuse_2f) {
            assemble_2f_add_ps_to_pd8(acc_S + base, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        } else {
            _mm256_store_ps(hot[v].far, far); _mm256_store_ps(hot[v].fai, fai);
            _mm256_store_ps(hot[v].fbr, fbr); _mm256_store_ps(hot[v].fbi, fbi);
            if (!is_last_grp) {
                _mm256_store_ps(hot[v].zr, zr);   _mm256_store_ps(hot[v].zi, zi);
                _mm256_store_ps(hot[v].e1r, e1r); _mm256_store_ps(hot[v].e1i, e1i);
            }
        }
    }
}

static __attribute__((noinline)) void segcomb_mode2_2seg_leaf(
    const float *sp0, const float *sp1, int32_t cnt,
    double t0s, double t1s, double p0, double p1,
    const double *restrict fi_c, const double *restrict fdi_c, const double *restrict fddi_c,
    const double *restrict fd_c, const double *restrict fdd_c, const size_t *restrict col_off_c,
    const float *restrict col_cr_f, const float *restrict col_sr_f, size_t col_stride,
    double fd0_lk, double inv_dfd, double cmax_d,
    seg_v8_hot *restrict hot, seg_v8_hi *restrict hi, double *restrict acc_S,
    double B2, double A2, double C4, int64_t n_vec,
    int is_last_grp, int fuse_2f, int need_col_phase, int apply_col_rot) {
    const double t02s = t0s * t0s, t12s = t1s * t1s;
    if (!need_col_phase) {
        for (int64_t v = 0; v < n_vec; v++) {
            int64_t base = v * 8;
            const size_t *co = col_off_c + base;
            __m256d fi0 = _mm256_load_pd(fi_c + base + 0), fi1 = _mm256_load_pd(fi_c + base + 4);
            __m256d fdi0 = _mm256_load_pd(fdi_c + base + 0), fdi1 = _mm256_load_pd(fdi_c + base + 4);
            __m256d fddi0 = _mm256_load_pd(fddi_c + base + 0), fddi1 = _mm256_load_pd(fddi_c + base + 4);
            __m256 far = _mm256_load_ps(hot[v].far), fai = _mm256_load_ps(hot[v].fai);
            __m256 fbr = _mm256_load_ps(hot[v].fbr), fbi = _mm256_load_ps(hot[v].fbi);
            __m256 zr  = _mm256_load_ps(hot[v].zr),  zi  = _mm256_load_ps(hot[v].zi);
            __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
            __m256 e2r = _mm256_load_ps(hi[v].e2r),  e2i = _mm256_load_ps(hi[v].e2i);
            __m256 e3r = _mm256_load_ps(hi[v].e3r),  e3i = _mm256_load_ps(hi[v].e3i);
            int32_t b8[8];
            __m256 zar, zai, zbr, zbi;

            #define M2_NC_STEP(SP, TS, T2S, PS, ADV) do { \
                __m256d _vt = _mm256_set1_pd((TS)), _vt2 = _mm256_set1_pd((T2S)), _vp = _mm256_set1_pd((PS)); \
                _mm_storeu_si128((__m128i *)(b8 + 0), _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, _vt2, _mm256_fmadd_pd(fdi0, _vt, fi0))), _vp))); \
                _mm_storeu_si128((__m128i *)(b8 + 4), _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, _vt2, _mm256_fmadd_pd(fdi1, _vt, fi1))), _vp))); \
                load8_fab_ps((SP) + co[0] + (size_t)b8[0] * 4u, (SP) + co[1] + (size_t)b8[1] * 4u, \
                             (SP) + co[2] + (size_t)b8[2] * 4u, (SP) + co[3] + (size_t)b8[3] * 4u, \
                             (SP) + co[4] + (size_t)b8[4] * 4u, (SP) + co[5] + (size_t)b8[5] * 4u, \
                             (SP) + co[6] + (size_t)b8[6] * 4u, (SP) + co[7] + (size_t)b8[7] * 4u, \
                             &zar, &zai, &zbr, &zbi); \
                far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far)); \
                fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai)); \
                fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr)); \
                fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi)); \
                if (ADV) { \
                    __m256 nzr = cmulr_ps(zr, zi, e1r, e1i), nzi = cmuli_ps(zr, zi, e1r, e1i); \
                    __m256 ne1r = cmulr_ps(e1r, e1i, e2r, e2i), ne1i = cmuli_ps(e1r, e1i, e2r, e2i); \
                    __m256 ne2r = cmulr_ps(e2r, e2i, e3r, e3i), ne2i = cmuli_ps(e2r, e2i, e3r, e3i); \
                    zr = nzr; zi = nzi; e1r = ne1r; e1i = ne1i; e2r = ne2r; e2i = ne2i; \
                } \
            } while (0)

            M2_NC_STEP(sp0, t0s, t02s, p0, (cnt == 2 || !is_last_grp));
            if (cnt == 2) M2_NC_STEP(sp1, t1s, t12s, p1, !is_last_grp);
            #undef M2_NC_STEP

            if (fuse_2f) {
                assemble_2f_add_ps_to_pd8(acc_S + base, far, fai, fbr, fbi,
                                          _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
            } else {
                _mm256_store_ps(hot[v].far, far); _mm256_store_ps(hot[v].fai, fai);
                _mm256_store_ps(hot[v].fbr, fbr); _mm256_store_ps(hot[v].fbi, fbi);
                if (!is_last_grp) {
                    _mm256_store_ps(hot[v].zr, zr);   _mm256_store_ps(hot[v].zi, zi);
                    _mm256_store_ps(hot[v].e1r, e1r); _mm256_store_ps(hot[v].e1i, e1i);
                    _mm256_store_ps(hi[v].e2r, e2r);  _mm256_store_ps(hi[v].e2i, e2i);
                }
            }
        }
        return;
    }
    const __m256d vfd0_lk = _mm256_set1_pd(fd0_lk), vinv_dfd = _mm256_set1_pd(inv_dfd);
    const __m256d vhalf = _mm256_set1_pd(0.5), vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd(cmax_d);
    for (int64_t v = 0; v < n_vec; v++) {
        int64_t base = v * 8;
        __m256d fi0 = _mm256_load_pd(fi_c + base + 0), fi1 = _mm256_load_pd(fi_c + base + 4);
        __m256d fdi0 = _mm256_load_pd(fdi_c + base + 0), fdi1 = _mm256_load_pd(fdi_c + base + 4);
        __m256d fddi0 = _mm256_load_pd(fddi_c + base + 0), fddi1 = _mm256_load_pd(fddi_c + base + 4);
        __m256 far = _mm256_load_ps(hot[v].far), fai = _mm256_load_ps(hot[v].fai);
        __m256 fbr = _mm256_load_ps(hot[v].fbr), fbi = _mm256_load_ps(hot[v].fbi);
        __m256 zr  = _mm256_load_ps(hot[v].zr),  zi  = _mm256_load_ps(hot[v].zi);
        __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
        __m256 e2r = _mm256_load_ps(hi[v].e2r),  e2i = _mm256_load_ps(hi[v].e2i);
        __m256 e3r = _mm256_load_ps(hi[v].e3r),  e3i = _mm256_load_ps(hi[v].e3i);
        int32_t b8[8], ci8[8];
        __m256 zar, zai, zbr, zbi, cr, sr;

        #define M2_CP_STEP(SP, TS, T2S, PS, ADV) do { \
            __m256d _vt = _mm256_set1_pd((TS)), _vt2 = _mm256_set1_pd((T2S)), _vp = _mm256_set1_pd((PS)); \
            _mm_storeu_si128((__m128i *)(b8 + 0), _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, _vt2, _mm256_fmadd_pd(fdi0, _vt, fi0))), _vp))); \
            _mm_storeu_si128((__m128i *)(b8 + 4), _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, _vt2, _mm256_fmadd_pd(fdi1, _vt, fi1))), _vp))); \
            __m256d fds0 = _mm256_fmadd_pd(_mm256_load_pd(fdd_c + base + 0), _vt, _mm256_load_pd(fd_c + base + 0)); \
            __m256d fds1 = _mm256_fmadd_pd(_mm256_load_pd(fdd_c + base + 4), _vt, _mm256_load_pd(fd_c + base + 4)); \
            __m256d c0 = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(fds0, vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax); \
            __m256d c1 = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(fds1, vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax); \
            __m128i vci_lo = _mm256_cvttpd_epi32(c0), vci_hi = _mm256_cvttpd_epi32(c1); \
            _mm_storeu_si128((__m128i *)(ci8 + 0), vci_lo); _mm_storeu_si128((__m128i *)(ci8 + 4), vci_hi); \
            load8_fab_ps((SP) + (size_t)ci8[0] * col_stride + (size_t)b8[0] * 4u, \
                         (SP) + (size_t)ci8[1] * col_stride + (size_t)b8[1] * 4u, \
                         (SP) + (size_t)ci8[2] * col_stride + (size_t)b8[2] * 4u, \
                         (SP) + (size_t)ci8[3] * col_stride + (size_t)b8[3] * 4u, \
                         (SP) + (size_t)ci8[4] * col_stride + (size_t)b8[4] * 4u, \
                         (SP) + (size_t)ci8[5] * col_stride + (size_t)b8[5] * 4u, \
                         (SP) + (size_t)ci8[6] * col_stride + (size_t)b8[6] * 4u, \
                         (SP) + (size_t)ci8[7] * col_stride + (size_t)b8[7] * 4u, \
                         &zar, &zai, &zbr, &zbi); \
            if (apply_col_rot) { \
                __m256i vci = _mm256_inserti128_si256(_mm256_castsi128_si256(vci_lo), vci_hi, 1); \
                __m256 cfr = _mm256_i32gather_ps(col_cr_f, vci, 4); \
                __m256 cfi = _mm256_i32gather_ps(col_sr_f, vci, 4); \
                cr = cmulr_ps(zr, zi, cfr, cfi); sr = cmuli_ps(zr, zi, cfr, cfi); \
            } else { cr = zr; sr = zi; } \
            far = _mm256_fmadd_ps(zar, cr, _mm256_fnmadd_ps(zai, sr, far)); \
            fai = _mm256_fmadd_ps(zar, sr, _mm256_fmadd_ps(zai, cr, fai)); \
            fbr = _mm256_fmadd_ps(zbr, cr, _mm256_fnmadd_ps(zbi, sr, fbr)); \
            fbi = _mm256_fmadd_ps(zbr, sr, _mm256_fmadd_ps(zbi, cr, fbi)); \
            if (ADV) { \
                __m256 nzr = cmulr_ps(zr, zi, e1r, e1i), nzi = cmuli_ps(zr, zi, e1r, e1i); \
                __m256 ne1r = cmulr_ps(e1r, e1i, e2r, e2i), ne1i = cmuli_ps(e1r, e1i, e2r, e2i); \
                __m256 ne2r = cmulr_ps(e2r, e2i, e3r, e3i), ne2i = cmuli_ps(e2r, e2i, e3r, e3i); \
                zr = nzr; zi = nzi; e1r = ne1r; e1i = ne1i; e2r = ne2r; e2i = ne2i; \
            } \
        } while (0)

        M2_CP_STEP(sp0, t0s, t02s, p0, (cnt == 2 || !is_last_grp));
        if (cnt == 2) M2_CP_STEP(sp1, t1s, t12s, p1, !is_last_grp);
        #undef M2_CP_STEP

        if (fuse_2f) {
            assemble_2f_add_ps_to_pd8(acc_S + base, far, fai, fbr, fbi,
                                      _mm256_set1_pd(B2), _mm256_set1_pd(A2), _mm256_set1_pd(C4));
        } else {
            _mm256_store_ps(hot[v].far, far); _mm256_store_ps(hot[v].fai, fai);
            _mm256_store_ps(hot[v].fbr, fbr); _mm256_store_ps(hot[v].fbi, fbi);
            if (!is_last_grp) {
                _mm256_store_ps(hot[v].zr, zr);   _mm256_store_ps(hot[v].zi, zi);
                _mm256_store_ps(hot[v].e1r, e1r); _mm256_store_ps(hot[v].e1i, e1i);
                _mm256_store_ps(hi[v].e2r, e2r);  _mm256_store_ps(hi[v].e2i, e2i);
            }
        }
    }
}

/* Register-blocked relative-phase AVX2 leaf for G == 2 (Mode 1/2, n_det == 1, in-bounds, active):
 * factors out segment s0's phase + column phase so s0 has ZERO trig / ZERO cmul, s1 uses ONE
 * relative sincos, col_rot is skipped whenever ci1 == ci0 (~95%+ of lanes), zero hot[]/hi[] traffic,
 * and 2F assembly is fused directly into acc_S (EXACT). */
static __attribute__((noinline)) void segcomb_mode2_g2_leaf(
    const float *sp0, const float *sp1, double t0s, double t1s, double p0, double p1, double m2,
    const double *restrict f_c, const double *restrict fd_c, const double *restrict fdd_c,
    const double *restrict fi_c, const double *restrict fdi_c, const double *restrict fddi_c,
    const size_t *restrict col_off_c, const float *restrict col_cr_f, const float *restrict col_sr_f,
    size_t col_stride, int off_u32_ok, double fd0_lk, double inv_dfd, double cmax_d,
    double *restrict acc_S, double B2, double A2, double C4, int64_t n_vec,
    int max_mode, int need_col_phase, int apply_col_rot) {
    const double dt1 = t1s - t0s;
    const double c1_fd = 0.5 * (t1s * t1s - t0s * t0s);
    const double c1_fdd = (t1s * t1s * t1s - t0s * t0s * t0s) / 6.0 + 0.5 * dt1 * m2;
    const __m256d vt0 = _mm256_set1_pd(t0s), vt02 = _mm256_set1_pd(t0s * t0s), vp0 = _mm256_set1_pd(p0);
    const __m256d vt1 = _mm256_set1_pd(t1s), vt12 = _mm256_set1_pd(t1s * t1s), vp1 = _mm256_set1_pd(p1);
    const __m256d vdt1 = _mm256_set1_pd(dt1), vc1_fd = _mm256_set1_pd(c1_fd), vc1_fdd = _mm256_set1_pd(c1_fdd);
    const __m256d vB2 = _mm256_set1_pd(B2), vA2 = _mm256_set1_pd(A2), vC4 = _mm256_set1_pd(C4);
    const __m256d vfd0_lk = _mm256_set1_pd(fd0_lk), vinv_dfd = _mm256_set1_pd(inv_dfd);
    const __m256d vhalf = _mm256_set1_pd(0.5), vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd(cmax_d);
    const __m256i vcol_st = _mm256_set1_epi32((int32_t)col_stride);

    for (int64_t v = 0; v < n_vec; v++) {
        int64_t base = v * 8;
        __m256d f0 = _mm256_load_pd(f_c + base + 0), f1 = _mm256_load_pd(f_c + base + 4);
        __m256d fd0 = _mm256_load_pd(fd_c + base + 0), fd1 = _mm256_load_pd(fd_c + base + 4);
        __m256d fi0 = _mm256_load_pd(fi_c + base + 0), fi1 = _mm256_load_pd(fi_c + base + 4);
        __m256d fdi0 = _mm256_load_pd(fdi_c + base + 0), fdi1 = _mm256_load_pd(fdi_c + base + 4);
        __m256d fdd0 = (max_mode == 2) ? _mm256_load_pd(fdd_c + base + 0) : vzero_d;
        __m256d fdd1 = (max_mode == 2) ? _mm256_load_pd(fdd_c + base + 4) : vzero_d;
        __m256d fddi0 = (max_mode == 2) ? _mm256_load_pd(fddi_c + base + 0) : vzero_d;
        __m256d fddi1 = (max_mode == 2) ? _mm256_load_pd(fddi_c + base + 4) : vzero_d;

        __m128i b0_lo, b0_hi, b1_lo, b1_hi;
        if (max_mode == 2) {
            b0_lo = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt02, _mm256_fmadd_pd(fdi0, vt0, fi0))), vp0));
            b0_hi = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt02, _mm256_fmadd_pd(fdi1, vt0, fi1))), vp0));
            b1_lo = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt12, _mm256_fmadd_pd(fdi0, vt1, fi0))), vp1));
            b1_hi = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt12, _mm256_fmadd_pd(fdi1, vt1, fi1))), vp1));
        } else {
            b0_lo = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdi0, vt0, fi0)), vp0));
            b0_hi = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdi1, vt0, fi1)), vp0));
            b1_lo = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdi0, vt1, fi0)), vp1));
            b1_hi = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdi1, vt1, fi1)), vp1));
        }

        __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi;
        __m256i vci0 = _mm256_setzero_si256(), vci1 = _mm256_setzero_si256();
        if (!need_col_phase) {
            int32_t b0[8], b1[8];
            _mm_storeu_si128((__m128i *)(b0 + 0), b0_lo); _mm_storeu_si128((__m128i *)(b0 + 4), b0_hi);
            _mm_storeu_si128((__m128i *)(b1 + 0), b1_lo); _mm_storeu_si128((__m128i *)(b1 + 4), b1_hi);
            const size_t *co = col_off_c + base;
            load8_fab_ps(sp0 + co[0] + (size_t)b0[0] * 4u, sp0 + co[1] + (size_t)b0[1] * 4u,
                         sp0 + co[2] + (size_t)b0[2] * 4u, sp0 + co[3] + (size_t)b0[3] * 4u,
                         sp0 + co[4] + (size_t)b0[4] * 4u, sp0 + co[5] + (size_t)b0[5] * 4u,
                         sp0 + co[6] + (size_t)b0[6] * 4u, sp0 + co[7] + (size_t)b0[7] * 4u,
                         &far, &fai, &fbr, &fbi);
            load8_fab_ps(sp1 + co[0] + (size_t)b1[0] * 4u, sp1 + co[1] + (size_t)b1[1] * 4u,
                         sp1 + co[2] + (size_t)b1[2] * 4u, sp1 + co[3] + (size_t)b1[3] * 4u,
                         sp1 + co[4] + (size_t)b1[4] * 4u, sp1 + co[5] + (size_t)b1[5] * 4u,
                         sp1 + co[6] + (size_t)b1[6] * 4u, sp1 + co[7] + (size_t)b1[7] * 4u,
                         &zar, &zai, &zbr, &zbi);
        } else {
            __m256d c0_lo = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd0, vt0, fd0), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
            __m256d c0_hi = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd1, vt0, fd1), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
            __m256d c1_lo = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd0, vt1, fd0), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
            __m256d c1_hi = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd1, vt1, fd1), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
            vci0 = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c0_lo)), _mm256_cvttpd_epi32(c0_hi), 1);
            vci1 = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c1_lo)), _mm256_cvttpd_epi32(c1_hi), 1);
            if (__builtin_expect(off_u32_ok, 1)) {
                __m256i vb0 = _mm256_inserti128_si256(_mm256_castsi128_si256(b0_lo), b0_hi, 1);
                __m256i vb1 = _mm256_inserti128_si256(_mm256_castsi128_si256(b1_lo), b1_hi, 1);
                __m256i vo0 = _mm256_add_epi32(_mm256_mullo_epi32(vci0, vcol_st), _mm256_slli_epi32(vb0, 2));
                __m256i vo1 = _mm256_add_epi32(_mm256_mullo_epi32(vci1, vcol_st), _mm256_slli_epi32(vb1, 2));
                uint32_t o0[8], o1[8];
                _mm256_storeu_si256((__m256i *)o0, vo0);
                _mm256_storeu_si256((__m256i *)o1, vo1);
                load8_fab_ps(sp0 + o0[0], sp0 + o0[1], sp0 + o0[2], sp0 + o0[3],
                             sp0 + o0[4], sp0 + o0[5], sp0 + o0[6], sp0 + o0[7], &far, &fai, &fbr, &fbi);
                load8_fab_ps(sp1 + o1[0], sp1 + o1[1], sp1 + o1[2], sp1 + o1[3],
                             sp1 + o1[4], sp1 + o1[5], sp1 + o1[6], sp1 + o1[7], &zar, &zai, &zbr, &zbi);
            } else {
                int32_t b0[8], b1[8], ci0[8], ci1[8];
                _mm_storeu_si128((__m128i *)(b0 + 0), b0_lo); _mm_storeu_si128((__m128i *)(b0 + 4), b0_hi);
                _mm_storeu_si128((__m128i *)(b1 + 0), b1_lo); _mm_storeu_si128((__m128i *)(b1 + 4), b1_hi);
                _mm256_storeu_si256((__m256i *)ci0, vci0);
                _mm256_storeu_si256((__m256i *)ci1, vci1);
                load8_fab_ps(sp0 + (size_t)ci0[0] * col_stride + (size_t)b0[0] * 4u, sp0 + (size_t)ci0[1] * col_stride + (size_t)b0[1] * 4u,
                             sp0 + (size_t)ci0[2] * col_stride + (size_t)b0[2] * 4u, sp0 + (size_t)ci0[3] * col_stride + (size_t)b0[3] * 4u,
                             sp0 + (size_t)ci0[4] * col_stride + (size_t)b0[4] * 4u, sp0 + (size_t)ci0[5] * col_stride + (size_t)b0[5] * 4u,
                             sp0 + (size_t)ci0[6] * col_stride + (size_t)b0[6] * 4u, sp0 + (size_t)ci0[7] * col_stride + (size_t)b0[7] * 4u,
                             &far, &fai, &fbr, &fbi);
                load8_fab_ps(sp1 + (size_t)ci1[0] * col_stride + (size_t)b1[0] * 4u, sp1 + (size_t)ci1[1] * col_stride + (size_t)b1[1] * 4u,
                             sp1 + (size_t)ci1[2] * col_stride + (size_t)b1[2] * 4u, sp1 + (size_t)ci1[3] * col_stride + (size_t)b1[3] * 4u,
                             sp1 + (size_t)ci1[4] * col_stride + (size_t)b1[4] * 4u, sp1 + (size_t)ci1[5] * col_stride + (size_t)b1[5] * 4u,
                             sp1 + (size_t)ci1[6] * col_stride + (size_t)b1[6] * 4u, sp1 + (size_t)ci1[7] * col_stride + (size_t)b1[7] * 4u,
                             &zar, &zai, &zbr, &zbi);
            }
        }

        __m256 cr, sr;
        if (max_mode == 2) {
            __m256d ph0 = _mm256_fmadd_pd(vc1_fdd, fdd0, _mm256_fmadd_pd(vc1_fd, fd0, _mm256_mul_pd(vdt1, f0)));
            __m256d ph1 = _mm256_fmadd_pd(vc1_fdd, fdd1, _mm256_fmadd_pd(vc1_fd, fd1, _mm256_mul_pd(vdt1, f1)));
            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(ph0, ph1), &sr, &cr);
        } else {
            __m256d ph0 = _mm256_fmadd_pd(vc1_fd, fd0, _mm256_mul_pd(vdt1, f0));
            __m256d ph1 = _mm256_fmadd_pd(vc1_fd, fd1, _mm256_mul_pd(vdt1, f1));
            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(ph0, ph1), &sr, &cr);
        }
        if (apply_col_rot && __builtin_expect(_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vci1)) != -1, 0)) {
            __m256 cfr0 = _mm256_i32gather_ps(col_cr_f, vci0, 4);
            __m256 cfi0 = _mm256_i32gather_ps(col_sr_f, vci0, 4);
            __m256 cfr1 = _mm256_i32gather_ps(col_cr_f, vci1, 4);
            __m256 cfi1 = _mm256_i32gather_ps(col_sr_f, vci1, 4);
            __m256 dr = _mm256_fmadd_ps(cfr1, cfr0, _mm256_mul_ps(cfi1, cfi0));
            __m256 di = _mm256_fmsub_ps(cfi1, cfr0, _mm256_mul_ps(cfr1, cfi0));
            __m256 ncr = cmulr_ps(cr, sr, dr, di);
            sr = cmuli_ps(cr, sr, dr, di);
            cr = ncr;
        }
        far = _mm256_fmadd_ps(zar, cr, _mm256_fnmadd_ps(zai, sr, far));
        fai = _mm256_fmadd_ps(zar, sr, _mm256_fmadd_ps(zai, cr, fai));
        fbr = _mm256_fmadd_ps(zbr, cr, _mm256_fnmadd_ps(zbi, sr, fbr));
        fbi = _mm256_fmadd_ps(zbr, sr, _mm256_fmadd_ps(zbi, cr, fbi));
        assemble_2f_add_ps_to_pd8(acc_S + base, far, fai, fbr, fbi, vB2, vA2, vC4);
    }
}

/* Register-blocked relative-phase AVX2 leaf for G == 3 (Mode 1/2, n_det == 1, in-bounds, active):
 * s0 has ZERO trig / ZERO cmul, s1 and s2 use relative phases to s0, zero hot[]/hi[] traffic,
 * fused 2F assembly into acc_S (EXACT). */
static __attribute__((noinline)) void segcomb_mode2_g3_leaf(
    const float *sp0, const float *sp1, const float *sp2,
    double t0s, double t1s, double t2s, double p0, double p1, double p2, double m2,
    const double *restrict f_c, const double *restrict fd_c, const double *restrict fdd_c,
    const double *restrict fi_c, const double *restrict fdi_c, const double *restrict fddi_c,
    const size_t *restrict col_off_c, const float *restrict col_cr_f, const float *restrict col_sr_f,
    size_t col_stride, int off_u32_ok, double fd0_lk, double inv_dfd, double cmax_d,
    double *restrict acc_S, double B2, double A2, double C4, int64_t n_vec,
    int max_mode, int need_col_phase, int apply_col_rot) {
    const double dt1 = t1s - t0s, dt2 = t2s - t0s;
    const double c1_fd = 0.5 * (t1s * t1s - t0s * t0s);
    const double c2_fd = 0.5 * (t2s * t2s - t0s * t0s);
    const double c1_fdd = (t1s * t1s * t1s - t0s * t0s * t0s) / 6.0 + 0.5 * dt1 * m2;
    const double c2_fdd = (t2s * t2s * t2s - t0s * t0s * t0s) / 6.0 + 0.5 * dt2 * m2;
    const __m256d vt0 = _mm256_set1_pd(t0s), vt02 = _mm256_set1_pd(t0s * t0s), vp0 = _mm256_set1_pd(p0);
    const __m256d vt1 = _mm256_set1_pd(t1s), vt12 = _mm256_set1_pd(t1s * t1s), vp1 = _mm256_set1_pd(p1);
    const __m256d vt2 = _mm256_set1_pd(t2s), vt22 = _mm256_set1_pd(t2s * t2s), vp2 = _mm256_set1_pd(p2);
    const __m256d vdt1 = _mm256_set1_pd(dt1), vc1_fd = _mm256_set1_pd(c1_fd), vc1_fdd = _mm256_set1_pd(c1_fdd);
    const __m256d vdt2 = _mm256_set1_pd(dt2), vc2_fd = _mm256_set1_pd(c2_fd), vc2_fdd = _mm256_set1_pd(c2_fdd);
    const __m256d vB2 = _mm256_set1_pd(B2), vA2 = _mm256_set1_pd(A2), vC4 = _mm256_set1_pd(C4);
    const __m256d vfd0_lk = _mm256_set1_pd(fd0_lk), vinv_dfd = _mm256_set1_pd(inv_dfd);
    const __m256d vhalf = _mm256_set1_pd(0.5), vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd(cmax_d);
    const __m256i vcol_st = _mm256_set1_epi32((int32_t)col_stride);

    for (int64_t v = 0; v < n_vec; v++) {
        int64_t base = v * 8;
        __m256d f0 = _mm256_load_pd(f_c + base + 0), f1 = _mm256_load_pd(f_c + base + 4);
        __m256d fd0 = _mm256_load_pd(fd_c + base + 0), fd1 = _mm256_load_pd(fd_c + base + 4);
        __m256d fi0 = _mm256_load_pd(fi_c + base + 0), fi1 = _mm256_load_pd(fi_c + base + 4);
        __m256d fdi0 = _mm256_load_pd(fdi_c + base + 0), fdi1 = _mm256_load_pd(fdi_c + base + 4);
        __m256d fdd0 = (max_mode == 2) ? _mm256_load_pd(fdd_c + base + 0) : vzero_d;
        __m256d fdd1 = (max_mode == 2) ? _mm256_load_pd(fdd_c + base + 4) : vzero_d;
        __m256d fddi0 = (max_mode == 2) ? _mm256_load_pd(fddi_c + base + 0) : vzero_d;
        __m256d fddi1 = (max_mode == 2) ? _mm256_load_pd(fddi_c + base + 4) : vzero_d;

        __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi;
        __m256i vci0 = _mm256_setzero_si256();
        __m256 cfr0 = _mm256_setzero_ps(), cfi0 = _mm256_setzero_ps();
        int have_cf0 = 0;

        /* Segment s0 (phase = 0, no trig/cmul) */
        {
            __m128i b_lo = (max_mode == 2)
                ? _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt02, _mm256_fmadd_pd(fdi0, vt0, fi0))), vp0))
                : _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdi0, vt0, fi0)), vp0));
            __m128i b_hi = (max_mode == 2)
                ? _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt02, _mm256_fmadd_pd(fdi1, vt0, fi1))), vp0))
                : _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdi1, vt0, fi1)), vp0));
            if (!need_col_phase) {
                int32_t b8[8];
                _mm_storeu_si128((__m128i *)(b8 + 0), b_lo); _mm_storeu_si128((__m128i *)(b8 + 4), b_hi);
                const size_t *co = col_off_c + base;
                load8_fab_ps(sp0 + co[0] + (size_t)b8[0] * 4u, sp0 + co[1] + (size_t)b8[1] * 4u,
                             sp0 + co[2] + (size_t)b8[2] * 4u, sp0 + co[3] + (size_t)b8[3] * 4u,
                             sp0 + co[4] + (size_t)b8[4] * 4u, sp0 + co[5] + (size_t)b8[5] * 4u,
                             sp0 + co[6] + (size_t)b8[6] * 4u, sp0 + co[7] + (size_t)b8[7] * 4u,
                             &far, &fai, &fbr, &fbi);
            } else {
                __m256d c_lo = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd0, vt0, fd0), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
                __m256d c_hi = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd1, vt0, fd1), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
                vci0 = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c_lo)), _mm256_cvttpd_epi32(c_hi), 1);
                if (__builtin_expect(off_u32_ok, 1)) {
                    __m256i vb = _mm256_inserti128_si256(_mm256_castsi128_si256(b_lo), b_hi, 1);
                    __m256i vo = _mm256_add_epi32(_mm256_mullo_epi32(vci0, vcol_st), _mm256_slli_epi32(vb, 2));
                    uint32_t o[8];
                    _mm256_storeu_si256((__m256i *)o, vo);
                    load8_fab_ps(sp0 + o[0], sp0 + o[1], sp0 + o[2], sp0 + o[3],
                                 sp0 + o[4], sp0 + o[5], sp0 + o[6], sp0 + o[7], &far, &fai, &fbr, &fbi);
                } else {
                    int32_t b8[8], ci8[8];
                    _mm_storeu_si128((__m128i *)(b8 + 0), b_lo); _mm_storeu_si128((__m128i *)(b8 + 4), b_hi);
                    _mm256_storeu_si256((__m256i *)ci8, vci0);
                    load8_fab_ps(sp0 + (size_t)ci8[0] * col_stride + (size_t)b8[0] * 4u, sp0 + (size_t)ci8[1] * col_stride + (size_t)b8[1] * 4u,
                                 sp0 + (size_t)ci8[2] * col_stride + (size_t)b8[2] * 4u, sp0 + (size_t)ci8[3] * col_stride + (size_t)b8[3] * 4u,
                                 sp0 + (size_t)ci8[4] * col_stride + (size_t)b8[4] * 4u, sp0 + (size_t)ci8[5] * col_stride + (size_t)b8[5] * 4u,
                                 sp0 + (size_t)ci8[6] * col_stride + (size_t)b8[6] * 4u, sp0 + (size_t)ci8[7] * col_stride + (size_t)b8[7] * 4u,
                                 &far, &fai, &fbr, &fbi);
                }
            }
        }

        /* Segments s1 and s2 relative to s0 */
        #define G3_REL_STEP(SP, VT, VT2, VP, VDT, VCFD, VCFDD) do { \
            __m128i b_lo = (max_mode == 2) \
                ? _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, (VT2), _mm256_fmadd_pd(fdi0, (VT), fi0))), (VP))) \
                : _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdi0, (VT), fi0)), (VP))); \
            __m128i b_hi = (max_mode == 2) \
                ? _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, (VT2), _mm256_fmadd_pd(fdi1, (VT), fi1))), (VP))) \
                : _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdi1, (VT), fi1)), (VP))); \
            __m256i vcis = _mm256_setzero_si256(); \
            if (!need_col_phase) { \
                int32_t b8[8]; \
                _mm_storeu_si128((__m128i *)(b8 + 0), b_lo); _mm_storeu_si128((__m128i *)(b8 + 4), b_hi); \
                const size_t *co = col_off_c + base; \
                load8_fab_ps((SP) + co[0] + (size_t)b8[0] * 4u, (SP) + co[1] + (size_t)b8[1] * 4u, \
                             (SP) + co[2] + (size_t)b8[2] * 4u, (SP) + co[3] + (size_t)b8[3] * 4u, \
                             (SP) + co[4] + (size_t)b8[4] * 4u, (SP) + co[5] + (size_t)b8[5] * 4u, \
                             (SP) + co[6] + (size_t)b8[6] * 4u, (SP) + co[7] + (size_t)b8[7] * 4u, \
                             &zar, &zai, &zbr, &zbi); \
            } else { \
                __m256d c_lo = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd0, (VT), fd0), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax); \
                __m256d c_hi = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd1, (VT), fd1), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax); \
                vcis = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c_lo)), _mm256_cvttpd_epi32(c_hi), 1); \
                if (__builtin_expect(off_u32_ok, 1)) { \
                    __m256i vb = _mm256_inserti128_si256(_mm256_castsi128_si256(b_lo), b_hi, 1); \
                    __m256i vo = _mm256_add_epi32(_mm256_mullo_epi32(vcis, vcol_st), _mm256_slli_epi32(vb, 2)); \
                    uint32_t o[8]; \
                    _mm256_storeu_si256((__m256i *)o, vo); \
                    load8_fab_ps((SP) + o[0], (SP) + o[1], (SP) + o[2], (SP) + o[3], \
                                 (SP) + o[4], (SP) + o[5], (SP) + o[6], (SP) + o[7], &zar, &zai, &zbr, &zbi); \
                } else { \
                    int32_t b8[8], ci8[8]; \
                    _mm_storeu_si128((__m128i *)(b8 + 0), b_lo); _mm_storeu_si128((__m128i *)(b8 + 4), b_hi); \
                    _mm256_storeu_si256((__m256i *)ci8, vcis); \
                    load8_fab_ps((SP) + (size_t)ci8[0] * col_stride + (size_t)b8[0] * 4u, (SP) + (size_t)ci8[1] * col_stride + (size_t)b8[1] * 4u, \
                                 (SP) + (size_t)ci8[2] * col_stride + (size_t)b8[2] * 4u, (SP) + (size_t)ci8[3] * col_stride + (size_t)b8[3] * 4u, \
                                 (SP) + (size_t)ci8[4] * col_stride + (size_t)b8[4] * 4u, (SP) + (size_t)ci8[5] * col_stride + (size_t)b8[5] * 4u, \
                                 (SP) + (size_t)ci8[6] * col_stride + (size_t)b8[6] * 4u, (SP) + (size_t)ci8[7] * col_stride + (size_t)b8[7] * 4u, \
                                 &zar, &zai, &zbr, &zbi); \
                } \
            } \
            __m256 cr, sr; \
            if (max_mode == 2) { \
                __m256d ph0 = _mm256_fmadd_pd((VCFDD), fdd0, _mm256_fmadd_pd((VCFD), fd0, _mm256_mul_pd((VDT), f0))); \
                __m256d ph1 = _mm256_fmadd_pd((VCFDD), fdd1, _mm256_fmadd_pd((VCFD), fd1, _mm256_mul_pd((VDT), f1))); \
                avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(ph0, ph1), &sr, &cr); \
            } else { \
                __m256d ph0 = _mm256_fmadd_pd((VCFD), fd0, _mm256_mul_pd((VDT), f0)); \
                __m256d ph1 = _mm256_fmadd_pd((VCFD), fd1, _mm256_mul_pd((VDT), f1)); \
                avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(ph0, ph1), &sr, &cr); \
            } \
            if (apply_col_rot && __builtin_expect(_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vcis)) != -1, 0)) { \
                if (!have_cf0) { \
                    cfr0 = _mm256_i32gather_ps(col_cr_f, vci0, 4); \
                    cfi0 = _mm256_i32gather_ps(col_sr_f, vci0, 4); \
                    have_cf0 = 1; \
                } \
                __m256 cfrs = _mm256_i32gather_ps(col_cr_f, vcis, 4); \
                __m256 cfis = _mm256_i32gather_ps(col_sr_f, vcis, 4); \
                __m256 dr = _mm256_fmadd_ps(cfrs, cfr0, _mm256_mul_ps(cfis, cfi0)); \
                __m256 di = _mm256_fmsub_ps(cfis, cfr0, _mm256_mul_ps(cfrs, cfi0)); \
                __m256 ncr = cmulr_ps(cr, sr, dr, di); \
                sr = cmuli_ps(cr, sr, dr, di); \
                cr = ncr; \
            } \
            far = _mm256_fmadd_ps(zar, cr, _mm256_fnmadd_ps(zai, sr, far)); \
            fai = _mm256_fmadd_ps(zar, sr, _mm256_fmadd_ps(zai, cr, fai)); \
            fbr = _mm256_fmadd_ps(zbr, cr, _mm256_fnmadd_ps(zbi, sr, fbr)); \
            fbi = _mm256_fmadd_ps(zbr, sr, _mm256_fmadd_ps(zbi, cr, fbi)); \
        } while (0)

        G3_REL_STEP(sp1, vt1, vt12, vp1, vdt1, vc1_fd, vc1_fdd);
        G3_REL_STEP(sp2, vt2, vt22, vp2, vdt2, vc2_fd, vc2_fdd);
        #undef G3_REL_STEP

        assemble_2f_add_ps_to_pd8(acc_S + base, far, fai, fbr, fbi, vB2, vA2, vC4);
    }
}

/* Specialized live-range-separated AVX2 kernel for G == 2, max_mode == 2, need_col_phase == 1,
 * off_u32_ok == 1, well-conditioned (A,B,C): processes 16 templates per iteration with interleaved
 * 2x8 sincos, hoisted column-affine terms, zero register spills, and fp32 2F accumulation (EXACT). */
static __attribute__((noinline)) void segcomb_mode2_g2_m2_cp_f32(
    const float *sp0, const float *sp1, double t0s, double t1s, int32_t p0_i, int32_t p1_i,
    double inv_df, double u_const, double m2,
    const double *restrict f_src, const double *restrict fd_src, const double *restrict fdd_src,
    const float *restrict col_cr_f, const float *restrict col_sr_f,
    uint32_t col_stride_u32, double fd0_lk, double inv_dfd, double cmax_d,
    float *restrict stat, float B2f, float A2f, float C4f, int64_t i_lo, int64_t i_hi,
    int apply_col_rot) {
    const double dt1 = t1s - t0s;
    const double c1_fd = 0.5 * (t1s * t1s - t0s * t0s);
    const double c1_fdd = (t1s * t1s * t1s - t0s * t0s * t0s) / 6.0 + 0.5 * dt1 * m2;
    const __m256d vt0_df = _mm256_set1_pd(t0s * inv_df), vt02h_df = _mm256_set1_pd(0.5 * t0s * t0s * inv_df);
    const __m256d vt1_df = _mm256_set1_pd(t1s * inv_df), vt12h_df = _mm256_set1_pd(0.5 * t1s * t1s * inv_df);
    const __m256d vinv_df = _mm256_set1_pd(inv_df), voff_u = _mm256_set1_pd(0.5 - u_const);
    const __m256d vdt1 = _mm256_set1_pd(dt1), vc1_fd = _mm256_set1_pd(c1_fd), vc1_fdd = _mm256_set1_pd(c1_fdd);
    const __m256d vinv_dfd = _mm256_set1_pd(inv_dfd), vcol_off = _mm256_set1_pd(0.5 - fd0_lk * inv_dfd);
    const __m256d vt0_id = _mm256_set1_pd(t0s * inv_dfd), vt1_id = _mm256_set1_pd(t1s * inv_dfd);
    const __m256d vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd(cmax_d);
    const __m256i vcol_st = _mm256_set1_epi32((int32_t)col_stride_u32);
    const __m256i vp0_i = _mm256_set1_epi32(p0_i), vp1_i = _mm256_set1_epi32(p1_i);
    const __m256 vB2 = _mm256_set1_ps(B2f), vA2 = _mm256_set1_ps(A2f), vC4 = _mm256_set1_ps(C4f);

    int64_t i = i_lo;
    for (; i + 16 <= i_hi; i += 16) {
        uint32_t o0[16] __attribute__((aligned(32)));
        uint32_t o1[16] __attribute__((aligned(32)));
        __m256 ph_f[2];
        __m256i vci0_s[2], vci1_s[2];
        int any_col_diff = 0;

        /* Phase A: compute offsets and phases for 16 templates; f/fd/fdd die after this loop. */
        for (int k = 0; k < 2; k++) {
            int64_t j = i + (int64_t)k * 8;
            __m256d f0 = _mm256_loadu_pd(f_src + j + 0), f1 = _mm256_loadu_pd(f_src + j + 4);
            __m256d fd0 = _mm256_loadu_pd(fd_src + j + 0), fd1 = _mm256_loadu_pd(fd_src + j + 4);
            __m256d fdd0 = _mm256_loadu_pd(fdd_src + j + 0), fdd1 = _mm256_loadu_pd(fdd_src + j + 4);

            __m256d ph0 = _mm256_fmadd_pd(vc1_fdd, fdd0, _mm256_fmadd_pd(vc1_fd, fd0, _mm256_mul_pd(vdt1, f0)));
            __m256d ph1 = _mm256_fmadd_pd(vc1_fdd, fdd1, _mm256_fmadd_pd(vc1_fd, fd1, _mm256_mul_pd(vdt1, f1)));
            ph_f[k] = reduce_neg_pd2_to_ps(ph0, ph1);

            __m256d fb0 = _mm256_fmadd_pd(f0, vinv_df, voff_u);
            __m256d fb1 = _mm256_fmadd_pd(f1, vinv_df, voff_u);
            __m128i b0_lo = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fdd0, vt02h_df, _mm256_fmadd_pd(fd0, vt0_df, fb0))));
            __m128i b0_hi = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fdd1, vt02h_df, _mm256_fmadd_pd(fd1, vt0_df, fb1))));
            __m128i b1_lo = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fdd0, vt12h_df, _mm256_fmadd_pd(fd0, vt1_df, fb0))));
            __m128i b1_hi = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fdd1, vt12h_df, _mm256_fmadd_pd(fd1, vt1_df, fb1))));
            __m256i vb0 = _mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(b0_lo), b0_hi, 1), vp0_i);
            __m256i vb1 = _mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(b1_lo), b1_hi, 1), vp1_i);

            __m256d fdc0 = _mm256_fmadd_pd(fd0, vinv_dfd, vcol_off);
            __m256d fdc1 = _mm256_fmadd_pd(fd1, vinv_dfd, vcol_off);
            __m256d c0_lo = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdd0, vt0_id, fdc0)), vzero_d), vcmax);
            __m256d c0_hi = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdd1, vt0_id, fdc1)), vzero_d), vcmax);
            __m256d c1_lo = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdd0, vt1_id, fdc0)), vzero_d), vcmax);
            __m256d c1_hi = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdd1, vt1_id, fdc1)), vzero_d), vcmax);
            __m256i vci0 = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c0_lo)), _mm256_cvttpd_epi32(c0_hi), 1);
            __m256i vci1 = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c1_lo)), _mm256_cvttpd_epi32(c1_hi), 1);
            if (apply_col_rot) {
                vci0_s[k] = vci0;
                vci1_s[k] = vci1;
                any_col_diff |= (_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vci1)) != -1);
            }
            _mm256_store_si256((__m256i *)(o0 + k * 8), _mm256_add_epi32(_mm256_mullo_epi32(vci0, vcol_st), _mm256_slli_epi32(vb0, 2)));
            _mm256_store_si256((__m256i *)(o1 + k * 8), _mm256_add_epi32(_mm256_mullo_epi32(vci1, vcol_st), _mm256_slli_epi32(vb1, 2)));
        }

        /* Phase B: dual interleaved sincos with all 16 YMM registers available. */
        __m256 sr0, cr0, sr1, cr1;
        avx2_sincos_cycles_ps_x2(ph_f[0], ph_f[1], &sr0, &cr0, &sr1, &cr1);
        if (apply_col_rot && __builtin_expect(any_col_diff, 0)) {
            for (int k = 0; k < 2; k++) {
                __m256 cr = (k == 0) ? cr0 : cr1, sr = (k == 0) ? sr0 : sr1;
                if (_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0_s[k], vci1_s[k])) != -1) {
                    __m256 cfr0 = _mm256_i32gather_ps(col_cr_f, vci0_s[k], 4);
                    __m256 cfi0 = _mm256_i32gather_ps(col_sr_f, vci0_s[k], 4);
                    __m256 cfr1 = _mm256_i32gather_ps(col_cr_f, vci1_s[k], 4);
                    __m256 cfi1 = _mm256_i32gather_ps(col_sr_f, vci1_s[k], 4);
                    __m256 dr = _mm256_fmadd_ps(cfr1, cfr0, _mm256_mul_ps(cfi1, cfi0));
                    __m256 di = _mm256_fmsub_ps(cfi1, cfr0, _mm256_mul_ps(cfr1, cfi0));
                    __m256 ncr = cmulr_ps(cr, sr, dr, di);
                    sr = cmuli_ps(cr, sr, dr, di);
                    cr = ncr;
                }
                if (k == 0) { cr0 = cr; sr0 = sr; } else { cr1 = cr; sr1 = sr; }
            }
        }

        /* Phase C: load sp1 & sp0, rotate, sum, assemble fp32 2F into stat. */
        {
            __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi;
            load8_fab_ps(sp1 + o1[0], sp1 + o1[1], sp1 + o1[2], sp1 + o1[3],
                         sp1 + o1[4], sp1 + o1[5], sp1 + o1[6], sp1 + o1[7], &zar, &zai, &zbr, &zbi);
            load8_fab_ps(sp0 + o0[0], sp0 + o0[1], sp0 + o0[2], sp0 + o0[3],
                         sp0 + o0[4], sp0 + o0[5], sp0 + o0[6], sp0 + o0[7], &far, &fai, &fbr, &fbi);
            far = _mm256_fmadd_ps(zar, cr0, _mm256_fnmadd_ps(zai, sr0, far));
            fai = _mm256_fmadd_ps(zar, sr0, _mm256_fmadd_ps(zai, cr0, fai));
            fbr = _mm256_fmadd_ps(zbr, cr0, _mm256_fnmadd_ps(zbi, sr0, fbr));
            fbi = _mm256_fmadd_ps(zbr, sr0, _mm256_fmadd_ps(zbi, cr0, fbi));
            assemble_2f_add_ps_f8(stat + i, far, fai, fbr, fbi, vB2, vA2, vC4);
        }
        {
            __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi;
            load8_fab_ps(sp1 + o1[8], sp1 + o1[9], sp1 + o1[10], sp1 + o1[11],
                         sp1 + o1[12], sp1 + o1[13], sp1 + o1[14], sp1 + o1[15], &zar, &zai, &zbr, &zbi);
            load8_fab_ps(sp0 + o0[8], sp0 + o0[9], sp0 + o0[10], sp0 + o0[11],
                         sp0 + o0[12], sp0 + o0[13], sp0 + o0[14], sp0 + o0[15], &far, &fai, &fbr, &fbi);
            far = _mm256_fmadd_ps(zar, cr1, _mm256_fnmadd_ps(zai, sr1, far));
            fai = _mm256_fmadd_ps(zar, sr1, _mm256_fmadd_ps(zai, cr1, fai));
            fbr = _mm256_fmadd_ps(zbr, cr1, _mm256_fnmadd_ps(zbi, sr1, fbr));
            fbi = _mm256_fmadd_ps(zbr, sr1, _mm256_fmadd_ps(zbi, cr1, fbi));
            assemble_2f_add_ps_f8(stat + i + 8, far, fai, fbr, fbi, vB2, vA2, vC4);
        }
    }
    for (; i < i_hi; i++) {
        double f = f_src[i], fd = fd_src[i], fdd = fdd_src[i];
        int64_t b0 = (int64_t)floor((f + fd * t0s + 0.5 * fdd * t0s * t0s) * inv_df - u_const + 0.5) + (int64_t)p0_i;
        int64_t b1 = (int64_t)floor((f + fd * t1s + 0.5 * fdd * t1s * t1s) * inv_df - u_const + 0.5) + (int64_t)p1_i;
        double c0d = floor((fd + fdd * t0s - fd0_lk) * inv_dfd + 0.5);
        double c1d = floor((fd + fdd * t1s - fd0_lk) * inv_dfd + 0.5);
        if (c0d < 0.0) c0d = 0.0; else if (c0d > cmax_d) c0d = cmax_d;
        if (c1d < 0.0) c1d = 0.0; else if (c1d > cmax_d) c1d = cmax_d;
        int32_t ci0 = (int32_t)c0d, ci1 = (int32_t)c1d;
        const float *q0 = sp0 + (size_t)ci0 * (size_t)col_stride_u32 + (size_t)b0 * 4u;
        const float *q1 = sp1 + (size_t)ci1 * (size_t)col_stride_u32 + (size_t)b1 * 4u;
        double ph = f * dt1 + fd * c1_fd + fdd * c1_fdd;
        ph = -(ph - floor(ph + 0.5));
        double sr, cr;
        scalar_sincos_cycles(ph, &sr, &cr);
        if (apply_col_rot && ci0 != ci1) {
            double cfr0 = col_cr_f[ci0], cfi0 = col_sr_f[ci0], cfr1 = col_cr_f[ci1], cfi1 = col_sr_f[ci1];
            double dr = cfr1 * cfr0 + cfi1 * cfi0, di = cfi1 * cfr0 - cfr1 * cfi0;
            double ncr = cr * dr - sr * di;
            sr = cr * di + sr * dr;
            cr = ncr;
        }
        double far = (double)q0[0] + (double)q1[0] * cr - (double)q1[1] * sr;
        double fai = (double)q0[1] + (double)q1[0] * sr + (double)q1[1] * cr;
        double fbr = (double)q0[2] + (double)q1[2] * cr - (double)q1[3] * sr;
        double fbi = (double)q0[3] + (double)q1[2] * sr + (double)q1[3] * cr;
        stat[i] += (float)((double)B2f * (far * far + fai * fai) + (double)A2f * (fbr * fbr + fbi * fbi) +
                           (double)C4f * (far * fbr + fai * fbi));
    }
}


/* Specialized live-range-separated AVX2 kernel for G == 3, max_mode == 2, need_col_phase == 1,
 * off_u32_ok == 1, well-conditioned (A,B,C): runs s1 & s2 sincos in parallel via avx2_sincos_cycles_ps_x2,
 * zero register spills, and fp32 2F accumulation (EXACT). */
static __attribute__((noinline)) void segcomb_mode2_g3_m2_cp_f32(
    const float *sp0, const float *sp1, const float *sp2,
    double t0s, double t1s, double t2s, int32_t p0_i, int32_t p1_i, int32_t p2_i,
    double inv_df, double u_const, double m2,
    const double *restrict f_src, const double *restrict fd_src, const double *restrict fdd_src,
    const float *restrict col_cr_f, const float *restrict col_sr_f,
    uint32_t col_stride_u32, double fd0_lk, double inv_dfd, double cmax_d,
    float *restrict stat, float B2f, float A2f, float C4f, int64_t i_lo, int64_t i_hi,
    int apply_col_rot) {
    const double dt1 = t1s - t0s, dt2 = t2s - t0s;
    const double c1_fd = 0.5 * (t1s * t1s - t0s * t0s);
    const double c2_fd = 0.5 * (t2s * t2s - t0s * t0s);
    const double c1_fdd = (t1s * t1s * t1s - t0s * t0s * t0s) / 6.0 + 0.5 * dt1 * m2;
    const double c2_fdd = (t2s * t2s * t2s - t0s * t0s * t0s) / 6.0 + 0.5 * dt2 * m2;
    const __m256d vt0_df = _mm256_set1_pd(t0s * inv_df), vt02h_df = _mm256_set1_pd(0.5 * t0s * t0s * inv_df);
    const __m256d vt1_df = _mm256_set1_pd(t1s * inv_df), vt12h_df = _mm256_set1_pd(0.5 * t1s * t1s * inv_df);
    const __m256d vt2_df = _mm256_set1_pd(t2s * inv_df), vt22h_df = _mm256_set1_pd(0.5 * t2s * t2s * inv_df);
    const __m256d vinv_df = _mm256_set1_pd(inv_df), voff_u = _mm256_set1_pd(0.5 - u_const);
    const __m256d vdt1 = _mm256_set1_pd(dt1), vc1_fd = _mm256_set1_pd(c1_fd), vc1_fdd = _mm256_set1_pd(c1_fdd);
    const __m256d vdt2 = _mm256_set1_pd(dt2), vc2_fd = _mm256_set1_pd(c2_fd), vc2_fdd = _mm256_set1_pd(c2_fdd);
    const __m256d vinv_dfd = _mm256_set1_pd(inv_dfd), vcol_off = _mm256_set1_pd(0.5 - fd0_lk * inv_dfd);
    const __m256d vt0_id = _mm256_set1_pd(t0s * inv_dfd), vt1_id = _mm256_set1_pd(t1s * inv_dfd), vt2_id = _mm256_set1_pd(t2s * inv_dfd);
    const __m256d vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd(cmax_d);
    const __m256i vcol_st = _mm256_set1_epi32((int32_t)col_stride_u32);
    const __m256i vp0_i = _mm256_set1_epi32(p0_i), vp1_i = _mm256_set1_epi32(p1_i), vp2_i = _mm256_set1_epi32(p2_i);
    const __m256 vB2 = _mm256_set1_ps(B2f), vA2 = _mm256_set1_ps(A2f), vC4 = _mm256_set1_ps(C4f);

    int64_t i = i_lo;
    for (; i + 8 <= i_hi; i += 8) {
        uint32_t o0[8] __attribute__((aligned(32)));
        uint32_t o1[8] __attribute__((aligned(32)));
        uint32_t o2[8] __attribute__((aligned(32)));
        __m256 ph1_f, ph2_f;
        __m256i vci0, vci1, vci2;

        /* Phase A: offsets & phases for s0, s1, s2; f/fd/fdd die after this block. */
        {
            __m256d f0 = _mm256_loadu_pd(f_src + i + 0), f1 = _mm256_loadu_pd(f_src + i + 4);
            __m256d fd0 = _mm256_loadu_pd(fd_src + i + 0), fd1 = _mm256_loadu_pd(fd_src + i + 4);
            __m256d fdd0 = _mm256_loadu_pd(fdd_src + i + 0), fdd1 = _mm256_loadu_pd(fdd_src + i + 4);

            __m256d p1_0 = _mm256_fmadd_pd(vc1_fdd, fdd0, _mm256_fmadd_pd(vc1_fd, fd0, _mm256_mul_pd(vdt1, f0)));
            __m256d p1_1 = _mm256_fmadd_pd(vc1_fdd, fdd1, _mm256_fmadd_pd(vc1_fd, fd1, _mm256_mul_pd(vdt1, f1)));
            ph1_f = reduce_neg_pd2_to_ps(p1_0, p1_1);
            __m256d p2_0 = _mm256_fmadd_pd(vc2_fdd, fdd0, _mm256_fmadd_pd(vc2_fd, fd0, _mm256_mul_pd(vdt2, f0)));
            __m256d p2_1 = _mm256_fmadd_pd(vc2_fdd, fdd1, _mm256_fmadd_pd(vc2_fd, fd1, _mm256_mul_pd(vdt2, f1)));
            ph2_f = reduce_neg_pd2_to_ps(p2_0, p2_1);

            __m256d fb0 = _mm256_fmadd_pd(f0, vinv_df, voff_u);
            __m256d fb1 = _mm256_fmadd_pd(f1, vinv_df, voff_u);
            __m256d fdc0 = _mm256_fmadd_pd(fd0, vinv_dfd, vcol_off);
            __m256d fdc1 = _mm256_fmadd_pd(fd1, vinv_dfd, vcol_off);

            #define G3M2_OFF(VT_DF, VT2H_DF, VT_ID, VPI, VCI_OUT, O_OUT) do { \
                __m128i b_lo = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fdd0, (VT2H_DF), _mm256_fmadd_pd(fd0, (VT_DF), fb0)))); \
                __m128i b_hi = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fdd1, (VT2H_DF), _mm256_fmadd_pd(fd1, (VT_DF), fb1)))); \
                __m256i vb = _mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(b_lo), b_hi, 1), (VPI)); \
                __m256d c_lo = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdd0, (VT_ID), fdc0)), vzero_d), vcmax); \
                __m256d c_hi = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdd1, (VT_ID), fdc1)), vzero_d), vcmax); \
                (VCI_OUT) = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c_lo)), _mm256_cvttpd_epi32(c_hi), 1); \
                _mm256_store_si256((__m256i *)(O_OUT), _mm256_add_epi32(_mm256_mullo_epi32((VCI_OUT), vcol_st), _mm256_slli_epi32(vb, 2))); \
            } while (0)

            G3M2_OFF(vt0_df, vt02h_df, vt0_id, vp0_i, vci0, o0);
            G3M2_OFF(vt1_df, vt12h_df, vt1_id, vp1_i, vci1, o1);
            G3M2_OFF(vt2_df, vt22h_df, vt2_id, vp2_i, vci2, o2);
            #undef G3M2_OFF
        }

        /* Phase B: dual interleaved sincos for s1 and s2 simultaneously. */
        __m256 sr1, cr1, sr2, cr2;
        avx2_sincos_cycles_ps_x2(ph1_f, ph2_f, &sr1, &cr1, &sr2, &cr2);
        if (apply_col_rot) {
            int d1 = (_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vci1)) != -1);
            int d2 = (_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vci2)) != -1);
            if (__builtin_expect(d1 | d2, 0)) {
                __m256 cfr0 = _mm256_i32gather_ps(col_cr_f, vci0, 4);
                __m256 cfi0 = _mm256_i32gather_ps(col_sr_f, vci0, 4);
                if (d1) {
                    __m256 cfr = _mm256_i32gather_ps(col_cr_f, vci1, 4);
                    __m256 cfi = _mm256_i32gather_ps(col_sr_f, vci1, 4);
                    __m256 dr = _mm256_fmadd_ps(cfr, cfr0, _mm256_mul_ps(cfi, cfi0));
                    __m256 di = _mm256_fmsub_ps(cfi, cfr0, _mm256_mul_ps(cfr, cfi0));
                    __m256 ncr = cmulr_ps(cr1, sr1, dr, di);
                    sr1 = cmuli_ps(cr1, sr1, dr, di);
                    cr1 = ncr;
                }
                if (d2) {
                    __m256 cfr = _mm256_i32gather_ps(col_cr_f, vci2, 4);
                    __m256 cfi = _mm256_i32gather_ps(col_sr_f, vci2, 4);
                    __m256 dr = _mm256_fmadd_ps(cfr, cfr0, _mm256_mul_ps(cfi, cfi0));
                    __m256 di = _mm256_fmsub_ps(cfi, cfr0, _mm256_mul_ps(cfr, cfi0));
                    __m256 ncr = cmulr_ps(cr2, sr2, dr, di);
                    sr2 = cmuli_ps(cr2, sr2, dr, di);
                    cr2 = ncr;
                }
            }
        }

        /* Phase C: load s0, s1, s2, rotate-accumulate, assemble fp32 2F into stat. */
        __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi;
        load8_fab_ps(sp0 + o0[0], sp0 + o0[1], sp0 + o0[2], sp0 + o0[3],
                     sp0 + o0[4], sp0 + o0[5], sp0 + o0[6], sp0 + o0[7], &far, &fai, &fbr, &fbi);
        load8_fab_ps(sp1 + o1[0], sp1 + o1[1], sp1 + o1[2], sp1 + o1[3],
                     sp1 + o1[4], sp1 + o1[5], sp1 + o1[6], sp1 + o1[7], &zar, &zai, &zbr, &zbi);
        far = _mm256_fmadd_ps(zar, cr1, _mm256_fnmadd_ps(zai, sr1, far));
        fai = _mm256_fmadd_ps(zar, sr1, _mm256_fmadd_ps(zai, cr1, fai));
        fbr = _mm256_fmadd_ps(zbr, cr1, _mm256_fnmadd_ps(zbi, sr1, fbr));
        fbi = _mm256_fmadd_ps(zbr, sr1, _mm256_fmadd_ps(zbi, cr1, fbi));
        load8_fab_ps(sp2 + o2[0], sp2 + o2[1], sp2 + o2[2], sp2 + o2[3],
                     sp2 + o2[4], sp2 + o2[5], sp2 + o2[6], sp2 + o2[7], &zar, &zai, &zbr, &zbi);
        far = _mm256_fmadd_ps(zar, cr2, _mm256_fnmadd_ps(zai, sr2, far));
        fai = _mm256_fmadd_ps(zar, sr2, _mm256_fmadd_ps(zai, cr2, fai));
        fbr = _mm256_fmadd_ps(zbr, cr2, _mm256_fnmadd_ps(zbi, sr2, fbr));
        fbi = _mm256_fmadd_ps(zbr, sr2, _mm256_fmadd_ps(zbi, cr2, fbi));
        assemble_2f_add_ps_f8(stat + i, far, fai, fbr, fbi, vB2, vA2, vC4);
    }
    for (; i < i_hi; i++) {
        double f = f_src[i], fd = fd_src[i], fdd = fdd_src[i];
        const float *sps[3] = {sp0, sp1, sp2};
        const double ts[3] = {t0s, t1s, t2s};
        const int32_t ps[3] = {p0_i, p1_i, p2_i};
        const double dts[3] = {0.0, dt1, dt2};
        const double cfds[3] = {0.0, c1_fd, c2_fd};
        const double cfdds[3] = {0.0, c1_fdd, c2_fdd};
        double far = 0.0, fai = 0.0, fbr = 0.0, fbi = 0.0;
        int32_t ci0 = 0;
        for (int j = 0; j < 3; j++) {
            int64_t bj = (int64_t)floor((f + fd * ts[j] + 0.5 * fdd * ts[j] * ts[j]) * inv_df - u_const + 0.5) + (int64_t)ps[j];
            double cjd = floor((fd + fdd * ts[j] - fd0_lk) * inv_dfd + 0.5);
            if (cjd < 0.0) cjd = 0.0; else if (cjd > cmax_d) cjd = cmax_d;
            int32_t cij = (int32_t)cjd;
            if (j == 0) ci0 = cij;
            const float *qj = sps[j] + (size_t)cij * (size_t)col_stride_u32 + (size_t)bj * 4u;
            if (j == 0) {
                far = qj[0]; fai = qj[1]; fbr = qj[2]; fbi = qj[3];
            } else {
                double ph = f * dts[j] + fd * cfds[j] + fdd * cfdds[j];
                ph = -(ph - floor(ph + 0.5));
                double sr, cr;
                scalar_sincos_cycles(ph, &sr, &cr);
                if (apply_col_rot && ci0 != cij) {
                    double cfr0 = col_cr_f[ci0], cfi0 = col_sr_f[ci0], cfrj = col_cr_f[cij], cfij = col_sr_f[cij];
                    double dr = cfrj * cfr0 + cfij * cfi0, di = cfij * cfr0 - cfrj * cfi0;
                    double ncr = cr * dr - sr * di;
                    sr = cr * di + sr * dr;
                    cr = ncr;
                }
                far += (double)qj[0] * cr - (double)qj[1] * sr;
                fai += (double)qj[0] * sr + (double)qj[1] * cr;
                fbr += (double)qj[2] * cr - (double)qj[3] * sr;
                fbi += (double)qj[2] * sr + (double)qj[3] * cr;
            }
        }
        stat[i] += (float)((double)B2f * (far * far + fai * fai) + (double)A2f * (fbr * fbr + fbi * fbi) +
                           (double)C4f * (far * fbr + fai * fbi));
    }
}

/* x * 4 as a bit pattern: bin offsets p = pad - k0 can be negative and a signed left shift of a negative value is
 * undefined in C (UBSan, test_combine); the unsigned shift gives the same two's-complement bits (EXACT). */
static inline int32_t seg_shl2_i32(int32_t x) {
    return (int32_t)((uint32_t)x << 2);
}

static inline int32_t segcomb_col_clamp_1d(double u, int32_t n_col) {
    int32_t c = (int32_t)floor(u);
    if (c < 0) c = 0;
    if (c >= n_col) c = n_col - 1;
    return c;
}

static inline __m256i seg_bin8_shl2(__m256d x0, __m256d x1, int b_nonneg) {
    __m128i bl = _mm256_cvttpd_epi32(b_nonneg ? x0 : _mm256_floor_pd(x0));
    __m128i bh = _mm256_cvttpd_epi32(b_nonneg ? x1 : _mm256_floor_pd(x1));
    return _mm256_slli_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(bl), bh, 1), 2);
}

static inline __m256i seg_col8_cls(__m256d fdc0, __m256d fdc1, __m256d fddi0, __m256d fddi1,
                                   __m256d vtc, int32_t ck, __m256d vzero_d, __m256d vcmax) {
    if (ck >= 0) return _mm256_set1_epi32(ck);
    __m256d u0 = _mm256_fmadd_pd(fddi0, vtc, fdc0);
    __m256d u1 = _mm256_fmadd_pd(fddi1, vtc, fdc1);
    if (ck == -2) {
        return _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(u0)), _mm256_cvttpd_epi32(u1), 1);
    }
    __m256d c0 = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(u0), vzero_d), vcmax);
    __m256d c1 = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(u1), vzero_d), vcmax);
    return _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c0)), _mm256_cvttpd_epi32(c1), 1);
}

/* Class-grouped 8-class x K-template AVX2 leaf for G == 2, Mode 2:
 * shares column lookup, column rotation, spin-down bin shift, and spin-down phase across all K templates
 * sharing each (fd, fdd) class, with 100% dual-interleaved sincos and zero scalar tails (EXACT). */
#define DEFINE_SEGCOMB_G2_CLS(K) \
static __attribute__((noinline)) void segcomb_m2_g2_cls##K##_f32( \
    const float *sp0, const float *sp1, int32_t c0k, int32_t c1k, \
    double t0s, double t1s, int32_t p0_i, int32_t p1_i, \
    double df, double off_u, double m2, int b_nonneg, \
    const double *restrict g_fdi, const double *restrict g_fddi, const double *restrict g_fi, \
    const float *restrict col_cr_f, const float *restrict col_sr_f, \
    uint32_t col_stride_u32, double fd0_lk, double inv_dfd, double cmax_d, \
    float *restrict g_acc, float B2f, float A2f, float C4f, int64_t g_lo, int64_t g_hi, \
    int apply_col_rot) { \
    const double dt1 = t1s - t0s; \
    const double c1_f = dt1 * df; \
    const double c1_fd = 0.5 * (t1s * t1s - t0s * t0s) * df; \
    const double c1_fdd = 2.0 * ((t1s * t1s * t1s - t0s * t0s * t0s) / 6.0 + 0.5 * dt1 * m2) * df; \
    const double c1_off = -off_u * c1_f; \
    const double df_inv_dfd = df * inv_dfd; \
    const double col_off = 0.5 - fd0_lk * inv_dfd; \
    const __m256d vt0 = _mm256_set1_pd(t0s), vt02 = _mm256_set1_pd(t0s * t0s); \
    const __m256d vt1 = _mm256_set1_pd(t1s), vt12 = _mm256_set1_pd(t1s * t1s); \
    const __m256d vc1_f = _mm256_set1_pd(c1_f), vc1_fd = _mm256_set1_pd(c1_fd); \
    const __m256d vc1_fdd = _mm256_set1_pd(c1_fdd), vc1_off = _mm256_set1_pd(c1_off); \
    const __m256d vdf_id = _mm256_set1_pd(df_inv_dfd), vcol_off = _mm256_set1_pd(col_off); \
    const __m256d vt0_c = _mm256_set1_pd(2.0 * t0s * df_inv_dfd), vt1_c = _mm256_set1_pd(2.0 * t1s * df_inv_dfd); \
    const __m256d vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd(cmax_d); \
    const __m256i vp0_s = _mm256_set1_epi32(seg_shl2_i32(p0_i)), vp1_s = _mm256_set1_epi32(seg_shl2_i32(p1_i)); \
    const __m256i vcol_st = _mm256_set1_epi32((int32_t)col_stride_u32); \
    const __m256 vB2 = _mm256_set1_ps(B2f), vA2 = _mm256_set1_ps(A2f), vC4 = _mm256_set1_ps(C4f); \
    const int both_const = (c0k >= 0 && c1k >= 0); \
    const int need_const_rot = (both_const && apply_col_rot && c0k != c1k); \
    const __m256 vdr_c = _mm256_set1_ps(need_const_rot ? (col_cr_f[c1k] * col_cr_f[c0k] + col_sr_f[c1k] * col_sr_f[c0k]) : 1.0f); \
    const __m256 vdi_c = _mm256_set1_ps(need_const_rot ? (col_sr_f[c1k] * col_cr_f[c0k] - col_cr_f[c1k] * col_sr_f[c0k]) : 0.0f); \
    int64_t g = g_lo; \
    if ((K) & 1) { \
        for (; g + 1 < g_hi; g += 2) { \
            uint32_t o0_a[K][8] __attribute__((aligned(32))), o1_a[K][8] __attribute__((aligned(32))); \
            uint32_t o0_b[K][8] __attribute__((aligned(32))), o1_b[K][8] __attribute__((aligned(32))); \
            __m256 ph_a[K], ph_b[K]; \
            __m256 vdr_a = vdr_c, vdi_a = vdi_c, vdr_b = vdr_c, vdi_b = vdi_c; \
            int need_rot_a = need_const_rot, need_rot_b = need_const_rot; \
            float *acc_a = g_acc + g * ((int64_t)(K) * 8); \
            float *acc_b = g_acc + (g + 1) * ((int64_t)(K) * 8); \
            { \
                const __m256d fdi0 = _mm256_load_pd(g_fdi + g * 8 + 0), fdi1 = _mm256_load_pd(g_fdi + g * 8 + 4); \
                const __m256d fddi0 = _mm256_load_pd(g_fddi + g * 8 + 0), fddi1 = _mm256_load_pd(g_fddi + g * 8 + 4); \
                const __m256d d0_0 = _mm256_fmadd_pd(fddi0, vt02, _mm256_mul_pd(fdi0, vt0)); \
                const __m256d d0_1 = _mm256_fmadd_pd(fddi1, vt02, _mm256_mul_pd(fdi1, vt0)); \
                const __m256d d1_0 = _mm256_fmadd_pd(fddi0, vt12, _mm256_mul_pd(fdi0, vt1)); \
                const __m256d d1_1 = _mm256_fmadd_pd(fddi1, vt12, _mm256_mul_pd(fdi1, vt1)); \
                const __m256d phsd0 = _mm256_fmadd_pd(vc1_fdd, fddi0, _mm256_fmadd_pd(vc1_fd, fdi0, vc1_off)); \
                const __m256d phsd1 = _mm256_fmadd_pd(vc1_fdd, fddi1, _mm256_fmadd_pd(vc1_fd, fdi1, vc1_off)); \
                __m256i vcoff0 = vp0_s, vcoff1 = vp1_s; \
                if (!both_const) { \
                    __m256d fdc0 = _mm256_fmadd_pd(fdi0, vdf_id, vcol_off), fdc1 = _mm256_fmadd_pd(fdi1, vdf_id, vcol_off); \
                    __m256i vci0 = seg_col8_cls(fdc0, fdc1, fddi0, fddi1, vt0_c, c0k, vzero_d, vcmax); \
                    __m256i vci1 = seg_col8_cls(fdc0, fdc1, fddi0, fddi1, vt1_c, c1k, vzero_d, vcmax); \
                    if (c0k < 0) vcoff0 = _mm256_add_epi32(_mm256_mullo_epi32(vci0, vcol_st), vp0_s); \
                    if (c1k < 0) vcoff1 = _mm256_add_epi32(_mm256_mullo_epi32(vci1, vcol_st), vp1_s); \
                    if (apply_col_rot && __builtin_expect(_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vci1)) != -1, 0)) { \
                        __m256 cfr0 = (c0k >= 0) ? _mm256_set1_ps(col_cr_f[c0k]) : _mm256_i32gather_ps(col_cr_f, vci0, 4); \
                        __m256 cfi0 = (c0k >= 0) ? _mm256_set1_ps(col_sr_f[c0k]) : _mm256_i32gather_ps(col_sr_f, vci0, 4); \
                        __m256 cfr1 = (c1k >= 0) ? _mm256_set1_ps(col_cr_f[c1k]) : _mm256_i32gather_ps(col_cr_f, vci1, 4); \
                        __m256 cfi1 = (c1k >= 0) ? _mm256_set1_ps(col_sr_f[c1k]) : _mm256_i32gather_ps(col_sr_f, vci1, 4); \
                        vdr_a = _mm256_fmadd_ps(cfr1, cfr0, _mm256_mul_ps(cfi1, cfi0)); \
                        vdi_a = _mm256_fmsub_ps(cfi1, cfr0, _mm256_mul_ps(cfr1, cfi0)); \
                        need_rot_a = 1; \
                    } \
                } \
                const double *fi_p = g_fi + g * ((int64_t)(K) * 8); \
                for (int k = 0; k < (K); k++) { \
                    __m256d fi0 = _mm256_load_pd(fi_p + k * 8 + 0), fi1 = _mm256_load_pd(fi_p + k * 8 + 4); \
                    ph_a[k] = reduce_neg_pd2_to_ps(_mm256_fmadd_pd(vc1_f, fi0, phsd0), _mm256_fmadd_pd(vc1_f, fi1, phsd1)); \
                    _mm256_store_si256((__m256i *)o0_a[k], _mm256_add_epi32(seg_bin8_shl2(_mm256_add_pd(fi0, d0_0), _mm256_add_pd(fi1, d0_1), b_nonneg), vcoff0)); \
                    _mm256_store_si256((__m256i *)o1_a[k], _mm256_add_epi32(seg_bin8_shl2(_mm256_add_pd(fi0, d1_0), _mm256_add_pd(fi1, d1_1), b_nonneg), vcoff1)); \
                } \
                for (int kp = 0; kp + 2 <= (K); kp += 2) { \
                    __m256 sr0, cr0, sr1, cr1; \
                    avx2_sincos_cycles_ps_x2(ph_a[kp], ph_a[kp + 1], &sr0, &cr0, &sr1, &cr1); \
                    if (__builtin_expect(need_rot_a, 0)) { \
                        __m256 n0 = cmulr_ps(cr0, sr0, vdr_a, vdi_a); sr0 = cmuli_ps(cr0, sr0, vdr_a, vdi_a); cr0 = n0; \
                        __m256 n1 = cmulr_ps(cr1, sr1, vdr_a, vdi_a); sr1 = cmuli_ps(cr1, sr1, vdr_a, vdi_a); cr1 = n1; \
                    } \
                    { \
                        __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi; \
                        load8_fab_ps(sp1 + o1_a[kp][0], sp1 + o1_a[kp][1], sp1 + o1_a[kp][2], sp1 + o1_a[kp][3], \
                                     sp1 + o1_a[kp][4], sp1 + o1_a[kp][5], sp1 + o1_a[kp][6], sp1 + o1_a[kp][7], &zar, &zai, &zbr, &zbi); \
                        load8_fab_ps(sp0 + o0_a[kp][0], sp0 + o0_a[kp][1], sp0 + o0_a[kp][2], sp0 + o0_a[kp][3], \
                                     sp0 + o0_a[kp][4], sp0 + o0_a[kp][5], sp0 + o0_a[kp][6], sp0 + o0_a[kp][7], &far, &fai, &fbr, &fbi); \
                        far = _mm256_fmadd_ps(zar, cr0, _mm256_fnmadd_ps(zai, sr0, far)); \
                        fai = _mm256_fmadd_ps(zar, sr0, _mm256_fmadd_ps(zai, cr0, fai)); \
                        fbr = _mm256_fmadd_ps(zbr, cr0, _mm256_fnmadd_ps(zbi, sr0, fbr)); \
                        fbi = _mm256_fmadd_ps(zbr, sr0, _mm256_fmadd_ps(zbi, cr0, fbi)); \
                        assemble_2f_add_ps_f8(acc_a + kp * 8, far, fai, fbr, fbi, vB2, vA2, vC4); \
                    } \
                    { \
                        __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi; \
                        load8_fab_ps(sp1 + o1_a[kp + 1][0], sp1 + o1_a[kp + 1][1], sp1 + o1_a[kp + 1][2], sp1 + o1_a[kp + 1][3], \
                                     sp1 + o1_a[kp + 1][4], sp1 + o1_a[kp + 1][5], sp1 + o1_a[kp + 1][6], sp1 + o1_a[kp + 1][7], &zar, &zai, &zbr, &zbi); \
                        load8_fab_ps(sp0 + o0_a[kp + 1][0], sp0 + o0_a[kp + 1][1], sp0 + o0_a[kp + 1][2], sp0 + o0_a[kp + 1][3], \
                                     sp0 + o0_a[kp + 1][4], sp0 + o0_a[kp + 1][5], sp0 + o0_a[kp + 1][6], sp0 + o0_a[kp + 1][7], &far, &fai, &fbr, &fbi); \
                        far = _mm256_fmadd_ps(zar, cr1, _mm256_fnmadd_ps(zai, sr1, far)); \
                        fai = _mm256_fmadd_ps(zar, sr1, _mm256_fmadd_ps(zai, cr1, fai)); \
                        fbr = _mm256_fmadd_ps(zbr, cr1, _mm256_fnmadd_ps(zbi, sr1, fbr)); \
                        fbi = _mm256_fmadd_ps(zbr, sr1, _mm256_fmadd_ps(zbi, cr1, fbi)); \
                        assemble_2f_add_ps_f8(acc_a + (kp + 1) * 8, far, fai, fbr, fbi, vB2, vA2, vC4); \
                    } \
                } \
            } \
            { \
                const int64_t gb = g + 1; \
                const __m256d fdi0 = _mm256_load_pd(g_fdi + gb * 8 + 0), fdi1 = _mm256_load_pd(g_fdi + gb * 8 + 4); \
                const __m256d fddi0 = _mm256_load_pd(g_fddi + gb * 8 + 0), fddi1 = _mm256_load_pd(g_fddi + gb * 8 + 4); \
                const __m256d d0_0 = _mm256_fmadd_pd(fddi0, vt02, _mm256_mul_pd(fdi0, vt0)); \
                const __m256d d0_1 = _mm256_fmadd_pd(fddi1, vt02, _mm256_mul_pd(fdi1, vt0)); \
                const __m256d d1_0 = _mm256_fmadd_pd(fddi0, vt12, _mm256_mul_pd(fdi0, vt1)); \
                const __m256d d1_1 = _mm256_fmadd_pd(fddi1, vt12, _mm256_mul_pd(fdi1, vt1)); \
                const __m256d phsd0 = _mm256_fmadd_pd(vc1_fdd, fddi0, _mm256_fmadd_pd(vc1_fd, fdi0, vc1_off)); \
                const __m256d phsd1 = _mm256_fmadd_pd(vc1_fdd, fddi1, _mm256_fmadd_pd(vc1_fd, fdi1, vc1_off)); \
                __m256i vcoff0 = vp0_s, vcoff1 = vp1_s; \
                if (!both_const) { \
                    __m256d fdc0 = _mm256_fmadd_pd(fdi0, vdf_id, vcol_off), fdc1 = _mm256_fmadd_pd(fdi1, vdf_id, vcol_off); \
                    __m256i vci0 = seg_col8_cls(fdc0, fdc1, fddi0, fddi1, vt0_c, c0k, vzero_d, vcmax); \
                    __m256i vci1 = seg_col8_cls(fdc0, fdc1, fddi0, fddi1, vt1_c, c1k, vzero_d, vcmax); \
                    if (c0k < 0) vcoff0 = _mm256_add_epi32(_mm256_mullo_epi32(vci0, vcol_st), vp0_s); \
                    if (c1k < 0) vcoff1 = _mm256_add_epi32(_mm256_mullo_epi32(vci1, vcol_st), vp1_s); \
                    if (apply_col_rot && __builtin_expect(_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vci1)) != -1, 0)) { \
                        __m256 cfr0 = (c0k >= 0) ? _mm256_set1_ps(col_cr_f[c0k]) : _mm256_i32gather_ps(col_cr_f, vci0, 4); \
                        __m256 cfi0 = (c0k >= 0) ? _mm256_set1_ps(col_sr_f[c0k]) : _mm256_i32gather_ps(col_sr_f, vci0, 4); \
                        __m256 cfr1 = (c1k >= 0) ? _mm256_set1_ps(col_cr_f[c1k]) : _mm256_i32gather_ps(col_cr_f, vci1, 4); \
                        __m256 cfi1 = (c1k >= 0) ? _mm256_set1_ps(col_sr_f[c1k]) : _mm256_i32gather_ps(col_sr_f, vci1, 4); \
                        vdr_b = _mm256_fmadd_ps(cfr1, cfr0, _mm256_mul_ps(cfi1, cfi0)); \
                        vdi_b = _mm256_fmsub_ps(cfi1, cfr0, _mm256_mul_ps(cfr1, cfi0)); \
                        need_rot_b = 1; \
                    } \
                } \
                const double *fi_p = g_fi + gb * ((int64_t)(K) * 8); \
                for (int k = 0; k < (K); k++) { \
                    __m256d fi0 = _mm256_load_pd(fi_p + k * 8 + 0), fi1 = _mm256_load_pd(fi_p + k * 8 + 4); \
                    ph_b[k] = reduce_neg_pd2_to_ps(_mm256_fmadd_pd(vc1_f, fi0, phsd0), _mm256_fmadd_pd(vc1_f, fi1, phsd1)); \
                    _mm256_store_si256((__m256i *)o0_b[k], _mm256_add_epi32(seg_bin8_shl2(_mm256_add_pd(fi0, d0_0), _mm256_add_pd(fi1, d0_1), b_nonneg), vcoff0)); \
                    _mm256_store_si256((__m256i *)o1_b[k], _mm256_add_epi32(seg_bin8_shl2(_mm256_add_pd(fi0, d1_0), _mm256_add_pd(fi1, d1_1), b_nonneg), vcoff1)); \
                } \
                for (int kp = 0; kp + 2 <= (K); kp += 2) { \
                    __m256 sr0, cr0, sr1, cr1; \
                    avx2_sincos_cycles_ps_x2(ph_b[kp], ph_b[kp + 1], &sr0, &cr0, &sr1, &cr1); \
                    if (__builtin_expect(need_rot_b, 0)) { \
                        __m256 n0 = cmulr_ps(cr0, sr0, vdr_b, vdi_b); sr0 = cmuli_ps(cr0, sr0, vdr_b, vdi_b); cr0 = n0; \
                        __m256 n1 = cmulr_ps(cr1, sr1, vdr_b, vdi_b); sr1 = cmuli_ps(cr1, sr1, vdr_b, vdi_b); cr1 = n1; \
                    } \
                    { \
                        __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi; \
                        load8_fab_ps(sp1 + o1_b[kp][0], sp1 + o1_b[kp][1], sp1 + o1_b[kp][2], sp1 + o1_b[kp][3], \
                                     sp1 + o1_b[kp][4], sp1 + o1_b[kp][5], sp1 + o1_b[kp][6], sp1 + o1_b[kp][7], &zar, &zai, &zbr, &zbi); \
                        load8_fab_ps(sp0 + o0_b[kp][0], sp0 + o0_b[kp][1], sp0 + o0_b[kp][2], sp0 + o0_b[kp][3], \
                                     sp0 + o0_b[kp][4], sp0 + o0_b[kp][5], sp0 + o0_b[kp][6], sp0 + o0_b[kp][7], &far, &fai, &fbr, &fbi); \
                        far = _mm256_fmadd_ps(zar, cr0, _mm256_fnmadd_ps(zai, sr0, far)); \
                        fai = _mm256_fmadd_ps(zar, sr0, _mm256_fmadd_ps(zai, cr0, fai)); \
                        fbr = _mm256_fmadd_ps(zbr, cr0, _mm256_fnmadd_ps(zbi, sr0, fbr)); \
                        fbi = _mm256_fmadd_ps(zbr, sr0, _mm256_fmadd_ps(zbi, cr0, fbi)); \
                        assemble_2f_add_ps_f8(acc_b + kp * 8, far, fai, fbr, fbi, vB2, vA2, vC4); \
                    } \
                    { \
                        __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi; \
                        load8_fab_ps(sp1 + o1_b[kp + 1][0], sp1 + o1_b[kp + 1][1], sp1 + o1_b[kp + 1][2], sp1 + o1_b[kp + 1][3], \
                                     sp1 + o1_b[kp + 1][4], sp1 + o1_b[kp + 1][5], sp1 + o1_b[kp + 1][6], sp1 + o1_b[kp + 1][7], &zar, &zai, &zbr, &zbi); \
                        load8_fab_ps(sp0 + o0_b[kp + 1][0], sp0 + o0_b[kp + 1][1], sp0 + o0_b[kp + 1][2], sp0 + o0_b[kp + 1][3], \
                                     sp0 + o0_b[kp + 1][4], sp0 + o0_b[kp + 1][5], sp0 + o0_b[kp + 1][6], sp0 + o0_b[kp + 1][7], &far, &fai, &fbr, &fbi); \
                        far = _mm256_fmadd_ps(zar, cr1, _mm256_fnmadd_ps(zai, sr1, far)); \
                        fai = _mm256_fmadd_ps(zar, sr1, _mm256_fmadd_ps(zai, cr1, fai)); \
                        fbr = _mm256_fmadd_ps(zbr, cr1, _mm256_fnmadd_ps(zbi, sr1, fbr)); \
                        fbi = _mm256_fmadd_ps(zbr, sr1, _mm256_fmadd_ps(zbi, cr1, fbi)); \
                        assemble_2f_add_ps_f8(acc_b + (kp + 1) * 8, far, fai, fbr, fbi, vB2, vA2, vC4); \
                    } \
                } \
            } \
            { \
                const int kl = (K) - 1; \
                __m256 sr0, cr0, sr1, cr1; \
                avx2_sincos_cycles_ps_x2(ph_a[kl], ph_b[kl], &sr0, &cr0, &sr1, &cr1); \
                if (__builtin_expect(need_rot_a, 0)) { \
                    __m256 n0 = cmulr_ps(cr0, sr0, vdr_a, vdi_a); sr0 = cmuli_ps(cr0, sr0, vdr_a, vdi_a); cr0 = n0; \
                } \
                if (__builtin_expect(need_rot_b, 0)) { \
                    __m256 n1 = cmulr_ps(cr1, sr1, vdr_b, vdi_b); sr1 = cmuli_ps(cr1, sr1, vdr_b, vdi_b); cr1 = n1; \
                } \
                { \
                    __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi; \
                    load8_fab_ps(sp1 + o1_a[kl][0], sp1 + o1_a[kl][1], sp1 + o1_a[kl][2], sp1 + o1_a[kl][3], \
                                 sp1 + o1_a[kl][4], sp1 + o1_a[kl][5], sp1 + o1_a[kl][6], sp1 + o1_a[kl][7], &zar, &zai, &zbr, &zbi); \
                    load8_fab_ps(sp0 + o0_a[kl][0], sp0 + o0_a[kl][1], sp0 + o0_a[kl][2], sp0 + o0_a[kl][3], \
                                 sp0 + o0_a[kl][4], sp0 + o0_a[kl][5], sp0 + o0_a[kl][6], sp0 + o0_a[kl][7], &far, &fai, &fbr, &fbi); \
                    far = _mm256_fmadd_ps(zar, cr0, _mm256_fnmadd_ps(zai, sr0, far)); \
                    fai = _mm256_fmadd_ps(zar, sr0, _mm256_fmadd_ps(zai, cr0, fai)); \
                    fbr = _mm256_fmadd_ps(zbr, cr0, _mm256_fnmadd_ps(zbi, sr0, fbr)); \
                    fbi = _mm256_fmadd_ps(zbr, sr0, _mm256_fmadd_ps(zbi, cr0, fbi)); \
                    assemble_2f_add_ps_f8(acc_a + kl * 8, far, fai, fbr, fbi, vB2, vA2, vC4); \
                } \
                { \
                    __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi; \
                    load8_fab_ps(sp1 + o1_b[kl][0], sp1 + o1_b[kl][1], sp1 + o1_b[kl][2], sp1 + o1_b[kl][3], \
                                 sp1 + o1_b[kl][4], sp1 + o1_b[kl][5], sp1 + o1_b[kl][6], sp1 + o1_b[kl][7], &zar, &zai, &zbr, &zbi); \
                    load8_fab_ps(sp0 + o0_b[kl][0], sp0 + o0_b[kl][1], sp0 + o0_b[kl][2], sp0 + o0_b[kl][3], \
                                 sp0 + o0_b[kl][4], sp0 + o0_b[kl][5], sp0 + o0_b[kl][6], sp0 + o0_b[kl][7], &far, &fai, &fbr, &fbi); \
                    far = _mm256_fmadd_ps(zar, cr1, _mm256_fnmadd_ps(zai, sr1, far)); \
                    fai = _mm256_fmadd_ps(zar, sr1, _mm256_fmadd_ps(zai, cr1, fai)); \
                    fbr = _mm256_fmadd_ps(zbr, cr1, _mm256_fnmadd_ps(zbi, sr1, fbr)); \
                    fbi = _mm256_fmadd_ps(zbr, sr1, _mm256_fmadd_ps(zbi, cr1, fbi)); \
                    assemble_2f_add_ps_f8(acc_b + kl * 8, far, fai, fbr, fbi, vB2, vA2, vC4); \
                } \
            } \
        } \
    } \
    for (; g < g_hi; g++) { \
        const __m256d fdi0 = _mm256_load_pd(g_fdi + g * 8 + 0), fdi1 = _mm256_load_pd(g_fdi + g * 8 + 4); \
        const __m256d fddi0 = _mm256_load_pd(g_fddi + g * 8 + 0), fddi1 = _mm256_load_pd(g_fddi + g * 8 + 4); \
        const __m256d d0_0 = _mm256_fmadd_pd(fddi0, vt02, _mm256_mul_pd(fdi0, vt0)); \
        const __m256d d0_1 = _mm256_fmadd_pd(fddi1, vt02, _mm256_mul_pd(fdi1, vt0)); \
        const __m256d d1_0 = _mm256_fmadd_pd(fddi0, vt12, _mm256_mul_pd(fdi0, vt1)); \
        const __m256d d1_1 = _mm256_fmadd_pd(fddi1, vt12, _mm256_mul_pd(fdi1, vt1)); \
        const __m256d phsd0 = _mm256_fmadd_pd(vc1_fdd, fddi0, _mm256_fmadd_pd(vc1_fd, fdi0, vc1_off)); \
        const __m256d phsd1 = _mm256_fmadd_pd(vc1_fdd, fddi1, _mm256_fmadd_pd(vc1_fd, fdi1, vc1_off)); \
        __m256i vcoff0 = vp0_s, vcoff1 = vp1_s; \
        __m256 vdr = vdr_c, vdi = vdi_c; \
        int need_rot = need_const_rot; \
        if (!both_const) { \
            __m256d fdc0 = _mm256_fmadd_pd(fdi0, vdf_id, vcol_off), fdc1 = _mm256_fmadd_pd(fdi1, vdf_id, vcol_off); \
            __m256i vci0 = seg_col8_cls(fdc0, fdc1, fddi0, fddi1, vt0_c, c0k, vzero_d, vcmax); \
            __m256i vci1 = seg_col8_cls(fdc0, fdc1, fddi0, fddi1, vt1_c, c1k, vzero_d, vcmax); \
            if (c0k < 0) vcoff0 = _mm256_add_epi32(_mm256_mullo_epi32(vci0, vcol_st), vp0_s); \
            if (c1k < 0) vcoff1 = _mm256_add_epi32(_mm256_mullo_epi32(vci1, vcol_st), vp1_s); \
            if (apply_col_rot && __builtin_expect(_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vci1)) != -1, 0)) { \
                __m256 cfr0 = (c0k >= 0) ? _mm256_set1_ps(col_cr_f[c0k]) : _mm256_i32gather_ps(col_cr_f, vci0, 4); \
                __m256 cfi0 = (c0k >= 0) ? _mm256_set1_ps(col_sr_f[c0k]) : _mm256_i32gather_ps(col_sr_f, vci0, 4); \
                __m256 cfr1 = (c1k >= 0) ? _mm256_set1_ps(col_cr_f[c1k]) : _mm256_i32gather_ps(col_cr_f, vci1, 4); \
                __m256 cfi1 = (c1k >= 0) ? _mm256_set1_ps(col_sr_f[c1k]) : _mm256_i32gather_ps(col_sr_f, vci1, 4); \
                vdr = _mm256_fmadd_ps(cfr1, cfr0, _mm256_mul_ps(cfi1, cfi0)); \
                vdi = _mm256_fmsub_ps(cfi1, cfr0, _mm256_mul_ps(cfr1, cfi0)); \
                need_rot = 1; \
            } \
        } \
        const double *fi_p = g_fi + g * ((int64_t)(K) * 8); \
        float *acc_p = g_acc + g * ((int64_t)(K) * 8); \
        uint32_t o0[K][8] __attribute__((aligned(32))), o1[K][8] __attribute__((aligned(32))); \
        __m256 ph_f[K]; \
        for (int k = 0; k < (K); k++) { \
            __m256d fi0 = _mm256_load_pd(fi_p + k * 8 + 0), fi1 = _mm256_load_pd(fi_p + k * 8 + 4); \
            ph_f[k] = reduce_neg_pd2_to_ps(_mm256_fmadd_pd(vc1_f, fi0, phsd0), _mm256_fmadd_pd(vc1_f, fi1, phsd1)); \
            _mm256_store_si256((__m256i *)o0[k], _mm256_add_epi32(seg_bin8_shl2(_mm256_add_pd(fi0, d0_0), _mm256_add_pd(fi1, d0_1), b_nonneg), vcoff0)); \
            _mm256_store_si256((__m256i *)o1[k], _mm256_add_epi32(seg_bin8_shl2(_mm256_add_pd(fi0, d1_0), _mm256_add_pd(fi1, d1_1), b_nonneg), vcoff1)); \
        } \
        int kp = 0; \
        for (; kp + 2 <= (K); kp += 2) { \
            __m256 sr0, cr0, sr1, cr1; \
            avx2_sincos_cycles_ps_x2(ph_f[kp], ph_f[kp + 1], &sr0, &cr0, &sr1, &cr1); \
            if (__builtin_expect(need_rot, 0)) { \
                __m256 n0 = cmulr_ps(cr0, sr0, vdr, vdi); sr0 = cmuli_ps(cr0, sr0, vdr, vdi); cr0 = n0; \
                __m256 n1 = cmulr_ps(cr1, sr1, vdr, vdi); sr1 = cmuli_ps(cr1, sr1, vdr, vdi); cr1 = n1; \
            } \
            { \
                __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi; \
                load8_fab_ps(sp1 + o1[kp][0], sp1 + o1[kp][1], sp1 + o1[kp][2], sp1 + o1[kp][3], \
                             sp1 + o1[kp][4], sp1 + o1[kp][5], sp1 + o1[kp][6], sp1 + o1[kp][7], &zar, &zai, &zbr, &zbi); \
                load8_fab_ps(sp0 + o0[kp][0], sp0 + o0[kp][1], sp0 + o0[kp][2], sp0 + o0[kp][3], \
                             sp0 + o0[kp][4], sp0 + o0[kp][5], sp0 + o0[kp][6], sp0 + o0[kp][7], &far, &fai, &fbr, &fbi); \
                far = _mm256_fmadd_ps(zar, cr0, _mm256_fnmadd_ps(zai, sr0, far)); \
                fai = _mm256_fmadd_ps(zar, sr0, _mm256_fmadd_ps(zai, cr0, fai)); \
                fbr = _mm256_fmadd_ps(zbr, cr0, _mm256_fnmadd_ps(zbi, sr0, fbr)); \
                fbi = _mm256_fmadd_ps(zbr, sr0, _mm256_fmadd_ps(zbi, cr0, fbi)); \
                assemble_2f_add_ps_f8(acc_p + kp * 8, far, fai, fbr, fbi, vB2, vA2, vC4); \
            } \
            { \
                __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi; \
                load8_fab_ps(sp1 + o1[kp + 1][0], sp1 + o1[kp + 1][1], sp1 + o1[kp + 1][2], sp1 + o1[kp + 1][3], \
                             sp1 + o1[kp + 1][4], sp1 + o1[kp + 1][5], sp1 + o1[kp + 1][6], sp1 + o1[kp + 1][7], &zar, &zai, &zbr, &zbi); \
                load8_fab_ps(sp0 + o0[kp + 1][0], sp0 + o0[kp + 1][1], sp0 + o0[kp + 1][2], sp0 + o0[kp + 1][3], \
                             sp0 + o0[kp + 1][4], sp0 + o0[kp + 1][5], sp0 + o0[kp + 1][6], sp0 + o0[kp + 1][7], &far, &fai, &fbr, &fbi); \
                far = _mm256_fmadd_ps(zar, cr1, _mm256_fnmadd_ps(zai, sr1, far)); \
                fai = _mm256_fmadd_ps(zar, sr1, _mm256_fmadd_ps(zai, cr1, fai)); \
                fbr = _mm256_fmadd_ps(zbr, cr1, _mm256_fnmadd_ps(zbi, sr1, fbr)); \
                fbi = _mm256_fmadd_ps(zbr, sr1, _mm256_fmadd_ps(zbi, cr1, fbi)); \
                assemble_2f_add_ps_f8(acc_p + (kp + 1) * 8, far, fai, fbr, fbi, vB2, vA2, vC4); \
            } \
        } \
        if (kp < (K)) { \
            __m256 sr0, cr0; \
            avx2_sincos_cycles_ps(ph_f[kp], &sr0, &cr0); \
            if (__builtin_expect(need_rot, 0)) { \
                __m256 n0 = cmulr_ps(cr0, sr0, vdr, vdi); sr0 = cmuli_ps(cr0, sr0, vdr, vdi); cr0 = n0; \
            } \
            __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi; \
            load8_fab_ps(sp1 + o1[kp][0], sp1 + o1[kp][1], sp1 + o1[kp][2], sp1 + o1[kp][3], \
                         sp1 + o1[kp][4], sp1 + o1[kp][5], sp1 + o1[kp][6], sp1 + o1[kp][7], &zar, &zai, &zbr, &zbi); \
            load8_fab_ps(sp0 + o0[kp][0], sp0 + o0[kp][1], sp0 + o0[kp][2], sp0 + o0[kp][3], \
                         sp0 + o0[kp][4], sp0 + o0[kp][5], sp0 + o0[kp][6], sp0 + o0[kp][7], &far, &fai, &fbr, &fbi); \
            far = _mm256_fmadd_ps(zar, cr0, _mm256_fnmadd_ps(zai, sr0, far)); \
            fai = _mm256_fmadd_ps(zar, sr0, _mm256_fmadd_ps(zai, cr0, fai)); \
            fbr = _mm256_fmadd_ps(zbr, cr0, _mm256_fnmadd_ps(zbi, sr0, fbr)); \
            fbi = _mm256_fmadd_ps(zbr, sr0, _mm256_fmadd_ps(zbi, cr0, fbi)); \
            assemble_2f_add_ps_f8(acc_p + kp * 8, far, fai, fbr, fbi, vB2, vA2, vC4); \
        } \
    } \
}

DEFINE_SEGCOMB_G2_CLS(4)
DEFINE_SEGCOMB_G2_CLS(3)
DEFINE_SEGCOMB_G2_CLS(2)
DEFINE_SEGCOMB_G2_CLS(1)
#undef DEFINE_SEGCOMB_G2_CLS

/* Class-grouped 8-class x K-template AVX2 leaf for G == 3, Mode 2 (EXACT). */
#define DEFINE_SEGCOMB_G3_CLS(K) \
static __attribute__((noinline)) void segcomb_m2_g3_cls##K##_f32( \
    const float *sp0, const float *sp1, const float *sp2, int32_t c0k, int32_t c1k, int32_t c2k, \
    double t0s, double t1s, double t2s, int32_t p0_i, int32_t p1_i, int32_t p2_i, \
    double df, double off_u, double m2, int b_nonneg, \
    const double *restrict g_fdi, const double *restrict g_fddi, const double *restrict g_fi, \
    const float *restrict col_cr_f, const float *restrict col_sr_f, \
    uint32_t col_stride_u32, double fd0_lk, double inv_dfd, double cmax_d, \
    float *restrict g_acc, float B2f, float A2f, float C4f, int64_t g_lo, int64_t g_hi, \
    int apply_col_rot) { \
    const double dt1 = t1s - t0s, dt2 = t2s - t0s; \
    const double c1_f = dt1 * df, c2_f = dt2 * df; \
    const double c1_fd = 0.5 * (t1s * t1s - t0s * t0s) * df, c2_fd = 0.5 * (t2s * t2s - t0s * t0s) * df; \
    const double c1_fdd = 2.0 * ((t1s * t1s * t1s - t0s * t0s * t0s) / 6.0 + 0.5 * dt1 * m2) * df; \
    const double c2_fdd = 2.0 * ((t2s * t2s * t2s - t0s * t0s * t0s) / 6.0 + 0.5 * dt2 * m2) * df; \
    const double c1_off = -off_u * c1_f, c2_off = -off_u * c2_f; \
    const double df_inv_dfd = df * inv_dfd, col_off = 0.5 - fd0_lk * inv_dfd; \
    const __m256d vt0 = _mm256_set1_pd(t0s), vt02 = _mm256_set1_pd(t0s * t0s); \
    const __m256d vt1 = _mm256_set1_pd(t1s), vt12 = _mm256_set1_pd(t1s * t1s); \
    const __m256d vt2 = _mm256_set1_pd(t2s), vt22 = _mm256_set1_pd(t2s * t2s); \
    const __m256d vc1_f = _mm256_set1_pd(c1_f), vc2_f = _mm256_set1_pd(c2_f); \
    const __m256d vdf_id = _mm256_set1_pd(df_inv_dfd), vcol_off = _mm256_set1_pd(col_off); \
    const __m256d vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd(cmax_d); \
    const __m256i vp0_s = _mm256_set1_epi32(seg_shl2_i32(p0_i)), vp1_s = _mm256_set1_epi32(seg_shl2_i32(p1_i)), vp2_s = _mm256_set1_epi32(seg_shl2_i32(p2_i)); \
    const __m256i vcol_st = _mm256_set1_epi32((int32_t)col_stride_u32); \
    const __m256 vB2 = _mm256_set1_ps(B2f), vA2 = _mm256_set1_ps(A2f), vC4 = _mm256_set1_ps(C4f); \
    const int all_const = (c0k >= 0 && c1k >= 0 && c2k >= 0); \
    const int rc1 = (all_const && apply_col_rot && c0k != c1k), rc2 = (all_const && apply_col_rot && c0k != c2k); \
    const __m256 vdr1_c = _mm256_set1_ps(rc1 ? (col_cr_f[c1k] * col_cr_f[c0k] + col_sr_f[c1k] * col_sr_f[c0k]) : 1.0f); \
    const __m256 vdi1_c = _mm256_set1_ps(rc1 ? (col_sr_f[c1k] * col_cr_f[c0k] - col_cr_f[c1k] * col_sr_f[c0k]) : 0.0f); \
    const __m256 vdr2_c = _mm256_set1_ps(rc2 ? (col_cr_f[c2k] * col_cr_f[c0k] + col_sr_f[c2k] * col_sr_f[c0k]) : 1.0f); \
    const __m256 vdi2_c = _mm256_set1_ps(rc2 ? (col_sr_f[c2k] * col_cr_f[c0k] - col_cr_f[c2k] * col_sr_f[c0k]) : 0.0f); \
    for (int64_t g = g_lo; g < g_hi; g++) { \
        const __m256d fdi0 = _mm256_load_pd(g_fdi + g * 8 + 0), fdi1 = _mm256_load_pd(g_fdi + g * 8 + 4); \
        const __m256d fddi0 = _mm256_load_pd(g_fddi + g * 8 + 0), fddi1 = _mm256_load_pd(g_fddi + g * 8 + 4); \
        const __m256d d0_0 = _mm256_fmadd_pd(fddi0, vt02, _mm256_mul_pd(fdi0, vt0)); \
        const __m256d d0_1 = _mm256_fmadd_pd(fddi1, vt02, _mm256_mul_pd(fdi1, vt0)); \
        const __m256d d1_0 = _mm256_fmadd_pd(fddi0, vt12, _mm256_mul_pd(fdi0, vt1)); \
        const __m256d d1_1 = _mm256_fmadd_pd(fddi1, vt12, _mm256_mul_pd(fdi1, vt1)); \
        const __m256d d2_0 = _mm256_fmadd_pd(fddi0, vt22, _mm256_mul_pd(fdi0, vt2)); \
        const __m256d d2_1 = _mm256_fmadd_pd(fddi1, vt22, _mm256_mul_pd(fdi1, vt2)); \
        const __m256d ph1sd0 = _mm256_fmadd_pd(_mm256_set1_pd(c1_fdd), fddi0, _mm256_fmadd_pd(_mm256_set1_pd(c1_fd), fdi0, _mm256_set1_pd(c1_off))); \
        const __m256d ph1sd1 = _mm256_fmadd_pd(_mm256_set1_pd(c1_fdd), fddi1, _mm256_fmadd_pd(_mm256_set1_pd(c1_fd), fdi1, _mm256_set1_pd(c1_off))); \
        const __m256d ph2sd0 = _mm256_fmadd_pd(_mm256_set1_pd(c2_fdd), fddi0, _mm256_fmadd_pd(_mm256_set1_pd(c2_fd), fdi0, _mm256_set1_pd(c2_off))); \
        const __m256d ph2sd1 = _mm256_fmadd_pd(_mm256_set1_pd(c2_fdd), fddi1, _mm256_fmadd_pd(_mm256_set1_pd(c2_fd), fdi1, _mm256_set1_pd(c2_off))); \
        __m256i vcoff0 = vp0_s, vcoff1 = vp1_s, vcoff2 = vp2_s; \
        __m256 vdr1 = vdr1_c, vdi1 = vdi1_c, vdr2 = vdr2_c, vdi2 = vdi2_c; \
        int nr1 = rc1, nr2 = rc2; \
        if (!all_const) { \
            __m256d fdc0 = _mm256_fmadd_pd(fdi0, vdf_id, vcol_off), fdc1 = _mm256_fmadd_pd(fdi1, vdf_id, vcol_off); \
            __m256i vci0 = seg_col8_cls(fdc0, fdc1, fddi0, fddi1, _mm256_set1_pd(2.0 * t0s * df_inv_dfd), c0k, vzero_d, vcmax); \
            __m256i vci1 = seg_col8_cls(fdc0, fdc1, fddi0, fddi1, _mm256_set1_pd(2.0 * t1s * df_inv_dfd), c1k, vzero_d, vcmax); \
            __m256i vci2 = seg_col8_cls(fdc0, fdc1, fddi0, fddi1, _mm256_set1_pd(2.0 * t2s * df_inv_dfd), c2k, vzero_d, vcmax); \
            if (c0k < 0) vcoff0 = _mm256_add_epi32(_mm256_mullo_epi32(vci0, vcol_st), vp0_s); \
            if (c1k < 0) vcoff1 = _mm256_add_epi32(_mm256_mullo_epi32(vci1, vcol_st), vp1_s); \
            if (c2k < 0) vcoff2 = _mm256_add_epi32(_mm256_mullo_epi32(vci2, vcol_st), vp2_s); \
            if (apply_col_rot) { \
                nr1 = (_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vci1)) != -1); \
                nr2 = (_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vci2)) != -1); \
                if (__builtin_expect(nr1 | nr2, 0)) { \
                    __m256 cfr0 = (c0k >= 0) ? _mm256_set1_ps(col_cr_f[c0k]) : _mm256_i32gather_ps(col_cr_f, vci0, 4); \
                    __m256 cfi0 = (c0k >= 0) ? _mm256_set1_ps(col_sr_f[c0k]) : _mm256_i32gather_ps(col_sr_f, vci0, 4); \
                    if (nr1) { \
                        __m256 cfr = (c1k >= 0) ? _mm256_set1_ps(col_cr_f[c1k]) : _mm256_i32gather_ps(col_cr_f, vci1, 4); \
                        __m256 cfi = (c1k >= 0) ? _mm256_set1_ps(col_sr_f[c1k]) : _mm256_i32gather_ps(col_sr_f, vci1, 4); \
                        vdr1 = _mm256_fmadd_ps(cfr, cfr0, _mm256_mul_ps(cfi, cfi0)); \
                        vdi1 = _mm256_fmsub_ps(cfi, cfr0, _mm256_mul_ps(cfr, cfi0)); \
                    } \
                    if (nr2) { \
                        __m256 cfr = (c2k >= 0) ? _mm256_set1_ps(col_cr_f[c2k]) : _mm256_i32gather_ps(col_cr_f, vci2, 4); \
                        __m256 cfi = (c2k >= 0) ? _mm256_set1_ps(col_sr_f[c2k]) : _mm256_i32gather_ps(col_sr_f, vci2, 4); \
                        vdr2 = _mm256_fmadd_ps(cfr, cfr0, _mm256_mul_ps(cfi, cfi0)); \
                        vdi2 = _mm256_fmsub_ps(cfi, cfr0, _mm256_mul_ps(cfr, cfi0)); \
                    } \
                } \
            } \
        } \
        const double *fi_p = g_fi + g * ((int64_t)(K) * 8); \
        float *acc_p = g_acc + g * ((int64_t)(K) * 8); \
        uint32_t o0[K][8] __attribute__((aligned(32))), o1[K][8] __attribute__((aligned(32))), o2[K][8] __attribute__((aligned(32))); \
        __m256 ph1_a[K], ph2_a[K]; \
        for (int k = 0; k < (K); k++) { \
            __m256d fi0 = _mm256_load_pd(fi_p + k * 8 + 0), fi1 = _mm256_load_pd(fi_p + k * 8 + 4); \
            ph1_a[k] = reduce_neg_pd2_to_ps(_mm256_fmadd_pd(vc1_f, fi0, ph1sd0), _mm256_fmadd_pd(vc1_f, fi1, ph1sd1)); \
            ph2_a[k] = reduce_neg_pd2_to_ps(_mm256_fmadd_pd(vc2_f, fi0, ph2sd0), _mm256_fmadd_pd(vc2_f, fi1, ph2sd1)); \
            _mm256_store_si256((__m256i *)o0[k], _mm256_add_epi32(seg_bin8_shl2(_mm256_add_pd(fi0, d0_0), _mm256_add_pd(fi1, d0_1), b_nonneg), vcoff0)); \
            _mm256_store_si256((__m256i *)o1[k], _mm256_add_epi32(seg_bin8_shl2(_mm256_add_pd(fi0, d1_0), _mm256_add_pd(fi1, d1_1), b_nonneg), vcoff1)); \
            _mm256_store_si256((__m256i *)o2[k], _mm256_add_epi32(seg_bin8_shl2(_mm256_add_pd(fi0, d2_0), _mm256_add_pd(fi1, d2_1), b_nonneg), vcoff2)); \
        } \
        for (int k = 0; k < (K); k++) { \
            __m256 sr1, cr1, sr2, cr2; \
            avx2_sincos_cycles_ps_x2(ph1_a[k], ph2_a[k], &sr1, &cr1, &sr2, &cr2); \
            if (__builtin_expect(nr1, 0)) { __m256 n = cmulr_ps(cr1, sr1, vdr1, vdi1); sr1 = cmuli_ps(cr1, sr1, vdr1, vdi1); cr1 = n; } \
            if (__builtin_expect(nr2, 0)) { __m256 n = cmulr_ps(cr2, sr2, vdr2, vdi2); sr2 = cmuli_ps(cr2, sr2, vdr2, vdi2); cr2 = n; } \
            __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi; \
            load8_fab_ps(sp0 + o0[k][0], sp0 + o0[k][1], sp0 + o0[k][2], sp0 + o0[k][3], sp0 + o0[k][4], sp0 + o0[k][5], sp0 + o0[k][6], sp0 + o0[k][7], &far, &fai, &fbr, &fbi); \
            load8_fab_ps(sp1 + o1[k][0], sp1 + o1[k][1], sp1 + o1[k][2], sp1 + o1[k][3], sp1 + o1[k][4], sp1 + o1[k][5], sp1 + o1[k][6], sp1 + o1[k][7], &zar, &zai, &zbr, &zbi); \
            far = _mm256_fmadd_ps(zar, cr1, _mm256_fnmadd_ps(zai, sr1, far)); fai = _mm256_fmadd_ps(zar, sr1, _mm256_fmadd_ps(zai, cr1, fai)); \
            fbr = _mm256_fmadd_ps(zbr, cr1, _mm256_fnmadd_ps(zbi, sr1, fbr)); fbi = _mm256_fmadd_ps(zbr, sr1, _mm256_fmadd_ps(zbi, cr1, fbi)); \
            load8_fab_ps(sp2 + o2[k][0], sp2 + o2[k][1], sp2 + o2[k][2], sp2 + o2[k][3], sp2 + o2[k][4], sp2 + o2[k][5], sp2 + o2[k][6], sp2 + o2[k][7], &zar, &zai, &zbr, &zbi); \
            far = _mm256_fmadd_ps(zar, cr2, _mm256_fnmadd_ps(zai, sr2, far)); fai = _mm256_fmadd_ps(zar, sr2, _mm256_fmadd_ps(zai, cr2, fai)); \
            fbr = _mm256_fmadd_ps(zbr, cr2, _mm256_fnmadd_ps(zbi, sr2, fbr)); fbi = _mm256_fmadd_ps(zbr, sr2, _mm256_fmadd_ps(zbi, cr2, fbi)); \
            assemble_2f_add_ps_f8(acc_p + k * 8, far, fai, fbr, fbi, vB2, vA2, vC4); \
        } \
    } \
}

DEFINE_SEGCOMB_G3_CLS(4)
DEFINE_SEGCOMB_G3_CLS(3)
DEFINE_SEGCOMB_G3_CLS(2)
DEFINE_SEGCOMB_G3_CLS(1)
#undef DEFINE_SEGCOMB_G3_CLS

/* Class-grouped 8-class x K-template AVX2 leaf for G == 4, Mode 2 (const AND non-const col, 100% vectorized, EXACT). */
#define DEFINE_SEGCOMB_G4_CLS(K) \
static __attribute__((noinline)) void segcomb_m2_g4_cls##K##_f32( \
    const float *const *b_sp, const int32_t *b_c, const double *b_t, const int32_t *b_p, \
    double df, double off_u, double m2, int b_nonneg, \
    const double *restrict g_fdi, const double *restrict g_fddi, const double *restrict g_fi, \
    const float *restrict col_cr_f, const float *restrict col_sr_f, \
    uint32_t col_stride_u32, double fd0_lk, double inv_dfd, double cmax_d, \
    float *restrict g_acc, float B2f, float A2f, float C4f, int64_t g_lo, int64_t g_hi, \
    int apply_col_rot) { \
    const double t0 = b_t[0], t1 = b_t[1], t2 = b_t[2], t3 = b_t[3]; \
    const double dt1 = t1 - t0, dt2 = t2 - t0, dt3 = t3 - t0; \
    const double c1_f = dt1 * df, c2_f = dt2 * df, c3_f = dt3 * df; \
    const double c1_fd = 0.5 * (t1 * t1 - t0 * t0) * df, c2_fd = 0.5 * (t2 * t2 - t0 * t0) * df, c3_fd = 0.5 * (t3 * t3 - t0 * t0) * df; \
    const double c1_fdd = 2.0 * ((t1 * t1 * t1 - t0 * t0 * t0) / 6.0 + 0.5 * dt1 * m2) * df; \
    const double c2_fdd = 2.0 * ((t2 * t2 * t2 - t0 * t0 * t0) / 6.0 + 0.5 * dt2 * m2) * df; \
    const double c3_fdd = 2.0 * ((t3 * t3 * t3 - t0 * t0 * t0) / 6.0 + 0.5 * dt3 * m2) * df; \
    const double c1_off = -off_u * c1_f, c2_off = -off_u * c2_f, c3_off = -off_u * c3_f; \
    const double df_inv_dfd = df * inv_dfd, col_off = 0.5 - fd0_lk * inv_dfd; \
    const float *sp0 = b_sp[0], *sp1 = b_sp[1], *sp2 = b_sp[2], *sp3 = b_sp[3]; \
    const int32_t c0k = b_c[0], c1k = b_c[1], c2k = b_c[2], c3k = b_c[3]; \
    const __m256d vdf_id = _mm256_set1_pd(df_inv_dfd), vcol_off = _mm256_set1_pd(col_off); \
    const __m256d vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd(cmax_d); \
    const __m256i vcol_st = _mm256_set1_epi32((int32_t)col_stride_u32); \
    const __m256 vB2 = _mm256_set1_ps(B2f), vA2 = _mm256_set1_ps(A2f), vC4 = _mm256_set1_ps(C4f); \
    const int all_const = (c0k >= 0 && c1k >= 0 && c2k >= 0 && c3k >= 0); \
    for (int64_t g = g_lo; g < g_hi; g++) { \
        const __m256d fdi0 = _mm256_load_pd(g_fdi + g * 8 + 0), fdi1 = _mm256_load_pd(g_fdi + g * 8 + 4); \
        const __m256d fddi0 = _mm256_load_pd(g_fddi + g * 8 + 0), fddi1 = _mm256_load_pd(g_fddi + g * 8 + 4); \
        double d_s[4][8] __attribute__((aligned(32))); \
        __m256i vcoff[4]; \
        __m256 vdr[4] = {_mm256_setzero_ps(), _mm256_setzero_ps(), _mm256_setzero_ps(), _mm256_setzero_ps()}; \
        __m256 vdi[4] = {_mm256_setzero_ps(), _mm256_setzero_ps(), _mm256_setzero_ps(), _mm256_setzero_ps()}; \
        int nr[4] = {0, 0, 0, 0}; \
        __m256i vci0 = _mm256_setzero_si256(); \
        __m256d fdc0 = _mm256_setzero_pd(), fdc1 = _mm256_setzero_pd(); \
        if (!all_const) { \
            fdc0 = _mm256_fmadd_pd(fdi0, vdf_id, vcol_off); \
            fdc1 = _mm256_fmadd_pd(fdi1, vdf_id, vcol_off); \
        } \
        __m256 cfr0 = _mm256_setzero_ps(), cfi0 = _mm256_setzero_ps(); \
        for (int j = 0; j < 4; j++) { \
            const double tj = b_t[j]; \
            const __m256d vt = _mm256_set1_pd(tj), vt2 = _mm256_set1_pd(tj * tj); \
            _mm256_store_pd(d_s[j] + 0, _mm256_fmadd_pd(fddi0, vt2, _mm256_mul_pd(fdi0, vt))); \
            _mm256_store_pd(d_s[j] + 4, _mm256_fmadd_pd(fddi1, vt2, _mm256_mul_pd(fdi1, vt))); \
            __m256i vp_s = _mm256_set1_epi32(seg_shl2_i32(b_p[j])); \
            int32_t cjk = b_c[j]; \
            __m256i vcij = (cjk >= 0) ? _mm256_set1_epi32(cjk) \
                                      : seg_col8_cls(fdc0, fdc1, fddi0, fddi1, _mm256_set1_pd(2.0 * tj * df_inv_dfd), cjk, vzero_d, vcmax); \
            vcoff[j] = (cjk >= 0) ? vp_s : _mm256_add_epi32(_mm256_mullo_epi32(vcij, vcol_st), vp_s); \
            if (j == 0) { \
                vci0 = vcij; \
                if (apply_col_rot) { \
                    cfr0 = (c0k >= 0) ? _mm256_set1_ps(col_cr_f[c0k]) : _mm256_i32gather_ps(col_cr_f, vci0, 4); \
                    cfi0 = (c0k >= 0) ? _mm256_set1_ps(col_sr_f[c0k]) : _mm256_i32gather_ps(col_sr_f, vci0, 4); \
                } \
            } else if (apply_col_rot) { \
                int diff = (c0k >= 0 && cjk >= 0) ? (c0k != cjk) : (_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vcij)) != -1); \
                if (__builtin_expect(diff, 0)) { \
                    __m256 cfr = (cjk >= 0) ? _mm256_set1_ps(col_cr_f[cjk]) : _mm256_i32gather_ps(col_cr_f, vcij, 4); \
                    __m256 cfi = (cjk >= 0) ? _mm256_set1_ps(col_sr_f[cjk]) : _mm256_i32gather_ps(col_sr_f, vcij, 4); \
                    vdr[j] = _mm256_fmadd_ps(cfr, cfr0, _mm256_mul_ps(cfi, cfi0)); \
                    vdi[j] = _mm256_fmsub_ps(cfi, cfr0, _mm256_mul_ps(cfr, cfi0)); \
                    nr[j] = 1; \
                } \
            } \
        } \
        const __m256d ph1sd0 = _mm256_fmadd_pd(_mm256_set1_pd(c1_fdd), fddi0, _mm256_fmadd_pd(_mm256_set1_pd(c1_fd), fdi0, _mm256_set1_pd(c1_off))); \
        const __m256d ph1sd1 = _mm256_fmadd_pd(_mm256_set1_pd(c1_fdd), fddi1, _mm256_fmadd_pd(_mm256_set1_pd(c1_fd), fdi1, _mm256_set1_pd(c1_off))); \
        const __m256d ph2sd0 = _mm256_fmadd_pd(_mm256_set1_pd(c2_fdd), fddi0, _mm256_fmadd_pd(_mm256_set1_pd(c2_fd), fdi0, _mm256_set1_pd(c2_off))); \
        const __m256d ph2sd1 = _mm256_fmadd_pd(_mm256_set1_pd(c2_fdd), fddi1, _mm256_fmadd_pd(_mm256_set1_pd(c2_fd), fdi1, _mm256_set1_pd(c2_off))); \
        const __m256d ph3sd0 = _mm256_fmadd_pd(_mm256_set1_pd(c3_fdd), fddi0, _mm256_fmadd_pd(_mm256_set1_pd(c3_fd), fdi0, _mm256_set1_pd(c3_off))); \
        const __m256d ph3sd1 = _mm256_fmadd_pd(_mm256_set1_pd(c3_fdd), fddi1, _mm256_fmadd_pd(_mm256_set1_pd(c3_fd), fdi1, _mm256_set1_pd(c3_off))); \
        const double *fi_p = g_fi + g * ((int64_t)(K) * 8); \
        float *acc_p = g_acc + g * ((int64_t)(K) * 8); \
        uint32_t o0[K][8] __attribute__((aligned(32))), o1[K][8] __attribute__((aligned(32))); \
        uint32_t o2[K][8] __attribute__((aligned(32))), o3[K][8] __attribute__((aligned(32))); \
        __m256 ph1[K], ph2[K], ph3[K]; \
        for (int k = 0; k < (K); k++) { \
            __m256d fi0 = _mm256_load_pd(fi_p + k * 8 + 0), fi1 = _mm256_load_pd(fi_p + k * 8 + 4); \
            ph1[k] = reduce_neg_pd2_to_ps(_mm256_fmadd_pd(_mm256_set1_pd(c1_f), fi0, ph1sd0), _mm256_fmadd_pd(_mm256_set1_pd(c1_f), fi1, ph1sd1)); \
            ph2[k] = reduce_neg_pd2_to_ps(_mm256_fmadd_pd(_mm256_set1_pd(c2_f), fi0, ph2sd0), _mm256_fmadd_pd(_mm256_set1_pd(c2_f), fi1, ph2sd1)); \
            ph3[k] = reduce_neg_pd2_to_ps(_mm256_fmadd_pd(_mm256_set1_pd(c3_f), fi0, ph3sd0), _mm256_fmadd_pd(_mm256_set1_pd(c3_f), fi1, ph3sd1)); \
            _mm256_store_si256((__m256i *)o0[k], _mm256_add_epi32(seg_bin8_shl2(_mm256_add_pd(fi0, _mm256_load_pd(d_s[0])), _mm256_add_pd(fi1, _mm256_load_pd(d_s[0] + 4)), b_nonneg), vcoff[0])); \
            _mm256_store_si256((__m256i *)o1[k], _mm256_add_epi32(seg_bin8_shl2(_mm256_add_pd(fi0, _mm256_load_pd(d_s[1])), _mm256_add_pd(fi1, _mm256_load_pd(d_s[1] + 4)), b_nonneg), vcoff[1])); \
            _mm256_store_si256((__m256i *)o2[k], _mm256_add_epi32(seg_bin8_shl2(_mm256_add_pd(fi0, _mm256_load_pd(d_s[2])), _mm256_add_pd(fi1, _mm256_load_pd(d_s[2] + 4)), b_nonneg), vcoff[2])); \
            _mm256_store_si256((__m256i *)o3[k], _mm256_add_epi32(seg_bin8_shl2(_mm256_add_pd(fi0, _mm256_load_pd(d_s[3])), _mm256_add_pd(fi1, _mm256_load_pd(d_s[3] + 4)), b_nonneg), vcoff[3])); \
        } \
        __m256 cr1[K], sr1[K], cr2[K], sr2[K], cr3[K], sr3[K]; \
        int kp = 0; \
        for (; kp + 2 <= (K); kp += 2) { \
            avx2_sincos_cycles_ps_x2(ph1[kp], ph2[kp], &sr1[kp], &cr1[kp], &sr2[kp], &cr2[kp]); \
            avx2_sincos_cycles_ps_x2(ph3[kp], ph1[kp + 1], &sr3[kp], &cr3[kp], &sr1[kp + 1], &cr1[kp + 1]); \
            avx2_sincos_cycles_ps_x2(ph2[kp + 1], ph3[kp + 1], &sr2[kp + 1], &cr2[kp + 1], &sr3[kp + 1], &cr3[kp + 1]); \
        } \
        if (kp < (K)) { \
            avx2_sincos_cycles_ps_x2(ph1[kp], ph2[kp], &sr1[kp], &cr1[kp], &sr2[kp], &cr2[kp]); \
            avx2_sincos_cycles_ps(ph3[kp], &sr3[kp], &cr3[kp]); \
        } \
        for (int k = 0; k < (K); k++) { \
            __m256 c1 = cr1[k], s1 = sr1[k], c2 = cr2[k], s2 = sr2[k], c3 = cr3[k], s3 = sr3[k]; \
            if (__builtin_expect(nr[1], 0)) { __m256 n = cmulr_ps(c1, s1, vdr[1], vdi[1]); s1 = cmuli_ps(c1, s1, vdr[1], vdi[1]); c1 = n; } \
            if (__builtin_expect(nr[2], 0)) { __m256 n = cmulr_ps(c2, s2, vdr[2], vdi[2]); s2 = cmuli_ps(c2, s2, vdr[2], vdi[2]); c2 = n; } \
            if (__builtin_expect(nr[3], 0)) { __m256 n = cmulr_ps(c3, s3, vdr[3], vdi[3]); s3 = cmuli_ps(c3, s3, vdr[3], vdi[3]); c3 = n; } \
            __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi; \
            load8_fab_ps(sp0 + o0[k][0], sp0 + o0[k][1], sp0 + o0[k][2], sp0 + o0[k][3], sp0 + o0[k][4], sp0 + o0[k][5], sp0 + o0[k][6], sp0 + o0[k][7], &far, &fai, &fbr, &fbi); \
            load8_fab_ps(sp1 + o1[k][0], sp1 + o1[k][1], sp1 + o1[k][2], sp1 + o1[k][3], sp1 + o1[k][4], sp1 + o1[k][5], sp1 + o1[k][6], sp1 + o1[k][7], &zar, &zai, &zbr, &zbi); \
            far = _mm256_fmadd_ps(zar, c1, _mm256_fnmadd_ps(zai, s1, far)); fai = _mm256_fmadd_ps(zar, s1, _mm256_fmadd_ps(zai, c1, fai)); \
            fbr = _mm256_fmadd_ps(zbr, c1, _mm256_fnmadd_ps(zbi, s1, fbr)); fbi = _mm256_fmadd_ps(zbr, s1, _mm256_fmadd_ps(zbi, c1, fbi)); \
            load8_fab_ps(sp2 + o2[k][0], sp2 + o2[k][1], sp2 + o2[k][2], sp2 + o2[k][3], sp2 + o2[k][4], sp2 + o2[k][5], sp2 + o2[k][6], sp2 + o2[k][7], &zar, &zai, &zbr, &zbi); \
            far = _mm256_fmadd_ps(zar, c2, _mm256_fnmadd_ps(zai, s2, far)); fai = _mm256_fmadd_ps(zar, s2, _mm256_fmadd_ps(zai, c2, fai)); \
            fbr = _mm256_fmadd_ps(zbr, c2, _mm256_fnmadd_ps(zbi, s2, fbr)); fbi = _mm256_fmadd_ps(zbr, s2, _mm256_fmadd_ps(zbi, c2, fbi)); \
            load8_fab_ps(sp3 + o3[k][0], sp3 + o3[k][1], sp3 + o3[k][2], sp3 + o3[k][3], sp3 + o3[k][4], sp3 + o3[k][5], sp3 + o3[k][6], sp3 + o3[k][7], &zar, &zai, &zbr, &zbi); \
            far = _mm256_fmadd_ps(zar, c3, _mm256_fnmadd_ps(zai, s3, far)); fai = _mm256_fmadd_ps(zar, s3, _mm256_fmadd_ps(zai, c3, fai)); \
            fbr = _mm256_fmadd_ps(zbr, c3, _mm256_fnmadd_ps(zbi, s3, fbr)); fbi = _mm256_fmadd_ps(zbr, s3, _mm256_fmadd_ps(zbi, c3, fbi)); \
            assemble_2f_add_ps_f8(acc_p + k * 8, far, fai, fbr, fbi, vB2, vA2, vC4); \
        } \
    } \
}

DEFINE_SEGCOMB_G4_CLS(4)
DEFINE_SEGCOMB_G4_CLS(3)
DEFINE_SEGCOMB_G4_CLS(2)
DEFINE_SEGCOMB_G4_CLS(1)
#undef DEFINE_SEGCOMB_G4_CLS

/* Class-grouped 8-class x K-template AVX2 leaf for 5 <= G <= 32, Mode 2:
 * shares d2/d3 cubic recurrence seeds (2 of 3 sincos!), column lookup, column rotation, and spin-down
 * bin shifts across all K templates of each (fd, fdd) class; runs zero-spill Phase A + Phase B (EXACT). */
#define DEFINE_SEGCOMB_GN_CLS(K) \
static __attribute__((noinline)) void segcomb_m2_gN_cls##K##_f32( \
    const float *const *b_sp, const int32_t *b_c, const double *b_t, const int32_t *b_p, \
    int32_t G, int is_unif, double h, double df, double off_u, double m2, int b_nonneg, \
    const double *restrict g_fdi, const double *restrict g_fddi, const double *restrict g_fi, \
    const float *restrict col_cr_f, const float *restrict col_sr_f, \
    uint32_t col_stride_u32, double fd0_lk, double inv_dfd, double cmax_d, \
    float *restrict g_acc, float B2f, float A2f, float C4f, int64_t g_lo, int64_t g_hi, \
    int apply_col_rot) { \
    const double a = b_t[0]; \
    const double t1_0 = a + h; \
    const double c1_f = h * df; \
    const double c1_fd = 0.5 * (t1_0 * t1_0 - a * a) * df; \
    const double c1_fdd = 2.0 * ((t1_0 * t1_0 * t1_0 - a * a * a) / 6.0 + 0.5 * h * m2) * df; \
    const double c1_off = -off_u * c1_f; \
    const double d2_fd = h * h * df; \
    const double d2_fdd = 2.0 * (a + h) * h * h * df; \
    const double d3_fdd = 2.0 * h * h * h * df; \
    const double df_inv_dfd = df * inv_dfd, col_off = 0.5 - fd0_lk * inv_dfd; \
    const int32_t c0k = b_c[0]; \
    const __m256d vdf_id = _mm256_set1_pd(df_inv_dfd), vcol_off = _mm256_set1_pd(col_off); \
    const __m256d vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd(cmax_d); \
    const __m256i vcol_st = _mm256_set1_epi32((int32_t)col_stride_u32); \
    const __m256 vB2 = _mm256_set1_ps(B2f), vA2 = _mm256_set1_ps(A2f), vC4 = _mm256_set1_ps(C4f); \
    for (int64_t g = g_lo; g < g_hi; g++) { \
        uint32_t o_all[K][32][8] __attribute__((aligned(32))); \
        float dr_s[32][8] __attribute__((aligned(32))), di_s[32][8] __attribute__((aligned(32))); \
        uint8_t nr[32]; \
        const double *fi_p = g_fi + g * ((int64_t)(K) * 8); \
        float *acc_p = g_acc + g * ((int64_t)(K) * 8); \
        const __m256d fdi0 = _mm256_load_pd(g_fdi + g * 8 + 0), fdi1 = _mm256_load_pd(g_fdi + g * 8 + 4); \
        const __m256d fddi0 = _mm256_load_pd(g_fddi + g * 8 + 0), fddi1 = _mm256_load_pd(g_fddi + g * 8 + 4); \
        __m256d fdc0 = _mm256_fmadd_pd(fdi0, vdf_id, vcol_off), fdc1 = _mm256_fmadd_pd(fdi1, vdf_id, vcol_off); \
        __m256i vci0 = _mm256_setzero_si256(); \
        __m256 cfr0 = _mm256_setzero_ps(), cfi0 = _mm256_setzero_ps(); \
        for (int32_t j = 0; j < G; j++) { \
            const double tj = b_t[j]; \
            const __m256d vt = _mm256_set1_pd(tj), vt2 = _mm256_set1_pd(tj * tj); \
            const __m256d dj0 = _mm256_fmadd_pd(fddi0, vt2, _mm256_mul_pd(fdi0, vt)); \
            const __m256d dj1 = _mm256_fmadd_pd(fddi1, vt2, _mm256_mul_pd(fdi1, vt)); \
            __m256i vp_s = _mm256_set1_epi32(seg_shl2_i32(b_p[j])); \
            int32_t cjk = b_c[j]; \
            __m256i vcij = (cjk >= 0) ? _mm256_set1_epi32(cjk) \
                                      : seg_col8_cls(fdc0, fdc1, fddi0, fddi1, _mm256_set1_pd(2.0 * tj * df_inv_dfd), cjk, vzero_d, vcmax); \
            __m256i vcoff = (cjk >= 0) ? vp_s : _mm256_add_epi32(_mm256_mullo_epi32(vcij, vcol_st), vp_s); \
            nr[j] = 0; \
            if (j == 0) { \
                vci0 = vcij; \
                if (apply_col_rot) { \
                    cfr0 = (c0k >= 0) ? _mm256_set1_ps(col_cr_f[c0k]) : _mm256_i32gather_ps(col_cr_f, vci0, 4); \
                    cfi0 = (c0k >= 0) ? _mm256_set1_ps(col_sr_f[c0k]) : _mm256_i32gather_ps(col_sr_f, vci0, 4); \
                } \
            } else if (apply_col_rot) { \
                int diff = (c0k >= 0 && cjk >= 0) ? (c0k != cjk) : (_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vcij)) != -1); \
                if (__builtin_expect(diff, 0)) { \
                    __m256 cfr = (cjk >= 0) ? _mm256_set1_ps(col_cr_f[cjk]) : _mm256_i32gather_ps(col_cr_f, vcij, 4); \
                    __m256 cfi = (cjk >= 0) ? _mm256_set1_ps(col_sr_f[cjk]) : _mm256_i32gather_ps(col_sr_f, vcij, 4); \
                    _mm256_store_ps(dr_s[j], _mm256_fmadd_ps(cfr, cfr0, _mm256_mul_ps(cfi, cfi0))); \
                    _mm256_store_ps(di_s[j], _mm256_fmsub_ps(cfi, cfr0, _mm256_mul_ps(cfr, cfi0))); \
                    nr[j] = 1; \
                } \
            } \
            for (int k = 0; k < (K); k++) { \
                __m256d fi0 = _mm256_load_pd(fi_p + k * 8 + 0), fi1 = _mm256_load_pd(fi_p + k * 8 + 4); \
                _mm256_store_si256((__m256i *)o_all[k][j], _mm256_add_epi32(seg_bin8_shl2(_mm256_add_pd(fi0, dj0), _mm256_add_pd(fi1, dj1), b_nonneg), vcoff)); \
            } \
        } \
        if (is_unif) { \
            __m256 d2_f = reduce_neg_pd2_to_ps( \
                _mm256_fmadd_pd(_mm256_set1_pd(d2_fdd), fddi0, _mm256_mul_pd(_mm256_set1_pd(d2_fd), fdi0)), \
                _mm256_fmadd_pd(_mm256_set1_pd(d2_fdd), fddi1, _mm256_mul_pd(_mm256_set1_pd(d2_fd), fdi1))); \
            __m256 d3_f = reduce_neg_pd2_to_ps(_mm256_mul_pd(_mm256_set1_pd(d3_fdd), fddi0), _mm256_mul_pd(_mm256_set1_pd(d3_fdd), fddi1)); \
            __m256d ph1sd0 = _mm256_fmadd_pd(_mm256_set1_pd(c1_fdd), fddi0, _mm256_fmadd_pd(_mm256_set1_pd(c1_fd), fdi0, _mm256_set1_pd(c1_off))); \
            __m256d ph1sd1 = _mm256_fmadd_pd(_mm256_set1_pd(c1_fdd), fddi1, _mm256_fmadd_pd(_mm256_set1_pd(c1_fd), fdi1, _mm256_set1_pd(c1_off))); \
            __m256 ph1[K]; \
            const __m256d vc1_f = _mm256_set1_pd(c1_f); \
            for (int k = 0; k < (K); k++) { \
                __m256d fi0 = _mm256_load_pd(fi_p + k * 8 + 0), fi1 = _mm256_load_pd(fi_p + k * 8 + 4); \
                ph1[k] = reduce_neg_pd2_to_ps(_mm256_fmadd_pd(vc1_f, fi0, ph1sd0), _mm256_fmadd_pd(vc1_f, fi1, ph1sd1)); \
            } \
            __m256 e2r, e2i, d3r, d3i; \
            avx2_sincos_cycles_ps_x2(d2_f, d3_f, &e2i, &e2r, &d3i, &d3r); \
            float e2r_s[8] __attribute__((aligned(32))), e2i_s[8] __attribute__((aligned(32))); \
            float d3r_s[8] __attribute__((aligned(32))), d3i_s[8] __attribute__((aligned(32))); \
            _mm256_store_ps(e2r_s, e2r); _mm256_store_ps(e2i_s, e2i); \
            _mm256_store_ps(d3r_s, d3r); _mm256_store_ps(d3i_s, d3i); \
            __m256 zr_init[K], zi_init[K]; \
            int kp = 0; \
            for (; kp + 2 <= (K); kp += 2) avx2_sincos_cycles_ps_x2(ph1[kp], ph1[kp + 1], &zi_init[kp], &zr_init[kp], &zi_init[kp + 1], &zr_init[kp + 1]); \
            if (kp < (K)) avx2_sincos_cycles_ps(ph1[kp], &zi_init[kp], &zr_init[kp]); \
            for (int k = 0; k < (K); k++) { \
                __m256 zr = zr_init[k], zi = zi_init[k]; \
                __m256 le2r = _mm256_load_ps(e2r_s), le2i = _mm256_load_ps(e2i_s); \
                __m256 ld3r = _mm256_load_ps(d3r_s), ld3i = _mm256_load_ps(d3i_s); \
                __m256 d1r = cmulr_ps(zr, zi, le2r, le2i), d1i = cmuli_ps(zr, zi, le2r, le2i); \
                __m256 d2r = cmulr_ps(le2r, le2i, ld3r, ld3i), d2i = cmuli_ps(le2r, le2i, ld3r, ld3i); \
                __m256 far, fai, fbr, fbi; \
                const float *sp0 = b_sp[0]; \
                const uint32_t *o0 = o_all[k][0]; \
                load8_fab_ps(sp0 + o0[0], sp0 + o0[1], sp0 + o0[2], sp0 + o0[3], sp0 + o0[4], sp0 + o0[5], sp0 + o0[6], sp0 + o0[7], &far, &fai, &fbr, &fbi); \
                for (int32_t j = 1; j < G; j++) { \
                    __m256 cr = zr, sr = zi; \
                    if (__builtin_expect(nr[j], 0)) { \
                        __m256 vdr = _mm256_load_ps(dr_s[j]), vdi = _mm256_load_ps(di_s[j]); \
                        cr = cmulr_ps(zr, zi, vdr, vdi); sr = cmuli_ps(zr, zi, vdr, vdi); \
                    } \
                    const float *spj = b_sp[j]; \
                    const uint32_t *oj = o_all[k][j]; \
                    __m256 zar, zai, zbr, zbi; \
                    load8_fab_ps(spj + oj[0], spj + oj[1], spj + oj[2], spj + oj[3], spj + oj[4], spj + oj[5], spj + oj[6], spj + oj[7], &zar, &zai, &zbr, &zbi); \
                    far = _mm256_fmadd_ps(zar, cr, _mm256_fnmadd_ps(zai, sr, far)); \
                    fai = _mm256_fmadd_ps(zar, sr, _mm256_fmadd_ps(zai, cr, fai)); \
                    fbr = _mm256_fmadd_ps(zbr, cr, _mm256_fnmadd_ps(zbi, sr, fbr)); \
                    fbi = _mm256_fmadd_ps(zbr, sr, _mm256_fmadd_ps(zbi, cr, fbi)); \
                    if (j + 1 < G) { \
                        __m256 nzr = cmulr_ps(zr, zi, d1r, d1i), nzi = cmuli_ps(zr, zi, d1r, d1i); \
                        __m256 nd1r = cmulr_ps(d1r, d1i, d2r, d2i), nd1i = cmuli_ps(d1r, d1i, d2r, d2i); \
                        __m256 rd3r = _mm256_load_ps(d3r_s), rd3i = _mm256_load_ps(d3i_s); \
                        __m256 nd2r = cmulr_ps(d2r, d2i, rd3r, rd3i), nd2i = cmuli_ps(d2r, d2i, rd3r, rd3i); \
                        zr = nzr; zi = nzi; d1r = nd1r; d1i = nd1i; d2r = nd2r; d2i = nd2i; \
                    } \
                } \
                assemble_2f_add_ps_f8(acc_p + k * 8, far, fai, fbr, fbi, vB2, vA2, vC4); \
            } \
        } else { \
            float far_s[K][8] __attribute__((aligned(32))), fai_s[K][8] __attribute__((aligned(32))); \
            float fbr_s[K][8] __attribute__((aligned(32))), fbi_s[K][8] __attribute__((aligned(32))); \
            const float *sp0 = b_sp[0]; \
            for (int k = 0; k < (K); k++) { \
                __m256 a0, a1, b0, b1; \
                const uint32_t *o0 = o_all[k][0]; \
                load8_fab_ps(sp0 + o0[0], sp0 + o0[1], sp0 + o0[2], sp0 + o0[3], sp0 + o0[4], sp0 + o0[5], sp0 + o0[6], sp0 + o0[7], &a0, &a1, &b0, &b1); \
                _mm256_store_ps(far_s[k], a0); _mm256_store_ps(fai_s[k], a1); \
                _mm256_store_ps(fbr_s[k], b0); _mm256_store_ps(fbi_s[k], b1); \
            } \
            for (int32_t j = 1; j < G; j++) { \
                const double tj = b_t[j], dt = tj - a; \
                const double cj_f = dt * df, cj_fd = 0.5 * (tj * tj - a * a) * df; \
                const double cj_fdd = 2.0 * ((tj * tj * tj - a * a * a) / 6.0 + 0.5 * dt * m2) * df, cj_off = -off_u * cj_f; \
                __m256d phsd0 = _mm256_fmadd_pd(_mm256_set1_pd(cj_fdd), fddi0, _mm256_fmadd_pd(_mm256_set1_pd(cj_fd), fdi0, _mm256_set1_pd(cj_off))); \
                __m256d phsd1 = _mm256_fmadd_pd(_mm256_set1_pd(cj_fdd), fddi1, _mm256_fmadd_pd(_mm256_set1_pd(cj_fd), fdi1, _mm256_set1_pd(cj_off))); \
                const __m256d vcj_f = _mm256_set1_pd(cj_f); \
                const float *spj = b_sp[j]; \
                for (int k = 0; k < (K); k++) { \
                    __m256d fi0 = _mm256_load_pd(fi_p + k * 8 + 0), fi1 = _mm256_load_pd(fi_p + k * 8 + 4); \
                    __m256 ph = reduce_neg_pd2_to_ps(_mm256_fmadd_pd(vcj_f, fi0, phsd0), _mm256_fmadd_pd(vcj_f, fi1, phsd1)); \
                    __m256 sr, cr; avx2_sincos_cycles_ps(ph, &sr, &cr); \
                    if (__builtin_expect(nr[j], 0)) { \
                        __m256 vdr = _mm256_load_ps(dr_s[j]), vdi = _mm256_load_ps(di_s[j]); \
                        __m256 n = cmulr_ps(cr, sr, vdr, vdi); sr = cmuli_ps(cr, sr, vdr, vdi); cr = n; \
                    } \
                    __m256 zar, zai, zbr, zbi; \
                    const uint32_t *oj = o_all[k][j]; \
                    load8_fab_ps(spj + oj[0], spj + oj[1], spj + oj[2], spj + oj[3], spj + oj[4], spj + oj[5], spj + oj[6], spj + oj[7], &zar, &zai, &zbr, &zbi); \
                    _mm256_store_ps(far_s[k], _mm256_fmadd_ps(zar, cr, _mm256_fnmadd_ps(zai, sr, _mm256_load_ps(far_s[k])))); \
                    _mm256_store_ps(fai_s[k], _mm256_fmadd_ps(zar, sr, _mm256_fmadd_ps(zai, cr, _mm256_load_ps(fai_s[k])))); \
                    _mm256_store_ps(fbr_s[k], _mm256_fmadd_ps(zbr, cr, _mm256_fnmadd_ps(zbi, sr, _mm256_load_ps(fbr_s[k])))); \
                    _mm256_store_ps(fbi_s[k], _mm256_fmadd_ps(zbr, sr, _mm256_fmadd_ps(zbi, cr, _mm256_load_ps(fbi_s[k])))); \
                } \
            } \
            for (int k = 0; k < (K); k++) { \
                assemble_2f_add_ps_f8(acc_p + k * 8, _mm256_load_ps(far_s[k]), _mm256_load_ps(fai_s[k]), \
                                      _mm256_load_ps(fbr_s[k]), _mm256_load_ps(fbi_s[k]), vB2, vA2, vC4); \
            } \
        } \
    } \
}

DEFINE_SEGCOMB_GN_CLS(4)
DEFINE_SEGCOMB_GN_CLS(3)
DEFINE_SEGCOMB_GN_CLS(2)
DEFINE_SEGCOMB_GN_CLS(1)
#undef DEFINE_SEGCOMB_GN_CLS

/* 2D-bucketed constant-column 16-wide AVX2 leaf for G == 2, Mode 2:
 * consumes pre-scaled (fi, fdi, fddi), eliminates all column-index & mullo_epi32 work when c0k, c1k >= 0,
 * and precomputes scalar column rotation (dr_s, di_s) once per bucket (EXACT). */
static __attribute__((noinline)) void segcomb_m2_g2_bkt_f32(
    const float *sp0, const float *sp1, int32_t c0k, int32_t c1k,
    double t0s, double t1s, int32_t p0_i, int32_t p1_i,
    double df, double off_u, double m2,
    const double *restrict fi_src, const double *restrict fdi_src, const double *restrict fddi_src,
    const float *restrict col_cr_f, const float *restrict col_sr_f,
    uint32_t col_stride_u32, double fd0_lk, double inv_dfd, double cmax_d,
    float *restrict stat, float B2f, float A2f, float C4f, int64_t i_lo, int64_t i_hi,
    int apply_col_rot) {
    const double dt1 = t1s - t0s;
    const double c1_f = dt1 * df;
    const double c1_fd = 0.5 * (t1s * t1s - t0s * t0s) * df;
    const double c1_fdd = 2.0 * ((t1s * t1s * t1s - t0s * t0s * t0s) / 6.0 + 0.5 * dt1 * m2) * df;
    const double c1_off = -off_u * c1_f;
    const double df_inv_dfd = df * inv_dfd;
    const double col_off = 0.5 - fd0_lk * inv_dfd;

    const __m256d vt0 = _mm256_set1_pd(t0s), vt02 = _mm256_set1_pd(t0s * t0s);
    const __m256d vt1 = _mm256_set1_pd(t1s), vt12 = _mm256_set1_pd(t1s * t1s);
    const __m256d vc1_f = _mm256_set1_pd(c1_f), vc1_fd = _mm256_set1_pd(c1_fd);
    const __m256d vc1_fdd = _mm256_set1_pd(c1_fdd), vc1_off = _mm256_set1_pd(c1_off);
    const __m256i vp0_i = _mm256_set1_epi32(p0_i), vp1_i = _mm256_set1_epi32(p1_i);
    const __m256 vB2 = _mm256_set1_ps(B2f), vA2 = _mm256_set1_ps(A2f), vC4 = _mm256_set1_ps(C4f);

    int64_t i = i_lo;
    if (c0k >= 0 && c1k >= 0) {
        const int need_const_rot = (apply_col_rot && c0k != c1k);
        const float dr_s = need_const_rot ? (col_cr_f[c1k] * col_cr_f[c0k] + col_sr_f[c1k] * col_sr_f[c0k]) : 1.0f;
        const float di_s = need_const_rot ? (col_sr_f[c1k] * col_cr_f[c0k] - col_cr_f[c1k] * col_sr_f[c0k]) : 0.0f;
        const __m256 vdr = _mm256_set1_ps(dr_s), vdi = _mm256_set1_ps(di_s);
        for (; i + 16 <= i_hi; i += 16) {
            uint32_t o0[16] __attribute__((aligned(32)));
            uint32_t o1[16] __attribute__((aligned(32)));
            __m256 ph_f[2];
            for (int k = 0; k < 2; k++) {
                int64_t j = i + (int64_t)k * 8;
                __m256d fi0 = _mm256_loadu_pd(fi_src + j + 0), fi1 = _mm256_loadu_pd(fi_src + j + 4);
                __m256d fdi0 = _mm256_loadu_pd(fdi_src + j + 0), fdi1 = _mm256_loadu_pd(fdi_src + j + 4);
                __m256d fddi0 = _mm256_loadu_pd(fddi_src + j + 0), fddi1 = _mm256_loadu_pd(fddi_src + j + 4);

                __m256d ph0 = _mm256_fmadd_pd(vc1_fdd, fddi0, _mm256_fmadd_pd(vc1_fd, fdi0, _mm256_fmadd_pd(vc1_f, fi0, vc1_off)));
                __m256d ph1 = _mm256_fmadd_pd(vc1_fdd, fddi1, _mm256_fmadd_pd(vc1_fd, fdi1, _mm256_fmadd_pd(vc1_f, fi1, vc1_off)));
                ph_f[k] = reduce_neg_pd2_to_ps(ph0, ph1);

                __m128i b0l = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt02, _mm256_fmadd_pd(fdi0, vt0, fi0))));
                __m128i b0h = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt02, _mm256_fmadd_pd(fdi1, vt0, fi1))));
                __m128i b1l = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt12, _mm256_fmadd_pd(fdi0, vt1, fi0))));
                __m128i b1h = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt12, _mm256_fmadd_pd(fdi1, vt1, fi1))));
                _mm256_store_si256((__m256i *)(o0 + k * 8), _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(b0l), b0h, 1), vp0_i), 2));
                _mm256_store_si256((__m256i *)(o1 + k * 8), _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(b1l), b1h, 1), vp1_i), 2));
            }
            __m256 sr0, cr0, sr1, cr1;
            avx2_sincos_cycles_ps_x2(ph_f[0], ph_f[1], &sr0, &cr0, &sr1, &cr1);
            if (__builtin_expect(need_const_rot, 0)) {
                __m256 n0 = cmulr_ps(cr0, sr0, vdr, vdi); sr0 = cmuli_ps(cr0, sr0, vdr, vdi); cr0 = n0;
                __m256 n1 = cmulr_ps(cr1, sr1, vdr, vdi); sr1 = cmuli_ps(cr1, sr1, vdr, vdi); cr1 = n1;
            }
            {
                __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi;
                load8_fab_ps(sp1 + o1[0], sp1 + o1[1], sp1 + o1[2], sp1 + o1[3],
                             sp1 + o1[4], sp1 + o1[5], sp1 + o1[6], sp1 + o1[7], &zar, &zai, &zbr, &zbi);
                load8_fab_ps(sp0 + o0[0], sp0 + o0[1], sp0 + o0[2], sp0 + o0[3],
                             sp0 + o0[4], sp0 + o0[5], sp0 + o0[6], sp0 + o0[7], &far, &fai, &fbr, &fbi);
                far = _mm256_fmadd_ps(zar, cr0, _mm256_fnmadd_ps(zai, sr0, far));
                fai = _mm256_fmadd_ps(zar, sr0, _mm256_fmadd_ps(zai, cr0, fai));
                fbr = _mm256_fmadd_ps(zbr, cr0, _mm256_fnmadd_ps(zbi, sr0, fbr));
                fbi = _mm256_fmadd_ps(zbr, sr0, _mm256_fmadd_ps(zbi, cr0, fbi));
                assemble_2f_add_ps_f8(stat + i, far, fai, fbr, fbi, vB2, vA2, vC4);
            }
            {
                __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi;
                load8_fab_ps(sp1 + o1[8], sp1 + o1[9], sp1 + o1[10], sp1 + o1[11],
                             sp1 + o1[12], sp1 + o1[13], sp1 + o1[14], sp1 + o1[15], &zar, &zai, &zbr, &zbi);
                load8_fab_ps(sp0 + o0[8], sp0 + o0[9], sp0 + o0[10], sp0 + o0[11],
                             sp0 + o0[12], sp0 + o0[13], sp0 + o0[14], sp0 + o0[15], &far, &fai, &fbr, &fbi);
                far = _mm256_fmadd_ps(zar, cr1, _mm256_fnmadd_ps(zai, sr1, far));
                fai = _mm256_fmadd_ps(zar, sr1, _mm256_fmadd_ps(zai, cr1, fai));
                fbr = _mm256_fmadd_ps(zbr, cr1, _mm256_fnmadd_ps(zbi, sr1, fbr));
                fbi = _mm256_fmadd_ps(zbr, sr1, _mm256_fmadd_ps(zbi, cr1, fbi));
                assemble_2f_add_ps_f8(stat + i + 8, far, fai, fbr, fbi, vB2, vA2, vC4);
            }
        }
        for (; i + 8 <= i_hi; i += 8) {
            uint32_t o0[8] __attribute__((aligned(32))), o1[8] __attribute__((aligned(32)));
            __m256d fi0 = _mm256_loadu_pd(fi_src + i + 0), fi1 = _mm256_loadu_pd(fi_src + i + 4);
            __m256d fdi0 = _mm256_loadu_pd(fdi_src + i + 0), fdi1 = _mm256_loadu_pd(fdi_src + i + 4);
            __m256d fddi0 = _mm256_loadu_pd(fddi_src + i + 0), fddi1 = _mm256_loadu_pd(fddi_src + i + 4);
            __m256 ph_f = reduce_neg_pd2_to_ps(
                _mm256_fmadd_pd(vc1_fdd, fddi0, _mm256_fmadd_pd(vc1_fd, fdi0, _mm256_fmadd_pd(vc1_f, fi0, vc1_off))),
                _mm256_fmadd_pd(vc1_fdd, fddi1, _mm256_fmadd_pd(vc1_fd, fdi1, _mm256_fmadd_pd(vc1_f, fi1, vc1_off))));
            __m128i b0l = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt02, _mm256_fmadd_pd(fdi0, vt0, fi0))));
            __m128i b0h = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt02, _mm256_fmadd_pd(fdi1, vt0, fi1))));
            __m128i b1l = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt12, _mm256_fmadd_pd(fdi0, vt1, fi0))));
            __m128i b1h = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt12, _mm256_fmadd_pd(fdi1, vt1, fi1))));
            _mm256_store_si256((__m256i *)o0, _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(b0l), b0h, 1), vp0_i), 2));
            _mm256_store_si256((__m256i *)o1, _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(b1l), b1h, 1), vp1_i), 2));
            __m256 sr0, cr0;
            avx2_sincos_cycles_ps(ph_f, &sr0, &cr0);
            if (__builtin_expect(need_const_rot, 0)) {
                __m256 n0 = cmulr_ps(cr0, sr0, vdr, vdi); sr0 = cmuli_ps(cr0, sr0, vdr, vdi); cr0 = n0;
            }
            __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi;
            load8_fab_ps(sp1 + o1[0], sp1 + o1[1], sp1 + o1[2], sp1 + o1[3],
                         sp1 + o1[4], sp1 + o1[5], sp1 + o1[6], sp1 + o1[7], &zar, &zai, &zbr, &zbi);
            load8_fab_ps(sp0 + o0[0], sp0 + o0[1], sp0 + o0[2], sp0 + o0[3],
                         sp0 + o0[4], sp0 + o0[5], sp0 + o0[6], sp0 + o0[7], &far, &fai, &fbr, &fbi);
            far = _mm256_fmadd_ps(zar, cr0, _mm256_fnmadd_ps(zai, sr0, far));
            fai = _mm256_fmadd_ps(zar, sr0, _mm256_fmadd_ps(zai, cr0, fai));
            fbr = _mm256_fmadd_ps(zbr, cr0, _mm256_fnmadd_ps(zbi, sr0, fbr));
            fbi = _mm256_fmadd_ps(zbr, sr0, _mm256_fmadd_ps(zbi, cr0, fbi));
            assemble_2f_add_ps_f8(stat + i, far, fai, fbr, fbi, vB2, vA2, vC4);
        }
    } else {
        const __m256d vdf_id = _mm256_set1_pd(df_inv_dfd), vcol_off = _mm256_set1_pd(col_off);
        const __m256d vt0_c = _mm256_set1_pd(2.0 * t0s * df_inv_dfd), vt1_c = _mm256_set1_pd(2.0 * t1s * df_inv_dfd);
        const __m256d vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd(cmax_d);
        const __m256i vcol_st = _mm256_set1_epi32((int32_t)col_stride_u32);
        for (; i + 16 <= i_hi; i += 16) {
            uint32_t o0[16] __attribute__((aligned(32))), o1[16] __attribute__((aligned(32)));
            __m256 ph_f[2];
            __m256i vci0_s[2] = {_mm256_setzero_si256(), _mm256_setzero_si256()};
            __m256i vci1_s[2] = {_mm256_setzero_si256(), _mm256_setzero_si256()};
            int any_col_diff = 0;
            for (int k = 0; k < 2; k++) {
                int64_t j = i + (int64_t)k * 8;
                __m256d fi0 = _mm256_loadu_pd(fi_src + j + 0), fi1 = _mm256_loadu_pd(fi_src + j + 4);
                __m256d fdi0 = _mm256_loadu_pd(fdi_src + j + 0), fdi1 = _mm256_loadu_pd(fdi_src + j + 4);
                __m256d fddi0 = _mm256_loadu_pd(fddi_src + j + 0), fddi1 = _mm256_loadu_pd(fddi_src + j + 4);
                ph_f[k] = reduce_neg_pd2_to_ps(
                    _mm256_fmadd_pd(vc1_fdd, fddi0, _mm256_fmadd_pd(vc1_fd, fdi0, _mm256_fmadd_pd(vc1_f, fi0, vc1_off))),
                    _mm256_fmadd_pd(vc1_fdd, fddi1, _mm256_fmadd_pd(vc1_fd, fdi1, _mm256_fmadd_pd(vc1_f, fi1, vc1_off))));
                __m128i b0l = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt02, _mm256_fmadd_pd(fdi0, vt0, fi0))));
                __m128i b0h = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt02, _mm256_fmadd_pd(fdi1, vt0, fi1))));
                __m128i b1l = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt12, _mm256_fmadd_pd(fdi0, vt1, fi0))));
                __m128i b1h = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt12, _mm256_fmadd_pd(fdi1, vt1, fi1))));
                __m256i vo0 = _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(b0l), b0h, 1), vp0_i), 2);
                __m256i vo1 = _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(b1l), b1h, 1), vp1_i), 2);
                __m256d fdc0 = _mm256_fmadd_pd(fdi0, vdf_id, vcol_off), fdc1 = _mm256_fmadd_pd(fdi1, vdf_id, vcol_off);
                __m256i vci0, vci1;
                if (c0k >= 0) { vci0 = _mm256_set1_epi32(c0k); } else {
                    __m256d cl = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt0_c, fdc0)), vzero_d), vcmax);
                    __m256d ch = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt0_c, fdc1)), vzero_d), vcmax);
                    vci0 = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(cl)), _mm256_cvttpd_epi32(ch), 1);
                    vo0 = _mm256_add_epi32(_mm256_mullo_epi32(vci0, vcol_st), vo0);
                }
                if (c1k >= 0) { vci1 = _mm256_set1_epi32(c1k); } else {
                    __m256d cl = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt1_c, fdc0)), vzero_d), vcmax);
                    __m256d ch = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt1_c, fdc1)), vzero_d), vcmax);
                    vci1 = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(cl)), _mm256_cvttpd_epi32(ch), 1);
                    vo1 = _mm256_add_epi32(_mm256_mullo_epi32(vci1, vcol_st), vo1);
                }
                if (apply_col_rot) {
                    vci0_s[k] = vci0; vci1_s[k] = vci1;
                    any_col_diff |= (_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vci1)) != -1);
                }
                _mm256_store_si256((__m256i *)(o0 + k * 8), vo0);
                _mm256_store_si256((__m256i *)(o1 + k * 8), vo1);
            }
            __m256 sr0, cr0, sr1, cr1;
            avx2_sincos_cycles_ps_x2(ph_f[0], ph_f[1], &sr0, &cr0, &sr1, &cr1);
            if (apply_col_rot && __builtin_expect(any_col_diff, 0)) {
                for (int k = 0; k < 2; k++) {
                    __m256 cr = (k == 0) ? cr0 : cr1, sr = (k == 0) ? sr0 : sr1;
                    if (_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0_s[k], vci1_s[k])) != -1) {
                        __m256 cfr0 = (c0k >= 0) ? _mm256_set1_ps(col_cr_f[c0k]) : _mm256_i32gather_ps(col_cr_f, vci0_s[k], 4);
                        __m256 cfi0 = (c0k >= 0) ? _mm256_set1_ps(col_sr_f[c0k]) : _mm256_i32gather_ps(col_sr_f, vci0_s[k], 4);
                        __m256 cfr1 = (c1k >= 0) ? _mm256_set1_ps(col_cr_f[c1k]) : _mm256_i32gather_ps(col_cr_f, vci1_s[k], 4);
                        __m256 cfi1 = (c1k >= 0) ? _mm256_set1_ps(col_sr_f[c1k]) : _mm256_i32gather_ps(col_sr_f, vci1_s[k], 4);
                        __m256 dr = _mm256_fmadd_ps(cfr1, cfr0, _mm256_mul_ps(cfi1, cfi0));
                        __m256 di = _mm256_fmsub_ps(cfi1, cfr0, _mm256_mul_ps(cfr1, cfi0));
                        __m256 ncr = cmulr_ps(cr, sr, dr, di); sr = cmuli_ps(cr, sr, dr, di); cr = ncr;
                    }
                    if (k == 0) { cr0 = cr; sr0 = sr; } else { cr1 = cr; sr1 = sr; }
                }
            }
            {
                __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi;
                load8_fab_ps(sp1 + o1[0], sp1 + o1[1], sp1 + o1[2], sp1 + o1[3],
                             sp1 + o1[4], sp1 + o1[5], sp1 + o1[6], sp1 + o1[7], &zar, &zai, &zbr, &zbi);
                load8_fab_ps(sp0 + o0[0], sp0 + o0[1], sp0 + o0[2], sp0 + o0[3],
                             sp0 + o0[4], sp0 + o0[5], sp0 + o0[6], sp0 + o0[7], &far, &fai, &fbr, &fbi);
                far = _mm256_fmadd_ps(zar, cr0, _mm256_fnmadd_ps(zai, sr0, far));
                fai = _mm256_fmadd_ps(zar, sr0, _mm256_fmadd_ps(zai, cr0, fai));
                fbr = _mm256_fmadd_ps(zbr, cr0, _mm256_fnmadd_ps(zbi, sr0, fbr));
                fbi = _mm256_fmadd_ps(zbr, sr0, _mm256_fmadd_ps(zbi, cr0, fbi));
                assemble_2f_add_ps_f8(stat + i, far, fai, fbr, fbi, vB2, vA2, vC4);
            }
            {
                __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi;
                load8_fab_ps(sp1 + o1[8], sp1 + o1[9], sp1 + o1[10], sp1 + o1[11],
                             sp1 + o1[12], sp1 + o1[13], sp1 + o1[14], sp1 + o1[15], &zar, &zai, &zbr, &zbi);
                load8_fab_ps(sp0 + o0[8], sp0 + o0[9], sp0 + o0[10], sp0 + o0[11],
                             sp0 + o0[12], sp0 + o0[13], sp0 + o0[14], sp0 + o0[15], &far, &fai, &fbr, &fbi);
                far = _mm256_fmadd_ps(zar, cr1, _mm256_fnmadd_ps(zai, sr1, far));
                fai = _mm256_fmadd_ps(zar, sr1, _mm256_fmadd_ps(zai, cr1, fai));
                fbr = _mm256_fmadd_ps(zbr, cr1, _mm256_fnmadd_ps(zbi, sr1, fbr));
                fbi = _mm256_fmadd_ps(zbr, sr1, _mm256_fmadd_ps(zbi, cr1, fbi));
                assemble_2f_add_ps_f8(stat + i + 8, far, fai, fbr, fbi, vB2, vA2, vC4);
            }
        }
    }
    for (; i < i_hi; i++) {
        double fi = fi_src[i], fdi = fdi_src[i], fddi = fddi_src[i];
        int64_t b0 = (int64_t)floor(fi + fdi * t0s + fddi * (t0s * t0s)) + (int64_t)p0_i;
        int64_t b1 = (int64_t)floor(fi + fdi * t1s + fddi * (t1s * t1s)) + (int64_t)p1_i;
        int32_t ci0 = c0k, ci1 = c1k;
        const float *q0, *q1;
        if (ci0 >= 0) { q0 = sp0 + (size_t)b0 * 4u; } else {
            double cd = floor(fdi * df_inv_dfd + fddi * (2.0 * t0s * df_inv_dfd) + col_off);
            if (cd < 0.0) cd = 0.0; else if (cd > cmax_d) cd = cmax_d;
            ci0 = (int32_t)cd; q0 = sp0 + (size_t)ci0 * (size_t)col_stride_u32 + (size_t)b0 * 4u;
        }
        if (ci1 >= 0) { q1 = sp1 + (size_t)b1 * 4u; } else {
            double cd = floor(fdi * df_inv_dfd + fddi * (2.0 * t1s * df_inv_dfd) + col_off);
            if (cd < 0.0) cd = 0.0; else if (cd > cmax_d) cd = cmax_d;
            ci1 = (int32_t)cd; q1 = sp1 + (size_t)ci1 * (size_t)col_stride_u32 + (size_t)b1 * 4u;
        }
        double ph = fi * c1_f + fdi * c1_fd + fddi * c1_fdd + c1_off;
        ph = -(ph - floor(ph + 0.5));
        double sr, cr;
        scalar_sincos_cycles(ph, &sr, &cr);
        if (apply_col_rot && ci0 != ci1) {
            double cfr0 = col_cr_f[ci0], cfi0 = col_sr_f[ci0], cfr1 = col_cr_f[ci1], cfi1 = col_sr_f[ci1];
            double dr = cfr1 * cfr0 + cfi1 * cfi0, di = cfi1 * cfr0 - cfr1 * cfi0;
            double ncr = cr * dr - sr * di; sr = cr * di + sr * dr; cr = ncr;
        }
        double far = (double)q0[0] + (double)q1[0] * cr - (double)q1[1] * sr;
        double fai = (double)q0[1] + (double)q1[0] * sr + (double)q1[1] * cr;
        double fbr = (double)q0[2] + (double)q1[2] * cr - (double)q1[3] * sr;
        double fbi = (double)q0[3] + (double)q1[2] * sr + (double)q1[3] * cr;
        stat[i] += (float)((double)B2f * (far * far + fai * fai) + (double)A2f * (fbr * fbr + fbi * fbi) +
                           (double)C4f * (far * fbr + fai * fbi));
    }
}

/* 2D-bucketed constant-column AVX2 leaf for G == 3, Mode 2 (EXACT). */
static __attribute__((noinline)) void segcomb_m2_g3_bkt_f32(
    const float *sp0, const float *sp1, const float *sp2,
    int32_t c0k, int32_t c1k, int32_t c2k,
    double t0s, double t1s, double t2s, int32_t p0_i, int32_t p1_i, int32_t p2_i,
    double df, double off_u, double m2,
    const double *restrict fi_src, const double *restrict fdi_src, const double *restrict fddi_src,
    const float *restrict col_cr_f, const float *restrict col_sr_f,
    uint32_t col_stride_u32, double fd0_lk, double inv_dfd, double cmax_d,
    float *restrict stat, float B2f, float A2f, float C4f, int64_t i_lo, int64_t i_hi,
    int apply_col_rot) {
    const double dt1 = t1s - t0s, dt2 = t2s - t0s;
    const double c1_f = dt1 * df, c2_f = dt2 * df;
    const double c1_fd = 0.5 * (t1s * t1s - t0s * t0s) * df, c2_fd = 0.5 * (t2s * t2s - t0s * t0s) * df;
    const double c1_fdd = 2.0 * ((t1s * t1s * t1s - t0s * t0s * t0s) / 6.0 + 0.5 * dt1 * m2) * df;
    const double c2_fdd = 2.0 * ((t2s * t2s * t2s - t0s * t0s * t0s) / 6.0 + 0.5 * dt2 * m2) * df;
    const double c1_off = -off_u * c1_f, c2_off = -off_u * c2_f;
    const double df_inv_dfd = df * inv_dfd;
    const double col_off = 0.5 - fd0_lk * inv_dfd;

    const __m256d vt0 = _mm256_set1_pd(t0s), vt02 = _mm256_set1_pd(t0s * t0s);
    const __m256d vt1 = _mm256_set1_pd(t1s), vt12 = _mm256_set1_pd(t1s * t1s);
    const __m256d vt2 = _mm256_set1_pd(t2s), vt22 = _mm256_set1_pd(t2s * t2s);
    const __m256d vc1_f = _mm256_set1_pd(c1_f), vc1_fd = _mm256_set1_pd(c1_fd), vc1_fdd = _mm256_set1_pd(c1_fdd), vc1_off = _mm256_set1_pd(c1_off);
    const __m256d vc2_f = _mm256_set1_pd(c2_f), vc2_fd = _mm256_set1_pd(c2_fd), vc2_fdd = _mm256_set1_pd(c2_fdd), vc2_off = _mm256_set1_pd(c2_off);
    const __m256i vp0_i = _mm256_set1_epi32(p0_i), vp1_i = _mm256_set1_epi32(p1_i), vp2_i = _mm256_set1_epi32(p2_i);
    const __m256 vB2 = _mm256_set1_ps(B2f), vA2 = _mm256_set1_ps(A2f), vC4 = _mm256_set1_ps(C4f);

    int64_t i = i_lo;
    if (c0k >= 0 && c1k >= 0 && c2k >= 0) {
        const int r1 = (apply_col_rot && c0k != c1k), r2 = (apply_col_rot && c0k != c2k);
        const __m256 vdr1 = _mm256_set1_ps(r1 ? (col_cr_f[c1k] * col_cr_f[c0k] + col_sr_f[c1k] * col_sr_f[c0k]) : 1.0f);
        const __m256 vdi1 = _mm256_set1_ps(r1 ? (col_sr_f[c1k] * col_cr_f[c0k] - col_cr_f[c1k] * col_sr_f[c0k]) : 0.0f);
        const __m256 vdr2 = _mm256_set1_ps(r2 ? (col_cr_f[c2k] * col_cr_f[c0k] + col_sr_f[c2k] * col_sr_f[c0k]) : 1.0f);
        const __m256 vdi2 = _mm256_set1_ps(r2 ? (col_sr_f[c2k] * col_cr_f[c0k] - col_cr_f[c2k] * col_sr_f[c0k]) : 0.0f);
        for (; i + 8 <= i_hi; i += 8) {
            uint32_t o0[8] __attribute__((aligned(32))), o1[8] __attribute__((aligned(32))), o2[8] __attribute__((aligned(32)));
            __m256 ph1_f, ph2_f;
            {
                __m256d fi0 = _mm256_loadu_pd(fi_src + i + 0), fi1 = _mm256_loadu_pd(fi_src + i + 4);
                __m256d fdi0 = _mm256_loadu_pd(fdi_src + i + 0), fdi1 = _mm256_loadu_pd(fdi_src + i + 4);
                __m256d fddi0 = _mm256_loadu_pd(fddi_src + i + 0), fddi1 = _mm256_loadu_pd(fddi_src + i + 4);
                ph1_f = reduce_neg_pd2_to_ps(
                    _mm256_fmadd_pd(vc1_fdd, fddi0, _mm256_fmadd_pd(vc1_fd, fdi0, _mm256_fmadd_pd(vc1_f, fi0, vc1_off))),
                    _mm256_fmadd_pd(vc1_fdd, fddi1, _mm256_fmadd_pd(vc1_fd, fdi1, _mm256_fmadd_pd(vc1_f, fi1, vc1_off))));
                ph2_f = reduce_neg_pd2_to_ps(
                    _mm256_fmadd_pd(vc2_fdd, fddi0, _mm256_fmadd_pd(vc2_fd, fdi0, _mm256_fmadd_pd(vc2_f, fi0, vc2_off))),
                    _mm256_fmadd_pd(vc2_fdd, fddi1, _mm256_fmadd_pd(vc2_fd, fdi1, _mm256_fmadd_pd(vc2_f, fi1, vc2_off))));
                __m128i b0l = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt02, _mm256_fmadd_pd(fdi0, vt0, fi0))));
                __m128i b0h = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt02, _mm256_fmadd_pd(fdi1, vt0, fi1))));
                __m128i b1l = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt12, _mm256_fmadd_pd(fdi0, vt1, fi0))));
                __m128i b1h = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt12, _mm256_fmadd_pd(fdi1, vt1, fi1))));
                __m128i b2l = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt22, _mm256_fmadd_pd(fdi0, vt2, fi0))));
                __m128i b2h = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt22, _mm256_fmadd_pd(fdi1, vt2, fi1))));
                _mm256_store_si256((__m256i *)o0, _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(b0l), b0h, 1), vp0_i), 2));
                _mm256_store_si256((__m256i *)o1, _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(b1l), b1h, 1), vp1_i), 2));
                _mm256_store_si256((__m256i *)o2, _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(b2l), b2h, 1), vp2_i), 2));
            }
            __m256 sr1, cr1, sr2, cr2;
            avx2_sincos_cycles_ps_x2(ph1_f, ph2_f, &sr1, &cr1, &sr2, &cr2);
            if (__builtin_expect(r1, 0)) { __m256 n = cmulr_ps(cr1, sr1, vdr1, vdi1); sr1 = cmuli_ps(cr1, sr1, vdr1, vdi1); cr1 = n; }
            if (__builtin_expect(r2, 0)) { __m256 n = cmulr_ps(cr2, sr2, vdr2, vdi2); sr2 = cmuli_ps(cr2, sr2, vdr2, vdi2); cr2 = n; }
            __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi;
            load8_fab_ps(sp0 + o0[0], sp0 + o0[1], sp0 + o0[2], sp0 + o0[3],
                         sp0 + o0[4], sp0 + o0[5], sp0 + o0[6], sp0 + o0[7], &far, &fai, &fbr, &fbi);
            load8_fab_ps(sp1 + o1[0], sp1 + o1[1], sp1 + o1[2], sp1 + o1[3],
                         sp1 + o1[4], sp1 + o1[5], sp1 + o1[6], sp1 + o1[7], &zar, &zai, &zbr, &zbi);
            far = _mm256_fmadd_ps(zar, cr1, _mm256_fnmadd_ps(zai, sr1, far));
            fai = _mm256_fmadd_ps(zar, sr1, _mm256_fmadd_ps(zai, cr1, fai));
            fbr = _mm256_fmadd_ps(zbr, cr1, _mm256_fnmadd_ps(zbi, sr1, fbr));
            fbi = _mm256_fmadd_ps(zbr, sr1, _mm256_fmadd_ps(zbi, cr1, fbi));
            load8_fab_ps(sp2 + o2[0], sp2 + o2[1], sp2 + o2[2], sp2 + o2[3],
                         sp2 + o2[4], sp2 + o2[5], sp2 + o2[6], sp2 + o2[7], &zar, &zai, &zbr, &zbi);
            far = _mm256_fmadd_ps(zar, cr2, _mm256_fnmadd_ps(zai, sr2, far));
            fai = _mm256_fmadd_ps(zar, sr2, _mm256_fmadd_ps(zai, cr2, fai));
            fbr = _mm256_fmadd_ps(zbr, cr2, _mm256_fnmadd_ps(zbi, sr2, fbr));
            fbi = _mm256_fmadd_ps(zbr, sr2, _mm256_fmadd_ps(zbi, cr2, fbi));
            assemble_2f_add_ps_f8(stat + i, far, fai, fbr, fbi, vB2, vA2, vC4);
        }
    } else {
        const __m256d vdf_id = _mm256_set1_pd(df_inv_dfd), vcol_off = _mm256_set1_pd(col_off);
        const __m256d vt0_c = _mm256_set1_pd(2.0 * t0s * df_inv_dfd), vt1_c = _mm256_set1_pd(2.0 * t1s * df_inv_dfd), vt2_c = _mm256_set1_pd(2.0 * t2s * df_inv_dfd);
        const __m256d vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd(cmax_d);
        const __m256i vcol_st = _mm256_set1_epi32((int32_t)col_stride_u32);
        for (; i + 8 <= i_hi; i += 8) {
            uint32_t o0[8] __attribute__((aligned(32))), o1[8] __attribute__((aligned(32))), o2[8] __attribute__((aligned(32)));
            __m256 ph1_f, ph2_f;
            __m256i vci0, vci1, vci2;
            {
                __m256d fi0 = _mm256_loadu_pd(fi_src + i + 0), fi1 = _mm256_loadu_pd(fi_src + i + 4);
                __m256d fdi0 = _mm256_loadu_pd(fdi_src + i + 0), fdi1 = _mm256_loadu_pd(fdi_src + i + 4);
                __m256d fddi0 = _mm256_loadu_pd(fddi_src + i + 0), fddi1 = _mm256_loadu_pd(fddi_src + i + 4);
                ph1_f = reduce_neg_pd2_to_ps(
                    _mm256_fmadd_pd(vc1_fdd, fddi0, _mm256_fmadd_pd(vc1_fd, fdi0, _mm256_fmadd_pd(vc1_f, fi0, vc1_off))),
                    _mm256_fmadd_pd(vc1_fdd, fddi1, _mm256_fmadd_pd(vc1_fd, fdi1, _mm256_fmadd_pd(vc1_f, fi1, vc1_off))));
                ph2_f = reduce_neg_pd2_to_ps(
                    _mm256_fmadd_pd(vc2_fdd, fddi0, _mm256_fmadd_pd(vc2_fd, fdi0, _mm256_fmadd_pd(vc2_f, fi0, vc2_off))),
                    _mm256_fmadd_pd(vc2_fdd, fddi1, _mm256_fmadd_pd(vc2_fd, fdi1, _mm256_fmadd_pd(vc2_f, fi1, vc2_off))));
                __m256d fdc0 = _mm256_fmadd_pd(fdi0, vdf_id, vcol_off), fdc1 = _mm256_fmadd_pd(fdi1, vdf_id, vcol_off);
                #define G3B_OFF(VT, VT2, VTC, VPI, CK, VCI_OUT, O_OUT) do { \
                    __m128i bl = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, (VT2), _mm256_fmadd_pd(fdi0, (VT), fi0)))); \
                    __m128i bh = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, (VT2), _mm256_fmadd_pd(fdi1, (VT), fi1)))); \
                    __m256i vo = _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(bl), bh, 1), (VPI)), 2); \
                    if ((CK) >= 0) { (VCI_OUT) = _mm256_set1_epi32(CK); } else { \
                        __m256d cl = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, (VTC), fdc0)), vzero_d), vcmax); \
                        __m256d ch = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, (VTC), fdc1)), vzero_d), vcmax); \
                        (VCI_OUT) = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(cl)), _mm256_cvttpd_epi32(ch), 1); \
                        vo = _mm256_add_epi32(_mm256_mullo_epi32((VCI_OUT), vcol_st), vo); \
                    } \
                    _mm256_store_si256((__m256i *)(O_OUT), vo); \
                } while (0)
                G3B_OFF(vt0, vt02, vt0_c, vp0_i, c0k, vci0, o0);
                G3B_OFF(vt1, vt12, vt1_c, vp1_i, c1k, vci1, o1);
                G3B_OFF(vt2, vt22, vt2_c, vp2_i, c2k, vci2, o2);
                #undef G3B_OFF
            }
            __m256 sr1, cr1, sr2, cr2;
            avx2_sincos_cycles_ps_x2(ph1_f, ph2_f, &sr1, &cr1, &sr2, &cr2);
            if (apply_col_rot) {
                int d1 = (_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vci1)) != -1);
                int d2 = (_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vci2)) != -1);
                if (__builtin_expect(d1 | d2, 0)) {
                    __m256 cfr0 = (c0k >= 0) ? _mm256_set1_ps(col_cr_f[c0k]) : _mm256_i32gather_ps(col_cr_f, vci0, 4);
                    __m256 cfi0 = (c0k >= 0) ? _mm256_set1_ps(col_sr_f[c0k]) : _mm256_i32gather_ps(col_sr_f, vci0, 4);
                    if (d1) {
                        __m256 cfr = (c1k >= 0) ? _mm256_set1_ps(col_cr_f[c1k]) : _mm256_i32gather_ps(col_cr_f, vci1, 4);
                        __m256 cfi = (c1k >= 0) ? _mm256_set1_ps(col_sr_f[c1k]) : _mm256_i32gather_ps(col_sr_f, vci1, 4);
                        __m256 dr = _mm256_fmadd_ps(cfr, cfr0, _mm256_mul_ps(cfi, cfi0));
                        __m256 di = _mm256_fmsub_ps(cfi, cfr0, _mm256_mul_ps(cfr, cfi0));
                        __m256 n = cmulr_ps(cr1, sr1, dr, di); sr1 = cmuli_ps(cr1, sr1, dr, di); cr1 = n;
                    }
                    if (d2) {
                        __m256 cfr = (c2k >= 0) ? _mm256_set1_ps(col_cr_f[c2k]) : _mm256_i32gather_ps(col_cr_f, vci2, 4);
                        __m256 cfi = (c2k >= 0) ? _mm256_set1_ps(col_sr_f[c2k]) : _mm256_i32gather_ps(col_sr_f, vci2, 4);
                        __m256 dr = _mm256_fmadd_ps(cfr, cfr0, _mm256_mul_ps(cfi, cfi0));
                        __m256 di = _mm256_fmsub_ps(cfi, cfr0, _mm256_mul_ps(cfr, cfi0));
                        __m256 n = cmulr_ps(cr2, sr2, dr, di); sr2 = cmuli_ps(cr2, sr2, dr, di); cr2 = n;
                    }
                }
            }
            __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi;
            load8_fab_ps(sp0 + o0[0], sp0 + o0[1], sp0 + o0[2], sp0 + o0[3],
                         sp0 + o0[4], sp0 + o0[5], sp0 + o0[6], sp0 + o0[7], &far, &fai, &fbr, &fbi);
            load8_fab_ps(sp1 + o1[0], sp1 + o1[1], sp1 + o1[2], sp1 + o1[3],
                         sp1 + o1[4], sp1 + o1[5], sp1 + o1[6], sp1 + o1[7], &zar, &zai, &zbr, &zbi);
            far = _mm256_fmadd_ps(zar, cr1, _mm256_fnmadd_ps(zai, sr1, far));
            fai = _mm256_fmadd_ps(zar, sr1, _mm256_fmadd_ps(zai, cr1, fai));
            fbr = _mm256_fmadd_ps(zbr, cr1, _mm256_fnmadd_ps(zbi, sr1, fbr));
            fbi = _mm256_fmadd_ps(zbr, sr1, _mm256_fmadd_ps(zbi, cr1, fbi));
            load8_fab_ps(sp2 + o2[0], sp2 + o2[1], sp2 + o2[2], sp2 + o2[3],
                         sp2 + o2[4], sp2 + o2[5], sp2 + o2[6], sp2 + o2[7], &zar, &zai, &zbr, &zbi);
            far = _mm256_fmadd_ps(zar, cr2, _mm256_fnmadd_ps(zai, sr2, far));
            fai = _mm256_fmadd_ps(zar, sr2, _mm256_fmadd_ps(zai, cr2, fai));
            fbr = _mm256_fmadd_ps(zbr, cr2, _mm256_fnmadd_ps(zbi, sr2, fbr));
            fbi = _mm256_fmadd_ps(zbr, sr2, _mm256_fmadd_ps(zbi, cr2, fbi));
            assemble_2f_add_ps_f8(stat + i, far, fai, fbr, fbi, vB2, vA2, vC4);
        }
    }
    for (; i < i_hi; i++) {
        double fi = fi_src[i], fdi = fdi_src[i], fddi = fddi_src[i];
        const float *sps[3] = {sp0, sp1, sp2};
        const int32_t cs[3] = {c0k, c1k, c2k};
        const double ts[3] = {t0s, t1s, t2s};
        const int32_t ps[3] = {p0_i, p1_i, p2_i};
        const double cfs[3] = {0.0, c1_f, c2_f}, cfds[3] = {0.0, c1_fd, c2_fd}, cfdds[3] = {0.0, c1_fdd, c2_fdd}, cofs[3] = {0.0, c1_off, c2_off};
        double far = 0.0, fai = 0.0, fbr = 0.0, fbi = 0.0;
        int32_t ci0 = 0;
        for (int j = 0; j < 3; j++) {
            int64_t bj = (int64_t)floor(fi + fdi * ts[j] + fddi * (ts[j] * ts[j])) + (int64_t)ps[j];
            int32_t cij = cs[j];
            const float *qj;
            if (cij >= 0) { qj = sps[j] + (size_t)bj * 4u; } else {
                double cd = floor(fdi * df_inv_dfd + fddi * (2.0 * ts[j] * df_inv_dfd) + col_off);
                if (cd < 0.0) cd = 0.0; else if (cd > cmax_d) cd = cmax_d;
                cij = (int32_t)cd; qj = sps[j] + (size_t)cij * (size_t)col_stride_u32 + (size_t)bj * 4u;
            }
            if (j == 0) { ci0 = cij; far = qj[0]; fai = qj[1]; fbr = qj[2]; fbi = qj[3]; }
            else {
                double ph = fi * cfs[j] + fdi * cfds[j] + fddi * cfdds[j] + cofs[j];
                ph = -(ph - floor(ph + 0.5));
                double sr, cr;
                scalar_sincos_cycles(ph, &sr, &cr);
                if (apply_col_rot && ci0 != cij) {
                    double cfr0 = col_cr_f[ci0], cfi0 = col_sr_f[ci0], cfrj = col_cr_f[cij], cfij = col_sr_f[cij];
                    double dr = cfrj * cfr0 + cfij * cfi0, di = cfij * cfr0 - cfrj * cfi0;
                    double ncr = cr * dr - sr * di; sr = cr * di + sr * dr; cr = ncr;
                }
                far += (double)qj[0] * cr - (double)qj[1] * sr;
                fai += (double)qj[0] * sr + (double)qj[1] * cr;
                fbr += (double)qj[2] * cr - (double)qj[3] * sr;
                fbi += (double)qj[2] * sr + (double)qj[3] * cr;
            }
        }
        stat[i] += (float)((double)B2f * (far * far + fai * fai) + (double)A2f * (fbr * fbr + fbi * fbi) +
                           (double)C4f * (far * fbr + fai * fbi));
    }
}

/* Register-resident block-outer AVX2 leaf for 4 <= G <= 32, Mode 2:
 * Phase A precomputes all G segment bin offsets with fi/fdi/fddi loaded ONCE (eliminating Gx reloads),
 * then Phase B+C runs the relative cubic phase recurrence with zero bin-compute register pressure (EXACT). */
static __attribute__((noinline)) void segcomb_m2_gN_reg_f32(
    const float *const *b_sp, const int32_t *b_c, const double *b_t, const int32_t *b_p,
    int32_t G, int is_unif, double h, double df, double off_u, double m2,
    const double *restrict fi_src, const double *restrict fdi_src, const double *restrict fddi_src,
    const float *restrict col_cr_f, const float *restrict col_sr_f,
    uint32_t col_stride_u32, double fd0_lk, double inv_dfd, double cmax_d,
    float *restrict stat, float B2f, float A2f, float C4f, int64_t i_lo, int64_t i_hi,
    int apply_col_rot) {
    const double a = b_t[0];
    const double t1_0 = a + h;
    const double c1_f = h * df;
    const double c1_fd = 0.5 * (t1_0 * t1_0 - a * a) * df;
    const double c1_fdd = 2.0 * ((t1_0 * t1_0 * t1_0 - a * a * a) / 6.0 + 0.5 * h * m2) * df;
    const double c1_off = -off_u * c1_f;
    const double d2_fd = h * h * df;
    const double d2_fdd = 2.0 * (a + h) * h * h * df;
    const double d3_fdd = 2.0 * h * h * h * df;
    const double df_inv_dfd = df * inv_dfd;
    const double col_off = 0.5 - fd0_lk * inv_dfd;

    int all_const_same = 1;
    const int32_t c0k = b_c[0];
    if (c0k < 0) {
        all_const_same = 0;
    } else {
        for (int32_t j = 1; j < G; j++) {
            if (b_c[j] < 0 || (apply_col_rot && b_c[j] != c0k)) { all_const_same = 0; break; }
        }
    }

    const __m256d vc1_f = _mm256_set1_pd(c1_f), vc1_fd = _mm256_set1_pd(c1_fd);
    const __m256d vc1_fdd = _mm256_set1_pd(c1_fdd), vc1_off = _mm256_set1_pd(c1_off);
    const __m256d vd2_fd = _mm256_set1_pd(d2_fd), vd2_fdd = _mm256_set1_pd(d2_fdd), vd3_fdd = _mm256_set1_pd(d3_fdd);
    const __m256d vdf_id = _mm256_set1_pd(df_inv_dfd), vcol_off = _mm256_set1_pd(col_off);
    const __m256d vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd(cmax_d);
    const __m256i vcol_st = _mm256_set1_epi32((int32_t)col_stride_u32);
    const __m256 vB2 = _mm256_set1_ps(B2f), vA2 = _mm256_set1_ps(A2f), vC4 = _mm256_set1_ps(C4f);

    int64_t i = i_lo;
    if (is_unif && all_const_same) {
        for (; i + 8 <= i_hi; i += 8) {
            uint32_t o_all[32][8] __attribute__((aligned(32)));
            __m256 ph1_f, d2_f, d3_f;
            /* Phase A: load fi/fdi/fddi ONCE and compute phases + all G bin offsets; fi/fdi/fddi die here. */
            {
                const __m256d fi0 = _mm256_loadu_pd(fi_src + i + 0), fi1 = _mm256_loadu_pd(fi_src + i + 4);
                const __m256d fdi0 = _mm256_loadu_pd(fdi_src + i + 0), fdi1 = _mm256_loadu_pd(fdi_src + i + 4);
                const __m256d fddi0 = _mm256_loadu_pd(fddi_src + i + 0), fddi1 = _mm256_loadu_pd(fddi_src + i + 4);
                ph1_f = reduce_neg_pd2_to_ps(
                    _mm256_fmadd_pd(vc1_fdd, fddi0, _mm256_fmadd_pd(vc1_fd, fdi0, _mm256_fmadd_pd(vc1_f, fi0, vc1_off))),
                    _mm256_fmadd_pd(vc1_fdd, fddi1, _mm256_fmadd_pd(vc1_fd, fdi1, _mm256_fmadd_pd(vc1_f, fi1, vc1_off))));
                d2_f = reduce_neg_pd2_to_ps(
                    _mm256_fmadd_pd(vd2_fdd, fddi0, _mm256_mul_pd(vd2_fd, fdi0)),
                    _mm256_fmadd_pd(vd2_fdd, fddi1, _mm256_mul_pd(vd2_fd, fdi1)));
                d3_f = reduce_neg_pd2_to_ps(_mm256_mul_pd(vd3_fdd, fddi0), _mm256_mul_pd(vd3_fdd, fddi1));
                for (int32_t j = 0; j < G; j++) {
                    const double tj = b_t[j];
                    const __m256d vt = _mm256_set1_pd(tj), vt2 = _mm256_set1_pd(tj * tj);
                    __m128i bl = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt2, _mm256_fmadd_pd(fdi0, vt, fi0))));
                    __m128i bh = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt2, _mm256_fmadd_pd(fdi1, vt, fi1))));
                    _mm256_store_si256((__m256i *)o_all[j], _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(bl), bh, 1), _mm256_set1_epi32(b_p[j])), 2));
                }
            }
            /* Phase B+C: 3 sincos + recurrence & loads with all 16 YMM registers available (zero fi/fdi/fddi spills). */
            __m256 zr, zi, e2r, e2i, d3r, d3i;
            avx2_sincos_cycles_ps_x2(ph1_f, d2_f, &zi, &zr, &e2i, &e2r);
            avx2_sincos_cycles_ps(d3_f, &d3i, &d3r);
            __m256 d1r = cmulr_ps(zr, zi, e2r, e2i), d1i = cmuli_ps(zr, zi, e2r, e2i);
            __m256 d2r = cmulr_ps(e2r, e2i, d3r, d3i), d2i = cmuli_ps(e2r, e2i, d3r, d3i);
            float d3r_s[8] __attribute__((aligned(32))), d3i_s[8] __attribute__((aligned(32)));
            _mm256_store_ps(d3r_s, d3r);
            _mm256_store_ps(d3i_s, d3i);

            __m256 far, fai, fbr, fbi;
            const float *sp0 = b_sp[0];
            const uint32_t *o0 = o_all[0];
            load8_fab_ps(sp0 + o0[0], sp0 + o0[1], sp0 + o0[2], sp0 + o0[3],
                         sp0 + o0[4], sp0 + o0[5], sp0 + o0[6], sp0 + o0[7], &far, &fai, &fbr, &fbi);

            for (int32_t j = 1; j < G; j++) {
                const float *spj = b_sp[j];
                const uint32_t *oj = o_all[j];
                __m256 zar, zai, zbr, zbi;
                load8_fab_ps(spj + oj[0], spj + oj[1], spj + oj[2], spj + oj[3],
                             spj + oj[4], spj + oj[5], spj + oj[6], spj + oj[7], &zar, &zai, &zbr, &zbi);
                far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far));
                fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai));
                fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr));
                fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi));
                if (j + 1 < G) {
                    __m256 nzr = cmulr_ps(zr, zi, d1r, d1i), nzi = cmuli_ps(zr, zi, d1r, d1i);
                    __m256 nd1r = cmulr_ps(d1r, d1i, d2r, d2i), nd1i = cmuli_ps(d1r, d1i, d2r, d2i);
                    __m256 ld3r = _mm256_load_ps(d3r_s), ld3i = _mm256_load_ps(d3i_s);
                    __m256 nd2r = cmulr_ps(d2r, d2i, ld3r, ld3i), nd2i = cmuli_ps(d2r, d2i, ld3r, ld3i);
                    zr = nzr; zi = nzi; d1r = nd1r; d1i = nd1i; d2r = nd2r; d2i = nd2i;
                }
            }
            assemble_2f_add_ps_f8(stat + i, far, fai, fbr, fbi, vB2, vA2, vC4);
        }
    } else if (is_unif) {
        for (; i + 8 <= i_hi; i += 8) {
            const __m256d fi0 = _mm256_loadu_pd(fi_src + i + 0), fi1 = _mm256_loadu_pd(fi_src + i + 4);
            const __m256d fdi0 = _mm256_loadu_pd(fdi_src + i + 0), fdi1 = _mm256_loadu_pd(fdi_src + i + 4);
            const __m256d fddi0 = _mm256_loadu_pd(fddi_src + i + 0), fddi1 = _mm256_loadu_pd(fddi_src + i + 4);

            __m256 ph1_f = reduce_neg_pd2_to_ps(
                _mm256_fmadd_pd(vc1_fdd, fddi0, _mm256_fmadd_pd(vc1_fd, fdi0, _mm256_fmadd_pd(vc1_f, fi0, vc1_off))),
                _mm256_fmadd_pd(vc1_fdd, fddi1, _mm256_fmadd_pd(vc1_fd, fdi1, _mm256_fmadd_pd(vc1_f, fi1, vc1_off))));
            __m256 d2_f = reduce_neg_pd2_to_ps(
                _mm256_fmadd_pd(vd2_fdd, fddi0, _mm256_mul_pd(vd2_fd, fdi0)),
                _mm256_fmadd_pd(vd2_fdd, fddi1, _mm256_mul_pd(vd2_fd, fdi1)));
            __m256 d3_f = reduce_neg_pd2_to_ps(_mm256_mul_pd(vd3_fdd, fddi0), _mm256_mul_pd(vd3_fdd, fddi1));

            __m256 zr, zi, e2r, e2i, d3r, d3i;
            avx2_sincos_cycles_ps_x2(ph1_f, d2_f, &zi, &zr, &e2i, &e2r);
            avx2_sincos_cycles_ps(d3_f, &d3i, &d3r);
            __m256 d1r = cmulr_ps(zr, zi, e2r, e2i), d1i = cmuli_ps(zr, zi, e2r, e2i);
            __m256 d2r = cmulr_ps(e2r, e2i, d3r, d3i), d2i = cmuli_ps(e2r, e2i, d3r, d3i);

            uint32_t o0[8] __attribute__((aligned(32)));
            __m256i vci0;
            {
                const __m256d vt = _mm256_set1_pd(a), vt2 = _mm256_set1_pd(a * a);
                __m128i bl = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt2, _mm256_fmadd_pd(fdi0, vt, fi0))));
                __m128i bh = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt2, _mm256_fmadd_pd(fdi1, vt, fi1))));
                __m256i vo = _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(bl), bh, 1), _mm256_set1_epi32(b_p[0])), 2);
                if (c0k >= 0) {
                    vci0 = _mm256_set1_epi32(c0k);
                } else {
                    __m256d fdc0 = _mm256_fmadd_pd(fdi0, vdf_id, vcol_off), fdc1 = _mm256_fmadd_pd(fdi1, vdf_id, vcol_off);
                    __m256d vtc = _mm256_set1_pd(2.0 * a * df_inv_dfd);
                    __m256d cl = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vtc, fdc0)), vzero_d), vcmax);
                    __m256d ch = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vtc, fdc1)), vzero_d), vcmax);
                    vci0 = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(cl)), _mm256_cvttpd_epi32(ch), 1);
                    vo = _mm256_add_epi32(_mm256_mullo_epi32(vci0, vcol_st), vo);
                }
                _mm256_store_si256((__m256i *)o0, vo);
            }
            __m256 cfr0 = apply_col_rot ? ((c0k >= 0) ? _mm256_set1_ps(col_cr_f[c0k]) : _mm256_i32gather_ps(col_cr_f, vci0, 4)) : _mm256_set1_ps(1.0f);
            __m256 cfi0 = apply_col_rot ? ((c0k >= 0) ? _mm256_set1_ps(col_sr_f[c0k]) : _mm256_i32gather_ps(col_sr_f, vci0, 4)) : _mm256_setzero_ps();
            __m256 far, fai, fbr, fbi;
            const float *sp0 = b_sp[0];
            load8_fab_ps(sp0 + o0[0], sp0 + o0[1], sp0 + o0[2], sp0 + o0[3],
                         sp0 + o0[4], sp0 + o0[5], sp0 + o0[6], sp0 + o0[7], &far, &fai, &fbr, &fbi);

            for (int32_t j = 1; j < G; j++) {
                uint32_t oj[8] __attribute__((aligned(32)));
                const int32_t cjk = b_c[j];
                __m256i vcij;
                {
                    const double tj = b_t[j];
                    const __m256d vt = _mm256_set1_pd(tj), vt2 = _mm256_set1_pd(tj * tj);
                    const __m256d lfi0 = _mm256_loadu_pd(fi_src + i + 0), lfi1 = _mm256_loadu_pd(fi_src + i + 4);
                    const __m256d lfdi0 = _mm256_loadu_pd(fdi_src + i + 0), lfdi1 = _mm256_loadu_pd(fdi_src + i + 4);
                    const __m256d lfddi0 = _mm256_loadu_pd(fddi_src + i + 0), lfddi1 = _mm256_loadu_pd(fddi_src + i + 4);
                    __m128i bl = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(lfddi0, vt2, _mm256_fmadd_pd(lfdi0, vt, lfi0))));
                    __m128i bh = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(lfddi1, vt2, _mm256_fmadd_pd(lfdi1, vt, lfi1))));
                    __m256i vo = _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(bl), bh, 1), _mm256_set1_epi32(b_p[j])), 2);
                    if (cjk >= 0) {
                        vcij = _mm256_set1_epi32(cjk);
                    } else {
                        __m256d fdc0 = _mm256_fmadd_pd(lfdi0, vdf_id, vcol_off), fdc1 = _mm256_fmadd_pd(lfdi1, vdf_id, vcol_off);
                        __m256d vtc = _mm256_set1_pd(2.0 * tj * df_inv_dfd);
                        __m256d cl = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(lfddi0, vtc, fdc0)), vzero_d), vcmax);
                        __m256d ch = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(lfddi1, vtc, fdc1)), vzero_d), vcmax);
                        vcij = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(cl)), _mm256_cvttpd_epi32(ch), 1);
                        vo = _mm256_add_epi32(_mm256_mullo_epi32(vcij, vcol_st), vo);
                    }
                    _mm256_store_si256((__m256i *)oj, vo);
                }
                __m256 cr = zr, sr = zi;
                if (apply_col_rot) {
                    int diff = (c0k >= 0 && cjk >= 0) ? (c0k != cjk) : (_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vcij)) != -1);
                    if (__builtin_expect(diff, 0)) {
                        __m256 cfr = (cjk >= 0) ? _mm256_set1_ps(col_cr_f[cjk]) : _mm256_i32gather_ps(col_cr_f, vcij, 4);
                        __m256 cfi = (cjk >= 0) ? _mm256_set1_ps(col_sr_f[cjk]) : _mm256_i32gather_ps(col_sr_f, vcij, 4);
                        __m256 dr = _mm256_fmadd_ps(cfr, cfr0, _mm256_mul_ps(cfi, cfi0));
                        __m256 di = _mm256_fmsub_ps(cfi, cfr0, _mm256_mul_ps(cfr, cfi0));
                        cr = cmulr_ps(zr, zi, dr, di); sr = cmuli_ps(zr, zi, dr, di);
                    }
                }
                const float *spj = b_sp[j];
                __m256 zar, zai, zbr, zbi;
                load8_fab_ps(spj + oj[0], spj + oj[1], spj + oj[2], spj + oj[3],
                             spj + oj[4], spj + oj[5], spj + oj[6], spj + oj[7], &zar, &zai, &zbr, &zbi);
                far = _mm256_fmadd_ps(zar, cr, _mm256_fnmadd_ps(zai, sr, far));
                fai = _mm256_fmadd_ps(zar, sr, _mm256_fmadd_ps(zai, cr, fai));
                fbr = _mm256_fmadd_ps(zbr, cr, _mm256_fnmadd_ps(zbi, sr, fbr));
                fbi = _mm256_fmadd_ps(zbr, sr, _mm256_fmadd_ps(zbi, cr, fbi));
                if (j + 1 < G) {
                    __m256 nzr = cmulr_ps(zr, zi, d1r, d1i), nzi = cmuli_ps(zr, zi, d1r, d1i);
                    __m256 nd1r = cmulr_ps(d1r, d1i, d2r, d2i), nd1i = cmuli_ps(d1r, d1i, d2r, d2i);
                    __m256 nd2r = cmulr_ps(d2r, d2i, d3r, d3i), nd2i = cmuli_ps(d2r, d2i, d3r, d3i);
                    zr = nzr; zi = nzi; d1r = nd1r; d1i = nd1i; d2r = nd2r; d2i = nd2i;
                }
            }
            assemble_2f_add_ps_f8(stat + i, far, fai, fbr, fbi, vB2, vA2, vC4);
        }
    } else {
        /* Rare non-uniform gapped block: direct per-segment relative sincos in registers. */
        for (; i + 8 <= i_hi; i += 8) {
            const __m256d fi0 = _mm256_loadu_pd(fi_src + i + 0), fi1 = _mm256_loadu_pd(fi_src + i + 4);
            const __m256d fdi0 = _mm256_loadu_pd(fdi_src + i + 0), fdi1 = _mm256_loadu_pd(fdi_src + i + 4);
            const __m256d fddi0 = _mm256_loadu_pd(fddi_src + i + 0), fddi1 = _mm256_loadu_pd(fddi_src + i + 4);
            uint32_t o0[8] __attribute__((aligned(32)));
            __m256i vci0;
            {
                const __m256d vt = _mm256_set1_pd(a), vt2 = _mm256_set1_pd(a * a);
                __m128i bl = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt2, _mm256_fmadd_pd(fdi0, vt, fi0))));
                __m128i bh = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt2, _mm256_fmadd_pd(fdi1, vt, fi1))));
                __m256i vo = _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(bl), bh, 1), _mm256_set1_epi32(b_p[0])), 2);
                if (c0k >= 0) { vci0 = _mm256_set1_epi32(c0k); } else {
                    __m256d fdc0 = _mm256_fmadd_pd(fdi0, vdf_id, vcol_off), fdc1 = _mm256_fmadd_pd(fdi1, vdf_id, vcol_off);
                    __m256d vtc = _mm256_set1_pd(2.0 * a * df_inv_dfd);
                    __m256d cl = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vtc, fdc0)), vzero_d), vcmax);
                    __m256d ch = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vtc, fdc1)), vzero_d), vcmax);
                    vci0 = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(cl)), _mm256_cvttpd_epi32(ch), 1);
                    vo = _mm256_add_epi32(_mm256_mullo_epi32(vci0, vcol_st), vo);
                }
                _mm256_store_si256((__m256i *)o0, vo);
            }
            __m256 cfr0 = apply_col_rot ? ((c0k >= 0) ? _mm256_set1_ps(col_cr_f[c0k]) : _mm256_i32gather_ps(col_cr_f, vci0, 4)) : _mm256_set1_ps(1.0f);
            __m256 cfi0 = apply_col_rot ? ((c0k >= 0) ? _mm256_set1_ps(col_sr_f[c0k]) : _mm256_i32gather_ps(col_sr_f, vci0, 4)) : _mm256_setzero_ps();
            __m256 far, fai, fbr, fbi;
            load8_fab_ps(b_sp[0] + o0[0], b_sp[0] + o0[1], b_sp[0] + o0[2], b_sp[0] + o0[3],
                         b_sp[0] + o0[4], b_sp[0] + o0[5], b_sp[0] + o0[6], b_sp[0] + o0[7], &far, &fai, &fbr, &fbi);
            for (int32_t j = 1; j < G; j++) {
                const double tj = b_t[j], dt = tj - a;
                const double cf = dt * df, cfd = 0.5 * (tj * tj - a * a) * df;
                const double cfdd = 2.0 * ((tj * tj * tj - a * a * a) / 6.0 + 0.5 * dt * m2) * df;
                const double coff = -off_u * cf;
                __m256 ph = reduce_neg_pd2_to_ps(
                    _mm256_fmadd_pd(_mm256_set1_pd(cfdd), fddi0, _mm256_fmadd_pd(_mm256_set1_pd(cfd), fdi0, _mm256_fmadd_pd(_mm256_set1_pd(cf), fi0, _mm256_set1_pd(coff)))),
                    _mm256_fmadd_pd(_mm256_set1_pd(cfdd), fddi1, _mm256_fmadd_pd(_mm256_set1_pd(cfd), fdi1, _mm256_fmadd_pd(_mm256_set1_pd(cf), fi1, _mm256_set1_pd(coff)))));
                __m256 sr, cr;
                avx2_sincos_cycles_ps(ph, &sr, &cr);
                uint32_t oj[8] __attribute__((aligned(32)));
                const int32_t cjk = b_c[j];
                __m256i vcij;
                {
                    const __m256d vt = _mm256_set1_pd(tj), vt2 = _mm256_set1_pd(tj * tj);
                    __m128i bl = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vt2, _mm256_fmadd_pd(fdi0, vt, fi0))));
                    __m128i bh = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vt2, _mm256_fmadd_pd(fdi1, vt, fi1))));
                    __m256i vo = _mm256_slli_epi32(_mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(bl), bh, 1), _mm256_set1_epi32(b_p[j])), 2);
                    if (cjk >= 0) { vcij = _mm256_set1_epi32(cjk); } else {
                        __m256d fdc0 = _mm256_fmadd_pd(fdi0, vdf_id, vcol_off), fdc1 = _mm256_fmadd_pd(fdi1, vdf_id, vcol_off);
                        __m256d vtc = _mm256_set1_pd(2.0 * tj * df_inv_dfd);
                        __m256d cl = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi0, vtc, fdc0)), vzero_d), vcmax);
                        __m256d ch = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fddi1, vtc, fdc1)), vzero_d), vcmax);
                        vcij = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(cl)), _mm256_cvttpd_epi32(ch), 1);
                        vo = _mm256_add_epi32(_mm256_mullo_epi32(vcij, vcol_st), vo);
                    }
                    _mm256_store_si256((__m256i *)oj, vo);
                }
                if (apply_col_rot) {
                    int diff = (c0k >= 0 && cjk >= 0) ? (c0k != cjk) : (_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vcij)) != -1);
                    if (__builtin_expect(diff, 0)) {
                        __m256 cfr = (cjk >= 0) ? _mm256_set1_ps(col_cr_f[cjk]) : _mm256_i32gather_ps(col_cr_f, vcij, 4);
                        __m256 cfi = (cjk >= 0) ? _mm256_set1_ps(col_sr_f[cjk]) : _mm256_i32gather_ps(col_sr_f, vcij, 4);
                        __m256 dr = _mm256_fmadd_ps(cfr, cfr0, _mm256_mul_ps(cfi, cfi0));
                        __m256 di = _mm256_fmsub_ps(cfi, cfr0, _mm256_mul_ps(cfr, cfi0));
                        __m256 ncr = cmulr_ps(cr, sr, dr, di); sr = cmuli_ps(cr, sr, dr, di); cr = ncr;
                    }
                }
                __m256 zar, zai, zbr, zbi;
                load8_fab_ps(b_sp[j] + oj[0], b_sp[j] + oj[1], b_sp[j] + oj[2], b_sp[j] + oj[3],
                             b_sp[j] + oj[4], b_sp[j] + oj[5], b_sp[j] + oj[6], b_sp[j] + oj[7], &zar, &zai, &zbr, &zbi);
                far = _mm256_fmadd_ps(zar, cr, _mm256_fnmadd_ps(zai, sr, far));
                fai = _mm256_fmadd_ps(zar, sr, _mm256_fmadd_ps(zai, cr, fai));
                fbr = _mm256_fmadd_ps(zbr, cr, _mm256_fnmadd_ps(zbi, sr, fbr));
                fbi = _mm256_fmadd_ps(zbr, sr, _mm256_fmadd_ps(zbi, cr, fbi));
            }
            assemble_2f_add_ps_f8(stat + i, far, fai, fbr, fbi, vB2, vA2, vC4);
        }
    }
    for (; i < i_hi; i++) {
        double fi = fi_src[i], fdi = fdi_src[i], fddi = fddi_src[i];
        double far = 0.0, fai = 0.0, fbr = 0.0, fbi = 0.0;
        int32_t ci0 = 0;
        for (int32_t j = 0; j < G; j++) {
            double tj = b_t[j];
            int64_t bj = (int64_t)floor(fi + fdi * tj + fddi * (tj * tj)) + (int64_t)b_p[j];
            int32_t cij = b_c[j];
            const float *qj;
            if (cij >= 0) {
                qj = b_sp[j] + (size_t)bj * 4u;
            } else {
                double cd = floor(fdi * df_inv_dfd + fddi * (2.0 * tj * df_inv_dfd) + col_off);
                if (cd < 0.0) cd = 0.0; else if (cd > cmax_d) cd = cmax_d;
                cij = (int32_t)cd;
                qj = b_sp[j] + (size_t)cij * (size_t)col_stride_u32 + (size_t)bj * 4u;
            }
            if (j == 0) {
                ci0 = cij;
                far = qj[0]; fai = qj[1]; fbr = qj[2]; fbi = qj[3];
            } else {
                double dt = tj - a;
                double ph = fi * (dt * df) + fdi * (0.5 * (tj * tj - a * a) * df) +
                            fddi * (2.0 * ((tj * tj * tj - a * a * a) / 6.0 + 0.5 * dt * m2) * df) -
                            off_u * (dt * df);
                ph = -(ph - floor(ph + 0.5));
                double sr, cr;
                scalar_sincos_cycles(ph, &sr, &cr);
                if (apply_col_rot && ci0 != cij) {
                    double cfr0 = col_cr_f[ci0], cfi0 = col_sr_f[ci0], cfrj = col_cr_f[cij], cfij = col_sr_f[cij];
                    double dr = cfrj * cfr0 + cfij * cfi0, di = cfij * cfr0 - cfrj * cfi0;
                    double ncr = cr * dr - sr * di; sr = cr * di + sr * dr; cr = ncr;
                }
                far += (double)qj[0] * cr - (double)qj[1] * sr;
                fai += (double)qj[0] * sr + (double)qj[1] * cr;
                fbr += (double)qj[2] * cr - (double)qj[3] * sr;
                fbi += (double)qj[2] * sr + (double)qj[3] * cr;
            }
        }
        stat[i] += (float)((double)B2f * (far * far + fai * fai) + (double)A2f * (fbr * fbr + fbi * fbi) +
                           (double)C4f * (far * fbr + fai * fbi));
    }
}


/* Block-outer streaming AVX2 leaves for G == 2 and G == 3 (Mode 1/2, n_det == 1, in-bounds, active):
 * keeps only G = 2 or 3 segments (~300-450 KB) active in L2 cache across the entire template batch
 * instead of thrashing L3 across all N*G segments per 4096-template chunk, and reads tpl->lam[0..2]
 * directly without copying or precomputing fi/fdi/fddi arrays (EXACT). */
static __attribute__((noinline)) void segcomb_mode2_g2_stream(
    const float *sp0, const float *sp1, double t0s, double t1s, double p0, double p1,
    double inv_df, double u_const, double m2,
    const double *restrict f_src, const double *restrict fd_src, const double *restrict fdd_src,
    const size_t *restrict col_off_c, const float *restrict col_cr_f, const float *restrict col_sr_f,
    size_t col_stride, int off_u32_ok, double fd0_lk, double inv_dfd, double cmax_d,
    double *restrict acc_S, double B2, double A2, double C4, int64_t i_lo, int64_t i_hi,
    int max_mode, int need_col_phase, int apply_col_rot) {
    const double dt1 = t1s - t0s;
    const double c1_fd = 0.5 * (t1s * t1s - t0s * t0s);
    const double c1_fdd = (t1s * t1s * t1s - t0s * t0s * t0s) / 6.0 + 0.5 * dt1 * m2;
    const __m256d vt0 = _mm256_set1_pd(t0s), vt02h = _mm256_set1_pd(0.5 * t0s * t0s), vp0 = _mm256_set1_pd(p0);
    const __m256d vt1 = _mm256_set1_pd(t1s), vt12h = _mm256_set1_pd(0.5 * t1s * t1s), vp1 = _mm256_set1_pd(p1);
    const __m256d vinv_df = _mm256_set1_pd(inv_df), voff_u = _mm256_set1_pd(0.5 - u_const);
    const __m256d vdt1 = _mm256_set1_pd(dt1), vc1_fd = _mm256_set1_pd(c1_fd), vc1_fdd = _mm256_set1_pd(c1_fdd);
    const __m256d vB2 = _mm256_set1_pd(B2), vA2 = _mm256_set1_pd(A2), vC4 = _mm256_set1_pd(C4);
    const __m256d vfd0_lk = _mm256_set1_pd(fd0_lk), vinv_dfd = _mm256_set1_pd(inv_dfd);
    const __m256d vhalf = _mm256_set1_pd(0.5), vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd(cmax_d);
    const __m256i vcol_st = _mm256_set1_epi32((int32_t)col_stride);

    int64_t i = i_lo;
    for (; i + 8 <= i_hi; i += 8) {
        __m256d f0 = _mm256_loadu_pd(f_src + i + 0), f1 = _mm256_loadu_pd(f_src + i + 4);
        __m256d fd0 = _mm256_loadu_pd(fd_src + i + 0), fd1 = _mm256_loadu_pd(fd_src + i + 4);
        __m256d fdd0 = (max_mode == 2) ? _mm256_loadu_pd(fdd_src + i + 0) : vzero_d;
        __m256d fdd1 = (max_mode == 2) ? _mm256_loadu_pd(fdd_src + i + 4) : vzero_d;

        __m256d nu0_lo = (max_mode == 2) ? _mm256_fmadd_pd(fdd0, vt02h, _mm256_fmadd_pd(fd0, vt0, f0))
                                         : _mm256_fmadd_pd(fd0, vt0, f0);
        __m256d nu0_hi = (max_mode == 2) ? _mm256_fmadd_pd(fdd1, vt02h, _mm256_fmadd_pd(fd1, vt0, f1))
                                         : _mm256_fmadd_pd(fd1, vt0, f1);
        __m256d nu1_lo = (max_mode == 2) ? _mm256_fmadd_pd(fdd0, vt12h, _mm256_fmadd_pd(fd0, vt1, f0))
                                         : _mm256_fmadd_pd(fd0, vt1, f0);
        __m256d nu1_hi = (max_mode == 2) ? _mm256_fmadd_pd(fdd1, vt12h, _mm256_fmadd_pd(fd1, vt1, f1))
                                         : _mm256_fmadd_pd(fd1, vt1, f1);
        __m128i b0_lo = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(nu0_lo, vinv_df, voff_u)), vp0));
        __m128i b0_hi = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(nu0_hi, vinv_df, voff_u)), vp0));
        __m128i b1_lo = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(nu1_lo, vinv_df, voff_u)), vp1));
        __m128i b1_hi = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(nu1_hi, vinv_df, voff_u)), vp1));

        __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi;
        __m256i vci0 = _mm256_setzero_si256(), vci1 = _mm256_setzero_si256();
        if (!need_col_phase) {
            int32_t b0[8], b1[8];
            _mm_storeu_si128((__m128i *)(b0 + 0), b0_lo); _mm_storeu_si128((__m128i *)(b0 + 4), b0_hi);
            _mm_storeu_si128((__m128i *)(b1 + 0), b1_lo); _mm_storeu_si128((__m128i *)(b1 + 4), b1_hi);
            if (col_off_c) {
                const size_t *co = col_off_c + i;
                load8_fab_ps(sp0 + co[0] + (size_t)b0[0] * 4u, sp0 + co[1] + (size_t)b0[1] * 4u,
                             sp0 + co[2] + (size_t)b0[2] * 4u, sp0 + co[3] + (size_t)b0[3] * 4u,
                             sp0 + co[4] + (size_t)b0[4] * 4u, sp0 + co[5] + (size_t)b0[5] * 4u,
                             sp0 + co[6] + (size_t)b0[6] * 4u, sp0 + co[7] + (size_t)b0[7] * 4u,
                             &far, &fai, &fbr, &fbi);
                load8_fab_ps(sp1 + co[0] + (size_t)b1[0] * 4u, sp1 + co[1] + (size_t)b1[1] * 4u,
                             sp1 + co[2] + (size_t)b1[2] * 4u, sp1 + co[3] + (size_t)b1[3] * 4u,
                             sp1 + co[4] + (size_t)b1[4] * 4u, sp1 + co[5] + (size_t)b1[5] * 4u,
                             sp1 + co[6] + (size_t)b1[6] * 4u, sp1 + co[7] + (size_t)b1[7] * 4u,
                             &zar, &zai, &zbr, &zbi);
            } else {
                load8_fab_ps(sp0 + (size_t)b0[0] * 4u, sp0 + (size_t)b0[1] * 4u,
                             sp0 + (size_t)b0[2] * 4u, sp0 + (size_t)b0[3] * 4u,
                             sp0 + (size_t)b0[4] * 4u, sp0 + (size_t)b0[5] * 4u,
                             sp0 + (size_t)b0[6] * 4u, sp0 + (size_t)b0[7] * 4u,
                             &far, &fai, &fbr, &fbi);
                load8_fab_ps(sp1 + (size_t)b1[0] * 4u, sp1 + (size_t)b1[1] * 4u,
                             sp1 + (size_t)b1[2] * 4u, sp1 + (size_t)b1[3] * 4u,
                             sp1 + (size_t)b1[4] * 4u, sp1 + (size_t)b1[5] * 4u,
                             sp1 + (size_t)b1[6] * 4u, sp1 + (size_t)b1[7] * 4u,
                             &zar, &zai, &zbr, &zbi);
            }
        } else {
            __m256d c0_lo = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd0, vt0, fd0), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
            __m256d c0_hi = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd1, vt0, fd1), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
            __m256d c1_lo = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd0, vt1, fd0), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
            __m256d c1_hi = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd1, vt1, fd1), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
            vci0 = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c0_lo)), _mm256_cvttpd_epi32(c0_hi), 1);
            vci1 = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c1_lo)), _mm256_cvttpd_epi32(c1_hi), 1);
            if (__builtin_expect(off_u32_ok, 1)) {
                __m256i vb0 = _mm256_inserti128_si256(_mm256_castsi128_si256(b0_lo), b0_hi, 1);
                __m256i vb1 = _mm256_inserti128_si256(_mm256_castsi128_si256(b1_lo), b1_hi, 1);
                __m256i vo0 = _mm256_add_epi32(_mm256_mullo_epi32(vci0, vcol_st), _mm256_slli_epi32(vb0, 2));
                __m256i vo1 = _mm256_add_epi32(_mm256_mullo_epi32(vci1, vcol_st), _mm256_slli_epi32(vb1, 2));
                uint32_t o0[8] __attribute__((aligned(32))), o1[8] __attribute__((aligned(32)));
                _mm256_store_si256((__m256i *)o0, vo0);
                _mm256_store_si256((__m256i *)o1, vo1);
                load8_fab_ps(sp0 + o0[0], sp0 + o0[1], sp0 + o0[2], sp0 + o0[3],
                             sp0 + o0[4], sp0 + o0[5], sp0 + o0[6], sp0 + o0[7], &far, &fai, &fbr, &fbi);
                load8_fab_ps(sp1 + o1[0], sp1 + o1[1], sp1 + o1[2], sp1 + o1[3],
                             sp1 + o1[4], sp1 + o1[5], sp1 + o1[6], sp1 + o1[7], &zar, &zai, &zbr, &zbi);
            } else {
                int32_t b0[8], b1[8], ci0[8], ci1[8];
                _mm_storeu_si128((__m128i *)(b0 + 0), b0_lo); _mm_storeu_si128((__m128i *)(b0 + 4), b0_hi);
                _mm_storeu_si128((__m128i *)(b1 + 0), b1_lo); _mm_storeu_si128((__m128i *)(b1 + 4), b1_hi);
                _mm256_storeu_si256((__m256i *)ci0, vci0);
                _mm256_storeu_si256((__m256i *)ci1, vci1);
                load8_fab_ps(sp0 + (size_t)ci0[0] * col_stride + (size_t)b0[0] * 4u, sp0 + (size_t)ci0[1] * col_stride + (size_t)b0[1] * 4u,
                             sp0 + (size_t)ci0[2] * col_stride + (size_t)b0[2] * 4u, sp0 + (size_t)ci0[3] * col_stride + (size_t)b0[3] * 4u,
                             sp0 + (size_t)ci0[4] * col_stride + (size_t)b0[4] * 4u, sp0 + (size_t)ci0[5] * col_stride + (size_t)b0[5] * 4u,
                             sp0 + (size_t)ci0[6] * col_stride + (size_t)b0[6] * 4u, sp0 + (size_t)ci0[7] * col_stride + (size_t)b0[7] * 4u,
                             &far, &fai, &fbr, &fbi);
                load8_fab_ps(sp1 + (size_t)ci1[0] * col_stride + (size_t)b1[0] * 4u, sp1 + (size_t)ci1[1] * col_stride + (size_t)b1[1] * 4u,
                             sp1 + (size_t)ci1[2] * col_stride + (size_t)b1[2] * 4u, sp1 + (size_t)ci1[3] * col_stride + (size_t)b1[3] * 4u,
                             sp1 + (size_t)ci1[4] * col_stride + (size_t)b1[4] * 4u, sp1 + (size_t)ci1[5] * col_stride + (size_t)b1[5] * 4u,
                             sp1 + (size_t)ci1[6] * col_stride + (size_t)b1[6] * 4u, sp1 + (size_t)ci1[7] * col_stride + (size_t)b1[7] * 4u,
                             &zar, &zai, &zbr, &zbi);
            }
        }

        __m256 cr, sr;
        if (max_mode == 2) {
            __m256d ph0 = _mm256_fmadd_pd(vc1_fdd, fdd0, _mm256_fmadd_pd(vc1_fd, fd0, _mm256_mul_pd(vdt1, f0)));
            __m256d ph1 = _mm256_fmadd_pd(vc1_fdd, fdd1, _mm256_fmadd_pd(vc1_fd, fd1, _mm256_mul_pd(vdt1, f1)));
            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(ph0, ph1), &sr, &cr);
        } else {
            __m256d ph0 = _mm256_fmadd_pd(vc1_fd, fd0, _mm256_mul_pd(vdt1, f0));
            __m256d ph1 = _mm256_fmadd_pd(vc1_fd, fd1, _mm256_mul_pd(vdt1, f1));
            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(ph0, ph1), &sr, &cr);
        }
        if (apply_col_rot && __builtin_expect(_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vci1)) != -1, 0)) {
            __m256 cfr0 = _mm256_i32gather_ps(col_cr_f, vci0, 4);
            __m256 cfi0 = _mm256_i32gather_ps(col_sr_f, vci0, 4);
            __m256 cfr1 = _mm256_i32gather_ps(col_cr_f, vci1, 4);
            __m256 cfi1 = _mm256_i32gather_ps(col_sr_f, vci1, 4);
            __m256 dr = _mm256_fmadd_ps(cfr1, cfr0, _mm256_mul_ps(cfi1, cfi0));
            __m256 di = _mm256_fmsub_ps(cfi1, cfr0, _mm256_mul_ps(cfr1, cfi0));
            __m256 ncr = cmulr_ps(cr, sr, dr, di);
            sr = cmuli_ps(cr, sr, dr, di);
            cr = ncr;
        }
        far = _mm256_fmadd_ps(zar, cr, _mm256_fnmadd_ps(zai, sr, far));
        fai = _mm256_fmadd_ps(zar, sr, _mm256_fmadd_ps(zai, cr, fai));
        fbr = _mm256_fmadd_ps(zbr, cr, _mm256_fnmadd_ps(zbi, sr, fbr));
        fbi = _mm256_fmadd_ps(zbr, sr, _mm256_fmadd_ps(zbi, cr, fbi));
        assemble_2f_add_ps_to_pd8(acc_S + i, far, fai, fbr, fbi, vB2, vA2, vC4);
    }
    for (; i < i_hi; i++) {
        double f = f_src[i], fd = fd_src[i], fdd = (max_mode == 2) ? fdd_src[i] : 0.0;
        int64_t b0 = (int64_t)floor((f + fd * t0s + 0.5 * fdd * t0s * t0s) * inv_df - u_const + 0.5) + (int64_t)p0;
        int64_t b1 = (int64_t)floor((f + fd * t1s + 0.5 * fdd * t1s * t1s) * inv_df - u_const + 0.5) + (int64_t)p1;
        size_t o0, o1;
        int32_t ci0 = 0, ci1 = 0;
        if (!need_col_phase) {
            size_t co = col_off_c ? col_off_c[i] : 0u;
            o0 = co + (size_t)b0 * 4u;
            o1 = co + (size_t)b1 * 4u;
        } else {
            double c0d = floor((fd + fdd * t0s - fd0_lk) * inv_dfd + 0.5);
            double c1d = floor((fd + fdd * t1s - fd0_lk) * inv_dfd + 0.5);
            if (c0d < 0.0) c0d = 0.0; else if (c0d > cmax_d) c0d = cmax_d;
            if (c1d < 0.0) c1d = 0.0; else if (c1d > cmax_d) c1d = cmax_d;
            ci0 = (int32_t)c0d; ci1 = (int32_t)c1d;
            o0 = (size_t)ci0 * col_stride + (size_t)b0 * 4u;
            o1 = (size_t)ci1 * col_stride + (size_t)b1 * 4u;
        }
        double ph = f * dt1 + fd * c1_fd + fdd * c1_fdd;
        ph = -(ph - floor(ph + 0.5));
        double sr, cr;
        scalar_sincos_cycles(ph, &sr, &cr);
        if (apply_col_rot && ci0 != ci1) {
            double cfr0 = col_cr_f[ci0], cfi0 = col_sr_f[ci0], cfr1 = col_cr_f[ci1], cfi1 = col_sr_f[ci1];
            double dr = cfr1 * cfr0 + cfi1 * cfi0, di = cfi1 * cfr0 - cfr1 * cfi0;
            double ncr = cr * dr - sr * di;
            sr = cr * di + sr * dr;
            cr = ncr;
        }
        const float *q0 = sp0 + o0, *q1 = sp1 + o1;
        double far = (double)q0[0] + (double)q1[0] * cr - (double)q1[1] * sr;
        double fai = (double)q0[1] + (double)q1[0] * sr + (double)q1[1] * cr;
        double fbr = (double)q0[2] + (double)q1[2] * cr - (double)q1[3] * sr;
        double fbi = (double)q0[3] + (double)q1[2] * sr + (double)q1[3] * cr;
        acc_S[i] += B2 * (far * far + fai * fai) + A2 * (fbr * fbr + fbi * fbi) + C4 * (far * fbr + fai * fbi);
    }
}

static __attribute__((noinline)) void segcomb_mode2_g3_stream(
    const float *sp0, const float *sp1, const float *sp2,
    double t0s, double t1s, double t2s, double p0, double p1, double p2,
    double inv_df, double u_const, double m2,
    const double *restrict f_src, const double *restrict fd_src, const double *restrict fdd_src,
    const size_t *restrict col_off_c, const float *restrict col_cr_f, const float *restrict col_sr_f,
    size_t col_stride, int off_u32_ok, double fd0_lk, double inv_dfd, double cmax_d,
    double *restrict acc_S, double B2, double A2, double C4, int64_t i_lo, int64_t i_hi,
    int max_mode, int need_col_phase, int apply_col_rot) {
    const double dt1 = t1s - t0s, dt2 = t2s - t0s;
    const double c1_fd = 0.5 * (t1s * t1s - t0s * t0s);
    const double c2_fd = 0.5 * (t2s * t2s - t0s * t0s);
    const double c1_fdd = (t1s * t1s * t1s - t0s * t0s * t0s) / 6.0 + 0.5 * dt1 * m2;
    const double c2_fdd = (t2s * t2s * t2s - t0s * t0s * t0s) / 6.0 + 0.5 * dt2 * m2;
    const __m256d vt0 = _mm256_set1_pd(t0s), vt02h = _mm256_set1_pd(0.5 * t0s * t0s), vp0 = _mm256_set1_pd(p0);
    const __m256d vt1 = _mm256_set1_pd(t1s), vt12h = _mm256_set1_pd(0.5 * t1s * t1s), vp1 = _mm256_set1_pd(p1);
    const __m256d vt2 = _mm256_set1_pd(t2s), vt22h = _mm256_set1_pd(0.5 * t2s * t2s), vp2 = _mm256_set1_pd(p2);
    const __m256d vinv_df = _mm256_set1_pd(inv_df), voff_u = _mm256_set1_pd(0.5 - u_const);
    const __m256d vdt1 = _mm256_set1_pd(dt1), vc1_fd = _mm256_set1_pd(c1_fd), vc1_fdd = _mm256_set1_pd(c1_fdd);
    const __m256d vdt2 = _mm256_set1_pd(dt2), vc2_fd = _mm256_set1_pd(c2_fd), vc2_fdd = _mm256_set1_pd(c2_fdd);
    const __m256d vB2 = _mm256_set1_pd(B2), vA2 = _mm256_set1_pd(A2), vC4 = _mm256_set1_pd(C4);
    const __m256d vfd0_lk = _mm256_set1_pd(fd0_lk), vinv_dfd = _mm256_set1_pd(inv_dfd);
    const __m256d vhalf = _mm256_set1_pd(0.5), vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd(cmax_d);
    const __m256i vcol_st = _mm256_set1_epi32((int32_t)col_stride);

    int64_t i = i_lo;
    for (; i + 8 <= i_hi; i += 8) {
        __m256d f0 = _mm256_loadu_pd(f_src + i + 0), f1 = _mm256_loadu_pd(f_src + i + 4);
        __m256d fd0 = _mm256_loadu_pd(fd_src + i + 0), fd1 = _mm256_loadu_pd(fd_src + i + 4);
        __m256d fdd0 = (max_mode == 2) ? _mm256_loadu_pd(fdd_src + i + 0) : vzero_d;
        __m256d fdd1 = (max_mode == 2) ? _mm256_loadu_pd(fdd_src + i + 4) : vzero_d;

        __m256 far, fai, fbr, fbi, zar, zai, zbr, zbi;
        __m256i vci0 = _mm256_setzero_si256();
        __m256 cfr0 = _mm256_setzero_ps(), cfi0 = _mm256_setzero_ps();
        int have_cf0 = 0;

        /* Segment s0 */
        {
            __m256d nu_lo = (max_mode == 2) ? _mm256_fmadd_pd(fdd0, vt02h, _mm256_fmadd_pd(fd0, vt0, f0))
                                            : _mm256_fmadd_pd(fd0, vt0, f0);
            __m256d nu_hi = (max_mode == 2) ? _mm256_fmadd_pd(fdd1, vt02h, _mm256_fmadd_pd(fd1, vt0, f1))
                                            : _mm256_fmadd_pd(fd1, vt0, f1);
            __m128i b_lo = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(nu_lo, vinv_df, voff_u)), vp0));
            __m128i b_hi = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(nu_hi, vinv_df, voff_u)), vp0));
            if (!need_col_phase) {
                int32_t b8[8];
                _mm_storeu_si128((__m128i *)(b8 + 0), b_lo); _mm_storeu_si128((__m128i *)(b8 + 4), b_hi);
                if (col_off_c) {
                    const size_t *co = col_off_c + i;
                    load8_fab_ps(sp0 + co[0] + (size_t)b8[0] * 4u, sp0 + co[1] + (size_t)b8[1] * 4u,
                                 sp0 + co[2] + (size_t)b8[2] * 4u, sp0 + co[3] + (size_t)b8[3] * 4u,
                                 sp0 + co[4] + (size_t)b8[4] * 4u, sp0 + co[5] + (size_t)b8[5] * 4u,
                                 sp0 + co[6] + (size_t)b8[6] * 4u, sp0 + co[7] + (size_t)b8[7] * 4u,
                                 &far, &fai, &fbr, &fbi);
                } else {
                    load8_fab_ps(sp0 + (size_t)b8[0] * 4u, sp0 + (size_t)b8[1] * 4u,
                                 sp0 + (size_t)b8[2] * 4u, sp0 + (size_t)b8[3] * 4u,
                                 sp0 + (size_t)b8[4] * 4u, sp0 + (size_t)b8[5] * 4u,
                                 sp0 + (size_t)b8[6] * 4u, sp0 + (size_t)b8[7] * 4u,
                                 &far, &fai, &fbr, &fbi);
                }
            } else {
                __m256d c_lo = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd0, vt0, fd0), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
                __m256d c_hi = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd1, vt0, fd1), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
                vci0 = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c_lo)), _mm256_cvttpd_epi32(c_hi), 1);
                if (__builtin_expect(off_u32_ok, 1)) {
                    __m256i vb = _mm256_inserti128_si256(_mm256_castsi128_si256(b_lo), b_hi, 1);
                    __m256i vo = _mm256_add_epi32(_mm256_mullo_epi32(vci0, vcol_st), _mm256_slli_epi32(vb, 2));
                    uint32_t o[8] __attribute__((aligned(32)));
                    _mm256_store_si256((__m256i *)o, vo);
                    load8_fab_ps(sp0 + o[0], sp0 + o[1], sp0 + o[2], sp0 + o[3],
                                 sp0 + o[4], sp0 + o[5], sp0 + o[6], sp0 + o[7], &far, &fai, &fbr, &fbi);
                } else {
                    int32_t b8[8], ci8[8];
                    _mm_storeu_si128((__m128i *)(b8 + 0), b_lo); _mm_storeu_si128((__m128i *)(b8 + 4), b_hi);
                    _mm256_storeu_si256((__m256i *)ci8, vci0);
                    load8_fab_ps(sp0 + (size_t)ci8[0] * col_stride + (size_t)b8[0] * 4u, sp0 + (size_t)ci8[1] * col_stride + (size_t)b8[1] * 4u,
                                 sp0 + (size_t)ci8[2] * col_stride + (size_t)b8[2] * 4u, sp0 + (size_t)ci8[3] * col_stride + (size_t)b8[3] * 4u,
                                 sp0 + (size_t)ci8[4] * col_stride + (size_t)b8[4] * 4u, sp0 + (size_t)ci8[5] * col_stride + (size_t)b8[5] * 4u,
                                 sp0 + (size_t)ci8[6] * col_stride + (size_t)b8[6] * 4u, sp0 + (size_t)ci8[7] * col_stride + (size_t)b8[7] * 4u,
                                 &far, &fai, &fbr, &fbi);
                }
            }
        }

        #define G3S_REL_STEP(SP, VT, VT2H, VP, VDT, VCFD, VCFDD) do { \
            __m256d nu_lo = (max_mode == 2) ? _mm256_fmadd_pd(fdd0, (VT2H), _mm256_fmadd_pd(fd0, (VT), f0)) \
                                            : _mm256_fmadd_pd(fd0, (VT), f0); \
            __m256d nu_hi = (max_mode == 2) ? _mm256_fmadd_pd(fdd1, (VT2H), _mm256_fmadd_pd(fd1, (VT), f1)) \
                                            : _mm256_fmadd_pd(fd1, (VT), f1); \
            __m128i b_lo = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(nu_lo, vinv_df, voff_u)), (VP))); \
            __m128i b_hi = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(nu_hi, vinv_df, voff_u)), (VP))); \
            __m256i vcis = _mm256_setzero_si256(); \
            if (!need_col_phase) { \
                int32_t b8[8]; \
                _mm_storeu_si128((__m128i *)(b8 + 0), b_lo); _mm_storeu_si128((__m128i *)(b8 + 4), b_hi); \
                if (col_off_c) { \
                    const size_t *co = col_off_c + i; \
                    load8_fab_ps((SP) + co[0] + (size_t)b8[0] * 4u, (SP) + co[1] + (size_t)b8[1] * 4u, \
                                 (SP) + co[2] + (size_t)b8[2] * 4u, (SP) + co[3] + (size_t)b8[3] * 4u, \
                                 (SP) + co[4] + (size_t)b8[4] * 4u, (SP) + co[5] + (size_t)b8[5] * 4u, \
                                 (SP) + co[6] + (size_t)b8[6] * 4u, (SP) + co[7] + (size_t)b8[7] * 4u, \
                                 &zar, &zai, &zbr, &zbi); \
                } else { \
                    load8_fab_ps((SP) + (size_t)b8[0] * 4u, (SP) + (size_t)b8[1] * 4u, \
                                 (SP) + (size_t)b8[2] * 4u, (SP) + (size_t)b8[3] * 4u, \
                                 (SP) + (size_t)b8[4] * 4u, (SP) + (size_t)b8[5] * 4u, \
                                 (SP) + (size_t)b8[6] * 4u, (SP) + (size_t)b8[7] * 4u, \
                                 &zar, &zai, &zbr, &zbi); \
                } \
            } else { \
                __m256d c_lo = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd0, (VT), fd0), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax); \
                __m256d c_hi = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(_mm256_fmadd_pd(fdd1, (VT), fd1), vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax); \
                vcis = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c_lo)), _mm256_cvttpd_epi32(c_hi), 1); \
                if (__builtin_expect(off_u32_ok, 1)) { \
                    __m256i vb = _mm256_inserti128_si256(_mm256_castsi128_si256(b_lo), b_hi, 1); \
                    __m256i vo = _mm256_add_epi32(_mm256_mullo_epi32(vcis, vcol_st), _mm256_slli_epi32(vb, 2)); \
                    uint32_t o[8] __attribute__((aligned(32))); \
                    _mm256_store_si256((__m256i *)o, vo); \
                    load8_fab_ps((SP) + o[0], (SP) + o[1], (SP) + o[2], (SP) + o[3], \
                                 (SP) + o[4], (SP) + o[5], (SP) + o[6], (SP) + o[7], &zar, &zai, &zbr, &zbi); \
                } else { \
                    int32_t b8[8], ci8[8]; \
                    _mm_storeu_si128((__m128i *)(b8 + 0), b_lo); _mm_storeu_si128((__m128i *)(b8 + 4), b_hi); \
                    _mm256_storeu_si256((__m256i *)ci8, vcis); \
                    load8_fab_ps((SP) + (size_t)ci8[0] * col_stride + (size_t)b8[0] * 4u, (SP) + (size_t)ci8[1] * col_stride + (size_t)b8[1] * 4u, \
                                 (SP) + (size_t)ci8[2] * col_stride + (size_t)b8[2] * 4u, (SP) + (size_t)ci8[3] * col_stride + (size_t)b8[3] * 4u, \
                                 (SP) + (size_t)ci8[4] * col_stride + (size_t)b8[4] * 4u, (SP) + (size_t)ci8[5] * col_stride + (size_t)b8[5] * 4u, \
                                 (SP) + (size_t)ci8[6] * col_stride + (size_t)b8[6] * 4u, (SP) + (size_t)ci8[7] * col_stride + (size_t)b8[7] * 4u, \
                                 &zar, &zai, &zbr, &zbi); \
                } \
            } \
            __m256 cr, sr; \
            if (max_mode == 2) { \
                __m256d ph0 = _mm256_fmadd_pd((VCFDD), fdd0, _mm256_fmadd_pd((VCFD), fd0, _mm256_mul_pd((VDT), f0))); \
                __m256d ph1 = _mm256_fmadd_pd((VCFDD), fdd1, _mm256_fmadd_pd((VCFD), fd1, _mm256_mul_pd((VDT), f1))); \
                avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(ph0, ph1), &sr, &cr); \
            } else { \
                __m256d ph0 = _mm256_fmadd_pd((VCFD), fd0, _mm256_mul_pd((VDT), f0)); \
                __m256d ph1 = _mm256_fmadd_pd((VCFD), fd1, _mm256_mul_pd((VDT), f1)); \
                avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(ph0, ph1), &sr, &cr); \
            } \
            if (apply_col_rot && __builtin_expect(_mm256_movemask_epi8(_mm256_cmpeq_epi32(vci0, vcis)) != -1, 0)) { \
                if (!have_cf0) { \
                    cfr0 = _mm256_i32gather_ps(col_cr_f, vci0, 4); \
                    cfi0 = _mm256_i32gather_ps(col_sr_f, vci0, 4); \
                    have_cf0 = 1; \
                } \
                __m256 cfrs = _mm256_i32gather_ps(col_cr_f, vcis, 4); \
                __m256 cfis = _mm256_i32gather_ps(col_sr_f, vcis, 4); \
                __m256 dr = _mm256_fmadd_ps(cfrs, cfr0, _mm256_mul_ps(cfis, cfi0)); \
                __m256 di = _mm256_fmsub_ps(cfis, cfr0, _mm256_mul_ps(cfrs, cfi0)); \
                __m256 ncr = cmulr_ps(cr, sr, dr, di); \
                sr = cmuli_ps(cr, sr, dr, di); \
                cr = ncr; \
            } \
            far = _mm256_fmadd_ps(zar, cr, _mm256_fnmadd_ps(zai, sr, far)); \
            fai = _mm256_fmadd_ps(zar, sr, _mm256_fmadd_ps(zai, cr, fai)); \
            fbr = _mm256_fmadd_ps(zbr, cr, _mm256_fnmadd_ps(zbi, sr, fbr)); \
            fbi = _mm256_fmadd_ps(zbr, sr, _mm256_fmadd_ps(zbi, cr, fbi)); \
        } while (0)

        G3S_REL_STEP(sp1, vt1, vt12h, vp1, vdt1, vc1_fd, vc1_fdd);
        G3S_REL_STEP(sp2, vt2, vt22h, vp2, vdt2, vc2_fd, vc2_fdd);
        #undef G3S_REL_STEP

        assemble_2f_add_ps_to_pd8(acc_S + i, far, fai, fbr, fbi, vB2, vA2, vC4);
    }
    for (; i < i_hi; i++) {
        double f = f_src[i], fd = fd_src[i], fdd = (max_mode == 2) ? fdd_src[i] : 0.0;
        const float *sps[3] = {sp0, sp1, sp2};
        const double ts[3] = {t0s, t1s, t2s};
        const double ps[3] = {p0, p1, p2};
        const double dts[3] = {0.0, dt1, dt2};
        const double cfds[3] = {0.0, c1_fd, c2_fd};
        const double cfdds[3] = {0.0, c1_fdd, c2_fdd};
        double far = 0.0, fai = 0.0, fbr = 0.0, fbi = 0.0;
        int32_t ci0 = 0;
        for (int k = 0; k < 3; k++) {
            int64_t b = (int64_t)floor((f + fd * ts[k] + 0.5 * fdd * ts[k] * ts[k]) * inv_df - u_const + 0.5) + (int64_t)ps[k];
            size_t o;
            int32_t cik = 0;
            if (!need_col_phase) {
                o = (col_off_c ? col_off_c[i] : 0u) + (size_t)b * 4u;
            } else {
                double cd = floor((fd + fdd * ts[k] - fd0_lk) * inv_dfd + 0.5);
                if (cd < 0.0) cd = 0.0; else if (cd > cmax_d) cd = cmax_d;
                cik = (int32_t)cd;
                o = (size_t)cik * col_stride + (size_t)b * 4u;
            }
            const float *qk = sps[k] + o;
            if (k == 0) {
                ci0 = cik;
                far = qk[0]; fai = qk[1]; fbr = qk[2]; fbi = qk[3];
            } else {
                double ph = f * dts[k] + fd * cfds[k] + fdd * cfdds[k];
                ph = -(ph - floor(ph + 0.5));
                double sr, cr;
                scalar_sincos_cycles(ph, &sr, &cr);
                if (apply_col_rot && cik != ci0) {
                    double cfr0 = col_cr_f[ci0], cfi0 = col_sr_f[ci0], cfrs = col_cr_f[cik], cfis = col_sr_f[cik];
                    double dr = cfrs * cfr0 + cfis * cfi0, di = cfis * cfr0 - cfrs * cfi0;
                    double ncr = cr * dr - sr * di;
                    sr = cr * di + sr * dr;
                    cr = ncr;
                }
                far += (double)qk[0] * cr - (double)qk[1] * sr;
                fai += (double)qk[0] * sr + (double)qk[1] * cr;
                fbr += (double)qk[2] * cr - (double)qk[3] * sr;
                fbi += (double)qk[2] * sr + (double)qk[3] * cr;
            }
        }
        acc_S[i] += B2 * (far * far + fai * fai) + A2 * (fbr * fbr + fbi * fbi) + C4 * (far * fbr + fai * fbi);
    }
}
#undef SEG_BCAST_LEAF_STEP
#undef SEG_BCAST_LEAF_LAST
#undef SEG_LEAF_STEP
#undef SEG_LEAF_STEP_LAST

/* ---- FFT-grid multi-frequency same-class factored linear-phase COH_SEGCOMB/rec path (WP N9: COHSEG-FG) ----
 * Exploits the high (fd, fdd) class multiplicity and sub-bin frequency spacing of fftgrid/MTF children:
 * - Groups templates in each 32k chunk by exact (fd, fdd) bits via an O(cn) compact tagged hash table.
 * - Splits each sorted (fd, fdd) class into tight frequency sub-groups (fi span <= 1.99 bins, <= 64 templates,
 *   every 8-template vector spanning <= 0.99 bins) so every segment touches at most 1..3 adjacent bins.
 * - Factors out the scalar fp64 class spin-down + column-rotation phase z_cls(s) ONCE per (sub-group, segment)
 *   and pre-rotates the 1..3 spectrum bins; all K templates in the sub-group then share a zero-spill register-
 *   resident linear-phase recurrence z *= e1 with e1 precomputed ONCE across all N blocks (EXACT). */
typedef struct {
    int32_t v0;       /* first 8-template vector index in chunk */
    int32_t nv;       /* number of 8-template vectors (1..8) */
    int32_t n_tpl;    /* actual template count in sub-group (1..64) */
    int32_t ci_const; /* constant column index when !need_cp_g */
    double fd;
    double fdd;
    double fdi;
    double fddi;
} fg_rec_sg;

/* SEGSTRIP512: the strip is split into Phase A (fg_strip_phase_a, shared), the per-sub-group pre-rotation of the
 * 1..3 spectrum bins (fg_strip_prerot, shared) and the accumulation (AVX2: fg_rec_subgrp8_strip_avx2; AVX-512:
 * fg_rec_subgrp8_strip_avx512, runtime dispatch). Both accumulations do per template exactly the same fp32 operations
 * in the same order (same recurrences, same fma chains), so they are bit-identical. */
typedef struct {
    float cr_all[64][8] __attribute__((aligned(64)));
    float sr_all[64][8] __attribute__((aligned(64)));
    double dj_all[64][8] __attribute__((aligned(64)));
    int32_t blo_all[64][8] __attribute__((aligned(64)));
    int32_t bhi_all[64][8] __attribute__((aligned(64)));
    int32_t ci_all[64][8] __attribute__((aligned(64)));
} fg_strip_pa;

static inline __attribute__((always_inline)) void fg_strip_phase_a(
    const vn_segspectra *sp, int32_t s0, int32_t s_a, int32_t len, int is_unif, double h,
    double m2, int all_k0_const, int32_t p_const_i,
    int need_cp_g, int apply_col_rot, int32_t n_col,
    double fd0_lk, double inv_dfd, const float *col_cr_f, const float *col_sr_f,
    const fg_rec_sg *sgs, int32_t n_cur, const double *restrict p_fi, fg_strip_pa *restrict pa) {
    float (*cr_all)[8] = pa->cr_all;
    float (*sr_all)[8] = pa->sr_all;
    double (*dj_all)[8] = pa->dj_all;
    int32_t (*blo_all)[8] = pa->blo_all;
    int32_t (*bhi_all)[8] = pa->bhi_all;
    int32_t (*ci_all)[8] = pa->ci_all;
    /* Phase A (8 sub-groups in parallel in AVX2): compute z_cls (with col_rot), ci, dj, b_lo, b_hi for all 8 sub-groups! */
    double fd_a[8] __attribute__((aligned(32))), fdd_a[8] __attribute__((aligned(32)));
    double fdi_a[8] __attribute__((aligned(32))), fddi_a[8] __attribute__((aligned(32)));
    double fimin_a[8] __attribute__((aligned(32))), fimax_a[8] __attribute__((aligned(32)));
    for (int32_t u = 0; u < n_cur; u++) {
        int64_t b = (int64_t)sgs[u].v0 * 8;
        fd_a[u] = sgs[u].fd; fdd_a[u] = sgs[u].fdd;
        fdi_a[u] = sgs[u].fdi; fddi_a[u] = sgs[u].fddi;
        fimin_a[u] = p_fi[b]; fimax_a[u] = p_fi[b + sgs[u].n_tpl - 1];
    }
    for (int32_t u = n_cur; u < 8; u++) {
        fd_a[u] = fd_a[0]; fdd_a[u] = fdd_a[0];
        fdi_a[u] = fdi_a[0]; fddi_a[u] = fddi_a[0];
        fimin_a[u] = fimin_a[0]; fimax_a[u] = fimax_a[0];
    }


    const double t_s0 = sp->t_mid[s0];
    const __m256d vfd0 = _mm256_load_pd(fd_a + 0), vfd1 = _mm256_load_pd(fd_a + 4);
    const __m256d vfdd0 = _mm256_load_pd(fdd_a + 0), vfdd1 = _mm256_load_pd(fdd_a + 4);
    const __m256d vfdi0 = _mm256_load_pd(fdi_a + 0), vfdi1 = _mm256_load_pd(fdi_a + 4);
    const __m256d vfddi0 = _mm256_load_pd(fddi_a + 0), vfddi1 = _mm256_load_pd(fddi_a + 4);
    const __m256d vfmin0 = _mm256_load_pd(fimin_a + 0), vfmin1 = _mm256_load_pd(fimin_a + 4);
    const __m256d vfmax0 = _mm256_load_pd(fimax_a + 0), vfmax1 = _mm256_load_pd(fimax_a + 4);
    const __m256d vfd0_lk = _mm256_set1_pd(fd0_lk), vinv_dfd = _mm256_set1_pd(inv_dfd);
    const __m256d vhalf = _mm256_set1_pd(0.5), vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd((double)(n_col - 1));

    __m256 zr_c = _mm256_set1_ps(1.0f), zi_c = _mm256_setzero_ps();
    __m256 e1r_c = zr_c, e1i_c = zi_c, e2r_c = zr_c, e2i_c = zi_c, e3r_c = zr_c, e3i_c = zi_c;
    if (is_unif) {
        __m256d vh3 = _mm256_set1_pd(h * h * h);
        __m256 d3_ph = reduce_neg_pd2_to_ps(_mm256_mul_pd(vh3, vfdd0), _mm256_mul_pd(vh3, vfdd1));
        avx2_sincos_cycles_ps(d3_ph, &e3i_c, &e3r_c);
    }

    for (int32_t j = 0; j < len; j++) {
        int32_t s = s_a + j;
        if (is_unif && (j & 15) == 0) {
            double a = sp->t_mid[s];
            __m256d c_a2h = _mm256_set1_pd(0.5 * (a * a - t_s0 * t_s0));
            __m256d c_a3s = _mm256_set1_pd((a * a * a - t_s0 * t_s0 * t_s0) / 6.0 + 0.5 * m2 * (a - t_s0));
            __m256d c_d1fd = _mm256_set1_pd((a + 0.5 * h) * h);
            __m256d c_d1fdd = _mm256_set1_pd((3.0 * a * a + 3.0 * a * h + h * h) * (h / 6.0) + 0.5 * h * m2);
            __m256d c_h2 = _mm256_set1_pd(h * h);
            __m256d c_d2fdd = _mm256_set1_pd((a + h) * h * h);
            __m256 d1_ph = reduce_neg_pd2_to_ps(
                _mm256_fmadd_pd(c_d1fdd, vfdd0, _mm256_mul_pd(c_d1fd, vfd0)),
                _mm256_fmadd_pd(c_d1fdd, vfdd1, _mm256_mul_pd(c_d1fd, vfd1)));
            __m256 d2_ph = reduce_neg_pd2_to_ps(
                _mm256_fmadd_pd(c_d2fdd, vfdd0, _mm256_mul_pd(c_h2, vfd0)),
                _mm256_fmadd_pd(c_d2fdd, vfdd1, _mm256_mul_pd(c_h2, vfd1)));
            avx2_sincos_cycles_ps_x2(d1_ph, d2_ph, &e1i_c, &e1r_c, &e2i_c, &e2r_c);
            if (s == s0) {
                zr_c = _mm256_set1_ps(1.0f);
                zi_c = _mm256_setzero_ps();
            } else {
                __m256 ph0 = reduce_neg_pd2_to_ps(
                    _mm256_fmadd_pd(c_a3s, vfdd0, _mm256_mul_pd(c_a2h, vfd0)),
                    _mm256_fmadd_pd(c_a3s, vfdd1, _mm256_mul_pd(c_a2h, vfd1)));
                avx2_sincos_cycles_ps(ph0, &zi_c, &zr_c);
            }
        }
        const double tj = sp->t_mid[s];
        const __m256d vt = _mm256_set1_pd(tj), vt2 = _mm256_set1_pd(tj * tj);
        __m256 cr = zr_c, sr = zi_c;
        if (!is_unif) {
            __m256d c_a2h = _mm256_set1_pd(0.5 * (tj * tj - t_s0 * t_s0));
            __m256d c_a3s = _mm256_set1_pd((tj * tj * tj - t_s0 * t_s0 * t_s0) / 6.0 + 0.5 * m2 * (tj - t_s0));
            __m256 ph = reduce_neg_pd2_to_ps(
                _mm256_fmadd_pd(c_a3s, vfdd0, _mm256_mul_pd(c_a2h, vfd0)),
                _mm256_fmadd_pd(c_a3s, vfdd1, _mm256_mul_pd(c_a2h, vfd1)));
            avx2_sincos_cycles_ps(ph, &sr, &cr);
        }
        if (need_cp_g) {
            __m256d fds0 = _mm256_fmadd_pd(vfdd0, vt, vfd0), fds1 = _mm256_fmadd_pd(vfdd1, vt, vfd1);
            __m256d c0 = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(fds0, vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
            __m256d c1 = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(fds1, vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
            __m256i vci = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c0)), _mm256_cvttpd_epi32(c1), 1);
            _mm256_store_si256((__m256i *)ci_all[j], vci);
            if (apply_col_rot) {
                __m256 cfr = _mm256_i32gather_ps(col_cr_f, vci, 4);
                __m256 cfi = _mm256_i32gather_ps(col_sr_f, vci, 4);
                __m256 ncr = cmulr_ps(cr, sr, cfr, cfi);
                sr = cmuli_ps(cr, sr, cfr, cfi);
                cr = ncr;
            }
        }
        _mm256_store_ps(cr_all[j], cr);
        _mm256_store_ps(sr_all[j], sr);

        __m256d dj0 = _mm256_fmadd_pd(vfddi0, vt2, _mm256_mul_pd(vfdi0, vt));
        __m256d dj1 = _mm256_fmadd_pd(vfddi1, vt2, _mm256_mul_pd(vfdi1, vt));
        _mm256_store_pd(dj_all[j] + 0, dj0);
        _mm256_store_pd(dj_all[j] + 4, dj1);

        const __m256i vpj = _mm256_set1_epi32(all_k0_const ? p_const_i : (int32_t)((int64_t)sp->pad_bins - sp->k0[s]));
        __m256i vblo = _mm256_add_epi32(
            _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_add_pd(vfmin0, dj0)))),
                                    _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_add_pd(vfmin1, dj1))), 1), vpj);
        __m256i vbhi = _mm256_add_epi32(
            _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_add_pd(vfmax0, dj0)))),
                                    _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_add_pd(vfmax1, dj1))), 1), vpj);
        _mm256_store_si256((__m256i *)blo_all[j], vblo);
        _mm256_store_si256((__m256i *)bhi_all[j], vbhi);
        if (is_unif && j + 1 < len && ((j + 1) & 15) != 0) {
            __m256 nzr = cmulr_ps(zr_c, zi_c, e1r_c, e1i_c);
            zi_c = cmuli_ps(zr_c, zi_c, e1r_c, e1i_c); zr_c = nzr;
            __m256 ne1r = cmulr_ps(e1r_c, e1i_c, e2r_c, e2i_c);
            e1i_c = cmuli_ps(e1r_c, e1i_c, e2r_c, e2i_c); e1r_c = ne1r;
            __m256 ne2r = cmulr_ps(e2r_c, e2i_c, e3r_c, e3i_c);
            e2i_c = cmuli_ps(e2r_c, e2i_c, e3r_c, e3i_c); e2r_c = ne2r;
        }
    }
}

/* SEGSTRIP512: pre-rotation of all n_cur sub-groups of the strip at once (both ISA paths). Per (u, j) the rotated
 * values are the scalar fg_strip_prerot's: x * cr - y * sr and y * cr + x * sr as separate fp32 products and one
 * add / sub (vaddsubps on (x cr, y cr, ..) and (y sr, x sr, ..)), so zT is bit-identical in every slot the
 * accumulation reads (slot 0 = bin b_lo, slot 3 = b_lo + 1, slot 2 = b_lo + 2; slot 1 and unused slots hold copies).
 * The split positions are the scalar search's (unique by the monotone predicate fi[l] + dj < thr). */
static inline __attribute__((always_inline)) void fg_strip_split(
    const double *sg_fi, int32_t L, double inv_step, double dj, int32_t b_lo, int32_t db, int32_t pj,
    int32_t *sp1m_j, int32_t *sp2m_j, int32_t *lo_out) {
    const double thr1 = (double)(b_lo + 1 - pj);
    int32_t lo;
    if (inv_step > 0.0) {
        int32_t est = (int32_t)((thr1 - dj - sg_fi[0]) * inv_step);
        if (est < 1) est = 1;
        else if (est > L - 1) est = L - 1;
        est += (est < L - 1 && sg_fi[est] + dj < thr1) ? 1 : 0;
        est -= (est > 1 && sg_fi[est - 1] + dj >= thr1) ? 1 : 0;
        if (__builtin_expect((est > 1 && sg_fi[est - 1] + dj >= thr1) ||
                             (est < L - 1 && sg_fi[est] + dj < thr1), 0)) {
            while (est > 1 && sg_fi[est - 1] + dj >= thr1) est--;
            while (est < L - 1 && sg_fi[est] + dj < thr1) est++;
        }
        lo = est;
    } else {
        lo = 1;
        int32_t hi = L - 1;
        while (lo < hi) {
            int32_t mid = (lo + hi) >> 1;
            if (sg_fi[mid] + dj < thr1) lo = mid + 1;
            else hi = mid;
        }
    }
    *sp1m_j = lo - 1;
    *lo_out = lo;
    if (__builtin_expect(db == 1, 1)) {
        *sp2m_j = 63;
    } else {
        const double thr2 = (double)(b_lo + 2 - pj);
        int32_t lo2 = lo + 1, hi2 = L - 1;
        while (lo2 < hi2) {
            int32_t mid = (lo2 + hi2) >> 1;
            if (sg_fi[mid] + dj < thr2) lo2 = mid + 1;
            else hi2 = mid;
        }
        *sp2m_j = lo2 - 1;
    }
}

/* per-sub-group constants of the split search (lanes u >= n_cur repeat u = 0, as Phase A's padding) */
typedef struct {
    const double *p_fi;
    const double *fi[8];
    int32_t fbase[8] __attribute__((aligned(32))); /* sub-group's first template index into p_fi */
    int32_t L[8] __attribute__((aligned(32)));
    int32_t cic[8] __attribute__((aligned(32)));
    double istep[8] __attribute__((aligned(64)));
    double fi0[8] __attribute__((aligned(64)));
} fg_strip_sgc;

static inline __attribute__((always_inline)) void fg_strip_sgc_init(const fg_rec_sg *sgs, int32_t n_cur,
                                                                    const double *p_fi, fg_strip_sgc *c) {
    c->p_fi = p_fi;
    for (int32_t u = 0; u < 8; u++) {
        const fg_rec_sg *sg = &sgs[u < n_cur ? u : 0];
        const double *f = p_fi + (int64_t)sg->v0 * 8;
        const int32_t L = sg->n_tpl;
        const double fi_span = f[L - 1] - f[0];
        c->fi[u] = f;
        c->fbase[u] = sg->v0 * 8;
        c->L[u] = L;
        c->cic[u] = sg->ci_const;
        c->fi0[u] = f[0];
        c->istep[u] = (L > 1 && fi_span > 1e-12) ? ((double)(L - 1) / fi_span) : 0.0;
    }
}

/* Rotation of bins b_lo and b_lo + 1 of all n_cur sub-groups (pairs of sub-groups per ymm); inactive segments zero
 * and no split (sp = 63). Returns nothing; split positions of active segments are set by fg_strip_split8_*. */
static inline __attribute__((always_inline)) void fg_strip_rot8(
    const float *sp_data, const uint8_t *seg_act, size_t seg_stride, size_t col_stride, int32_t s_a, int32_t len,
    int strip_inact, int need_cp_g, int32_t n_cur, const fg_strip_sgc *c, const fg_strip_pa *restrict pa,
    float zTa[8][64][4][4], int32_t sp1t[64][8], int32_t sp2t[64][8]) {
    const float (*cr_all)[8] = pa->cr_all;
    const float (*sr_all)[8] = pa->sr_all;
    const int32_t (*blo_all)[8] = pa->blo_all;
    const int32_t (*bhi_all)[8] = pa->bhi_all;
    const int32_t (*ci_all)[8] = pa->ci_all;
    const __m256i lohi = _mm256_setr_epi32(0, 0, 0, 0, 1, 1, 1, 1);
    for (int32_t j = 0; j < len; j++) {
        const int32_t s = s_a + j;
        if (strip_inact && !seg_act[s]) {
            for (int32_t u = 0; u < n_cur; u++) memset(zTa[u][j], 0, sizeof(zTa[u][j]));
            _mm256_store_si256((__m256i *)sp1t[j], _mm256_set1_epi32(63));
            _mm256_store_si256((__m256i *)sp2t[j], _mm256_set1_epi32(63));
            continue;
        }
        const float *row = sp_data + (size_t)s * seg_stride;
        for (int32_t u = 0; u < n_cur; u += 2) {
            const int32_t ua = u, ub = u + 1; /* ub <= 7; a lane ub >= n_cur repeats u = 0 (Phase A padding) */
            const int32_t cia = need_cp_g ? ci_all[j][ua] : c->cic[ua], cib = need_cp_g ? ci_all[j][ub] : c->cic[ub];
            const int32_t bla = blo_all[j][ua], blb = blo_all[j][ub];
            const int32_t dba = bhi_all[j][ua] - bla, dbb = bhi_all[j][ub] - blb;
            const float *pa_ = row + (size_t)cia * col_stride + (size_t)bla * 4u;
            const float *pb_ = row + (size_t)cib * col_stride + (size_t)blb * 4u;
            const __m256 q0 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(pa_)), _mm_loadu_ps(pb_), 1);
            const __m256 q1 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(pa_ + (dba > 0 ? 4 : 0))),
                                                   _mm_loadu_ps(pb_ + (dbb > 0 ? 4 : 0)), 1);
            const __m256 crv = _mm256_permutevar8x32_ps(
                _mm256_castps128_ps256(_mm_castpd_ps(_mm_load_sd((const double *)&cr_all[j][ua]))), lohi);
            const __m256 srv = _mm256_permutevar8x32_ps(
                _mm256_castps128_ps256(_mm_castpd_ps(_mm_load_sd((const double *)&sr_all[j][ua]))), lohi);
            /* (x cr - y sr, y cr + x sr, ..) per complex pair */
            const __m256 r0 = _mm256_addsub_ps(_mm256_mul_ps(q0, crv), _mm256_mul_ps(_mm256_permute_ps(q0, 0xB1), srv));
            const __m256 r1 = _mm256_addsub_ps(_mm256_mul_ps(q1, crv), _mm256_mul_ps(_mm256_permute_ps(q1, 0xB1), srv));
            const __m256 t0 = _mm256_unpacklo_ps(r0, r1); /* r0[0] r1[0] r0[1] r1[1] */
            const __m256 t1 = _mm256_unpackhi_ps(r0, r1); /* r0[2] r1[2] r0[3] r1[3] */
            const __m256 o0 = _mm256_permute_ps(t0, _MM_SHUFFLE(1, 1, 1, 0));
            const __m256 o1 = _mm256_permute_ps(t0, _MM_SHUFFLE(3, 3, 3, 2));
            const __m256 o2 = _mm256_permute_ps(t1, _MM_SHUFFLE(1, 1, 1, 0));
            const __m256 o3 = _mm256_permute_ps(t1, _MM_SHUFFLE(3, 3, 3, 2));
            _mm_store_ps(zTa[ua][j][0], _mm256_castps256_ps128(o0));
            _mm_store_ps(zTa[ua][j][1], _mm256_castps256_ps128(o1));
            _mm_store_ps(zTa[ua][j][2], _mm256_castps256_ps128(o2));
            _mm_store_ps(zTa[ua][j][3], _mm256_castps256_ps128(o3));
            _mm_store_ps(zTa[ub][j][0], _mm256_extractf128_ps(o0, 1));
            _mm_store_ps(zTa[ub][j][1], _mm256_extractf128_ps(o1, 1));
            _mm_store_ps(zTa[ub][j][2], _mm256_extractf128_ps(o2, 1));
            _mm_store_ps(zTa[ub][j][3], _mm256_extractf128_ps(o3, 1));
        }
    }
}

/* scalar split search of sub-group u at segment j (+ the rare third bin b_lo + 2: rotation into slot 2) */
static inline __attribute__((always_inline)) void fg_strip_split1(
    const float *sp_data, size_t seg_stride, size_t col_stride, int32_t s_a, int need_cp_g, int32_t pj,
    const fg_strip_sgc *c, const fg_strip_pa *restrict pa, int32_t u, int32_t j,
    float zTa[8][64][4][4], int32_t sp1t[64][8], int32_t sp2t[64][8]) {
    const int32_t b_lo = pa->blo_all[j][u];
    const int32_t db = pa->bhi_all[j][u] - b_lo;
    if (db == 0) {
        sp1t[j][u] = 63;
        sp2t[j][u] = 63;
        return;
    }
    int32_t lo;
    fg_strip_split(c->fi[u], c->L[u], c->istep[u], pa->dj_all[j][u], b_lo, db, pj, &sp1t[j][u], &sp2t[j][u], &lo);
    if (__builtin_expect(db != 1, 0)) {
        const int32_t ci = need_cp_g ? pa->ci_all[j][u] : c->cic[u];
        const float cr = pa->cr_all[j][u], sr = pa->sr_all[j][u];
        const float *p2 = sp_data + (size_t)(s_a + j) * seg_stride + (size_t)ci * col_stride + (size_t)b_lo * 4u + 8u;
        zTa[u][j][0][2] = p2[0] * cr - p2[1] * sr;
        zTa[u][j][1][2] = p2[0] * sr + p2[1] * cr;
        zTa[u][j][2][2] = p2[2] * cr - p2[3] * sr;
        zTa[u][j][3][2] = p2[2] * sr + p2[3] * cr;
    }
}

static inline __attribute__((always_inline)) void fg_strip_split8_scalar(
    const float *sp_data, const uint8_t *seg_act, const int64_t *sp_k0, int64_t sp_pad, size_t seg_stride,
    size_t col_stride, int32_t s_a, int32_t len, int strip_inact, int need_cp_g, int all_k0_const, int32_t p_const_i,
    int32_t n_cur, const fg_strip_sgc *c, const fg_strip_pa *restrict pa,
    float zTa[8][64][4][4], int32_t sp1t[64][8], int32_t sp2t[64][8]) {
    for (int32_t j = 0; j < len; j++) {
        const int32_t s = s_a + j;
        if (strip_inact && !seg_act[s]) continue;
        const int32_t pj = all_k0_const ? p_const_i : (int32_t)(sp_pad - sp_k0[s]);
        for (int32_t u = 0; u < n_cur; u++)
            fg_strip_split1(sp_data, seg_stride, col_stride, s_a, need_cp_g, pj, c, pa, u, j, zTa, sp1t, sp2t);
    }
}

static __attribute__((noinline)) void fg_rec_subgrp8_strip_avx2(
    const vn_segspectra *sp, size_t seg_stride, size_t col_stride,
    int32_t s0, int32_t s_a, int32_t len, int is_unif, double h,
    double m2, int all_k0_const, int32_t p_const_i,
    int need_cp_g, int apply_col_rot, int32_t n_col,
    double fd0_lk, double inv_dfd, const float *col_cr_f, const float *col_sr_f,
    const fg_rec_sg *sgs, int32_t n_cur,
    const double *restrict p_f, const double *restrict p_fi,
    const float *restrict p_e1r, const float *restrict p_e1i,
    double *restrict p_accS,
    double *restrict p_far, double *restrict p_fai,
    double *restrict p_fbr, double *restrict p_fbi,
    double B2, double A2, double C4, int fuse_2f) {
    fg_strip_pa pa;
    fg_strip_phase_a(sp, s0, s_a, len, is_unif, h, m2, all_k0_const, p_const_i, need_cp_g, apply_col_rot, n_col,
                     fd0_lk, inv_dfd, col_cr_f, col_sr_f, sgs, n_cur, p_fi, &pa);
    const double t_s0 = sp->t_mid[s0];

    /* Phase B (per sub-group u = 0..n_cur-1): pre-rotate 1..3 bins into L1D zT + dual-stream branchless AVX2 acc. */
    /* K3 MTFSEG: hoisted spectra pointers (the former uint8_t split stores may alias them -> reloaded per segment)
     * and one strip-level activity flag (gapped data: per-segment checks only in strips that hold an inactive one). */
    const float *const sp_data = sp->data;
    const uint8_t *const seg_act = sp->seg_active;
    const int64_t *const sp_k0 = sp->k0;
    const int64_t sp_pad = (int64_t)sp->pad_bins;
    int strip_inact = 0;
    if (seg_act) {
        for (int32_t j = 0; j < len; j++) strip_inact |= !seg_act[s_a + j];
    }
    const __m256d vB2 = _mm256_set1_pd(B2), vA2 = _mm256_set1_pd(A2), vC4 = _mm256_set1_pd(C4);
    const double dt_start = sp->t_mid[s_a] - t_s0;
    const __m256d vdt_s = _mm256_set1_pd(dt_start);
    const int is_first_strip = (s_a == s0);
    float zTa[8][64][4][4] __attribute__((aligned(64)));
    int32_t sp1t[64][8] __attribute__((aligned(64))), sp2t[64][8] __attribute__((aligned(64)));
    fg_strip_sgc sgc;
    fg_strip_sgc_init(sgs, n_cur, p_fi, &sgc);
    fg_strip_rot8(sp_data, seg_act, seg_stride, col_stride, s_a, len, strip_inact, need_cp_g, n_cur, &sgc, &pa, zTa,
                  sp1t, sp2t);
    fg_strip_split8_scalar(sp_data, seg_act, sp_k0, sp_pad, seg_stride, col_stride, s_a, len, strip_inact, need_cp_g, all_k0_const,
              p_const_i, n_cur, &sgc, &pa, zTa, sp1t, sp2t);

    for (int32_t u = 0; u < n_cur; u++) {
        const fg_rec_sg *sg = &sgs[u];
        const int64_t base = (int64_t)sg->v0 * 8;
        const double *sg_f = p_f + base;
        const float *sg_e1r = p_e1r + base;
        const float *sg_e1i = p_e1i + base;
        double *acc_S = p_accS + base;
        const int32_t nv = sg->nv;

        /* K3 MTFSEG: per-segment rotated bins in a lane-permute layout zT[j][component][slot], slot = 0 / 3 / 2
         * for bin b_lo / b_lo + 1 / b_lo + 2, so lane l of a vector reads slot ((l >= sp1) + (l >= sp2)) & 3 via
         * one vpermilps per component; split positions minus one (lane index > spXm <=> lane >= split; 63 = no
         * split in the sub-group). SEGSTRIP512: filled for all sub-groups by fg_strip_prerot8. */
        float (*const zT)[4][4] = zTa[u];
        const int32_t *const sp1m = &sp1t[0][u], *const sp2m = &sp2t[0][u]; /* stride 8 */

        /* lane (vbase + l) takes slot ((vbase + l > sp1m) + (vbase + l > sp2m)) & 3 (as -1 / -2 compare masks) */
        const __m256i viota = _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7);
#define FG_PERM_IDX(J, VLANE) _mm256_add_epi32(_mm256_cmpgt_epi32((VLANE), _mm256_set1_epi32(sp1m[(J) * 8])), \
                                               _mm256_cmpgt_epi32((VLANE), _mm256_set1_epi32(sp2m[(J) * 8])))
#define FG_PERM_LOAD(J, IDX, AR_O, AI_O, BR_O, BI_O) do { \
            (AR_O) = _mm256_permutevar_ps(_mm256_broadcast_ps((const __m128 *)zT[(J)][0]), (IDX)); \
            (AI_O) = _mm256_permutevar_ps(_mm256_broadcast_ps((const __m128 *)zT[(J)][1]), (IDX)); \
            (BR_O) = _mm256_permutevar_ps(_mm256_broadcast_ps((const __m128 *)zT[(J)][2]), (IDX)); \
            (BI_O) = _mm256_permutevar_ps(_mm256_broadcast_ps((const __m128 *)zT[(J)][3]), (IDX)); \
        } while (0)
#define FG_ACC(AR, AI, BR, BI, ZR, ZI, FAR, FAI, FBR, FBI) do { \
            (FAR) = _mm256_fmadd_ps((AR), (ZR), _mm256_fnmadd_ps((AI), (ZI), (FAR))); \
            (FAI) = _mm256_fmadd_ps((AR), (ZI), _mm256_fmadd_ps((AI), (ZR), (FAI))); \
            (FBR) = _mm256_fmadd_ps((BR), (ZR), _mm256_fnmadd_ps((BI), (ZI), (FBR))); \
            (FBI) = _mm256_fmadd_ps((BR), (ZI), _mm256_fmadd_ps((BI), (ZR), (FBI))); \
        } while (0)

        int32_t v = 0;
        if (is_unif) {
            /* Two 8-template vectors in flight: independent accumulator chains; per lane the same values, the same
             * dual-stream z / z1 recurrence (e2 = e1^2) and the same fma order as the former single-vector loops. */
            for (; v + 2 <= nv; v += 2) {
                const int32_t vb0 = v * 8, vb1 = vb0 + 8;
                const __m256i vl0 = _mm256_add_epi32(viota, _mm256_set1_epi32(vb0));
                const __m256i vl1 = _mm256_add_epi32(viota, _mm256_set1_epi32(vb1));
                __m256 e1r0 = _mm256_load_ps(sg_e1r + vb0), e1i0 = _mm256_load_ps(sg_e1i + vb0);
                __m256 e1r1 = _mm256_load_ps(sg_e1r + vb1), e1i1 = _mm256_load_ps(sg_e1i + vb1);
                const __m256 e2r0 = cmulr_ps(e1r0, e1i0, e1r0, e1i0), e2i0 = cmuli_ps(e1r0, e1i0, e1r0, e1i0);
                const __m256 e2r1 = cmulr_ps(e1r1, e1i1, e1r1, e1i1), e2i1 = cmuli_ps(e1r1, e1i1, e1r1, e1i1);
                __m256 zr0, zi0, zr1, zi1;
                if (is_first_strip) {
                    zr0 = zr1 = _mm256_set1_ps(1.0f);
                    zi0 = zi1 = _mm256_setzero_ps();
                } else {
                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(_mm256_load_pd(sg_f + vb0 + 0), vdt_s),
                                                               _mm256_mul_pd(_mm256_load_pd(sg_f + vb0 + 4), vdt_s)),
                                          &zi0, &zr0);
                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(_mm256_load_pd(sg_f + vb1 + 0), vdt_s),
                                                               _mm256_mul_pd(_mm256_load_pd(sg_f + vb1 + 4), vdt_s)),
                                          &zi1, &zr1);
                }
                __m256 yr0 = cmulr_ps(zr0, zi0, e1r0, e1i0), yi0 = cmuli_ps(zr0, zi0, e1r0, e1i0);
                __m256 yr1 = cmulr_ps(zr1, zi1, e1r1, e1i1), yi1 = cmuli_ps(zr1, zi1, e1r1, e1i1);
                __m256 far0 = _mm256_setzero_ps(), fai0 = _mm256_setzero_ps();
                __m256 fbr0 = _mm256_setzero_ps(), fbi0 = _mm256_setzero_ps();
                __m256 far1 = _mm256_setzero_ps(), fai1 = _mm256_setzero_ps();
                __m256 fbr1 = _mm256_setzero_ps(), fbi1 = _mm256_setzero_ps();
                int32_t j = 0;
                for (; j + 2 <= len; j += 2) {
                    __m256 ar, ai, br, bi;
                    FG_PERM_LOAD(j, FG_PERM_IDX(j, vl0), ar, ai, br, bi);
                    FG_ACC(ar, ai, br, bi, zr0, zi0, far0, fai0, fbr0, fbi0);
                    FG_PERM_LOAD(j, FG_PERM_IDX(j, vl1), ar, ai, br, bi);
                    FG_ACC(ar, ai, br, bi, zr1, zi1, far1, fai1, fbr1, fbi1);
                    FG_PERM_LOAD(j + 1, FG_PERM_IDX(j + 1, vl0), ar, ai, br, bi);
                    FG_ACC(ar, ai, br, bi, yr0, yi0, far0, fai0, fbr0, fbi0);
                    FG_PERM_LOAD(j + 1, FG_PERM_IDX(j + 1, vl1), ar, ai, br, bi);
                    FG_ACC(ar, ai, br, bi, yr1, yi1, far1, fai1, fbr1, fbi1);
                    if (j + 2 < len) {
                        __m256 t;
                        t = cmulr_ps(zr0, zi0, e2r0, e2i0); zi0 = cmuli_ps(zr0, zi0, e2r0, e2i0); zr0 = t;
                        t = cmulr_ps(yr0, yi0, e2r0, e2i0); yi0 = cmuli_ps(yr0, yi0, e2r0, e2i0); yr0 = t;
                        t = cmulr_ps(zr1, zi1, e2r1, e2i1); zi1 = cmuli_ps(zr1, zi1, e2r1, e2i1); zr1 = t;
                        t = cmulr_ps(yr1, yi1, e2r1, e2i1); yi1 = cmuli_ps(yr1, yi1, e2r1, e2i1); yr1 = t;
                    }
                }
                if (j < len) {
                    __m256 ar, ai, br, bi;
                    FG_PERM_LOAD(j, FG_PERM_IDX(j, vl0), ar, ai, br, bi);
                    FG_ACC(ar, ai, br, bi, zr0, zi0, far0, fai0, fbr0, fbi0);
                    FG_PERM_LOAD(j, FG_PERM_IDX(j, vl1), ar, ai, br, bi);
                    FG_ACC(ar, ai, br, bi, zr1, zi1, far1, fai1, fbr1, fbi1);
                }
                if (fuse_2f) {
                    assemble_2f_add_ps_to_pd8(acc_S + vb0, far0, fai0, fbr0, fbi0, vB2, vA2, vC4);
                    assemble_2f_add_ps_to_pd8(acc_S + vb1, far1, fai1, fbr1, fbi1, vB2, vA2, vC4);
                } else {
                    flush_ps_to_pd8(p_far + base + vb0, far0);
                    flush_ps_to_pd8(p_fai + base + vb0, fai0);
                    flush_ps_to_pd8(p_fbr + base + vb0, fbr0);
                    flush_ps_to_pd8(p_fbi + base + vb0, fbi0);
                    flush_ps_to_pd8(p_far + base + vb1, far1);
                    flush_ps_to_pd8(p_fai + base + vb1, fai1);
                    flush_ps_to_pd8(p_fbr + base + vb1, fbr1);
                    flush_ps_to_pd8(p_fbi + base + vb1, fbi1);
                }
            }
        }
        for (; v < nv; v++) {
            const int32_t vbase = v * 8;
            const __m256i vl = _mm256_add_epi32(viota, _mm256_set1_epi32(vbase));
            __m256 far = _mm256_setzero_ps(), fai = _mm256_setzero_ps();
            __m256 fbr = _mm256_setzero_ps(), fbi = _mm256_setzero_ps();
            if (is_unif) {
                __m256 e1r = _mm256_load_ps(sg_e1r + vbase);
                __m256 e1i = _mm256_load_ps(sg_e1i + vbase);
                __m256 e2r = cmulr_ps(e1r, e1i, e1r, e1i);
                __m256 e2i = cmuli_ps(e1r, e1i, e1r, e1i);
                __m256 zr, zi;
                if (is_first_strip) {
                    zr = _mm256_set1_ps(1.0f);
                    zi = _mm256_setzero_ps();
                } else {
                    __m256d vf0 = _mm256_load_pd(sg_f + vbase + 0);
                    __m256d vf1 = _mm256_load_pd(sg_f + vbase + 4);
                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(vf0, vdt_s), _mm256_mul_pd(vf1, vdt_s)),
                                          &zi, &zr);
                }
                __m256 zr1 = cmulr_ps(zr, zi, e1r, e1i), zi1 = cmuli_ps(zr, zi, e1r, e1i);
                int32_t j = 0;
                for (; j + 2 <= len; j += 2) {
                    __m256 ar, ai, br, bi;
                    FG_PERM_LOAD(j, FG_PERM_IDX(j, vl), ar, ai, br, bi);
                    FG_ACC(ar, ai, br, bi, zr, zi, far, fai, fbr, fbi);
                    FG_PERM_LOAD(j + 1, FG_PERM_IDX(j + 1, vl), ar, ai, br, bi);
                    FG_ACC(ar, ai, br, bi, zr1, zi1, far, fai, fbr, fbi);
                    if (j + 2 < len) {
                        __m256 nzr = cmulr_ps(zr, zi, e2r, e2i); zi = cmuli_ps(zr, zi, e2r, e2i); zr = nzr;
                        __m256 nzr1 = cmulr_ps(zr1, zi1, e2r, e2i); zi1 = cmuli_ps(zr1, zi1, e2r, e2i); zr1 = nzr1;
                    }
                }
                if (j < len) {
                    __m256 ar, ai, br, bi;
                    FG_PERM_LOAD(j, FG_PERM_IDX(j, vl), ar, ai, br, bi);
                    FG_ACC(ar, ai, br, bi, zr, zi, far, fai, fbr, fbi);
                }
            } else {
                __m256d vf0 = _mm256_load_pd(sg_f + vbase + 0), vf1 = _mm256_load_pd(sg_f + vbase + 4);
                for (int32_t j = 0; j < len; j++) {
                    double dtj = sp->t_mid[s_a + j] - t_s0;
                    __m256 zr, zi;
                    if (dtj == 0.0) {
                        zr = _mm256_set1_ps(1.0f); zi = _mm256_setzero_ps();
                    } else {
                        __m256d vdt = _mm256_set1_pd(dtj);
                        avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(vf0, vdt), _mm256_mul_pd(vf1, vdt)),
                                              &zi, &zr);
                    }
                    __m256 ar, ai, br, bi;
                    FG_PERM_LOAD(j, FG_PERM_IDX(j, vl), ar, ai, br, bi);
                    FG_ACC(ar, ai, br, bi, zr, zi, far, fai, fbr, fbi);
                }
            }

            if (fuse_2f) {
                assemble_2f_add_ps_to_pd8(acc_S + vbase, far, fai, fbr, fbi, vB2, vA2, vC4);
            } else {
                flush_ps_to_pd8(p_far + base + vbase, far);
                flush_ps_to_pd8(p_fai + base + vbase, fai);
                flush_ps_to_pd8(p_fbr + base + vbase, fbr);
                flush_ps_to_pd8(p_fbi + base + vbase, fbi);
            }
        }
#undef FG_PERM_IDX
#undef FG_PERM_LOAD
#undef FG_ACC
    }
}


/* ---- SEGSTRIP512: AVX-512 accumulation of the fg/rec strip (runtime dispatch; AVX2 above stays for CPUs without it).
 * Lane layout: zmm w of a sub-group holds templates 16 w .. 16 w + 15 (= the AVX2 path's 8-template vectors 2 w and
 * 2 w + 1); lanes past the sub-group's nv * 8 templates are masked on every load and store. Per template every helper
 * below does the same fp32 / fp64 operations in the same order as its AVX2 twin (cmulr_ps, cmuli_ps,
 * reduce_neg_pd2_to_ps, avx2_sincos_cycles_ps, FG_ACC, assemble_2f_add_ps_to_pd8, flush_ps_to_pd8): EXACT. */
#if defined(__GNUC__) && !defined(VN_NO_AVX512)
#define VN_FG_HAVE_512 1
#define FG512_TGT __attribute__((target("avx512f,avx512dq,avx512vl,avx512bw,avx2,fma")))

static inline FG512_TGT __m512 cmulr_ps512(__m512 ar, __m512 ai, __m512 br, __m512 bi) {
    return _mm512_fmsub_ps(ar, br, _mm512_mul_ps(ai, bi));
}
static inline FG512_TGT __m512 cmuli_ps512(__m512 ar, __m512 ai, __m512 br, __m512 bi) {
    return _mm512_fmadd_ps(ar, bi, _mm512_mul_ps(ai, br));
}
static inline FG512_TGT __m512 reduce_neg_pd2_to_ps512(__m512d a, __m512d b) {
    a = _mm512_sub_pd(_mm512_roundscale_pd(a, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC), a);
    b = _mm512_sub_pd(_mm512_roundscale_pd(b, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC), b);
    return _mm512_insertf32x8(_mm512_castps256_ps512(_mm512_cvtpd_ps(a)), _mm512_cvtpd_ps(b), 1);
}
static inline FG512_TGT void sincos_cycles_ps512(__m512 cyc, __m512 *sin_out, __m512 *cos_out) {
    const __m512 c4 = _mm512_set1_ps(4.0f);
    const __m512 c_qtr = _mm512_set1_ps(0.25f);
    const __m512 c_2pi = _mm512_set1_ps(6.283185307179586476925286766559f);
    __m512 q = _mm512_roundscale_ps(_mm512_mul_ps(cyc, c4), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512 r = _mm512_mul_ps(_mm512_fnmadd_ps(q, c_qtr, cyc), c_2pi);
    __m512 r2 = _mm512_mul_ps(r, r);

    __m512 sp = _mm512_set1_ps(2.7557319223985891e-6f);
    sp = _mm512_fmadd_ps(sp, r2, _mm512_set1_ps(-1.9841269841269841e-4f));
    sp = _mm512_fmadd_ps(sp, r2, _mm512_set1_ps( 8.3333333333333333e-3f));
    sp = _mm512_fmadd_ps(sp, r2, _mm512_set1_ps(-1.6666666666666667e-1f));
    __m512 sr = _mm512_fmadd_ps(_mm512_mul_ps(r, r2), sp, r);

    __m512 cp = _mm512_set1_ps(2.4801587301587302e-5f);
    cp = _mm512_fmadd_ps(cp, r2, _mm512_set1_ps(-1.3888888888888889e-3f));
    cp = _mm512_fmadd_ps(cp, r2, _mm512_set1_ps( 4.1666666666666667e-2f));
    cp = _mm512_fmadd_ps(cp, r2, _mm512_set1_ps(-5.0000000000000000e-1f));
    __m512 cr = _mm512_fmadd_ps(r2, cp, _mm512_set1_ps(1.0f));

    __m512i qi = _mm512_cvtps_epi32(q);
    __mmask16 sw = _mm512_test_epi32_mask(qi, _mm512_set1_epi32(1)); /* = sign bit of qi << 31 (AVX2 blendv) */
    __m512 s_sw = _mm512_mask_blend_ps(sw, sr, cr);
    __m512 c_sw = _mm512_mask_blend_ps(sw, cr, sr);
    __m512i s_neg = _mm512_slli_epi32(_mm512_and_si512(qi, _mm512_set1_epi32(2)), 30);
    __m512i c_neg =
        _mm512_slli_epi32(_mm512_and_si512(_mm512_add_epi32(qi, _mm512_set1_epi32(1)), _mm512_set1_epi32(2)), 30);
    *sin_out = _mm512_xor_ps(s_sw, _mm512_castsi512_ps(s_neg));
    *cos_out = _mm512_xor_ps(c_sw, _mm512_castsi512_ps(c_neg));
}
/* 8 lanes of fp32 partial sums -> fp64 2F assembly added to acc_S[0..7] (assemble_2f_add_ps_to_pd8 per lane) */
static inline FG512_TGT void assemble_2f_add_ps8_pd512(double *restrict acc_S, __m256 far, __m256 fai, __m256 fbr,
                                                       __m256 fbi, __m512d vB2, __m512d vA2, __m512d vC4) {
    __m512d fr = _mm512_cvtps_pd(far), fi = _mm512_cvtps_pd(fai);
    __m512d br = _mm512_cvtps_pd(fbr), bi = _mm512_cvtps_pd(fbi);
    __m512d n2a = _mm512_fmadd_pd(fr, fr, _mm512_mul_pd(fi, fi));
    __m512d n2b = _mm512_fmadd_pd(br, br, _mm512_mul_pd(bi, bi));
    __m512d dot = _mm512_fmadd_pd(fr, br, _mm512_mul_pd(fi, bi));
    __m512d s = _mm512_fmadd_pd(vC4, dot, _mm512_fmadd_pd(vA2, n2b, _mm512_mul_pd(vB2, n2a)));
    _mm512_storeu_pd(acc_S, _mm512_add_pd(_mm512_loadu_pd(acc_S), s));
}
static inline FG512_TGT void flush_ps8_pd512(double *dst, __m256 v) {
    _mm512_storeu_pd(dst, _mm512_add_pd(_mm512_loadu_pd(dst), _mm512_cvtps_pd(v)));
}
static inline FG512_TGT void fg512_out(int fuse_2f, int full, double *acc_S, double *p_far, double *p_fai,
                                       double *p_fbr, double *p_fbi, int64_t off, __m512 far, __m512 fai, __m512 fbr,
                                       __m512 fbi, __m512d vB2, __m512d vA2, __m512d vC4) {
    if (fuse_2f) {
        assemble_2f_add_ps8_pd512(acc_S, _mm512_castps512_ps256(far), _mm512_castps512_ps256(fai),
                                  _mm512_castps512_ps256(fbr), _mm512_castps512_ps256(fbi), vB2, vA2, vC4);
        if (full)
            assemble_2f_add_ps8_pd512(acc_S + 8, _mm512_extractf32x8_ps(far, 1), _mm512_extractf32x8_ps(fai, 1),
                                      _mm512_extractf32x8_ps(fbr, 1), _mm512_extractf32x8_ps(fbi, 1), vB2, vA2, vC4);
    } else {
        double *o_far = p_far + off, *o_fai = p_fai + off, *o_fbr = p_fbr + off, *o_fbi = p_fbi + off;
        flush_ps8_pd512(o_far, _mm512_castps512_ps256(far));
        flush_ps8_pd512(o_fai, _mm512_castps512_ps256(fai));
        flush_ps8_pd512(o_fbr, _mm512_castps512_ps256(fbr));
        flush_ps8_pd512(o_fbi, _mm512_castps512_ps256(fbi));
        if (full) {
            flush_ps8_pd512(o_far + 8, _mm512_extractf32x8_ps(far, 1));
            flush_ps8_pd512(o_fai + 8, _mm512_extractf32x8_ps(fai, 1));
            flush_ps8_pd512(o_fbr + 8, _mm512_extractf32x8_ps(fbr, 1));
            flush_ps8_pd512(o_fbi + 8, _mm512_extractf32x8_ps(fbi, 1));
        }
    }
}

/* Split search of all n_cur sub-groups at segment j in one zmm (8 sub-groups x fp64): the scalar search's estimate,
 * then fi[est - 1], fi[est], fi[est + 1] by masked gathers. With the predicate P(l) = (fi[l] + dj < thr1) monotone in l
 * (fi sorted), the scalar result is the unique lo = min{l in [1, L - 1]: !P(l)} (L - 1 if none); lanes where lo is
 * not in est .. est + 1, db = 2 lanes and inv_step = 0 lanes take the scalar fg_strip_split1 (same values). */
static inline FG512_TGT __attribute__((always_inline)) void fg_strip_split8_avx512(
    const float *sp_data, const uint8_t *seg_act, const int64_t *sp_k0, int64_t sp_pad, size_t seg_stride,
    size_t col_stride, int32_t s_a, int32_t len, int strip_inact, int need_cp_g, int all_k0_const, int32_t p_const_i,
    int32_t n_cur, const fg_strip_sgc *c, const fg_strip_pa *restrict pa,
    float zTa[8][64][4][4], int32_t sp1t[64][8], int32_t sp2t[64][8]) {
    const __mmask8 kcur = (__mmask8)((1u << n_cur) - 1u);
    const __m256i vfb = _mm256_load_si256((const __m256i *)c->fbase);
    const __m256i one = _mm256_set1_epi32(1), v63 = _mm256_set1_epi32(63);
    const __m256i vLm1 = _mm256_sub_epi32(_mm256_load_si256((const __m256i *)c->L), one);
    const __m512d vfi0 = _mm512_load_pd(c->fi0), vist = _mm512_load_pd(c->istep);
    const __mmask8 kist = _mm512_cmp_pd_mask(vist, _mm512_setzero_pd(), _CMP_GT_OQ);
    const double *p_fi = c->p_fi;
    for (int32_t j = 0; j < len; j++) {
        const int32_t s = s_a + j;
        if (strip_inact && !seg_act[s]) continue;
        const int32_t pj = all_k0_const ? p_const_i : (int32_t)(sp_pad - sp_k0[s]);
        const __m256i blo = _mm256_load_si256((const __m256i *)pa->blo_all[j]);
        const __m256i db = _mm256_sub_epi32(_mm256_load_si256((const __m256i *)pa->bhi_all[j]), blo);
        const __mmask8 k0 = _mm256_cmpeq_epi32_mask(db, _mm256_setzero_si256());
        const __mmask8 k1 = _mm256_cmpeq_epi32_mask(db, one);
        const __mmask8 kv = kcur & k1 & kist; /* vector lanes */
        __mmask8 ksc = kcur & (__mmask8)~k0 & (__mmask8)~kv; /* scalar lanes so far: db >= 2 or inv_step = 0 */
        __m256i r1 = v63;
        if (kv) {
            const __m512d dj = _mm512_load_pd(pa->dj_all[j]);
            const __m512d thr1 = _mm512_cvtepi32_pd(_mm256_sub_epi32(_mm256_add_epi32(blo, one), _mm256_set1_epi32(pj)));
            __m256i est = _mm512_cvttpd_epi32(_mm512_mul_pd(_mm512_sub_pd(_mm512_sub_pd(thr1, dj), vfi0), vist));
            est = _mm256_min_epi32(_mm256_max_epi32(est, one), vLm1);
            const __m256i idx = _mm256_add_epi32(vfb, est);
            const __mmask8 ke1 = _mm256_cmpeq_epi32_mask(est, one);
            const __mmask8 keL = _mm256_cmpeq_epi32_mask(est, vLm1);
            const __mmask8 keL1 = _mm256_cmpeq_epi32_mask(_mm256_add_epi32(est, one), vLm1);
            const __m512d gm = _mm512_mask_i32gather_pd(_mm512_setzero_pd(), kv & (__mmask8)~ke1,
                                                        _mm256_sub_epi32(idx, one), p_fi, 8);
            const __m512d g0 = _mm512_mask_i32gather_pd(_mm512_setzero_pd(), kv, idx, p_fi, 8);
            const __m512d gp = _mm512_mask_i32gather_pd(_mm512_setzero_pd(), kv & (__mmask8)~keL,
                                                        _mm256_add_epi32(idx, one), p_fi, 8);
            const __mmask8 pm = _mm512_cmp_pd_mask(_mm512_add_pd(gm, dj), thr1, _CMP_LT_OQ);
            const __mmask8 p0 = _mm512_cmp_pd_mask(_mm512_add_pd(g0, dj), thr1, _CMP_LT_OQ);
            const __mmask8 pp = _mm512_cmp_pd_mask(_mm512_add_pd(gp, dj), thr1, _CMP_LT_OQ);
            const __mmask8 lok = kv & (ke1 | pm);
            const __mmask8 kA = lok & (keL | (__mmask8)~p0);
            const __mmask8 kB = lok & (__mmask8)~kA & p0 & (__mmask8)~keL & (keL1 | (__mmask8)~pp);
            const __m256i lo = _mm256_mask_add_epi32(est, kB, est, one);
            r1 = _mm256_mask_sub_epi32(v63, kA | kB, lo, one);
            ksc |= kv & (__mmask8)~(kA | kB);
        }
        _mm256_store_si256((__m256i *)sp1t[j], r1);
        _mm256_store_si256((__m256i *)sp2t[j], v63);
        while (ksc) {
            const int32_t u = __builtin_ctz((unsigned)ksc);
            ksc &= (__mmask8)(ksc - 1);
            fg_strip_split1(sp_data, seg_stride, col_stride, s_a, need_cp_g, pj, c, pa, u, j, zTa, sp1t, sp2t);
        }
    }
}

static FG512_TGT __attribute__((noinline)) void fg_rec_subgrp8_strip_avx512(
    const vn_segspectra *sp, size_t seg_stride, size_t col_stride,
    int32_t s0, int32_t s_a, int32_t len, int is_unif, double h,
    double m2, int all_k0_const, int32_t p_const_i,
    int need_cp_g, int apply_col_rot, int32_t n_col,
    double fd0_lk, double inv_dfd, const float *col_cr_f, const float *col_sr_f,
    const fg_rec_sg *sgs, int32_t n_cur,
    const double *restrict p_f, const double *restrict p_fi,
    const float *restrict p_e1r, const float *restrict p_e1i,
    double *restrict p_accS,
    double *restrict p_far, double *restrict p_fai,
    double *restrict p_fbr, double *restrict p_fbi,
    double B2, double A2, double C4, int fuse_2f) {
    fg_strip_pa pa;
    fg_strip_phase_a(sp, s0, s_a, len, is_unif, h, m2, all_k0_const, p_const_i, need_cp_g, apply_col_rot, n_col,
                     fd0_lk, inv_dfd, col_cr_f, col_sr_f, sgs, n_cur, p_fi, &pa);
    const double t_s0 = sp->t_mid[s0];

    const float *const sp_data = sp->data;
    const uint8_t *const seg_act = sp->seg_active;
    const int64_t *const sp_k0 = sp->k0;
    const int64_t sp_pad = (int64_t)sp->pad_bins;
    int strip_inact = 0;
    if (seg_act) {
        for (int32_t j = 0; j < len; j++) strip_inact |= !seg_act[s_a + j];
    }
    const __m512d vB2 = _mm512_set1_pd(B2), vA2 = _mm512_set1_pd(A2), vC4 = _mm512_set1_pd(C4);
    const double dt_start = sp->t_mid[s_a] - t_s0;
    const __m512d vdt_s = _mm512_set1_pd(dt_start);
    const int is_first_strip = (s_a == s0);
    const __m512i viota = _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    const __m512i vslot3 = _mm512_set1_epi32(3), vslot2 = _mm512_set1_epi32(2);
    float zTa[8][64][4][4] __attribute__((aligned(64)));
    int32_t sp1t[64][8] __attribute__((aligned(64))), sp2t[64][8] __attribute__((aligned(64)));
    fg_strip_sgc sgc;
    fg_strip_sgc_init(sgs, n_cur, p_fi, &sgc);
    fg_strip_rot8(sp_data, seg_act, seg_stride, col_stride, s_a, len, strip_inact, need_cp_g, n_cur, &sgc, &pa, zTa,
                  sp1t, sp2t);
    fg_strip_split8_avx512(sp_data, seg_act, sp_k0, sp_pad, seg_stride, col_stride, s_a, len, strip_inact, need_cp_g, all_k0_const,
              p_const_i, n_cur, &sgc, &pa, zTa, sp1t, sp2t);

    for (int32_t u = 0; u < n_cur; u++) {
        const fg_rec_sg *sg = &sgs[u];
        const int64_t base = (int64_t)sg->v0 * 8;
        const double *sg_f = p_f + base;
        const float *sg_e1r = p_e1r + base;
        const float *sg_e1i = p_e1i + base;
        double *acc_S = p_accS + base;
        const int32_t nv = sg->nv;

        float (*const zT)[4][4] = zTa[u];
        const int32_t *const sp1m = &sp1t[0][u], *const sp2m = &sp2t[0][u]; /* stride 8 */

        /* lane l takes slot 0 (l <= sp1m), 3 (sp1m < l <= sp2m) or 2 (l > sp2m): the AVX2 path's -1 / -2 & 3 */
#define FG5_IDX(J, VLANE) _mm512_mask_mov_epi32( \
            _mm512_maskz_mov_epi32(_mm512_cmpgt_epi32_mask((VLANE), _mm512_set1_epi32(sp1m[(J) * 8])), vslot3), \
            _mm512_cmpgt_epi32_mask((VLANE), _mm512_set1_epi32(sp2m[(J) * 8])), vslot2)
#define FG5_LOAD(J, IDX, AR_O, AI_O, BR_O, BI_O) do { \
            (AR_O) = _mm512_permutevar_ps(_mm512_broadcast_f32x4(_mm_load_ps(zT[(J)][0])), (IDX)); \
            (AI_O) = _mm512_permutevar_ps(_mm512_broadcast_f32x4(_mm_load_ps(zT[(J)][1])), (IDX)); \
            (BR_O) = _mm512_permutevar_ps(_mm512_broadcast_f32x4(_mm_load_ps(zT[(J)][2])), (IDX)); \
            (BI_O) = _mm512_permutevar_ps(_mm512_broadcast_f32x4(_mm_load_ps(zT[(J)][3])), (IDX)); \
        } while (0)
#define FG5_ACC(AR, AI, BR, BI, ZR, ZI, FAR, FAI, FBR, FBI) do { \
            (FAR) = _mm512_fmadd_ps((AR), (ZR), _mm512_fnmadd_ps((AI), (ZI), (FAR))); \
            (FAI) = _mm512_fmadd_ps((AR), (ZI), _mm512_fmadd_ps((AI), (ZR), (FAI))); \
            (FBR) = _mm512_fmadd_ps((BR), (ZR), _mm512_fnmadd_ps((BI), (ZI), (FBR))); \
            (FBI) = _mm512_fmadd_ps((BR), (ZI), _mm512_fmadd_ps((BI), (ZR), (FBI))); \
        } while (0)
        /* z(start of strip) for the 16 lanes of zmm at lane offset LB with lane mask KM (sincos of -f dt_start) */
#define FG5_Z0(LB, KM, ZR_O, ZI_O) do { \
            if (is_first_strip) { \
                (ZR_O) = _mm512_set1_ps(1.0f); (ZI_O) = _mm512_setzero_ps(); \
            } else { \
                __m512d f_lo = _mm512_maskz_loadu_pd((__mmask8)(KM), sg_f + (LB)); \
                __m512d f_hi = _mm512_maskz_loadu_pd((__mmask8)((KM) >> 8), sg_f + (LB) + 8); \
                sincos_cycles_ps512(reduce_neg_pd2_to_ps512(_mm512_mul_pd(f_lo, vdt_s), _mm512_mul_pd(f_hi, vdt_s)), \
                                    &(ZI_O), &(ZR_O)); \
            } \
        } while (0)

        const int32_t nz = (nv + 1) >> 1;
        int32_t w = 0;
        if (is_unif) {
            /* two zmm (32 templates) in flight, as the AVX2 path's two ymm: same dual-stream z / y recurrence */
            for (; w + 2 <= nz; w += 2) {
                const int32_t lb0 = w * 16, lb1 = lb0 + 16;
                const int full1 = (2 * w + 4 <= nv);
                const __mmask16 km0 = (__mmask16)0xFFFF;
                const __mmask16 km1 = full1 ? (__mmask16)0xFFFF : (__mmask16)0x00FF;
                const __m512i vl0 = _mm512_add_epi32(viota, _mm512_set1_epi32(lb0));
                const __m512i vl1 = _mm512_add_epi32(viota, _mm512_set1_epi32(lb1));
                const __m512 e1r0 = _mm512_maskz_loadu_ps(km0, sg_e1r + lb0), e1i0 = _mm512_maskz_loadu_ps(km0, sg_e1i + lb0);
                const __m512 e1r1 = _mm512_maskz_loadu_ps(km1, sg_e1r + lb1), e1i1 = _mm512_maskz_loadu_ps(km1, sg_e1i + lb1);
                const __m512 e2r0 = cmulr_ps512(e1r0, e1i0, e1r0, e1i0), e2i0 = cmuli_ps512(e1r0, e1i0, e1r0, e1i0);
                const __m512 e2r1 = cmulr_ps512(e1r1, e1i1, e1r1, e1i1), e2i1 = cmuli_ps512(e1r1, e1i1, e1r1, e1i1);
                __m512 zr0, zi0, zr1, zi1;
                FG5_Z0(lb0, km0, zr0, zi0);
                FG5_Z0(lb1, km1, zr1, zi1);
                __m512 yr0 = cmulr_ps512(zr0, zi0, e1r0, e1i0), yi0 = cmuli_ps512(zr0, zi0, e1r0, e1i0);
                __m512 yr1 = cmulr_ps512(zr1, zi1, e1r1, e1i1), yi1 = cmuli_ps512(zr1, zi1, e1r1, e1i1);
                __m512 far0 = _mm512_setzero_ps(), fai0 = _mm512_setzero_ps();
                __m512 fbr0 = _mm512_setzero_ps(), fbi0 = _mm512_setzero_ps();
                __m512 far1 = _mm512_setzero_ps(), fai1 = _mm512_setzero_ps();
                __m512 fbr1 = _mm512_setzero_ps(), fbi1 = _mm512_setzero_ps();
                int32_t j = 0;
                for (; j + 2 <= len; j += 2) {
                    __m512 ar, ai, br, bi;
                    FG5_LOAD(j, FG5_IDX(j, vl0), ar, ai, br, bi);
                    FG5_ACC(ar, ai, br, bi, zr0, zi0, far0, fai0, fbr0, fbi0);
                    FG5_LOAD(j, FG5_IDX(j, vl1), ar, ai, br, bi);
                    FG5_ACC(ar, ai, br, bi, zr1, zi1, far1, fai1, fbr1, fbi1);
                    FG5_LOAD(j + 1, FG5_IDX(j + 1, vl0), ar, ai, br, bi);
                    FG5_ACC(ar, ai, br, bi, yr0, yi0, far0, fai0, fbr0, fbi0);
                    FG5_LOAD(j + 1, FG5_IDX(j + 1, vl1), ar, ai, br, bi);
                    FG5_ACC(ar, ai, br, bi, yr1, yi1, far1, fai1, fbr1, fbi1);
                    if (j + 2 < len) {
                        __m512 t;
                        t = cmulr_ps512(zr0, zi0, e2r0, e2i0); zi0 = cmuli_ps512(zr0, zi0, e2r0, e2i0); zr0 = t;
                        t = cmulr_ps512(yr0, yi0, e2r0, e2i0); yi0 = cmuli_ps512(yr0, yi0, e2r0, e2i0); yr0 = t;
                        t = cmulr_ps512(zr1, zi1, e2r1, e2i1); zi1 = cmuli_ps512(zr1, zi1, e2r1, e2i1); zr1 = t;
                        t = cmulr_ps512(yr1, yi1, e2r1, e2i1); yi1 = cmuli_ps512(yr1, yi1, e2r1, e2i1); yr1 = t;
                    }
                }
                if (j < len) {
                    __m512 ar, ai, br, bi;
                    FG5_LOAD(j, FG5_IDX(j, vl0), ar, ai, br, bi);
                    FG5_ACC(ar, ai, br, bi, zr0, zi0, far0, fai0, fbr0, fbi0);
                    FG5_LOAD(j, FG5_IDX(j, vl1), ar, ai, br, bi);
                    FG5_ACC(ar, ai, br, bi, zr1, zi1, far1, fai1, fbr1, fbi1);
                }
                fg512_out(fuse_2f, 1, acc_S + lb0, p_far, p_fai, p_fbr, p_fbi, base + lb0, far0, fai0, fbr0, fbi0, vB2, vA2, vC4);
                fg512_out(fuse_2f, full1, acc_S + lb1, p_far, p_fai, p_fbr, p_fbi, base + lb1, far1, fai1, fbr1, fbi1, vB2, vA2, vC4);
            }
        }
        for (; w < nz; w++) {
            const int32_t lb = w * 16;
            const int full = (2 * w + 2 <= nv);
            const __mmask16 km = full ? (__mmask16)0xFFFF : (__mmask16)0x00FF;
            const __m512i vl = _mm512_add_epi32(viota, _mm512_set1_epi32(lb));
            __m512 far = _mm512_setzero_ps(), fai = _mm512_setzero_ps();
            __m512 fbr = _mm512_setzero_ps(), fbi = _mm512_setzero_ps();
            if (is_unif) {
                const __m512 e1r = _mm512_maskz_loadu_ps(km, sg_e1r + lb), e1i = _mm512_maskz_loadu_ps(km, sg_e1i + lb);
                const __m512 e2r = cmulr_ps512(e1r, e1i, e1r, e1i), e2i = cmuli_ps512(e1r, e1i, e1r, e1i);
                __m512 zr, zi;
                FG5_Z0(lb, km, zr, zi);
                __m512 zr1 = cmulr_ps512(zr, zi, e1r, e1i), zi1 = cmuli_ps512(zr, zi, e1r, e1i);
                int32_t j = 0;
                for (; j + 2 <= len; j += 2) {
                    __m512 ar, ai, br, bi;
                    FG5_LOAD(j, FG5_IDX(j, vl), ar, ai, br, bi);
                    FG5_ACC(ar, ai, br, bi, zr, zi, far, fai, fbr, fbi);
                    FG5_LOAD(j + 1, FG5_IDX(j + 1, vl), ar, ai, br, bi);
                    FG5_ACC(ar, ai, br, bi, zr1, zi1, far, fai, fbr, fbi);
                    if (j + 2 < len) {
                        __m512 t;
                        t = cmulr_ps512(zr, zi, e2r, e2i); zi = cmuli_ps512(zr, zi, e2r, e2i); zr = t;
                        t = cmulr_ps512(zr1, zi1, e2r, e2i); zi1 = cmuli_ps512(zr1, zi1, e2r, e2i); zr1 = t;
                    }
                }
                if (j < len) {
                    __m512 ar, ai, br, bi;
                    FG5_LOAD(j, FG5_IDX(j, vl), ar, ai, br, bi);
                    FG5_ACC(ar, ai, br, bi, zr, zi, far, fai, fbr, fbi);
                }
            } else {
                const __m512d vf0 = _mm512_maskz_loadu_pd((__mmask8)km, sg_f + lb);
                const __m512d vf1 = _mm512_maskz_loadu_pd((__mmask8)(km >> 8), sg_f + lb + 8);
                for (int32_t j = 0; j < len; j++) {
                    double dtj = sp->t_mid[s_a + j] - t_s0;
                    __m512 zr, zi;
                    if (dtj == 0.0) {
                        zr = _mm512_set1_ps(1.0f); zi = _mm512_setzero_ps();
                    } else {
                        __m512d vdt = _mm512_set1_pd(dtj);
                        sincos_cycles_ps512(reduce_neg_pd2_to_ps512(_mm512_mul_pd(vf0, vdt), _mm512_mul_pd(vf1, vdt)),
                                            &zi, &zr);
                    }
                    __m512 ar, ai, br, bi;
                    FG5_LOAD(j, FG5_IDX(j, vl), ar, ai, br, bi);
                    FG5_ACC(ar, ai, br, bi, zr, zi, far, fai, fbr, fbi);
                }
            }
            fg512_out(fuse_2f, full, acc_S + lb, p_far, p_fai, p_fbr, p_fbi, base + lb, far, fai, fbr, fbi, vB2, vA2, vC4);
        }
#undef FG5_IDX
#undef FG5_LOAD
#undef FG5_ACC
#undef FG5_Z0
    }
}

/* VN_SEGSTRIP_ISA=avx2 forces the AVX2 strip (bit-exact twin; tests and A/B); default: AVX-512 when the CPU has it. */
static int fg_strip_use_avx512(void) {
    const char *e = getenv("VN_SEGSTRIP_ISA");
    if (e && strcmp(e, "avx2") == 0) return 0;
    return (__builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512dq") &&
            __builtin_cpu_supports("avx512vl") && __builtin_cpu_supports("avx512bw")) ? 1 : 0;
}
#undef FG512_TGT
#else
static int fg_strip_use_avx512(void) { return 0; }
#endif


/* Returns 1 if handled (status in *st_out), 0 to fall back to general eval_list_rec_avx2_blk path. */
static __attribute__((noinline)) int eval_list_rec_fg_cls_avx2(
    const vn_segspectra *sp, const vn_col_lookup *col_lk,
    const double *col_cr, const double *col_sr, const float *col_cr_f, const float *col_sr_f,
    int32_t s_start, int32_t N, int32_t G, double m2, double inv_df,
    const int *blk_unif, const double *blk_h,
    const double *blk_A, const double *blk_B, const double *blk_C,
    int global_max_mode, int all_col_same, int any_col_phase,
    double u_const, int all_k0_const, int64_t k0_const,
    const vn_templates *tpl, float *stat, int allow_omp, int max_threads,
    vn_status *st_out) {
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t col_stride = (size_t)sp->stride * 4u;
    const size_t seg_stride = (size_t)sp->n_col * col_stride;
    const int64_t M_tot = (int64_t)N * (int64_t)G;
    const int32_t n_col = sp->n_col;
    const int need_cp_g = (global_max_mode == 2 && n_col > 1 && !all_col_same);
    const int apply_col_rot = (need_cp_g && any_col_phase);
    const int unif_lk_g = (need_cp_g && col_lk->uniform_1d && col_lk->col_fd != NULL);
    if (need_cp_g && !unif_lk_g) return 0;

    const double *f_src = tpl->lam[0], *fd_src = tpl->lam[1], *fdd_src = tpl->lam[2];
    double f_mn = f_src[0], f_mx = f_src[0];
    double fd_mn = fd_src[0], fd_mx = fd_src[0];
    double fdd_mn = (global_max_mode == 2) ? fdd_src[0] : 0.0, fdd_mx = fdd_mn;
    for (int64_t i = 1; i < tpl->n; i++) {
        double fv = f_src[i], fdv = fd_src[i];
        if (fv < f_mn) f_mn = fv;
        if (fv > f_mx) f_mx = fv;
        if (fdv < fd_mn) fd_mn = fdv;
        if (fdv > fd_mx) fd_mx = fdv;
        if (global_max_mode == 2) {
            double fddv = fdd_src[i];
            if (fddv < fdd_mn) fdd_mn = fddv;
            if (fddv > fdd_mx) fdd_mx = fddv;
        }
    }
    const double hi_lim = (double)(row_len - 1);
    const double off_u = 0.5 - u_const;
    for (int32_t s = s_start; s < s_start + (int32_t)M_tot; s++) {
        if (sp->seg_active && !sp->seg_active[s]) continue; /* K3 MTFSEG: inactive rows are never read */
        double ts = sp->t_mid[s];
        double pmk = all_k0_const ? (double)((int64_t)sp->pad_bins - k0_const)
                                  : (double)((int64_t)sp->pad_bins - (sp->k0 ? sp->k0[s] : 0));
        double nu_lo = f_mn + ((ts >= 0.0) ? (fd_mn * ts) : (fd_mx * ts)) +
                       ((global_max_mode == 2) ? (0.5 * fdd_mn * ts * ts) : 0.0);
        double nu_hi = f_mx + ((ts >= 0.0) ? (fd_mx * ts) : (fd_mn * ts)) +
                       ((global_max_mode == 2) ? (0.5 * fdd_mx * ts * ts) : 0.0);
        double fb_lo = nu_lo * inv_df + off_u;
        double fb_hi = nu_hi * inv_df + off_u;
        if (fb_lo + pmk < 1.0 || fb_hi + pmk >= hi_lim) return 0;
        if (fabs(fb_lo) >= 2.0e9 || fabs(fb_hi) >= 2.0e9 || fabs(pmk) >= 2.0e9) return 0;
    }

    /* Group across the entire batch (up to 512k templates, matching exec.c's 262k child batches!)
     * so c0-outer sorted fftgrid children keep ALL L=17..37 frequency templates of each (fd, fdd) class intact! */
    const int64_t CH_SZ = 524288;
    const int64_t n_ch = (tpl->n + CH_SZ - 1) / CH_SZ;
    const int32_t p_const_i = (int32_t)((int64_t)sp->pad_bins - k0_const);
    const double h_inv_df = 0.5 * inv_df;
    const double fd0_lk = col_lk->fd0, inv_dfd = col_lk->inv_dfd;
    const int multi_strip = (G > 64);
    /* SEGSTRIP512: AVX-512 strip where the CPU has it (bit-identical to the AVX2 strip) */
    void (*const fg_strip)(const vn_segspectra *, size_t, size_t, int32_t, int32_t, int32_t, int, double, double, int,
                           int32_t, int, int, int32_t, double, double, const float *, const float *, const fg_rec_sg *,
                           int32_t, const double *restrict, const double *restrict, const float *restrict,
                           const float *restrict, double *restrict, double *restrict, double *restrict,
                           double *restrict, double *restrict, double, double, double, int) =
#ifdef VN_FG_HAVE_512
        fg_strip_use_avx512() ? fg_rec_subgrp8_strip_avx512 :
#endif
        fg_rec_subgrp8_strip_avx2;

    typedef struct { uint64_t ufd, ufdd; int32_t hd, tl, cnt; } fg_cls_rec;

    for (int64_t ch = 0; ch < n_ch; ch++) {
        int64_t ch0 = ch * CH_SZ;
        int64_t cn = tpl->n - ch0;
        if (cn > CH_SZ) cn = CH_SZ;
        const double *f_ch = f_src + ch0, *fd_ch = fd_src + ch0, *fdd_ch = fdd_src + ch0;

        /* O(cn) compact 64-bit tagged hash-table grouping over full batch chunk (no 65k class cap!). */
        int64_t H = 64;
        while (H < cn) H <<= 1;
        if (H < 256) H = 256;
        uint32_t hmask = (uint32_t)(H - 1);
        int32_t cls_lim = (int32_t)((cn * 2) / 5); /* require mean_clen >= 2.5 */
        if (cls_lim > (int32_t)((H * 3) / 4)) cls_lim = (int32_t)((H * 3) / 4);
        if (cls_lim < 1) cls_lim = 1;

        uint64_t *ht_sl = (uint64_t *)calloc((size_t)H, sizeof(uint64_t));
        fg_cls_rec *crec = (fg_cls_rec *)malloc((size_t)(cls_lim + 1) * sizeof(fg_cls_rec));
        int32_t *next_ix = (int32_t *)malloc((size_t)cn * sizeof(int32_t));
        if (!ht_sl || !crec || !next_ix) {
            free(ht_sl); free(crec); free(next_ix);
            *st_out = VN_ENOMEM;
            return 1;
        }
        int32_t n_cls = 0;
        int cls_ok = 1;
        for (int64_t k = 0; k < cn; k++) {
            uint64_t u1 = 0, u2 = 0;
            memcpy(&u1, fd_ch + k, 8);
            if (global_max_mode == 2) memcpy(&u2, fdd_ch + k, 8);
            if ((u1 << 1) == 0ull) u1 = 0ull;
            if ((u2 << 1) == 0ull) u2 = 0ull;
            uint64_t hv = (u1 * 0x9E3779B97F4A7C15ull) ^ (u2 * 0xBF58476D1CE4E5B9ull);
            hv ^= hv >> 33;
            uint64_t tag = hv & 0xFFFFFFFF00000000ull;
            uint32_t pos = (uint32_t)hv & hmask;
            int32_t cid;
            for (;;) {
                uint64_t sl = ht_sl[pos];
                if (sl == 0ull) {
                    if (n_cls >= cls_lim) { cls_ok = 0; goto fg_grp_abort; }
                    cid = n_cls++;
                    ht_sl[pos] = tag | (uint64_t)(uint32_t)(cid + 1);
                    crec[cid].ufd = u1;
                    crec[cid].ufdd = u2;
                    crec[cid].hd = (int32_t)k;
                    crec[cid].tl = (int32_t)k;
                    crec[cid].cnt = 1;
                    next_ix[k] = -1;
                    goto fg_ins_done;
                }
                if ((sl & 0xFFFFFFFF00000000ull) == tag) {
                    cid = (int32_t)((uint32_t)sl) - 1;
                    if (crec[cid].ufd == u1 && crec[cid].ufdd == u2) break;
                }
                pos = (pos + 1u) & hmask;
            }
            next_ix[crec[cid].tl] = (int32_t)k;
            crec[cid].tl = (int32_t)k;
            next_ix[k] = -1;
            crec[cid].cnt++;
        fg_ins_done:;
        }
    fg_grp_abort:
        free(ht_sl);
        if (!cls_ok) {
            free(crec); free(next_ix);
            if (ch == 0) return 0; /* fall back cleanly to general eval_list_rec_avx2_blk */
            /* Tail chunk with low multiplicity: fall back cleanly via scalar reference */
            for (int64_t k = ch0; k < ch0 + cn; k++) {
                stat[k] = eval_one_rec(sp, col_lk, col_cr, col_sr, s_start, N, G, m2, inv_df, blk_unif, blk_h,
                                       f_src[k], fd_src[k], fdd_src[k]);
            }
            continue;
        }

        /* Pass 1: sort each class (O(L) no-op when already c0-sorted) & count exact n_sg / tot_vecs. */
        int32_t max_L = 0;
        for (int32_t c = 0; c < n_cls; c++) if (crec[c].cnt > max_L) max_L = crec[c].cnt;
        double *c_ftmp = (double *)malloc((size_t)max_L * sizeof(double));
        int32_t *c_otmp = (int32_t *)malloc((size_t)max_L * sizeof(int32_t));
        /* Upper bound on sub-groups and packed lanes: cn templates -> at most cn sub-groups; allocate exact after pass?
         * Better: pack directly into growable or 2-pass exact-sized arrays; 2x cn is plenty for real classes, fallback grow. */
        int64_t sg_cap = (int64_t)n_cls * 2 + 64;
        int64_t vec_cap = (cn / 4) + (int64_t)n_cls * 2 + 64;
        fg_rec_sg *sgs = (fg_rec_sg *)malloc((size_t)sg_cap * sizeof(fg_rec_sg));
        double *p_f = NULL, *p_fi = NULL;
        int32_t *p_orig = NULL;
        if (posix_memalign((void **)&p_f, 64, (size_t)vec_cap * 8u * sizeof(double)) != 0) p_f = NULL;
        if (posix_memalign((void **)&p_fi, 64, (size_t)vec_cap * 8u * sizeof(double)) != 0) p_fi = NULL;
        p_orig = (int32_t *)malloc((size_t)vec_cap * 8u * sizeof(int32_t));
        if (!c_ftmp || !c_otmp || !sgs || !p_f || !p_fi || !p_orig) {
            free(crec); free(next_ix); free(c_ftmp); free(c_otmp); free(sgs); free(p_f); free(p_fi); free(p_orig);
            *st_out = VN_ENOMEM;
            return 1;
        }

        int32_t n_sg = 0;
        int32_t tot_vecs = 0;
        int pack_oom = 0;
        for (int32_t c = 0; c < n_cls && !pack_oom; c++) {
            int32_t L = crec[c].cnt;
            int32_t cur = crec[c].hd;
            int sorted = 1;
            double prev_f = -1e300;
            for (int32_t i = 0; i < L; i++) {
                double fv = f_ch[cur];
                c_ftmp[i] = fv;
                c_otmp[i] = cur;
                if (fv < prev_f) sorted = 0;
                prev_f = fv;
                cur = next_ix[cur];
            }
            if (!sorted) {
                if (L <= 64) {
                    for (int32_t i = 1; i < L; i++) {
                        double kf = c_ftmp[i]; int32_t ko = c_otmp[i];
                        int32_t j = i - 1;
                        while (j >= 0 && c_ftmp[j] > kf) {
                            c_ftmp[j + 1] = c_ftmp[j]; c_otmp[j + 1] = c_otmp[j]; j--;
                        }
                        c_ftmp[j + 1] = kf; c_otmp[j + 1] = ko;
                    }
                } else {
                    for (int32_t gap = L >> 1; gap > 0; gap >>= 1) {
                        for (int32_t i = gap; i < L; i++) {
                            double kf = c_ftmp[i]; int32_t ko = c_otmp[i];
                            int32_t j = i;
                            while (j >= gap && c_ftmp[j - gap] > kf) {
                                c_ftmp[j] = c_ftmp[j - gap]; c_otmp[j] = c_otmp[j - gap]; j -= gap;
                            }
                            c_ftmp[j] = kf; c_otmp[j] = ko;
                        }
                    }
                }
            }
            double fd_c = 0.0, fdd_c = 0.0;
            memcpy(&fd_c, &crec[c].ufd, 8);
            memcpy(&fdd_c, &crec[c].ufdd, 8);
            double fdi_c = fd_c * inv_df, fddi_c = fdd_c * h_inv_df;
            int32_t ci_const = (!need_cp_g && n_col > 1 && !all_col_same)
                ? vn_col_lookup_find(col_lk, fd_c, 0.0) : 0;

            int32_t pos = 0;
            while (pos < L) {
                double fi_g0 = c_ftmp[pos] * inv_df + off_u;
                int32_t sg_end = pos + 1;
                int32_t sg_lim = pos + 64;
                if (sg_lim > L) sg_lim = L;
                double fi_v0 = fi_g0;
                while (sg_end < sg_lim) {
                    int32_t loc = sg_end - pos;
                    double fi_k = c_ftmp[sg_end] * inv_df + off_u;
                    if (fi_k - fi_g0 > 1.99) break;
                    if ((loc & 7) == 0) fi_v0 = fi_k;
                    else if (fi_k - fi_v0 > 0.99) break;
                    sg_end++;
                }
                int32_t n_t = sg_end - pos;
                int32_t nv = (n_t + 7) >> 3;
                if ((int64_t)n_sg >= sg_cap) {
                    int64_t ncap = sg_cap * 2;
                    fg_rec_sg *ns = (fg_rec_sg *)realloc(sgs, (size_t)ncap * sizeof(fg_rec_sg));
                    if (!ns) { pack_oom = 1; break; }
                    sgs = ns; sg_cap = ncap;
                }
                if ((int64_t)tot_vecs + nv > vec_cap) {
                    int64_t ncap = vec_cap * 2;
                    while (ncap < (int64_t)tot_vecs + nv) ncap *= 2;
                    double *nf = NULL, *nfi = NULL;
                    if (posix_memalign((void **)&nf, 64, (size_t)ncap * 8u * sizeof(double)) != 0) nf = NULL;
                    if (posix_memalign((void **)&nfi, 64, (size_t)ncap * 8u * sizeof(double)) != 0) nfi = NULL;
                    int32_t *no = (int32_t *)realloc(p_orig, (size_t)ncap * 8u * sizeof(int32_t));
                    if (!nf || !nfi || !no) { free(nf); free(nfi); if (no) p_orig = no; pack_oom = 1; break; }
                    memcpy(nf, p_f, (size_t)tot_vecs * 8u * sizeof(double));
                    memcpy(nfi, p_fi, (size_t)tot_vecs * 8u * sizeof(double));
                    free(p_f); free(p_fi);
                    p_f = nf; p_fi = nfi; p_orig = no; vec_cap = ncap;
                }
                int32_t v0 = tot_vecs;
                int64_t base = (int64_t)v0 * 8;
                for (int32_t i = 0; i < n_t; i++) {
                    double fv = c_ftmp[pos + i];
                    p_f[base + i] = fv;
                    p_fi[base + i] = fv * inv_df + off_u;
                    p_orig[base + i] = c_otmp[pos + i];
                }
                for (int32_t i = n_t; i < nv * 8; i++) {
                    p_f[base + i] = p_f[base + n_t - 1];
                    p_fi[base + i] = p_fi[base + n_t - 1];
                    p_orig[base + i] = -1;
                }
                fg_rec_sg *sg = &sgs[n_sg++];
                sg->v0 = v0;
                sg->nv = nv;
                sg->n_tpl = n_t;
                sg->ci_const = ci_const;
                sg->fd = fd_c;
                sg->fdd = fdd_c;
                sg->fdi = fdi_c;
                sg->fddi = fddi_c;
                tot_vecs += nv;
                pos = sg_end;
            }
        }
        free(crec); free(next_ix); free(c_ftmp); free(c_otmp);
        if (pack_oom) {
            free(sgs); free(p_f); free(p_fi); free(p_orig);
            *st_out = VN_ENOMEM;
            return 1;
        }
        /* Guard: if wide spacing split into mostly 1-2 tpl sub-groups, fall back on first chunk. */
        if (ch == 0 && (int64_t)n_sg * 3 > cn) {
            free(sgs); free(p_f); free(p_fi); free(p_orig);
            return 0;
        }

        const int64_t tot_lanes = (int64_t)tot_vecs * 8;
        size_t sz_pd = VN_ROUND_UP((size_t)tot_lanes * sizeof(double), 64u);
        size_t sz_pf = VN_ROUND_UP((size_t)tot_lanes * sizeof(float), 64u);
        size_t slab_need = sz_pd + 2u * sz_pf + (multi_strip ? 4u * sz_pd : 0u);
        void *slab_v = NULL;
        if (posix_memalign(&slab_v, 64, slab_need) != 0 || !slab_v) {
            free(sgs); free(p_f); free(p_fi); free(p_orig);
            *st_out = VN_ENOMEM;
            return 1;
        }
        unsigned char *slab = (unsigned char *)slab_v;
        size_t ob = 0;
        double *p_accS = (double *)(slab + ob); ob += sz_pd;
        float *p_e1r = (float *)(slab + ob); ob += sz_pf;
        float *p_e1i = (float *)(slab + ob); ob += sz_pf;
        double *p_far = NULL, *p_fai = NULL, *p_fbr = NULL, *p_fbi = NULL;
        if (multi_strip) {
            p_far = (double *)(slab + ob); ob += sz_pd;
            p_fai = (double *)(slab + ob); ob += sz_pd;
            p_fbr = (double *)(slab + ob); ob += sz_pd;
            p_fbi = (double *)(slab + ob);
        }
        memset(p_accS, 0, (size_t)tot_lanes * sizeof(double));

        /* Deterministic OpenMP across sub-groups (100% bit-identical 1T vs NT: each sub-group is independent!). */
        #pragma omp parallel if (allow_omp && max_threads > 1 && n_sg >= 8) num_threads(max_threads)
        {
            vn_prec_thread_init();
            int tid = 0, nt_act = 1;
#ifdef _OPENMP
            tid = omp_get_thread_num();
            nt_act = omp_get_num_threads();
#endif
            int32_t si_lo = (int32_t)(((int64_t)n_sg * tid) / nt_act);
            int32_t si_hi = (int32_t)(((int64_t)n_sg * (tid + 1)) / nt_act);
            if (si_lo < si_hi) {
                int32_t v_lo = sgs[si_lo].v0;
                int32_t v_hi = sgs[si_hi - 1].v0 + sgs[si_hi - 1].nv;
                int64_t lane_lo = (int64_t)v_lo * 8;
                int64_t lane_hi = (int64_t)v_hi * 8;
                int e1_ready = 0;
                double h_cached = 0.0;

                for (int32_t g = 0; g < N; g++) {
                    double Ag = blk_A[g], Bg = blk_B[g], Cg = blk_C[g];
                    double Dg = Ag * Bg - Cg * Cg;
                    if (Dg <= 1.0e-12 * (Ag * Bg + 1.0e-300)) continue;
                    const double invD2 = 2.0 / Dg;
                    const double B2 = Bg * invD2, A2 = Ag * invD2, C4 = -2.0 * Cg * invD2;
                    const int32_t s0 = s_start + g * G;
                    const int32_t s1 = s0 + G;
                    const int is_unif = blk_unif[g];
                    const double h = blk_h[g];

                    if (is_unif && (!e1_ready || h != h_cached)) {
                        const __m256d vh = _mm256_set1_pd(h);
                        int32_t v = v_lo;
                        for (; v + 2 <= v_hi; v += 2) {
                            int64_t b0 = (int64_t)v * 8, b1 = b0 + 8;
                            __m256 ph0 = reduce_neg_pd2_to_ps(_mm256_mul_pd(_mm256_load_pd(p_f + b0 + 0), vh),
                                                              _mm256_mul_pd(_mm256_load_pd(p_f + b0 + 4), vh));
                            __m256 ph1 = reduce_neg_pd2_to_ps(_mm256_mul_pd(_mm256_load_pd(p_f + b1 + 0), vh),
                                                              _mm256_mul_pd(_mm256_load_pd(p_f + b1 + 4), vh));
                            __m256 s0v, c0v, s1v, c1v;
                            avx2_sincos_cycles_ps_x2(ph0, ph1, &s0v, &c0v, &s1v, &c1v);
                            _mm256_store_ps(p_e1r + b0, c0v); _mm256_store_ps(p_e1i + b0, s0v);
                            _mm256_store_ps(p_e1r + b1, c1v); _mm256_store_ps(p_e1i + b1, s1v);
                        }
                        if (v < v_hi) {
                            int64_t b0 = (int64_t)v * 8;
                            __m256 ph0 = reduce_neg_pd2_to_ps(_mm256_mul_pd(_mm256_load_pd(p_f + b0 + 0), vh),
                                                              _mm256_mul_pd(_mm256_load_pd(p_f + b0 + 4), vh));
                            __m256 s0v, c0v;
                            avx2_sincos_cycles_ps(ph0, &s0v, &c0v);
                            _mm256_store_ps(p_e1r + b0, c0v); _mm256_store_ps(p_e1i + b0, s0v);
                        }
                        e1_ready = 1;
                        h_cached = h;
                    }

                    if (!multi_strip) {
                        for (int32_t si = si_lo; si < si_hi; si += 8) {
                            int32_t n_cur = (si + 8 <= si_hi) ? 8 : (si_hi - si);
                            fg_strip(sp, seg_stride, col_stride, s0, s0, G, is_unif, h, m2,
                                                      all_k0_const, p_const_i, need_cp_g, apply_col_rot, n_col,
                                                      fd0_lk, inv_dfd, col_cr_f, col_sr_f, sgs + si, n_cur,
                                                      p_f, p_fi, p_e1r, p_e1i,
                                                      p_accS, NULL, NULL, NULL, NULL,
                                                      B2, A2, C4, 1);
                        }
                    } else {
                        memset(p_far + lane_lo, 0, (size_t)(lane_hi - lane_lo) * sizeof(double));
                        memset(p_fai + lane_lo, 0, (size_t)(lane_hi - lane_lo) * sizeof(double));
                        memset(p_fbr + lane_lo, 0, (size_t)(lane_hi - lane_lo) * sizeof(double));
                        memset(p_fbi + lane_lo, 0, (size_t)(lane_hi - lane_lo) * sizeof(double));
                        for (int32_t s_a = s0; s_a < s1; s_a += 64) {
                            int32_t len = s1 - s_a;
                            if (len > 64) len = 64;
                            for (int32_t si = si_lo; si < si_hi; si += 8) {
                                int32_t n_cur = (si + 8 <= si_hi) ? 8 : (si_hi - si);
                                fg_strip(sp, seg_stride, col_stride, s0, s_a, len, is_unif, h, m2,
                                                          all_k0_const, p_const_i, need_cp_g, apply_col_rot, n_col,
                                                          fd0_lk, inv_dfd, col_cr_f, col_sr_f, sgs + si, n_cur,
                                                          p_f, p_fi, p_e1r, p_e1i,
                                                          p_accS, p_far, p_fai, p_fbr, p_fbi,
                                                          B2, A2, C4, 0);
                            }
                        }
                        const __m256d vB2 = _mm256_set1_pd(B2), vA2 = _mm256_set1_pd(A2), vC4 = _mm256_set1_pd(C4);
                        for (int64_t i = lane_lo; i < lane_hi; i += 4) {
                            __m256d ar = _mm256_load_pd(p_far + i), ai = _mm256_load_pd(p_fai + i);
                            __m256d br = _mm256_load_pd(p_fbr + i), bi = _mm256_load_pd(p_fbi + i);
                            __m256d pa = _mm256_fmadd_pd(ar, ar, _mm256_mul_pd(ai, ai));
                            __m256d pb = _mm256_fmadd_pd(br, br, _mm256_mul_pd(bi, bi));
                            __m256d pc = _mm256_fmadd_pd(ar, br, _mm256_mul_pd(ai, bi));
                            __m256d s2f = _mm256_fmadd_pd(vB2, pa, _mm256_fmadd_pd(vA2, pb, _mm256_mul_pd(vC4, pc)));
                            _mm256_store_pd(p_accS + i, _mm256_add_pd(_mm256_load_pd(p_accS + i), s2f));
                        }
                    }
                }

                for (int64_t i = lane_lo; i < lane_hi; i++) {
                    int32_t oi = p_orig[i];
                    if (oi >= 0) stat[ch0 + (int64_t)oi] = (float)p_accS[i];
                }
            }
        }

        free(slab_v);
        free(sgs); free(p_f); free(p_fi); free(p_orig);
    }

    *st_out = VN_OK;
    return 1;
}

static vn_status eval_list_rec_avx2_blk(const vn_segspectra *sp, const vn_col_lookup *col_lk, const double *col_cr,
                                        const double *col_sr, int32_t s_start, int32_t N, int32_t G, double m2,
                                        double inv_df, const int *blk_unif, const double *blk_h,
                                        const vn_templates *tpl, const double *f_bin_override, float *stat,
                                        int allow_omp) {
    static const float zero4[4] = {0.0f, 0.0f, 0.0f, 0.0f};
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t col_stride = (size_t)sp->stride * 4u;
    const size_t seg_stride = (size_t)sp->n_col * col_stride;
    const size_t det_stride = (size_t)sp->n_seg * seg_stride;
    const int64_t M_tot = (int64_t)N * (int64_t)G;
    const int32_t n_det = sp->n_det_out;
    const int32_t n_col = sp->n_col;

    float col_cr_stk[128], col_sr_stk[128];
    double blk_A_stk[512], blk_B_stk[512], blk_C_stk[512];
    const int use_col_stk = (n_col <= 128);
    const int use_blk_stk = (N <= 512);
    float *col_cr_f = use_col_stk ? col_cr_stk : (float *)malloc((size_t)n_col * sizeof(float));
    float *col_sr_f = use_col_stk ? col_sr_stk : (float *)malloc((size_t)n_col * sizeof(float));
    double *blk_A = use_blk_stk ? blk_A_stk : (double *)malloc((size_t)N * sizeof(double));
    double *blk_B = use_blk_stk ? blk_B_stk : (double *)malloc((size_t)N * sizeof(double));
    double *blk_C = use_blk_stk ? blk_C_stk : (double *)malloc((size_t)N * sizeof(double));
    if (!col_cr_f || !col_sr_f || !blk_A || !blk_B || !blk_C) {
        if (!use_col_stk) { free(col_cr_f); free(col_sr_f); }
        if (!use_blk_stk) { free(blk_A); free(blk_B); free(blk_C); }
        return VN_ENOMEM;
    }
    int any_col_phase = 0;
    int all_col_same = 1;
    for (int32_t c = 0; c < n_col; c++) {
        col_cr_f[c] = (float)col_cr[c];
        col_sr_f[c] = (float)col_sr[c];
        if (col_cr[c] != 1.0 || col_sr[c] != 0.0) any_col_phase = 1;
        if (c > 0 && ((sp->col_fd && sp->col_fd[c] != sp->col_fd[0]) ||
                      (sp->col_fdd && sp->col_fdd[c] != sp->col_fdd[0]))) {
            all_col_same = 0;
        }
    }

    const double u_const = sp->subbin_u ? sp->subbin_u[s_start] : 0.0;
    const int64_t k0_const = sp->k0 ? sp->k0[s_start] : 0;
    int64_t k0_min = k0_const, k0_max = k0_const;
    int all_u_const = 1, all_k0_const = 1, all_active = 1;
    for (int32_t s = s_start; s < s_start + (int32_t)M_tot; s++) {
        if (sp->subbin_u && sp->subbin_u[s] != u_const) all_u_const = 0;
        if (sp->k0) {
            int64_t ks = sp->k0[s];
            if (ks != k0_const) all_k0_const = 0;
            if (ks < k0_min) k0_min = ks;
            if (ks > k0_max) k0_max = ks;
        }
        if (sp->seg_active && !sp->seg_active[s]) all_active = 0;
    }
    const int64_t k0_span = k0_max - k0_min;
    const int64_t row_len_k0 = row_len - k0_span;
    for (int32_t g = 0; g < N; g++) {
        int32_t s0 = s_start + g * G;
        double A = 0.0, B = 0.0, C = 0.0;
        for (int32_t j = 0; j < G; j++) {
            int32_t s = s0 + j;
            if (!all_active && !sp->seg_active[s]) continue;
            A += sp->abc[(size_t)s * 3u + 0u];
            B += sp->abc[(size_t)s * 3u + 1u];
            C += sp->abc[(size_t)s * 3u + 2u];
        }
        blk_A[g] = A;
        blk_B[g] = B;
        blk_C[g] = C;
    }

    /* Compute global max_mode once across all templates so strip length K_SEG, recurrence threshold,
     * and code path are 100% independent of OpenMP thread count (bit-identical 1 vs N threads). */
    int global_max_mode = 0;
    for (int64_t i = 0; i < tpl->n; i++) {
        if (tpl->lam[2][i] != 0.0) { global_max_mode = 2; break; }
        if (tpl->lam[1][i] != 0.0) global_max_mode = 1;
    }

    int max_threads = 1;
#ifdef _OPENMP
    if (allow_omp) {
        max_threads = omp_get_max_threads();
        if (max_threads < 1) max_threads = 1;
        /* Cap OpenMP team size so each thread gets >= ~262k terms (~100 us),
         * avoiding libgomp futex/barrier stalls on short calls at high thread counts. */
        int64_t max_useful = (M_tot * tpl->n) / 262144LL;
        if (max_useful < 1) max_useful = 1;
        if ((int64_t)max_threads > max_useful) max_threads = (int)max_useful;
    }
#else
    (void)allow_omp;
#endif
    int64_t chunk_sz = SEGCOMB_BLK_TPL;
    if (max_threads > 1 && tpl->n < chunk_sz * (int64_t)max_threads) {
        chunk_sz = (tpl->n + (int64_t)max_threads - 1) / (int64_t)max_threads;
        chunk_sz = ((chunk_sz + 7) / 8) * 8;
        if (chunk_sz < 16) chunk_sz = 16;
        if (chunk_sz > SEGCOMB_BLK_TPL) chunk_sz = SEGCOMB_BLK_TPL;
    }
    if (tpl->n < chunk_sz) {
        chunk_sz = ((tpl->n + 7) / 8) * 8;
        if (chunk_sz < 8) chunk_sz = 8;
    }
    const int64_t n_chunks = (tpl->n + chunk_sz - 1) / chunk_sz;
    const int64_t max_vecs = (chunk_sz + 7) / 8;
    const int off_fits_u32 = (seg_stride <= 0xFFFFFFFFu);
    const int32_t K_SEG_G = (global_max_mode == 2) ? 16 : ((global_max_mode == 1) ? 32 : 64);
    const int need_multi_strip = (G > K_SEG_G);
    const int need_hi_bufs = (global_max_mode >= 1);

    /* Block-outer streaming fast path for G == 2 and G == 3 (Mode 1/2, n_det == 1, all_active, in-bounds):
     * streams tpl->lam[0..2] across only G = 2 or 3 segments (~300-450 KB, L2-resident!) per block g
     * instead of touching all N*G segments (20-30 MB, L3-thrashing!) per 4096-template chunk. */
    {
        const int need_cp_g = (global_max_mode == 2 && n_col > 1 && !all_col_same);
        const int apply_cr_g = (need_cp_g && any_col_phase);
        const int unif_lk_g = (need_cp_g && col_lk->uniform_1d && col_lk->col_fd != NULL);
        if (global_max_mode >= 1 && (G == 2 || G == 3 || (global_max_mode == 2 && G >= 4 && G <= 32)) &&
            n_det == 1 && all_active && all_u_const && !f_bin_override && (!need_cp_g || unif_lk_g) && tpl->n >= 64) {
            const double *f_src = tpl->lam[0], *fd_src = tpl->lam[1], *fdd_src = tpl->lam[2];
            double f_mn = f_src[0], f_mx = f_src[0];
            double fd_mn = fd_src[0], fd_mx = fd_src[0];
            double fdd_mn = (global_max_mode == 2) ? fdd_src[0] : 0.0, fdd_mx = fdd_mn;
            for (int64_t i = 1; i < tpl->n; i++) {
                double fv = f_src[i], fdv = fd_src[i];
                if (fv < f_mn) f_mn = fv;
                if (fv > f_mx) f_mx = fv;
                if (fdv < fd_mn) fd_mn = fdv;
                if (fdv > fd_mx) fd_mx = fdv;
                if (global_max_mode == 2) {
                    double fddv = fdd_src[i];
                    if (fddv < fdd_mn) fdd_mn = fddv;
                    if (fddv > fdd_mx) fdd_mx = fddv;
                }
            }
            int all_blk_inb = 1;
            int all_i32_bin = 1;
            int all_b_nonneg = 1;
            const double hi_lim = (double)(row_len - 1);
            const double off_u = 0.5 - u_const;
            for (int32_t s = s_start; s < s_start + (int32_t)M_tot; s++) {
                double ts = sp->t_mid[s];
                double pmk = all_k0_const ? (double)((int64_t)sp->pad_bins - k0_const)
                                          : (double)((int64_t)sp->pad_bins - (sp->k0 ? sp->k0[s] : 0));
                double nu_lo = f_mn + ((ts >= 0.0) ? (fd_mn * ts) : (fd_mx * ts)) +
                               ((global_max_mode == 2) ? (0.5 * fdd_mn * ts * ts) : 0.0);
                double nu_hi = f_mx + ((ts >= 0.0) ? (fd_mx * ts) : (fd_mn * ts)) +
                               ((global_max_mode == 2) ? (0.5 * fdd_mx * ts * ts) : 0.0);
                double fb_lo = nu_lo * inv_df + off_u;
                double fb_hi = nu_hi * inv_df + off_u;
                double lo_s = fb_lo + pmk;
                double hi_s = fb_hi + pmk;
                if (lo_s < 1.0 || hi_s >= hi_lim) { all_blk_inb = 0; break; }
                if (fb_lo < 1.0) all_b_nonneg = 0;
                if (fabs(fb_lo) >= 2.0e9 || fabs(fb_hi) >= 2.0e9 || fabs(pmk) >= 2.0e9) all_i32_bin = 0;
            }
            if (all_blk_inb) {
                const int need_col_off = (!need_cp_g && n_col > 1 && !all_col_same);
                size_t sz_acc = VN_ROUND_UP((size_t)tpl->n * sizeof(double), 64u);
                size_t sz_co = need_col_off ? VN_ROUND_UP((size_t)tpl->n * sizeof(size_t), 64u) : 0u;
                const int off_u32_ok = (seg_stride <= 0x7FFFFFFFu);
                int all_well_cond = (N <= 256);
                if (all_well_cond) {
                    for (int32_t g = 0; g < N; g++) {
                        double Ag = blk_A[g], Bg = blk_B[g], Cg = blk_C[g];
                        double Dg = Ag * Bg - Cg * Cg;
                        if (Dg > 1.0e-12 * (Ag * Bg + 1.0e-300) && Dg <= 0.05 * Ag * Bg) {
                            all_well_cond = 0;
                            break;
                        }
                    }
                }
                if (global_max_mode == 2 && need_cp_g && off_u32_ok && all_well_cond && all_i32_bin && G >= 2 && G <= 32) {
                    /* Unified 2D-bucketed constant-column block-outer streaming for 2 <= G <= 32:
                     * pre-scales (fi, fdi, fddi) once per 32k chunk, hoists constant columns per bucket, and
                     * dispatches to zero-spill G=2 (16-wide), G=3, G=4 (16-wide direct 3x _x2 sincos), or G=5..32 leaves. */
                    const int64_t p_const_i = (int64_t)sp->pad_bins - k0_const;
                    const double df_s = 1.0 / inv_df;
                    const double h_inv_df = 0.5 * inv_df;
                    const double fd0_lk = col_lk->fd0, inv_dfd = col_lk->inv_dfd, cmax_d = (double)(n_col - 1);
                    const int64_t CH_SZ = 32768;

                    uint8_t blk_valid[256];
                    float blk_B2f[256], blk_A2f[256], blk_C4f[256];
                    double t_abs_max = 0.0;
                    for (int32_t s = s_start; s < s_start + (int32_t)M_tot; s++) {
                        double ta = fabs(sp->t_mid[s]);
                        if (ta > t_abs_max) t_abs_max = ta;
                    }
                    for (int32_t g = 0; g < N; g++) {
                        double Ag = blk_A[g], Bg = blk_B[g], Cg = blk_C[g];
                        double Dg = Ag * Bg - Cg * Cg;
                        if (Dg > 1.0e-12 * (Ag * Bg + 1.0e-300)) {
                            double invD2 = 2.0 / Dg;
                            blk_valid[g] = 1;
                            blk_B2f[g] = (float)(Bg * invD2);
                            blk_A2f[g] = (float)(Ag * invD2);
                            blk_C4f[g] = (float)(-2.0 * Cg * invD2);
                        } else {
                            blk_valid[g] = 0;
                            blk_B2f[g] = blk_A2f[g] = blk_C4f[g] = 0.0f;
                        }
                    }

                    int g_oom = 0;
                    #pragma omp parallel if (allow_omp && max_threads > 1 && tpl->n >= 512) num_threads(max_threads)
                    {
                        vn_prec_thread_init();
                        int tid = 0, nt_act = 1;
#ifdef _OPENMP
                        tid = omp_get_thread_num();
                        nt_act = omp_get_num_threads();
#endif
                        int64_t i_lo = ((tpl->n * (int64_t)tid) / nt_act) & ~15ll;
                        int64_t i_hi = (tid + 1 == nt_act) ? tpl->n : (((tpl->n * (int64_t)(tid + 1)) / nt_act) & ~15ll);
                        if (i_lo < i_hi) {
                            static _Thread_local unsigned char *tls_g23_buf = NULL;
                            static _Thread_local size_t tls_g23_cap = 0;
                            int64_t max_cn = i_hi - i_lo;
                            if (max_cn > CH_SZ) max_cn = CH_SZ;
                            int64_t max_H = 64;
                            while (max_H < max_cn) max_H <<= 1;
                            const int32_t CLS_BMAX = 64;
                            /* Worst-case padding across up to CLS_BMAX buckets x 4 pools (<= 70 tpl, 32 grp per bucket). */
                            size_t pad_t = (size_t)CLS_BMAX * 72u + 128u;
                            size_t pad_g = (size_t)CLS_BMAX * 32u + 64u;
                            typedef struct { uint64_t ufd, ufdd; int32_t hd, cnt; } seg_cls_rec;
                            size_t sz_d8 = VN_ROUND_UP((size_t)max_cn * sizeof(double), 64u);
                            size_t sz_dt = VN_ROUND_UP(((size_t)max_cn + pad_t) * sizeof(double), 64u);
                            size_t sz_dg = VN_ROUND_UP(((size_t)max_cn + pad_g) * sizeof(double), 64u);
                            size_t sz_i4 = VN_ROUND_UP((size_t)max_cn * sizeof(int32_t), 64u);
                            size_t sz_it = VN_ROUND_UP(((size_t)max_cn + pad_t) * sizeof(int32_t), 64u);
                            size_t sz_cr = VN_ROUND_UP((size_t)max_cn * sizeof(seg_cls_rec), 64u);
                            size_t sz_ht = VN_ROUND_UP((size_t)max_H * sizeof(uint32_t), 64u);
                            size_t sz_b2 = VN_ROUND_UP((size_t)max_cn * sizeof(uint16_t), 64u);
                            size_t need = 3u * sz_d8 + sz_dt + 2u * sz_dg + 2u * sz_i4 + 2u * sz_it + sz_cr + sz_ht + sz_b2;
                            if (need > tls_g23_cap) {
                                void *nb = NULL;
                                if (posix_memalign(&nb, 64, need) == 0 && nb) {
                                    free(tls_g23_buf);
                                    tls_g23_buf = (unsigned char *)nb;
                                    tls_g23_cap = need;
                                }
                            }
                            if (!tls_g23_buf || need > tls_g23_cap) {
                                #pragma omp atomic write
                                g_oom = 1;
                            } else {
                                size_t ob = 0;
                                double *fi_b     = (double *)(tls_g23_buf + ob); ob += sz_d8;
                                double *fdi_b    = (double *)(tls_g23_buf + ob); ob += sz_d8;
                                double *fddi_b   = (double *)(tls_g23_buf + ob); ob += sz_d8;
                                double *g_fi     = (double *)(tls_g23_buf + ob); ob += sz_dt;
                                double *g_fdi    = (double *)(tls_g23_buf + ob); ob += sz_dg;
                                double *g_fddi   = (double *)(tls_g23_buf + ob); ob += sz_dg;
                                int32_t *perm    = (int32_t *)(tls_g23_buf + ob); ob += sz_i4;
                                int32_t *next_ix = (int32_t *)(tls_g23_buf + ob); ob += sz_i4;
                                int32_t *g_idx   = (int32_t *)(tls_g23_buf + ob); ob += sz_it;
                                float *g_acc     = (float   *)(tls_g23_buf + ob); ob += sz_it;
                                seg_cls_rec *crec = (seg_cls_rec *)(tls_g23_buf + ob); ob += sz_cr;
                                uint32_t *ht_sl  = (uint32_t *)(tls_g23_buf + ob); ob += sz_ht;
                                uint16_t *bidx   = (uint16_t *)(tls_g23_buf + ob);
                                int32_t *cls_ord = perm;

                                for (int64_t ch0 = i_lo; ch0 < i_hi; ch0 += CH_SZ) {
                                    int64_t ch1 = (ch0 + CH_SZ < i_hi) ? (ch0 + CH_SZ) : i_hi;
                                    int64_t cn = ch1 - ch0;

                                    /* O(cn) L2-resident compact 32-bit tagged hash-table grouping (128 KB max). */
                                    int64_t H = 64;
                                    while (H < cn) H <<= 1;
                                    uint32_t hmask = (uint32_t)(H - 1);
                                    int32_t cls_lim = (int32_t)((cn * 3) / 4);
                                    if (cls_lim > (int32_t)((H * 3) / 4)) cls_lim = (int32_t)((H * 3) / 4);
                                    if (cls_lim > 65534) cls_lim = 65534;
                                    int cls_ok = (cn >= 64);
                                    int32_t n_cls = 0;
                                    const double *f_ch = f_src + ch0, *fd_ch = fd_src + ch0, *fdd_ch = fdd_src + ch0;
                                    if (cls_ok) {
                                        memset(ht_sl, 0, (size_t)H * sizeof(uint32_t));
                                        for (int64_t k = 0; k < cn; k++) {
                                            uint64_t u1 = 0, u2 = 0;
                                            memcpy(&u1, fd_ch + k, 8);
                                            memcpy(&u2, fdd_ch + k, 8);
                                            uint64_t hv = (u1 * 0x9E3779B97F4A7C15ull) ^ (u2 * 0xBF58476D1CE4E5B9ull);
                                            hv ^= hv >> 33;
                                            uint32_t tag = (uint32_t)(hv >> 48);
                                            uint32_t pos = (uint32_t)hv & hmask;
                                            int32_t cid;
                                            for (;;) {
                                                uint32_t sl = ht_sl[pos];
                                                if (sl == 0) {
                                                    if (n_cls >= cls_lim) { cls_ok = 0; goto seg_cls_done; }
                                                    cid = n_cls++;
                                                    ht_sl[pos] = (tag << 16) | (uint32_t)(cid + 1);
                                                    crec[cid].ufd = u1;
                                                    crec[cid].ufdd = u2;
                                                    crec[cid].hd = -1;
                                                    crec[cid].cnt = 0;
                                                    break;
                                                }
                                                if ((sl >> 16) == tag) {
                                                    cid = (int32_t)(sl & 0xFFFFu) - 1;
                                                    if (crec[cid].ufd == u1 && crec[cid].ufdd == u2) break;
                                                }
                                                pos = (pos + 1u) & hmask;
                                            }
                                            next_ix[k] = crec[cid].hd;
                                            crec[cid].hd = (int32_t)k;
                                            crec[cid].cnt++;
                                        }
                                    }
                                seg_cls_done:
                                    #define SEG_COL_CLASS(FD_LO, FD_HI, FDD_LO, FDD_HI, TS, C_OUT) do { \
                                        if (n_col == 1) { (C_OUT) = 0; } else { \
                                            double _ulo = ((FD_LO) + ((TS) >= 0.0 ? (FDD_LO) * (TS) : (FDD_HI) * (TS)) - fd0_lk) * inv_dfd + 0.5; \
                                            double _uhi = ((FD_HI) + ((TS) >= 0.0 ? (FDD_HI) * (TS) : (FDD_LO) * (TS)) - fd0_lk) * inv_dfd + 0.5; \
                                            double _eps = 1.0e-9 * (fabs(_ulo) + fabs(_uhi) + 1.0); \
                                            int32_t _clo = segcomb_col_clamp_1d(_ulo - _eps, n_col); \
                                            int32_t _chi = segcomb_col_clamp_1d(_uhi + _eps, n_col); \
                                            if (_clo == _chi) (C_OUT) = _clo; \
                                            else (C_OUT) = (_ulo - _eps >= 0.0 && _uhi + _eps < (double)n_col) ? -2 : -1; \
                                        } \
                                    } while (0)

                                    if (cls_ok) {
                                        /* Precompute fi_raw once for all cn templates. */
                                        for (int64_t k = 0; k < cn; k++) fi_b[k] = f_ch[k] * inv_df + off_u;

                                        /* Coarse fd/fdd bucketing of n_cls classes (B <= CLS_BMAX) for L2 column locality + const_col. */
                                        int32_t B = 1;
                                        int32_t boff[65];
                                        double b_fdmin[64], b_fdmax[64], b_fddmin[64], b_fddmax[64];
                                        if (n_col > 1 && fd_mx > fd_mn && n_cls >= 64) {
                                            int32_t B_fdd = 1;
                                            if (fdd_mx > fdd_mn && t_abs_max > 0.0) {
                                                double fdd_cols = (fdd_mx - fdd_mn) * t_abs_max * inv_dfd;
                                                B_fdd = (int32_t)ceil(fdd_cols * 1.5);
                                                if (B_fdd < 1) B_fdd = 1;
                                                if (B_fdd > 8) B_fdd = 8;
                                            }
                                            int32_t B_fd = n_col;
                                            int use_col_align = 1;
                                            if (B_fd > CLS_BMAX) { B_fd = CLS_BMAX; B_fdd = 1; use_col_align = 0; }
                                            else if (B_fd * B_fdd > CLS_BMAX) {
                                                B_fdd = CLS_BMAX / B_fd;
                                                if (B_fdd < 1) B_fdd = 1;
                                            }
                                            B = B_fd * B_fdd;
                                            const double inv_bfd = (double)(B_fd - 1) / (fd_mx - fd_mn);
                                            const double inv_bfdd = (B_fdd > 1) ? ((double)(B_fdd - 1) / (fdd_mx - fdd_mn)) : 0.0;
                                            int32_t bcnt[64];
                                            memset(bcnt, 0, (size_t)B * sizeof(int32_t));
                                            for (int32_t b = 0; b < B; b++) {
                                                b_fdmin[b] = 1e300; b_fdmax[b] = -1e300;
                                                b_fddmin[b] = 1e300; b_fddmax[b] = -1e300;
                                            }
                                            for (int32_t cid = 0; cid < n_cls; cid++) {
                                                double fdv = 0.0, fddv = 0.0;
                                                memcpy(&fdv, &crec[cid].ufd, 8);
                                                memcpy(&fddv, &crec[cid].ufdd, 8);
                                                int32_t b1 = use_col_align
                                                    ? (int32_t)floor((fdv - fd0_lk) * inv_dfd + 0.5)
                                                    : (int32_t)((fdv - fd_mn) * inv_bfd);
                                                if (b1 < 0) b1 = 0; else if (b1 >= B_fd) b1 = B_fd - 1;
                                                int32_t b2 = 0;
                                                if (B_fdd > 1) {
                                                    b2 = (int32_t)((fddv - fdd_mn) * inv_bfdd);
                                                    if (b2 < 0) b2 = 0; else if (b2 >= B_fdd) b2 = B_fdd - 1;
                                                }
                                                int32_t b = b1 * B_fdd + b2;
                                                bidx[cid] = (uint16_t)b;
                                                bcnt[b]++;
                                                if (fdv < b_fdmin[b]) b_fdmin[b] = fdv;
                                                if (fdv > b_fdmax[b]) b_fdmax[b] = fdv;
                                                if (fddv < b_fddmin[b]) b_fddmin[b] = fddv;
                                                if (fddv > b_fddmax[b]) b_fddmax[b] = fddv;
                                            }
                                            boff[0] = 0;
                                            for (int32_t b = 0; b < B; b++) boff[b + 1] = boff[b] + bcnt[b];
                                            int32_t bcur[64];
                                            memcpy(bcur, boff, (size_t)B * sizeof(int32_t));
                                            for (int32_t cid = 0; cid < n_cls; cid++) cls_ord[bcur[bidx[cid]]++] = cid;
                                        } else {
                                            B = 1; boff[0] = 0; boff[1] = n_cls;
                                            b_fdmin[0] = fd_mn; b_fdmax[0] = fd_mx;
                                            b_fddmin[0] = fdd_mn; b_fddmax[0] = fdd_mx;
                                            for (int32_t cid = 0; cid < n_cls; cid++) cls_ord[cid] = cid;
                                        }

                                        /* Pack ALL buckets ONCE per chunk into contiguous 8-class SoA pools K in {4,3,2,1}. */
                                        int32_t b_goff[64][5], b_ngrp[64][5], b_toff[64][5];
                                        int32_t g_tot = 0, t_tot = 0;
                                        for (int32_t b = 0; b < B; b++) {
                                            int32_t clo = boff[b], chi = boff[b + 1];
                                            int32_t n_sl[5] = {0, 0, 0, 0, 0};
                                            for (int32_t c = clo; c < chi; c++) {
                                                int32_t L = crec[cls_ord[c]].cnt;
                                                n_sl[4] += L >> 2;
                                                int32_t rem = L & 3;
                                                if (rem) n_sl[rem]++;
                                            }
                                            for (int K = 4; K >= 1; K--) {
                                                int32_t ng = (n_sl[K] + 7) >> 3;
                                                b_goff[b][K] = g_tot;
                                                b_ngrp[b][K] = ng;
                                                b_toff[b][K] = t_tot;
                                                g_tot += ng;
                                                t_tot += ng * K * 8;
                                            }
                                            int32_t sl_cur[5] = {0, 0, 0, 0, 0};
                                            for (int32_t c = clo; c < chi; c++) {
                                                int32_t cid = cls_ord[c];
                                                double fd_c = 0.0, fdd_c = 0.0;
                                                memcpy(&fd_c, &crec[cid].ufd, 8);
                                                memcpy(&fdd_c, &crec[cid].ufdd, 8);
                                                double fdiv = fd_c * inv_df, fddiv = fdd_c * h_inv_df;
                                                int32_t cur = crec[cid].hd, rem = crec[cid].cnt;
                                                while (rem >= 4) {
                                                    int32_t s = sl_cur[4]++;
                                                    int32_t g = b_goff[b][4] + (s >> 3), lane = s & 7;
                                                    g_fdi[g * 8 + lane] = fdiv;
                                                    g_fddi[g * 8 + lane] = fddiv;
                                                    int32_t bt = b_toff[b][4] + (s >> 3) * 32 + lane;
                                                    for (int k = 0; k < 4; k++) {
                                                        g_fi[bt + k * 8] = fi_b[cur];
                                                        g_idx[bt + k * 8] = cur;
                                                        cur = next_ix[cur];
                                                    }
                                                    rem -= 4;
                                                }
                                                if (rem > 0) {
                                                    int K = rem;
                                                    int32_t s = sl_cur[K]++;
                                                    int32_t g = b_goff[b][K] + (s >> 3), lane = s & 7;
                                                    g_fdi[g * 8 + lane] = fdiv;
                                                    g_fddi[g * 8 + lane] = fddiv;
                                                    int32_t bt = b_toff[b][K] + (s >> 3) * (K * 8) + lane;
                                                    for (int k = 0; k < K; k++) {
                                                        g_fi[bt + k * 8] = fi_b[cur];
                                                        g_idx[bt + k * 8] = cur;
                                                        cur = next_ix[cur];
                                                    }
                                                }
                                            }
                                            for (int K = 4; K >= 1; K--) {
                                                int32_t tail = n_sl[K] & 7;
                                                if (tail > 0) {
                                                    int32_t glast = b_ngrp[b][K] - 1;
                                                    int32_t g = b_goff[b][K] + glast;
                                                    int32_t bt = b_toff[b][K] + glast * (K * 8);
                                                    for (int32_t lane = tail; lane < 8; lane++) {
                                                        g_fdi[g * 8 + lane] = g_fdi[g * 8];
                                                        g_fddi[g * 8 + lane] = g_fddi[g * 8];
                                                        for (int k = 0; k < K; k++) {
                                                            g_fi[bt + k * 8 + lane] = g_fi[bt + k * 8];
                                                            g_idx[bt + k * 8 + lane] = -1;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        memset(g_acc, 0, (size_t)t_tot * sizeof(float));

                                        for (int32_t g = 0; g < N; g++) {
                                            if (!blk_valid[g]) continue;
                                            int32_t s0 = s_start + g * G;
                                            double b_t[32];
                                            int32_t b_p[32];
                                            const float *b_base[32];
                                            for (int32_t j = 0; j < G; j++) {
                                                int32_t s = s0 + j;
                                                b_t[j] = sp->t_mid[s];
                                                b_p[j] = (int32_t)(all_k0_const ? p_const_i : ((int64_t)sp->pad_bins - sp->k0[s]));
                                                b_base[j] = sp->data + (size_t)s * seg_stride;
                                            }
                                            for (int32_t b = 0; b < B; b++) {
                                                if (boff[b] >= boff[b + 1]) continue;
                                                double fd_lo = b_fdmin[b], fd_hi = b_fdmax[b];
                                                double fdd_lo = b_fddmin[b], fdd_hi = b_fddmax[b];
                                                const float *b_sp[32];
                                                int32_t b_c[32];
                                                for (int32_t j = 0; j < G; j++) {
                                                    int32_t cj;
                                                    SEG_COL_CLASS(fd_lo, fd_hi, fdd_lo, fdd_hi, b_t[j], cj);
                                                    b_c[j] = cj;
                                                    b_sp[j] = (cj >= 0) ? (b_base[j] + (size_t)cj * col_stride) : b_base[j];
                                                }
                                                #define CALL_G2_CLS(K) if (b_ngrp[b][K] > 0) segcomb_m2_g2_cls##K##_f32( \
                                                    b_sp[0], b_sp[1], b_c[0], b_c[1], b_t[0], b_t[1], b_p[0], b_p[1], \
                                                    df_s, off_u, m2, all_b_nonneg, g_fdi + b_goff[b][K] * 8, g_fddi + b_goff[b][K] * 8, \
                                                    g_fi + b_toff[b][K], col_cr_f, col_sr_f, (uint32_t)col_stride, \
                                                    fd0_lk, inv_dfd, cmax_d, g_acc + b_toff[b][K], blk_B2f[g], blk_A2f[g], blk_C4f[g], \
                                                    0, b_ngrp[b][K], apply_cr_g)
                                                #define CALL_G3_CLS(K) if (b_ngrp[b][K] > 0) segcomb_m2_g3_cls##K##_f32( \
                                                    b_sp[0], b_sp[1], b_sp[2], b_c[0], b_c[1], b_c[2], b_t[0], b_t[1], b_t[2], \
                                                    b_p[0], b_p[1], b_p[2], df_s, off_u, m2, all_b_nonneg, \
                                                    g_fdi + b_goff[b][K] * 8, g_fddi + b_goff[b][K] * 8, g_fi + b_toff[b][K], \
                                                    col_cr_f, col_sr_f, (uint32_t)col_stride, fd0_lk, inv_dfd, cmax_d, \
                                                    g_acc + b_toff[b][K], blk_B2f[g], blk_A2f[g], blk_C4f[g], 0, b_ngrp[b][K], apply_cr_g)
                                                #define CALL_G4_CLS(K) if (b_ngrp[b][K] > 0) segcomb_m2_g4_cls##K##_f32( \
                                                    b_sp, b_c, b_t, b_p, df_s, off_u, m2, all_b_nonneg, \
                                                    g_fdi + b_goff[b][K] * 8, g_fddi + b_goff[b][K] * 8, g_fi + b_toff[b][K], \
                                                    col_cr_f, col_sr_f, (uint32_t)col_stride, fd0_lk, inv_dfd, cmax_d, \
                                                    g_acc + b_toff[b][K], blk_B2f[g], blk_A2f[g], blk_C4f[g], 0, b_ngrp[b][K], apply_cr_g)
                                                #define CALL_GN_CLS(K) if (b_ngrp[b][K] > 0) segcomb_m2_gN_cls##K##_f32( \
                                                    b_sp, b_c, b_t, b_p, G, blk_unif[g], blk_h[g], df_s, off_u, m2, all_b_nonneg, \
                                                    g_fdi + b_goff[b][K] * 8, g_fddi + b_goff[b][K] * 8, g_fi + b_toff[b][K], \
                                                    col_cr_f, col_sr_f, (uint32_t)col_stride, fd0_lk, inv_dfd, cmax_d, \
                                                    g_acc + b_toff[b][K], blk_B2f[g], blk_A2f[g], blk_C4f[g], 0, b_ngrp[b][K], apply_cr_g)
                                                if (G == 2) { CALL_G2_CLS(4); CALL_G2_CLS(3); CALL_G2_CLS(2); CALL_G2_CLS(1); }
                                                else if (G == 3) { CALL_G3_CLS(4); CALL_G3_CLS(3); CALL_G3_CLS(2); CALL_G3_CLS(1); }
                                                else if (G == 4) { CALL_G4_CLS(4); CALL_G4_CLS(3); CALL_G4_CLS(2); CALL_G4_CLS(1); }
                                                else { CALL_GN_CLS(4); CALL_GN_CLS(3); CALL_GN_CLS(2); CALL_GN_CLS(1); }
                                                #undef CALL_G2_CLS
                                                #undef CALL_G3_CLS
                                                #undef CALL_G4_CLS
                                                #undef CALL_GN_CLS
                                            }
                                        }
                                        float *stat_ch = stat + ch0;
                                        for (int32_t t = 0; t < t_tot; t++) {
                                            int32_t idx = g_idx[t];
                                            if (idx >= 0) stat_ch[idx] = g_acc[t];
                                        }
                                    } else {
                                        /* Non-grouped fallback (unique (fd, fdd) per template). */
                                        for (int64_t k = 0; k < cn; k++) {
                                            fi_b[k] = f_ch[k] * inv_df + off_u;
                                            fdi_b[k] = fd_ch[k] * inv_df;
                                            fddi_b[k] = fdd_ch[k] * h_inv_df;
                                        }
                                        memset(stat + ch0, 0, (size_t)cn * sizeof(float));
                                        float *stat_use = stat + ch0;
                                        for (int32_t g = 0; g < N; g++) {
                                            if (!blk_valid[g]) continue;
                                            int32_t s0 = s_start + g * G;
                                            double b_t[32];
                                            int32_t b_p[32];
                                            const float *b_sp[32];
                                            int32_t b_c[32];
                                            for (int32_t j = 0; j < G; j++) {
                                                int32_t s = s0 + j;
                                                b_t[j] = sp->t_mid[s];
                                                b_p[j] = (int32_t)(all_k0_const ? p_const_i : ((int64_t)sp->pad_bins - sp->k0[s]));
                                                int32_t cj;
                                                SEG_COL_CLASS(fd_mn, fd_mx, fdd_mn, fdd_mx, b_t[j], cj);
                                                b_c[j] = (cj >= 0) ? cj : -1;
                                                const float *base = sp->data + (size_t)s * seg_stride;
                                                b_sp[j] = (cj >= 0) ? (base + (size_t)cj * col_stride) : base;
                                            }
                                            if (G == 2) {
                                                segcomb_m2_g2_bkt_f32(
                                                    b_sp[0], b_sp[1], b_c[0], b_c[1], b_t[0], b_t[1], b_p[0], b_p[1],
                                                    df_s, off_u, m2, fi_b, fdi_b, fddi_b, col_cr_f, col_sr_f, (uint32_t)col_stride,
                                                    fd0_lk, inv_dfd, cmax_d, stat_use, blk_B2f[g], blk_A2f[g], blk_C4f[g], 0, cn, apply_cr_g);
                                            } else if (G == 3) {
                                                segcomb_m2_g3_bkt_f32(
                                                    b_sp[0], b_sp[1], b_sp[2], b_c[0], b_c[1], b_c[2], b_t[0], b_t[1], b_t[2],
                                                    b_p[0], b_p[1], b_p[2], df_s, off_u, m2, fi_b, fdi_b, fddi_b,
                                                    col_cr_f, col_sr_f, (uint32_t)col_stride, fd0_lk, inv_dfd, cmax_d,
                                                    stat_use, blk_B2f[g], blk_A2f[g], blk_C4f[g], 0, cn, apply_cr_g);
                                            } else {
                                                segcomb_m2_gN_reg_f32(
                                                    b_sp, b_c, b_t, b_p, G, blk_unif[g], blk_h[g], df_s, off_u, m2,
                                                    fi_b, fdi_b, fddi_b, col_cr_f, col_sr_f, (uint32_t)col_stride,
                                                    fd0_lk, inv_dfd, cmax_d, stat_use, blk_B2f[g], blk_A2f[g], blk_C4f[g], 0, cn, apply_cr_g);
                                            }
                                        }
                                    }
                                    #undef SEG_COL_CLASS
                                }
                            }
                        }
                    }
                    if (!g_oom) {
                        if (!use_col_stk) { free(col_cr_f); free(col_sr_f); }
                        if (!use_blk_stk) { free(blk_A); free(blk_B); free(blk_C); }
                        return VN_OK;
                    }
                }
                if (global_max_mode == 2 && need_cp_g && off_u32_ok && all_well_cond && all_i32_bin && (G == 2 || G == 3)) {
                    /* Direct zero-scratch fallback if bucket slab OOMs. */
                    const int64_t p_const_i = (int64_t)sp->pad_bins - k0_const;
                    const double fd0_lk = col_lk->fd0, inv_dfd = col_lk->inv_dfd, cmax_d = (double)(n_col - 1);
                    #pragma omp parallel if (allow_omp && max_threads > 1 && tpl->n >= 512) num_threads(max_threads)
                    {
                        vn_prec_thread_init();
                        int tid = 0, nt_act = 1;
#ifdef _OPENMP
                        tid = omp_get_thread_num();
                        nt_act = omp_get_num_threads();
#endif
                        int64_t i_lo = ((tpl->n * (int64_t)tid) / nt_act) & ~15ll;
                        int64_t i_hi = (tid + 1 == nt_act) ? tpl->n : (((tpl->n * (int64_t)(tid + 1)) / nt_act) & ~15ll);
                        if (i_lo < i_hi) {
                            memset(stat + i_lo, 0, (size_t)(i_hi - i_lo) * sizeof(float));
                            for (int32_t g = 0; g < N; g++) {
                                double Ag = blk_A[g], Bg = blk_B[g], Cg = blk_C[g];
                                double Dg = Ag * Bg - Cg * Cg;
                                if (Dg <= 1.0e-12 * (Ag * Bg + 1.0e-300)) continue;
                                double invD2 = 2.0 / Dg;
                                float B2f = (float)(Bg * invD2), A2f = (float)(Ag * invD2), C4f = (float)(-2.0 * Cg * invD2);
                                int32_t s0 = s_start + g * G;
                                const float *sp0 = sp->data + (size_t)s0 * seg_stride;
                                const float *sp1 = sp0 + seg_stride;
                                int32_t p0_i = (int32_t)(all_k0_const ? p_const_i : ((int64_t)sp->pad_bins - sp->k0[s0]));
                                int32_t p1_i = (int32_t)(all_k0_const ? p_const_i : ((int64_t)sp->pad_bins - sp->k0[s0 + 1]));
                                if (G == 2) {
                                    segcomb_mode2_g2_m2_cp_f32(
                                        sp0, sp1, sp->t_mid[s0], sp->t_mid[s0 + 1], p0_i, p1_i,
                                        inv_df, u_const, m2, f_src, fd_src, fdd_src,
                                        col_cr_f, col_sr_f, (uint32_t)col_stride, fd0_lk, inv_dfd, cmax_d,
                                        stat, B2f, A2f, C4f, i_lo, i_hi, apply_cr_g);
                                } else {
                                    const float *sp2 = sp1 + seg_stride;
                                    int32_t p2_i = (int32_t)(all_k0_const ? p_const_i : ((int64_t)sp->pad_bins - sp->k0[s0 + 2]));
                                    segcomb_mode2_g3_m2_cp_f32(
                                        sp0, sp1, sp2, sp->t_mid[s0], sp->t_mid[s0 + 1], sp->t_mid[s0 + 2],
                                        p0_i, p1_i, p2_i, inv_df, u_const, m2, f_src, fd_src, fdd_src,
                                        col_cr_f, col_sr_f, (uint32_t)col_stride, fd0_lk, inv_dfd, cmax_d,
                                        stat, B2f, A2f, C4f, i_lo, i_hi, apply_cr_g);
                                }
                            }
                        }
                    }
                    if (!use_col_stk) { free(col_cr_f); free(col_sr_f); }
                    if (!use_blk_stk) { free(blk_A); free(blk_B); free(blk_C); }
                    return VN_OK;
                }
                if (G == 2 || G == 3) {
                int bo_tls = 0;
                unsigned char *bo_slab = seg_tls_acquire(&g_seg_tls_gsort, sz_acc + sz_co, (4u << 20), &bo_tls);
                if (bo_slab) {
                    double *acc_all = (double *)bo_slab;
                    size_t *co_all = need_col_off ? (size_t *)(bo_slab + sz_acc) : NULL;
                    memset(acc_all, 0, (size_t)tpl->n * sizeof(double));
                    if (co_all) {
                        for (int64_t i = 0; i < tpl->n; i++) {
                            co_all[i] = (size_t)vn_col_lookup_find(col_lk, fd_src[i], 0.0) * col_stride;
                        }
                    }
                    const double p_const = (double)((int64_t)sp->pad_bins - k0_const);
                    #pragma omp parallel if (allow_omp && max_threads > 1 && tpl->n >= 512) num_threads(max_threads)
                    {
                        vn_prec_thread_init();
                        int tid = 0, nt_act = 1;
#ifdef _OPENMP
                        tid = omp_get_thread_num();
                        nt_act = omp_get_num_threads();
#endif
                        int64_t i_lo = ((tpl->n * (int64_t)tid) / nt_act) & ~7ll;
                        int64_t i_hi = (tid + 1 == nt_act) ? tpl->n : (((tpl->n * (int64_t)(tid + 1)) / nt_act) & ~7ll);
                        if (i_lo < i_hi) {
                            for (int32_t g = 0; g < N; g++) {
                                double Ag = blk_A[g], Bg = blk_B[g], Cg = blk_C[g];
                                double Dg = Ag * Bg - Cg * Cg;
                                if (Dg <= 1.0e-12 * (Ag * Bg + 1.0e-300)) continue;
                                double invD2 = 2.0 / Dg;
                                int32_t s0 = s_start + g * G;
                                const float *sp0 = sp->data + (size_t)s0 * seg_stride;
                                const float *sp1 = sp0 + seg_stride;
                                double p0 = all_k0_const ? p_const : (double)((int64_t)sp->pad_bins - sp->k0[s0]);
                                double p1 = all_k0_const ? p_const : (double)((int64_t)sp->pad_bins - sp->k0[s0 + 1]);
                                if (G == 2) {
                                    segcomb_mode2_g2_stream(
                                        sp0, sp1, sp->t_mid[s0], sp->t_mid[s0 + 1], p0, p1, inv_df, u_const, m2,
                                        f_src, fd_src, fdd_src, co_all, col_cr_f, col_sr_f, col_stride, off_u32_ok,
                                        col_lk->fd0, col_lk->inv_dfd, (double)(n_col - 1),
                                        acc_all, Bg * invD2, Ag * invD2, -2.0 * Cg * invD2,
                                        i_lo, i_hi, global_max_mode, need_cp_g, apply_cr_g);
                                } else {
                                    const float *sp2 = sp1 + seg_stride;
                                    double p2 = all_k0_const ? p_const : (double)((int64_t)sp->pad_bins - sp->k0[s0 + 2]);
                                    segcomb_mode2_g3_stream(
                                        sp0, sp1, sp2, sp->t_mid[s0], sp->t_mid[s0 + 1], sp->t_mid[s0 + 2],
                                        p0, p1, p2, inv_df, u_const, m2,
                                        f_src, fd_src, fdd_src, co_all, col_cr_f, col_sr_f, col_stride, off_u32_ok,
                                        col_lk->fd0, col_lk->inv_dfd, (double)(n_col - 1),
                                        acc_all, Bg * invD2, Ag * invD2, -2.0 * Cg * invD2,
                                        i_lo, i_hi, global_max_mode, need_cp_g, apply_cr_g);
                                }
                            }
                            for (int64_t i = i_lo; i < i_hi; i++) stat[i] = (float)acc_all[i];
                        }
                    }
                    if (!bo_tls) free(bo_slab);
                    if (!use_col_stk) { free(col_cr_f); free(col_sr_f); }
                    if (!use_blk_stk) { free(blk_A); free(blk_B); free(blk_C); }
                    return VN_OK;
                }
                }
            }
        }
    }

    /* FFT-grid multi-frequency same-class factored linear-phase path for G >= 4 (G > 32 or n_col == 1):
     * disjoint from the G <= 32 multi-column lattice path above. */
    if (global_max_mode >= 1 && G >= 4 && n_det == 1 && all_u_const && !f_bin_override &&
        tpl->n >= 64 && tpl->n <= 0x7FFFFFFFLL) {
        vn_status fg_st = VN_OK;
        if (eval_list_rec_fg_cls_avx2(sp, col_lk, col_cr, col_sr, col_cr_f, col_sr_f, s_start, N, G, m2, inv_df,
                                      blk_unif, blk_h, blk_A, blk_B, blk_C,
                                      global_max_mode, all_col_same, any_col_phase,
                                      u_const, all_k0_const, k0_const,
                                      tpl, stat, allow_omp, max_threads, &fg_st)) {
            if (!use_col_stk) { free(col_cr_f); free(col_sr_f); }
            if (!use_blk_stk) { free(blk_A); free(blk_B); free(blk_C); }
            return fg_st;
        }
    }

    /* Global O(n + R) bin-sorting when n_chunks > 1 in Mode 0:
     * partitions templates into disjoint frequency sub-bands per chunk so spectra are read only once across
     * chunks (zero L3/DRAM re-reads) and maximizes 1-bin (o0==o7) and 2-bin (o0==o3 && o4==o7) broadcast hits. */
    unsigned char *gsort_slab = NULL;
    int gsort_tls = 0;
    double *g_f = NULL;
    uint32_t *g_off = NULL;
    int32_t *g_perm = NULL;
    int global_sorted = 0;
    int64_t g_full8_tot = 0;
    if (n_chunks > 1 && global_max_mode == 0 && !f_bin_override && all_u_const && row_len_k0 > 0 && off_fits_u32 &&
        n_det >= 1 && M_tot >= 16 && tpl->n <= 0x7FFFFFFFLL && row_len <= 0x3FFFFFFFLL) {
        int32_t ci0 = (n_col > 1) ? vn_col_lookup_find(col_lk, 0.0, 0.0) : 0;
        size_t col_off0 = (size_t)ci0 * col_stride;
        size_t sz_f = VN_ROUND_UP((size_t)tpl->n * sizeof(double), 64u);
        size_t sz_u = VN_ROUND_UP((size_t)tpl->n * sizeof(uint32_t), 64u);
        gsort_slab = seg_tls_acquire(&g_seg_tls_gsort, sz_f + 3u * sz_u, (1u << 20), &gsort_tls);
        uint32_t *tmp_off = gsort_slab ? (uint32_t *)(gsort_slab + sz_f + 2u * sz_u) : NULL;
        if (tmp_off) {
            const double *f_src = tpl->lam[0];
            const __m256d vinv_df_g = _mm256_set1_pd(inv_df);
            const __m256d vu_g = _mm256_set1_pd(u_const);
            const __m256d vhalf_g = _mm256_set1_pd(0.5);
            const __m256d vpmk_g = _mm256_set1_pd((double)((int64_t)sp->pad_bins - k0_max));
            const __m256d vzero_g = _mm256_setzero_pd();
            const __m256d vrow_g = _mm256_set1_pd((double)row_len_k0);
            int any_oob_g = 0, already_sorted_g = 1;
            int64_t bmin_g = row_len, bmax_g = -1;
            uint32_t prev_off_g = 0;
            int64_t i = 0;
            for (; i + 4 <= tpl->n; i += 4) {
                /* Match C17 scalar floor((f * inv_df - u_const) + 0.5) without FMA contraction on half-integer bins. */
                __m256d vb = _mm256_add_pd(_mm256_floor_pd(_mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(_mm256_loadu_pd(f_src + i), vinv_df_g), vu_g), vhalf_g)), vpmk_g);
                int oob_m = _mm256_movemask_pd(_mm256_or_pd(_mm256_cmp_pd(vb, vzero_g, _CMP_LT_OQ),
                                                            _mm256_cmp_pd(vb, vrow_g, _CMP_GE_OQ)));
                if (__builtin_expect(oob_m != 0, 0)) { any_oob_g = 1; break; }
                int32_t b4[4];
                _mm_storeu_si128((__m128i *)b4, _mm256_cvttpd_epi32(vb));
                for (int j = 0; j < 4; j++) {
                    int64_t b = (int64_t)b4[j];
                    uint32_t cur_off = (uint32_t)(col_off0 + (size_t)b * 4u);
                    tmp_off[i + j] = cur_off;
                    if ((i + j) > 0 && cur_off < prev_off_g) already_sorted_g = 0;
                    prev_off_g = cur_off;
                    if (b < bmin_g) bmin_g = b;
                    if (b > bmax_g) bmax_g = b;
                }
            }
            if (!any_oob_g) {
                for (; i < tpl->n; i++) {
                    int64_t b = (int64_t)floor(f_src[i] * inv_df - u_const + 0.5) - k0_max + (int64_t)sp->pad_bins;
                    if (b >= 0 && b < row_len_k0) {
                        uint32_t cur_off = (uint32_t)(col_off0 + (size_t)b * 4u);
                        tmp_off[i] = cur_off;
                        if (i > 0 && cur_off < prev_off_g) already_sorted_g = 0;
                        prev_off_g = cur_off;
                        if (b < bmin_g) bmin_g = b;
                        if (b > bmax_g) bmax_g = b;
                    } else {
                        any_oob_g = 1;
                        break;
                    }
                }
            }
            int64_t R_g = bmax_g - bmin_g + 1;
            if (!any_oob_g && !already_sorted_g && R_g > 1 && R_g <= 65536) {
                int32_t *bcnt = (int32_t *)calloc((size_t)R_g, sizeof(int32_t));
                g_f = (double *)(gsort_slab);
                g_off = (uint32_t *)(gsort_slab + sz_f);
                g_perm = (int32_t *)(gsort_slab + sz_f + sz_u);
                if (bcnt) {
                    uint32_t base_off = (uint32_t)(col_off0 + (size_t)bmin_g * 4u);
                    for (int64_t k = 0; k < tpl->n; k++) bcnt[(tmp_off[k] - base_off) >> 2]++;
                    int32_t full8 = 0;
                    if (R_g * 3 <= tpl->n) {
                        for (int64_t r = 0; r < R_g; r++) full8 += (bcnt[r] & ~7);
                    }
                    if (full8 >= 64 && (int64_t)full8 * 2 >= tpl->n) {
                        /* 2-pass bin-aligned packing: place all full 8-template same-bin vectors in [0, full8)
                         * (branch-free vbroadcastss!) and bin-sorted leftovers in [full8, n). */
                        int32_t *end_f = (int32_t *)malloc((size_t)R_g * sizeof(int32_t));
                        int32_t *pos_r = (int32_t *)malloc((size_t)R_g * sizeof(int32_t));
                        if (end_f && pos_r) {
                            int32_t acc_f = 0, acc_r = full8;
                            for (int64_t r = 0; r < R_g; r++) {
                                int32_t c = bcnt[r];
                                int32_t cf = c & ~7;
                                bcnt[r] = acc_f;
                                acc_f += cf;
                                end_f[r] = acc_f;
                                pos_r[r] = acc_r;
                                acc_r += (c & 7);
                            }
                            for (int64_t k = 0; k < tpl->n; k++) {
                                int64_t r = (tmp_off[k] - base_off) >> 2;
                                int32_t pos = (bcnt[r] < end_f[r]) ? bcnt[r]++ : pos_r[r]++;
                                g_f[pos] = f_src[k];
                                g_off[pos] = tmp_off[k];
                                g_perm[pos] = (int32_t)k;
                            }
                            g_full8_tot = full8;
                            global_sorted = 1;
                        }
                        free(end_f);
                        free(pos_r);
                    }
                    if (!global_sorted) {
                        int32_t acc = 0;
                        for (int64_t r = 0; r < R_g; r++) { int32_t c = bcnt[r]; bcnt[r] = acc; acc += c; }
                        for (int64_t k = 0; k < tpl->n; k++) {
                            int32_t pos = bcnt[(tmp_off[k] - base_off) >> 2]++;
                            g_f[pos] = f_src[k];
                            g_off[pos] = tmp_off[k];
                            g_perm[pos] = (int32_t)k;
                        }
                        global_sorted = 1;
                    }
                } else {
                    g_f = NULL; g_off = NULL; g_perm = NULL;
                }
                free(bcnt);
            }
        }
    }

    int oom_flag = 0;

    #pragma omp parallel if(allow_omp && max_threads > 1 && n_chunks > 1) num_threads(max_threads)
    {
        vn_prec_thread_init();
        const __m256d vm2h = _mm256_set1_pd(0.5 * m2);
        const __m256d vinv_df = _mm256_set1_pd(inv_df);
        const __m256d vpad = _mm256_set1_pd((double)sp->pad_bins);
        const __m256d vzero_d = _mm256_setzero_pd();
        const __m256d vrow_d = _mm256_set1_pd((double)row_len);
        const __m256d vfd0_lk = _mm256_set1_pd(col_lk->fd0);
        const __m256d vinv_dfd = _mm256_set1_pd(col_lk->inv_dfd);
        const __m256d vhalf = _mm256_set1_pd(0.5);
        const __m256d vcmax = _mm256_set1_pd((double)(n_col - 1));
        size_t sz_hot = VN_ROUND_UP((size_t)max_vecs * sizeof(seg_v8_hot), 64u);
        size_t sz_hi  = need_hi_bufs ? VN_ROUND_UP((size_t)max_vecs * sizeof(seg_v8_hi), 64u) : 0u;
        size_t sz_d   = VN_ROUND_UP((size_t)chunk_sz * sizeof(double), 64u);
        size_t sz_u4  = VN_ROUND_UP((size_t)chunk_sz * sizeof(uint32_t), 64u);
        size_t sz_sz  = VN_ROUND_UP((size_t)chunk_sz * sizeof(size_t), 64u);
        size_t blk_need = sz_hot + sz_hi + (5u + (f_bin_override ? 1u : 0u) + (need_hi_bufs ? 5u : 0u) +
                          (need_multi_strip ? 4u : 0u)) * sz_d + 2u * sz_u4 + sz_sz;
        int blk_tls = 0;
        unsigned char *blk_slab = seg_tls_acquire(&g_seg_tls_blk, blk_need, (1u << 20), &blk_tls);
        seg_v8_hot *hot = NULL; seg_v8_hi *hi = NULL;
        double *f_c = NULL, *fb_c = NULL, *fd_c = NULL, *fdd_c = NULL;
        double *fi_c = NULL, *fdi_c = NULL, *fddi_c = NULL;
        double *acc_S = NULL, *acc_far = NULL, *acc_fai = NULL, *acc_fbr = NULL, *acc_fbi = NULL;
        double *sub_A = NULL, *sub_B = NULL, *sub_C = NULL;
        uint32_t *off0_u32 = NULL; int32_t *perm_c = NULL; size_t *col_off_c = NULL;
        if (blk_slab) {
            size_t off = 0;
            hot = (seg_v8_hot *)(blk_slab + off); off += sz_hot;
            if (need_hi_bufs) { hi = (seg_v8_hi *)(blk_slab + off); off += sz_hi; }
            f_c = (double *)(blk_slab + off); off += sz_d;
            if (f_bin_override) { fb_c = (double *)(blk_slab + off); off += sz_d; } else fb_c = f_c;
            if (need_hi_bufs) {
                fd_c = (double *)(blk_slab + off); off += sz_d;
                fdd_c = (double *)(blk_slab + off); off += sz_d;
                fi_c = (double *)(blk_slab + off); off += sz_d;
                fdi_c = (double *)(blk_slab + off); off += sz_d;
                fddi_c = (double *)(blk_slab + off); off += sz_d;
            }
            acc_S = (double *)(blk_slab + off); off += sz_d;
            if (need_multi_strip) {
                acc_far = (double *)(blk_slab + off); off += sz_d;
                acc_fai = (double *)(blk_slab + off); off += sz_d;
                acc_fbr = (double *)(blk_slab + off); off += sz_d;
                acc_fbi = (double *)(blk_slab + off); off += sz_d;
            }
            sub_A = (double *)(blk_slab + off); off += sz_d;
            sub_B = (double *)(blk_slab + off); off += sz_d;
            sub_C = (double *)(blk_slab + off); off += sz_d;
            off0_u32 = (uint32_t *)(blk_slab + off); off += sz_u4;
            perm_c = (int32_t *)(blk_slab + off); off += sz_u4;
            col_off_c = (size_t *)(blk_slab + off);
        }

        if (!blk_slab) {
            #pragma omp atomic write
            oom_flag = 1;
        } else {
            #pragma omp for schedule(static)
            for (int64_t ch = 0; ch < n_chunks; ch++) {
                int64_t t0 = ch * chunk_sz;
                int64_t tn = tpl->n - t0;
                if (tn > chunk_sz) tn = chunk_sz;
                int64_t n_vec = (tn + 7) / 8;
                int64_t tn_pad = n_vec * 8;

                const int max_mode = global_max_mode;
                memcpy(f_c, (global_sorted ? g_f : tpl->lam[0]) + t0, (size_t)tn * sizeof(double));
                if (f_bin_override) memcpy(fb_c, f_bin_override + t0, (size_t)tn * sizeof(double));
                memset(acc_S, 0, (size_t)tn_pad * sizeof(double));
                for (int64_t i = tn; i < tn_pad; i++) {
                    f_c[i] = f_c[tn - 1];
                    if (f_bin_override) fb_c[i] = fb_c[tn - 1];
                }
                if (max_mode >= 1) {
                    memcpy(fd_c, tpl->lam[1] + t0, (size_t)tn * sizeof(double));
                    memcpy(fdd_c, tpl->lam[2] + t0, (size_t)tn * sizeof(double));
                    for (int64_t i = tn; i < tn_pad; i++) {
                        fd_c[i] = fd_c[tn - 1];
                        fdd_c[i] = fdd_c[tn - 1];
                    }
                }

                /* Precompute constant bin offsets for Mode 0 (fd == 0 && fdd == 0) and column offsets for Mode <= 1. */
                int fast_const_off = 0;
                int chunk_sorted = 0;
                int off_is_sorted = 0;
                int64_t n_vec_1bin = 0;
                if (global_sorted) {
                    memcpy(off0_u32, g_off + t0, (size_t)tn * sizeof(uint32_t));
                    for (int64_t i = tn; i < tn_pad; i++) off0_u32[i] = off0_u32[tn - 1];
                    fast_const_off = 1;
                    off_is_sorted = 1;
                    if (g_full8_tot > t0) {
                        int64_t f_in = g_full8_tot - t0;
                        if (f_in > tn) f_in = tn;
                        n_vec_1bin = f_in / 8;
                    }
                } else if (max_mode == 0 && all_u_const && row_len_k0 > 0 && off_fits_u32 && n_det >= 1) {
                    int32_t ci0 = (n_col > 1) ? vn_col_lookup_find(col_lk, 0.0, 0.0) : 0;
                    size_t col_off0 = (size_t)ci0 * col_stride;
                    int any_oob0 = 0;
                    int already_sorted = 1;
                    int64_t bmin = row_len, bmax = -1;
                    uint32_t prev_off = 0;
                    int64_t i = 0;
                    if (row_len <= 0x3FFFFFFFLL) {
                        const __m256d vu_c = _mm256_set1_pd(u_const);
                        const __m256d vhalf_c = _mm256_set1_pd(0.5);
                        const __m256d vpmk = _mm256_set1_pd((double)((int64_t)sp->pad_bins - k0_max));
                        const __m256d vrow_k0 = _mm256_set1_pd((double)row_len_k0);
                        for (; i + 4 <= tn; i += 4) {
                            /* Match C17 scalar floor((f * inv_df - u_const) + 0.5) without FMA contraction on half-integer bins. */
                            __m256d vb = _mm256_add_pd(_mm256_floor_pd(_mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(_mm256_load_pd(fb_c + i), vinv_df), vu_c), vhalf_c)), vpmk);
                            int oob_m = _mm256_movemask_pd(_mm256_or_pd(_mm256_cmp_pd(vb, vzero_d, _CMP_LT_OQ),
                                                                        _mm256_cmp_pd(vb, vrow_k0, _CMP_GE_OQ)));
                            if (__builtin_expect(oob_m != 0, 0)) { any_oob0 = 1; break; }
                            int32_t b4[4];
                            _mm_storeu_si128((__m128i *)b4, _mm256_cvttpd_epi32(vb));
                            for (int j = 0; j < 4; j++) {
                                int64_t b = (int64_t)b4[j];
                                uint32_t cur_off = (uint32_t)(col_off0 + (size_t)b * 4u);
                                off0_u32[i + j] = cur_off;
                                if ((i + j) > 0 && cur_off < prev_off) already_sorted = 0;
                                prev_off = cur_off;
                                if (b < bmin) bmin = b;
                                if (b > bmax) bmax = b;
                            }
                        }
                    }
                    if (!any_oob0) {
                        for (; i < tn; i++) {
                            int64_t b = (int64_t)floor(fb_c[i] * inv_df - u_const + 0.5) - k0_max + (int64_t)sp->pad_bins;
                            if (b >= 0 && b < row_len_k0) {
                                uint32_t cur_off = (uint32_t)(col_off0 + (size_t)b * 4u);
                                off0_u32[i] = cur_off;
                                if (i > 0 && cur_off < prev_off) already_sorted = 0;
                                prev_off = cur_off;
                                if (b < bmin) bmin = b;
                                if (b > bmax) bmax = b;
                            } else {
                                any_oob0 = 1;
                                break;
                            }
                        }
                    }
                    if (!any_oob0) {
                        fast_const_off = 1;
                        /* O(tn + R) counting sort by bin index so all 8-template loads stream sequentially
                         * through L1D/L2/DRAM cache lines (exact: lanes are independent, 100% bit-identical). */
                        int64_t R = bmax - bmin + 1;
                        int64_t R_cap = (M_tot * tn >= 32768) ? 65536 : 8192;
                        if (already_sorted && R * 3 <= tn && tn >= 64 && M_tot >= 128) {
                            /* Already-sorted dense chunk (e.g. xfft off-grid or sorted follow-up):
                             * O(tn) linear run scan packs all full 8-template same-bin vectors into [0, full8)
                             * so Pass 1 executes branch-free vbroadcastss without any histogram allocation. */
                            int32_t full8 = 0;
                            for (int64_t i = 0; i < tn; ) {
                                uint32_t v = off0_u32[i];
                                int64_t j = i + 1;
                                while (j < tn && off0_u32[j] == v) j++;
                                full8 += (int32_t)((j - i) & ~7LL);
                                i = j;
                            }
                            if (full8 >= 64 && (int64_t)full8 * 2 >= tn) {
                                size_t sz_ft = VN_ROUND_UP((size_t)tn * sizeof(double), 64u);
                                size_t sz_ot = VN_ROUND_UP((size_t)tn * sizeof(uint32_t), 64u);
                                int cs_tls = 0;
                                unsigned char *cs_buf = seg_tls_acquire(&g_seg_tls_gsort, sz_ft + sz_ot, 1u << 20, &cs_tls);
                                if (cs_buf) {
                                    double *f_tmp = (double *)cs_buf;
                                    uint32_t *o_tmp = (uint32_t *)(cs_buf + sz_ft);
                                    int32_t pf = 0, pr = full8;
                                    for (int64_t i = 0; i < tn; ) {
                                        uint32_t v = off0_u32[i];
                                        int64_t j = i + 1;
                                        while (j < tn && off0_u32[j] == v) j++;
                                        int64_t nf = (j - i) & ~7LL;
                                        for (int64_t q = 0; q < nf; q++) {
                                            f_tmp[pf] = f_c[i + q];
                                            o_tmp[pf] = v;
                                            perm_c[pf] = (int32_t)(i + q);
                                            pf++;
                                        }
                                        for (int64_t q = nf; q < j - i; q++) {
                                            f_tmp[pr] = f_c[i + q];
                                            o_tmp[pr] = v;
                                            perm_c[pr] = (int32_t)(i + q);
                                            pr++;
                                        }
                                        i = j;
                                    }
                                    memcpy(f_c, f_tmp, (size_t)tn * sizeof(double));
                                    memcpy(off0_u32, o_tmp, (size_t)tn * sizeof(uint32_t));
                                    n_vec_1bin = full8 / 8;
                                    chunk_sorted = 1;
                                    if (!cs_tls) free(cs_buf);
                                }
                            }
                        } else if (!already_sorted && tn >= 32 && M_tot >= 16 && R > 1 && R <= R_cap) {
                            size_t sz_r  = VN_ROUND_UP((size_t)R * sizeof(int32_t), 64u);
                            size_t sz_ft = VN_ROUND_UP((size_t)tn * sizeof(double), 64u);
                            size_t sz_ot = VN_ROUND_UP((size_t)tn * sizeof(uint32_t), 64u);
                            int cs_tls = 0;
                            unsigned char *cs_buf = seg_tls_acquire(&g_seg_tls_gsort, 3u * sz_r + sz_ft + sz_ot, 1u << 20, &cs_tls);
                            if (cs_buf) {
                                int32_t *bcnt  = (int32_t *)cs_buf;
                                int32_t *end_f = (int32_t *)(cs_buf + sz_r);
                                int32_t *pos_r = (int32_t *)(cs_buf + 2u * sz_r);
                                double *f_tmp  = (double *)(cs_buf + 3u * sz_r);
                                uint32_t *o_tmp = (uint32_t *)(cs_buf + 3u * sz_r + sz_ft);
                                memset(bcnt, 0, (size_t)R * sizeof(int32_t));
                                uint32_t base_off = (uint32_t)(col_off0 + (size_t)bmin * 4u);
                                for (int64_t i = 0; i < tn; i++) bcnt[(off0_u32[i] - base_off) >> 2]++;
                                int32_t full8 = 0;
                                if (R * 3 <= tn) {
                                    for (int64_t r = 0; r < R; r++) full8 += (bcnt[r] & ~7);
                                }
                                if (full8 >= 64 && (int64_t)full8 * 2 >= tn) {
                                    int32_t acc_f = 0, acc_r = full8;
                                    for (int64_t r = 0; r < R; r++) {
                                        int32_t c = bcnt[r];
                                        int32_t cf = c & ~7;
                                        bcnt[r] = acc_f;
                                        acc_f += cf;
                                        end_f[r] = acc_f;
                                        pos_r[r] = acc_r;
                                        acc_r += (c & 7);
                                    }
                                    for (int64_t i = 0; i < tn; i++) {
                                        int64_t r = (off0_u32[i] - base_off) >> 2;
                                        int32_t pos = (bcnt[r] < end_f[r]) ? bcnt[r]++ : pos_r[r]++;
                                        f_tmp[pos] = f_c[i];
                                        o_tmp[pos] = off0_u32[i];
                                        perm_c[pos] = (int32_t)i;
                                    }
                                    memcpy(f_c, f_tmp, (size_t)tn * sizeof(double));
                                    memcpy(off0_u32, o_tmp, (size_t)tn * sizeof(uint32_t));
                                    n_vec_1bin = full8 / 8;
                                    chunk_sorted = 1;
                                }
                                if (!chunk_sorted) {
                                    int32_t acc = 0;
                                    for (int64_t r = 0; r < R; r++) { int32_t c = bcnt[r]; bcnt[r] = acc; acc += c; }
                                    for (int64_t i = 0; i < tn; i++) {
                                        int32_t pos = bcnt[(off0_u32[i] - base_off) >> 2]++;
                                        f_tmp[pos] = f_c[i];
                                        o_tmp[pos] = off0_u32[i];
                                        perm_c[pos] = (int32_t)i;
                                    }
                                    memcpy(f_c, f_tmp, (size_t)tn * sizeof(double));
                                    memcpy(off0_u32, o_tmp, (size_t)tn * sizeof(uint32_t));
                                    chunk_sorted = 1;
                                }
                                if (!cs_tls) free(cs_buf);
                            }
                        }
                        off_is_sorted = (already_sorted || chunk_sorted);
                        for (int64_t i = tn; i < tn_pad; i++) {
                            f_c[i] = f_c[tn - 1];
                            off0_u32[i] = off0_u32[tn - 1];
                        }
                    }
                }
                double fi_mn = 0.0, fi_mx = 0.0, fd_mn = 0.0, fd_mx = 0.0, fdd_mn = 0.0, fdd_mx = 0.0;
                if (max_mode >= 1) {
                    const double off_u = 0.5 - u_const;
                    for (int64_t i = 0; i < tn_pad; i++) {
                        fi_c[i] = fb_c[i] * inv_df + off_u;
                        fdi_c[i] = fd_c[i] * inv_df;
                        if (max_mode == 2) fddi_c[i] = 0.5 * fdd_c[i] * inv_df;
                    }
                    /* Hoist chunk bounding box ONCE per chunk (instead of N times inside the g loop). */
                    fi_mn = fi_mx = fi_c[0];
                    fd_mn = fd_mx = fdi_c[0];
                    fdd_mn = fdd_mx = (max_mode == 2) ? fddi_c[0] : 0.0;
                    for (int64_t i = 1; i < tn; i++) {
                        if (fi_c[i] < fi_mn) fi_mn = fi_c[i];
                        if (fi_c[i] > fi_mx) fi_mx = fi_c[i];
                        if (fdi_c[i] < fd_mn) fd_mn = fdi_c[i];
                        if (fdi_c[i] > fd_mx) fd_mx = fdi_c[i];
                        if (max_mode == 2) {
                            if (fddi_c[i] < fdd_mn) fdd_mn = fddi_c[i];
                            if (fddi_c[i] > fdd_mx) fdd_mx = fddi_c[i];
                        }
                    }
                }
                const int need_col_phase = (max_mode == 2 && n_col > 1 && !all_col_same);
                const int apply_col_rot = (need_col_phase && any_col_phase);
                if (!need_col_phase) {
                    if (n_col > 1 && !all_col_same) {
                        if (max_mode >= 1) {
                            for (int64_t i = 0; i < tn_pad; i++) {
                                int32_t ci = vn_col_lookup_find(col_lk, fd_c[i], 0.0);
                                col_off_c[i] = (size_t)ci * col_stride;
                            }
                        } else {
                            size_t c0 = (size_t)vn_col_lookup_find(col_lk, 0.0, 0.0) * col_stride;
                            for (int64_t i = 0; i < tn_pad; i++) col_off_c[i] = c0;
                        }
                    } else {
                        memset(col_off_c, 0, (size_t)tn_pad * sizeof(size_t));
                    }
                }

                const int32_t K_SEG = (max_mode == 2) ? 16 : ((max_mode == 1) ? 32 : 64);
                const int32_t min_rec_len = (max_mode == 0) ? 2 : ((max_mode == 1) ? 3 : 4);
                const int unif_col_lk = (need_col_phase && col_lk->uniform_1d && col_lk->col_fd != NULL);
                const __m256d vpad_mk0 = _mm256_set1_pd((double)((int64_t)sp->pad_bins - k0_const));

                /* Cache invariant recurrence step phasors across blocks sharing the same h. */
                int step_cached = 0;
                double h_cached = 0.0;

                for (int32_t g = 0; g < N; g++) {
                    int32_t s0 = s_start + g * G;
                    int32_t s1 = s0 + G;
                    double Ag = blk_A[g], Bg = blk_B[g], Cg = blk_C[g];
                    double Dg = Ag * Bg - Cg * Cg;
                    if (Dg <= 1.0e-12 * (Ag * Bg + 1.0e-300)) continue;

                    const int single_strip = (G <= K_SEG);
                    if (!single_strip) {
                        memset(acc_far, 0, (size_t)tn_pad * sizeof(double));
                        memset(acc_fai, 0, (size_t)tn_pad * sizeof(double));
                        memset(acc_fbr, 0, (size_t)tn_pad * sizeof(double));
                        memset(acc_fbi, 0, (size_t)tn_pad * sizeof(double));
                    }
                    int any_oob_blk = 0;
                    int oob_inited = 0;
                    int blk_2f_fused = 0;
                    const double t_s0 = sp->t_mid[s0];
                    const double invD2 = 2.0 / Dg;
                    const __m256d vB2 = _mm256_set1_pd(Bg * invD2);
                    const __m256d vA2 = _mm256_set1_pd(Ag * invD2);
                    const __m256d vC4 = _mm256_set1_pd(-2.0 * Cg * invD2);
                    /* Relative phase to block start t_s0: exact invariant of 2F across all strips in block g. */
                    const int rel_phase = blk_unif[g] && (G >= min_rec_len);
                    /* Per-block active check + O(G) bounding-box in-bounds check (works on gapped data too!). */
                    int blk_all_active = all_active;
                    if (!blk_all_active) {
                        blk_all_active = 1;
                        for (int32_t s = s0; s < s1; s++) {
                            if (!sp->seg_active[s]) { blk_all_active = 0; break; }
                        }
                    }
                    int m1_blk_inbounds = 0;
                    int m2_blk_inbounds = 0;
                    if (max_mode >= 1 && n_det == 1 && blk_all_active && all_u_const &&
                        (!need_col_phase || unif_col_lk)) {
                        double hi_lim = (double)(row_len - 1);
                        int ok_b = 1;
                        for (int32_t s = s0; s < s1; s++) {
                            double ts = sp->t_mid[s];
                            double pmk = all_k0_const ? (double)((int64_t)sp->pad_bins - k0_const)
                                                      : (double)((int64_t)sp->pad_bins - (sp->k0 ? sp->k0[s] : 0));
                            double lo_s = fi_mn + ((ts >= 0.0) ? (fd_mn * ts) : (fd_mx * ts)) +
                                          ((max_mode == 2) ? (fdd_mn * ts * ts) : 0.0) + pmk;
                            double hi_s = fi_mx + ((ts >= 0.0) ? (fd_mx * ts) : (fd_mn * ts)) +
                                          ((max_mode == 2) ? (fdd_mx * ts * ts) : 0.0) + pmk;
                            if (lo_s < 1.0 || hi_s >= hi_lim) {
                                ok_b = 0;
                                break;
                            }
                        }
                        if (max_mode == 1) m1_blk_inbounds = ok_b;
                        else m2_blk_inbounds = ok_b;
                    }

                    /* Fast Path G2/G3: register-blocked relative-phase leaves for G == 2 and G == 3 (Mode 1/2). */
                    if ((m1_blk_inbounds || m2_blk_inbounds) && (G == 2 || G == 3)) {
                        const float *sp0 = sp->data + (size_t)s0 * seg_stride;
                        const float *sp1 = sp0 + seg_stride;
                        const double p_const = (double)((int64_t)sp->pad_bins - k0_const);
                        const double p0 = all_k0_const ? p_const : (double)((int64_t)sp->pad_bins - sp->k0[s0]);
                        const double p1 = all_k0_const ? p_const : (double)((int64_t)sp->pad_bins - sp->k0[s0 + 1]);
                        const int off_u32_ok = (seg_stride <= 0x7FFFFFFFu);
                        if (G == 2) {
                            segcomb_mode2_g2_leaf(sp0, sp1, sp->t_mid[s0], sp->t_mid[s0 + 1], p0, p1, m2,
                                                  f_c, fd_c, fdd_c, fi_c, fdi_c, fddi_c, col_off_c,
                                                  col_cr_f, col_sr_f, col_stride, off_u32_ok,
                                                  col_lk->fd0, col_lk->inv_dfd, (double)(n_col - 1),
                                                  acc_S, Bg * invD2, Ag * invD2, -2.0 * Cg * invD2,
                                                  n_vec, max_mode, need_col_phase, apply_col_rot);
                        } else {
                            const float *sp2 = sp1 + seg_stride;
                            const double p2 = all_k0_const ? p_const : (double)((int64_t)sp->pad_bins - sp->k0[s0 + 2]);
                            segcomb_mode2_g3_leaf(sp0, sp1, sp2,
                                                  sp->t_mid[s0], sp->t_mid[s0 + 1], sp->t_mid[s0 + 2],
                                                  p0, p1, p2, m2,
                                                  f_c, fd_c, fdd_c, fi_c, fdi_c, fddi_c, col_off_c,
                                                  col_cr_f, col_sr_f, col_stride, off_u32_ok,
                                                  col_lk->fd0, col_lk->inv_dfd, (double)(n_col - 1),
                                                  acc_S, Bg * invD2, Ag * invD2, -2.0 * Cg * invD2,
                                                  n_vec, max_mode, need_col_phase, apply_col_rot);
                        }
                        continue;
                    }

                    for (int32_t s_a = s0; s_a < s1; s_a += K_SEG) {
                        int32_t s_b = s_a + K_SEG;
                        if (s_b > s1) s_b = s1;
                        int32_t len = s_b - s_a;
                        int use_rec = blk_unif[g] && (len >= min_rec_len);
                        double h = blk_h[g];
                        const int is_first_strip = (s_a == s0);
                        const int fast_a_4seg = (fast_const_off && use_rec && all_active && n_det == 1);
                        const int fast_a_mdet = (fast_const_off && use_rec && all_active && n_det > 1);

                        /* Seed recurrence phasors & zero strip accumulators for all n_vec vectors. */
                        if (use_rec) {
                            double a = sp->t_mid[s_a];
                            double dt0 = a - t_s0;
                            __m256d vdt0 = _mm256_set1_pd(dt0), vh = _mm256_set1_pd(h);
                            int reuse_h = step_cached && (h == h_cached);
                            if (max_mode == 0) {
                                if (fast_a_4seg || fast_a_mdet) {
                                    /* Fast Path A initializes far..fbi and zr/zi in registers; only seed e1 (if uncached)
                                     * or zr/zi for strips s_a > s0. */
                                    if (!reuse_h) {
                                        for (int64_t v = 0; v < n_vec; v++) {
                                            int64_t base = v * 8;
                                            __m256d vf0 = _mm256_load_pd(f_c + base + 0);
                                            __m256d vf1 = _mm256_load_pd(f_c + base + 4);
                                            __m256 e1r, e1i;
                                            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(vh, vf0),
                                                                                       _mm256_mul_pd(vh, vf1)), &e1i, &e1r);
                                            _mm256_store_ps(hot[v].e1r, e1r);
                                            _mm256_store_ps(hot[v].e1i, e1i);
                                        }
                                        step_cached = 1;
                                        h_cached = h;
                                    }
                                    if (!is_first_strip) {
                                        for (int64_t v = 0; v < n_vec; v++) {
                                            int64_t base = v * 8;
                                            __m256d vf0 = _mm256_load_pd(f_c + base + 0);
                                            __m256d vf1 = _mm256_load_pd(f_c + base + 4);
                                            __m256 zr, zi;
                                            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(vdt0, vf0),
                                                                                       _mm256_mul_pd(vdt0, vf1)), &zi, &zr);
                                            _mm256_store_ps(hot[v].zr, zr);
                                            _mm256_store_ps(hot[v].zi, zi);
                                        }
                                    }
                                } else {
                                    __m256 z1 = _mm256_set1_ps(1.0f), z0 = _mm256_setzero_ps();
                                    for (int64_t v = 0; v < n_vec; v++) {
                                        int64_t base = v * 8;
                                        __m256d vf0 = _mm256_load_pd(f_c + base + 0);
                                        __m256d vf1 = _mm256_load_pd(f_c + base + 4);
                                        if (is_first_strip) {
                                            _mm256_store_ps(hot[v].zr, z1);
                                            _mm256_store_ps(hot[v].zi, z0);
                                        } else {
                                            __m256 zr, zi;
                                            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(vdt0, vf0),
                                                                                       _mm256_mul_pd(vdt0, vf1)), &zi, &zr);
                                            _mm256_store_ps(hot[v].zr, zr);
                                            _mm256_store_ps(hot[v].zi, zi);
                                        }
                                        if (!reuse_h) {
                                            __m256 e1r, e1i;
                                            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(vh, vf0),
                                                                                       _mm256_mul_pd(vh, vf1)), &e1i, &e1r);
                                            _mm256_store_ps(hot[v].e1r, e1r);
                                            _mm256_store_ps(hot[v].e1i, e1i);
                                        }
                                        _mm256_store_ps(hot[v].far, z0);
                                        _mm256_store_ps(hot[v].fai, z0);
                                        _mm256_store_ps(hot[v].fbr, z0);
                                        _mm256_store_ps(hot[v].fbi, z0);
                                    }
                                    if (!reuse_h) { step_cached = 1; h_cached = h; }
                                }
                            } else if (max_mode == 1) {
                                __m256d c_a2h = _mm256_set1_pd(0.5 * (a * a - t_s0 * t_s0));
                                __m256d c_d1fd = _mm256_set1_pd((a + 0.5 * h) * h);
                                __m256d c_h2 = _mm256_set1_pd(h * h);
                                __m256 z1 = _mm256_set1_ps(1.0f), z0 = _mm256_setzero_ps();
                                for (int64_t v = 0; v < n_vec; v++) {
                                    int64_t base = v * 8;
                                    __m256d vf0 = _mm256_load_pd(f_c + base + 0);
                                    __m256d vf1 = _mm256_load_pd(f_c + base + 4);
                                    __m256d vfd0 = _mm256_load_pd(fd_c + base + 0);
                                    __m256d vfd1 = _mm256_load_pd(fd_c + base + 4);
                                    if (is_first_strip) {
                                        _mm256_store_ps(hot[v].zr, z1);
                                        _mm256_store_ps(hot[v].zi, z0);
                                    } else {
                                        __m256 zr, zi;
                                        avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                            _mm256_fmadd_pd(c_a2h, vfd0, _mm256_mul_pd(vdt0, vf0)),
                                            _mm256_fmadd_pd(c_a2h, vfd1, _mm256_mul_pd(vdt0, vf1))), &zi, &zr);
                                        _mm256_store_ps(hot[v].zr, zr);
                                        _mm256_store_ps(hot[v].zi, zi);
                                    }
                                    __m256 e1r, e1i;
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                        _mm256_fmadd_pd(c_d1fd, vfd0, _mm256_mul_pd(vh, vf0)),
                                        _mm256_fmadd_pd(c_d1fd, vfd1, _mm256_mul_pd(vh, vf1))), &e1i, &e1r);
                                    _mm256_store_ps(hot[v].e1r, e1r);
                                    _mm256_store_ps(hot[v].e1i, e1i);
                                    if (!reuse_h) {
                                        __m256 e2r, e2i;
                                        avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                            _mm256_mul_pd(c_h2, vfd0), _mm256_mul_pd(c_h2, vfd1)), &e2i, &e2r);
                                        _mm256_store_ps(hi[v].e2r, e2r);
                                        _mm256_store_ps(hi[v].e2i, e2i);
                                    }
                                    _mm256_store_ps(hot[v].far, z0);
                                    _mm256_store_ps(hot[v].fai, z0);
                                    _mm256_store_ps(hot[v].fbr, z0);
                                    _mm256_store_ps(hot[v].fbi, z0);
                                }
                                if (!reuse_h) { step_cached = 1; h_cached = h; }
                            } else {
                                __m256d c_a2h = _mm256_set1_pd(0.5 * (a * a - t_s0 * t_s0));
                                __m256d c_a3s = _mm256_set1_pd((a * a * a - t_s0 * t_s0 * t_s0) / 6.0 + 0.5 * m2 * dt0);
                                __m256d c_d1fd = _mm256_set1_pd((a + 0.5 * h) * h);
                                __m256d c_d1fdd = _mm256_set1_pd((3.0 * a * a + 3.0 * a * h + h * h) * (h / 6.0) +
                                                                 0.5 * h * m2);
                                __m256d c_h2 = _mm256_set1_pd(h * h);
                                __m256d c_d2fdd = _mm256_set1_pd((a + h) * h * h);
                                __m256d c_h3 = _mm256_set1_pd(h * h * h);
                                __m256 z1 = _mm256_set1_ps(1.0f), z0 = _mm256_setzero_ps();
                                for (int64_t v = 0; v < n_vec; v++) {
                                    int64_t base = v * 8;
                                    __m256d vf0 = _mm256_load_pd(f_c + base + 0);
                                    __m256d vf1 = _mm256_load_pd(f_c + base + 4);
                                    __m256d vfd0 = _mm256_load_pd(fd_c + base + 0);
                                    __m256d vfd1 = _mm256_load_pd(fd_c + base + 4);
                                    __m256d vfdd0 = _mm256_load_pd(fdd_c + base + 0);
                                    __m256d vfdd1 = _mm256_load_pd(fdd_c + base + 4);
                                    if (is_first_strip) {
                                        _mm256_store_ps(hot[v].zr, z1);
                                        _mm256_store_ps(hot[v].zi, z0);
                                    } else {
                                        __m256 zr, zi;
                                        avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                            _mm256_fmadd_pd(c_a3s, vfdd0,
                                                _mm256_fmadd_pd(c_a2h, vfd0, _mm256_mul_pd(vdt0, vf0))),
                                            _mm256_fmadd_pd(c_a3s, vfdd1,
                                                _mm256_fmadd_pd(c_a2h, vfd1, _mm256_mul_pd(vdt0, vf1)))), &zi, &zr);
                                        _mm256_store_ps(hot[v].zr, zr);
                                        _mm256_store_ps(hot[v].zi, zi);
                                    }
                                    __m256 e1r, e1i, e2r, e2i;
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                        _mm256_fmadd_pd(c_d1fdd, vfdd0, _mm256_fmadd_pd(c_d1fd, vfd0,
                                            _mm256_mul_pd(vh, vf0))),
                                        _mm256_fmadd_pd(c_d1fdd, vfdd1, _mm256_fmadd_pd(c_d1fd, vfd1,
                                            _mm256_mul_pd(vh, vf1)))), &e1i, &e1r);
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                        _mm256_fmadd_pd(c_d2fdd, vfdd0, _mm256_mul_pd(c_h2, vfd0)),
                                        _mm256_fmadd_pd(c_d2fdd, vfdd1, _mm256_mul_pd(c_h2, vfd1))), &e2i, &e2r);
                                    _mm256_store_ps(hot[v].e1r, e1r);
                                    _mm256_store_ps(hot[v].e1i, e1i);
                                    _mm256_store_ps(hi[v].e2r, e2r);
                                    _mm256_store_ps(hi[v].e2i, e2i);
                                    if (!reuse_h) {
                                        __m256 e3r, e3i;
                                        avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                            _mm256_mul_pd(c_h3, vfdd0), _mm256_mul_pd(c_h3, vfdd1)), &e3i, &e3r);
                                        _mm256_store_ps(hi[v].e3r, e3r);
                                        _mm256_store_ps(hi[v].e3i, e3i);
                                    }
                                    _mm256_store_ps(hot[v].far, z0);
                                    _mm256_store_ps(hot[v].fai, z0);
                                    _mm256_store_ps(hot[v].fbr, z0);
                                    _mm256_store_ps(hot[v].fbi, z0);
                                }
                                if (!reuse_h) { step_cached = 1; h_cached = h; }
                            }
                        } else {
                            __m256 z0 = _mm256_setzero_ps();
                            for (int64_t v = 0; v < n_vec; v++) {
                                _mm256_store_ps(hot[v].far, z0);
                                _mm256_store_ps(hot[v].fai, z0);
                                _mm256_store_ps(hot[v].fbr, z0);
                                _mm256_store_ps(hot[v].fbi, z0);
                            }
                        }

                        /* ---------- Segment-outer hot loop over [s_a, s_b) ---------- */
                        int strip_flushed = 0;
                        if (fast_a_4seg) {
                            /* Fast Path A (8-segment unrolled register-blocked over bin-sorted sequential streams):
                             * Mode 0, constant offsets, n_det==1, all_active. Because templates are bin-sorted,
                             * each segment only has 1-2 cache lines active at a time in L1D even at 8 segments! */
                            for (int32_t s = s_a; s < s_b; s += 8) {
                                int32_t cnt = s_b - s;
                                if (cnt > 8) cnt = 8;
                                const int is_first_grp = (s == s_a);
                                const int is_last_grp = (s + cnt == s_b);
                                const int fuse_2f = (is_last_grp && single_strip);
                                const int fuse_flush = (is_last_grp && !single_strip);
                                const float *sp0 = sp->data + (size_t)s * seg_stride +
                                                   (all_k0_const ? 0u : (size_t)(k0_max - sp->k0[s]) * 4u);
                                const int do_pf = ((size_t)M_tot * col_stride * sizeof(float) > (42u << 20));

                                if (cnt == 8) {
                                    const float *sp1 = all_k0_const ? (sp0 + seg_stride) : (sp->data + (size_t)(s + 1) * seg_stride + (size_t)(k0_max - sp->k0[s + 1]) * 4u);
                                    const float *sp2 = all_k0_const ? (sp1 + seg_stride) : (sp->data + (size_t)(s + 2) * seg_stride + (size_t)(k0_max - sp->k0[s + 2]) * 4u);
                                    const float *sp3 = all_k0_const ? (sp2 + seg_stride) : (sp->data + (size_t)(s + 3) * seg_stride + (size_t)(k0_max - sp->k0[s + 3]) * 4u);
                                    const float *sp4 = all_k0_const ? (sp3 + seg_stride) : (sp->data + (size_t)(s + 4) * seg_stride + (size_t)(k0_max - sp->k0[s + 4]) * 4u);
                                    const float *sp5 = all_k0_const ? (sp4 + seg_stride) : (sp->data + (size_t)(s + 5) * seg_stride + (size_t)(k0_max - sp->k0[s + 5]) * 4u);
                                    const float *sp6 = all_k0_const ? (sp5 + seg_stride) : (sp->data + (size_t)(s + 6) * seg_stride + (size_t)(k0_max - sp->k0[s + 6]) * 4u);
                                    const float *sp7 = all_k0_const ? (sp6 + seg_stride) : (sp->data + (size_t)(s + 7) * seg_stride + (size_t)(k0_max - sp->k0[s + 7]) * 4u);
                                    /* Pass 1: outlined branch-free same-bin vbroadcastss for all packed full-8 vectors [0, n_vec_1bin). */
                                    if (n_vec_1bin > 0) {
                                        segcomb_a8_bcast_leaf(sp0, sp1, sp2, sp3, sp4, sp5, sp6, sp7, off0_u32, hot,
                                                              acc_S, acc_far, acc_fai, acc_fbr, acc_fbi,
                                                              Bg * invD2, Ag * invD2, -2.0 * Cg * invD2, n_vec_1bin,
                                                              is_first_grp, is_first_strip, fuse_2f, fuse_flush);
                                    }
                                    if (n_vec_1bin < n_vec) {
                                        const int64_t tn_rem = tn - n_vec_1bin * 8;
                                        const int dense_bins = (off_is_sorted && tn_rem >= 16 &&
                                            (((off0_u32[tn - 1] - off0_u32[n_vec_1bin * 8]) >> 2) + 1u) * 3u <= (uint32_t)tn_rem);
                                        if (!dense_bins) {
                                            /* Outlined zero-spill leaf kernels (all 8 offsets o0..o7 stay in GPRs, DSB-resident). */
                                            if (!do_pf && !fuse_2f && !fuse_flush && is_first_grp && is_first_strip) {
                                                segcomb_a8_m0_store(sp0, sp1, sp2, sp3, sp4, sp5, sp6, sp7, off0_u32, hot, n_vec_1bin, n_vec);
                                            } else if (!do_pf && !fuse_2f && !fuse_flush && is_first_grp && !is_first_strip) {
                                                segcomb_a8_m1_store(sp0, sp1, sp2, sp3, sp4, sp5, sp6, sp7, off0_u32, hot, n_vec_1bin, n_vec);
                                            } else if (!do_pf && !fuse_2f && !fuse_flush && !is_first_grp) {
                                                segcomb_a8_m2_store(sp0, sp1, sp2, sp3, sp4, sp5, sp6, sp7, off0_u32, hot, n_vec_1bin, n_vec);
                                            } else if (!do_pf && fuse_2f && is_first_grp && is_first_strip) {
                                                segcomb_a8_m0_2f(sp0, sp1, sp2, sp3, sp4, sp5, sp6, sp7, off0_u32, hot,
                                                                 acc_S, Bg * invD2, Ag * invD2, -2.0 * Cg * invD2, n_vec_1bin, n_vec);
                                            } else if (!do_pf && fuse_2f && !is_first_grp) {
                                                segcomb_a8_m2_2f(sp0, sp1, sp2, sp3, sp4, sp5, sp6, sp7, off0_u32, hot,
                                                                 acc_S, Bg * invD2, Ag * invD2, -2.0 * Cg * invD2, n_vec_1bin, n_vec);
                                            } else if (!do_pf && fuse_flush && !is_first_grp) {
                                                segcomb_a8_m2_flush(sp0, sp1, sp2, sp3, sp4, sp5, sp6, sp7, off0_u32, hot,
                                                                    acc_far, acc_fai, acc_fbr, acc_fbi, n_vec_1bin, n_vec);
                                            } else {
                                                segcomb_a8_gen_leaf(sp0, sp1, sp2, sp3, sp4, sp5, sp6, sp7, off0_u32, hot,
                                                                    acc_S, acc_far, acc_fai, acc_fbr, acc_fbi,
                                                                    Bg * invD2, Ag * invD2, -2.0 * Cg * invD2,
                                                                    n_vec_1bin, n_vec,
                                                                    is_first_grp, is_first_strip, fuse_2f, fuse_flush, do_pf);
                                            }
                                        } else {
                                            segcomb_a8_dense_leaf(sp0, sp1, sp2, sp3, sp4, sp5, sp6, sp7, off0_u32, hot,
                                                                  acc_S, acc_far, acc_fai, acc_fbr, acc_fbi,
                                                                  Bg * invD2, Ag * invD2, -2.0 * Cg * invD2,
                                                                  n_vec_1bin, n_vec,
                                                                  is_first_grp, is_first_strip, fuse_2f, fuse_flush, do_pf);
                                        }
                                    }
                                } else {
                                    /* Tail group of 1..7 segments (always is_last_grp == 1). */
                                    const float *sp_g[7];
                                    sp_g[0] = sp0;
                                    for (int32_t k = 1; k < cnt; k++) {
                                        sp_g[k] = all_k0_const ? (sp_g[k - 1] + seg_stride)
                                                               : (sp->data + (size_t)(s + k) * seg_stride +
                                                                  (size_t)(k0_max - sp->k0[s + k]) * 4u);
                                    }
                                    /* Pass 1: outlined branch-free same-bin vbroadcastss for all packed full-8 vectors [0, n_vec_1bin). */
                                    if (n_vec_1bin > 0) {
                                        segcomb_ak_bcast_leaf(sp_g, cnt, off0_u32, hot, acc_S,
                                                              acc_far, acc_fai, acc_fbr, acc_fbi,
                                                              Bg * invD2, Ag * invD2, -2.0 * Cg * invD2, n_vec_1bin,
                                                              is_first_grp, is_first_strip, fuse_2f);
                                    }
                                    const int64_t tn_rem = tn - n_vec_1bin * 8;
                                    const int dense_bins = (off_is_sorted && tn_rem >= 16 &&
                                        (((off0_u32[tn - 1] - off0_u32[n_vec_1bin * 8]) >> 2) + 1u) * 3u <= (uint32_t)tn_rem);
                                    if (!dense_bins) {
                                        /* Outlined zero-spill tail load8_fab_ps leaf kernels. */
                                        if (!do_pf && fuse_2f && !is_first_grp && cnt == 7) {
                                            segcomb_a7_m2_2f(sp_g, off0_u32, hot, acc_S,
                                                             Bg * invD2, Ag * invD2, -2.0 * Cg * invD2, n_vec_1bin, n_vec);
                                        } else if (!do_pf && fuse_2f && !is_first_grp && cnt == 6) {
                                            segcomb_a6_m2_2f(sp_g, off0_u32, hot, acc_S,
                                                             Bg * invD2, Ag * invD2, -2.0 * Cg * invD2, n_vec_1bin, n_vec);
                                        } else {
                                            segcomb_ak_gen_leaf(sp_g, cnt, off0_u32, hot, acc_S,
                                                                acc_far, acc_fai, acc_fbr, acc_fbi,
                                                                Bg * invD2, Ag * invD2, -2.0 * Cg * invD2,
                                                                n_vec_1bin, n_vec,
                                                                is_first_grp, is_first_strip, fuse_2f, do_pf);
                                        }
                                    } else {
                                        segcomb_ak_dense_leaf(sp_g, cnt, off0_u32, hot, acc_S,
                                                              acc_far, acc_fai, acc_fbr, acc_fbi,
                                                              Bg * invD2, Ag * invD2, -2.0 * Cg * invD2,
                                                              n_vec_1bin, n_vec,
                                                              is_first_grp, is_first_strip, fuse_2f, do_pf);
                                    }
                                }
                            }
                            if (single_strip) blk_2f_fused = 1;
                            else strip_flushed = 1;
                        } else if (fast_a_mdet) {
                            /* Multi-detector (n_det >= 2, e.g. H1+L1) Mode-0 4-segment register-blocked Fast Path. */
                            for (int32_t s = s_a; s < s_b; s += 4) {
                                int32_t cnt = s_b - s;
                                if (cnt > 4) cnt = 4;
                                const int is_first_grp = (s == s_a);
                                const int is_last_grp = (s + cnt == s_b);
                                const int fuse_2f = (is_last_grp && single_strip);
                                const int fuse_flush = (is_last_grp && !single_strip);
                                const float *sp_g[4];
                                for (int32_t k = 0; k < cnt; k++) {
                                    sp_g[k] = sp->data + (size_t)(s + k) * seg_stride +
                                              (all_k0_const ? 0u : (size_t)(k0_max - sp->k0[s + k]) * 4u);
                                }
                                segcomb_a4_mdet_leaf(sp_g, cnt, n_det, det_stride, off0_u32, hot,
                                                     acc_S, acc_far, acc_fai, acc_fbr, acc_fbi,
                                                     Bg * invD2, Ag * invD2, -2.0 * Cg * invD2, n_vec,
                                                     is_first_grp, is_first_strip, fuse_2f, fuse_flush);
                            }
                            if (single_strip) blk_2f_fused = 1;
                            else strip_flushed = 1;
                        } else if (fast_const_off && use_rec && n_det == 1) {
                            /* Fast Path A (with inactive gaps): Mode 0, constant bin offsets, n_det == 1, recurrence active. */
                            for (int32_t s = s_a; s < s_b; s++) {
                                int is_last = (s == s_b - 1);
                                if (!sp->seg_active[s]) {
                                    if (!is_last) {
                                        for (int64_t v = 0; v < n_vec; v++) {
                                            __m256 zr = _mm256_load_ps(hot[v].zr);
                                            __m256 zi = _mm256_load_ps(hot[v].zi);
                                            __m256 e1r = _mm256_load_ps(hot[v].e1r);
                                            __m256 e1i = _mm256_load_ps(hot[v].e1i);
                                            _mm256_store_ps(hot[v].zr, cmulr_ps(zr, zi, e1r, e1i));
                                            _mm256_store_ps(hot[v].zi, cmuli_ps(zr, zi, e1r, e1i));
                                        }
                                    }
                                    continue;
                                }
                                const float *seg_p = sp->data + (size_t)s * seg_stride +
                                                     (all_k0_const ? 0u : (size_t)(k0_max - sp->k0[s]) * 4u);
                                if (!is_last) {
                                    for (int64_t v = 0; v < n_vec; v++) {
                                        const uint32_t *o = off0_u32 + v * 8;
                                        __m256 zar, zai, zbr, zbi;
                                        load8_fab_ps(seg_p + o[0], seg_p + o[1], seg_p + o[2], seg_p + o[3],
                                                     seg_p + o[4], seg_p + o[5], seg_p + o[6], seg_p + o[7],
                                                     &zar, &zai, &zbr, &zbi);
                                        __m256 zr = _mm256_load_ps(hot[v].zr);
                                        __m256 zi = _mm256_load_ps(hot[v].zi);
                                        __m256 far = _mm256_load_ps(hot[v].far);
                                        __m256 fai = _mm256_load_ps(hot[v].fai);
                                        __m256 fbr = _mm256_load_ps(hot[v].fbr);
                                        __m256 fbi = _mm256_load_ps(hot[v].fbi);
                                        far = _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far));
                                        fai = _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai));
                                        fbr = _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr));
                                        fbi = _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi));
                                        _mm256_store_ps(hot[v].far, far);
                                        _mm256_store_ps(hot[v].fai, fai);
                                        _mm256_store_ps(hot[v].fbr, fbr);
                                        _mm256_store_ps(hot[v].fbi, fbi);
                                        __m256 e1r = _mm256_load_ps(hot[v].e1r);
                                        __m256 e1i = _mm256_load_ps(hot[v].e1i);
                                        _mm256_store_ps(hot[v].zr, cmulr_ps(zr, zi, e1r, e1i));
                                        _mm256_store_ps(hot[v].zi, cmuli_ps(zr, zi, e1r, e1i));
                                    }
                                } else {
                                    for (int64_t v = 0; v < n_vec; v++) {
                                        const uint32_t *o = off0_u32 + v * 8;
                                        __m256 zar, zai, zbr, zbi;
                                        load8_fab_ps(seg_p + o[0], seg_p + o[1], seg_p + o[2], seg_p + o[3],
                                                     seg_p + o[4], seg_p + o[5], seg_p + o[6], seg_p + o[7],
                                                     &zar, &zai, &zbr, &zbi);
                                        __m256 zr = _mm256_load_ps(hot[v].zr);
                                        __m256 zi = _mm256_load_ps(hot[v].zi);
                                        __m256 far = _mm256_load_ps(hot[v].far);
                                        __m256 fai = _mm256_load_ps(hot[v].fai);
                                        __m256 fbr = _mm256_load_ps(hot[v].fbr);
                                        __m256 fbi = _mm256_load_ps(hot[v].fbi);
                                        _mm256_store_ps(hot[v].far, _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, far)));
                                        _mm256_store_ps(hot[v].fai, _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, fai)));
                                        _mm256_store_ps(hot[v].fbr, _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, fbr)));
                                        _mm256_store_ps(hot[v].fbi, _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, fbi)));
                                    }
                                }
                            }
                        } else if (m1_blk_inbounds && use_rec) {
                            /* Fast Path B (4-seg register-blocked branch-free Mode 1 3D): fd!=0, fdd==0,
                             * guaranteed in-bounds, n_det==1, all_active, constant u/k0. */
                            for (int32_t s = s_a; s < s_b; s += 4) {
                                int32_t cnt = s_b - s;
                                if (cnt > 4) cnt = 4;
                                const int is_last_grp = (s + cnt == s_b);
                                const float *sp0 = sp->data + (size_t)s * seg_stride;
                                if (cnt == 4) {
                                    const float *sp1 = sp0 + seg_stride;
                                    const float *sp2 = sp1 + seg_stride;
                                    const float *sp3 = sp2 + seg_stride;
                                    const double p_const = (double)((int64_t)sp->pad_bins - k0_const);
                                    const double p0 = all_k0_const ? p_const : (double)((int64_t)sp->pad_bins - sp->k0[s + 0]);
                                    const double p1 = all_k0_const ? p_const : (double)((int64_t)sp->pad_bins - sp->k0[s + 1]);
                                    const double p2 = all_k0_const ? p_const : (double)((int64_t)sp->pad_bins - sp->k0[s + 2]);
                                    const double p3 = all_k0_const ? p_const : (double)((int64_t)sp->pad_bins - sp->k0[s + 3]);
                                    const int fuse_2f = (is_last_grp && single_strip);
                                    segcomb_mode1_4seg_leaf(sp0, sp1, sp2, sp3,
                                                            sp->t_mid[s + 0], sp->t_mid[s + 1], sp->t_mid[s + 2], sp->t_mid[s + 3],
                                                            p0, p1, p2, p3,
                                                            fi_c, fdi_c, col_off_c, hot, hi, acc_S,
                                                            Bg * invD2, Ag * invD2, -2.0 * Cg * invD2,
                                                            n_vec, is_last_grp, fuse_2f);
                                    if (fuse_2f) blk_2f_fused = 1;
                                } else {
                                    for (int32_t ss = s; ss < s + cnt; ss++) {
                                        const int is_last = (ss == s_b - 1);
                                        const __m256d vt = _mm256_set1_pd(sp->t_mid[ss]);
                                        const __m256d vps = all_k0_const ? vpad_mk0 : _mm256_set1_pd((double)((int64_t)sp->pad_bins - sp->k0[ss]));
                                        const float *seg_p = sp->data + (size_t)ss * seg_stride;
                                        for (int64_t v = 0; v < n_vec; v++) {
                                            int64_t base = v * 8;
                                            int32_t b8[8];
                                            _mm_storeu_si128((__m128i *)(b8 + 0), _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_load_pd(fdi_c + base + 0), vt, _mm256_load_pd(fi_c + base + 0))), vps)));
                                            _mm_storeu_si128((__m128i *)(b8 + 4), _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_load_pd(fdi_c + base + 4), vt, _mm256_load_pd(fi_c + base + 4))), vps)));
                                            const size_t *co = col_off_c + base;
                                            __m256 zar, zai, zbr, zbi;
                                            load8_fab_ps(seg_p + co[0] + (size_t)b8[0] * 4u, seg_p + co[1] + (size_t)b8[1] * 4u,
                                                         seg_p + co[2] + (size_t)b8[2] * 4u, seg_p + co[3] + (size_t)b8[3] * 4u,
                                                         seg_p + co[4] + (size_t)b8[4] * 4u, seg_p + co[5] + (size_t)b8[5] * 4u,
                                                         seg_p + co[6] + (size_t)b8[6] * 4u, seg_p + co[7] + (size_t)b8[7] * 4u,
                                                         &zar, &zai, &zbr, &zbi);
                                            __m256 zr = _mm256_load_ps(hot[v].zr);
                                            __m256 zi = _mm256_load_ps(hot[v].zi);
                                            _mm256_store_ps(hot[v].far, _mm256_fmadd_ps(zar, zr, _mm256_fnmadd_ps(zai, zi, _mm256_load_ps(hot[v].far))));
                                            _mm256_store_ps(hot[v].fai, _mm256_fmadd_ps(zar, zi, _mm256_fmadd_ps(zai, zr, _mm256_load_ps(hot[v].fai))));
                                            _mm256_store_ps(hot[v].fbr, _mm256_fmadd_ps(zbr, zr, _mm256_fnmadd_ps(zbi, zi, _mm256_load_ps(hot[v].fbr))));
                                            _mm256_store_ps(hot[v].fbi, _mm256_fmadd_ps(zbr, zi, _mm256_fmadd_ps(zbi, zr, _mm256_load_ps(hot[v].fbi))));
                                            if (!is_last) {
                                                __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
                                                __m256 e2r = _mm256_load_ps(hi[v].e2r),  e2i = _mm256_load_ps(hi[v].e2i);
                                                _mm256_store_ps(hot[v].zr,  cmulr_ps(zr, zi, e1r, e1i));
                                                _mm256_store_ps(hot[v].zi,  cmuli_ps(zr, zi, e1r, e1i));
                                                _mm256_store_ps(hot[v].e1r, cmulr_ps(e1r, e1i, e2r, e2i));
                                                _mm256_store_ps(hot[v].e1i, cmuli_ps(e1r, e1i, e2r, e2i));
                                            }
                                        }
                                    }
                                }
                            }
                        } else if (m2_blk_inbounds && use_rec) {
                            /* Fast Path C (2-seg register-blocked branch-free Mode 2 3D): fdd!=0, guaranteed in-bounds,
                             * uniform col_lk (or n_col==1), AVX2 i32gather for col_cr/col_sr. */
                            for (int32_t s = s_a; s < s_b; s += 2) {
                                int32_t cnt = s_b - s;
                                if (cnt > 2) cnt = 2;
                                const int is_last_grp = (s + cnt == s_b);
                                const int fuse_2f = (is_last_grp && single_strip);
                                const float *sp0 = sp->data + (size_t)s * seg_stride;
                                const float *sp1 = (cnt == 2) ? (sp0 + seg_stride) : NULL;
                                const double t0s = sp->t_mid[s], t1s = (cnt == 2) ? sp->t_mid[s + 1] : 0.0;
                                const double p_const = (double)((int64_t)sp->pad_bins - k0_const);
                                const double p0 = all_k0_const ? p_const : (double)((int64_t)sp->pad_bins - sp->k0[s]);
                                const double p1 = (cnt == 2) ? (all_k0_const ? p_const : (double)((int64_t)sp->pad_bins - sp->k0[s + 1])) : p0;
                                segcomb_mode2_2seg_leaf(sp0, sp1, cnt, t0s, t1s, p0, p1,
                                                        fi_c, fdi_c, fddi_c, fd_c, fdd_c, col_off_c,
                                                        col_cr_f, col_sr_f, col_stride,
                                                        col_lk->fd0, col_lk->inv_dfd, (double)(n_col - 1),
                                                        hot, hi, acc_S,
                                                        Bg * invD2, Ag * invD2, -2.0 * Cg * invD2,
                                                        n_vec, is_last_grp, fuse_2f, need_col_phase, apply_col_rot);
                                if (fuse_2f) blk_2f_fused = 1;
                            }
                        } else {
                            /* General segment-outer path (handles Mode 0/1/2, !use_rec, n_col > 1, n_det > 1, OOB). */
                            for (int32_t s = s_a; s < s_b; s++) {
                                int is_last = (s == s_b - 1);
                                if (!all_active && !sp->seg_active[s]) {
                                    if (use_rec && !is_last) {
                                        for (int64_t v = 0; v < n_vec; v++) {
                                            __m256 zr = _mm256_load_ps(hot[v].zr);
                                            __m256 zi = _mm256_load_ps(hot[v].zi);
                                            __m256 e1r = _mm256_load_ps(hot[v].e1r);
                                            __m256 e1i = _mm256_load_ps(hot[v].e1i);
                                            _mm256_store_ps(hot[v].zr, cmulr_ps(zr, zi, e1r, e1i));
                                            _mm256_store_ps(hot[v].zi, cmuli_ps(zr, zi, e1r, e1i));
                                            if (max_mode >= 1) {
                                                __m256 e2r = _mm256_load_ps(hi[v].e2r);
                                                __m256 e2i = _mm256_load_ps(hi[v].e2i);
                                                _mm256_store_ps(hot[v].e1r, cmulr_ps(e1r, e1i, e2r, e2i));
                                                _mm256_store_ps(hot[v].e1i, cmuli_ps(e1r, e1i, e2r, e2i));
                                                if (max_mode == 2) {
                                                    __m256 e3r = _mm256_load_ps(hi[v].e3r);
                                                    __m256 e3i = _mm256_load_ps(hi[v].e3i);
                                                    _mm256_store_ps(hi[v].e2r, cmulr_ps(e2r, e2i, e3r, e3i));
                                                    _mm256_store_ps(hi[v].e2i, cmuli_ps(e2r, e2i, e3r, e3i));
                                                }
                                            }
                                        }
                                    }
                                    continue;
                                }

                                double t = sp->t_mid[s];
                                double dt_ph = rel_phase ? (t - t_s0) : t;
                                double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                                double k0_d = sp->k0 ? (double)sp->k0[s] : 0.0;
                                __m256d vt = _mm256_set1_pd(t);
                                __m256d vdt_ph = _mm256_set1_pd(dt_ph);
                                __m256d vct2 = _mm256_set1_pd(0.5 * t * t);
                                __m256d vct2_ph = _mm256_set1_pd(rel_phase ? (0.5 * (t * t - t_s0 * t_s0))
                                                                           : (0.5 * t * t + 0.5 * m2));
                                __m256d vct3_ph = _mm256_set1_pd(rel_phase
                                    ? ((t * t * t - t_s0 * t_s0 * t_s0) / 6.0 + 0.5 * m2 * dt_ph)
                                    : (t * t * t / 6.0));
                                __m256d vu_s = _mm256_set1_pd(u_s);
                                __m256d vk0 = _mm256_set1_pd(k0_d);
                                const float *seg_p = sp->data + (size_t)s * seg_stride;

                                for (int64_t v = 0; v < n_vec; v++) {
                                    int64_t base = v * 8;
                                    __m256d vf0 = _mm256_load_pd(f_c + base + 0);
                                    __m256d vf1 = _mm256_load_pd(f_c + base + 4);
                                    __m256d vfd0 = (max_mode >= 1) ? _mm256_load_pd(fd_c + base + 0) : vzero_d;
                                    __m256d vfd1 = (max_mode >= 1) ? _mm256_load_pd(fd_c + base + 4) : vzero_d;
                                    __m256d vfdd0 = (max_mode == 2) ? _mm256_load_pd(fdd_c + base + 0) : vzero_d;
                                    __m256d vfdd1 = (max_mode == 2) ? _mm256_load_pd(fdd_c + base + 4) : vzero_d;

                                    __m256 zr, zi;
                                    if (use_rec) {
                                        zr = _mm256_load_ps(hot[v].zr);
                                        zi = _mm256_load_ps(hot[v].zi);
                                    } else {
                                        if (max_mode == 0) {
                                            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(vdt_ph, vf0),
                                                                                       _mm256_mul_pd(vdt_ph, vf1)), &zi, &zr);
                                        } else if (max_mode == 1) {
                                            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                                _mm256_fmadd_pd(vct2_ph, vfd0, _mm256_mul_pd(vdt_ph, vf0)),
                                                _mm256_fmadd_pd(vct2_ph, vfd1, _mm256_mul_pd(vdt_ph, vf1))), &zi, &zr);
                                        } else if (rel_phase) {
                                            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                                _mm256_fmadd_pd(vct3_ph, vfdd0,
                                                    _mm256_fmadd_pd(vct2_ph, vfd0, _mm256_mul_pd(vdt_ph, vf0))),
                                                _mm256_fmadd_pd(vct3_ph, vfdd1,
                                                    _mm256_fmadd_pd(vct2_ph, vfd1, _mm256_mul_pd(vdt_ph, vf1)))), &zi, &zr);
                                        } else {
                                            __m256d fds0 = _mm256_fmadd_pd(vfdd0, vt, vfd0);
                                            __m256d fds1 = _mm256_fmadd_pd(vfdd1, vt, vfd1);
                                            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                                _mm256_fmadd_pd(vm2h, fds0, _mm256_fmadd_pd(vct3_ph, vfdd0,
                                                    _mm256_fmadd_pd(vct2, vfd0, _mm256_mul_pd(vt, vf0)))),
                                                _mm256_fmadd_pd(vm2h, fds1, _mm256_fmadd_pd(vct3_ph, vfdd1,
                                                    _mm256_fmadd_pd(vct2, vfd1, _mm256_mul_pd(vt, vf1))))), &zi, &zr);
                                        }
                                    }

                                    __m256d vfb0 = f_bin_override ? _mm256_load_pd(fb_c + base + 0) : vf0;
                                    __m256d vfb1 = f_bin_override ? _mm256_load_pd(fb_c + base + 4) : vf1;
                                    __m256d vnu0, vnu1;
                                    if (max_mode == 0) {
                                        vnu0 = vfb0; vnu1 = vfb1;
                                    } else if (max_mode == 1) {
                                        vnu0 = _mm256_fmadd_pd(vt, vfd0, vfb0);
                                        vnu1 = _mm256_fmadd_pd(vt, vfd1, vfb1);
                                    } else {
                                        vnu0 = _mm256_fmadd_pd(vct2, vfdd0, _mm256_fmadd_pd(vt, vfd0, vfb0));
                                        vnu1 = _mm256_fmadd_pd(vct2, vfdd1, _mm256_fmadd_pd(vt, vfd1, vfb1));
                                    }
                                    __m256d xb0 = _mm256_add_pd(_mm256_sub_pd(
                                        _mm256_floor_pd(_mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(vnu0, vinv_df), vu_s), vhalf)), vk0), vpad);
                                    __m256d xb1 = _mm256_add_pd(_mm256_sub_pd(
                                        _mm256_floor_pd(_mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(vnu1, vinv_df), vu_s), vhalf)), vk0), vpad);
                                    __m256d in0 = _mm256_and_pd(_mm256_cmp_pd(xb0, vzero_d, _CMP_GE_OQ),
                                                                _mm256_cmp_pd(xb0, vrow_d, _CMP_LT_OQ));
                                    __m256d in1 = _mm256_and_pd(_mm256_cmp_pd(xb1, vzero_d, _CMP_GE_OQ),
                                                                _mm256_cmp_pd(xb1, vrow_d, _CMP_LT_OQ));
                                    int mask_in = _mm256_movemask_pd(in0) | (_mm256_movemask_pd(in1) << 4);

                                    const float *ptrs[8];
                                    int32_t ci8[8], b8[8];
                                    if (__builtin_expect(mask_in == 0xFF, 1)) {
                                        _mm_storeu_si128((__m128i *)(b8 + 0), _mm256_cvttpd_epi32(xb0));
                                        _mm_storeu_si128((__m128i *)(b8 + 4), _mm256_cvttpd_epi32(xb1));
                                        if (!need_col_phase) {
                                            const size_t *co = col_off_c + base;
                                            for (int l = 0; l < 8; l++) ptrs[l] = seg_p + co[l] + (size_t)b8[l] * 4u;
                                        } else {
                                            if (unif_col_lk) {
                                                __m256d fds0 = _mm256_fmadd_pd(vfdd0, vt, vfd0);
                                                __m256d fds1 = _mm256_fmadd_pd(vfdd1, vt, vfd1);
                                                __m256d c0 = _mm256_floor_pd(_mm256_fmadd_pd(
                                                    _mm256_sub_pd(fds0, vfd0_lk), vinv_dfd, vhalf));
                                                __m256d c1 = _mm256_floor_pd(_mm256_fmadd_pd(
                                                    _mm256_sub_pd(fds1, vfd0_lk), vinv_dfd, vhalf));
                                                c0 = _mm256_min_pd(_mm256_max_pd(c0, vzero_d), vcmax);
                                                c1 = _mm256_min_pd(_mm256_max_pd(c1, vzero_d), vcmax);
                                                _mm_storeu_si128((__m128i *)(ci8 + 0), _mm256_cvttpd_epi32(c0));
                                                _mm_storeu_si128((__m128i *)(ci8 + 4), _mm256_cvttpd_epi32(c1));
                                            } else {
                                                for (int l = 0; l < 8; l++) {
                                                    ci8[l] = vn_col_lookup_find(col_lk,
                                                        fd_c[base + l] + fdd_c[base + l] * t, fdd_c[base + l]);
                                                }
                                            }
                                            for (int l = 0; l < 8; l++) {
                                                ptrs[l] = seg_p + (size_t)ci8[l] * col_stride + (size_t)b8[l] * 4u;
                                            }
                                        }
                                    } else {
                                        if (!oob_inited) {
                                            memset(sub_A, 0, (size_t)tn_pad * sizeof(double));
                                            memset(sub_B, 0, (size_t)tn_pad * sizeof(double));
                                            memset(sub_C, 0, (size_t)tn_pad * sizeof(double));
                                            oob_inited = 1;
                                        }
                                        any_oob_blk = 1;
                                        xb0 = _mm256_and_pd(xb0, in0);
                                        xb1 = _mm256_and_pd(xb1, in1);
                                        _mm_storeu_si128((__m128i *)(b8 + 0), _mm256_cvttpd_epi32(xb0));
                                        _mm_storeu_si128((__m128i *)(b8 + 4), _mm256_cvttpd_epi32(xb1));
                                        double As = sp->abc[(size_t)s * 3u + 0u];
                                        double Bs = sp->abc[(size_t)s * 3u + 1u];
                                        double Cs = sp->abc[(size_t)s * 3u + 2u];
                                        for (int l = 0; l < 8; l++) {
                                            if ((mask_in >> l) & 1) {
                                                if (need_col_phase) {
                                                    ci8[l] = vn_col_lookup_find(col_lk,
                                                        fd_c[base + l] + fdd_c[base + l] * t, fdd_c[base + l]);
                                                    ptrs[l] = seg_p + (size_t)ci8[l] * col_stride + (size_t)b8[l] * 4u;
                                                } else {
                                                    ptrs[l] = seg_p + col_off_c[base + l] + (size_t)b8[l] * 4u;
                                                }
                                            } else {
                                                ci8[l] = 0;
                                                ptrs[l] = zero4;
                                                sub_A[base + l] += As;
                                                sub_B[base + l] += Bs;
                                                sub_C[base + l] += Cs;
                                            }
                                        }
                                    }

                                    __m256 zar, zai, zbr, zbi;
                                    if (__builtin_expect(n_det == 1, 1)) {
                                        load8_fab_ps(ptrs[0], ptrs[1], ptrs[2], ptrs[3],
                                                     ptrs[4], ptrs[5], ptrs[6], ptrs[7],
                                                     &zar, &zai, &zbr, &zbi);
                                    } else {
                                        load8_fab_multidet_ps(ptrs, n_det, det_stride, zero4, &zar, &zai, &zbr, &zbi);
                                    }

                                    __m256 cr = zr, sr = zi;
                                    if (apply_col_rot) {
                                        __m256i vci = _mm256_loadu_si256((const __m256i *)ci8);
                                        __m256 cfr = _mm256_i32gather_ps(col_cr_f, vci, 4);
                                        __m256 cfi = _mm256_i32gather_ps(col_sr_f, vci, 4);
                                        cr = cmulr_ps(zr, zi, cfr, cfi);
                                        sr = cmuli_ps(zr, zi, cfr, cfi);
                                    }

                                    __m256 far = _mm256_load_ps(hot[v].far);
                                    __m256 fai = _mm256_load_ps(hot[v].fai);
                                    __m256 fbr = _mm256_load_ps(hot[v].fbr);
                                    __m256 fbi = _mm256_load_ps(hot[v].fbi);
                                    _mm256_store_ps(hot[v].far, _mm256_fmadd_ps(zar, cr, _mm256_fnmadd_ps(zai, sr, far)));
                                    _mm256_store_ps(hot[v].fai, _mm256_fmadd_ps(zar, sr, _mm256_fmadd_ps(zai, cr, fai)));
                                    _mm256_store_ps(hot[v].fbr, _mm256_fmadd_ps(zbr, cr, _mm256_fnmadd_ps(zbi, sr, fbr)));
                                    _mm256_store_ps(hot[v].fbi, _mm256_fmadd_ps(zbr, sr, _mm256_fmadd_ps(zbi, cr, fbi)));

                                    if (use_rec && !is_last) {
                                        __m256 e1r = _mm256_load_ps(hot[v].e1r);
                                        __m256 e1i = _mm256_load_ps(hot[v].e1i);
                                        _mm256_store_ps(hot[v].zr, cmulr_ps(zr, zi, e1r, e1i));
                                        _mm256_store_ps(hot[v].zi, cmuli_ps(zr, zi, e1r, e1i));
                                        if (max_mode >= 1) {
                                            __m256 e2r = _mm256_load_ps(hi[v].e2r);
                                            __m256 e2i = _mm256_load_ps(hi[v].e2i);
                                            _mm256_store_ps(hot[v].e1r, cmulr_ps(e1r, e1i, e2r, e2i));
                                            _mm256_store_ps(hot[v].e1i, cmuli_ps(e1r, e1i, e2r, e2i));
                                            if (max_mode == 2) {
                                                __m256 e3r = _mm256_load_ps(hi[v].e3r);
                                                __m256 e3i = _mm256_load_ps(hi[v].e3i);
                                                _mm256_store_ps(hi[v].e2r, cmulr_ps(e2r, e2i, e3r, e3i));
                                                _mm256_store_ps(hi[v].e2i, cmuli_ps(e2r, e2i, e3r, e3i));
                                            }
                                        }
                                    }
                                }
                            }
                        }

                        if (!single_strip && !strip_flushed) {
                            for (int64_t v = 0; v < n_vec; v++) {
                                int64_t base = v * 8;
                                flush_ps_to_pd8(acc_far + base, _mm256_load_ps(hot[v].far));
                                flush_ps_to_pd8(acc_fai + base, _mm256_load_ps(hot[v].fai));
                                flush_ps_to_pd8(acc_fbr + base, _mm256_load_ps(hot[v].fbr));
                                flush_ps_to_pd8(acc_fbi + base, _mm256_load_ps(hot[v].fbi));
                            }
                        }
                    }

                    /* Assemble block 2F into acc_S (skipped when Fast Path A already fused it). */
                    if (!blk_2f_fused) {
                        if (single_strip) {
                            if (__builtin_expect(!any_oob_blk, 1)) {
                                for (int64_t v = 0; v < n_vec; v++) {
                                    assemble_2f_add_ps_to_pd8(acc_S + v * 8,
                                                              _mm256_load_ps(hot[v].far), _mm256_load_ps(hot[v].fai),
                                                              _mm256_load_ps(hot[v].fbr), _mm256_load_ps(hot[v].fbi),
                                                              vB2, vA2, vC4);
                                }
                            } else {
                                for (int64_t v = 0; v < n_vec; v++) {
                                    int64_t base = v * 8;
                                    for (int l = 0; l < 8; l++) {
                                        acc_S[base + l] += assemble_2f((double)hot[v].far[l], (double)hot[v].fai[l],
                                                                       (double)hot[v].fbr[l], (double)hot[v].fbi[l],
                                                                       Ag - sub_A[base + l], Bg - sub_B[base + l],
                                                                       Cg - sub_C[base + l]);
                                    }
                                }
                            }
                        } else {
                            if (__builtin_expect(!any_oob_blk, 1)) {
                                for (int64_t i = 0; i < tn_pad; i += 4) {
                                    __m256d fr = _mm256_load_pd(acc_far + i);
                                    __m256d fi = _mm256_load_pd(acc_fai + i);
                                    __m256d br = _mm256_load_pd(acc_fbr + i);
                                    __m256d bi = _mm256_load_pd(acc_fbi + i);
                                    __m256d n2a = _mm256_fmadd_pd(fr, fr, _mm256_mul_pd(fi, fi));
                                    __m256d n2b = _mm256_fmadd_pd(br, br, _mm256_mul_pd(bi, bi));
                                    __m256d dot = _mm256_fmadd_pd(fr, br, _mm256_mul_pd(fi, bi));
                                    __m256d s = _mm256_fmadd_pd(vC4, dot, _mm256_fmadd_pd(vA2, n2b, _mm256_mul_pd(vB2, n2a)));
                                    _mm256_store_pd(acc_S + i, _mm256_add_pd(_mm256_load_pd(acc_S + i), s));
                                }
                            } else {
                                for (int64_t i = 0; i < tn; i++) {
                                    acc_S[i] += assemble_2f(acc_far[i], acc_fai[i], acc_fbr[i], acc_fbi[i],
                                                            Ag - sub_A[i], Bg - sub_B[i], Cg - sub_C[i]);
                                }
                            }
                        }
                    }
                }

                if (global_sorted) {
                    const int32_t *gp = g_perm + t0;
                    for (int64_t i = 0; i < tn; i++) stat[gp[i]] = (float)acc_S[i];
                } else if (chunk_sorted) {
                    for (int64_t i = 0; i < tn; i++) stat[t0 + perm_c[i]] = (float)acc_S[i];
                } else {
                    for (int64_t i = 0; i < tn; i++) stat[t0 + i] = (float)acc_S[i];
                }
            }
        }

        if (!blk_tls) free(blk_slab);
    }

    if (!gsort_tls) free(gsort_slab);
    if (!use_col_stk) { free(col_cr_f); free(col_sr_f); }
    if (!use_blk_stk) { free(blk_A); free(blk_B); free(blk_C); }
    return oom_flag ? VN_ENOMEM : VN_OK;
}

/* 8-block-wide in-place AVX2 split-complex radix-2 forward FFT (FFTW_FORWARD sign: exp(-i 2pi j k / N_fft)).
 * Layout: re[j * 8 + l], im[j * 8 + l] for j in [0, N_fft), l in [0, 8), 32-byte aligned. */
static __attribute__((noinline)) void xfft_radix2_8blk_avx2(
    float *restrict re, float *restrict im, int32_t N_fft,
    const float *restrict tw_r, const float *restrict tw_i, const int32_t *restrict bitrev) {
    for (int32_t j = 0; j < N_fft; j++) {
        int32_t r = bitrev[j];
        if (j < r) {
            __m256 ar = _mm256_load_ps(re + (size_t)j * 8u);
            __m256 ai = _mm256_load_ps(im + (size_t)j * 8u);
            __m256 br = _mm256_load_ps(re + (size_t)r * 8u);
            __m256 bi = _mm256_load_ps(im + (size_t)r * 8u);
            _mm256_store_ps(re + (size_t)j * 8u, br);
            _mm256_store_ps(im + (size_t)j * 8u, bi);
            _mm256_store_ps(re + (size_t)r * 8u, ar);
            _mm256_store_ps(im + (size_t)r * 8u, ai);
        }
    }
    /* Stage len = 2: trivial w = 1 */
    for (int32_t i = 0; i < N_fft; i += 2) {
        __m256 ur = _mm256_load_ps(re + (size_t)i * 8u), ui = _mm256_load_ps(im + (size_t)i * 8u);
        __m256 vr = _mm256_load_ps(re + (size_t)(i + 1) * 8u), vi = _mm256_load_ps(im + (size_t)(i + 1) * 8u);
        _mm256_store_ps(re + (size_t)i * 8u, _mm256_add_ps(ur, vr));
        _mm256_store_ps(im + (size_t)i * 8u, _mm256_add_ps(ui, vi));
        _mm256_store_ps(re + (size_t)(i + 1) * 8u, _mm256_sub_ps(ur, vr));
        _mm256_store_ps(im + (size_t)(i + 1) * 8u, _mm256_sub_ps(ui, vi));
    }
    /* Stages len = 4 .. N_fft */
    for (int32_t len = 4; len <= N_fft; len <<= 1) {
        int32_t half = len >> 1;
        int32_t qtr = half >> 1;
        int32_t step = N_fft / len;
        for (int32_t i = 0; i < N_fft; i += len) {
            /* j = 0: w = 1 */
            {
                __m256 ur = _mm256_load_ps(re + (size_t)i * 8u), ui = _mm256_load_ps(im + (size_t)i * 8u);
                __m256 vr = _mm256_load_ps(re + (size_t)(i + half) * 8u), vi = _mm256_load_ps(im + (size_t)(i + half) * 8u);
                _mm256_store_ps(re + (size_t)i * 8u, _mm256_add_ps(ur, vr));
                _mm256_store_ps(im + (size_t)i * 8u, _mm256_add_ps(ui, vi));
                _mm256_store_ps(re + (size_t)(i + half) * 8u, _mm256_sub_ps(ur, vr));
                _mm256_store_ps(im + (size_t)(i + half) * 8u, _mm256_sub_ps(ui, vi));
            }
            /* j = qtr: w = -i => v*w = (vi, -vr) */
            {
                int32_t a = i + qtr, b = a + half;
                __m256 ur = _mm256_load_ps(re + (size_t)a * 8u), ui = _mm256_load_ps(im + (size_t)a * 8u);
                __m256 xr = _mm256_load_ps(re + (size_t)b * 8u), xi = _mm256_load_ps(im + (size_t)b * 8u);
                _mm256_store_ps(re + (size_t)a * 8u, _mm256_add_ps(ur, xi));
                _mm256_store_ps(im + (size_t)a * 8u, _mm256_sub_ps(ui, xr));
                _mm256_store_ps(re + (size_t)b * 8u, _mm256_sub_ps(ur, xi));
                _mm256_store_ps(im + (size_t)b * 8u, _mm256_add_ps(ui, xr));
            }
            for (int32_t j = 1; j < half; j++) {
                if (j == qtr) continue;
                int32_t a = i + j, b = a + half;
                int32_t ti = j * step;
                __m256 wr = _mm256_set1_ps(tw_r[ti]), wi = _mm256_set1_ps(tw_i[ti]);
                __m256 ur = _mm256_load_ps(re + (size_t)a * 8u), ui = _mm256_load_ps(im + (size_t)a * 8u);
                __m256 xr = _mm256_load_ps(re + (size_t)b * 8u), xi = _mm256_load_ps(im + (size_t)b * 8u);
                __m256 vr = cmulr_ps(xr, xi, wr, wi), vi = cmuli_ps(xr, xi, wr, wi);
                _mm256_store_ps(re + (size_t)a * 8u, _mm256_add_ps(ur, vr));
                _mm256_store_ps(im + (size_t)a * 8u, _mm256_add_ps(ui, vi));
                _mm256_store_ps(re + (size_t)b * 8u, _mm256_sub_ps(ur, vr));
                _mm256_store_ps(im + (size_t)b * 8u, _mm256_sub_ps(ui, vi));
            }
        }
    }
}

/* ---- Register-resident 8-block AVX2 DIF DFT_8 & zero-padded G=8->16 / G=16->32 fused leaves (WP N9: COHSEG-FG) ----
 * Exact forward DFT: X[m] = sum_{j=0}^{G-1} x[j] * exp(-i 2*pi * j * m / N_fft).
 * Zero bit-reversal pass, zero zero-padding memset, zero L2 va/vb traffic, zero stack spills. */
static inline void xfft_dft8_8blk_store(__m256 x0r, __m256 x0i, __m256 x1r, __m256 x1i,
                                        __m256 x2r, __m256 x2i, __m256 x3r, __m256 x3i,
                                        __m256 x4r, __m256 x4i, __m256 x5r, __m256 x5i,
                                        __m256 x6r, __m256 x6i, __m256 x7r, __m256 x7i,
                                        float *restrict out_r, float *restrict out_i, size_t stride8) {
    const __m256 c = _mm256_set1_ps(0.7071067811865475244f);
    /* Stage 1: radix-2 DIF (even -> a0..a3, odd -> b0..b3) */
    __m256 a0r = _mm256_add_ps(x0r, x4r), a0i = _mm256_add_ps(x0i, x4i);
    __m256 a1r = _mm256_add_ps(x1r, x5r), a1i = _mm256_add_ps(x1i, x5i);
    __m256 a2r = _mm256_add_ps(x2r, x6r), a2i = _mm256_add_ps(x2i, x6i);
    __m256 a3r = _mm256_add_ps(x3r, x7r), a3i = _mm256_add_ps(x3i, x7i);

    __m256 b0r = _mm256_sub_ps(x0r, x4r), b0i = _mm256_sub_ps(x0i, x4i);
    __m256 d1r = _mm256_sub_ps(x1r, x5r), d1i = _mm256_sub_ps(x1i, x5i);
    __m256 d2r = _mm256_sub_ps(x2r, x6r), d2i = _mm256_sub_ps(x2i, x6i);
    __m256 d3r = _mm256_sub_ps(x3r, x7r), d3i = _mm256_sub_ps(x3i, x7i);

    /* Twiddles W_8^1 = c*(1-i), W_8^2 = -i, W_8^3 = c*(-1-i) */
    __m256 b1r = _mm256_mul_ps(c, _mm256_add_ps(d1r, d1i)), b1i = _mm256_mul_ps(c, _mm256_sub_ps(d1i, d1r));
    __m256 b2r = d2i, b2i = _mm256_sub_ps(_mm256_setzero_ps(), d2r);
    __m256 b3r = _mm256_mul_ps(c, _mm256_sub_ps(d3i, d3r)), b3i = _mm256_mul_ps(_mm256_set1_ps(-0.7071067811865475244f), _mm256_add_ps(d3r, d3i));

    /* 4-pt DFT on a0..a3 -> outputs 0, 2, 4, 6 */
    __m256 u0r = _mm256_add_ps(a0r, a2r), u0i = _mm256_add_ps(a0i, a2i);
    __m256 u1r = _mm256_sub_ps(a0r, a2r), u1i = _mm256_sub_ps(a0i, a2i);
    __m256 u2r = _mm256_add_ps(a1r, a3r), u2i = _mm256_add_ps(a1i, a3i);
    __m256 u3r = _mm256_sub_ps(a1i, a3i), u3i = _mm256_sub_ps(a3r, a1r); /* (a1-a3)*(-i) */
    _mm256_store_ps(out_r + 0u * stride8, _mm256_add_ps(u0r, u2r));
    _mm256_store_ps(out_i + 0u * stride8, _mm256_add_ps(u0i, u2i));
    _mm256_store_ps(out_r + 4u * stride8, _mm256_sub_ps(u0r, u2r));
    _mm256_store_ps(out_i + 4u * stride8, _mm256_sub_ps(u0i, u2i));
    _mm256_store_ps(out_r + 2u * stride8, _mm256_add_ps(u1r, u3r));
    _mm256_store_ps(out_i + 2u * stride8, _mm256_add_ps(u1i, u3i));
    _mm256_store_ps(out_r + 6u * stride8, _mm256_sub_ps(u1r, u3r));
    _mm256_store_ps(out_i + 6u * stride8, _mm256_sub_ps(u1i, u3i));

    /* 4-pt DFT on b0..b3 -> outputs 1, 3, 5, 7 */
    __m256 v0r = _mm256_add_ps(b0r, b2r), v0i = _mm256_add_ps(b0i, b2i);
    __m256 v1r = _mm256_sub_ps(b0r, b2r), v1i = _mm256_sub_ps(b0i, b2i);
    __m256 v2r = _mm256_add_ps(b1r, b3r), v2i = _mm256_add_ps(b1i, b3i);
    __m256 v3r = _mm256_sub_ps(b1i, b3i), v3i = _mm256_sub_ps(b3r, b1r);
    _mm256_store_ps(out_r + 1u * stride8, _mm256_add_ps(v0r, v2r));
    _mm256_store_ps(out_i + 1u * stride8, _mm256_add_ps(v0i, v2i));
    _mm256_store_ps(out_r + 5u * stride8, _mm256_sub_ps(v0r, v2r));
    _mm256_store_ps(out_i + 5u * stride8, _mm256_sub_ps(v0i, v2i));
    _mm256_store_ps(out_r + 3u * stride8, _mm256_add_ps(v1r, v3r));
    _mm256_store_ps(out_i + 3u * stride8, _mm256_add_ps(v1i, v3i));
    _mm256_store_ps(out_r + 7u * stride8, _mm256_sub_ps(v1r, v3r));
    _mm256_store_ps(out_i + 7u * stride8, _mm256_sub_ps(v1i, v3i));
}

/* Zero-padded G=8 -> N_fft=16 forward DFT (8 blocks in parallel): even = DFT_8(x), odd = DFT_8(x * W_16^j). */
static inline void xfft_zp_g8_n16_8blk(const float in_r[8][8], const float in_i[8][8],
                                       float out_r[16][8], float out_i[16][8]) {
    __m256 x0r = _mm256_load_ps(in_r[0]), x0i = _mm256_load_ps(in_i[0]);
    __m256 x1r = _mm256_load_ps(in_r[1]), x1i = _mm256_load_ps(in_i[1]);
    __m256 x2r = _mm256_load_ps(in_r[2]), x2i = _mm256_load_ps(in_i[2]);
    __m256 x3r = _mm256_load_ps(in_r[3]), x3i = _mm256_load_ps(in_i[3]);
    __m256 x4r = _mm256_load_ps(in_r[4]), x4i = _mm256_load_ps(in_i[4]);
    __m256 x5r = _mm256_load_ps(in_r[5]), x5i = _mm256_load_ps(in_i[5]);
    __m256 x6r = _mm256_load_ps(in_r[6]), x6i = _mm256_load_ps(in_i[6]);
    __m256 x7r = _mm256_load_ps(in_r[7]), x7i = _mm256_load_ps(in_i[7]);
    /* Even outputs out[2k] */
    xfft_dft8_8blk_store(x0r, x0i, x1r, x1i, x2r, x2i, x3r, x3i, x4r, x4i, x5r, x5i, x6r, x6i, x7r, x7i,
                         out_r[0], out_i[0], 16u);
    /* Odd outputs out[2k+1]: multiply x[j] by W_16^j = exp(-i 2*pi*j/16) */
    const __m256 c1 = _mm256_set1_ps(0.9238795325112867561f), s1 = _mm256_set1_ps(-0.3826834323650897717f);
    const __m256 c2 = _mm256_set1_ps(0.7071067811865475244f);
    const __m256 c3 = _mm256_set1_ps(0.3826834323650897717f), s3 = _mm256_set1_ps(-0.9238795325112867561f);
    __m256 y1r = cmulr_ps(x1r, x1i, c1, s1), y1i = cmuli_ps(x1r, x1i, c1, s1);
    __m256 y2r = _mm256_mul_ps(c2, _mm256_add_ps(x2r, x2i)), y2i = _mm256_mul_ps(c2, _mm256_sub_ps(x2i, x2r));
    __m256 y3r = cmulr_ps(x3r, x3i, c3, s3), y3i = cmuli_ps(x3r, x3i, c3, s3);
    __m256 y4r = x4i, y4i = _mm256_sub_ps(_mm256_setzero_ps(), x4r);
    __m256 y5r = cmulr_ps(x5r, x5i, _mm256_sub_ps(_mm256_setzero_ps(), c3), s3);
    __m256 y5i = cmuli_ps(x5r, x5i, _mm256_sub_ps(_mm256_setzero_ps(), c3), s3);
    __m256 y6r = _mm256_mul_ps(c2, _mm256_sub_ps(x6i, x6r)), y6i = _mm256_mul_ps(_mm256_set1_ps(-0.7071067811865475244f), _mm256_add_ps(x6r, x6i));
    __m256 y7r = cmulr_ps(x7r, x7i, _mm256_sub_ps(_mm256_setzero_ps(), c1), s1);
    __m256 y7i = cmuli_ps(x7r, x7i, _mm256_sub_ps(_mm256_setzero_ps(), c1), s1);
    xfft_dft8_8blk_store(x0r, x0i, y1r, y1i, y2r, y2i, y3r, y3i, y4r, y4i, y5r, y5i, y6r, y6i, y7r, y7i,
                         out_r[1], out_i[1], 16u);
}

/* 16-pt DIF DFT via two register-resident DFT_8s, writing to out[base + 2*k] / out[base + 2*k + 1] with stride. */
static inline void xfft_dft16_8blk_store(const float in_r[16][8], const float in_i[16][8],
                                         float *restrict out_r, float *restrict out_i, size_t stride8) {
    const __m256 c1 = _mm256_set1_ps(0.9238795325112867561f), s1 = _mm256_set1_ps(-0.3826834323650897717f);
    const __m256 c2 = _mm256_set1_ps(0.7071067811865475244f);
    const __m256 c3 = _mm256_set1_ps(0.3826834323650897717f), s3 = _mm256_set1_ps(-0.9238795325112867561f);
    const __m256 z0 = _mm256_setzero_ps();
    __m256 e0r, e0i, e1r, e1i, e2r, e2i, e3r, e3i, e4r, e4i, e5r, e5i, e6r, e6i, e7r, e7i;
    __m256 o0r, o0i, o1r, o1i, o2r, o2i, o3r, o3i, o4r, o4i, o5r, o5i, o6r, o6i, o7r, o7i;
    __m256 ar, ai, br, bi;
    ar = _mm256_load_ps(in_r[0]); ai = _mm256_load_ps(in_i[0]); br = _mm256_load_ps(in_r[8]);  bi = _mm256_load_ps(in_i[8]);
    e0r = _mm256_add_ps(ar, br); e0i = _mm256_add_ps(ai, bi); o0r = _mm256_sub_ps(ar, br); o0i = _mm256_sub_ps(ai, bi);
    ar = _mm256_load_ps(in_r[1]); ai = _mm256_load_ps(in_i[1]); br = _mm256_load_ps(in_r[9]);  bi = _mm256_load_ps(in_i[9]);
    e1r = _mm256_add_ps(ar, br); e1i = _mm256_add_ps(ai, bi);
    { __m256 dr = _mm256_sub_ps(ar, br), di = _mm256_sub_ps(ai, bi); o1r = cmulr_ps(dr, di, c1, s1); o1i = cmuli_ps(dr, di, c1, s1); }
    ar = _mm256_load_ps(in_r[2]); ai = _mm256_load_ps(in_i[2]); br = _mm256_load_ps(in_r[10]); bi = _mm256_load_ps(in_i[10]);
    e2r = _mm256_add_ps(ar, br); e2i = _mm256_add_ps(ai, bi);
    { __m256 dr = _mm256_sub_ps(ar, br), di = _mm256_sub_ps(ai, bi); o2r = _mm256_mul_ps(c2, _mm256_add_ps(dr, di)); o2i = _mm256_mul_ps(c2, _mm256_sub_ps(di, dr)); }
    ar = _mm256_load_ps(in_r[3]); ai = _mm256_load_ps(in_i[3]); br = _mm256_load_ps(in_r[11]); bi = _mm256_load_ps(in_i[11]);
    e3r = _mm256_add_ps(ar, br); e3i = _mm256_add_ps(ai, bi);
    { __m256 dr = _mm256_sub_ps(ar, br), di = _mm256_sub_ps(ai, bi); o3r = cmulr_ps(dr, di, c3, s3); o3i = cmuli_ps(dr, di, c3, s3); }
    ar = _mm256_load_ps(in_r[4]); ai = _mm256_load_ps(in_i[4]); br = _mm256_load_ps(in_r[12]); bi = _mm256_load_ps(in_i[12]);
    e4r = _mm256_add_ps(ar, br); e4i = _mm256_add_ps(ai, bi);
    { __m256 dr = _mm256_sub_ps(ar, br), di = _mm256_sub_ps(ai, bi); o4r = di; o4i = _mm256_sub_ps(z0, dr); }
    ar = _mm256_load_ps(in_r[5]); ai = _mm256_load_ps(in_i[5]); br = _mm256_load_ps(in_r[13]); bi = _mm256_load_ps(in_i[13]);
    e5r = _mm256_add_ps(ar, br); e5i = _mm256_add_ps(ai, bi);
    { __m256 dr = _mm256_sub_ps(ar, br), di = _mm256_sub_ps(ai, bi); __m256 nc3 = _mm256_sub_ps(z0, c3); o5r = cmulr_ps(dr, di, nc3, s3); o5i = cmuli_ps(dr, di, nc3, s3); }
    ar = _mm256_load_ps(in_r[6]); ai = _mm256_load_ps(in_i[6]); br = _mm256_load_ps(in_r[14]); bi = _mm256_load_ps(in_i[14]);
    e6r = _mm256_add_ps(ar, br); e6i = _mm256_add_ps(ai, bi);
    { __m256 dr = _mm256_sub_ps(ar, br), di = _mm256_sub_ps(ai, bi); o6r = _mm256_mul_ps(c2, _mm256_sub_ps(di, dr)); o6i = _mm256_mul_ps(_mm256_sub_ps(z0, c2), _mm256_add_ps(dr, di)); }
    ar = _mm256_load_ps(in_r[7]); ai = _mm256_load_ps(in_i[7]); br = _mm256_load_ps(in_r[15]); bi = _mm256_load_ps(in_i[15]);
    e7r = _mm256_add_ps(ar, br); e7i = _mm256_add_ps(ai, bi);
    { __m256 dr = _mm256_sub_ps(ar, br), di = _mm256_sub_ps(ai, bi); __m256 nc1 = _mm256_sub_ps(z0, c1); o7r = cmulr_ps(dr, di, nc1, s1); o7i = cmuli_ps(dr, di, nc1, s1); }

    xfft_dft8_8blk_store(e0r, e0i, e1r, e1i, e2r, e2i, e3r, e3i, e4r, e4i, e5r, e5i, e6r, e6i, e7r, e7i,
                         out_r, out_i, stride8 * 2u);
    xfft_dft8_8blk_store(o0r, o0i, o1r, o1i, o2r, o2i, o3r, o3i, o4r, o4i, o5r, o5i, o6r, o6i, o7r, o7i,
                         out_r + stride8, out_i + stride8, stride8 * 2u);
}

/* Zero-padded G=16 -> N_fft=32 forward DFT (8 blocks in parallel): even = DFT_16(x), odd = DFT_16(x * W_32^j). */
static inline void xfft_zp_g16_n32_8blk(const float in_r[16][8], const float in_i[16][8],
                                        const float tw32_r[16], const float tw32_i[16],
                                        float out_r[32][8], float out_i[32][8]) {
    xfft_dft16_8blk_store(in_r, in_i, out_r[0], out_i[0], 16u);
    float tr[16][8] __attribute__((aligned(32))), ti[16][8] __attribute__((aligned(32)));
    _mm256_store_ps(tr[0], _mm256_load_ps(in_r[0]));
    _mm256_store_ps(ti[0], _mm256_load_ps(in_i[0]));
    for (int j = 1; j < 16; j++) {
        __m256 xr = _mm256_load_ps(in_r[j]), xi = _mm256_load_ps(in_i[j]);
        __m256 wr = _mm256_set1_ps(tw32_r[j]), wi = _mm256_set1_ps(tw32_i[j]);
        _mm256_store_ps(tr[j], cmulr_ps(xr, xi, wr, wi));
        _mm256_store_ps(ti[j], cmuli_ps(xr, xi, wr, wi));
    }
    xfft_dft16_8blk_store(tr, ti, out_r[1], out_i[1], 16u);
}

/* Outlined zero-spill fused Stage-1 + FFT + 2F leaf for G=8->N_fft=16 and G=16->N_fft=32 (all_active, n_det==1).
 * Performs exact per-segment in-bounds detection in AVX2, skips col_rot whenever ci is constant across the G
 * segments (exact phase-invariance of 2F), and vectorizes 2F assembly in 4-wide fp64 before child lookup. */
static __attribute__((noinline)) uint64_t xfft_fused_zp_8blk_leaf(
    const vn_segspectra *sp, size_t seg_stride, size_t col_stride, int64_t row_len,
    int32_t s0, int32_t G, int32_t N_fft, double h, double m2,
    int all_k0_const, int32_t p_const_i,
    int max_mode, int need_col_phase, int apply_col_rot, int32_t n_col,
    double fd0_lk, double inv_dfd, const float *col_cr_f, const float *col_sr_f,
    const float *tw_r, const float *tw_i,
    const double *restrict fb_c, const double *restrict fdb_c, const double *restrict fddb_c,
    const double *restrict fi_c, const double *restrict fdi_c, const double *restrict fddi_c,
    const size_t *restrict col_off_b,
    const float *restrict e_const_r, const float *restrict e_const_i,
    int64_t b0, int64_t bn, int64_t k_lo,
    const int64_t *restrict blk_start, const int32_t *restrict kid_km,
    float *restrict stat_b, double Ag, double Bg, double Cg) {
    static const float zero4[4] = {0.0f, 0.0f, 0.0f, 0.0f};
    const double a = sp->t_mid[s0];
    const __m256d vh = _mm256_set1_pd(h);
    const __m256d c_d1fd = _mm256_set1_pd((a + 0.5 * h) * h);
    const __m256d c_d1fdd = _mm256_set1_pd((3.0 * a * a + 3.0 * a * h + h * h) * (h / 6.0) + 0.5 * h * m2);
    const __m256d c_h2 = _mm256_set1_pd(h * h);
    const __m256d c_d2fdd = _mm256_set1_pd((a + h) * h * h);
    const __m256d vinv_dfd = _mm256_set1_pd(inv_dfd);
    const __m256d vcol_off = _mm256_set1_pd(0.5 - fd0_lk * inv_dfd);
    const __m256d vzero_d = _mm256_setzero_pd(), vcmax = _mm256_set1_pd((double)(n_col - 1));
    const __m256i vcol_st = _mm256_set1_epi32((int32_t)col_stride);
    const __m256i vrow_m1 = _mm256_set1_epi32((int32_t)(row_len - 1));
    const double Dg = Ag * Bg - Cg * Cg;
    const int blk_ok = (Dg > 1.0e-12 * (Ag * Bg + 1.0e-300));
    const double invD2g = blk_ok ? (2.0 / Dg) : 0.0;
    const double cBg = Bg * invD2g, cAg = Ag * invD2g, cCg = -2.0 * Cg * invD2g;
    const __m256d vcBg = _mm256_set1_pd(cBg), vcAg = _mm256_set1_pd(cAg), vcCg = _mm256_set1_pd(cCg);
    uint64_t fft_calls = 0;

    double b_t[16], b_t2[16];
    int32_t b_p[16];
    const float *b_sp[16];
    for (int32_t j = 0; j < G; j++) {
        int32_t s = s0 + j;
        b_t[j] = sp->t_mid[s];
        b_t2[j] = b_t[j] * b_t[j];
        b_p[j] = all_k0_const ? p_const_i : (int32_t)((int64_t)sp->pad_bins - (sp->k0 ? sp->k0[s] : 0));
        b_sp[j] = sp->data + (size_t)s * seg_stride;
    }

    const int64_t n_vec = (bn + 7) / 8;
    for (int64_t v = 0; v < n_vec; v++) {
        const int64_t base = v * 8;
        const int64_t l_max = (base + 8 <= bn) ? 8 : (bn - base);
        uint32_t o_all[16][8] __attribute__((aligned(32)));
        int32_t b_all[16][8] __attribute__((aligned(32)));
        int32_t ci_all[16][8] __attribute__((aligned(32)));
        __m256 e1r, e1i, e2r, e2i, e3r, e3i;
        __m256i vout_mask = _mm256_setzero_si256();
        __m256i vci_diff = _mm256_setzero_si256();

        /* Phase 1: compute all G bin offsets (and ci if need_col_phase) + exact OOB & col-change masks + seed e1/e2/e3. */
        {
            const __m256d vf0 = _mm256_load_pd(fb_c + base + 0), vf1 = _mm256_load_pd(fb_c + base + 4);
            const __m256d vfi0 = _mm256_load_pd(fi_c + base + 0), vfi1 = _mm256_load_pd(fi_c + base + 4);
            if (max_mode == 1) {
                const __m256d vfd0 = _mm256_load_pd(fdb_c + base + 0), vfd1 = _mm256_load_pd(fdb_c + base + 4);
                const __m256d vfdi0 = _mm256_load_pd(fdi_c + base + 0), vfdi1 = _mm256_load_pd(fdi_c + base + 4);
                __m256 d1_ph = reduce_neg_pd2_to_ps(
                    _mm256_fmadd_pd(c_d1fd, vfd0, _mm256_mul_pd(vh, vf0)),
                    _mm256_fmadd_pd(c_d1fd, vfd1, _mm256_mul_pd(vh, vf1)));
                avx2_sincos_cycles_ps(d1_ph, &e1i, &e1r);
                e2r = _mm256_load_ps(e_const_r + base);
                e2i = _mm256_load_ps(e_const_i + base);
                e3r = _mm256_setzero_ps(); e3i = _mm256_setzero_ps();
                __m256i vco = _mm256_setr_epi32((int32_t)col_off_b[base + 0], (int32_t)col_off_b[base + 1],
                                                (int32_t)col_off_b[base + 2], (int32_t)col_off_b[base + 3],
                                                (int32_t)col_off_b[base + 4], (int32_t)col_off_b[base + 5],
                                                (int32_t)col_off_b[base + 6], (int32_t)col_off_b[base + 7]);
                for (int32_t j = 0; j < G; j++) {
                    __m256d vt = _mm256_set1_pd(b_t[j]);
                    __m128i bl = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(vfdi0, vt, vfi0)));
                    __m128i bh = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(vfdi1, vt, vfi1)));
                    __m256i vb = _mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(bl), bh, 1),
                                                  _mm256_set1_epi32(b_p[j]));
                    vout_mask = _mm256_or_si256(vout_mask, _mm256_or_si256(vb, _mm256_sub_epi32(vrow_m1, vb)));
                    _mm256_store_si256((__m256i *)b_all[j], vb);
                    _mm256_store_si256((__m256i *)o_all[j], _mm256_add_epi32(vco, _mm256_slli_epi32(vb, 2)));
                }
            } else {
                const __m256d vfd0 = _mm256_load_pd(fdb_c + base + 0), vfd1 = _mm256_load_pd(fdb_c + base + 4);
                const __m256d vfdd0 = _mm256_load_pd(fddb_c + base + 0), vfdd1 = _mm256_load_pd(fddb_c + base + 4);
                const __m256d vfdi0 = _mm256_load_pd(fdi_c + base + 0), vfdi1 = _mm256_load_pd(fdi_c + base + 4);
                const __m256d vfddi0 = _mm256_load_pd(fddi_c + base + 0), vfddi1 = _mm256_load_pd(fddi_c + base + 4);
                __m256 d1_ph = reduce_neg_pd2_to_ps(
                    _mm256_fmadd_pd(c_d1fdd, vfdd0, _mm256_fmadd_pd(c_d1fd, vfd0, _mm256_mul_pd(vh, vf0))),
                    _mm256_fmadd_pd(c_d1fdd, vfdd1, _mm256_fmadd_pd(c_d1fd, vfd1, _mm256_mul_pd(vh, vf1))));
                __m256 d2_ph = reduce_neg_pd2_to_ps(
                    _mm256_fmadd_pd(c_d2fdd, vfdd0, _mm256_mul_pd(c_h2, vfd0)),
                    _mm256_fmadd_pd(c_d2fdd, vfdd1, _mm256_mul_pd(c_h2, vfd1)));
                avx2_sincos_cycles_ps_x2(d1_ph, d2_ph, &e1i, &e1r, &e2i, &e2r);
                e3r = _mm256_load_ps(e_const_r + base);
                e3i = _mm256_load_ps(e_const_i + base);
                if (!need_col_phase) {
                    __m256i vco = _mm256_setr_epi32((int32_t)col_off_b[base + 0], (int32_t)col_off_b[base + 1],
                                                    (int32_t)col_off_b[base + 2], (int32_t)col_off_b[base + 3],
                                                    (int32_t)col_off_b[base + 4], (int32_t)col_off_b[base + 5],
                                                    (int32_t)col_off_b[base + 6], (int32_t)col_off_b[base + 7]);
                    for (int32_t j = 0; j < G; j++) {
                        __m256d vt = _mm256_set1_pd(b_t[j]), vt2 = _mm256_set1_pd(b_t2[j]);
                        __m128i bl = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(vfddi0, vt2, _mm256_fmadd_pd(vfdi0, vt, vfi0))));
                        __m128i bh = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(vfddi1, vt2, _mm256_fmadd_pd(vfdi1, vt, vfi1))));
                        __m256i vb = _mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(bl), bh, 1),
                                                      _mm256_set1_epi32(b_p[j]));
                        vout_mask = _mm256_or_si256(vout_mask, _mm256_or_si256(vb, _mm256_sub_epi32(vrow_m1, vb)));
                        _mm256_store_si256((__m256i *)b_all[j], vb);
                        _mm256_store_si256((__m256i *)o_all[j], _mm256_add_epi32(vco, _mm256_slli_epi32(vb, 2)));
                    }
                } else {
                    __m256d fdc0 = _mm256_fmadd_pd(vfd0, vinv_dfd, vcol_off);
                    __m256d fdc1 = _mm256_fmadd_pd(vfd1, vinv_dfd, vcol_off);
                    __m256d fdd_id0 = _mm256_mul_pd(vfdd0, vinv_dfd);
                    __m256d fdd_id1 = _mm256_mul_pd(vfdd1, vinv_dfd);
                    __m256i vci0 = _mm256_setzero_si256();
                    for (int32_t j = 0; j < G; j++) {
                        __m256d vt = _mm256_set1_pd(b_t[j]), vt2 = _mm256_set1_pd(b_t2[j]);
                        __m128i bl = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(vfddi0, vt2, _mm256_fmadd_pd(vfdi0, vt, vfi0))));
                        __m128i bh = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_fmadd_pd(vfddi1, vt2, _mm256_fmadd_pd(vfdi1, vt, vfi1))));
                        __m256i vb = _mm256_add_epi32(_mm256_inserti128_si256(_mm256_castsi128_si256(bl), bh, 1),
                                                      _mm256_set1_epi32(b_p[j]));
                        vout_mask = _mm256_or_si256(vout_mask, _mm256_or_si256(vb, _mm256_sub_epi32(vrow_m1, vb)));
                        __m256d c0 = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdd_id0, vt, fdc0)), vzero_d), vcmax);
                        __m256d c1 = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(fdd_id1, vt, fdc1)), vzero_d), vcmax);
                        __m256i vci = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c0)), _mm256_cvttpd_epi32(c1), 1);
                        if (j == 0) vci0 = vci;
                        else vci_diff = _mm256_or_si256(vci_diff, _mm256_xor_si256(vci, vci0));
                        _mm256_store_si256((__m256i *)b_all[j], vb);
                        _mm256_store_si256((__m256i *)ci_all[j], vci);
                        _mm256_store_si256((__m256i *)o_all[j], _mm256_add_epi32(_mm256_mullo_epi32(vci, vcol_st), _mm256_slli_epi32(vb, 2)));
                    }
                }
            }
        }

        const int any_oob = (_mm256_movemask_ps(_mm256_castsi256_ps(vout_mask)) != 0);
        if (!any_oob && !blk_ok) continue;
        const int do_col_rot = apply_col_rot && (_mm256_testz_si256(vci_diff, vci_diff) == 0);

        /* Phase 2: register-resident recurrence + load8_fab_ps into L1D ar/ai/br/bi[G][8]. */
        float ar[16][8] __attribute__((aligned(32))), ai[16][8] __attribute__((aligned(32)));
        float br[16][8] __attribute__((aligned(32))), bi[16][8] __attribute__((aligned(32)));
        double Al[8], Bl[8], Cl[8];
        if (__builtin_expect(any_oob, 0)) {
            for (int l = 0; l < 8; l++) { Al[l] = 0.0; Bl[l] = 0.0; Cl[l] = 0.0; }
        }
        __m256 zr = _mm256_set1_ps(1.0f), zi = _mm256_setzero_ps();
        for (int32_t j = 0; j < G; j++) {
            const float *spj = b_sp[j];
            __m256 zar, zai, zbr, zbi;
            if (__builtin_expect(!any_oob, 1)) {
                const uint32_t *oj = o_all[j];
                load8_fab_ps(spj + oj[0], spj + oj[1], spj + oj[2], spj + oj[3],
                             spj + oj[4], spj + oj[5], spj + oj[6], spj + oj[7], &zar, &zai, &zbr, &zbi);
            } else {
                const float *ptrs[8];
                int32_t s = s0 + j;
                double As = sp->abc[(size_t)s * 3u + 0u];
                double Bs = sp->abc[(size_t)s * 3u + 1u];
                double Cs = sp->abc[(size_t)s * 3u + 2u];
                for (int l = 0; l < 8; l++) {
                    int32_t bj = b_all[j][l];
                    if ((uint32_t)bj < (uint32_t)row_len) {
                        ptrs[l] = spj + o_all[j][l];
                        Al[l] += As; Bl[l] += Bs; Cl[l] += Cs;
                    } else {
                        ptrs[l] = zero4;
                    }
                }
                load8_fab_ps(ptrs[0], ptrs[1], ptrs[2], ptrs[3],
                             ptrs[4], ptrs[5], ptrs[6], ptrs[7], &zar, &zai, &zbr, &zbi);
            }
            __m256 cr = zr, sr = zi;
            if (__builtin_expect(do_col_rot, 0)) {
                __m256i vci = _mm256_load_si256((const __m256i *)ci_all[j]);
                __m256 cfr = _mm256_i32gather_ps(col_cr_f, vci, 4);
                __m256 cfi = _mm256_i32gather_ps(col_sr_f, vci, 4);
                cr = cmulr_ps(zr, zi, cfr, cfi);
                sr = cmuli_ps(zr, zi, cfr, cfi);
            }
            if (j == 0 && !do_col_rot) {
                _mm256_store_ps(ar[0], zar); _mm256_store_ps(ai[0], zai);
                _mm256_store_ps(br[0], zbr); _mm256_store_ps(bi[0], zbi);
                zr = e1r; zi = e1i;
                __m256 ne1r = cmulr_ps(e1r, e1i, e2r, e2i); e1i = cmuli_ps(e1r, e1i, e2r, e2i); e1r = ne1r;
                if (max_mode == 2) {
                    __m256 ne2r = cmulr_ps(e2r, e2i, e3r, e3i); e2i = cmuli_ps(e2r, e2i, e3r, e3i); e2r = ne2r;
                }
            } else {
                _mm256_store_ps(ar[j], cmulr_ps(zar, zai, cr, sr));
                _mm256_store_ps(ai[j], cmuli_ps(zar, zai, cr, sr));
                _mm256_store_ps(br[j], cmulr_ps(zbr, zbi, cr, sr));
                _mm256_store_ps(bi[j], cmuli_ps(zbr, zbi, cr, sr));
                if (j + 1 < G) {
                    __m256 nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
                    __m256 ne1r = cmulr_ps(e1r, e1i, e2r, e2i); e1i = cmuli_ps(e1r, e1i, e2r, e2i); e1r = ne1r;
                    if (max_mode == 2) {
                        __m256 ne2r = cmulr_ps(e2r, e2i, e3r, e3i); e2i = cmuli_ps(e2r, e2i, e3r, e3i); e2r = ne2r;
                    }
                }
            }
        }

        /* Phase 3 + 4: L1D register-resident zero-padded DIF FFT + vectorized fp64 2F + contiguous lookup. */
        float oa_r[32][8] __attribute__((aligned(32))), oa_i[32][8] __attribute__((aligned(32)));
        float ob_r[32][8] __attribute__((aligned(32))), ob_i[32][8] __attribute__((aligned(32)));
        if (N_fft == 16) {
            xfft_zp_g8_n16_8blk(ar, ai, oa_r, oa_i);
            xfft_zp_g8_n16_8blk(br, bi, ob_r, ob_i);
        } else {
            xfft_zp_g16_n32_8blk(ar, ai, tw_r, tw_i, oa_r, oa_i);
            xfft_zp_g16_n32_8blk(br, bi, tw_r, tw_i, ob_r, ob_i);
        }
        if (__builtin_expect(!any_oob, 1)) {
            fft_calls += 2u * (uint64_t)l_max;
            float p2f[32][8] __attribute__((aligned(32)));
            for (int32_t m = 0; m < N_fft; m++) {
                __m256d far0 = _mm256_cvtps_pd(_mm_load_ps(oa_r[m] + 0)), far1 = _mm256_cvtps_pd(_mm_load_ps(oa_r[m] + 4));
                __m256d fai0 = _mm256_cvtps_pd(_mm_load_ps(oa_i[m] + 0)), fai1 = _mm256_cvtps_pd(_mm_load_ps(oa_i[m] + 4));
                __m256d fbr0 = _mm256_cvtps_pd(_mm_load_ps(ob_r[m] + 0)), fbr1 = _mm256_cvtps_pd(_mm_load_ps(ob_r[m] + 4));
                __m256d fbi0 = _mm256_cvtps_pd(_mm_load_ps(ob_i[m] + 0)), fbi1 = _mm256_cvtps_pd(_mm_load_ps(ob_i[m] + 4));
                __m256d s0d = _mm256_fmadd_pd(vcCg, _mm256_fmadd_pd(far0, fbr0, _mm256_mul_pd(fai0, fbi0)),
                              _mm256_fmadd_pd(vcAg, _mm256_fmadd_pd(fbr0, fbr0, _mm256_mul_pd(fbi0, fbi0)),
                                              _mm256_mul_pd(vcBg, _mm256_fmadd_pd(far0, far0, _mm256_mul_pd(fai0, fai0)))));
                __m256d s1d = _mm256_fmadd_pd(vcCg, _mm256_fmadd_pd(far1, fbr1, _mm256_mul_pd(fai1, fbi1)),
                              _mm256_fmadd_pd(vcAg, _mm256_fmadd_pd(fbr1, fbr1, _mm256_mul_pd(fbi1, fbi1)),
                                              _mm256_mul_pd(vcBg, _mm256_fmadd_pd(far1, far1, _mm256_mul_pd(fai1, fai1)))));
                _mm_store_ps(p2f[m] + 0, _mm256_cvtpd_ps(s0d));
                _mm_store_ps(p2f[m] + 4, _mm256_cvtpd_ps(s1d));
            }
            for (int64_t l = 0; l < l_max; l++) {
                int64_t a_idx = blk_start[b0 + base + l], e_idx = blk_start[b0 + base + l + 1];
                for (int64_t k = a_idx; k < e_idx; k++) {
                    stat_b[k - k_lo] += p2f[kid_km[k]][l];
                }
            }
        } else {
            for (int64_t l = 0; l < l_max; l++) {
                double A = Al[l], B = Bl[l], C = Cl[l];
                double D = A * B - C * C;
                if (D <= 1.0e-12 * (A * B + 1.0e-300)) continue;
                fft_calls += 2u;
                const double invD2 = 2.0 / D;
                const double cB = B * invD2, cA = A * invD2, cC = -2.0 * C * invD2;
                int64_t a_idx = blk_start[b0 + base + l], e_idx = blk_start[b0 + base + l + 1];
                for (int64_t k = a_idx; k < e_idx; k++) {
                    int32_t km = kid_km[k];
                    double far = oa_r[km][l], fai = oa_i[km][l];
                    double fbr = ob_r[km][l], fbi = ob_i[km][l];
                    stat_b[k - k_lo] += (float)(cB * (far * far + fai * fai) +
                                                cA * (fbr * fbr + fbi * fbi) +
                                                cC * (far * fbr + fai * fbi));
                }
            }
        }
    }
    return fft_calls;
}

/* Vectorized & segment-outer cache-blocked AVX2 COH_SEGCOMB/xfft evaluator (EXACT class).
 * - Singleton off-grid blocks (all blocks have 1 child and !use_fft_grid) route directly to
 *   eval_list_rec_avx2_blk with identical counters.
 * - Multi-child blocks (both on-grid FFTW and off-grid Lemma H6) are batched segment-outer in L2
 *   using 8-wide AVX2 octant sincos + fp32 recurrence, eliminating L3 thrashing and scalar libm calls;
 *   off-grid children within each block are evaluated 8-wide in AVX2 from L1D va/vb arrays.
 * - Original scalar eval_list_xfft remains callable via spec->impl == 1 and VN_BACKEND_SCALAR. */
static vn_status eval_list_xfft_avx2(const vn_segspectra *sp, const vn_col_lookup *col_lk, const double *col_cr,
                                     const double *col_sr, int32_t s_start, int32_t N, int32_t G, double m2,
                                     double inv_df, const int *blk_unif, const double *blk_h,
                                     const vn_templates *tpl, float *stat, vn_counters *cnt) {
    static const float zero4[4] = {0.0f, 0.0f, 0.0f, 0.0f};
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t col_stride = (size_t)sp->stride * 4u;
    const size_t seg_stride = (size_t)sp->n_col * col_stride;
    const size_t det_stride = (size_t)sp->n_seg * seg_stride;
    const int32_t n_det = sp->n_det_out;
    const int32_t n_col = sp->n_col;
    const double w_blk = 1.0 / (2.0 * (double)sp->P * sp->T_seg);
    const double inv_w = 1.0 / w_blk;

    /* Compact zero-copy fast path when all templates share (fd, fdd) and span <= 65536 half-bin blocks:
     * computes half-bin IDs once in 4-wide AVX2, avoids 40-byte vn_xfft_item buffers, early-exits bucket
     * insertion sort as soon as off-grid is proven, and routes off-grid Lemma H6 calls to eval_list_rec_avx2_blk. */
    int same_fdfdd = 1;
    double fd0_all = tpl->lam[1][0], fdd0_all = tpl->lam[2][0];
    const int64_t b0_ref = (int64_t)floor(tpl->lam[0][0] * inv_w);
    int64_t blk_min = b0_ref;
    int64_t blk_max = b0_ref;
    size_t xsz_d = (tpl->n <= 0x7FFFFFFFLL) ? VN_ROUND_UP((size_t)tpl->n * sizeof(double), 64u) : 0u;
    size_t xsz_i = (tpl->n <= 0x7FFFFFFFLL) ? VN_ROUND_UP((size_t)tpl->n * sizeof(int32_t), 64u) : 0u;
    int xfft_tls = 0;
    unsigned char *xfft_slab = (tpl->n <= 0x7FFFFFFFLL)
        ? seg_tls_acquire(&g_seg_tls_xfft, 2u * xsz_d + 3u * xsz_i, (1u << 20), &xfft_tls) : NULL;
    int32_t *bids_rel = xfft_slab ? (int32_t *)(xfft_slab + 2u * xsz_d) : NULL;
    int bids_ok = (bids_rel != NULL);
    {
        const double *f_arr = tpl->lam[0], *fd_arr = tpl->lam[1], *fdd_arr = tpl->lam[2];
        const __m256d vinv_w = _mm256_set1_pd(inv_w);
        const __m256d vfd0 = _mm256_set1_pd(fd0_all);
        const __m256d vfdd0 = _mm256_set1_pd(fdd0_all);
        const __m256d vb0 = _mm256_set1_pd((double)b0_ref);
        const __m256d vlim_lo = _mm256_set1_pd(-65536.0);
        const __m256d vlim_hi = _mm256_set1_pd(65536.0);
        int64_t i = 0;
        if (bids_ok) {
            for (; i + 4 <= tpl->n; i += 4) {
                __m256d vf = _mm256_loadu_pd(f_arr + i);
                __m256d vfd = _mm256_loadu_pd(fd_arr + i);
                __m256d vfdd = _mm256_loadu_pd(fdd_arr + i);
                int neq = _mm256_movemask_pd(_mm256_or_pd(_mm256_cmp_pd(vfd, vfd0, _CMP_NEQ_UQ),
                                                          _mm256_cmp_pd(vfdd, vfdd0, _CMP_NEQ_UQ)));
                if (__builtin_expect(neq != 0, 0)) { same_fdfdd = 0; bids_ok = 0; break; }
                __m256d vd = _mm256_sub_pd(_mm256_floor_pd(_mm256_mul_pd(vf, vinv_w)), vb0);
                int oor = _mm256_movemask_pd(_mm256_or_pd(_mm256_cmp_pd(vd, vlim_lo, _CMP_LT_OQ),
                                                          _mm256_cmp_pd(vd, vlim_hi, _CMP_GT_OQ)));
                if (__builtin_expect(oor != 0, 0)) { bids_ok = 0; break; }
                int32_t d4[4];
                _mm_storeu_si128((__m128i *)d4, _mm256_cvttpd_epi32(vd));
                for (int j = 0; j < 4; j++) {
                    bids_rel[i + j] = d4[j];
                    int64_t bid = b0_ref + (int64_t)d4[j];
                    if (bid < blk_min) blk_min = bid;
                    if (bid > blk_max) blk_max = bid;
                }
            }
        }
        for (; i < tpl->n; i++) {
            double f_i = f_arr[i];
            int64_t bid = (int64_t)floor(f_i * inv_w);
            if (fd_arr[i] != fd0_all || fdd_arr[i] != fdd0_all) same_fdfdd = 0;
            if (bid < blk_min) blk_min = bid;
            if (bid > blk_max) blk_max = bid;
            if (bids_ok) {
                int64_t dr = bid - b0_ref;
                if (dr < -65536 || dr > 65536) bids_ok = 0;
                else bids_rel[i] = (int32_t)dr;
            }
        }
    }

    int all_unif_pre = 1;
    double h_common_pre = (N > 0 && G > 1) ? blk_h[0] : sp->T_seg;
    for (int32_t g = 0; g < N; g++) {
        if (!blk_unif[g] || (G > 1 && fabs(blk_h[g] - h_common_pre) > fabs(h_common_pre) * 1.0e-8 + 1.0e-12))
            all_unif_pre = 0;
    }
    if (h_common_pre <= 0.0) h_common_pre = sp->T_seg;

    if (same_fdfdd && xfft_slab && (blk_max - blk_min) >= 0 && (blk_max - blk_min) <= 65536 && tpl->n <= 0x7FFFFFFFLL) {
        const int32_t b_shift = (int32_t)(b0_ref - blk_min);
        int64_t R = (blk_max - blk_min) + 1;
        size_t sz_r1 = VN_ROUND_UP((size_t)(R + 1) * sizeof(int32_t), 64u);
        int xb_tls = 0;
        unsigned char *xb_buf = seg_tls_acquire(&g_seg_tls_gsort, 3u * sz_r1, 1u << 20, &xb_tls);
        double *s_f = (double *)(xfft_slab);
        double *s_fb = (double *)(xfft_slab + xsz_d);
        int32_t *s_orig = (int32_t *)(xfft_slab + 2u * xsz_d + xsz_i);
        float *s_stat = (float *)(xfft_slab + 2u * xsz_d + 2u * xsz_i);
        if (!xb_buf) {
            if (!xfft_tls) free(xfft_slab);
            return VN_ENOMEM;
        }
        int32_t *cnt_b = (int32_t *)xb_buf;
        int32_t *pos_b = (int32_t *)(xb_buf + sz_r1);
        int32_t *b_start = (int32_t *)(xb_buf + 2u * sz_r1);
        memset(cnt_b, 0, (size_t)R * sizeof(int32_t));
        if (bids_ok) {
            for (int64_t i = 0; i < tpl->n; i++) cnt_b[bids_rel[i] + b_shift]++;
        } else {
            for (int64_t i = 0; i < tpl->n; i++) cnt_b[(int64_t)floor(tpl->lam[0][i] * inv_w) - blk_min]++;
        }
        int32_t acc = 0;
        int64_t n_blocks_fast = 0;
        for (int64_t r = 0; r < R; r++) {
            pos_b[r] = acc;
            if (cnt_b[r] > 0) n_blocks_fast++;
            acc += cnt_b[r];
        }
        pos_b[R] = acc;
        int64_t bc = 0;
        for (int64_t r = 0; r < R; r++) if (cnt_b[r] > 0) b_start[bc++] = pos_b[r];
        b_start[n_blocks_fast] = (int32_t)tpl->n;
        if (bids_ok) {
            const double *f_arr = tpl->lam[0];
            for (int64_t i = 0; i < tpl->n; i++) {
                int32_t p = pos_b[bids_rel[i] + b_shift]++;
                s_f[p] = f_arr[i];
                s_orig[p] = (int32_t)i;
            }
        } else {
            const double *f_arr = tpl->lam[0];
            for (int64_t i = 0; i < tpl->n; i++) {
                double f_i = f_arr[i];
                int64_t r = (int64_t)floor(f_i * inv_w) - blk_min;
                int32_t p = pos_b[r]++;
                s_f[p] = f_i;
                s_orig[p] = (int32_t)i;
            }
        }

        /* Check if on-grid FFTW applies (100% exact) while computing bucket midpoints s_fb[] in the same pass.
         * Once df_min proves n_cand > 65536 (off-grid), skip insertion sort on all remaining buckets. */
        int fast_on_grid = 0;
        if (all_unif_pre && G >= 2) {
            double df_min = 0.0;
            const double df_min_cutoff = 1.0 / (65536.5 * h_common_pre);
            int can_be_grid = 1;
            int all_buckets_small = 1;
            for (int64_t b = 0; b < n_blocks_fast; b++) {
                int32_t lo = b_start[b], hi = b_start[b + 1];
                if (hi - lo <= 1) {
                    s_fb[lo] = s_f[lo];
                    continue;
                }
                if (can_be_grid) {
                    if (hi - lo > 64) { all_buckets_small = 0; break; }
                    for (int32_t i = lo + 1; i < hi; i++) {
                        double kf = s_f[i]; int32_t ko = s_orig[i];
                        int32_t j = i - 1;
                        while (j >= lo && (s_f[j] > kf || (s_f[j] == kf && s_orig[j] > ko))) {
                            s_f[j + 1] = s_f[j]; s_orig[j + 1] = s_orig[j]; j--;
                        }
                        s_f[j + 1] = kf; s_orig[j + 1] = ko;
                    }
                    for (int32_t k = lo + 1; k < hi; k++) {
                        double d = s_f[k] - s_f[k - 1];
                        if (d > 1.0e-15 && (df_min == 0.0 || d < df_min)) df_min = d;
                    }
                    if (df_min > 0.0 && df_min < df_min_cutoff) can_be_grid = 0;
                    double f_b = 0.5 * (s_f[lo] + s_f[hi - 1]);
                    for (int32_t k = lo; k < hi; k++) s_fb[k] = f_b;
                } else {
                    double fmin = s_f[lo], fmax = s_f[lo];
                    for (int32_t k = lo + 1; k < hi; k++) {
                        double fk = s_f[k];
                        if (fk < fmin) fmin = fk;
                        if (fk > fmax) fmax = fk;
                    }
                    double f_b = 0.5 * (fmin + fmax);
                    for (int32_t k = lo; k < hi; k++) s_fb[k] = f_b;
                }
            }
            if (!all_buckets_small) {
                fast_on_grid = 1; /* Fall through to full on-grid path below */
            } else if (can_be_grid && df_min > 0.0) {
                double n_est = 1.0 / (df_min * h_common_pre);
                int64_t n_cand = (int64_t)floor(n_est + 0.5);
                if (n_cand >= G && n_cand <= 65536 && vn_fft_class(n_cand) >= 0 &&
                    fabs(n_est - (double)n_cand) <= 1.0e-5 * (double)n_cand) {
                    int grid_ok = 1;
                    double scale = (double)n_cand * h_common_pre;
                    for (int64_t b = 0; b < n_blocks_fast && grid_ok; b++) {
                        double f_b = s_f[b_start[b]];
                        for (int32_t k = b_start[b]; k < b_start[b + 1]; k++) {
                            double m = (s_f[k] - f_b) * scale;
                            if (fabs(m - floor(m + 0.5)) > 1.0e-4) { grid_ok = 0; break; }
                        }
                    }
                    if (grid_ok) fast_on_grid = 1;
                }
            }
        } else {
            for (int64_t b = 0; b < n_blocks_fast; b++) {
                int32_t a_idx = b_start[b], e_idx = b_start[b + 1];
                double fmin = s_f[a_idx], fmax = s_f[a_idx];
                for (int32_t k = a_idx + 1; k < e_idx; k++) {
                    if (s_f[k] < fmin) fmin = s_f[k];
                    if (s_f[k] > fmax) fmax = s_f[k];
                }
                double f_b = 0.5 * (fmin + fmax);
                for (int32_t k = a_idx; k < e_idx; k++) s_fb[k] = f_b;
            }
        }

        /* Release g_seg_tls_gsort before eval_list_rec_avx2_blk so it can freely reuse g_seg_tls_gsort. */
        if (!xb_tls) { free(xb_buf); xb_buf = NULL; }
        if (!fast_on_grid) {
            int32_t M_act_f = 0;
            for (int32_t s = s_start; s < s_start + N * G; s++) {
                if (!sp->seg_active || sp->seg_active[s]) M_act_f++;
            }
            vn_templates t_sorted;
            memset(&t_sorted, 0, sizeof t_sorted);
            t_sorted.n = tpl->n;
            t_sorted.lam[0] = s_f;
            t_sorted.lam[1] = tpl->lam[1];
            t_sorted.lam[2] = tpl->lam[2];
            vn_status st = eval_list_rec_avx2_blk(sp, col_lk, col_cr, col_sr, s_start, N, G, m2, inv_df,
                                                  blk_unif, blk_h, &t_sorted, s_fb, s_stat, 1);
            if (st == VN_OK) {
                for (int64_t k = 0; k < tpl->n; k++) stat[s_orig[k]] = s_stat[k];
            }
            if (!xfft_tls) free(xfft_slab);
            if (st != VN_OK) return st;
            uint64_t total_active_terms = (uint64_t)n_blocks_fast * (uint64_t)M_act_f;
            vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
            vn_count(cnt, VN_U_CHILD_TERM, total_active_terms);
            vn_count(cnt, VN_U_SEGCOMB_FLOP,
                     total_active_terms * 52u + (uint64_t)n_blocks_fast * 300u + (uint64_t)tpl->n * (8u * (uint64_t)N + 20u));
            return VN_OK;
        }
    }
    if (!xfft_tls) free(xfft_slab);

    vn_xfft_item *items = (vn_xfft_item *)malloc((size_t)tpl->n * sizeof *items);
    if (!items) return VN_ENOMEM;
    for (int64_t i = 0; i < tpl->n; i++) {
        double f_i = tpl->lam[0][i], fd_i = tpl->lam[1][i], fdd_i = tpl->lam[2][i];
        int64_t bid = (int64_t)floor(f_i * inv_w);
        items[i].fd = fd_i;
        items[i].fdd = fdd_i;
        items[i].f = f_i;
        items[i].blk_id = bid;
        items[i].orig_idx = i;
    }

    int64_t n_blocks = 0;
    int64_t *blk_start = NULL;
    if (same_fdfdd && (blk_max - blk_min) >= 0 && (blk_max - blk_min) <= 65536) {
        /* O(n) counting sort by blk_id + in-bucket insertion sort by f (replaces O(n log n) qsort). */
        int64_t R = (blk_max - blk_min) + 1;
        int64_t *cnt_b = (int64_t *)calloc((size_t)R, sizeof(int64_t));
        int64_t *pos_b = (int64_t *)malloc((size_t)(R + 1) * sizeof(int64_t));
        vn_xfft_item *sorted = (vn_xfft_item *)malloc((size_t)tpl->n * sizeof *sorted);
        if (!cnt_b || !pos_b || !sorted) {
            free(cnt_b); free(pos_b); free(sorted); free(items);
            return VN_ENOMEM;
        }
        for (int64_t i = 0; i < tpl->n; i++) cnt_b[items[i].blk_id - blk_min]++;
        int64_t acc = 0;
        for (int64_t r = 0; r < R; r++) {
            pos_b[r] = acc;
            if (cnt_b[r] > 0) n_blocks++;
            acc += cnt_b[r];
        }
        pos_b[R] = acc;
        blk_start = (int64_t *)malloc((size_t)(n_blocks + 1) * sizeof(int64_t));
        if (!blk_start) {
            free(cnt_b); free(pos_b); free(sorted); free(items);
            return VN_ENOMEM;
        }
        int64_t bc = 0;
        for (int64_t r = 0; r < R; r++) {
            if (cnt_b[r] > 0) blk_start[bc++] = pos_b[r];
        }
        blk_start[n_blocks] = tpl->n;
        for (int64_t i = 0; i < tpl->n; i++) {
            int64_t r = items[i].blk_id - blk_min;
            sorted[pos_b[r]++] = items[i];
        }
        free(cnt_b);
        free(pos_b);
        free(items);
        items = sorted;
        /* Sort small buckets by f (then orig_idx) via inline insertion sort (no indirect calls). */
        for (int64_t b = 0; b < n_blocks; b++) {
            int64_t lo = blk_start[b], hi = blk_start[b + 1];
            if (hi - lo <= 1) continue;
            if (hi - lo <= 64) {
                for (int64_t i = lo + 1; i < hi; i++) {
                    vn_xfft_item key = items[i];
                    int64_t j = i - 1;
                    while (j >= lo && (items[j].f > key.f || (items[j].f == key.f && items[j].orig_idx > key.orig_idx))) {
                        items[j + 1] = items[j];
                        j--;
                    }
                    items[j + 1] = key;
                }
            } else {
                qsort(items + lo, (size_t)(hi - lo), sizeof *items, cmp_xfft_item);
            }
        }
    } else if (tpl->n <= 0x7FFFFFFFLL) {
        /* O(n) hash-table grouping by exact (fd, fdd) bits (replaces O(n log n) 40-byte qsort / cmp_xfft_item).
         * Preserves c0-ascending input order from children.c so each class is already sorted by (blk_id, f)! */
        typedef struct { uint64_t ufd, ufdd; int32_t hd, tl, cnt; } xcls_rec;
        int64_t H = 64;
        while (H < tpl->n * 2) H <<= 1;
        uint32_t hmask = (uint32_t)(H - 1);
        uint64_t *ht = (uint64_t *)calloc((size_t)H, sizeof(uint64_t));
        xcls_rec *crec = (xcls_rec *)malloc((size_t)tpl->n * sizeof(xcls_rec));
        int32_t *next_ix = (int32_t *)malloc((size_t)tpl->n * sizeof(int32_t));
        vn_xfft_item *sorted = (vn_xfft_item *)malloc((size_t)tpl->n * sizeof *sorted);
        int64_t *bs_tmp = (int64_t *)malloc((size_t)(tpl->n + 1) * sizeof(int64_t));
        if (!ht || !crec || !next_ix || !sorted || !bs_tmp) {
            free(ht); free(crec); free(next_ix); free(sorted); free(bs_tmp);
            free(items);
            return VN_ENOMEM;
        }
        int32_t n_cls = 0;
        for (int64_t i = 0; i < tpl->n; i++) {
            uint64_t u1 = 0, u2 = 0;
            memcpy(&u1, &items[i].fd, 8);
            memcpy(&u2, &items[i].fdd, 8);
            if ((u1 << 1) == 0ull) u1 = 0ull;
            if ((u2 << 1) == 0ull) u2 = 0ull;
            uint64_t hv = (u1 * 0x9E3779B97F4A7C15ull) ^ (u2 * 0xBF58476D1CE4E5B9ull);
            hv ^= hv >> 33;
            uint64_t tag = hv & 0xFFFFFFFF00000000ull;
            uint32_t pos = (uint32_t)hv & hmask;
            int32_t cid;
            for (;;) {
                uint64_t sl = ht[pos];
                if (sl == 0ull) {
                    cid = n_cls++;
                    ht[pos] = tag | (uint64_t)(uint32_t)(cid + 1);
                    crec[cid].ufd = u1;
                    crec[cid].ufdd = u2;
                    crec[cid].hd = (int32_t)i;
                    crec[cid].tl = (int32_t)i;
                    crec[cid].cnt = 1;
                    next_ix[i] = -1;
                    goto xcls_ins_done;
                }
                if ((sl & 0xFFFFFFFF00000000ull) == tag) {
                    cid = (int32_t)((uint32_t)sl) - 1;
                    if (crec[cid].ufd == u1 && crec[cid].ufdd == u2) break;
                }
                pos = (pos + 1u) & hmask;
            }
            next_ix[crec[cid].tl] = (int32_t)i;
            crec[cid].tl = (int32_t)i;
            next_ix[i] = -1;
            crec[cid].cnt++;
        xcls_ins_done:;
        }
        free(ht);

        int64_t w = 0;
        int64_t bc = 0;
        for (int32_t c = 0; c < n_cls; c++) {
            int64_t c_lo = w;
            int32_t cur = crec[c].hd;
            int is_ord = 1;
            int64_t prev_bid = 0;
            double prev_f = -1e300;
            int first = 1;
            while (cur >= 0) {
                vn_xfft_item it = items[cur];
                if (!first) {
                    if (it.blk_id < prev_bid || (it.blk_id == prev_bid && it.f < prev_f)) is_ord = 0;
                }
                first = 0;
                prev_bid = it.blk_id;
                prev_f = it.f;
                sorted[w++] = it;
                cur = next_ix[cur];
            }
            int64_t c_hi = w;
            if (!is_ord) {
                if (c_hi - c_lo <= 64) {
                    for (int64_t i = c_lo + 1; i < c_hi; i++) {
                        vn_xfft_item key = sorted[i];
                        int64_t j = i - 1;
                        while (j >= c_lo && (sorted[j].blk_id > key.blk_id ||
                               (sorted[j].blk_id == key.blk_id && (sorted[j].f > key.f ||
                               (sorted[j].f == key.f && sorted[j].orig_idx > key.orig_idx))))) {
                            sorted[j + 1] = sorted[j];
                            j--;
                        }
                        sorted[j + 1] = key;
                    }
                } else {
                    qsort(sorted + c_lo, (size_t)(c_hi - c_lo), sizeof *sorted, cmp_xfft_item);
                }
            }
            for (int64_t i = c_lo; i < c_hi; i++) {
                if (i == c_lo || sorted[i].blk_id != sorted[i - 1].blk_id) {
                    bs_tmp[bc++] = i;
                }
            }
        }
        bs_tmp[bc] = tpl->n;
        n_blocks = bc;
        free(crec);
        free(next_ix);
        free(items);
        items = sorted;
        blk_start = bs_tmp;
    } else {
        qsort(items, (size_t)tpl->n, sizeof *items, cmp_xfft_item);
        for (int64_t i = 0; i < tpl->n; i++) {
            if (i == 0 || items[i].fd != items[i - 1].fd || items[i].fdd != items[i - 1].fdd ||
                items[i].blk_id != items[i - 1].blk_id) {
                n_blocks++;
            }
        }
        blk_start = (int64_t *)malloc((size_t)(n_blocks + 1) * sizeof(int64_t));
        if (!blk_start) {
            free(items);
            return VN_ENOMEM;
        }
        int64_t bc = 0;
        for (int64_t i = 0; i < tpl->n; i++) {
            if (i == 0 || items[i].fd != items[i - 1].fd || items[i].fdd != items[i - 1].fdd ||
                items[i].blk_id != items[i - 1].blk_id) {
                blk_start[bc++] = i;
            }
        }
        blk_start[n_blocks] = tpl->n;
    }

    int all_unif = 1;
    double h_common = (N > 0 && G > 1) ? blk_h[0] : sp->T_seg;
    for (int32_t g = 0; g < N; g++) {
        if (!blk_unif[g] || (G > 1 && fabs(blk_h[g] - h_common) > fabs(h_common) * 1.0e-8 + 1.0e-12)) all_unif = 0;
    }
    if (h_common <= 0.0) h_common = sp->T_seg;

    int32_t N_fft = 1;
    while (N_fft < G) N_fft <<= 1;
    int use_fft_grid = 0;
    if (all_unif && G >= 2) {
        double df_min = 0.0;
        for (int64_t b = 0; b < n_blocks; b++) {
            for (int64_t k = blk_start[b] + 1; k < blk_start[b + 1]; k++) {
                double d = items[k].f - items[k - 1].f;
                if (d > 1.0e-15 && (df_min == 0.0 || d < df_min)) df_min = d;
            }
        }
        if (df_min > 0.0) {
            double n_est = 1.0 / (df_min * h_common);
            int64_t n_cand = (int64_t)floor(n_est + 0.5);
            if (n_cand >= G && n_cand <= 65536 && vn_fft_class(n_cand) >= 0 &&
                fabs(n_est - (double)n_cand) <= 1.0e-5 * (double)n_cand) {
                int grid_ok = 1;
                double scale = (double)n_cand * h_common;
                for (int64_t b = 0; b < n_blocks && grid_ok; b++) {
                    double f_b = items[blk_start[b]].f;
                    for (int64_t k = blk_start[b]; k < blk_start[b + 1]; k++) {
                        double m = (items[k].f - f_b) * scale;
                        if (fabs(m - floor(m + 0.5)) > 1.0e-4) {
                            grid_ok = 0;
                            break;
                        }
                    }
                }
                if (grid_ok) {
                    N_fft = (int32_t)n_cand;
                    use_fft_grid = 1;
                }
            }
        }
    }

    int32_t M_act = 0;
    int all_active = 1;
    for (int32_t s = s_start; s < s_start + N * G; s++) {
        if (!sp->seg_active || sp->seg_active[s]) M_act++;
        else all_active = 0;
    }

    /* Fast Path 1: ALL off-grid blocks (!use_fft_grid) — algebraically identical to eval_list_rec_avx2_blk
     * using each child's own f_k for phase and its block anchor f_b for bin lookup (Lemma H6)!
     * Children are evaluated in block-sorted order so siblings sharing f_b hit the exact same L1D cache lines,
     * with full 4-segment register blocking, zero va/vb scratch, and 1 final scatter into stat[]. */
    if (!use_fft_grid) {
        double *s_f = (double *)malloc((size_t)tpl->n * 4u * sizeof(double));
        float *s_stat = (float *)malloc((size_t)tpl->n * sizeof(float));
        if (!s_f || !s_stat) {
            free(s_f); free(s_stat); free(blk_start); free(items);
            return VN_ENOMEM;
        }
        double *s_fb = s_f + tpl->n;
        double *s_fd = s_fb + tpl->n;
        double *s_fdd = s_fd + tpl->n;
        for (int64_t b = 0; b < n_blocks; b++) {
            int64_t a_idx = blk_start[b], e_idx = blk_start[b + 1];
            double f_b = 0.5 * (items[a_idx].f + items[e_idx - 1].f);
            for (int64_t k = a_idx; k < e_idx; k++) {
                s_f[k] = items[k].f;
                s_fb[k] = f_b;
                s_fd[k] = items[k].fd;
                s_fdd[k] = items[k].fdd;
            }
        }
        vn_templates t_sorted;
        memset(&t_sorted, 0, sizeof t_sorted);
        t_sorted.n = tpl->n;
        t_sorted.lam[0] = s_f;
        t_sorted.lam[1] = s_fd;
        t_sorted.lam[2] = s_fdd;
        vn_status st = eval_list_rec_avx2_blk(sp, col_lk, col_cr, col_sr, s_start, N, G, m2, inv_df,
                                              blk_unif, blk_h, &t_sorted, s_fb, s_stat, 1);
        if (st == VN_OK) {
            for (int64_t k = 0; k < tpl->n; k++) stat[items[k].orig_idx] = s_stat[k];
        }
        free(s_f); free(s_stat); free(blk_start); free(items);
        if (st != VN_OK) return st;
        uint64_t total_active_terms = (uint64_t)n_blocks * (uint64_t)M_act;
        vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
        vn_count(cnt, VN_U_CHILD_TERM, total_active_terms);
        vn_count(cnt, VN_U_SEGCOMB_FLOP,
                 total_active_terms * 52u + (uint64_t)n_blocks * 300u + (uint64_t)tpl->n * (8u * (uint64_t)N + 20u));
        return VN_OK;
    }

    const int use_avx2_fft = use_fft_grid && (N_fft >= 2) && (N_fft <= 256) && ((N_fft & (N_fft - 1)) == 0);
    float tw_r[256], tw_i[256];
    int32_t bitrev[256];
    if (use_avx2_fft) {
        for (int32_t j = 0; j < N_fft; j++) {
            int32_t r = 0, x = j;
            for (int32_t b = N_fft >> 1; b > 0; b >>= 1) { r = (r << 1) | (x & 1); x >>= 1; }
            bitrev[j] = r;
            double ang = -2.0 * M_PI * (double)j / (double)N_fft;
            tw_r[j] = (float)cos(ang);
            tw_i[j] = (float)sin(ang);
        }
    }
#ifdef VN_HAVE_FFTW
    fftwf_plan plan = NULL;
    if (use_fft_grid && !use_avx2_fft) {
        fftwf_complex *tmp_in = (fftwf_complex *)fftwf_malloc((size_t)N_fft * sizeof(fftwf_complex));
        fftwf_complex *tmp_out = (fftwf_complex *)fftwf_malloc((size_t)N_fft * sizeof(fftwf_complex));
        if (!tmp_in || !tmp_out) {
            fftwf_free(tmp_in);
            fftwf_free(tmp_out);
            free(blk_start);
            free(items);
            return VN_ENOMEM;
        }
        #pragma omp critical(vn_fftw_plan)
        {
            /* Process-wide wisdom (if loaded) turns this ESTIMATE request into its PATIENT plan; the
             * problem is recorded for the wisdom generator. Do NOT acquire vn_x_fftw_lock here:
             * In a tile pool exec.c already holds the (non-recursive) planner mutex around the whole xfft
             * combine_list (lock_xfft), so taking it again self-deadlocked; outside a tile pool this region is
             * serialised by the omp critical as on main (test_combine: xfft under the planner lock). */
            (void)vn_x_fftw_wisdom_has_locked(N_fft, FFTW_FORWARD, 0, 0u);
            plan = fftwf_plan_dft_1d(N_fft, tmp_in, tmp_out, FFTW_FORWARD, FFTW_ESTIMATE);
        }
        fftwf_free(tmp_in);
        fftwf_free(tmp_out);
    }
#endif

    float *col_cr_f = (float *)malloc((size_t)n_col * sizeof(float));
    float *col_sr_f = (float *)malloc((size_t)n_col * sizeof(float));
    if (!col_cr_f || !col_sr_f) {
        free(col_cr_f); free(col_sr_f);
#ifdef VN_HAVE_FFTW
        if (plan) {
            #pragma omp critical(vn_fftw_plan)
            fftwf_destroy_plan(plan);
        }
#endif
        free(blk_start); free(items);
        return VN_ENOMEM;
    }
    for (int32_t c = 0; c < n_col; c++) {
        col_cr_f[c] = (float)col_cr[c];
        col_sr_f[c] = (float)col_sr[c];
    }

    int global_max_mode = 0;
    for (int64_t b = 0; b < n_blocks; b++) {
        int64_t a_idx = blk_start[b];
        if (items[a_idx].fdd != 0.0) { global_max_mode = 2; break; }
        if (items[a_idx].fd != 0.0) global_max_mode = 1;
    }

    /* Choose batch size B_BLK (multiple of 8) so va/vb buffers fit in L2 (<= 1 MB) and split evenly across OpenMP threads. */
    const int32_t v_stride_g = use_avx2_fft ? N_fft : (G > 0 ? G : 1);
    int x_thr = 1;
#ifdef _OPENMP
    {
        x_thr = omp_get_max_threads();
        if (x_thr < 1) x_thr = 1;
        int64_t work_est = (int64_t)n_blocks * (int64_t)N * (int64_t)v_stride_g;
        int64_t max_useful = work_est / 32768LL;
        if (max_useful < 1) max_useful = 1;
        if ((int64_t)x_thr > max_useful) x_thr = (int)max_useful;
    }
#endif
    int64_t b_blk = (1048576 / (16 * (int64_t)v_stride_g));
    b_blk = (b_blk / 8) * 8;
    if (b_blk < 8) b_blk = 8;
    if (b_blk > 4096) b_blk = 4096;
    if (x_thr > 1 && n_blocks < b_blk * (int64_t)x_thr) {
        b_blk = (((n_blocks + (int64_t)x_thr - 1) / (int64_t)x_thr) + 7) & ~7LL;
        if (b_blk < 8) b_blk = 8;
    }
    if (b_blk > n_blocks) {
        b_blk = ((n_blocks + 7) / 8) * 8;
        if (b_blk < 8) b_blk = 8;
    }
    const int64_t n_batches = (n_blocks + b_blk - 1) / b_blk;
    if ((int64_t)x_thr > n_batches) x_thr = (int)n_batches;
    if (x_thr < 1) x_thr = 1;
    const int64_t max_bvec = (b_blk + 7) / 8;

    const double u_const = sp->subbin_u ? sp->subbin_u[s_start] : 0.0;
    const int64_t k0_const = sp->k0 ? sp->k0[s_start] : 0;
    int64_t k0_min = k0_const, k0_max = k0_const;
    int all_u_const = 1, all_k0_const = 1;
    for (int32_t s = s_start; s < s_start + N * G; s++) {
        if (sp->subbin_u && sp->subbin_u[s] != u_const) all_u_const = 0;
        if (sp->k0) {
            int64_t ks = sp->k0[s];
            if (ks != k0_const) all_k0_const = 0;
            if (ks < k0_min) k0_min = ks;
            if (ks > k0_max) k0_max = ks;
        }
    }
    const int64_t row_len_k0 = row_len - (k0_max - k0_min);
    /* Precompute on-grid FFT bin index km[k] once across all N blocks (eliminates N * tpl->n floors and % N_fft). */
    int32_t *kid_km = (int32_t *)malloc((size_t)tpl->n * sizeof(int32_t));
    if (!kid_km) {
        free(col_cr_f); free(col_sr_f);
#ifdef VN_HAVE_FFTW
        if (plan) {
            #pragma omp critical(vn_fftw_plan)
            fftwf_destroy_plan(plan);
        }
#endif
        free(blk_start); free(items);
        return VN_ENOMEM;
    }
    {
        const double scale_fft = (double)N_fft * h_common;
        for (int64_t b = 0; b < n_blocks; b++) {
            int64_t a_idx = blk_start[b], e_idx = blk_start[b + 1];
            double f_b = items[a_idx].f;
            for (int64_t k = a_idx; k < e_idx; k++) {
                int64_t m = (int64_t)floor((items[k].f - f_b) * scale_fft + 0.5);
                int32_t km = (int32_t)(m % N_fft);
                if (km < 0) km += N_fft;
                kid_km[k] = km;
            }
        }
    }
    double *blk_A = (double *)malloc((size_t)N * sizeof(double));
    double *blk_B = (double *)malloc((size_t)N * sizeof(double));
    double *blk_C = (double *)malloc((size_t)N * sizeof(double));
    if (!blk_A || !blk_B || !blk_C) {
        free(blk_A); free(blk_B); free(blk_C);
        free(col_cr_f); free(col_sr_f);
#ifdef VN_HAVE_FFTW
        if (plan) {
            #pragma omp critical(vn_fftw_plan)
            fftwf_destroy_plan(plan);
        }
#endif
        free(blk_start); free(items);
        return VN_ENOMEM;
    }
    for (int32_t g = 0; g < N; g++) {
        int32_t s0 = s_start + g * G;
        double A = 0.0, B = 0.0, C = 0.0;
        for (int32_t j = 0; j < G; j++) {
            int32_t s = s0 + j;
            if (!all_active && !sp->seg_active[s]) continue;
            A += sp->abc[(size_t)s * 3u + 0u];
            B += sp->abc[(size_t)s * 3u + 1u];
            C += sp->abc[(size_t)s * 3u + 2u];
        }
        blk_A[g] = A; blk_B[g] = B; blk_C[g] = C;
    }
    const int off_fits_u32 = (seg_stride <= 0xFFFFFFFFu);
    int any_col_phase = 0;
    if (n_col > 1) {
        for (int32_t c = 0; c < n_col; c++) {
            if (col_cr_f[c] != 1.0f || col_sr_f[c] != 0.0f) { any_col_phase = 1; break; }
        }
    }
    int bin_i32_ok = 0;
    if (all_u_const && all_active && n_blocks > 0 && N > 0 && G > 0 && row_len > 0 && row_len <= 0x7FFFFFFFLL) {
        double f_lo = items[blk_start[0]].f, f_hi = f_lo;
        double fd_lo = items[blk_start[0]].fd, fd_hi = fd_lo;
        double fdd_lo = items[blk_start[0]].fdd, fdd_hi = fdd_lo;
        for (int64_t b = 1; b < n_blocks; b++) {
            int64_t a_idx = blk_start[b];
            double fv = items[a_idx].f, fdv = items[a_idx].fd, fddv = items[a_idx].fdd;
            if (fv < f_lo) f_lo = fv; else if (fv > f_hi) f_hi = fv;
            if (fdv < fd_lo) fd_lo = fdv; else if (fdv > fd_hi) fd_hi = fdv;
            if (fddv < fdd_lo) fdd_lo = fddv; else if (fddv > fdd_hi) fdd_hi = fddv;
        }
        double t_lo = sp->t_mid[s_start], t_hi = t_lo;
        for (int32_t s = s_start + 1; s < s_start + N * G; s++) {
            double tv = sp->t_mid[s];
            if (tv < t_lo) t_lo = tv; else if (tv > t_hi) t_hi = tv;
        }
        double t_abs = fabs(t_lo) > fabs(t_hi) ? fabs(t_lo) : fabs(t_hi);
        double fd_t0 = fd_lo * t_lo, fd_t1 = fd_lo * t_hi, fd_t2 = fd_hi * t_lo, fd_t3 = fd_hi * t_hi;
        double fd_min = fd_t0 < fd_t1 ? fd_t0 : fd_t1;
        if (fd_t2 < fd_min) fd_min = fd_t2;
        if (fd_t3 < fd_min) fd_min = fd_t3;
        double fd_max = fd_t0 > fd_t1 ? fd_t0 : fd_t1;
        if (fd_t2 > fd_max) fd_max = fd_t2;
        if (fd_t3 > fd_max) fd_max = fd_t3;
        double fdd_min = (fdd_lo < 0.0) ? (0.5 * fdd_lo * t_abs * t_abs) : 0.0;
        double fdd_max = (fdd_hi > 0.0) ? (0.5 * fdd_hi * t_abs * t_abs) : 0.0;
        double b_lo_d = (f_lo + fd_min + fdd_min) * inv_df - u_const + 0.5;
        double b_hi_d = (f_hi + fd_max + fdd_max) * inv_df - u_const + 0.5;
        int64_t p_max = (int64_t)sp->pad_bins - k0_min;
        int64_t p_min = (int64_t)sp->pad_bins - k0_max;
        if (fabs(b_lo_d) < 1.0e9 && fabs(b_hi_d) < 1.0e9 &&
            p_min > -1000000000LL && p_max < 1000000000LL) {
            bin_i32_ok = 1;
        }
    }
    int64_t max_batch_k = 1;
    for (int64_t bi0 = 0; bi0 < n_batches; bi0++) {
        int64_t b0 = bi0 * b_blk;
        int64_t bn = n_blocks - b0;
        if (bn > b_blk) bn = b_blk;
        int64_t nk = blk_start[b0 + bn] - blk_start[b0];
        if (nk > max_batch_k) max_batch_k = nk;
    }
    const int unif_col_lk_outer = (col_lk->uniform_1d && col_lk->col_fd != NULL);
    const int use_fused_zp = use_avx2_fft && all_unif && all_active && all_u_const && bin_i32_ok &&
                             (n_det == 1) && off_fits_u32 && (global_max_mode >= 1) &&
                             (!(global_max_mode == 2 && n_col > 1) || unif_col_lk_outer) &&
                             ((G == 8 && N_fft == 16) || (G == 16 && N_fft == 32));
    const int32_t p_const_i = (int32_t)((int64_t)sp->pad_bins - k0_const);

    int oom_flag = 0;
    uint64_t total_fft_calls = 0;

    #pragma omp parallel num_threads(x_thr) if(x_thr > 1) reduction(+ : total_fft_calls)
    {
        vn_prec_thread_init();
        const __m256d vm2h = _mm256_set1_pd(0.5 * m2);
        const __m256d vinv_df = _mm256_set1_pd(inv_df);
        const __m256d vpad = _mm256_set1_pd((double)sp->pad_bins);
        const __m256d vzero_d = _mm256_setzero_pd();
        const __m256d vrow_d = _mm256_set1_pd((double)row_len);
        const __m256d vfd0_lk = _mm256_set1_pd(col_lk->fd0);
        const __m256d vinv_dfd = _mm256_set1_pd(col_lk->inv_dfd);
        const __m256d vhalf = _mm256_set1_pd(0.5);
        const __m256d vcmax = _mm256_set1_pd((double)(n_col - 1));
        const int unif_col_lk = unif_col_lk_outer;

        const size_t x_sz_d = VN_ROUND_UP((size_t)b_blk * sizeof(double), 64u);
        const size_t x_sz_sz = VN_ROUND_UP((size_t)b_blk * sizeof(size_t), 64u);
        const size_t x_sz_u32 = VN_ROUND_UP((size_t)b_blk * sizeof(uint32_t), 64u);
        const size_t x_sz_f = VN_ROUND_UP((size_t)b_blk * sizeof(float), 64u);
        const size_t x_sz_hot = VN_ROUND_UP((size_t)max_bvec * sizeof(seg_v8_hot), 64u);
        const size_t x_sz_hi = VN_ROUND_UP((size_t)max_bvec * sizeof(seg_v8_hi), 64u);
        const size_t x_sz_v = use_fused_zp ? 0u : VN_ROUND_UP((size_t)b_blk * (size_t)v_stride_g * sizeof(float), 64u);
        const size_t x_sz_sb = VN_ROUND_UP((size_t)max_batch_k * sizeof(float), 64u);
        const size_t x_slab_bytes = 9u * x_sz_d + x_sz_sz + x_sz_u32 + 2u * x_sz_f + x_sz_hot + x_sz_hi + 4u * x_sz_v + x_sz_sb;
        int xblk_tls = 0;
        unsigned char *xblk_slab = seg_tls_acquire(&g_seg_tls_blk, x_slab_bytes, (2u << 20), &xblk_tls);
        double *fb_c = NULL, *fdb_c = NULL, *fddb_c = NULL, *fi_c = NULL, *fdi_c = NULL, *fddi_c = NULL;
        double *A_b = NULL, *B_b = NULL, *C_b = NULL;
        size_t *col_off_b = NULL;
        uint32_t *off0_u32 = NULL;
        float *e_const_r = NULL, *e_const_i = NULL, *stat_b = NULL;
        seg_v8_hot *hot = NULL;
        seg_v8_hi *hi = NULL;
        float *va_r = NULL, *va_i = NULL, *vb_r = NULL, *vb_i = NULL;
        if (xblk_slab) {
            unsigned char *p = xblk_slab;
            fb_c = (double *)p; p += x_sz_d;
            fdb_c = (double *)p; p += x_sz_d;
            fddb_c = (double *)p; p += x_sz_d;
            fi_c = (double *)p; p += x_sz_d;
            fdi_c = (double *)p; p += x_sz_d;
            fddi_c = (double *)p; p += x_sz_d;
            A_b = (double *)p; p += x_sz_d;
            B_b = (double *)p; p += x_sz_d;
            C_b = (double *)p; p += x_sz_d;
            col_off_b = (size_t *)p; p += x_sz_sz;
            off0_u32 = (uint32_t *)p; p += x_sz_u32;
            e_const_r = (float *)p; p += x_sz_f;
            e_const_i = (float *)p; p += x_sz_f;
            hot = (seg_v8_hot *)p; p += x_sz_hot;
            hi = (seg_v8_hi *)p; p += x_sz_hi;
            va_r = (float *)p; p += x_sz_v;
            va_i = (float *)p; p += x_sz_v;
            vb_r = (float *)p; p += x_sz_v;
            vb_i = (float *)p; p += x_sz_v;
            stat_b = (float *)p;
        }
#ifdef VN_HAVE_FFTW
        fftwf_complex *fft_in = (use_fft_grid && !use_avx2_fft) ? (fftwf_complex *)fftwf_malloc((size_t)N_fft * sizeof(fftwf_complex)) : NULL;
        fftwf_complex *fft_oa = (use_fft_grid && !use_avx2_fft) ? (fftwf_complex *)fftwf_malloc((size_t)N_fft * sizeof(fftwf_complex)) : NULL;
        fftwf_complex *fft_ob = (use_fft_grid && !use_avx2_fft) ? (fftwf_complex *)fftwf_malloc((size_t)N_fft * sizeof(fftwf_complex)) : NULL;
#else
        float *fft_ir = (use_fft_grid && !use_avx2_fft) ? (float *)malloc((size_t)N_fft * sizeof(float)) : NULL;
        float *fft_ii = (use_fft_grid && !use_avx2_fft) ? (float *)malloc((size_t)N_fft * sizeof(float)) : NULL;
        float *fft_oar = (use_fft_grid && !use_avx2_fft) ? (float *)malloc((size_t)N_fft * sizeof(float)) : NULL;
        float *fft_oai = (use_fft_grid && !use_avx2_fft) ? (float *)malloc((size_t)N_fft * sizeof(float)) : NULL;
        float *fft_obr = (use_fft_grid && !use_avx2_fft) ? (float *)malloc((size_t)N_fft * sizeof(float)) : NULL;
        float *fft_obi = (use_fft_grid && !use_avx2_fft) ? (float *)malloc((size_t)N_fft * sizeof(float)) : NULL;
#endif
        int ok_alloc = (xblk_slab != NULL);
#ifdef VN_HAVE_FFTW
        if (use_fft_grid && !use_avx2_fft && (!fft_in || !fft_oa || !fft_ob)) ok_alloc = 0;
#else
        if (use_fft_grid && !use_avx2_fft && (!fft_ir || !fft_ii || !fft_oar || !fft_oai || !fft_obr || !fft_obi)) ok_alloc = 0;
#endif
        if (!ok_alloc) {
            #pragma omp atomic write
            oom_flag = 1;
        } else {
            const int max_mode = global_max_mode;
            const int need_col_phase = (max_mode == 2 && n_col > 1);
            const int32_t K_SEG = (max_mode == 2) ? 16 : ((max_mode == 1) ? 32 : 64);
            const int32_t min_rec_len = (max_mode == 0) ? 2 : ((max_mode == 1) ? 3 : 4);

            #pragma omp for schedule(static)
            for (int64_t bi0 = 0; bi0 < n_batches; bi0++) {
                int64_t b0 = bi0 * b_blk;
                int64_t bn = n_blocks - b0;
                if (bn > b_blk) bn = b_blk;
                int64_t n_vec = (bn + 7) / 8;
                int64_t bn_pad = n_vec * 8;
                int64_t k_lo = blk_start[b0], k_hi = blk_start[b0 + bn];
                memset(stat_b, 0, (size_t)(k_hi - k_lo) * sizeof(float));

                for (int64_t i = 0; i < bn; i++) {
                    int64_t a_idx = blk_start[b0 + i], e_idx = blk_start[b0 + i + 1];
                    fb_c[i] = use_fft_grid ? items[a_idx].f : (0.5 * (items[a_idx].f + items[e_idx - 1].f));
                    fdb_c[i] = items[a_idx].fd;
                    fddb_c[i] = items[a_idx].fdd;
                }
                for (int64_t i = bn; i < bn_pad; i++) {
                    fb_c[i] = fb_c[bn - 1];
                    fdb_c[i] = fdb_c[bn - 1];
                    fddb_c[i] = fddb_c[bn - 1];
                }
                if (!need_col_phase) {
                    if (n_col > 1) {
                        for (int64_t i = 0; i < bn_pad; i++) {
                            int32_t ci = vn_col_lookup_find(col_lk, fdb_c[i], 0.0);
                            col_off_b[i] = (size_t)ci * col_stride;
                        }
                    } else {
                        memset(col_off_b, 0, (size_t)bn_pad * sizeof(size_t));
                    }
                }
                if (use_fused_zp) {
                    const double off_u = 0.5 - u_const;
                    for (int64_t i = 0; i < bn_pad; i++) {
                        fi_c[i] = fb_c[i] * inv_df + off_u;
                        fdi_c[i] = fdb_c[i] * inv_df;
                        fddi_c[i] = 0.5 * fddb_c[i] * inv_df;
                    }
                    if (max_mode == 1) {
                        const __m256d c_h2 = _mm256_set1_pd(h_common * h_common);
                        for (int64_t v = 0; v < n_vec; v++) {
                            int64_t base = v * 8;
                            __m256 er, ei;
                            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                _mm256_mul_pd(c_h2, _mm256_load_pd(fdb_c + base + 0)),
                                _mm256_mul_pd(c_h2, _mm256_load_pd(fdb_c + base + 4))), &ei, &er);
                            _mm256_store_ps(e_const_r + base, er);
                            _mm256_store_ps(e_const_i + base, ei);
                        }
                    } else {
                        const __m256d c_h3 = _mm256_set1_pd(h_common * h_common * h_common);
                        for (int64_t v = 0; v < n_vec; v++) {
                            int64_t base = v * 8;
                            __m256 er, ei;
                            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                _mm256_mul_pd(c_h3, _mm256_load_pd(fddb_c + base + 0)),
                                _mm256_mul_pd(c_h3, _mm256_load_pd(fddb_c + base + 4))), &ei, &er);
                            _mm256_store_ps(e_const_r + base, er);
                            _mm256_store_ps(e_const_i + base, ei);
                        }
                    }
                    const int apply_col_rot = need_col_phase && any_col_phase;
                    for (int32_t g = 0; g < N; g++) {
                        total_fft_calls += xfft_fused_zp_8blk_leaf(
                            sp, seg_stride, col_stride, row_len,
                            s_start + g * G, G, N_fft, h_common, m2,
                            all_k0_const, p_const_i,
                            max_mode, need_col_phase, apply_col_rot, n_col,
                            col_lk->fd0, col_lk->inv_dfd, col_cr_f, col_sr_f,
                            tw_r, tw_i,
                            fb_c, fdb_c, fddb_c, fi_c, fdi_c, fddi_c, col_off_b,
                            e_const_r, e_const_i,
                            b0, bn, k_lo, blk_start, kid_km, stat_b, blk_A[g], blk_B[g], blk_C[g]);
                    }
                    for (int64_t k = k_lo; k < k_hi; k++) stat[items[k].orig_idx] = stat_b[k - k_lo];
                    continue;
                }
                int fast_const_off = 0;
                if (max_mode == 0 && all_u_const && row_len_k0 > 0 && off_fits_u32 && n_det == 1 && all_active) {
                    int32_t ci0 = (n_col > 1) ? vn_col_lookup_find(col_lk, 0.0, 0.0) : 0;
                    size_t col_off0 = (size_t)ci0 * col_stride;
                    int any_oob0 = 0;
                    for (int64_t i = 0; i < bn_pad; i++) {
                        int64_t b = (int64_t)floor(fb_c[i] * inv_df - u_const + 0.5) - k0_max + (int64_t)sp->pad_bins;
                        if (b >= 0 && b < row_len_k0) {
                            off0_u32[i] = (uint32_t)(col_off0 + (size_t)b * 4u);
                        } else {
                            any_oob0 = 1;
                            break;
                        }
                    }
                    if (!any_oob0) fast_const_off = 1;
                }

                int step_cached = 0;
                double h_cached = 0.0;

                for (int32_t g = 0; g < N; g++) {
                    int32_t s0 = s_start + g * G;
                    int32_t s1 = s0 + G;
                    double t_s0 = sp->t_mid[s0];
                    const int rel_phase = blk_unif[g] && (G >= min_rec_len);

                    if (!fast_const_off) {
                        memset(A_b, 0, (size_t)bn_pad * sizeof(double));
                        memset(B_b, 0, (size_t)bn_pad * sizeof(double));
                        memset(C_b, 0, (size_t)bn_pad * sizeof(double));
                    } else {
                        double Ag = blk_A[g], Bg = blk_B[g], Cg = blk_C[g];
                        if (Ag * Bg - Cg * Cg <= 1.0e-12 * (Ag * Bg + 1.0e-300)) continue;
                    }

                    /* Stage 1: Segment-outer AVX2 build of va[bi][j], vb[bi][j] across all bn blocks in batch. */
                    for (int32_t s_a = s0; s_a < s1; s_a += K_SEG) {
                        int32_t s_b = s_a + K_SEG;
                        if (s_b > s1) s_b = s1;
                        int32_t len = s_b - s_a;
                        int use_rec = blk_unif[g] && (len >= min_rec_len);
                        double h = blk_h[g];
                        int is_first_strip = (s_a == s0);

                        if (use_rec) {
                            double a = sp->t_mid[s_a];
                            double dt0 = a - t_s0;
                            __m256d vdt0 = _mm256_set1_pd(dt0), vh = _mm256_set1_pd(h);
                            int reuse_h = step_cached && (h == h_cached);
                            __m256 z1 = _mm256_set1_ps(1.0f), z0 = _mm256_setzero_ps();
                            if (max_mode == 0) {
                                if (!reuse_h) {
                                    for (int64_t v = 0; v < n_vec; v++) {
                                        int64_t base = v * 8;
                                        __m256d vf0 = _mm256_load_pd(fb_c + base + 0);
                                        __m256d vf1 = _mm256_load_pd(fb_c + base + 4);
                                        __m256 e1r, e1i;
                                        avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(vh, vf0),
                                                                                   _mm256_mul_pd(vh, vf1)), &e1i, &e1r);
                                        _mm256_store_ps(hot[v].e1r, e1r);
                                        _mm256_store_ps(hot[v].e1i, e1i);
                                    }
                                    step_cached = 1;
                                    h_cached = h;
                                }
                                if (!fast_const_off || !is_first_strip) {
                                    for (int64_t v = 0; v < n_vec; v++) {
                                        if (is_first_strip) {
                                            _mm256_store_ps(hot[v].zr, z1);
                                            _mm256_store_ps(hot[v].zi, z0);
                                        } else {
                                            int64_t base = v * 8;
                                            __m256d vf0 = _mm256_load_pd(fb_c + base + 0);
                                            __m256d vf1 = _mm256_load_pd(fb_c + base + 4);
                                            __m256 zr, zi;
                                            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(vdt0, vf0),
                                                                                       _mm256_mul_pd(vdt0, vf1)), &zi, &zr);
                                            _mm256_store_ps(hot[v].zr, zr);
                                            _mm256_store_ps(hot[v].zi, zi);
                                        }
                                    }
                                }
                            } else if (max_mode == 1) {
                                __m256d c_a2h = _mm256_set1_pd(0.5 * (a * a - t_s0 * t_s0));
                                __m256d c_d1fd = _mm256_set1_pd((a + 0.5 * h) * h);
                                __m256d c_h2 = _mm256_set1_pd(h * h);
                                for (int64_t v = 0; v < n_vec; v++) {
                                    int64_t base = v * 8;
                                    __m256d vf0 = _mm256_load_pd(fb_c + base + 0);
                                    __m256d vf1 = _mm256_load_pd(fb_c + base + 4);
                                    __m256d vfd0 = _mm256_load_pd(fdb_c + base + 0);
                                    __m256d vfd1 = _mm256_load_pd(fdb_c + base + 4);
                                    if (is_first_strip) {
                                        _mm256_store_ps(hot[v].zr, z1);
                                        _mm256_store_ps(hot[v].zi, z0);
                                    } else {
                                        __m256 zr, zi;
                                        avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                            _mm256_fmadd_pd(c_a2h, vfd0, _mm256_mul_pd(vdt0, vf0)),
                                            _mm256_fmadd_pd(c_a2h, vfd1, _mm256_mul_pd(vdt0, vf1))), &zi, &zr);
                                        _mm256_store_ps(hot[v].zr, zr);
                                        _mm256_store_ps(hot[v].zi, zi);
                                    }
                                    __m256 e1r, e1i;
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                        _mm256_fmadd_pd(c_d1fd, vfd0, _mm256_mul_pd(vh, vf0)),
                                        _mm256_fmadd_pd(c_d1fd, vfd1, _mm256_mul_pd(vh, vf1))), &e1i, &e1r);
                                    _mm256_store_ps(hot[v].e1r, e1r);
                                    _mm256_store_ps(hot[v].e1i, e1i);
                                    if (!reuse_h) {
                                        __m256 e2r, e2i;
                                        avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                            _mm256_mul_pd(c_h2, vfd0), _mm256_mul_pd(c_h2, vfd1)), &e2i, &e2r);
                                        _mm256_store_ps(hi[v].e2r, e2r);
                                        _mm256_store_ps(hi[v].e2i, e2i);
                                    }
                                }
                                if (!reuse_h) { step_cached = 1; h_cached = h; }
                            } else {
                                __m256d c_a2h = _mm256_set1_pd(0.5 * (a * a - t_s0 * t_s0));
                                __m256d c_a3s = _mm256_set1_pd((a * a * a - t_s0 * t_s0 * t_s0) / 6.0 + 0.5 * m2 * dt0);
                                __m256d c_d1fd = _mm256_set1_pd((a + 0.5 * h) * h);
                                __m256d c_d1fdd = _mm256_set1_pd((3.0 * a * a + 3.0 * a * h + h * h) * (h / 6.0) + 0.5 * h * m2);
                                __m256d c_h2 = _mm256_set1_pd(h * h);
                                __m256d c_d2fdd = _mm256_set1_pd((a + h) * h * h);
                                __m256d c_h3 = _mm256_set1_pd(h * h * h);
                                for (int64_t v = 0; v < n_vec; v++) {
                                    int64_t base = v * 8;
                                    __m256d vf0 = _mm256_load_pd(fb_c + base + 0);
                                    __m256d vf1 = _mm256_load_pd(fb_c + base + 4);
                                    __m256d vfd0 = _mm256_load_pd(fdb_c + base + 0);
                                    __m256d vfd1 = _mm256_load_pd(fdb_c + base + 4);
                                    __m256d vfdd0 = _mm256_load_pd(fddb_c + base + 0);
                                    __m256d vfdd1 = _mm256_load_pd(fddb_c + base + 4);
                                    if (is_first_strip) {
                                        _mm256_store_ps(hot[v].zr, z1);
                                        _mm256_store_ps(hot[v].zi, z0);
                                    } else {
                                        __m256 zr, zi;
                                        avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                            _mm256_fmadd_pd(c_a3s, vfdd0, _mm256_fmadd_pd(c_a2h, vfd0, _mm256_mul_pd(vdt0, vf0))),
                                            _mm256_fmadd_pd(c_a3s, vfdd1, _mm256_fmadd_pd(c_a2h, vfd1, _mm256_mul_pd(vdt0, vf1)))), &zi, &zr);
                                        _mm256_store_ps(hot[v].zr, zr);
                                        _mm256_store_ps(hot[v].zi, zi);
                                    }
                                    __m256 e1r, e1i, e2r, e2i;
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                        _mm256_fmadd_pd(c_d1fdd, vfdd0, _mm256_fmadd_pd(c_d1fd, vfd0, _mm256_mul_pd(vh, vf0))),
                                        _mm256_fmadd_pd(c_d1fdd, vfdd1, _mm256_fmadd_pd(c_d1fd, vfd1, _mm256_mul_pd(vh, vf1)))), &e1i, &e1r);
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                        _mm256_fmadd_pd(c_d2fdd, vfdd0, _mm256_mul_pd(c_h2, vfd0)),
                                        _mm256_fmadd_pd(c_d2fdd, vfdd1, _mm256_mul_pd(c_h2, vfd1))), &e2i, &e2r);
                                    _mm256_store_ps(hot[v].e1r, e1r);
                                    _mm256_store_ps(hot[v].e1i, e1i);
                                    _mm256_store_ps(hi[v].e2r, e2r);
                                    _mm256_store_ps(hi[v].e2i, e2i);
                                    if (!reuse_h) {
                                        __m256 e3r, e3i;
                                        avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                            _mm256_mul_pd(c_h3, vfdd0), _mm256_mul_pd(c_h3, vfdd1)), &e3i, &e3r);
                                        _mm256_store_ps(hi[v].e3r, e3r);
                                        _mm256_store_ps(hi[v].e3i, e3i);
                                    }
                                }
                                if (!reuse_h) { step_cached = 1; h_cached = h; }
                            }
                        }

                        if (fast_const_off && use_rec) {
                            /* Fast Mode-0 segment-outer fill: constant offsets, n_det==1, all_active, 4-seg reg-blocked. */
                            for (int32_t s = s_a; s < s_b; s += 4) {
                                int32_t cnt4 = s_b - s;
                                if (cnt4 > 4) cnt4 = 4;
                                const int is_first_grp = (s == s_a);
                                const int is_last_grp = (s + cnt4 == s_b);
                                const int32_t j0 = s - s0;
                                const float *sp0 = sp->data + (size_t)(s + 0) * seg_stride +
                                                   (all_k0_const ? 0u : (size_t)(k0_max - sp->k0[s + 0]) * 4u);
                                const float *sp1 = (cnt4 >= 2) ? (all_k0_const ? (sp0 + seg_stride)
                                    : (sp->data + (size_t)(s + 1) * seg_stride + (size_t)(k0_max - sp->k0[s + 1]) * 4u)) : NULL;
                                const float *sp2 = (cnt4 >= 3) ? (all_k0_const ? (sp1 + seg_stride)
                                    : (sp->data + (size_t)(s + 2) * seg_stride + (size_t)(k0_max - sp->k0[s + 2]) * 4u)) : NULL;
                                const float *sp3 = (cnt4 >= 4) ? (all_k0_const ? (sp2 + seg_stride)
                                    : (sp->data + (size_t)(s + 3) * seg_stride + (size_t)(k0_max - sp->k0[s + 3]) * 4u)) : NULL;
                                for (int64_t v = 0; v < n_vec; v++) {
                                    int64_t base = v * 8;
                                    int64_t l_max = (base + 8 <= bn) ? 8 : (bn - base);
                                    const uint32_t *o = off0_u32 + base;
                                    uint32_t o0 = o[0], o1 = o[1], o2 = o[2], o3 = o[3];
                                    uint32_t o4 = o[4], o5 = o[5], o6 = o[6], o7 = o[7];
                                    __m256 e1r = _mm256_load_ps(hot[v].e1r);
                                    __m256 e1i = _mm256_load_ps(hot[v].e1i);
                                    __m256 zr, zi, zar, zai, zbr, zbi;
                                    float tar[8], tai[8], tbr[8], tbi[8];

                                    load8_fab_ps(sp0 + o0, sp0 + o1, sp0 + o2, sp0 + o3,
                                                 sp0 + o4, sp0 + o5, sp0 + o6, sp0 + o7,
                                                 &zar, &zai, &zbr, &zbi);
                                    __m256 or0, oi0, obr0, obi0;
                                    if (is_first_grp && is_first_strip) {
                                        or0 = zar; oi0 = zai; obr0 = zbr; obi0 = zbi;
                                        zr = e1r; zi = e1i;
                                    } else {
                                        zr = _mm256_load_ps(hot[v].zr);
                                        zi = _mm256_load_ps(hot[v].zi);
                                        or0 = cmulr_ps(zar, zai, zr, zi);
                                        oi0 = cmuli_ps(zar, zai, zr, zi);
                                        obr0 = cmulr_ps(zbr, zbi, zr, zi);
                                        obi0 = cmuli_ps(zbr, zbi, zr, zi);
                                        if (cnt4 >= 2 || !is_last_grp) {
                                            __m256 nzr = cmulr_ps(zr, zi, e1r, e1i);
                                            zi = cmuli_ps(zr, zi, e1r, e1i);
                                            zr = nzr;
                                        }
                                    }
                                    if (use_avx2_fft) {
                                        size_t off_v = ((size_t)v * (size_t)N_fft + (size_t)j0) * 8u;
                                        _mm256_store_ps(va_r + off_v, or0); _mm256_store_ps(va_i + off_v, oi0);
                                        _mm256_store_ps(vb_r + off_v, obr0); _mm256_store_ps(vb_i + off_v, obi0);
                                    } else {
                                        _mm256_storeu_ps(tar, or0); _mm256_storeu_ps(tai, oi0);
                                        _mm256_storeu_ps(tbr, obr0); _mm256_storeu_ps(tbi, obi0);
                                        for (int64_t l = 0; l < l_max; l++) {
                                            size_t idx = (size_t)(base + l) * (size_t)G + (size_t)j0;
                                            va_r[idx] = tar[l]; va_i[idx] = tai[l]; vb_r[idx] = tbr[l]; vb_i[idx] = tbi[l];
                                        }
                                    }
                                    for (int32_t k4 = 1; k4 < cnt4; k4++) {
                                        const float *spk = (k4 == 1) ? sp1 : ((k4 == 2) ? sp2 : sp3);
                                        load8_fab_ps(spk + o0, spk + o1, spk + o2, spk + o3,
                                                     spk + o4, spk + o5, spk + o6, spk + o7,
                                                     &zar, &zai, &zbr, &zbi);
                                        __m256 ork = cmulr_ps(zar, zai, zr, zi);
                                        __m256 oik = cmuli_ps(zar, zai, zr, zi);
                                        __m256 obrk = cmulr_ps(zbr, zbi, zr, zi);
                                        __m256 obik = cmuli_ps(zbr, zbi, zr, zi);
                                        if (use_avx2_fft) {
                                            size_t off_v = ((size_t)v * (size_t)N_fft + (size_t)(j0 + k4)) * 8u;
                                            _mm256_store_ps(va_r + off_v, ork); _mm256_store_ps(va_i + off_v, oik);
                                            _mm256_store_ps(vb_r + off_v, obrk); _mm256_store_ps(vb_i + off_v, obik);
                                        } else {
                                            _mm256_storeu_ps(tar, ork); _mm256_storeu_ps(tai, oik);
                                            _mm256_storeu_ps(tbr, obrk); _mm256_storeu_ps(tbi, obik);
                                            for (int64_t l = 0; l < l_max; l++) {
                                                size_t idx = (size_t)(base + l) * (size_t)G + (size_t)(j0 + k4);
                                                va_r[idx] = tar[l]; va_i[idx] = tai[l]; vb_r[idx] = tbr[l]; vb_i[idx] = tbi[l];
                                            }
                                        }
                                        if (k4 + 1 < cnt4 || !is_last_grp) {
                                            __m256 nzr = cmulr_ps(zr, zi, e1r, e1i);
                                            zi = cmuli_ps(zr, zi, e1r, e1i);
                                            zr = nzr;
                                        }
                                    }
                                    if (!is_last_grp) {
                                        _mm256_store_ps(hot[v].zr, zr);
                                        _mm256_store_ps(hot[v].zi, zi);
                                    }
                                }
                            }
                            continue;
                        }

                        for (int32_t s = s_a; s < s_b; s++) {
                            int32_t j = s - s0;
                            int is_last = (s == s_b - 1);
                            if (!all_active && !sp->seg_active[s]) {
                                if (use_avx2_fft) {
                                    __m256 z0v = _mm256_setzero_ps();
                                    for (int64_t v = 0; v < n_vec; v++) {
                                        size_t off_v = ((size_t)v * (size_t)N_fft + (size_t)j) * 8u;
                                        _mm256_store_ps(va_r + off_v, z0v); _mm256_store_ps(va_i + off_v, z0v);
                                        _mm256_store_ps(vb_r + off_v, z0v); _mm256_store_ps(vb_i + off_v, z0v);
                                    }
                                } else {
                                    for (int64_t bi = 0; bi < bn; bi++) {
                                        size_t idx = (size_t)bi * (size_t)G + (size_t)j;
                                        va_r[idx] = va_i[idx] = vb_r[idx] = vb_i[idx] = 0.0f;
                                    }
                                }
                                if (use_rec && !is_last) {
                                    for (int64_t v = 0; v < n_vec; v++) {
                                        __m256 zr = _mm256_load_ps(hot[v].zr);
                                        __m256 zi = _mm256_load_ps(hot[v].zi);
                                        __m256 e1r = _mm256_load_ps(hot[v].e1r);
                                        __m256 e1i = _mm256_load_ps(hot[v].e1i);
                                        _mm256_store_ps(hot[v].zr, cmulr_ps(zr, zi, e1r, e1i));
                                        _mm256_store_ps(hot[v].zi, cmuli_ps(zr, zi, e1r, e1i));
                                        if (max_mode >= 1) {
                                            __m256 e2r = _mm256_load_ps(hi[v].e2r);
                                            __m256 e2i = _mm256_load_ps(hi[v].e2i);
                                            _mm256_store_ps(hot[v].e1r, cmulr_ps(e1r, e1i, e2r, e2i));
                                            _mm256_store_ps(hot[v].e1i, cmuli_ps(e1r, e1i, e2r, e2i));
                                            if (max_mode == 2) {
                                                __m256 e3r = _mm256_load_ps(hi[v].e3r);
                                                __m256 e3i = _mm256_load_ps(hi[v].e3i);
                                                _mm256_store_ps(hi[v].e2r, cmulr_ps(e2r, e2i, e3r, e3i));
                                                _mm256_store_ps(hi[v].e2i, cmuli_ps(e2r, e2i, e3r, e3i));
                                            }
                                        }
                                    }
                                }
                                continue;
                            }

                            double t = sp->t_mid[s];
                            double dt_ph = rel_phase ? (t - t_s0) : t;
                            double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                            double k0_d = sp->k0 ? (double)sp->k0[s] : 0.0;
                            double As = sp->abc[(size_t)s * 3u + 0u];
                            double Bs = sp->abc[(size_t)s * 3u + 1u];
                            double Cs = sp->abc[(size_t)s * 3u + 2u];
                            __m256d vt = _mm256_set1_pd(t);
                            __m256d vdt_ph = _mm256_set1_pd(dt_ph);
                            __m256d vct2 = _mm256_set1_pd(0.5 * t * t);
                            __m256d vct2_ph = _mm256_set1_pd(rel_phase ? (0.5 * (t * t - t_s0 * t_s0))
                                                                       : (0.5 * t * t + 0.5 * m2));
                            __m256d vct3_ph = _mm256_set1_pd(rel_phase
                                ? ((t * t * t - t_s0 * t_s0 * t_s0) / 6.0 + 0.5 * m2 * dt_ph)
                                : (t * t * t / 6.0));
                            __m256d vu_s = _mm256_set1_pd(u_s);
                            __m256d vk0 = _mm256_set1_pd(k0_d);
                            const float *seg_p = sp->data + (size_t)s * seg_stride;

                            for (int64_t v = 0; v < n_vec; v++) {
                                int64_t base = v * 8;
                                __m256d vf0 = _mm256_load_pd(fb_c + base + 0);
                                __m256d vf1 = _mm256_load_pd(fb_c + base + 4);
                                __m256d vfd0 = (max_mode >= 1) ? _mm256_load_pd(fdb_c + base + 0) : vzero_d;
                                __m256d vfd1 = (max_mode >= 1) ? _mm256_load_pd(fdb_c + base + 4) : vzero_d;
                                __m256d vfdd0 = (max_mode == 2) ? _mm256_load_pd(fddb_c + base + 0) : vzero_d;
                                __m256d vfdd1 = (max_mode == 2) ? _mm256_load_pd(fddb_c + base + 4) : vzero_d;

                                __m256 zr, zi;
                                if (use_rec) {
                                    zr = _mm256_load_ps(hot[v].zr);
                                    zi = _mm256_load_ps(hot[v].zi);
                                } else if (max_mode == 0) {
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(vdt_ph, vf0),
                                                                               _mm256_mul_pd(vdt_ph, vf1)), &zi, &zr);
                                } else if (max_mode == 1) {
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                        _mm256_fmadd_pd(vct2_ph, vfd0, _mm256_mul_pd(vdt_ph, vf0)),
                                        _mm256_fmadd_pd(vct2_ph, vfd1, _mm256_mul_pd(vdt_ph, vf1))), &zi, &zr);
                                } else if (rel_phase) {
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                        _mm256_fmadd_pd(vct3_ph, vfdd0, _mm256_fmadd_pd(vct2_ph, vfd0, _mm256_mul_pd(vdt_ph, vf0))),
                                        _mm256_fmadd_pd(vct3_ph, vfdd1, _mm256_fmadd_pd(vct2_ph, vfd1, _mm256_mul_pd(vdt_ph, vf1)))), &zi, &zr);
                                } else {
                                    __m256d fds0 = _mm256_fmadd_pd(vfdd0, vt, vfd0);
                                    __m256d fds1 = _mm256_fmadd_pd(vfdd1, vt, vfd1);
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                        _mm256_fmadd_pd(vm2h, fds0, _mm256_fmadd_pd(vct3_ph, vfdd0, _mm256_fmadd_pd(vct2, vfd0, _mm256_mul_pd(vt, vf0)))),
                                        _mm256_fmadd_pd(vm2h, fds1, _mm256_fmadd_pd(vct3_ph, vfdd1, _mm256_fmadd_pd(vct2, vfd1, _mm256_mul_pd(vt, vf1))))), &zi, &zr);
                                }

                                __m256d vnu0, vnu1;
                                if (max_mode == 0) { vnu0 = vf0; vnu1 = vf1; }
                                else if (max_mode == 1) {
                                    vnu0 = _mm256_fmadd_pd(vt, vfd0, vf0);
                                    vnu1 = _mm256_fmadd_pd(vt, vfd1, vf1);
                                } else {
                                    vnu0 = _mm256_fmadd_pd(vct2, vfdd0, _mm256_fmadd_pd(vt, vfd0, vf0));
                                    vnu1 = _mm256_fmadd_pd(vct2, vfdd1, _mm256_fmadd_pd(vt, vfd1, vf1));
                                }
                                __m256d xb0 = _mm256_add_pd(_mm256_sub_pd(_mm256_floor_pd(_mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(vnu0, vinv_df), vu_s), vhalf)), vk0), vpad);
                                __m256d xb1 = _mm256_add_pd(_mm256_sub_pd(_mm256_floor_pd(_mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(vnu1, vinv_df), vu_s), vhalf)), vk0), vpad);
                                __m256d in0 = _mm256_and_pd(_mm256_cmp_pd(xb0, vzero_d, _CMP_GE_OQ), _mm256_cmp_pd(xb0, vrow_d, _CMP_LT_OQ));
                                __m256d in1 = _mm256_and_pd(_mm256_cmp_pd(xb1, vzero_d, _CMP_GE_OQ), _mm256_cmp_pd(xb1, vrow_d, _CMP_LT_OQ));
                                int mask_in = _mm256_movemask_pd(in0) | (_mm256_movemask_pd(in1) << 4);

                                const float *ptrs[8];
                                int32_t ci8[8], b8[8];
                                if (__builtin_expect(mask_in == 0xFF, 1)) {
                                    _mm_storeu_si128((__m128i *)(b8 + 0), _mm256_cvttpd_epi32(xb0));
                                    _mm_storeu_si128((__m128i *)(b8 + 4), _mm256_cvttpd_epi32(xb1));
                                    if (!need_col_phase) {
                                        for (int l = 0; l < 8; l++) {
                                            ptrs[l] = seg_p + col_off_b[base + l] + (size_t)b8[l] * 4u;
                                            A_b[base + l] += As; B_b[base + l] += Bs; C_b[base + l] += Cs;
                                        }
                                    } else {
                                        if (unif_col_lk) {
                                            __m256d fds0 = _mm256_fmadd_pd(vfdd0, vt, vfd0);
                                            __m256d fds1 = _mm256_fmadd_pd(vfdd1, vt, vfd1);
                                            __m256d c0 = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(fds0, vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
                                            __m256d c1 = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(fds1, vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
                                            _mm_storeu_si128((__m128i *)(ci8 + 0), _mm256_cvttpd_epi32(c0));
                                            _mm_storeu_si128((__m128i *)(ci8 + 4), _mm256_cvttpd_epi32(c1));
                                        } else {
                                            for (int l = 0; l < 8; l++) {
                                                ci8[l] = vn_col_lookup_find(col_lk, fdb_c[base + l] + fddb_c[base + l] * t, fddb_c[base + l]);
                                            }
                                        }
                                        for (int l = 0; l < 8; l++) {
                                            ptrs[l] = seg_p + (size_t)ci8[l] * col_stride + (size_t)b8[l] * 4u;
                                            A_b[base + l] += As; B_b[base + l] += Bs; C_b[base + l] += Cs;
                                        }
                                    }
                                } else {
                                    xb0 = _mm256_and_pd(xb0, in0);
                                    xb1 = _mm256_and_pd(xb1, in1);
                                    _mm_storeu_si128((__m128i *)(b8 + 0), _mm256_cvttpd_epi32(xb0));
                                    _mm_storeu_si128((__m128i *)(b8 + 4), _mm256_cvttpd_epi32(xb1));
                                    for (int l = 0; l < 8; l++) {
                                        if ((mask_in >> l) & 1) {
                                            if (need_col_phase) {
                                                ci8[l] = vn_col_lookup_find(col_lk, fdb_c[base + l] + fddb_c[base + l] * t, fddb_c[base + l]);
                                                ptrs[l] = seg_p + (size_t)ci8[l] * col_stride + (size_t)b8[l] * 4u;
                                            } else {
                                                ptrs[l] = seg_p + col_off_b[base + l] + (size_t)b8[l] * 4u;
                                            }
                                            A_b[base + l] += As; B_b[base + l] += Bs; C_b[base + l] += Cs;
                                        } else {
                                            ci8[l] = 0;
                                            ptrs[l] = zero4;
                                        }
                                    }
                                }

                                __m256 zar, zai, zbr, zbi;
                                if (__builtin_expect(n_det == 1, 1)) {
                                    load8_fab_ps(ptrs[0], ptrs[1], ptrs[2], ptrs[3],
                                                 ptrs[4], ptrs[5], ptrs[6], ptrs[7],
                                                 &zar, &zai, &zbr, &zbi);
                                } else {
                                    load8_fab_multidet_ps(ptrs, n_det, det_stride, zero4, &zar, &zai, &zbr, &zbi);
                                }

                                __m256 cr = zr, sr = zi;
                                if (need_col_phase) {
                                    float cfr8[8], cfi8[8];
                                    for (int l = 0; l < 8; l++) { cfr8[l] = col_cr_f[ci8[l]]; cfi8[l] = col_sr_f[ci8[l]]; }
                                    __m256 cfr = _mm256_loadu_ps(cfr8), cfi = _mm256_loadu_ps(cfi8);
                                    cr = cmulr_ps(zr, zi, cfr, cfi);
                                    sr = cmuli_ps(zr, zi, cfr, cfi);
                                }

                                if (use_avx2_fft) {
                                    size_t off_v = ((size_t)v * (size_t)N_fft + (size_t)j) * 8u;
                                    _mm256_store_ps(va_r + off_v, cmulr_ps(zar, zai, cr, sr));
                                    _mm256_store_ps(va_i + off_v, cmuli_ps(zar, zai, cr, sr));
                                    _mm256_store_ps(vb_r + off_v, cmulr_ps(zbr, zbi, cr, sr));
                                    _mm256_store_ps(vb_i + off_v, cmuli_ps(zbr, zbi, cr, sr));
                                } else {
                                    float tar[8], tai[8], tbr[8], tbi[8];
                                    _mm256_storeu_ps(tar, cmulr_ps(zar, zai, cr, sr));
                                    _mm256_storeu_ps(tai, cmuli_ps(zar, zai, cr, sr));
                                    _mm256_storeu_ps(tbr, cmulr_ps(zbr, zbi, cr, sr));
                                    _mm256_storeu_ps(tbi, cmuli_ps(zbr, zbi, cr, sr));
                                    int64_t l_max = (base + 8 <= bn) ? 8 : (bn - base);
                                    for (int64_t l = 0; l < l_max; l++) {
                                        size_t idx = (size_t)(base + l) * (size_t)G + (size_t)j;
                                        va_r[idx] = tar[l]; va_i[idx] = tai[l];
                                        vb_r[idx] = tbr[l]; vb_i[idx] = tbi[l];
                                    }
                                }

                                if (use_rec && !is_last) {
                                    __m256 e1r = _mm256_load_ps(hot[v].e1r);
                                    __m256 e1i = _mm256_load_ps(hot[v].e1i);
                                    _mm256_store_ps(hot[v].zr, cmulr_ps(zr, zi, e1r, e1i));
                                    _mm256_store_ps(hot[v].zi, cmuli_ps(zr, zi, e1r, e1i));
                                    if (max_mode >= 1) {
                                        __m256 e2r = _mm256_load_ps(hi[v].e2r);
                                        __m256 e2i = _mm256_load_ps(hi[v].e2i);
                                        _mm256_store_ps(hot[v].e1r, cmulr_ps(e1r, e1i, e2r, e2i));
                                        _mm256_store_ps(hot[v].e1i, cmuli_ps(e1r, e1i, e2r, e2i));
                                        if (max_mode == 2) {
                                            __m256 e3r = _mm256_load_ps(hi[v].e3r);
                                            __m256 e3i = _mm256_load_ps(hi[v].e3i);
                                            _mm256_store_ps(hi[v].e2r, cmulr_ps(e2r, e2i, e3r, e3i));
                                            _mm256_store_ps(hi[v].e2i, cmuli_ps(e2r, e2i, e3r, e3i));
                                        }
                                    }
                                }
                            }
                        }
                    }

                    /* Stage 2: On-grid per-block child evaluation (8-block-wide AVX2 FFT for pow2 <= 256, FFTW otherwise). */
                    if (use_avx2_fft) {
                        for (int64_t v = 0; v < n_vec; v++) {
                            size_t base_v = (size_t)v * (size_t)N_fft * 8u;
                            float *ar_v = va_r + base_v, *ai_v = va_i + base_v;
                            float *br_v = vb_r + base_v, *bi_v = vb_i + base_v;
                            if (N_fft > G) {
                                size_t zbytes = (size_t)(N_fft - G) * 8u * sizeof(float);
                                memset(ar_v + (size_t)G * 8u, 0, zbytes);
                                memset(ai_v + (size_t)G * 8u, 0, zbytes);
                                memset(br_v + (size_t)G * 8u, 0, zbytes);
                                memset(bi_v + (size_t)G * 8u, 0, zbytes);
                            }
                            xfft_radix2_8blk_avx2(ar_v, ai_v, N_fft, tw_r, tw_i, bitrev);
                            xfft_radix2_8blk_avx2(br_v, bi_v, N_fft, tw_r, tw_i, bitrev);
                            int64_t l_max = (v * 8 + 8 <= bn) ? 8 : (bn - v * 8);
                            for (int64_t l = 0; l < l_max; l++) {
                                int64_t bi = v * 8 + l;
                                double A = fast_const_off ? blk_A[g] : A_b[bi];
                                double B = fast_const_off ? blk_B[g] : B_b[bi];
                                double C = fast_const_off ? blk_C[g] : C_b[bi];
                                double D = A * B - C * C;
                                if (D <= 1.0e-12 * (A * B + 1.0e-300)) continue;
                                total_fft_calls += 2u;
                                const double invD2 = 2.0 / D;
                                const double cB = B * invD2, cA = A * invD2, cC = -2.0 * C * invD2;
                                int64_t a_idx = blk_start[b0 + bi], e_idx = blk_start[b0 + bi + 1];
                                for (int64_t k = a_idx; k < e_idx; k++) {
                                    size_t idx = (size_t)kid_km[k] * 8u + (size_t)l;
                                    double far = ar_v[idx], fai = ai_v[idx];
                                    double fbr = br_v[idx], fbi = bi_v[idx];
                                    stat_b[k - k_lo] += (float)(cB * (far * far + fai * fai) +
                                                                cA * (fbr * fbr + fbi * fbi) +
                                                                cC * (far * fbr + fai * fbi));
                                }
                            }
                        }
                        continue;
                    }
                    for (int64_t bi = 0; bi < bn; bi++) {
                        double A = fast_const_off ? blk_A[g] : A_b[bi];
                        double B = fast_const_off ? blk_B[g] : B_b[bi];
                        double C = fast_const_off ? blk_C[g] : C_b[bi];
                        double D = A * B - C * C;
                        if (D <= 1.0e-12 * (A * B + 1.0e-300)) continue;
                        int64_t a_idx = blk_start[b0 + bi], e_idx = blk_start[b0 + bi + 1];
                        const float *ar_p = va_r + (size_t)bi * (size_t)G;
                        const float *ai_p = va_i + (size_t)bi * (size_t)G;
                        const float *br_p = vb_r + (size_t)bi * (size_t)G;
                        const float *bi_p = vb_i + (size_t)bi * (size_t)G;

#ifdef VN_HAVE_FFTW
                        for (int32_t j = 0; j < G; j++) { fft_in[j][0] = ar_p[j]; fft_in[j][1] = ai_p[j]; }
                        if (N_fft > G) memset(fft_in + G, 0, (size_t)(N_fft - G) * sizeof(fftwf_complex));
                        fftwf_execute_dft(plan, fft_in, fft_oa);
                        for (int32_t j = 0; j < G; j++) { fft_in[j][0] = br_p[j]; fft_in[j][1] = bi_p[j]; }
                        if (N_fft > G) memset(fft_in + G, 0, (size_t)(N_fft - G) * sizeof(fftwf_complex));
                        fftwf_execute_dft(plan, fft_in, fft_ob);
#else
                        memcpy(fft_ir, ar_p, (size_t)G * sizeof(float));
                        memcpy(fft_ii, ai_p, (size_t)G * sizeof(float));
                        if (N_fft > G) {
                            memset(fft_ir + G, 0, (size_t)(N_fft - G) * sizeof(float));
                            memset(fft_ii + G, 0, (size_t)(N_fft - G) * sizeof(float));
                        }
                        dft_forward_fallback(fft_ir, fft_ii, fft_oar, fft_oai, N_fft);
                        memcpy(fft_ir, br_p, (size_t)G * sizeof(float));
                        memcpy(fft_ii, bi_p, (size_t)G * sizeof(float));
                        if (N_fft > G) {
                            memset(fft_ir + G, 0, (size_t)(N_fft - G) * sizeof(float));
                            memset(fft_ii + G, 0, (size_t)(N_fft - G) * sizeof(float));
                        }
                        dft_forward_fallback(fft_ir, fft_ii, fft_obr, fft_obi, N_fft);
#endif
                        total_fft_calls += 2u;
                        const double invD2 = 2.0 / D;
                        const double cB = B * invD2, cA = A * invD2, cC = -2.0 * C * invD2;
                        for (int64_t k = a_idx; k < e_idx; k++) {
                            int32_t km = kid_km[k];
#ifdef VN_HAVE_FFTW
                            double far = fft_oa[km][0], fai = fft_oa[km][1];
                            double fbr = fft_ob[km][0], fbi = fft_ob[km][1];
#else
                            double far = fft_oar[km], fai = fft_oai[km];
                            double fbr = fft_obr[km], fbi = fft_obi[km];
#endif
                            stat_b[k - k_lo] += (float)(cB * (far * far + fai * fai) +
                                                        cA * (fbr * fbr + fbi * fbi) +
                                                        cC * (far * fbr + fai * fbi));
                        }
                    }
                }
                for (int64_t k = k_lo; k < k_hi; k++) stat[items[k].orig_idx] = stat_b[k - k_lo];
            }
        }
        if (!xblk_tls) free(xblk_slab);
#ifdef VN_HAVE_FFTW
        if (fft_in) fftwf_free(fft_in);
        if (fft_oa) fftwf_free(fft_oa);
        if (fft_ob) fftwf_free(fft_ob);
#else
        free(fft_ir); free(fft_ii); free(fft_oar); free(fft_oai); free(fft_obr); free(fft_obi);
#endif
    }

#ifdef VN_HAVE_FFTW
    if (plan) {
        #pragma omp critical(vn_fftw_plan)
        fftwf_destroy_plan(plan);
    }
#endif
    free(kid_km);
    free(blk_A); free(blk_B); free(blk_C);
    free(col_cr_f); free(col_sr_f);
    free(blk_start); free(items);

    if (oom_flag) return VN_ENOMEM;
    uint64_t total_active_terms = (uint64_t)n_blocks * (uint64_t)M_act;
    vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
    vn_count(cnt, VN_U_CHILD_TERM, total_active_terms);
    vn_count(cnt, VN_U_SEGCOMB_FLOP,
             total_active_terms * 52u + (uint64_t)n_blocks * 300u + (uint64_t)tpl->n * (8u * (uint64_t)N + 20u));
    if (use_fft_grid && total_fft_calls > 0) {
        vn_count_fft(cnt, N_fft, total_fft_calls);
    }
    return VN_OK;
}

/* Exact sin-free algebraic 4-tap matched Dirichlet weights (unit noise gain, identical to sinc(del-(m-1))/norm). */
static inline void d4_weights_exact_ps(float del, float w[4]) {
    float d1 = 1.0f - del;
    float dd = del * d1;
    float v0 = -dd / (1.0f + del);
    float v1 = d1;
    float v2 = del;
    float v3 = -dd / (2.0f - del);
    float inv_n = 1.0f / sqrtf(v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3);
    w[0] = v0 * inv_n;
    w[1] = v1 * inv_n;
    w[2] = v2 * inv_n;
    w[3] = v3 * inv_n;
}

static inline __m128 d4_tap4_m128(const float *p, const float w[4]) {
    __m128 acc = _mm_mul_ps(_mm_set1_ps(w[0]), _mm_loadu_ps(p + 0));
    acc = _mm_fmadd_ps(_mm_set1_ps(w[1]), _mm_loadu_ps(p + 4), acc);
    acc = _mm_fmadd_ps(_mm_set1_ps(w[2]), _mm_loadu_ps(p + 8), acc);
    acc = _mm_fmadd_ps(_mm_set1_ps(w[3]), _mm_loadu_ps(p + 12), acc);
    return acc;
}

static inline void d4_load8_fab_ps(const float *seg_p, const uint32_t *o, const float (*w)[4],
                                   __m256 *sar, __m256 *sai, __m256 *sbr, __m256 *sbi) {
    __m128 m0 = d4_tap4_m128(seg_p + o[0], w[0]);
    __m128 m1 = d4_tap4_m128(seg_p + o[1], w[1]);
    __m128 m2 = d4_tap4_m128(seg_p + o[2], w[2]);
    __m128 m3 = d4_tap4_m128(seg_p + o[3], w[3]);
    __m128 m4 = d4_tap4_m128(seg_p + o[4], w[4]);
    __m128 m5 = d4_tap4_m128(seg_p + o[5], w[5]);
    __m128 m6 = d4_tap4_m128(seg_p + o[6], w[6]);
    __m128 m7 = d4_tap4_m128(seg_p + o[7], w[7]);
    __m256 a0 = _mm256_insertf128_ps(_mm256_castps128_ps256(m0), m4, 1);
    __m256 a1 = _mm256_insertf128_ps(_mm256_castps128_ps256(m1), m5, 1);
    __m256 a2 = _mm256_insertf128_ps(_mm256_castps128_ps256(m2), m6, 1);
    __m256 a3 = _mm256_insertf128_ps(_mm256_castps128_ps256(m3), m7, 1);
    __m256 t0 = _mm256_unpacklo_ps(a0, a1);
    __m256 t1 = _mm256_unpackhi_ps(a0, a1);
    __m256 t2 = _mm256_unpacklo_ps(a2, a3);
    __m256 t3 = _mm256_unpackhi_ps(a2, a3);
    *sar = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(1, 0, 1, 0));
    *sai = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(3, 2, 3, 2));
    *sbr = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(1, 0, 1, 0));
    *sbi = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(3, 2, 3, 2));
}

static inline void d4_load8_fab_samebin_ps(const float *p, __m256 w0, __m256 w1, __m256 w2, __m256 w3,
                                           __m256 *sar, __m256 *sai, __m256 *sbr, __m256 *sbi) {
    __m256 ar = _mm256_mul_ps(w0, _mm256_broadcast_ss(p +  0));
    __m256 ai = _mm256_mul_ps(w0, _mm256_broadcast_ss(p +  1));
    __m256 br = _mm256_mul_ps(w0, _mm256_broadcast_ss(p +  2));
    __m256 bi = _mm256_mul_ps(w0, _mm256_broadcast_ss(p +  3));
    ar = _mm256_fmadd_ps(w1, _mm256_broadcast_ss(p +  4), ar);
    ai = _mm256_fmadd_ps(w1, _mm256_broadcast_ss(p +  5), ai);
    br = _mm256_fmadd_ps(w1, _mm256_broadcast_ss(p +  6), br);
    bi = _mm256_fmadd_ps(w1, _mm256_broadcast_ss(p +  7), bi);
    ar = _mm256_fmadd_ps(w2, _mm256_broadcast_ss(p +  8), ar);
    ai = _mm256_fmadd_ps(w2, _mm256_broadcast_ss(p +  9), ai);
    br = _mm256_fmadd_ps(w2, _mm256_broadcast_ss(p + 10), br);
    bi = _mm256_fmadd_ps(w2, _mm256_broadcast_ss(p + 11), bi);
    *sar = _mm256_fmadd_ps(w3, _mm256_broadcast_ss(p + 12), ar);
    *sai = _mm256_fmadd_ps(w3, _mm256_broadcast_ss(p + 13), ai);
    *sbr = _mm256_fmadd_ps(w3, _mm256_broadcast_ss(p + 14), br);
    *sbi = _mm256_fmadd_ps(w3, _mm256_broadcast_ss(p + 15), bi);
}

#define D4_STEP_ACC(LOAD_CALL, ADV_Z) do { \
    LOAD_CALL; \
    far = _mm256_fmadd_ps(sar, zr, _mm256_fnmadd_ps(sai, zi, far)); \
    fai = _mm256_fmadd_ps(sar, zi, _mm256_fmadd_ps(sai, zr, fai)); \
    fbr = _mm256_fmadd_ps(sbr, zr, _mm256_fnmadd_ps(sbi, zi, fbr)); \
    fbi = _mm256_fmadd_ps(sbr, zi, _mm256_fmadd_ps(sbi, zr, fbi)); \
    if (ADV_Z) { __m256 nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr; } \
} while (0)

/* Outlined zero-spill 4-segment Dirichlet-4 leaf kernel with same-bin SoA broadcast fast path. */
static __attribute__((noinline)) void segcomb_d4_a4_leaf(
    int64_t n_vec, const uint32_t *restrict off_d4, const float (*restrict w_d4)[4],
    const float *restrict w0_s, const float *restrict w1_s,
    const float *restrict w2_s, const float *restrict w3_s,
    seg_v8_hot *restrict hot,
    const float *sp0, const float *sp1, const float *sp2, const float *sp3,
    int in_mode, int out_mode,
    double *restrict acc_S, double *restrict acc_far, double *restrict acc_fai,
    double *restrict acc_fbr, double *restrict acc_fbi,
    double B2, double A2, double C4) {
    const int adv_last = (out_mode == 0);
    const __m256d vB2 = _mm256_set1_pd(B2);
    const __m256d vA2 = _mm256_set1_pd(A2);
    const __m256d vC4 = _mm256_set1_pd(C4);
    for (int64_t v = 0; v < n_vec; v++) {
        int64_t base = v * 8;
        const uint32_t *o = off_d4 + base;
        const __m256 e1r = _mm256_load_ps(hot[v].e1r);
        const __m256 e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far, fai, fbr, fbi, zr, zi, sar, sai, sbr, sbi;
        if (o[0] == o[7]) {
            const uint32_t ob = o[0];
            const __m256 w0 = _mm256_load_ps(w0_s + base);
            const __m256 w1 = _mm256_load_ps(w1_s + base);
            const __m256 w2 = _mm256_load_ps(w2_s + base);
            const __m256 w3 = _mm256_load_ps(w3_s + base);
            d4_load8_fab_samebin_ps(sp0 + ob, w0, w1, w2, w3, &sar, &sai, &sbr, &sbi);
            if (in_mode == 0) {
                far = sar; fai = sai; fbr = sbr; fbi = sbi;
                zr = e1r; zi = e1i;
            } else {
                zr = _mm256_load_ps(hot[v].zr);
                zi = _mm256_load_ps(hot[v].zi);
                if (in_mode == 1) {
                    far = cmulr_ps(sar, sai, zr, zi); fai = cmuli_ps(sar, sai, zr, zi);
                    fbr = cmulr_ps(sbr, sbi, zr, zi); fbi = cmuli_ps(sbr, sbi, zr, zi);
                } else {
                    far = _mm256_fmadd_ps(sar, zr, _mm256_fnmadd_ps(sai, zi, _mm256_load_ps(hot[v].far)));
                    fai = _mm256_fmadd_ps(sar, zi, _mm256_fmadd_ps(sai, zr, _mm256_load_ps(hot[v].fai)));
                    fbr = _mm256_fmadd_ps(sbr, zr, _mm256_fnmadd_ps(sbi, zi, _mm256_load_ps(hot[v].fbr)));
                    fbi = _mm256_fmadd_ps(sbr, zi, _mm256_fmadd_ps(sbi, zr, _mm256_load_ps(hot[v].fbi)));
                }
                __m256 nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
            }
            D4_STEP_ACC(d4_load8_fab_samebin_ps(sp1 + ob, w0, w1, w2, w3, &sar, &sai, &sbr, &sbi), 1);
            D4_STEP_ACC(d4_load8_fab_samebin_ps(sp2 + ob, w0, w1, w2, w3, &sar, &sai, &sbr, &sbi), 1);
            D4_STEP_ACC(d4_load8_fab_samebin_ps(sp3 + ob, w0, w1, w2, w3, &sar, &sai, &sbr, &sbi), adv_last);
        } else {
            const float (*w)[4] = w_d4 + base;
            d4_load8_fab_ps(sp0, o, w, &sar, &sai, &sbr, &sbi);
            if (in_mode == 0) {
                far = sar; fai = sai; fbr = sbr; fbi = sbi;
                zr = e1r; zi = e1i;
            } else {
                zr = _mm256_load_ps(hot[v].zr);
                zi = _mm256_load_ps(hot[v].zi);
                if (in_mode == 1) {
                    far = cmulr_ps(sar, sai, zr, zi); fai = cmuli_ps(sar, sai, zr, zi);
                    fbr = cmulr_ps(sbr, sbi, zr, zi); fbi = cmuli_ps(sbr, sbi, zr, zi);
                } else {
                    far = _mm256_fmadd_ps(sar, zr, _mm256_fnmadd_ps(sai, zi, _mm256_load_ps(hot[v].far)));
                    fai = _mm256_fmadd_ps(sar, zi, _mm256_fmadd_ps(sai, zr, _mm256_load_ps(hot[v].fai)));
                    fbr = _mm256_fmadd_ps(sbr, zr, _mm256_fnmadd_ps(sbi, zi, _mm256_load_ps(hot[v].fbr)));
                    fbi = _mm256_fmadd_ps(sbr, zi, _mm256_fmadd_ps(sbi, zr, _mm256_load_ps(hot[v].fbi)));
                }
                __m256 nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
            }
            D4_STEP_ACC(d4_load8_fab_ps(sp1, o, w, &sar, &sai, &sbr, &sbi), 1);
            D4_STEP_ACC(d4_load8_fab_ps(sp2, o, w, &sar, &sai, &sbr, &sbi), 1);
            D4_STEP_ACC(d4_load8_fab_ps(sp3, o, w, &sar, &sai, &sbr, &sbi), adv_last);
        }
        if (out_mode == 1) {
            assemble_2f_add_ps_to_pd8(acc_S + base, far, fai, fbr, fbi, vB2, vA2, vC4);
        } else if (out_mode == 2) {
            flush_ps_to_pd8(acc_far + base, far);
            flush_ps_to_pd8(acc_fai + base, fai);
            flush_ps_to_pd8(acc_fbr + base, fbr);
            flush_ps_to_pd8(acc_fbi + base, fbi);
        } else {
            _mm256_store_ps(hot[v].far, far);
            _mm256_store_ps(hot[v].fai, fai);
            _mm256_store_ps(hot[v].fbr, fbr);
            _mm256_store_ps(hot[v].fbi, fbi);
            _mm256_store_ps(hot[v].zr, zr);
            _mm256_store_ps(hot[v].zi, zi);
        }
    }
}

/* Outlined tail (cnt = 1..3) Dirichlet-4 leaf kernel with same-bin SoA broadcast fast path. */
static __attribute__((noinline)) void segcomb_d4_ak_leaf(
    int64_t n_vec, const uint32_t *restrict off_d4, const float (*restrict w_d4)[4],
    const float *restrict w0_s, const float *restrict w1_s,
    const float *restrict w2_s, const float *restrict w3_s,
    seg_v8_hot *restrict hot,
    const float *const *sp_g, int32_t cnt,
    int in_mode, int out_mode,
    double *restrict acc_S, double *restrict acc_far, double *restrict acc_fai,
    double *restrict acc_fbr, double *restrict acc_fbi,
    double B2, double A2, double C4) {
    const int is_last_grp = (out_mode != 0);
    const __m256d vB2 = _mm256_set1_pd(B2);
    const __m256d vA2 = _mm256_set1_pd(A2);
    const __m256d vC4 = _mm256_set1_pd(C4);
    for (int64_t v = 0; v < n_vec; v++) {
        int64_t base = v * 8;
        const uint32_t *o = off_d4 + base;
        const __m256 e1r = _mm256_load_ps(hot[v].e1r);
        const __m256 e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far, fai, fbr, fbi, zr, zi, sar, sai, sbr, sbi;
        if (o[0] == o[7]) {
            const uint32_t ob = o[0];
            const __m256 w0 = _mm256_load_ps(w0_s + base);
            const __m256 w1 = _mm256_load_ps(w1_s + base);
            const __m256 w2 = _mm256_load_ps(w2_s + base);
            const __m256 w3 = _mm256_load_ps(w3_s + base);
            d4_load8_fab_samebin_ps(sp_g[0] + ob, w0, w1, w2, w3, &sar, &sai, &sbr, &sbi);
            if (in_mode == 0) {
                far = sar; fai = sai; fbr = sbr; fbi = sbi;
                zr = e1r; zi = e1i;
            } else {
                zr = _mm256_load_ps(hot[v].zr);
                zi = _mm256_load_ps(hot[v].zi);
                if (in_mode == 1) {
                    far = cmulr_ps(sar, sai, zr, zi); fai = cmuli_ps(sar, sai, zr, zi);
                    fbr = cmulr_ps(sbr, sbi, zr, zi); fbi = cmuli_ps(sbr, sbi, zr, zi);
                } else {
                    far = _mm256_fmadd_ps(sar, zr, _mm256_fnmadd_ps(sai, zi, _mm256_load_ps(hot[v].far)));
                    fai = _mm256_fmadd_ps(sar, zi, _mm256_fmadd_ps(sai, zr, _mm256_load_ps(hot[v].fai)));
                    fbr = _mm256_fmadd_ps(sbr, zr, _mm256_fnmadd_ps(sbi, zi, _mm256_load_ps(hot[v].fbr)));
                    fbi = _mm256_fmadd_ps(sbr, zi, _mm256_fmadd_ps(sbi, zr, _mm256_load_ps(hot[v].fbi)));
                }
                if (cnt > 1 || !is_last_grp) {
                    __m256 nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
                }
            }
            for (int32_t k = 1; k < cnt; k++) {
                D4_STEP_ACC(d4_load8_fab_samebin_ps(sp_g[k] + ob, w0, w1, w2, w3, &sar, &sai, &sbr, &sbi),
                            (k + 1 < cnt || !is_last_grp));
            }
        } else {
            const float (*w)[4] = w_d4 + base;
            d4_load8_fab_ps(sp_g[0], o, w, &sar, &sai, &sbr, &sbi);
            if (in_mode == 0) {
                far = sar; fai = sai; fbr = sbr; fbi = sbi;
                zr = e1r; zi = e1i;
            } else {
                zr = _mm256_load_ps(hot[v].zr);
                zi = _mm256_load_ps(hot[v].zi);
                if (in_mode == 1) {
                    far = cmulr_ps(sar, sai, zr, zi); fai = cmuli_ps(sar, sai, zr, zi);
                    fbr = cmulr_ps(sbr, sbi, zr, zi); fbi = cmuli_ps(sbr, sbi, zr, zi);
                } else {
                    far = _mm256_fmadd_ps(sar, zr, _mm256_fnmadd_ps(sai, zi, _mm256_load_ps(hot[v].far)));
                    fai = _mm256_fmadd_ps(sar, zi, _mm256_fmadd_ps(sai, zr, _mm256_load_ps(hot[v].fai)));
                    fbr = _mm256_fmadd_ps(sbr, zr, _mm256_fnmadd_ps(sbi, zi, _mm256_load_ps(hot[v].fbr)));
                    fbi = _mm256_fmadd_ps(sbr, zi, _mm256_fmadd_ps(sbi, zr, _mm256_load_ps(hot[v].fbi)));
                }
                if (cnt > 1 || !is_last_grp) {
                    __m256 nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
                }
            }
            for (int32_t k = 1; k < cnt; k++) {
                D4_STEP_ACC(d4_load8_fab_ps(sp_g[k], o, w, &sar, &sai, &sbr, &sbi),
                            (k + 1 < cnt || !is_last_grp));
            }
        }
        if (out_mode == 1) {
            assemble_2f_add_ps_to_pd8(acc_S + base, far, fai, fbr, fbi, vB2, vA2, vC4);
        } else if (out_mode == 2) {
            flush_ps_to_pd8(acc_far + base, far);
            flush_ps_to_pd8(acc_fai + base, fai);
            flush_ps_to_pd8(acc_fbr + base, fbr);
            flush_ps_to_pd8(acc_fbi + base, fbi);
        } else {
            _mm256_store_ps(hot[v].far, far);
            _mm256_store_ps(hot[v].fai, fai);
            _mm256_store_ps(hot[v].fbr, fbr);
            _mm256_store_ps(hot[v].fbi, fbi);
            _mm256_store_ps(hot[v].zr, zr);
            _mm256_store_ps(hot[v].zi, zi);
        }
    }
}
#undef D4_STEP_ACC

static inline __m128 d4_tap4_mdet_m128(const float *p, const float w[4], int32_t n_det, size_t det_stride) {
    __m128 b0 = _mm_loadu_ps(p + 0), b1 = _mm_loadu_ps(p + 4);
    __m128 b2 = _mm_loadu_ps(p + 8), b3 = _mm_loadu_ps(p + 12);
    if (__builtin_expect(n_det == 2, 1)) {
        const float *pd = p + det_stride;
        b0 = _mm_add_ps(b0, _mm_loadu_ps(pd + 0));
        b1 = _mm_add_ps(b1, _mm_loadu_ps(pd + 4));
        b2 = _mm_add_ps(b2, _mm_loadu_ps(pd + 8));
        b3 = _mm_add_ps(b3, _mm_loadu_ps(pd + 12));
    } else {
        for (int32_t d = 1; d < n_det; d++) {
            const float *pd = p + (size_t)d * det_stride;
            b0 = _mm_add_ps(b0, _mm_loadu_ps(pd + 0));
            b1 = _mm_add_ps(b1, _mm_loadu_ps(pd + 4));
            b2 = _mm_add_ps(b2, _mm_loadu_ps(pd + 8));
            b3 = _mm_add_ps(b3, _mm_loadu_ps(pd + 12));
        }
    }
    __m128 acc = _mm_mul_ps(_mm_set1_ps(w[0]), b0);
    acc = _mm_fmadd_ps(_mm_set1_ps(w[1]), b1, acc);
    acc = _mm_fmadd_ps(_mm_set1_ps(w[2]), b2, acc);
    acc = _mm_fmadd_ps(_mm_set1_ps(w[3]), b3, acc);
    return acc;
}

static inline void d4_load8_fab_mdet_ps(const float *seg_p, const uint32_t *o, const float (*w)[4],
                                        int32_t n_det, size_t det_stride,
                                        __m256 *sar, __m256 *sai, __m256 *sbr, __m256 *sbi) {
    __m128 m0 = d4_tap4_mdet_m128(seg_p + o[0], w[0], n_det, det_stride);
    __m128 m1 = d4_tap4_mdet_m128(seg_p + o[1], w[1], n_det, det_stride);
    __m128 m2 = d4_tap4_mdet_m128(seg_p + o[2], w[2], n_det, det_stride);
    __m128 m3 = d4_tap4_mdet_m128(seg_p + o[3], w[3], n_det, det_stride);
    __m128 m4 = d4_tap4_mdet_m128(seg_p + o[4], w[4], n_det, det_stride);
    __m128 m5 = d4_tap4_mdet_m128(seg_p + o[5], w[5], n_det, det_stride);
    __m128 m6 = d4_tap4_mdet_m128(seg_p + o[6], w[6], n_det, det_stride);
    __m128 m7 = d4_tap4_mdet_m128(seg_p + o[7], w[7], n_det, det_stride);
    __m256 a0 = _mm256_insertf128_ps(_mm256_castps128_ps256(m0), m4, 1);
    __m256 a1 = _mm256_insertf128_ps(_mm256_castps128_ps256(m1), m5, 1);
    __m256 a2 = _mm256_insertf128_ps(_mm256_castps128_ps256(m2), m6, 1);
    __m256 a3 = _mm256_insertf128_ps(_mm256_castps128_ps256(m3), m7, 1);
    __m256 t0 = _mm256_unpacklo_ps(a0, a1), t1 = _mm256_unpackhi_ps(a0, a1);
    __m256 t2 = _mm256_unpacklo_ps(a2, a3), t3 = _mm256_unpackhi_ps(a2, a3);
    *sar = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(1, 0, 1, 0));
    *sai = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(3, 2, 3, 2));
    *sbr = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(1, 0, 1, 0));
    *sbi = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(3, 2, 3, 2));
}

static inline void d4_load8_fab_samebin_mdet_ps(const float *p, int32_t n_det, size_t det_stride,
                                                __m256 w0, __m256 w1, __m256 w2, __m256 w3,
                                                __m256 *sar, __m256 *sai, __m256 *sbr, __m256 *sbi) {
    __m128 b0 = _mm_loadu_ps(p + 0), b1 = _mm_loadu_ps(p + 4);
    __m128 b2 = _mm_loadu_ps(p + 8), b3 = _mm_loadu_ps(p + 12);
    if (__builtin_expect(n_det == 2, 1)) {
        const float *pd = p + det_stride;
        b0 = _mm_add_ps(b0, _mm_loadu_ps(pd + 0));
        b1 = _mm_add_ps(b1, _mm_loadu_ps(pd + 4));
        b2 = _mm_add_ps(b2, _mm_loadu_ps(pd + 8));
        b3 = _mm_add_ps(b3, _mm_loadu_ps(pd + 12));
    } else {
        for (int32_t d = 1; d < n_det; d++) {
            const float *pd = p + (size_t)d * det_stride;
            b0 = _mm_add_ps(b0, _mm_loadu_ps(pd + 0));
            b1 = _mm_add_ps(b1, _mm_loadu_ps(pd + 4));
            b2 = _mm_add_ps(b2, _mm_loadu_ps(pd + 8));
            b3 = _mm_add_ps(b3, _mm_loadu_ps(pd + 12));
        }
    }
    float buf[16];
    _mm_storeu_ps(buf + 0, b0); _mm_storeu_ps(buf + 4, b1);
    _mm_storeu_ps(buf + 8, b2); _mm_storeu_ps(buf + 12, b3);
    d4_load8_fab_samebin_ps(buf, w0, w1, w2, w3, sar, sai, sbr, sbi);
}

/* Outlined multi-detector (n_det >= 2) Dirichlet-4 leaf kernel (same-bin SoA broadcast + general). */
static __attribute__((noinline)) void segcomb_d4_mdet_leaf(
    int64_t n_vec, const uint32_t *restrict off_d4, const float (*restrict w_d4)[4],
    const float *restrict w0_s, const float *restrict w1_s,
    const float *restrict w2_s, const float *restrict w3_s,
    seg_v8_hot *restrict hot,
    const float *const *sp_g, int32_t cnt, int32_t n_det, size_t det_stride,
    int in_mode, int out_mode,
    double *restrict acc_S, double *restrict acc_far, double *restrict acc_fai,
    double *restrict acc_fbr, double *restrict acc_fbi,
    double B2, double A2, double C4) {
    const int is_last_grp = (out_mode != 0);
    const __m256d vB2 = _mm256_set1_pd(B2), vA2 = _mm256_set1_pd(A2), vC4 = _mm256_set1_pd(C4);
    for (int64_t v = 0; v < n_vec; v++) {
        int64_t base = v * 8;
        const uint32_t *o = off_d4 + base;
        const int same_bin = (o[0] == o[7]);
        const __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
        __m256 far, fai, fbr, fbi, zr, zi, sar, sai, sbr, sbi;
        __m256 w0 = _mm256_setzero_ps(), w1 = _mm256_setzero_ps(), w2 = _mm256_setzero_ps(), w3 = _mm256_setzero_ps();
        const float (*w)[4] = w_d4 + base;
        if (same_bin) {
            w0 = _mm256_load_ps(w0_s + base); w1 = _mm256_load_ps(w1_s + base);
            w2 = _mm256_load_ps(w2_s + base); w3 = _mm256_load_ps(w3_s + base);
            d4_load8_fab_samebin_mdet_ps(sp_g[0] + o[0], n_det, det_stride, w0, w1, w2, w3, &sar, &sai, &sbr, &sbi);
        } else {
            d4_load8_fab_mdet_ps(sp_g[0], o, w, n_det, det_stride, &sar, &sai, &sbr, &sbi);
        }
        if (in_mode == 0) {
            far = sar; fai = sai; fbr = sbr; fbi = sbi;
            zr = e1r; zi = e1i;
        } else {
            zr = _mm256_load_ps(hot[v].zr); zi = _mm256_load_ps(hot[v].zi);
            if (in_mode == 1) {
                far = cmulr_ps(sar, sai, zr, zi); fai = cmuli_ps(sar, sai, zr, zi);
                fbr = cmulr_ps(sbr, sbi, zr, zi); fbi = cmuli_ps(sbr, sbi, zr, zi);
            } else {
                far = _mm256_fmadd_ps(sar, zr, _mm256_fnmadd_ps(sai, zi, _mm256_load_ps(hot[v].far)));
                fai = _mm256_fmadd_ps(sar, zi, _mm256_fmadd_ps(sai, zr, _mm256_load_ps(hot[v].fai)));
                fbr = _mm256_fmadd_ps(sbr, zr, _mm256_fnmadd_ps(sbi, zi, _mm256_load_ps(hot[v].fbr)));
                fbi = _mm256_fmadd_ps(sbr, zi, _mm256_fmadd_ps(sbi, zr, _mm256_load_ps(hot[v].fbi)));
            }
            if (cnt > 1 || !is_last_grp) {
                __m256 nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
            }
        }
        if (same_bin) {
            for (int32_t k = 1; k < cnt; k++) {
                d4_load8_fab_samebin_mdet_ps(sp_g[k] + o[0], n_det, det_stride, w0, w1, w2, w3, &sar, &sai, &sbr, &sbi);
                far = _mm256_fmadd_ps(sar, zr, _mm256_fnmadd_ps(sai, zi, far));
                fai = _mm256_fmadd_ps(sar, zi, _mm256_fmadd_ps(sai, zr, fai));
                fbr = _mm256_fmadd_ps(sbr, zr, _mm256_fnmadd_ps(sbi, zi, fbr));
                fbi = _mm256_fmadd_ps(sbr, zi, _mm256_fmadd_ps(sbi, zr, fbi));
                if (k + 1 < cnt || !is_last_grp) {
                    __m256 nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
                }
            }
        } else {
            for (int32_t k = 1; k < cnt; k++) {
                d4_load8_fab_mdet_ps(sp_g[k], o, w, n_det, det_stride, &sar, &sai, &sbr, &sbi);
                far = _mm256_fmadd_ps(sar, zr, _mm256_fnmadd_ps(sai, zi, far));
                fai = _mm256_fmadd_ps(sar, zi, _mm256_fmadd_ps(sai, zr, fai));
                fbr = _mm256_fmadd_ps(sbr, zr, _mm256_fnmadd_ps(sbi, zi, fbr));
                fbi = _mm256_fmadd_ps(sbr, zi, _mm256_fmadd_ps(sbi, zr, fbi));
                if (k + 1 < cnt || !is_last_grp) {
                    __m256 nzr = cmulr_ps(zr, zi, e1r, e1i); zi = cmuli_ps(zr, zi, e1r, e1i); zr = nzr;
                }
            }
        }
        if (out_mode == 1) {
            assemble_2f_add_ps_to_pd8(acc_S + base, far, fai, fbr, fbi, vB2, vA2, vC4);
        } else if (out_mode == 2) {
            flush_ps_to_pd8(acc_far + base, far); flush_ps_to_pd8(acc_fai + base, fai);
            flush_ps_to_pd8(acc_fbr + base, fbr); flush_ps_to_pd8(acc_fbi + base, fbi);
        } else {
            _mm256_store_ps(hot[v].far, far); _mm256_store_ps(hot[v].fai, fai);
            _mm256_store_ps(hot[v].fbr, fbr); _mm256_store_ps(hot[v].fbi, fbi);
            _mm256_store_ps(hot[v].zr, zr);   _mm256_store_ps(hot[v].zi, zi);
        }
    }
}

static inline void d4_weights_exact_avx2(__m256 del, __m256 *w0, __m256 *w1, __m256 *w2, __m256 *w3) {
    /* Division-free, sqrt-free exact algebraic 4-tap Dirichlet weights:
     * scale all 4 unnormalized weights by (1 + del)*(2 - del) > 0, then 1-step NR rsqrt (23-bit exact). */
    const __m256 v1 = _mm256_set1_ps(1.0f);
    const __m256 v2 = _mm256_set1_ps(2.0f);
    const __m256 vhalf = _mm256_set1_ps(0.5f);
    const __m256 vthree = _mm256_set1_ps(3.0f);
    __m256 d1 = _mm256_sub_ps(v1, del);
    __m256 p1 = _mm256_add_ps(v1, del);
    __m256 p2 = _mm256_sub_ps(v2, del);
    __m256 dd = _mm256_mul_ps(del, d1);
    __m256 ndd = _mm256_sub_ps(_mm256_setzero_ps(), dd);
    __m256 p12 = _mm256_mul_ps(p1, p2);
    __m256 u0 = _mm256_mul_ps(ndd, p2);
    __m256 u1 = _mm256_mul_ps(d1, p12);
    __m256 u2 = _mm256_mul_ps(del, p12);
    __m256 u3 = _mm256_mul_ps(ndd, p1);
    __m256 n2 = _mm256_fmadd_ps(u0, u0, _mm256_fmadd_ps(u1, u1, _mm256_fmadd_ps(u2, u2, _mm256_mul_ps(u3, u3))));
    __m256 y = _mm256_rsqrt_ps(n2);
    y = _mm256_mul_ps(_mm256_mul_ps(vhalf, y), _mm256_fnmadd_ps(n2, _mm256_mul_ps(y, y), vthree));
    *w0 = _mm256_mul_ps(u0, y);
    *w1 = _mm256_mul_ps(u1, y);
    *w2 = _mm256_mul_ps(u2, y);
    *w3 = _mm256_mul_ps(u3, y);
}

static inline __m128 d4_tap4_w4_m128(const float *p, float w0, float w1, float w2, float w3) {
    __m128 acc = _mm_mul_ps(_mm_set1_ps(w0), _mm_loadu_ps(p + 0));
    acc = _mm_fmadd_ps(_mm_set1_ps(w1), _mm_loadu_ps(p + 4), acc);
    acc = _mm_fmadd_ps(_mm_set1_ps(w2), _mm_loadu_ps(p + 8), acc);
    acc = _mm_fmadd_ps(_mm_set1_ps(w3), _mm_loadu_ps(p + 12), acc);
    return acc;
}

static inline __m128 d4_tap4_w4_mdet_m128(const float *p, float w0, float w1, float w2, float w3,
                                          int32_t n_det, size_t det_stride) {
    __m128 b0 = _mm_loadu_ps(p + 0), b1 = _mm_loadu_ps(p + 4);
    __m128 b2 = _mm_loadu_ps(p + 8), b3 = _mm_loadu_ps(p + 12);
    if (__builtin_expect(n_det == 2, 1)) {
        const float *pd = p + det_stride;
        b0 = _mm_add_ps(b0, _mm_loadu_ps(pd + 0));
        b1 = _mm_add_ps(b1, _mm_loadu_ps(pd + 4));
        b2 = _mm_add_ps(b2, _mm_loadu_ps(pd + 8));
        b3 = _mm_add_ps(b3, _mm_loadu_ps(pd + 12));
    } else {
        for (int32_t d = 1; d < n_det; d++) {
            const float *pd = p + (size_t)d * det_stride;
            b0 = _mm_add_ps(b0, _mm_loadu_ps(pd + 0));
            b1 = _mm_add_ps(b1, _mm_loadu_ps(pd + 4));
            b2 = _mm_add_ps(b2, _mm_loadu_ps(pd + 8));
            b3 = _mm_add_ps(b3, _mm_loadu_ps(pd + 12));
        }
    }
    __m128 acc = _mm_mul_ps(_mm_set1_ps(w0), b0);
    acc = _mm_fmadd_ps(_mm_set1_ps(w1), b1, acc);
    acc = _mm_fmadd_ps(_mm_set1_ps(w2), b2, acc);
    acc = _mm_fmadd_ps(_mm_set1_ps(w3), b3, acc);
    return acc;
}

/* General 8-wide AVX2 sin-free Dirichlet 4-tap evaluator for Mode 1/2 (fd/fdd != 0), gaps, varying subbin_u,
 * non-uniform t_mid, edge bins, and multi-detector (n_det >= 1) — replaces scalar eval_one_d4 fallback (30x-60x). */
static vn_status eval_list_d4_3d_avx2(const vn_segspectra *sp, const vn_col_lookup *col_lk, const double *col_cr,
                                      const double *col_sr, int32_t s_start, int32_t N, int32_t G, double m2,
                                      double inv_df, const int *blk_unif, const double *blk_h,
                                      const vn_templates *tpl, float *stat, int allow_omp) {
    enum { D4_3D_BLK = 256, D4_3D_NVEC = D4_3D_BLK / 8 };
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t col_stride = (size_t)sp->stride * 4u;
    const size_t seg_stride = (size_t)sp->n_col * col_stride;
    const size_t det_stride = (size_t)sp->n_seg * seg_stride;
    const int32_t n_det = sp->n_det_out;
    const int32_t n_col = sp->n_col;
    const int64_t M_tot = (int64_t)N * (int64_t)G;

    float col_cr_stk[128], col_sr_stk[128];
    float *col_cr_f = col_cr_stk, *col_sr_f = col_sr_stk;
    if (n_col > 128) {
        col_cr_f = (float *)malloc((size_t)n_col * 2u * sizeof(float));
        if (!col_cr_f) return VN_ENOMEM;
        col_sr_f = col_cr_f + n_col;
    }
    for (int32_t c = 0; c < n_col; c++) {
        col_cr_f[c] = (float)col_cr[c];
        col_sr_f[c] = (float)col_sr[c];
    }

    int max_threads = 1;
#ifdef _OPENMP
    if (allow_omp) {
        max_threads = omp_get_max_threads();
        if (max_threads < 1) max_threads = 1;
        int64_t max_useful = (M_tot * tpl->n) / 32768LL;
        if (max_useful < 1) max_useful = 1;
        if ((int64_t)max_threads > max_useful) max_threads = (int)max_useful;
    }
#endif
    int64_t n_chunks = (tpl->n + D4_3D_BLK - 1) / D4_3D_BLK;
    if ((int64_t)max_threads > n_chunks) max_threads = (int)n_chunks;
    if (max_threads < 1) max_threads = 1;

    #pragma omp parallel num_threads(max_threads) if(allow_omp && max_threads > 1)
    {
        vn_prec_thread_init();
        _Alignas(64) double f_c[D4_3D_BLK], fd_c[D4_3D_BLK], fdd_c[D4_3D_BLK];
        _Alignas(64) double acc_S[D4_3D_BLK], acc_far[D4_3D_BLK], acc_fai[D4_3D_BLK];
        _Alignas(64) double acc_fbr[D4_3D_BLK], acc_fbi[D4_3D_BLK];
        _Alignas(64) double A_c[D4_3D_BLK], B_c[D4_3D_BLK], C_c[D4_3D_BLK];
        _Alignas(64) size_t col_off_c[D4_3D_BLK];
        _Alignas(64) seg_v8_hot hot[D4_3D_NVEC];
        _Alignas(64) seg_v8_hi hi[D4_3D_NVEC];

        const __m256d vinv_df = _mm256_set1_pd(inv_df);
        const __m256d vpad = _mm256_set1_pd((double)sp->pad_bins);
        const __m256d vzero_d = _mm256_setzero_pd();
        const __m256d vhalf = _mm256_set1_pd(0.5);
        const __m256d vm2h = _mm256_set1_pd(0.5 * m2);
        const __m256d vkf_lo = _mm256_set1_pd(1.0);
        const __m256d vkf_hi = _mm256_set1_pd((double)(row_len - 3));
        const __m256d vfd0_lk = _mm256_set1_pd(col_lk->fd0);
        const __m256d vinv_dfd = _mm256_set1_pd(col_lk->inv_dfd);
        const __m256d vcmax = _mm256_set1_pd((double)(n_col - 1));
        const int unif_col_lk = (col_lk->uniform_1d && col_lk->col_fd != NULL);

        #pragma omp for schedule(static)
        for (int64_t ci_blk = 0; ci_blk < n_chunks; ci_blk++) {
            int64_t i0 = ci_blk * D4_3D_BLK;
            int64_t tn = tpl->n - i0;
            if (tn > D4_3D_BLK) tn = D4_3D_BLK;
            int64_t n_vec = (tn + 7) / 8;
            int64_t tn_pad = n_vec * 8;

            int max_mode = 0;
            for (int64_t i = 0; i < tn; i++) {
                double fi = tpl->lam[0][i0 + i], fdi = tpl->lam[1][i0 + i], fddi = tpl->lam[2][i0 + i];
                f_c[i] = fi; fd_c[i] = fdi; fdd_c[i] = fddi;
                if (fddi != 0.0) max_mode = 2;
                else if (fdi != 0.0 && max_mode < 1) max_mode = 1;
                acc_S[i] = 0.0;
            }
            for (int64_t i = tn; i < tn_pad; i++) {
                f_c[i] = f_c[tn - 1]; fd_c[i] = fd_c[tn - 1]; fdd_c[i] = fdd_c[tn - 1];
                acc_S[i] = 0.0;
            }
            const int need_col_phase = (max_mode == 2 && n_col > 1);
            if (!need_col_phase) {
                if (n_col > 1) {
                    for (int64_t i = 0; i < tn_pad; i++) {
                        col_off_c[i] = (size_t)vn_col_lookup_find(col_lk, fd_c[i], 0.0) * col_stride;
                    }
                } else {
                    memset(col_off_c, 0, (size_t)tn_pad * sizeof(size_t));
                }
            }
            const int32_t K_SEG = (max_mode == 2) ? 16 : ((max_mode == 1) ? 32 : 64);
            const int32_t min_rec_len = (max_mode == 0) ? 2 : ((max_mode == 1) ? 3 : 4);
            int step_cached = 0;
            double h_cached = 0.0;

            for (int32_t g = 0; g < N; g++) {
                int32_t s0 = s_start + g * G;
                int32_t s1 = s0 + G;
                double t_s0 = sp->t_mid[s0];
                const int rel_phase = blk_unif[g] && (G >= min_rec_len);
                memset(acc_far, 0, (size_t)tn_pad * sizeof(double));
                memset(acc_fai, 0, (size_t)tn_pad * sizeof(double));
                memset(acc_fbr, 0, (size_t)tn_pad * sizeof(double));
                memset(acc_fbi, 0, (size_t)tn_pad * sizeof(double));
                memset(A_c, 0, (size_t)tn_pad * sizeof(double));
                memset(B_c, 0, (size_t)tn_pad * sizeof(double));
                memset(C_c, 0, (size_t)tn_pad * sizeof(double));

                for (int32_t s_a = s0; s_a < s1; s_a += K_SEG) {
                    int32_t s_b = s_a + K_SEG;
                    if (s_b > s1) s_b = s1;
                    int32_t len = s_b - s_a;
                    int use_rec = blk_unif[g] && (len >= min_rec_len);
                    double h = blk_h[g];
                    int is_first_strip = (s_a == s0);
                    __m256 z1 = _mm256_set1_ps(1.0f), z0 = _mm256_setzero_ps();

                    for (int64_t v = 0; v < n_vec; v++) {
                        _mm256_store_ps(hot[v].far, z0); _mm256_store_ps(hot[v].fai, z0);
                        _mm256_store_ps(hot[v].fbr, z0); _mm256_store_ps(hot[v].fbi, z0);
                    }
                    if (use_rec) {
                        double a = sp->t_mid[s_a];
                        double dt0 = a - t_s0;
                        __m256d vdt0 = _mm256_set1_pd(dt0), vh = _mm256_set1_pd(h);
                        int reuse_h = step_cached && (h == h_cached);
                        if (max_mode == 0) {
                            if (!reuse_h) {
                                for (int64_t v = 0; v < n_vec; v++) {
                                    int64_t base = v * 8;
                                    __m256d vf0 = _mm256_load_pd(f_c + base + 0), vf1 = _mm256_load_pd(f_c + base + 4);
                                    __m256 e1r, e1i;
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(vh, vf0), _mm256_mul_pd(vh, vf1)), &e1i, &e1r);
                                    _mm256_store_ps(hot[v].e1r, e1r); _mm256_store_ps(hot[v].e1i, e1i);
                                }
                                step_cached = 1; h_cached = h;
                            }
                            for (int64_t v = 0; v < n_vec; v++) {
                                if (is_first_strip) {
                                    _mm256_store_ps(hot[v].zr, z1); _mm256_store_ps(hot[v].zi, z0);
                                } else {
                                    int64_t base = v * 8;
                                    __m256d vf0 = _mm256_load_pd(f_c + base + 0), vf1 = _mm256_load_pd(f_c + base + 4);
                                    __m256 zr, zi;
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(vdt0, vf0), _mm256_mul_pd(vdt0, vf1)), &zi, &zr);
                                    _mm256_store_ps(hot[v].zr, zr); _mm256_store_ps(hot[v].zi, zi);
                                }
                            }
                        } else if (max_mode == 1) {
                            __m256d c_a2h = _mm256_set1_pd(0.5 * (a * a - t_s0 * t_s0));
                            __m256d c_d1fd = _mm256_set1_pd((a + 0.5 * h) * h);
                            __m256d c_h2 = _mm256_set1_pd(h * h);
                            for (int64_t v = 0; v < n_vec; v++) {
                                int64_t base = v * 8;
                                __m256d vf0 = _mm256_load_pd(f_c + base + 0), vf1 = _mm256_load_pd(f_c + base + 4);
                                __m256d vfd0 = _mm256_load_pd(fd_c + base + 0), vfd1 = _mm256_load_pd(fd_c + base + 4);
                                if (is_first_strip) {
                                    _mm256_store_ps(hot[v].zr, z1); _mm256_store_ps(hot[v].zi, z0);
                                } else {
                                    __m256 zr, zi;
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                        _mm256_fmadd_pd(c_a2h, vfd0, _mm256_mul_pd(vdt0, vf0)),
                                        _mm256_fmadd_pd(c_a2h, vfd1, _mm256_mul_pd(vdt0, vf1))), &zi, &zr);
                                    _mm256_store_ps(hot[v].zr, zr); _mm256_store_ps(hot[v].zi, zi);
                                }
                                __m256 e1r, e1i;
                                avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                    _mm256_fmadd_pd(c_d1fd, vfd0, _mm256_mul_pd(vh, vf0)),
                                    _mm256_fmadd_pd(c_d1fd, vfd1, _mm256_mul_pd(vh, vf1))), &e1i, &e1r);
                                _mm256_store_ps(hot[v].e1r, e1r); _mm256_store_ps(hot[v].e1i, e1i);
                                if (!reuse_h) {
                                    __m256 e2r, e2i;
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                        _mm256_mul_pd(c_h2, vfd0), _mm256_mul_pd(c_h2, vfd1)), &e2i, &e2r);
                                    _mm256_store_ps(hi[v].e2r, e2r); _mm256_store_ps(hi[v].e2i, e2i);
                                }
                            }
                            if (!reuse_h) { step_cached = 1; h_cached = h; }
                        } else {
                            __m256d c_a2h = _mm256_set1_pd(0.5 * (a * a - t_s0 * t_s0));
                            __m256d c_a3s = _mm256_set1_pd((a * a * a - t_s0 * t_s0 * t_s0) / 6.0 + 0.5 * m2 * dt0);
                            __m256d c_d1fd = _mm256_set1_pd((a + 0.5 * h) * h);
                            __m256d c_d1fdd = _mm256_set1_pd((3.0 * a * a + 3.0 * a * h + h * h) * (h / 6.0) + 0.5 * h * m2);
                            __m256d c_h2 = _mm256_set1_pd(h * h);
                            __m256d c_d2fdd = _mm256_set1_pd((a + h) * h * h);
                            __m256d c_h3 = _mm256_set1_pd(h * h * h);
                            for (int64_t v = 0; v < n_vec; v++) {
                                int64_t base = v * 8;
                                __m256d vf0 = _mm256_load_pd(f_c + base + 0), vf1 = _mm256_load_pd(f_c + base + 4);
                                __m256d vfd0 = _mm256_load_pd(fd_c + base + 0), vfd1 = _mm256_load_pd(fd_c + base + 4);
                                __m256d vfdd0 = _mm256_load_pd(fdd_c + base + 0), vfdd1 = _mm256_load_pd(fdd_c + base + 4);
                                if (is_first_strip) {
                                    _mm256_store_ps(hot[v].zr, z1); _mm256_store_ps(hot[v].zi, z0);
                                } else {
                                    __m256 zr, zi;
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                        _mm256_fmadd_pd(c_a3s, vfdd0, _mm256_fmadd_pd(c_a2h, vfd0, _mm256_mul_pd(vdt0, vf0))),
                                        _mm256_fmadd_pd(c_a3s, vfdd1, _mm256_fmadd_pd(c_a2h, vfd1, _mm256_mul_pd(vdt0, vf1)))), &zi, &zr);
                                    _mm256_store_ps(hot[v].zr, zr); _mm256_store_ps(hot[v].zi, zi);
                                }
                                __m256 e1r, e1i, e2r, e2i;
                                avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                    _mm256_fmadd_pd(c_d1fdd, vfdd0, _mm256_fmadd_pd(c_d1fd, vfd0, _mm256_mul_pd(vh, vf0))),
                                    _mm256_fmadd_pd(c_d1fdd, vfdd1, _mm256_fmadd_pd(c_d1fd, vfd1, _mm256_mul_pd(vh, vf1)))), &e1i, &e1r);
                                avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                    _mm256_fmadd_pd(c_d2fdd, vfdd0, _mm256_mul_pd(c_h2, vfd0)),
                                    _mm256_fmadd_pd(c_d2fdd, vfdd1, _mm256_mul_pd(c_h2, vfd1))), &e2i, &e2r);
                                _mm256_store_ps(hot[v].e1r, e1r); _mm256_store_ps(hot[v].e1i, e1i);
                                _mm256_store_ps(hi[v].e2r, e2r);  _mm256_store_ps(hi[v].e2i, e2i);
                                if (!reuse_h) {
                                    __m256 e3r, e3i;
                                    avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                        _mm256_mul_pd(c_h3, vfdd0), _mm256_mul_pd(c_h3, vfdd1)), &e3i, &e3r);
                                    _mm256_store_ps(hi[v].e3r, e3r); _mm256_store_ps(hi[v].e3i, e3i);
                                }
                            }
                            if (!reuse_h) { step_cached = 1; h_cached = h; }
                        }
                    }

                    for (int32_t s = s_a; s < s_b; s++) {
                        int is_last = (s == s_b - 1);
                        if (sp->seg_active && !sp->seg_active[s]) {
                            if (use_rec && !is_last) {
                                for (int64_t v = 0; v < n_vec; v++) {
                                    __m256 zr = _mm256_load_ps(hot[v].zr), zi = _mm256_load_ps(hot[v].zi);
                                    __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
                                    _mm256_store_ps(hot[v].zr, cmulr_ps(zr, zi, e1r, e1i));
                                    _mm256_store_ps(hot[v].zi, cmuli_ps(zr, zi, e1r, e1i));
                                    if (max_mode >= 1) {
                                        __m256 e2r = _mm256_load_ps(hi[v].e2r), e2i = _mm256_load_ps(hi[v].e2i);
                                        _mm256_store_ps(hot[v].e1r, cmulr_ps(e1r, e1i, e2r, e2i));
                                        _mm256_store_ps(hot[v].e1i, cmuli_ps(e1r, e1i, e2r, e2i));
                                        if (max_mode == 2) {
                                            __m256 e3r = _mm256_load_ps(hi[v].e3r), e3i = _mm256_load_ps(hi[v].e3i);
                                            _mm256_store_ps(hi[v].e2r, cmulr_ps(e2r, e2i, e3r, e3i));
                                            _mm256_store_ps(hi[v].e2i, cmuli_ps(e2r, e2i, e3r, e3i));
                                        }
                                    }
                                }
                            }
                            continue;
                        }
                        double t = sp->t_mid[s];
                        double dt_ph = rel_phase ? (t - t_s0) : t;
                        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                        double k0_d = sp->k0 ? (double)sp->k0[s] : 0.0;
                        double As = sp->abc[(size_t)s * 3u + 0u];
                        double Bs = sp->abc[(size_t)s * 3u + 1u];
                        double Cs = sp->abc[(size_t)s * 3u + 2u];
                        __m256d vt = _mm256_set1_pd(t), vdt_ph = _mm256_set1_pd(dt_ph);
                        __m256d vct2 = _mm256_set1_pd(0.5 * t * t);
                        __m256d vct2_ph = _mm256_set1_pd(rel_phase ? (0.5 * (t * t - t_s0 * t_s0)) : (0.5 * t * t + 0.5 * m2));
                        __m256d vct3_ph = _mm256_set1_pd(rel_phase
                            ? ((t * t * t - t_s0 * t_s0 * t_s0) / 6.0 + 0.5 * m2 * dt_ph) : (t * t * t / 6.0));
                        __m256d vu_s = _mm256_set1_pd(u_s), vk0 = _mm256_set1_pd(k0_d);
                        const float *seg_p = sp->data + (size_t)s * seg_stride;

                        for (int64_t v = 0; v < n_vec; v++) {
                            int64_t base = v * 8;
                            __m256d vf0 = _mm256_load_pd(f_c + base + 0), vf1 = _mm256_load_pd(f_c + base + 4);
                            __m256d vfd0 = (max_mode >= 1) ? _mm256_load_pd(fd_c + base + 0) : vzero_d;
                            __m256d vfd1 = (max_mode >= 1) ? _mm256_load_pd(fd_c + base + 4) : vzero_d;
                            __m256d vfdd0 = (max_mode == 2) ? _mm256_load_pd(fdd_c + base + 0) : vzero_d;
                            __m256d vfdd1 = (max_mode == 2) ? _mm256_load_pd(fdd_c + base + 4) : vzero_d;

                            __m256 zr, zi;
                            if (use_rec) {
                                zr = _mm256_load_ps(hot[v].zr); zi = _mm256_load_ps(hot[v].zi);
                            } else if (max_mode == 0) {
                                avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(_mm256_mul_pd(vdt_ph, vf0), _mm256_mul_pd(vdt_ph, vf1)), &zi, &zr);
                            } else if (max_mode == 1) {
                                avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                    _mm256_fmadd_pd(vct2_ph, vfd0, _mm256_mul_pd(vdt_ph, vf0)),
                                    _mm256_fmadd_pd(vct2_ph, vfd1, _mm256_mul_pd(vdt_ph, vf1))), &zi, &zr);
                            } else if (rel_phase) {
                                avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                    _mm256_fmadd_pd(vct3_ph, vfdd0, _mm256_fmadd_pd(vct2_ph, vfd0, _mm256_mul_pd(vdt_ph, vf0))),
                                    _mm256_fmadd_pd(vct3_ph, vfdd1, _mm256_fmadd_pd(vct2_ph, vfd1, _mm256_mul_pd(vdt_ph, vf1)))), &zi, &zr);
                            } else {
                                __m256d fds0 = _mm256_fmadd_pd(vfdd0, vt, vfd0), fds1 = _mm256_fmadd_pd(vfdd1, vt, vfd1);
                                avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                    _mm256_fmadd_pd(vm2h, fds0, _mm256_fmadd_pd(vct3_ph, vfdd0, _mm256_fmadd_pd(vct2, vfd0, _mm256_mul_pd(vt, vf0)))),
                                    _mm256_fmadd_pd(vm2h, fds1, _mm256_fmadd_pd(vct3_ph, vfdd1, _mm256_fmadd_pd(vct2, vfd1, _mm256_mul_pd(vt, vf1))))), &zi, &zr);
                            }

                            __m256d vnu0, vnu1;
                            if (max_mode == 0) { vnu0 = vf0; vnu1 = vf1; }
                            else if (max_mode == 1) {
                                vnu0 = _mm256_fmadd_pd(vt, vfd0, vf0); vnu1 = _mm256_fmadd_pd(vt, vfd1, vf1);
                            } else {
                                vnu0 = _mm256_fmadd_pd(vct2, vfdd0, _mm256_fmadd_pd(vt, vfd0, vf0));
                                vnu1 = _mm256_fmadd_pd(vct2, vfdd1, _mm256_fmadd_pd(vt, vfd1, vf1));
                            }
                            __m256d vx0 = _mm256_add_pd(_mm256_sub_pd(_mm256_sub_pd(_mm256_mul_pd(vnu0, vinv_df), vu_s), vk0), vpad);
                            __m256d vx1 = _mm256_add_pd(_mm256_sub_pd(_mm256_sub_pd(_mm256_mul_pd(vnu1, vinv_df), vu_s), vk0), vpad);
                            __m256d vkf0 = _mm256_floor_pd(vx0), vkf1 = _mm256_floor_pd(vx1);
                            __m256d int0 = _mm256_and_pd(_mm256_cmp_pd(vkf0, vkf_lo, _CMP_GE_OQ), _mm256_cmp_pd(vkf0, vkf_hi, _CMP_LE_OQ));
                            __m256d int1 = _mm256_and_pd(_mm256_cmp_pd(vkf1, vkf_lo, _CMP_GE_OQ), _mm256_cmp_pd(vkf1, vkf_hi, _CMP_LE_OQ));
                            int mask_int = _mm256_movemask_pd(int0) | (_mm256_movemask_pd(int1) << 4);

                            __m256 vdel = _mm256_insertf128_ps(
                                _mm256_castps128_ps256(_mm256_cvtpd_ps(_mm256_sub_pd(vx0, vkf0))),
                                _mm256_cvtpd_ps(_mm256_sub_pd(vx1, vkf1)), 1);
                            __m256 vw0, vw1, vw2, vw3;
                            d4_weights_exact_avx2(vdel, &vw0, &vw1, &vw2, &vw3);
                            float w0_8[8], w1_8[8], w2_8[8], w3_8[8];
                            _mm256_storeu_ps(w0_8, vw0); _mm256_storeu_ps(w1_8, vw1);
                            _mm256_storeu_ps(w2_8, vw2); _mm256_storeu_ps(w3_8, vw3);

                            int32_t ci8[8];
                            size_t co8[8];
                            if (!need_col_phase) {
                                for (int l = 0; l < 8; l++) { ci8[l] = 0; co8[l] = col_off_c[base + l]; }
                            } else if (unif_col_lk) {
                                __m256d fds0 = _mm256_fmadd_pd(vfdd0, vt, vfd0), fds1 = _mm256_fmadd_pd(vfdd1, vt, vfd1);
                                __m256d c0 = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(fds0, vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
                                __m256d c1 = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_fmadd_pd(_mm256_sub_pd(fds1, vfd0_lk), vinv_dfd, vhalf)), vzero_d), vcmax);
                                _mm_storeu_si128((__m128i *)(ci8 + 0), _mm256_cvttpd_epi32(c0));
                                _mm_storeu_si128((__m128i *)(ci8 + 4), _mm256_cvttpd_epi32(c1));
                                for (int l = 0; l < 8; l++) co8[l] = (size_t)ci8[l] * col_stride;
                            } else {
                                for (int l = 0; l < 8; l++) {
                                    ci8[l] = vn_col_lookup_find(col_lk, fd_c[base + l] + fdd_c[base + l] * t, fdd_c[base + l]);
                                    co8[l] = (size_t)ci8[l] * col_stride;
                                }
                            }

                            __m128 m8[8];
                            if (__builtin_expect(mask_int == 0xFF, 1)) {
                                int32_t kf8[8];
                                _mm_storeu_si128((__m128i *)(kf8 + 0), _mm256_cvttpd_epi32(vkf0));
                                _mm_storeu_si128((__m128i *)(kf8 + 4), _mm256_cvttpd_epi32(vkf1));
                                if (__builtin_expect(n_det == 1, 1)) {
                                    for (int l = 0; l < 8; l++) {
                                        m8[l] = d4_tap4_w4_m128(seg_p + co8[l] + (size_t)(kf8[l] - 1) * 4u,
                                                                w0_8[l], w1_8[l], w2_8[l], w3_8[l]);
                                        A_c[base + l] += As; B_c[base + l] += Bs; C_c[base + l] += Cs;
                                    }
                                } else {
                                    for (int l = 0; l < 8; l++) {
                                        m8[l] = d4_tap4_w4_mdet_m128(seg_p + co8[l] + (size_t)(kf8[l] - 1) * 4u,
                                                                     w0_8[l], w1_8[l], w2_8[l], w3_8[l], n_det, det_stride);
                                        A_c[base + l] += As; B_c[base + l] += Bs; C_c[base + l] += Cs;
                                    }
                                }
                            } else {
                                double x8[8], kfd8[8];
                                _mm256_storeu_pd(x8 + 0, vx0); _mm256_storeu_pd(x8 + 4, vx1);
                                _mm256_storeu_pd(kfd8 + 0, vkf0); _mm256_storeu_pd(kfd8 + 4, vkf1);
                                for (int l = 0; l < 8; l++) {
                                    if ((mask_int >> l) & 1) {
                                        int64_t kf = (int64_t)kfd8[l];
                                        const float *p = seg_p + co8[l] + (size_t)(kf - 1) * 4u;
                                        m8[l] = (n_det == 1)
                                            ? d4_tap4_w4_m128(p, w0_8[l], w1_8[l], w2_8[l], w3_8[l])
                                            : d4_tap4_w4_mdet_m128(p, w0_8[l], w1_8[l], w2_8[l], w3_8[l], n_det, det_stride);
                                        A_c[base + l] += As; B_c[base + l] += Bs; C_c[base + l] += Cs;
                                    } else {
                                        int64_t b = (int64_t)floor(x8[l] + 0.5);
                                        if (b >= 0 && b < row_len) {
                                            const float *p = seg_p + co8[l] + (size_t)b * 4u;
                                            __m128 s4 = _mm_loadu_ps(p);
                                            for (int32_t d = 1; d < n_det; d++) s4 = _mm_add_ps(s4, _mm_loadu_ps(p + (size_t)d * det_stride));
                                            m8[l] = s4;
                                            A_c[base + l] += As; B_c[base + l] += Bs; C_c[base + l] += Cs;
                                        } else {
                                            m8[l] = _mm_setzero_ps();
                                        }
                                    }
                                }
                            }

                            __m256 a0 = _mm256_insertf128_ps(_mm256_castps128_ps256(m8[0]), m8[4], 1);
                            __m256 a1 = _mm256_insertf128_ps(_mm256_castps128_ps256(m8[1]), m8[5], 1);
                            __m256 a2 = _mm256_insertf128_ps(_mm256_castps128_ps256(m8[2]), m8[6], 1);
                            __m256 a3 = _mm256_insertf128_ps(_mm256_castps128_ps256(m8[3]), m8[7], 1);
                            __m256 t0 = _mm256_unpacklo_ps(a0, a1), t1 = _mm256_unpackhi_ps(a0, a1);
                            __m256 t2 = _mm256_unpacklo_ps(a2, a3), t3 = _mm256_unpackhi_ps(a2, a3);
                            __m256 sar = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(1, 0, 1, 0));
                            __m256 sai = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(3, 2, 3, 2));
                            __m256 sbr = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(1, 0, 1, 0));
                            __m256 sbi = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(3, 2, 3, 2));

                            __m256 cr = zr, sr = zi;
                            if (need_col_phase) {
                                float cfr8[8], cfi8[8];
                                for (int l = 0; l < 8; l++) { cfr8[l] = col_cr_f[ci8[l]]; cfi8[l] = col_sr_f[ci8[l]]; }
                                __m256 cfr = _mm256_loadu_ps(cfr8), cfi = _mm256_loadu_ps(cfi8);
                                cr = cmulr_ps(zr, zi, cfr, cfi); sr = cmuli_ps(zr, zi, cfr, cfi);
                            }

                            _mm256_store_ps(hot[v].far, _mm256_fmadd_ps(sar, cr, _mm256_fnmadd_ps(sai, sr, _mm256_load_ps(hot[v].far))));
                            _mm256_store_ps(hot[v].fai, _mm256_fmadd_ps(sar, sr, _mm256_fmadd_ps(sai, cr, _mm256_load_ps(hot[v].fai))));
                            _mm256_store_ps(hot[v].fbr, _mm256_fmadd_ps(sbr, cr, _mm256_fnmadd_ps(sbi, sr, _mm256_load_ps(hot[v].fbr))));
                            _mm256_store_ps(hot[v].fbi, _mm256_fmadd_ps(sbr, sr, _mm256_fmadd_ps(sbi, cr, _mm256_load_ps(hot[v].fbi))));

                            if (use_rec && !is_last) {
                                __m256 e1r = _mm256_load_ps(hot[v].e1r), e1i = _mm256_load_ps(hot[v].e1i);
                                _mm256_store_ps(hot[v].zr, cmulr_ps(zr, zi, e1r, e1i));
                                _mm256_store_ps(hot[v].zi, cmuli_ps(zr, zi, e1r, e1i));
                                if (max_mode >= 1) {
                                    __m256 e2r = _mm256_load_ps(hi[v].e2r), e2i = _mm256_load_ps(hi[v].e2i);
                                    _mm256_store_ps(hot[v].e1r, cmulr_ps(e1r, e1i, e2r, e2i));
                                    _mm256_store_ps(hot[v].e1i, cmuli_ps(e1r, e1i, e2r, e2i));
                                    if (max_mode == 2) {
                                        __m256 e3r = _mm256_load_ps(hi[v].e3r), e3i = _mm256_load_ps(hi[v].e3i);
                                        _mm256_store_ps(hi[v].e2r, cmulr_ps(e2r, e2i, e3r, e3i));
                                        _mm256_store_ps(hi[v].e2i, cmuli_ps(e2r, e2i, e3r, e3i));
                                    }
                                }
                            }
                        }
                    }
                    for (int64_t v = 0; v < n_vec; v++) {
                        int64_t base = v * 8;
                        flush_ps_to_pd8(acc_far + base, _mm256_load_ps(hot[v].far));
                        flush_ps_to_pd8(acc_fai + base, _mm256_load_ps(hot[v].fai));
                        flush_ps_to_pd8(acc_fbr + base, _mm256_load_ps(hot[v].fbr));
                        flush_ps_to_pd8(acc_fbi + base, _mm256_load_ps(hot[v].fbi));
                    }
                }
                for (int64_t i = 0; i < tn; i++) {
                    acc_S[i] += assemble_2f(acc_far[i], acc_fai[i], acc_fbr[i], acc_fbi[i], A_c[i], B_c[i], C_c[i]);
                }
            }
            for (int64_t i = 0; i < tn; i++) stat[i0 + i] = (float)acc_S[i];
        }
    }

    if (col_cr_f != col_cr_stk) free(col_cr_f);
    return VN_OK;
}

/* Cache-blocked segment-outer 8-wide AVX2 sin-free Dirichlet 4-tap evaluator (VN_VAR_SEG_D4, EXACT class).
 * Uses algebraic sin-free weights (exact match to sinc(del-(m-1))/norm), bin-sorted 4-segment register blocking,
 * and unit-phase block cancellation for Mode 0 interior templates; routes 3D/edge/gap/non-uniform to eval_list_d4_3d_avx2. */
static vn_status eval_list_d4_avx2_blk(const vn_segspectra *sp, const vn_col_lookup *col_lk, const double *col_cr,
                                       const double *col_sr, int32_t s_start, int32_t N, int32_t G, double m2,
                                       double inv_df, const int *blk_unif, const double *blk_h,
                                       const vn_templates *tpl, float *stat, int allow_omp) {
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t col_stride = (size_t)sp->stride * 4u;
    const size_t seg_stride = (size_t)sp->n_col * col_stride;
    const size_t det_stride = (size_t)sp->n_seg * seg_stride;
    const int32_t n_det = sp->n_det_out;
    const int64_t M_tot = (int64_t)N * (int64_t)G;

    int can_fast = (n_det >= 1 && seg_stride <= 0xFFFFFFFFu && tpl->n >= 8);
    if (can_fast) {
        for (int64_t i = 0; i < tpl->n; i++) {
            if (tpl->lam[1][i] != 0.0 || tpl->lam[2][i] != 0.0) { can_fast = 0; break; }
        }
    }
    const double u_const = sp->subbin_u ? sp->subbin_u[s_start] : 0.0;
    const int64_t k0_const = sp->k0 ? sp->k0[s_start] : 0;
    int64_t k0_min = k0_const, k0_max = k0_const;
    int all_k0_const = 1;
    if (can_fast) {
        for (int32_t s = s_start; s < s_start + (int32_t)M_tot; s++) {
            if ((sp->subbin_u && sp->subbin_u[s] != u_const) || (sp->seg_active && !sp->seg_active[s])) {
                can_fast = 0;
                break;
            }
            if (sp->k0) {
                int64_t ks = sp->k0[s];
                if (ks != k0_const) all_k0_const = 0;
                if (ks < k0_min) k0_min = ks;
                if (ks > k0_max) k0_max = ks;
            }
        }
    }
    const int64_t k0_span = k0_max - k0_min;
    if (can_fast && k0_span + 3 >= row_len) can_fast = 0;
    if (can_fast) {
        for (int32_t g = 0; g < N; g++) {
            if (!blk_unif[g] || G < 2) { can_fast = 0; break; }
        }
    }
    if (can_fast) {
        for (int64_t i = 0; i < tpl->n; i++) {
            double x = tpl->lam[0][i] * inv_df - u_const;
            int64_t kf = (int64_t)floor(x) - k0_max + (int64_t)sp->pad_bins;
            if (kf - 1 < 0 || kf + k0_span + 2 >= row_len) { can_fast = 0; break; }
        }
    }

    if (!can_fast) {
        if (tpl->n >= 8) {
            return eval_list_d4_3d_avx2(sp, col_lk, col_cr, col_sr, s_start, N, G, m2, inv_df,
                                        blk_unif, blk_h, tpl, stat, allow_omp);
        }
        for (int64_t i = 0; i < tpl->n; i++) {
            stat[i] = eval_one_d4(sp, col_lk, col_cr, col_sr, s_start, N, G, m2, inv_df, blk_unif, blk_h,
                                  tpl->lam[0][i], tpl->lam[1][i], tpl->lam[2][i]);
        }
        return VN_OK;
    }

    double *blk_A = (double *)malloc((size_t)N * 3u * sizeof(double));
    if (!blk_A) return VN_ENOMEM;
    double *blk_B = blk_A + N;
    double *blk_C = blk_B + N;
    for (int32_t g = 0; g < N; g++) {
        int32_t s0 = s_start + g * G;
        double A = 0.0, B = 0.0, C = 0.0;
        for (int32_t j = 0; j < G; j++) {
            int32_t s = s0 + j;
            A += sp->abc[(size_t)s * 3u + 0u];
            B += sp->abc[(size_t)s * 3u + 1u];
            C += sp->abc[(size_t)s * 3u + 2u];
        }
        blk_A[g] = A; blk_B[g] = B; blk_C[g] = C;
    }

    int32_t ci0 = (sp->n_col > 1) ? vn_col_lookup_find(col_lk, 0.0, 0.0) : 0;
    size_t col_off0 = (size_t)ci0 * col_stride;

    int max_threads = 1;
#ifdef _OPENMP
    if (allow_omp) {
        max_threads = omp_get_max_threads();
        if (max_threads < 1) max_threads = 1;
        int64_t max_useful = (M_tot * tpl->n) / 262144LL;
        if (max_useful < 1) max_useful = 1;
        if ((int64_t)max_threads > max_useful) max_threads = (int)max_useful;
    }
#endif
    int64_t chunk_sz = SEGCOMB_BLK_TPL;
    if (max_threads > 1 && tpl->n < chunk_sz * (int64_t)max_threads) {
        chunk_sz = ((tpl->n + (int64_t)max_threads - 1) / (int64_t)max_threads + 7) & ~7LL;
        if (chunk_sz < 16) chunk_sz = 16;
        if (chunk_sz > SEGCOMB_BLK_TPL) chunk_sz = SEGCOMB_BLK_TPL;
    }
    if (tpl->n < chunk_sz) chunk_sz = ((tpl->n + 7) / 8) * 8;
    const int64_t n_chunks = (tpl->n + chunk_sz - 1) / chunk_sz;
    const int64_t max_vecs = (chunk_sz + 7) / 8;
    int oom_flag = 0;

    #pragma omp parallel if(allow_omp && max_threads > 1 && n_chunks > 1) num_threads(max_threads)
    {
        vn_prec_thread_init();
        const int need_mstrip_d4 = (G > 64);
        size_t sz_hot  = VN_ROUND_UP((size_t)max_vecs * sizeof(seg_v8_hot), 64u);
        size_t sz_d    = VN_ROUND_UP((size_t)chunk_sz * sizeof(double), 64u);
        size_t sz_u32  = VN_ROUND_UP((size_t)chunk_sz * sizeof(uint32_t), 64u);
        size_t sz_w4   = VN_ROUND_UP((size_t)chunk_sz * 4u * sizeof(float), 64u);
        size_t sz_f    = VN_ROUND_UP((size_t)chunk_sz * sizeof(float), 64u);
        size_t total_blk = sz_hot + 2u * sz_d + (need_mstrip_d4 ? 4u * sz_d : 0u) + 2u * sz_u32 + sz_w4 + 4u * sz_f;
        int blk_used_tls = 0;
        unsigned char *blk_buf = seg_tls_acquire(&g_seg_tls_blk, total_blk, 1u << 20, &blk_used_tls);

        if (!blk_buf) {
            #pragma omp atomic write
            oom_flag = 1;
        } else {
            size_t off_b = 0;
            seg_v8_hot *hot = (seg_v8_hot *)(blk_buf + off_b); off_b += sz_hot;
            double *f_c = (double *)(blk_buf + off_b); off_b += sz_d;
            double *acc_S = (double *)(blk_buf + off_b); off_b += sz_d;
            double *acc_far = NULL, *acc_fai = NULL, *acc_fbr = NULL, *acc_fbi = NULL;
            if (need_mstrip_d4) {
                acc_far = (double *)(blk_buf + off_b); off_b += sz_d;
                acc_fai = (double *)(blk_buf + off_b); off_b += sz_d;
                acc_fbr = (double *)(blk_buf + off_b); off_b += sz_d;
                acc_fbi = (double *)(blk_buf + off_b); off_b += sz_d;
            }
            uint32_t *off_d4 = (uint32_t *)(blk_buf + off_b); off_b += sz_u32;
            int32_t *perm_c = (int32_t *)(blk_buf + off_b); off_b += sz_u32;
            float (*w_d4)[4] = (float (*)[4])(blk_buf + off_b); off_b += sz_w4;
            float *w0_s = (float *)(blk_buf + off_b); off_b += sz_f;
            float *w1_s = (float *)(blk_buf + off_b); off_b += sz_f;
            float *w2_s = (float *)(blk_buf + off_b); off_b += sz_f;
            float *w3_s = (float *)(blk_buf + off_b);

            #pragma omp for schedule(static)
            for (int64_t ch = 0; ch < n_chunks; ch++) {
                int64_t t0 = ch * chunk_sz;
                int64_t tn = tpl->n - t0;
                if (tn > chunk_sz) tn = chunk_sz;
                int64_t n_vec = (tn + 7) / 8;
                int64_t tn_pad = n_vec * 8;

                int already_sorted = 1;
                int64_t bmin = row_len, bmax = -1;
                uint32_t prev_off = 0;
                for (int64_t i = 0; i < tn; i++) {
                    double f = tpl->lam[0][t0 + i];
                    double x = f * inv_df - u_const;
                    int64_t kf_raw = (int64_t)floor(x);
                    float del = (float)(x - (double)kf_raw);
                    int64_t kf = kf_raw - k0_max + (int64_t)sp->pad_bins;
                    f_c[i] = f;
                    acc_S[i] = 0.0;
                    uint32_t cur_off = (uint32_t)(col_off0 + (size_t)(kf - 1) * 4u);
                    off_d4[i] = cur_off;
                    d4_weights_exact_ps(del, w_d4[i]);
                    if (i > 0 && cur_off < prev_off) already_sorted = 0;
                    prev_off = cur_off;
                    if (kf - 1 < bmin) bmin = kf - 1;
                    if (kf - 1 > bmax) bmax = kf - 1;
                }
                int chunk_sorted = 0;
                int64_t R = bmax - bmin + 1;
                if (!already_sorted && tn >= 32 && M_tot >= 16 && R > 1 && R <= 65536) {
                    size_t sz_bc = VN_ROUND_UP((size_t)R * sizeof(int32_t), 64u);
                    size_t sz_ft = VN_ROUND_UP((size_t)tn * sizeof(double), 64u);
                    size_t sz_ot = VN_ROUND_UP((size_t)tn * sizeof(uint32_t), 64u);
                    size_t sz_wt = VN_ROUND_UP((size_t)tn * 4u * sizeof(float), 64u);
                    int gs_tls = 0;
                    unsigned char *gs_buf = seg_tls_acquire(&g_seg_tls_gsort, sz_bc + sz_ft + sz_ot + sz_wt, 1u << 20, &gs_tls);
                    if (gs_buf) {
                        int32_t *bcnt = (int32_t *)gs_buf;
                        double *f_tmp = (double *)(gs_buf + sz_bc);
                        uint32_t *o_tmp = (uint32_t *)(gs_buf + sz_bc + sz_ft);
                        float (*w_tmp)[4] = (float (*)[4])(gs_buf + sz_bc + sz_ft + sz_ot);
                        memset(bcnt, 0, (size_t)R * sizeof(int32_t));
                        uint32_t base_off = (uint32_t)(col_off0 + (size_t)bmin * 4u);
                        for (int64_t i = 0; i < tn; i++) bcnt[(off_d4[i] - base_off) >> 2]++;
                        int32_t acc = 0;
                        for (int64_t r = 0; r < R; r++) { int32_t c = bcnt[r]; bcnt[r] = acc; acc += c; }
                        for (int64_t i = 0; i < tn; i++) {
                            int32_t pos = bcnt[(off_d4[i] - base_off) >> 2]++;
                            f_tmp[pos] = f_c[i];
                            o_tmp[pos] = off_d4[i];
                            memcpy(w_tmp[pos], w_d4[i], 4u * sizeof(float));
                            perm_c[pos] = (int32_t)i;
                        }
                        memcpy(f_c, f_tmp, (size_t)tn * sizeof(double));
                        memcpy(off_d4, o_tmp, (size_t)tn * sizeof(uint32_t));
                        memcpy(w_d4, w_tmp, (size_t)tn * 4u * sizeof(float));
                        chunk_sorted = 1;
                        if (!gs_tls) free(gs_buf);
                    }
                }
                for (int64_t i = tn; i < tn_pad; i++) {
                    f_c[i] = f_c[tn - 1];
                    acc_S[i] = 0.0;
                    off_d4[i] = off_d4[tn - 1];
                    memcpy(w_d4[i], w_d4[tn - 1], 4u * sizeof(float));
                }
                /* Populate SoA weights for same-bin 4-tap broadcast vectors (o[0] == o[7]). */
                for (int64_t i = 0; i < tn_pad; i++) {
                    w0_s[i] = w_d4[i][0];
                    w1_s[i] = w_d4[i][1];
                    w2_s[i] = w_d4[i][2];
                    w3_s[i] = w_d4[i][3];
                }

                const int32_t K_SEG = 64;
                int step_cached = 0;
                double h_cached = 0.0;

                for (int32_t g = 0; g < N; g++) {
                    int32_t s0 = s_start + g * G;
                    int32_t s1 = s0 + G;
                    double Ag = blk_A[g], Bg = blk_B[g], Cg = blk_C[g];
                    double Dg = Ag * Bg - Cg * Cg;
                    if (Dg <= 1.0e-12 * (Ag * Bg + 1.0e-300)) continue;
                    const double invD2 = 2.0 / Dg;
                    const __m256d vB2 = _mm256_set1_pd(Bg * invD2);
                    const __m256d vA2 = _mm256_set1_pd(Ag * invD2);
                    const __m256d vC4 = _mm256_set1_pd(-2.0 * Cg * invD2);
                    const double t_s0 = sp->t_mid[s0];
                    const double h = blk_h[g];
                    const int single_strip = (G <= K_SEG);
                    if (!single_strip) {
                        memset(acc_far, 0, (size_t)tn_pad * sizeof(double));
                        memset(acc_fai, 0, (size_t)tn_pad * sizeof(double));
                        memset(acc_fbr, 0, (size_t)tn_pad * sizeof(double));
                        memset(acc_fbi, 0, (size_t)tn_pad * sizeof(double));
                    }
                    if (!step_cached || h != h_cached) {
                        __m256d vh = _mm256_set1_pd(h);
                        for (int64_t v = 0; v < n_vec; v++) {
                            int64_t base = v * 8;
                            __m256 e1r, e1i;
                            avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                _mm256_mul_pd(vh, _mm256_load_pd(f_c + base + 0)),
                                _mm256_mul_pd(vh, _mm256_load_pd(f_c + base + 4))), &e1i, &e1r);
                            _mm256_store_ps(hot[v].e1r, e1r);
                            _mm256_store_ps(hot[v].e1i, e1i);
                        }
                        step_cached = 1;
                        h_cached = h;
                    }

                    for (int32_t s_a = s0; s_a < s1; s_a += K_SEG) {
                        int32_t s_b = s_a + K_SEG;
                        if (s_b > s1) s_b = s1;
                        const int is_first_strip = (s_a == s0);
                        if (!is_first_strip) {
                            __m256d vdt0 = _mm256_set1_pd(sp->t_mid[s_a] - t_s0);
                            for (int64_t v = 0; v < n_vec; v++) {
                                int64_t base = v * 8;
                                __m256 zr, zi;
                                avx2_sincos_cycles_ps(reduce_neg_pd2_to_ps(
                                    _mm256_mul_pd(vdt0, _mm256_load_pd(f_c + base + 0)),
                                    _mm256_mul_pd(vdt0, _mm256_load_pd(f_c + base + 4))), &zi, &zr);
                                _mm256_store_ps(hot[v].zr, zr);
                                _mm256_store_ps(hot[v].zi, zi);
                            }
                        }

                        for (int32_t s = s_a; s < s_b; s += 4) {
                            int32_t cnt = s_b - s;
                            if (cnt > 4) cnt = 4;
                            const int is_first_grp = (s == s_a);
                            const int is_last_grp = (s + cnt == s_b);
                            const int fuse_2f = (is_last_grp && single_strip);
                            const int fuse_flush = (is_last_grp && !single_strip);
                            const float *sp_g[4];
                            for (int32_t k = 0; k < cnt; k++) {
                                sp_g[k] = sp->data + (size_t)(s + k) * seg_stride +
                                          (all_k0_const ? 0u : (size_t)(k0_max - sp->k0[s + k]) * 4u);
                            }
                            const int in_mode = is_first_grp ? (is_first_strip ? 0 : 1) : 2;
                            const int out_mode = fuse_2f ? 1 : (fuse_flush ? 2 : 0);
                            if (n_det > 1) {
                                segcomb_d4_mdet_leaf(n_vec, off_d4, w_d4, w0_s, w1_s, w2_s, w3_s, hot,
                                                     sp_g, cnt, n_det, det_stride, in_mode, out_mode,
                                                     acc_S, acc_far, acc_fai, acc_fbr, acc_fbi,
                                                     Bg * invD2, Ag * invD2, -2.0 * Cg * invD2);
                            } else if (cnt == 4) {
                                segcomb_d4_a4_leaf(n_vec, off_d4, w_d4, w0_s, w1_s, w2_s, w3_s, hot,
                                                   sp_g[0], sp_g[1], sp_g[2], sp_g[3],
                                                   in_mode, out_mode,
                                                   acc_S, acc_far, acc_fai, acc_fbr, acc_fbi,
                                                   Bg * invD2, Ag * invD2, -2.0 * Cg * invD2);
                            } else {
                                segcomb_d4_ak_leaf(n_vec, off_d4, w_d4, w0_s, w1_s, w2_s, w3_s, hot,
                                                   sp_g, cnt, in_mode, out_mode,
                                                   acc_S, acc_far, acc_fai, acc_fbr, acc_fbi,
                                                   Bg * invD2, Ag * invD2, -2.0 * Cg * invD2);
                            }
                        }
                    }

                    if (!single_strip) {
                        for (int64_t i = 0; i < tn_pad; i += 4) {
                            __m256d fr = _mm256_load_pd(acc_far + i);
                            __m256d fi = _mm256_load_pd(acc_fai + i);
                            __m256d br = _mm256_load_pd(acc_fbr + i);
                            __m256d bi = _mm256_load_pd(acc_fbi + i);
                            __m256d n2a = _mm256_fmadd_pd(fr, fr, _mm256_mul_pd(fi, fi));
                            __m256d n2b = _mm256_fmadd_pd(br, br, _mm256_mul_pd(bi, bi));
                            __m256d dot = _mm256_fmadd_pd(fr, br, _mm256_mul_pd(fi, bi));
                            __m256d s = _mm256_fmadd_pd(vC4, dot, _mm256_fmadd_pd(vA2, n2b, _mm256_mul_pd(vB2, n2a)));
                            _mm256_store_pd(acc_S + i, _mm256_add_pd(_mm256_load_pd(acc_S + i), s));
                        }
                    }
                }

                if (chunk_sorted) {
                    for (int64_t i = 0; i < tn; i++) stat[t0 + perm_c[i]] = (float)acc_S[i];
                } else {
                    for (int64_t i = 0; i < tn; i++) stat[t0 + i] = (float)acc_S[i];
                }
            }
        }
        if (!blk_used_tls) free(blk_buf);
    }
    free(blk_A);
    return oom_flag ? VN_ENOMEM : VN_OK;
}
#endif

vn_status vn_coh_segcomb_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl,
                              float *stat, vn_counters *cnt) {
    const int32_t N = spec->N;
    const int32_t G = (spec->G > 0) ? spec->G : 1;
    const int64_t M_tot = (int64_t)N * (int64_t)G;
    if (M_tot < 1 || M_tot > (int64_t)sp->n_seg) return VN_EINVAL;
    vn_status vs = vn_comb_validate_spectra(sp, VN_EMIT_COMPLEX, (int32_t)M_tot);
    if (vs != VN_OK) return vs;
    if (tpl->n == 0) return VN_OK;

    const int32_t s_start = (sp->n_seg - (int32_t)M_tot) / 2;
    const double df = 1.0 / ((double)sp->P * sp->T_seg);
    const double inv_df = 1.0 / df;
    const double m2 = sp->T_seg * sp->T_seg / 12.0;
    const int use_avx2 = vn_comb_use_avx2(spec->backend);

    vn_col_lookup col_lk;
    vn_col_lookup_init(&col_lk, sp);

    double col_cr_stk[128], col_sr_stk[128];
    int blk_unif_stk[512];
    double blk_h_stk[512];
    double *col_cr_heap = NULL, *col_sr_heap = NULL;
    int *blk_unif_heap = NULL;
    double *blk_h_heap = NULL;
    double *col_cr = col_cr_stk;
    double *col_sr = col_sr_stk;
    int *blk_unif = blk_unif_stk;
    double *blk_h = blk_h_stk;
    if (sp->n_col > 128) {
        col_cr = col_cr_heap = (double *)malloc((size_t)sp->n_col * sizeof(double));
        col_sr = col_sr_heap = (double *)malloc((size_t)sp->n_col * sizeof(double));
    }
    if (N > 512) {
        blk_unif = blk_unif_heap = (int *)malloc((size_t)N * sizeof(int));
        blk_h = blk_h_heap = (double *)malloc((size_t)N * sizeof(double));
    }
    if (!col_cr || !col_sr || !blk_unif || !blk_h) {
        free(col_cr_heap);
        free(col_sr_heap);
        free(blk_unif_heap);
        free(blk_h_heap);
        return VN_ENOMEM;
    }

    for (int32_t c = 0; c < sp->n_col; c++) {
        double cfd = sp->col_fd ? sp->col_fd[c] : 0.0;
        double ph = 0.5 * cfd * m2;
        ph -= floor(ph + 0.5);
        col_cr[c] = cos(2.0 * M_PI * ph);
        col_sr[c] = sin(2.0 * M_PI * ph);
    }

    int32_t M_act = 0;
    for (int32_t g = 0; g < N; g++) {
        int32_t s0 = s_start + g * G;
        blk_unif[g] = block_is_uniform(sp->t_mid, s0, s0 + G, &blk_h[g]);
        for (int32_t j = 0; j < G; j++) {
            if (!sp->seg_active || sp->seg_active[s0 + j]) M_act++;
        }
    }

    vn_combiner_variant var = spec->variant;
    if (var == VN_VAR_AUTO) {
        var = (sp->P == 1) ? VN_VAR_SEG_D4 : VN_VAR_SEG_REC;
    }

    if (var == VN_VAR_XFFT) {
        vn_status st;
#if VN_COMB_AVX2
        if (use_avx2 && spec->impl != 1) {
            st = eval_list_xfft_avx2(sp, &col_lk, col_cr, col_sr, s_start, N, G, m2, inv_df, blk_unif, blk_h, tpl,
                                     stat, cnt);
        } else
#endif
        {
            st = eval_list_xfft(sp, &col_lk, col_cr, col_sr, s_start, N, G, m2, inv_df, blk_unif, blk_h, tpl,
                                stat, cnt);
        }
        free(col_cr_heap);
        free(col_sr_heap);
        free(blk_unif_heap);
        free(blk_h_heap);
        return st;
    }

    if (var == VN_VAR_SEG_SINCOS) {
        int64_t n4 = (tpl->n / 4) * 4;
        #pragma omp parallel
        {
            vn_prec_thread_init();
            #pragma omp for schedule(dynamic, 16)
            for (int64_t q0 = 0; q0 < n4; q0 += 4) {
                double f4[4] = {tpl->lam[0][q0], tpl->lam[0][q0 + 1], tpl->lam[0][q0 + 2], tpl->lam[0][q0 + 3]};
                double fd4[4] = {tpl->lam[1][q0], tpl->lam[1][q0 + 1], tpl->lam[1][q0 + 2], tpl->lam[1][q0 + 3]};
                double fdd4[4] = {tpl->lam[2][q0], tpl->lam[2][q0 + 1], tpl->lam[2][q0 + 2], tpl->lam[2][q0 + 3]};
                float out4[4];
                eval_four_sincos(sp, &col_lk, col_cr, col_sr, s_start, N, G, m2, inv_df, blk_unif, blk_h, f4, fd4,
                                 fdd4, use_avx2, out4);
                stat[q0 + 0] = out4[0];
                stat[q0 + 1] = out4[1];
                stat[q0 + 2] = out4[2];
                stat[q0 + 3] = out4[3];
            }
        }
        if (n4 < tpl->n) {
            double f4[4] = {0, 0, 0, 0}, fd4[4] = {0, 0, 0, 0}, fdd4[4] = {0, 0, 0, 0};
            float out4[4];
            int64_t rem = tpl->n - n4;
            for (int64_t e = 0; e < rem; e++) {
                f4[e] = tpl->lam[0][n4 + e];
                fd4[e] = tpl->lam[1][n4 + e];
                fdd4[e] = tpl->lam[2][n4 + e];
            }
            eval_four_sincos(sp, &col_lk, col_cr, col_sr, s_start, N, G, m2, inv_df, blk_unif, blk_h, f4, fd4, fdd4,
                             use_avx2, out4);
            for (int64_t e = 0; e < rem; e++) stat[n4 + e] = out4[e];
        }
    } else if (var == VN_VAR_SEG_D4) {
#if VN_COMB_AVX2
        if (use_avx2 && spec->impl != 1) {
            vn_status st = eval_list_d4_avx2_blk(sp, &col_lk, col_cr, col_sr, s_start, N, G, m2, inv_df,
                                                 blk_unif, blk_h, tpl, stat, 1);
            if (st != VN_OK) {
                free(col_cr_heap);
                free(col_sr_heap);
                free(blk_unif_heap);
                free(blk_h_heap);
                return st;
            }
        } else
#endif
        {
            #pragma omp parallel
            {
                vn_prec_thread_init();
                #pragma omp for schedule(dynamic, 32)
                for (int64_t i = 0; i < tpl->n; i++) {
                    stat[i] = eval_one_d4(sp, &col_lk, col_cr, col_sr, s_start, N, G, m2, inv_df, blk_unif, blk_h,
                                          tpl->lam[0][i], tpl->lam[1][i], tpl->lam[2][i]);
                }
            }
        }
    } else {
        /* VN_VAR_SEG_REC: impl 0 ("default") = blocked 8-wide AVX2 fp32-phasor kernel;
         * impl 1 (ref_fp64) or scalar backend = original scalar fp64 cubic recurrence reference. */
#if VN_COMB_AVX2
        if (use_avx2 && spec->impl != 1) {
            vn_status st = eval_list_rec_avx2_blk(sp, &col_lk, col_cr, col_sr, s_start, N, G, m2, inv_df,
                                                  blk_unif, blk_h, tpl, NULL, stat, 1);
            if (st != VN_OK) {
                free(col_cr_heap);
                free(col_sr_heap);
                free(blk_unif_heap);
                free(blk_h_heap);
                return st;
            }
        } else
#endif
        {
            #pragma omp parallel
            {
                vn_prec_thread_init();
                #pragma omp for schedule(dynamic, 32)
                for (int64_t i = 0; i < tpl->n; i++) {
                    stat[i] = eval_one_rec(sp, &col_lk, col_cr, col_sr, s_start, N, G, m2, inv_df, blk_unif, blk_h,
                                           tpl->lam[0][i], tpl->lam[1][i], tpl->lam[2][i]);
                }
            }
        }
    }

    free(col_cr_heap);
    free(col_sr_heap);
    free(blk_unif_heap);
    free(blk_h_heap);

    vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
    vn_count(cnt, VN_U_CHILD_TERM, (uint64_t)tpl->n * (uint64_t)M_act);
    vn_count(cnt, VN_U_SEGCOMB_FLOP, (uint64_t)tpl->n * (52u * (uint64_t)M_act + 300u));
    return VN_OK;
}

vn_status vn_coh_segcomb_full(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                              const vn_box *box, const vn_tile_geom *tile, const vn_select_spec *sel,
                              vn_arena *arena, vn_survivors *out, vn_counters *cnt) {
    const int32_t N = spec->N;
    const int32_t G = (spec->G > 0) ? spec->G : 1;
    const int64_t M_tot = (int64_t)N * (int64_t)G;
    if (M_tot < 1 || M_tot > (int64_t)sp->n_seg) return VN_EINVAL;
    vn_status vs = vn_comb_validate_spectra(sp, VN_EMIT_COMPLEX, (int32_t)M_tot);
    if (vs != VN_OK) return vs;

    vn_bank_bounds bb;
    if (!vn_bank_bounds_init(bank, &bb)) {
        return vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
    }

    /* Stream bank in chunks of up to 4096 templates through vn_coh_segcomb_list with fused threshold filter. */
    const int64_t chunk_cap = (bb.total < 4096) ? bb.total : 4096;
    size_t mark = vn_arena_mark(arena);
    vn_templates chunk;
    vn_status ast = vn_templates_alloc(arena, chunk_cap, &chunk);
    if (ast != VN_OK) return ast;
    float *cstat = (float *)vn_arena_alloc(arena, (size_t)chunk_cap * sizeof(float), VN_ALIGN);
    if (!cstat) {
        vn_arena_release(arena, mark);
        return VN_ENOMEM;
    }

    const float thr = vn_comb_thresh(sel);
    vn_surv_vec surv;
    vn_surv_vec_init(&surv);
    vn_status st = VN_OK;

#if VN_COMB_AVX2
#define SEGCOMB_FILTER_AVX2(NFILL) \
        if (vn_comb_use_avx2(spec->backend)) { \
            const __m256 _tv = _mm256_set1_ps(thr); \
            for (; _i + 8 <= (NFILL) && st == VN_OK; _i += 8) { \
                __m256 _v = _mm256_loadu_ps(cstat + _i); \
                int _mk = _mm256_movemask_ps(_mm256_cmp_ps(_v, _tv, _CMP_GE_OQ)); \
                if (__builtin_expect(_mk != 0, 0)) { \
                    while (_mk) { \
                        int _b = __builtin_ctz(_mk); \
                        int64_t _idx = _i + _b; \
                        vn_surv_rec _r; \
                        for (int _d = 0; _d < VN_NDIM; _d++) _r.c[_d] = chunk.c[_d][_idx]; \
                        for (int _d = 0; _d < VN_NPHYS; _d++) _r.lam[_d] = chunk.lam[_d][_idx]; \
                        _r.stat = cstat[_idx]; \
                        _r.aux = 0; \
                        if (!vn_surv_vec_push(&surv, &_r)) { st = VN_ENOMEM; break; } \
                        _mk &= _mk - 1; \
                    } \
                } \
            } \
        }
#else
#define SEGCOMB_FILTER_AVX2(NFILL) do {} while (0)
#endif

#define SEGCOMB_FILTER_CHUNK(NFILL) do { \
        int64_t _i = 0; \
        SEGCOMB_FILTER_AVX2(NFILL); \
        for (; _i < (NFILL) && st == VN_OK; _i++) { \
            if (__builtin_expect(cstat[_i] >= thr, 0)) { \
                vn_surv_rec _r; \
                for (int _d = 0; _d < VN_NDIM; _d++) _r.c[_d] = chunk.c[_d][_i]; \
                for (int _d = 0; _d < VN_NPHYS; _d++) _r.lam[_d] = chunk.lam[_d][_i]; \
                _r.stat = cstat[_i]; \
                _r.aux = 0; \
                if (!vn_surv_vec_push(&surv, &_r)) st = VN_ENOMEM; \
            } \
        } \
    } while (0)

    int64_t filled = 0;
    for (int32_t c3 = bb.lo[3]; c3 < bb.hi[3] && st == VN_OK; c3++) {
        for (int32_t c2 = bb.lo[2]; c2 < bb.hi[2] && st == VN_OK; c2++) {
            for (int32_t c1 = bb.lo[1]; c1 < bb.hi[1] && st == VN_OK; c1++) {
                int32_t c_rest[3] = {c1, c2, c3};
                int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
                st = vn_comb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step);
                if (st != VN_OK || c0_lo > c0_hi) continue;
                double lam0[VN_NPHYS];
                vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
                double dl0 = bank->gen[0][0] * (double)c0_step;
                double dl1 = bank->gen[1][0] * (double)c0_step;
                double dl2 = bank->gen[2][0] * (double)c0_step;
                int64_t nk = (int64_t)(c0_hi - c0_lo) / (int64_t)c0_step + 1;
                for (int64_t k = 0; k < nk && st == VN_OK; k++) {
                    chunk.c[0][filled] = c0_lo + (int32_t)k * c0_step;
                    chunk.c[1][filled] = c1;
                    chunk.c[2][filled] = c2;
                    chunk.c[3][filled] = c3;
                    chunk.lam[0][filled] = lam0[0] + dl0 * (double)k;
                    chunk.lam[1][filled] = lam0[1] + dl1 * (double)k;
                    chunk.lam[2][filled] = lam0[2] + dl2 * (double)k;
                    filled++;
                    if (filled == chunk_cap) {
                        chunk.n = filled;
                        st = vn_coh_segcomb_list(spec, sp, &chunk, cstat, cnt);
                        if (st == VN_OK) { SEGCOMB_FILTER_CHUNK(filled); }
                        filled = 0;
                    }
                }
            }
        }
    }
    if (filled > 0 && st == VN_OK) {
        chunk.n = filled;
        st = vn_coh_segcomb_list(spec, sp, &chunk, cstat, cnt);
        if (st == VN_OK) { SEGCOMB_FILTER_CHUNK(filled); }
    }
#undef SEGCOMB_FILTER_CHUNK
#undef SEGCOMB_FILTER_AVX2

    vn_arena_release(arena, mark);
    if (st == VN_OK) st = vn_comb_finalize_survivors(out, arena, surv.data, surv.n, bank->shift_id);
    vn_surv_vec_free(&surv);
    return st;
}

/* ---------- Shared coherent single-block evaluator for MAXPLUS_TRACK over COH_SEGCOMB blocks (COH-HMM) ---------- */
vn_status vn_coh_block_ctx_init(vn_coh_block_ctx *ctx, const vn_segspectra *sp, int32_t N, int32_t G) {
    memset(ctx, 0, sizeof *ctx);
    if (!sp || N < 1 || G < 1) return VN_EINVAL;
    int64_t M_tot = (int64_t)N * (int64_t)G;
    if (M_tot > (int64_t)sp->n_seg) return VN_EINVAL;
    vn_status vs = vn_comb_validate_spectra(sp, VN_EMIT_COMPLEX, (int32_t)M_tot);
    if (vs != VN_OK) return vs;

    ctx->sp = sp;
    vn_col_lookup_init(&ctx->col_lk, sp);
    ctx->s_start = (sp->n_seg - (int32_t)M_tot) / 2;
    ctx->N = N;
    ctx->G = G;
    ctx->m2 = sp->T_seg * sp->T_seg / 12.0;
    ctx->inv_df_seg = (double)sp->P * sp->T_seg;

    ctx->col_cr = (double *)malloc((size_t)sp->n_col * sizeof(double));
    ctx->col_sr = (double *)malloc((size_t)sp->n_col * sizeof(double));
    ctx->blk_unif = (int *)malloc((size_t)N * sizeof(int));
    ctx->blk_h = (double *)malloc((size_t)N * sizeof(double));
    if (!ctx->col_cr || !ctx->col_sr || !ctx->blk_unif || !ctx->blk_h) {
        vn_coh_block_ctx_free(ctx);
        return VN_ENOMEM;
    }

    for (int32_t c = 0; c < sp->n_col; c++) {
        double cfd = sp->col_fd ? sp->col_fd[c] : 0.0;
        double ph = 0.5 * cfd * ctx->m2;
        ph -= floor(ph + 0.5);
        ctx->col_cr[c] = cos(2.0 * M_PI * ph);
        ctx->col_sr[c] = sin(2.0 * M_PI * ph);
    }

    int32_t M_act = 0;
    for (int32_t g = 0; g < N; g++) {
        int32_t s0 = ctx->s_start + g * G;
        ctx->blk_unif[g] = block_is_uniform(sp->t_mid, s0, s0 + G, &ctx->blk_h[g]);
        for (int32_t j = 0; j < G; j++) {
            if (!sp->seg_active || sp->seg_active[s0 + j]) M_act++;
        }
    }
    ctx->M_act = M_act;
    return VN_OK;
}

void vn_coh_block_ctx_free(vn_coh_block_ctx *ctx) {
    if (!ctx) return;
    free(ctx->col_cr);
    free(ctx->col_sr);
    free(ctx->blk_unif);
    free(ctx->blk_h);
    memset(ctx, 0, sizeof *ctx);
}

void vn_coh_block_row_eval(const vn_coh_block_ctx *ctx, int32_t g, double f0, double fd, double fdd,
                           double f_step, int32_t Nf, int use_avx2, float *out) {
    const int32_t s0 = ctx->s_start + g * ctx->G;
    const int is_unif = ctx->blk_unif[g];
    const double h_blk = ctx->blk_h[g];

    if (ctx->sp->P == 1) {
#if VN_COMB_AVX2
        if (use_avx2 && Nf >= 8) {
            int row_tls = 0;
            double *f_arr = (double *)seg_tls_acquire(&g_seg_tls_cohrow, (size_t)Nf * 3u * sizeof(double),
                                                      (1u << 20), &row_tls);
            if (f_arr) {
                double *fd_arr = f_arr + Nf;
                double *fdd_arr = fd_arr + Nf;
                for (int32_t k = 0; k < Nf; k++) {
                    f_arr[k] = f0 + (double)k * f_step;
                    fd_arr[k] = fd;
                    fdd_arr[k] = fdd;
                }
                vn_templates t_sub;
                memset(&t_sub, 0, sizeof t_sub);
                t_sub.n = Nf;
                t_sub.lam[0] = f_arr;
                t_sub.lam[1] = fd_arr;
                t_sub.lam[2] = fdd_arr;
                vn_status st = eval_list_d4_avx2_blk(ctx->sp, &ctx->col_lk, ctx->col_cr, ctx->col_sr, s0, 1, ctx->G,
                                                     ctx->m2, ctx->inv_df_seg, &is_unif, &h_blk, &t_sub, out, 0);
                if (!row_tls) free(f_arr);
                if (st == VN_OK) return;
            }
        }
#endif
        for (int32_t k = 0; k < Nf; k++) {
            out[k] = eval_one_d4(ctx->sp, &ctx->col_lk, ctx->col_cr, ctx->col_sr, s0, 1, ctx->G, ctx->m2,
                                 ctx->inv_df_seg, &is_unif, &h_blk, f0 + (double)k * f_step, fd, fdd);
        }
        return;
    }

#if VN_COMB_AVX2
    if (use_avx2 && Nf >= 8) {
        int row_tls = 0;
        double *f_arr = (double *)seg_tls_acquire(&g_seg_tls_cohrow, (size_t)Nf * 3u * sizeof(double),
                                                  (1u << 20), &row_tls);
        if (f_arr) {
            double *fd_arr = f_arr + Nf;
            double *fdd_arr = fd_arr + Nf;
            for (int32_t k = 0; k < Nf; k++) {
                f_arr[k] = f0 + (double)k * f_step;
                fd_arr[k] = fd;
                fdd_arr[k] = fdd;
            }
            vn_templates t_sub;
            memset(&t_sub, 0, sizeof t_sub);
            t_sub.n = Nf;
            t_sub.lam[0] = f_arr;
            t_sub.lam[1] = fd_arr;
            t_sub.lam[2] = fdd_arr;
            vn_status st = eval_list_rec_avx2_blk(ctx->sp, &ctx->col_lk, ctx->col_cr, ctx->col_sr, s0, 1, ctx->G,
                                                  ctx->m2, ctx->inv_df_seg, &is_unif, &h_blk, &t_sub, NULL, out, 0);
            if (!row_tls) free(f_arr);
            if (st == VN_OK) return;
        }
    }
#endif

    const double fd4[4] = {fd, fd, fd, fd};
    const double fdd4[4] = {fdd, fdd, fdd, fdd};
    int32_t k = 0;
    for (; k + 4 <= Nf; k += 4) {
        double f4[4] = {
            f0 + (double)(k + 0) * f_step,
            f0 + (double)(k + 1) * f_step,
            f0 + (double)(k + 2) * f_step,
            f0 + (double)(k + 3) * f_step,
        };
        eval_four_sincos(ctx->sp, &ctx->col_lk, ctx->col_cr, ctx->col_sr, s0, 1, ctx->G, ctx->m2, ctx->inv_df_seg,
                         &is_unif, &h_blk, f4, fd4, fdd4, use_avx2, out + k);
    }
    if (k < Nf) {
        int32_t rem = Nf - k;
        double f4[4] = {0.0, 0.0, 0.0, 0.0};
        float out4[4];
        for (int32_t e = 0; e < rem; e++) f4[e] = f0 + (double)(k + e) * f_step;
        eval_four_sincos(ctx->sp, &ctx->col_lk, ctx->col_cr, ctx->col_sr, s0, 1, ctx->G, ctx->m2, ctx->inv_df_seg,
                         &is_unif, &h_blk, f4, fd4, fdd4, use_avx2, out4);
        for (int32_t e = 0; e < rem; e++) out[k + e] = out4[e];
    }
}
