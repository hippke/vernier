/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * coh_span.c -- VN_SPEC_COH_SPAN: coherent F-statistic over a long span (eager full-grid + lazy DFT/zoom).
 * Chirp phase referenced to ref_time_gps (fp64, prec.h R1), matching LAL CFSv2 / t0_fstat_grid.
 *
 * impl == 0 (default, EXACT): zero-copy / word-wise load, 4-wide AVX2 fp64 octant polynomial sincos (<2e-16),
 *   zero-padded pruned P x M FFTs (L2 in-place for M >= 131072), AVX2 extraction, and L1-blocked
 *   multi-bin AVX2 linear-phasor lazy DFT.
 * impl == 1 ("ref", or VERNIER_SPECTRA_COHSPAN_IMPL=ref): original scalar fp64 reference.
 */
#include <math.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#include "spectra_internal.h"

/* ========================== fp64 octant polynomial sincos (< 2e-16) ========================== */

#if VN_USE_AVX2
static inline void coh_avx2_sincos_cycles(__m256d cyc, __m256d *sin_out, __m256d *cos_out) {
    const __m256d c4 = _mm256_set1_pd(4.0);
    const __m256d c_qtr = _mm256_set1_pd(0.25);
    const __m256d c_2pi = _mm256_set1_pd(VN_TWO_PI);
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

static inline double coh_hsum256_pd(__m256d v) {
    __m128d lo = _mm256_castpd256_pd128(v);
    __m128d hi = _mm256_extractf128_pd(v, 1);
    __m128d s = _mm_add_pd(lo, hi);
    return _mm_cvtsd_f64(_mm_add_sd(s, _mm_unpackhi_pd(s, s)));
}
#endif

/* ========================== Reference implementation (impl == 1) ========================== */

static void coh_load_ab_ref(const vn_bandseries *bs, int64_t a, int64_t len,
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
            for (int64_t j = 0; j < len; j++) {
                if (bs->valid && !vn_bs_is_valid(bs, d, a + j)) continue;
                xa_r[j] += ar[j]; xa_i[j] += ai[j];
                xb_r[j] += br[j]; xb_i[j] += bi[j];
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

#ifdef VN_HAVE_FFTW

static void coh_demod_fill_ref(const float *xa_r, const float *xa_i, const float *xb_r, const float *xb_i,
                               int64_t len, int64_t Nf, double t_start, double dt, double fd, double fdd, double u_fft,
                               float *in_a, float *in_b, float *ch_r, float *ch_i) {
    int64_t n_init = (len < Nf) ? len : Nf;
    if (fd == 0.0 && fdd == 0.0 && u_fft == 0.0) {
        for (int64_t j = 0; j < n_init; j++) {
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
        for (int64_t j = 0; j < len; j++) {
            double t = t_start + (double)j * dt;
            double cyc = -(0.5 * fd + (fdd / 6.0) * t) * t * t - u_fft * (double)j * invNf;
            cyc -= floor(cyc);
            double ang = VN_TWO_PI * cyc;
            ch_r[j] = (float)cos(ang);
            ch_i[j] = (float)sin(ang);
        }
        for (int64_t j = 0; j < n_init; j++) {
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

static vn_status coh_span_ref(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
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
        out->seg_active[s] = is_complex
                                 ? (uint8_t)(len > 0 && (A > 0.0 || B > 0.0))
                                 : (uint8_t)(len > 0 && D > 1.0e-12 * (A * B + 1.0e-300));
    }

    uint64_t total_ffts = 0, total_demod = 0, total_fstat = 0;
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
        if (!in_a || !in_b || !out_a || !out_b || !xa_r || !xa_i || !xb_r || !xb_i || !ch_r || !ch_i) oom = 1;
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
                coh_load_ab_ref(bs, a, len, xa_r, xa_i, xb_r, xb_i);
                cached_s = s;
            }

            double t_start = (bs->t0_gps + (double)a * bs->dt) - bs->ref_time_gps;
            double fdc = out->col_fd[c];
            double fddc = out->col_fdd[c];
            double u_fft = g->u_fft[s];

            coh_demod_fill_ref(xa_r, xa_i, xb_r, xb_i, len, Nf, t_start - out->t_mid[s], bs->dt, fdc, fddc, u_fft,
                               (float *)in_a, (float *)in_b, ch_r, ch_i);
            if (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) total_demod += (uint64_t)len;

            fftwf_execute_dft(plan, in_a, out_a);
            fftwf_execute_dft(plan, in_b, out_b);
            total_ffts += 2;

            int64_t k_start = out->k0[s] - (int64_t)g->pad_bins;
            const float *oa = (const float *)out_a;
            const float *ob = (const float *)out_b;

            if (is_complex) {
                for (int64_t i = 0; i < row_len; i++) {
                    int64_t k = k_start + i;
                    double cyc = -((double)k + u_fft) * g->df_out * t_start;
                    cyc -= floor(cyc);
                    float rrf = (float)cos(VN_TWO_PI * cyc);
                    float rif = (float)sin(VN_TWO_PI * cyc);
                    int64_t km = k % Nf;
                    if (km < 0) km += Nf;
                    float ar = oa[2 * km + 0], ai = oa[2 * km + 1];
                    float br = ob[2 * km + 0], bi = ob[2 * km + 1];
                    row_base[4 * i + 0] = ar * rrf - ai * rif;
                    row_base[4 * i + 1] = ar * rif + ai * rrf;
                    row_base[4 * i + 2] = br * rrf - bi * rif;
                    row_base[4 * i + 3] = br * rif + bi * rrf;
                }
            } else {
                double A = out->abc[s * 3 + 0];
                double B = out->abc[s * 3 + 1];
                double C = out->abc[s * 3 + 2];
                double D = A * B - C * C;
                float fA = (float)(2.0 * A / D);
                float fB = (float)(2.0 * B / D);
                float f2C = (float)(-4.0 * C / D);
                for (int64_t i = 0; i < row_len; i++) {
                    int64_t km = (k_start + i) % Nf;
                    if (km < 0) km += Nf;
                    float ar = oa[2 * km + 0], ai = oa[2 * km + 1];
                    float br = ob[2 * km + 0], bi = ob[2 * km + 1];
                    row_base[i] = fB * (ar * ar + ai * ai) + fA * (br * br + bi * bi) + f2C * (ar * br + ai * bi);
                }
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

#endif /* VN_HAVE_FFTW */

static vn_status coh_span_lazy_ref(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                                   const vn_spectra_request *req, int64_t n_req,
                                   vn_segspectra *out, vn_counters *cnt) {
    const int is_complex = (spec->emit == VN_EMIT_COMPLEX);
    const int32_t n_col = g->n_col;
    const double df = g->df_out;

    uint8_t *touched = (uint8_t *)calloc((size_t)g->n_seg, sizeof(uint8_t));
    if (!touched) return VN_ENOMEM;
    for (int64_t r = 0; r < n_req; r++) touched[req[r].seg] = 1;

    int64_t max_len = 1;
    for (int32_t s = 0; s < g->n_seg; s++) {
        if (!touched[s]) continue;
        int64_t a = g->j0[s], b = g->j1[s];
        int64_t len = b - a;
        if (len > max_len) max_len = len;
        double A = 0.0, B = 0.0, C = 0.0;
        vn_segment_abc(bs, a, b, &A, &B, &C);
        out->abc[s * 3 + 0] = A;
        out->abc[s * 3 + 1] = B;
        out->abc[s * 3 + 2] = C;
        double D = A * B - C * C;
        out->seg_active[s] = is_complex
                                 ? (uint8_t)(len > 0 && (A > 0.0 || B > 0.0))
                                 : (uint8_t)(len > 0 && D > 1.0e-12 * (A * B + 1.0e-300));
    }
    free(touched);

    uint64_t total_demod = 0, total_fstat = 0;
    int oom = 0;

    #pragma omp parallel if(!omp_in_parallel()) reduction(+:total_demod, total_fstat) reduction(|:oom)
    {
        vn_prec_thread_init();
        float *xa_r = (float *)malloc(sizeof(float) * (size_t)max_len);
        float *xa_i = (float *)malloc(sizeof(float) * (size_t)max_len);
        float *xb_r = (float *)malloc(sizeof(float) * (size_t)max_len);
        float *xb_i = (float *)malloc(sizeof(float) * (size_t)max_len);
        if (!xa_r || !xa_i || !xb_r || !xb_i) oom = 1;
        int32_t cached_s = -1;

        #pragma omp for schedule(dynamic, 1)
        for (int64_t r = 0; r < n_req; r++) {
            if (oom) continue;
            int32_t s = req[r].seg;
            int32_t c = req[r].col;
            if (!out->seg_active[s]) continue;

            int64_t a = g->j0[s], b = g->j1[s];
            int64_t len = b - a;
            if (s != cached_s) {
                coh_load_ab_ref(bs, a, len, xa_r, xa_i, xb_r, xb_i);
                cached_s = s;
            }

            double t_start = (bs->t0_gps + (double)a * bs->dt) - bs->ref_time_gps;
            double fdc = out->col_fd[c];
            double fddc = out->col_fdd[c];
            double A = out->abc[s * 3 + 0];
            double B = out->abc[s * 3 + 1];
            double C = out->abc[s * 3 + 2];
            double D = A * B - C * C;
            float fA = (!is_complex && D > 0.0) ? (float)(2.0 * A / D) : 0.0f;
            float fB = (!is_complex && D > 0.0) ? (float)(2.0 * B / D) : 0.0f;
            float f2C = (!is_complex && D > 0.0) ? (float)(-4.0 * C / D) : 0.0f;

            for (int64_t k = req[r].bin_lo; k < req[r].bin_hi; k++) {
                double nu = (double)k * df;
                double far = 0.0, fai = 0.0, fbr = 0.0, fbi = 0.0;
                for (int64_t j = 0; j < len; j++) {
                    double t = t_start + (double)j * bs->dt;
                    /* column chirp around the segment midpoint (docs/UNITS.md: col_fd at t_mid[s]) */
                    double tau = t - out->t_mid[s];
                    double cyc = -nu * t - (0.5 * fdc + (fddc / 6.0) * tau) * tau * tau;
                    cyc -= floor(cyc);
                    double ang = VN_TWO_PI * cyc;
                    double cr = cos(ang), ci = sin(ang);
                    double ar = (double)xa_r[j], ai = (double)xa_i[j];
                    double br = (double)xb_r[j], bi = (double)xb_i[j];
                    far += ar * cr - ai * ci;
                    fai += ar * ci + ai * cr;
                    fbr += br * cr - bi * ci;
                    fbi += br * ci + bi * cr;
                }
                total_demod += (uint64_t)len;
                int64_t slot = (k - out->k0[s]) + (int64_t)g->pad_bins;
                if (is_complex) {
                    float *dst4 = out->data + (((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride + (size_t)slot) * 4u;
                    dst4[0] = (float)far;
                    dst4[1] = (float)fai;
                    dst4[2] = (float)fbr;
                    dst4[3] = (float)fbi;
                } else {
                    float *dst = out->data + ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride;
                    float ar = (float)far, ai = (float)fai, br = (float)fbr, bi = (float)fbi;
                    dst[slot] = fB * (ar * ar + ai * ai) + fA * (br * br + bi * bi) + f2C * (ar * br + ai * bi);
                    total_fstat += 1;
                }
            }
        }
        free(xa_r); free(xa_i); free(xb_r); free(xb_i);
    }

    if (oom) return VN_ENOMEM;
    vn_count(cnt, VN_U_DEMOD_SAMPLE, total_demod);
    vn_count(cnt, VN_U_FSTAT_BIN, total_fstat);
    return VN_OK;
}

/* ========================== Fast EXACT implementation (impl == 0) ========================== */

static void coh_load_ab_fast(const vn_bandseries *bs, int64_t a, int64_t len,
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
                for (int64_t j = 0; j < len; j++) {
                    if (!vn_bs_is_valid(bs, d, a + j)) continue;
                    float aw = wa[j], bw = wb[j];
                    buf_ar[j] += aw * zr[j]; buf_ai[j] += aw * zi[j];
                    buf_br[j] += bw * zr[j]; buf_bi[j] += bw * zi[j];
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

/* Exact fp64-phase cubic chirp demodulation into split (ya, yb) using 4-wide AVX2 octant polynomial sincos. */
static void coh_demod_split_fp64(const float *xa_r, const float *xa_i, const float *xb_r, const float *xb_i,
                                 int64_t len, int64_t Nf, double t_start, double dt,
                                 double fd, double fdd, double u_fft,
                                 float *ya_r, float *ya_i, float *yb_r, float *yb_i) {
    const double invNf = (Nf > 0) ? (1.0 / (double)Nf) : 0.0;
    const double hfd = 0.5 * fd;
    const double sfdd = fdd / 6.0;
    int64_t j = 0;
#if VN_USE_AVX2
    const __m256d vt0 = _mm256_set1_pd(t_start);
    const __m256d vdt = _mm256_set1_pd(dt);
    const __m256d vhfd = _mm256_set1_pd(hfd);
    const __m256d vsfdd = _mm256_set1_pd(sfdd);
    const __m256d vu = _mm256_set1_pd(u_fft * invNf);
    const __m256d voff = _mm256_set_pd(3.0, 2.0, 1.0, 0.0);
    for (; j + 4 <= len; j += 4) {
        __m256d vj = _mm256_add_pd(_mm256_set1_pd((double)j), voff);
        __m256d vt = _mm256_fmadd_pd(vj, vdt, vt0);
        __m256d vt2 = _mm256_mul_pd(vt, vt);
        __m256d p = _mm256_fmadd_pd(vsfdd, vt, vhfd);
        __m256d cyc = _mm256_sub_pd(_mm256_setzero_pd(), _mm256_fmadd_pd(p, vt2, _mm256_mul_pd(vu, vj)));
        cyc = _mm256_sub_pd(cyc, _mm256_floor_pd(cyc));
        __m256d vs, vc;
        coh_avx2_sincos_cycles(cyc, &vs, &vc);
        __m128 cr = _mm256_cvtpd_ps(vc), ci = _mm256_cvtpd_ps(vs);
        __m128 ar = _mm_loadu_ps(xa_r + j), ai = _mm_loadu_ps(xa_i + j);
        __m128 br = _mm_loadu_ps(xb_r + j), bi = _mm_loadu_ps(xb_i + j);
        _mm_storeu_ps(ya_r + j, _mm_fnmadd_ps(ai, ci, _mm_mul_ps(ar, cr)));
        _mm_storeu_ps(ya_i + j, _mm_fmadd_ps(ai, cr, _mm_mul_ps(ar, ci)));
        _mm_storeu_ps(yb_r + j, _mm_fnmadd_ps(bi, ci, _mm_mul_ps(br, cr)));
        _mm_storeu_ps(yb_i + j, _mm_fmadd_ps(bi, cr, _mm_mul_ps(br, ci)));
    }
#endif
    for (; j < len; j++) {
        double t = t_start + (double)j * dt;
        double cyc = -(hfd + sfdd * t) * t * t - u_fft * (double)j * invNf;
        cyc -= floor(cyc);
        double ang = VN_TWO_PI * cyc;
        float cr = (float)cos(ang), ci = (float)sin(ang);
        float ar = xa_r[j], ai = xa_i[j], br = xb_r[j], bi = xb_i[j];
        ya_r[j] = ar * cr - ai * ci;
        ya_i[j] = ar * ci + ai * cr;
        yb_r[j] = br * cr - bi * ci;
        yb_i[j] = br * ci + bi * cr;
    }
}

#ifdef VN_HAVE_FFTW

static void coh_pack_twiddle_1(const float *yr, const float *yi,
                               int64_t len, int64_t M, int64_t Nf, int64_t r,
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
    } else {
        const double slope = -(double)r / (double)Nf;
        int64_t j = 0;
#if VN_USE_AVX2
        const __m256d vsl = _mm256_set1_pd(slope);
        const __m256d voff = _mm256_set_pd(3.0, 2.0, 1.0, 0.0);
        for (; j + 4 <= n_init; j += 4) {
            __m256d vj = _mm256_add_pd(_mm256_set1_pd((double)j), voff);
            __m256d cyc = _mm256_mul_pd(vsl, vj);
            cyc = _mm256_sub_pd(cyc, _mm256_floor_pd(cyc));
            __m256d vs, vc;
            coh_avx2_sincos_cycles(cyc, &vs, &vc);
            __m128 cr = _mm256_cvtpd_ps(vc), ci = _mm256_cvtpd_ps(vs);
            __m128 ar = _mm_loadu_ps(yr + j), ai = _mm_loadu_ps(yi + j);
            __m128 tr = _mm_fnmadd_ps(ai, ci, _mm_mul_ps(ar, cr));
            __m128 ti = _mm_fmadd_ps(ai, cr, _mm_mul_ps(ar, ci));
            _mm_storeu_ps(in + 2 * j,     _mm_unpacklo_ps(tr, ti));
            _mm_storeu_ps(in + 2 * j + 4, _mm_unpackhi_ps(tr, ti));
        }
#endif
        for (; j < n_init; j++) {
            double cyc = slope * (double)j; cyc -= floor(cyc);
            float cr = (float)cos(VN_TWO_PI * cyc), ci = (float)sin(VN_TWO_PI * cyc);
            float ar = yr[j], ai = yi[j];
            in[2 * j + 0] = ar * cr - ai * ci;
            in[2 * j + 1] = ar * ci + ai * cr;
        }
        for (int64_t jj = M; jj < len; jj++) {
            double cyc = slope * (double)jj; cyc -= floor(cyc);
            float cr = (float)cos(VN_TWO_PI * cyc), ci = (float)sin(VN_TWO_PI * cyc);
            float ar = yr[jj], ai = yi[jj];
            int64_t idx = jj % M;
            in[2 * idx + 0] += ar * cr - ai * ci;
            in[2 * idx + 1] += ar * ci + ai * cr;
        }
    }
    if (len < M) {
        memset(in + 2 * len, 0, sizeof(float) * 2 * (size_t)(M - len));
    }
}

static void coh_extract_2f_strided(const float *oa, const float *ob, int64_t M,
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
        __m256 vfA = _mm256_set1_ps(fA), vfB = _mm256_set1_ps(fB), vf2C = _mm256_set1_ps(f2C);
        float tmp[8];
        for (; t + 8 <= chunk; t += 8) {
            __m256 a0 = _mm256_loadu_ps(oa + 2 * (qm + t));
            __m256 a1 = _mm256_loadu_ps(oa + 2 * (qm + t) + 8);
            __m256 alo = _mm256_permute2f128_ps(a0, a1, 0x20);
            __m256 ahi = _mm256_permute2f128_ps(a0, a1, 0x31);
            __m256 ar = _mm256_shuffle_ps(alo, ahi, 0x88);
            __m256 ai = _mm256_shuffle_ps(alo, ahi, 0xDD);
            __m256 b0 = _mm256_loadu_ps(ob + 2 * (qm + t));
            __m256 b1 = _mm256_loadu_ps(ob + 2 * (qm + t) + 8);
            __m256 blo = _mm256_permute2f128_ps(b0, b1, 0x20);
            __m256 bhi = _mm256_permute2f128_ps(b0, b1, 0x31);
            __m256 br = _mm256_shuffle_ps(blo, bhi, 0x88);
            __m256 bi = _mm256_shuffle_ps(blo, bhi, 0xDD);
            __m256 aa = _mm256_fmadd_ps(ar, ar, _mm256_mul_ps(ai, ai));
            __m256 bb = _mm256_fmadd_ps(br, br, _mm256_mul_ps(bi, bi));
            __m256 ab = _mm256_fmadd_ps(ar, br, _mm256_mul_ps(ai, bi));
            __m256 v = _mm256_fmadd_ps(vfB, aa, _mm256_fmadd_ps(vfA, bb, _mm256_mul_ps(vf2C, ab)));
            if (dst_stride == 1) {
                _mm256_storeu_ps(dst + i + t, v);
            } else {
                _mm256_storeu_ps(tmp, v);
                float *dp = dst + (i + t) * dst_stride;
                dp[0 * dst_stride] = tmp[0]; dp[1 * dst_stride] = tmp[1];
                dp[2 * dst_stride] = tmp[2]; dp[3 * dst_stride] = tmp[3];
                dp[4 * dst_stride] = tmp[4]; dp[5 * dst_stride] = tmp[5];
                dp[6 * dst_stride] = tmp[6]; dp[7 * dst_stride] = tmp[7];
            }
        }
#endif
        for (; t < chunk; t++) {
            float ar = oa[2 * (qm + t) + 0], ai = oa[2 * (qm + t) + 1];
            float br = ob[2 * (qm + t) + 0], bi = ob[2 * (qm + t) + 1];
            dst[(i + t) * dst_stride] = fB * (ar * ar + ai * ai) + fA * (br * br + bi * bi) + f2C * (ar * br + ai * bi);
        }
        i += chunk;
    }
}

static void coh_extract_complex_strided(const float *oa, const float *ob, int64_t M,
                                        int64_t q_start, int64_t k_first, int64_t bin_step, int64_t n_out,
                                        double df, double t_start, double u_fft,
                                        float *dst4) {
    int64_t i = 0;
    const double scale = -df * t_start;
    while (i < n_out) {
        int64_t qm = (q_start + i) % M;
        if (qm < 0) qm += M;
        int64_t chunk = n_out - i;
        if (qm + chunk > M) chunk = M - qm;
        int64_t t = 0;
#if VN_USE_AVX2
        const __m256d vsc = _mm256_set1_pd(scale);
        const __m256d vbs = _mm256_set1_pd((double)bin_step);
        const __m256d voff = _mm256_set_pd(3.0, 2.0, 1.0, 0.0);
        const int64_t fstride = 4 * bin_step;
        for (; t + 4 <= chunk; t += 4) {
            __m256d vk = _mm256_fmadd_pd(_mm256_add_pd(_mm256_set1_pd((double)(i + t)), voff),
                                         vbs, _mm256_set1_pd((double)k_first + u_fft));
            __m256d cyc = _mm256_mul_pd(vk, vsc);
            cyc = _mm256_sub_pd(cyc, _mm256_floor_pd(cyc));
            __m256d vs, vc;
            coh_avx2_sincos_cycles(cyc, &vs, &vc);
            __m128 rr = _mm256_cvtpd_ps(vc), ri = _mm256_cvtpd_ps(vs);

            __m128 a0 = _mm_loadu_ps(oa + 2 * (qm + t));
            __m128 a1 = _mm_loadu_ps(oa + 2 * (qm + t) + 4);
            __m128 ar = _mm_shuffle_ps(a0, a1, 0x88);
            __m128 ai = _mm_shuffle_ps(a0, a1, 0xDD);
            __m128 b0 = _mm_loadu_ps(ob + 2 * (qm + t));
            __m128 b1 = _mm_loadu_ps(ob + 2 * (qm + t) + 4);
            __m128 br = _mm_shuffle_ps(b0, b1, 0x88);
            __m128 bi = _mm_shuffle_ps(b0, b1, 0xDD);

            __m128 far = _mm_fnmadd_ps(ai, ri, _mm_mul_ps(ar, rr));
            __m128 fai = _mm_fmadd_ps(ai, rr, _mm_mul_ps(ar, ri));
            __m128 fbr = _mm_fnmadd_ps(bi, ri, _mm_mul_ps(br, rr));
            __m128 fbi = _mm_fmadd_ps(bi, rr, _mm_mul_ps(br, ri));

            __m128d fa_lo = _mm_castps_pd(_mm_unpacklo_ps(far, fai));
            __m128d fa_hi = _mm_castps_pd(_mm_unpackhi_ps(far, fai));
            __m128d fb_lo = _mm_castps_pd(_mm_unpacklo_ps(fbr, fbi));
            __m128d fb_hi = _mm_castps_pd(_mm_unpackhi_ps(fbr, fbi));

            float *dp = dst4 + (i + t) * fstride;
            _mm_storeu_ps(dp + 0 * fstride, _mm_castpd_ps(_mm_unpacklo_pd(fa_lo, fb_lo)));
            _mm_storeu_ps(dp + 1 * fstride, _mm_castpd_ps(_mm_unpackhi_pd(fa_lo, fb_lo)));
            _mm_storeu_ps(dp + 2 * fstride, _mm_castpd_ps(_mm_unpacklo_pd(fa_hi, fb_hi)));
            _mm_storeu_ps(dp + 3 * fstride, _mm_castpd_ps(_mm_unpackhi_pd(fa_hi, fb_hi)));
        }
#endif
        for (; t < chunk; t++) {
            int64_t k = k_first + (i + t) * bin_step;
            double cyc = ((double)k + u_fft) * scale;
            cyc -= floor(cyc);
            float rrf = (float)cos(VN_TWO_PI * cyc), rif = (float)sin(VN_TWO_PI * cyc);
            float ar = oa[2 * (qm + t) + 0], ai = oa[2 * (qm + t) + 1];
            float br = ob[2 * (qm + t) + 0], bi = ob[2 * (qm + t) + 1];
            float *dp = dst4 + 4 * (i + t) * bin_step;
            dp[0] = ar * rrf - ai * rif;
            dp[1] = ar * rif + ai * rrf;
            dp[2] = br * rrf - bi * rif;
            dp[3] = br * rif + bi * rrf;
        }
        i += chunk;
    }
}

static vn_status coh_span_fast(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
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
        out->seg_active[s] = is_complex
                                 ? (uint8_t)(len > 0 && (A > 0.0 || B > 0.0))
                                 : (uint8_t)(len > 0 && D > 1.0e-12 * (A * B + 1.0e-300));
    }

    vn_fft_4step f4 = {0};
    vn_status st = vn_fft_4step_init(fft_len, FFTW_FORWARD, &f4);
    if (st != VN_OK) return st;

    vn_fft_r4 r4 = {0};
    if (!f4.enabled && max_len <= fft_len && (!use_pruned || (P <= 16 && row_len >= P))) {
        st = vn_fft_r4_init(fft_len, FFTW_FORWARD, &r4);
        if (st != VN_OK) return st;
    }

    const int use_f4_w1 = (use_pruned && f4.enabled && P <= 16 && max_len <= fft_len);
    const int use_r4_w1 = (use_pruned && r4.enabled && P <= 16 && row_len >= P && max_len <= fft_len);
    const int use_inplace = (!f4.enabled && !r4.enabled && fft_len >= 131072);
    const int share_in_out = (use_inplace || (f4.enabled && !use_f4_w1));

    fftwf_plan plan = NULL;
    if (!f4.enabled && !r4.enabled) {
        st = use_inplace
                 ? vn_fft_plan_get_inplace(fft_len, FFTW_FORWARD, &plan)
                 : vn_fft_plan_get(fft_len, FFTW_FORWARD, &plan);
        if (st != VN_OK) return st;
    }

    int any_demod = 0;
    for (int32_t c = 0; c < n_col; c++) {
        if (out->col_fd[c] != 0.0 || out->col_fdd[c] != 0.0) { any_demod = 1; break; }
    }
    if (!any_demod) {
        for (int32_t s = 0; s < n_seg; s++) {
            if (g->u_fft[s] != 0.0) { any_demod = 1; break; }
        }
    }
    const int need_xa_buf = !(bs->n_det == 1 && bs->n_chan == 2 && !bs->valid);
    const size_t r4_sub_n = r4.enabled ? (size_t)(4 * r4.Q_ld) : 0u;
    const size_t in_n = r4.enabled ? r4_sub_n : (size_t)fft_len;
    const size_t b_in = ((sizeof(fftwf_complex) * in_n + 63u) & ~63u);
    const size_t b_out = share_in_out ? 0u : ((sizeof(fftwf_complex) * (size_t)fft_len + 63u) & ~63u);
    const size_t b_r4sub = r4.enabled ? ((sizeof(fftwf_complex) * r4_sub_n + 63u) & ~63u) : 0u;
    const size_t b_f = ((sizeof(float) * (size_t)max_len + 63u) & ~63u);
    const size_t slab_bytes = 2u * b_in + 2u * b_out + b_r4sub + vn_fft_4step_ws_bytes(&f4) +
                              (need_xa_buf ? 4u * b_f : 0u) + (any_demod ? 4u * b_f : 0u);

    uint64_t total_ffts = 0, total_demod = 0, total_fstat = 0;
    int oom = 0;
    int64_t total_tasks = (int64_t)n_seg * (int64_t)n_col;
    int max_thr = 1;
#ifdef _OPENMP
    max_thr = omp_get_max_threads();
    if (max_thr < 1) max_thr = 1;
#endif
    const int n_thr = (total_tasks < (int64_t)max_thr) ? ((total_tasks > 0) ? (int)total_tasks : 1) : max_thr;

    #pragma omp parallel if(n_thr > 1) num_threads(n_thr) reduction(+:total_ffts, total_demod, total_fstat) reduction(|:oom)
    {
        vn_prec_thread_init();
        vn_spec_scratch sc = {0};
        fftwf_complex *in_a = NULL, *in_b = NULL, *out_a = NULL, *out_b = NULL, *r4_sub_out = NULL;
        vn_fft_4step_ws ws4 = {0};
        float *xa_buf_r = NULL, *xa_buf_i = NULL, *xb_buf_r = NULL, *xb_buf_i = NULL;
        float *ya_buf_r = NULL, *ya_buf_i = NULL, *yb_buf_r = NULL, *yb_buf_i = NULL;
        if (!vn_spec_scratch_begin(&sc, slab_bytes)) {
            oom = 1;
        } else {
            in_a = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * in_n);
            in_b = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * in_n);
            out_a = share_in_out ? in_a : (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)fft_len);
            out_b = share_in_out ? in_b : (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * (size_t)fft_len);
            if (r4.enabled) {
                r4_sub_out = (fftwf_complex *)vn_spec_scratch_alloc(&sc, sizeof(fftwf_complex) * r4_sub_n);
                if (!r4_sub_out) oom = 1;
            }
            if (f4.enabled && !vn_fft_4step_ws_bind(&f4, &sc, &ws4)) oom = 1;
            if (need_xa_buf) {
                xa_buf_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
                xa_buf_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
                xb_buf_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
                xb_buf_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
                if (!xa_buf_r || !xa_buf_i || !xb_buf_r || !xb_buf_i) oom = 1;
            }
            if (any_demod) {
                ya_buf_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
                ya_buf_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
                yb_buf_r = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
                yb_buf_i = (float *)vn_spec_scratch_alloc(&sc, sizeof(float) * (size_t)max_len);
                if (!ya_buf_r || !ya_buf_i || !yb_buf_r || !yb_buf_i) oom = 1;
            }
            if (!in_a || !in_b || !out_a || !out_b) oom = 1;
        }

        int32_t cached_s = -1;
        const float *xa_r = NULL, *xa_i = NULL, *xb_r = NULL, *xb_i = NULL;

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
                if (bs->n_det == 1 && bs->n_chan == 2 && vn_bs_range_valid_state(bs, 0, a, len) == 1) {
                    xa_r = vn_bs_re(bs, 0, 0) + a;
                    xa_i = vn_bs_im(bs, 0, 0) + a;
                    xb_r = vn_bs_re(bs, 0, 1) + a;
                    xb_i = vn_bs_im(bs, 0, 1) + a;
                } else {
                    coh_load_ab_fast(bs, a, len, xa_buf_r, xa_buf_i, xb_buf_r, xb_buf_i,
                                     &xa_r, &xa_i, &xb_r, &xb_i);
                }
                cached_s = s;
            }

            double t_start = (bs->t0_gps + (double)a * bs->dt) - bs->ref_time_gps;
            double fdc = out->col_fd[c];
            double fddc = out->col_fdd[c];
            double u_fft = g->u_fft[s];

            const float *ya_r, *ya_i, *yb_r, *yb_i;
            if (fdc == 0.0 && fddc == 0.0 && u_fft == 0.0) {
                ya_r = xa_r; ya_i = xa_i; yb_r = xb_r; yb_i = xb_i;
            } else {
                coh_demod_split_fp64(xa_r, xa_i, xb_r, xb_i, len, Nf, t_start - out->t_mid[s], bs->dt, fdc, fddc, u_fft,
                                     ya_buf_r, ya_buf_i, yb_buf_r, yb_buf_i);
                ya_r = ya_buf_r; ya_i = ya_buf_i; yb_r = yb_buf_r; yb_i = yb_buf_i;
                total_demod += (uint64_t)len;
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

            if (use_pruned) {
                int64_t r0 = k_start % P;
                if (r0 < 0) r0 += P;
                if (use_f4_w1) {
                    coh_pack_twiddle_1(ya_r, ya_i, len, fft_len, Nf, 0, (float *)in_a);
                    coh_pack_twiddle_1(yb_r, yb_i, len, fft_len, Nf, 0, (float *)in_b);
                } else if (use_r4_w1) {
                    coh_pack_twiddle_1(ya_r, ya_i, len, fft_len, Nf, 0, (float *)out_a);
                    coh_pack_twiddle_1(yb_r, yb_i, len, fft_len, Nf, 0, (float *)out_b);
                    vn_fft_r4_split((const float *)out_a, len, r4.Q, r4.Q_ld, (float *)in_a);
                    vn_fft_r4_split((const float *)out_b, len, r4.Q, r4.Q_ld, (float *)in_b);
                }
                const int f4_nt = (fft_len >= 1048576);
                for (int64_t r = 0; r < P; r++) {
                    int64_t i0 = (r >= r0) ? (r - r0) : (r - r0 + P);
                    if (i0 >= row_len) continue;
                    int64_t n_r = (row_len - 1 - i0) / P + 1;
                    int64_t k_first = k_start + i0;
                    int64_t q_start = (k_first - r) / P;

                    if (use_f4_w1) {
                        vn_fft_4step_exec_oop_w1(&f4, in_a, out_a, &ws4, r, P, q_start, n_r, f4_nt);
                        vn_fft_4step_exec_oop_w1(&f4, in_b, out_b, &ws4, r, P, q_start, n_r, f4_nt);
                    } else if (use_r4_w1) {
                        if (r > 0) {
                            vn_fft_r4_step_exec_sub(&r4, in_a, r4_sub_out, out_a, len, Nf);
                            vn_fft_r4_step_exec_sub(&r4, in_b, r4_sub_out, out_b, len, Nf);
                        } else {
                            vn_fft_r4_exec_sub(&r4, in_a, r4_sub_out, out_a);
                            vn_fft_r4_exec_sub(&r4, in_b, r4_sub_out, out_b);
                        }
                    } else {
                        coh_pack_twiddle_1(ya_r, ya_i, len, fft_len, Nf, r, (float *)in_a);
                        if (f4.enabled) vn_fft_4step_exec(&f4, in_a, &ws4);
                        else fftwf_execute_dft(plan, in_a, out_a);
                        coh_pack_twiddle_1(yb_r, yb_i, len, fft_len, Nf, r, (float *)in_b);
                        if (f4.enabled) vn_fft_4step_exec(&f4, in_b, &ws4);
                        else fftwf_execute_dft(plan, in_b, out_b);
                    }

                    if (is_complex) {
                        coh_extract_complex_strided((const float *)out_a, (const float *)out_b, fft_len,
                                                    q_start, k_first, P, n_r, g->df_out, t_start, u_fft,
                                                    row_base + 4 * i0);
                    } else {
                        coh_extract_2f_strided((const float *)out_a, (const float *)out_b, fft_len,
                                               q_start, n_r, fA, fB, f2C, row_base + i0, P);
                    }
                }
            } else {
                if (r4.enabled) {
                    coh_pack_twiddle_1(ya_r, ya_i, len, Nf, Nf, 0, (float *)out_a);
                    coh_pack_twiddle_1(yb_r, yb_i, len, Nf, Nf, 0, (float *)out_b);
                    vn_fft_r4_split((const float *)out_a, len, r4.Q, r4.Q_ld, (float *)in_a);
                    vn_fft_r4_split((const float *)out_b, len, r4.Q, r4.Q_ld, (float *)in_b);
                    vn_fft_r4_exec_sub(&r4, in_a, r4_sub_out, out_a);
                    vn_fft_r4_exec_sub(&r4, in_b, r4_sub_out, out_b);
                } else {
                    coh_pack_twiddle_1(ya_r, ya_i, len, Nf, Nf, 0, (float *)in_a);
                    if (f4.enabled) vn_fft_4step_exec(&f4, in_a, &ws4);
                    else fftwf_execute_dft(plan, in_a, out_a);
                    coh_pack_twiddle_1(yb_r, yb_i, len, Nf, Nf, 0, (float *)in_b);
                    if (f4.enabled) vn_fft_4step_exec(&f4, in_b, &ws4);
                    else fftwf_execute_dft(plan, in_b, out_b);
                }
                if (is_complex) {
                    coh_extract_complex_strided((const float *)out_a, (const float *)out_b, Nf,
                                                k_start, k_start, 1, row_len, g->df_out, t_start, u_fft,
                                                row_base);
                } else {
                    coh_extract_2f_strided((const float *)out_a, (const float *)out_b, Nf,
                                           k_start, row_len, fA, fB, f2C, row_base, 1);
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

/* Fast EXACT lazy DFT: demodulate chirp ONCE per (seg, col) in fp64, then L1-blocked fused multi-bin
 * linear-phasor accumulation in fp64 (re-anchored every 512 samples). */
static vn_status coh_span_lazy_fast(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                                    const vn_spectra_request *req, int64_t n_req,
                                    vn_segspectra *out, vn_counters *cnt) {
    const int is_complex = (spec->emit == VN_EMIT_COMPLEX);
    const int32_t n_col = g->n_col;
    const double df = g->df_out;

    uint8_t *touched = (uint8_t *)calloc((size_t)g->n_seg, sizeof(uint8_t));
    if (!touched) return VN_ENOMEM;
    for (int64_t r = 0; r < n_req; r++) touched[req[r].seg] = 1;

    int64_t max_len = 1;
    for (int32_t s = 0; s < g->n_seg; s++) {
        if (!touched[s]) continue;
        int64_t a = g->j0[s], b = g->j1[s];
        int64_t len = b - a;
        if (len > max_len) max_len = len;
        double A = 0.0, B = 0.0, C = 0.0;
        vn_segment_abc(bs, a, b, &A, &B, &C);
        out->abc[s * 3 + 0] = A;
        out->abc[s * 3 + 1] = B;
        out->abc[s * 3 + 2] = C;
        double D = A * B - C * C;
        out->seg_active[s] = is_complex
                                 ? (uint8_t)(len > 0 && (A > 0.0 || B > 0.0))
                                 : (uint8_t)(len > 0 && D > 1.0e-12 * (A * B + 1.0e-300));
    }
    free(touched);

    uint64_t total_demod = 0, total_fstat = 0;
    int oom = 0;

    #pragma omp parallel if(!omp_in_parallel()) reduction(+:total_demod, total_fstat) reduction(|:oom)
    {
        vn_prec_thread_init();
        float *xa_buf_r = NULL, *xa_buf_i = NULL, *xb_buf_r = NULL, *xb_buf_i = NULL;
        float *ya_buf_r = NULL, *ya_buf_i = NULL, *yb_buf_r = NULL, *yb_buf_i = NULL;
        int32_t cached_s = -1, cached_sc_s = -1, cached_sc_c = -1;
        const float *xa_r = NULL, *xa_i = NULL, *xb_r = NULL, *xb_i = NULL;
        const float *ya_r = NULL, *ya_i = NULL, *yb_r = NULL, *yb_i = NULL;

        #pragma omp for schedule(dynamic, 1)
        for (int64_t r = 0; r < n_req; r++) {
            if (oom) continue;
            int32_t s = req[r].seg;
            int32_t c = req[r].col;
            if (!out->seg_active[s]) continue;

            int64_t a = g->j0[s], b = g->j1[s];
            int64_t len = b - a;
            if (s != cached_s) {
                if (bs->n_det == 1 && bs->n_chan == 2 && vn_bs_range_valid_state(bs, 0, a, len) == 1) {
                    xa_r = vn_bs_re(bs, 0, 0) + a;
                    xa_i = vn_bs_im(bs, 0, 0) + a;
                    xb_r = vn_bs_re(bs, 0, 1) + a;
                    xb_i = vn_bs_im(bs, 0, 1) + a;
                } else {
                    if (!xa_buf_r) {
                        xa_buf_r = (float *)malloc(sizeof(float) * (size_t)max_len);
                        xa_buf_i = (float *)malloc(sizeof(float) * (size_t)max_len);
                        xb_buf_r = (float *)malloc(sizeof(float) * (size_t)max_len);
                        xb_buf_i = (float *)malloc(sizeof(float) * (size_t)max_len);
                        if (!xa_buf_r || !xa_buf_i || !xb_buf_r || !xb_buf_i) { oom = 1; continue; }
                    }
                    coh_load_ab_fast(bs, a, len, xa_buf_r, xa_buf_i, xb_buf_r, xb_buf_i,
                                     &xa_r, &xa_i, &xb_r, &xb_i);
                }
                cached_s = s;
                cached_sc_s = -1;
            }

            double t_start = (bs->t0_gps + (double)a * bs->dt) - bs->ref_time_gps;
            double fdc = out->col_fd[c];
            double fddc = out->col_fdd[c];
            if (s != cached_sc_s || c != cached_sc_c) {
                if (fdc == 0.0 && fddc == 0.0) {
                    ya_r = xa_r; ya_i = xa_i; yb_r = xb_r; yb_i = xb_i;
                } else {
                    if (!ya_buf_r) {
                        ya_buf_r = (float *)malloc(sizeof(float) * (size_t)max_len);
                        ya_buf_i = (float *)malloc(sizeof(float) * (size_t)max_len);
                        yb_buf_r = (float *)malloc(sizeof(float) * (size_t)max_len);
                        yb_buf_i = (float *)malloc(sizeof(float) * (size_t)max_len);
                        if (!ya_buf_r || !ya_buf_i || !yb_buf_r || !yb_buf_i) { oom = 1; continue; }
                    }
                    coh_demod_split_fp64(xa_r, xa_i, xb_r, xb_i, len, 0, t_start - out->t_mid[s], bs->dt, fdc, fddc, 0.0,
                                         ya_buf_r, ya_buf_i, yb_buf_r, yb_buf_i);
                    ya_r = ya_buf_r; ya_i = ya_buf_i; yb_r = yb_buf_r; yb_i = yb_buf_i;
                }
                cached_sc_s = s;
                cached_sc_c = c;
            }

            double A = out->abc[s * 3 + 0];
            double B = out->abc[s * 3 + 1];
            double C = out->abc[s * 3 + 2];
            double D = A * B - C * C;
            float fA = (!is_complex && D > 0.0) ? (float)(2.0 * A / D) : 0.0f;
            float fB = (!is_complex && D > 0.0) ? (float)(2.0 * B / D) : 0.0f;
            float f2C = (!is_complex && D > 0.0) ? (float)(-4.0 * C / D) : 0.0f;

            enum { BGRP = 4, BLK = 512 };
            int64_t k_lo = req[r].bin_lo, k_hi = req[r].bin_hi;
            for (int64_t kb = k_lo; kb < k_hi; kb += BGRP) {
                int nb = (int)((k_hi - kb < BGRP) ? (k_hi - kb) : BGRP);
                double far[BGRP] = {0}, fai[BGRP] = {0}, fbr[BGRP] = {0}, fbi[BGRP] = {0};
                double nu[BGRP], s1r[BGRP], s1i[BGRP];
#if VN_USE_AVX2
                double s4r[BGRP], s4i[BGRP], l4r[BGRP][4], l4i[BGRP][4];
#endif
                for (int bi = 0; bi < nb; bi++) {
                    nu[bi] = (double)(kb + bi) * df;
                    double d1 = -nu[bi] * bs->dt; d1 -= floor(d1);
                    s1r[bi] = cos(VN_TWO_PI * d1); s1i[bi] = sin(VN_TWO_PI * d1);
#if VN_USE_AVX2
                    double d4 = -4.0 * nu[bi] * bs->dt; d4 -= floor(d4);
                    s4r[bi] = cos(VN_TWO_PI * d4); s4i[bi] = sin(VN_TWO_PI * d4);
                    double cr = 1.0, ci = 0.0;
                    for (int l = 0; l < 4; l++) {
                        l4r[bi][l] = cr; l4i[bi][l] = ci;
                        double tr = cr * s1r[bi] - ci * s1i[bi];
                        ci = cr * s1i[bi] + ci * s1r[bi];
                        cr = tr;
                    }
#endif
                }

                for (int64_t j0 = 0; j0 < len; j0 += BLK) {
                    int64_t j1 = (j0 + BLK < len) ? (j0 + BLK) : len;
                    double tj0 = t_start + (double)j0 * bs->dt;
                    for (int bi = 0; bi < nb; bi++) {
                        double c0 = -nu[bi] * tj0; c0 -= floor(c0);
                        double b0r = cos(VN_TWO_PI * c0), b0i = sin(VN_TWO_PI * c0);
                        int64_t j = j0;
#if VN_USE_AVX2
                        __m256d vfar = _mm256_setzero_pd(), vfai = _mm256_setzero_pd();
                        __m256d vfbr = _mm256_setzero_pd(), vfbi = _mm256_setzero_pd();
                        __m256d vb0r = _mm256_set1_pd(b0r), vb0i = _mm256_set1_pd(b0i);
                        __m256d vlr = _mm256_loadu_pd(l4r[bi]), vli = _mm256_loadu_pd(l4i[bi]);
                        __m256d wr = _mm256_fnmadd_pd(vb0i, vli, _mm256_mul_pd(vb0r, vlr));
                        __m256d wi = _mm256_fmadd_pd(vb0i, vlr, _mm256_mul_pd(vb0r, vli));
                        __m256d vs4r = _mm256_set1_pd(s4r[bi]), vs4i = _mm256_set1_pd(s4i[bi]);
                        for (; j + 4 <= j1; j += 4) {
                            __m256d ar = _mm256_cvtps_pd(_mm_loadu_ps(ya_r + j));
                            __m256d ai = _mm256_cvtps_pd(_mm_loadu_ps(ya_i + j));
                            __m256d br = _mm256_cvtps_pd(_mm_loadu_ps(yb_r + j));
                            __m256d bi_v = _mm256_cvtps_pd(_mm_loadu_ps(yb_i + j));
                            vfar = _mm256_fmadd_pd(ar, wr, _mm256_fnmadd_pd(ai, wi, vfar));
                            vfai = _mm256_fmadd_pd(ar, wi, _mm256_fmadd_pd(ai, wr, vfai));
                            vfbr = _mm256_fmadd_pd(br, wr, _mm256_fnmadd_pd(bi_v, wi, vfbr));
                            vfbi = _mm256_fmadd_pd(br, wi, _mm256_fmadd_pd(bi_v, wr, vfbi));
                            __m256d nwr = _mm256_fnmadd_pd(wi, vs4i, _mm256_mul_pd(wr, vs4r));
                            __m256d nwi = _mm256_fmadd_pd(wi, vs4r, _mm256_mul_pd(wr, vs4i));
                            wr = nwr; wi = nwi;
                        }
                        far[bi] += coh_hsum256_pd(vfar);
                        fai[bi] += coh_hsum256_pd(vfai);
                        fbr[bi] += coh_hsum256_pd(vfbr);
                        fbi[bi] += coh_hsum256_pd(vfbi);
                        if (j < j1) {
                            double ct = -nu[bi] * (t_start + (double)j * bs->dt); ct -= floor(ct);
                            b0r = cos(VN_TWO_PI * ct); b0i = sin(VN_TWO_PI * ct);
                        }
#endif
                        double cr = b0r, ci = b0i;
                        double sr = s1r[bi], si = s1i[bi];
                        for (; j < j1; j++) {
                            double ar = (double)ya_r[j], ai = (double)ya_i[j];
                            double br = (double)yb_r[j], bi_v = (double)yb_i[j];
                            far[bi] += ar * cr - ai * ci;
                            fai[bi] += ar * ci + ai * cr;
                            fbr[bi] += br * cr - bi_v * ci;
                            fbi[bi] += br * ci + bi_v * cr;
                            double tr = cr * sr - ci * si;
                            ci = cr * si + ci * sr;
                            cr = tr;
                        }
                    }
                }

                for (int bi = 0; bi < nb; bi++) {
                    int64_t k = kb + bi;
                    total_demod += (uint64_t)len;
                    int64_t slot = (k - out->k0[s]) + (int64_t)g->pad_bins;
                    if (is_complex) {
                        float *dst4 = out->data + (((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride + (size_t)slot) * 4u;
                        dst4[0] = (float)far[bi];
                        dst4[1] = (float)fai[bi];
                        dst4[2] = (float)fbr[bi];
                        dst4[3] = (float)fbi[bi];
                    } else {
                        float *dst = out->data + ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride;
                        float ar = (float)far[bi], ai = (float)fai[bi], br = (float)fbr[bi], bi_v = (float)fbi[bi];
                        dst[slot] = fB * (ar * ar + ai * ai) + fA * (br * br + bi_v * bi_v) + f2C * (ar * br + ai * bi_v);
                        total_fstat += 1;
                    }
                }
            }
        }
        free(xa_buf_r); free(xa_buf_i); free(xb_buf_r); free(xb_buf_i);
        free(ya_buf_r); free(ya_buf_i); free(yb_buf_r); free(yb_buf_i);
    }

    if (oom) return VN_ENOMEM;
    vn_count(cnt, VN_U_DEMOD_SAMPLE, total_demod);
    vn_count(cnt, VN_U_FSTAT_BIN, total_fstat);
    return VN_OK;
}

vn_status vn_spec_run_coh_span(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                               vn_segspectra *out, vn_counters *cnt) {
#ifndef VN_HAVE_FFTW
    (void)spec; (void)bs; (void)g; (void)out; (void)cnt;
    return VN_EBACKEND;
#else
    if (spec->impl == 1) {
        return coh_span_ref(spec, bs, g, out, cnt);
    }
    if (spec->impl == 0) {
        const char *env = getenv("VERNIER_SPECTRA_COHSPAN_IMPL");
        if (env && strcmp(env, "ref") == 0) {
            return coh_span_ref(spec, bs, g, out, cnt);
        }
        return coh_span_fast(spec, bs, g, out, cnt);
    }
    return VN_EINVAL;
#endif
}

vn_status vn_spec_run_coh_span_lazy(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                                    const vn_spectra_request *req, int64_t n_req,
                                    vn_segspectra *out, vn_counters *cnt) {
    if (spec->impl == 1) {
        return coh_span_lazy_ref(spec, bs, g, req, n_req, out, cnt);
    }
    if (spec->impl == 0) {
        const char *env = getenv("VERNIER_SPECTRA_COHSPAN_IMPL");
        if (env && strcmp(env, "ref") == 0) {
            return coh_span_lazy_ref(spec, bs, g, req, n_req, out, cnt);
        }
        return coh_span_lazy_fast(spec, bs, g, req, n_req, out, cnt);
    }
    return VN_EINVAL;
}
