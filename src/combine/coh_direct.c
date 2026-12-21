/* SPDX-License-Identifier: GPL-3.0-or-later */
/* COH_DIRECT combiner: coherent span FFT / zoom FFT / direct coherent DFT (span_fft, zoom, dft, auto). */
#include "combine_internal.h"

static inline double coh_assemble_2f(double far, double fai, double fbr, double fbi, double A, double B, double C) {
    double D = A * B - C * C;
    if (D <= 1.0e-12 * (A * B + 1.0e-300)) return 0.0;
    return 2.0 * (B * (far * far + fai * fai) + A * (fbr * fbr + fbi * fbi) - 2.0 * C * (far * fbr + fai * fbi)) / D;
}

static inline void coh_load_fab(const vn_segspectra *sp, size_t det_stride, size_t seg_stride, size_t col_stride,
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

static inline int emit_coh_surv(vn_surv_vec *sv, const vn_bank_tile *bank, int32_t c0, int32_t c1, int32_t c2,
                                int32_t c3, float val) {
    vn_surv_rec r;
    r.c[0] = c0;
    r.c[1] = c1;
    r.c[2] = c2;
    r.c[3] = c3;
    vn_bank_eval_lam(bank, c0, c1, c2, r.lam);
    r.stat = val;
    r.aux = 0;
    return vn_surv_vec_push(sv, &r);
}

#if VN_COMB_AVX2
/* Full IEEE-754 fp64 4-wide AVX2 octant sin/cos of (2*pi*cyc) (< 1 ULP max error across all cycles). */
static inline void coh_avx2_sincos_cycles_pd(__m256d cyc, __m256d *sin_out, __m256d *cos_out) {
    /* Reduce cyc to [-0.5, 0.5] then quarter-turn q in {-2,-1,0,1,2} and r in [-0.125, 0.125]. */
    __m256d c = _mm256_sub_pd(cyc, _mm256_floor_pd(_mm256_add_pd(cyc, _mm256_set1_pd(0.5))));
    __m256d q = _mm256_round_pd(_mm256_mul_pd(c, _mm256_set1_pd(4.0)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m256d r = _mm256_fnmadd_pd(q, _mm256_set1_pd(0.25), c);
    __m256d x = _mm256_mul_pd(r, _mm256_set1_pd(2.0 * M_PI));
    __m256d x2 = _mm256_mul_pd(x, x);

    /* Degree-15 sin(x) and degree-16 cos(x) Taylor on [-pi/4, pi/4]: max error < 5e-17 (< 0.5 ULP). */
    __m256d ps = _mm256_set1_pd(-1.0 / 1307674368000.0);
    ps = _mm256_fmadd_pd(ps, x2, _mm256_set1_pd(1.0 / 6227020800.0));
    ps = _mm256_fmadd_pd(ps, x2, _mm256_set1_pd(-1.0 / 39916800.0));
    ps = _mm256_fmadd_pd(ps, x2, _mm256_set1_pd(1.0 / 362880.0));
    ps = _mm256_fmadd_pd(ps, x2, _mm256_set1_pd(-1.0 / 5040.0));
    ps = _mm256_fmadd_pd(ps, x2, _mm256_set1_pd(1.0 / 120.0));
    ps = _mm256_fmadd_pd(ps, x2, _mm256_set1_pd(-1.0 / 6.0));
    ps = _mm256_fmadd_pd(ps, x2, _mm256_set1_pd(1.0));
    __m256d sv = _mm256_mul_pd(x, ps);

    __m256d pc = _mm256_set1_pd(1.0 / 20922789888000.0);
    pc = _mm256_fmadd_pd(pc, x2, _mm256_set1_pd(-1.0 / 87178291200.0));
    pc = _mm256_fmadd_pd(pc, x2, _mm256_set1_pd(1.0 / 479001600.0));
    pc = _mm256_fmadd_pd(pc, x2, _mm256_set1_pd(-1.0 / 3628800.0));
    pc = _mm256_fmadd_pd(pc, x2, _mm256_set1_pd(1.0 / 40320.0));
    pc = _mm256_fmadd_pd(pc, x2, _mm256_set1_pd(-1.0 / 720.0));
    pc = _mm256_fmadd_pd(pc, x2, _mm256_set1_pd(1.0 / 24.0));
    pc = _mm256_fmadd_pd(pc, x2, _mm256_set1_pd(-0.5));
    __m256d cv = _mm256_fmadd_pd(pc, x2, _mm256_set1_pd(1.0));

    __m128i qi32 = _mm256_cvtpd_epi32(q);
    __m256i qi = _mm256_cvtepi32_epi64(qi32);
    __m256i one = _mm256_set1_epi64x(1);
    __m256i two = _mm256_set1_epi64x(2);
    __m256i zero = _mm256_setzero_si256();
    __m256d swap_m = _mm256_castsi256_pd(_mm256_cmpgt_epi64(_mm256_and_si256(qi, one), zero));
    __m256d s_neg = _mm256_castsi256_pd(_mm256_slli_epi64(_mm256_and_si256(qi, two), 62));
    __m256d c_neg = _mm256_castsi256_pd(_mm256_slli_epi64(_mm256_and_si256(_mm256_add_epi64(qi, one), two), 62));

    __m256d sr = _mm256_blendv_pd(sv, cv, swap_m);
    __m256d cr = _mm256_blendv_pd(cv, sv, swap_m);
    *sin_out = _mm256_xor_pd(sr, s_neg);
    *cos_out = _mm256_xor_pd(cr, c_neg);
}
#endif

/* Direct fp64 coherent DFT across G fine segments per block (exact reference coherent combination).
 * impl=0 uses 4-wide AVX2 full-fp64 octant sincos (< 1 ULP, < 1e-13 rel err); impl=1/scalar keeps libm cos/sin. */
static vn_status coh_direct_dft_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl,
                                     float *stat, vn_counters *cnt) {
    const int32_t N = spec->N;
    const int32_t G = (spec->G > 0) ? spec->G : (sp->n_seg / N);
    if (G < 1 || (int64_t)N * (int64_t)G > (int64_t)sp->n_seg) return VN_EINVAL;
    const int32_t s_start = (sp->n_seg - N * G) / 2;
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t col_stride = (size_t)sp->stride * 4u;
    const size_t seg_stride = (size_t)sp->n_col * col_stride;
    /* Baseband frequency bin convention: tpl->lam[0..2] are offsets (f - f_het, fd - fd_c, fdd - fdd_c) at refTime
     * (f_het == tile->f_c on standard runs), and sp->k0[s] is the signed baseband bin index relative to f_het, so
     * bin b = floor((nu * P * T_seg - subbin_u[s]) + 0.5) - k0[s] + pad_bins indexes sp->data consistently for both
     * eager and lazy (zoom / coh_span) spectra providers. */
    const size_t det_stride = (size_t)sp->n_seg * seg_stride;
    const double inv_df = (double)sp->P * sp->T_seg;
    const double m2 = sp->T_seg * sp->T_seg / 12.0;

    vn_col_lookup col_lk;
    vn_col_lookup_init(&col_lk, sp);

    int32_t M_act = 0;
    for (int32_t s = s_start; s < s_start + N * G; s++) {
        if (!sp->seg_active || sp->seg_active[s]) M_act++;
    }

#if VN_COMB_AVX2
    if (vn_comb_use_avx2(spec->backend) && spec->impl != 1 && tpl->n >= 4) {
        const int64_t n4 = (tpl->n / 4) * 4;
        const __m256d vm2h = _mm256_set1_pd(0.5 * m2);
        const __m256d vneg = _mm256_set1_pd(-0.0);
        const __m256d vinv_df = _mm256_set1_pd(inv_df);
        const __m256d vpad = _mm256_set1_pd((double)sp->pad_bins);
        const __m256d vzero_d = _mm256_setzero_pd();
        const __m256d vrow_d = _mm256_set1_pd((double)row_len);
        const __m256d vcfd0 = _mm256_set1_pd(sp->col_fd ? sp->col_fd[0] : 0.0);
        const int fast_1c1d = (sp->n_col == 1 && sp->n_det_out == 1);
        #pragma omp parallel
        {
            vn_prec_thread_init();
            #pragma omp for schedule(dynamic, 16)
            for (int64_t i0 = 0; i0 < n4; i0 += 4) {
                __m256d vf = _mm256_loadu_pd(tpl->lam[0] + i0);
                __m256d vfd = _mm256_loadu_pd(tpl->lam[1] + i0);
                __m256d vfdd = _mm256_loadu_pd(tpl->lam[2] + i0);
                double f4[4], fd4[4], fdd4[4];
                if (!fast_1c1d) {
                    _mm256_storeu_pd(f4, vf); _mm256_storeu_pd(fd4, vfd); _mm256_storeu_pd(fdd4, vfdd);
                }
                double S4[4] = {0.0, 0.0, 0.0, 0.0};
                for (int32_t g = 0; g < N; g++) {
                    int32_t s0 = s_start + g * G;
                    __m256d far = _mm256_setzero_pd(), fai = _mm256_setzero_pd();
                    __m256d fbr = _mm256_setzero_pd(), fbi = _mm256_setzero_pd();
                    double A4[4] = {0, 0, 0, 0}, B4[4] = {0, 0, 0, 0}, C4[4] = {0, 0, 0, 0};
                    for (int32_t j = 0; j < G; j++) {
                        int32_t s = s0 + j;
                        if (sp->seg_active && !sp->seg_active[s]) continue;
                        double t = sp->t_mid[s];
                        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                        int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                        double As = sp->abc[(size_t)s * 3u + 0u];
                        double Bs = sp->abc[(size_t)s * 3u + 1u];
                        double Cs = sp->abc[(size_t)s * 3u + 2u];
                        __m256d vt = _mm256_set1_pd(t);
                        __m256d vct2 = _mm256_set1_pd(0.5 * t * t);
                        __m256d vct3 = _mm256_set1_pd(t * t * t / 6.0);
                        __m256d zar, zai, zbr, zbi, vcfd;
                        if (fast_1c1d) {
                            __m256d vnu = _mm256_fmadd_pd(vct2, vfdd, _mm256_fmadd_pd(vt, vfd, vf));
                            __m256d vb = _mm256_add_pd(_mm256_sub_pd(_mm256_floor_pd(_mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(vnu, vinv_df), _mm256_set1_pd(u_s)), _mm256_set1_pd(0.5))),
                                                                     _mm256_set1_pd((double)k0s)), vpad);
                            __m256d vin = _mm256_and_pd(_mm256_cmp_pd(vb, vzero_d, _CMP_GE_OQ), _mm256_cmp_pd(vb, vrow_d, _CMP_LT_OQ));
                            int mk = _mm256_movemask_pd(vin);
                            if (!mk) continue;
                            int32_t b4[4];
                            _mm_storeu_si128((__m128i *)b4, _mm256_cvttpd_epi32(_mm256_and_pd(vb, vin)));
                            const float *seg_p = sp->data + (size_t)s * seg_stride;
                            __m128 m0, m1, m2v, m3;
                            if (mk == 0xF) {
                                m0 = _mm_loadu_ps(seg_p + (size_t)b4[0] * 4u);
                                m1 = _mm_loadu_ps(seg_p + (size_t)b4[1] * 4u);
                                m2v = _mm_loadu_ps(seg_p + (size_t)b4[2] * 4u);
                                m3 = _mm_loadu_ps(seg_p + (size_t)b4[3] * 4u);
                                for (int l = 0; l < 4; l++) { A4[l] += As; B4[l] += Bs; C4[l] += Cs; }
                            } else {
                                m0 = (mk & 1) ? _mm_loadu_ps(seg_p + (size_t)b4[0] * 4u) : _mm_setzero_ps();
                                m1 = (mk & 2) ? _mm_loadu_ps(seg_p + (size_t)b4[1] * 4u) : _mm_setzero_ps();
                                m2v = (mk & 4) ? _mm_loadu_ps(seg_p + (size_t)b4[2] * 4u) : _mm_setzero_ps();
                                m3 = (mk & 8) ? _mm_loadu_ps(seg_p + (size_t)b4[3] * 4u) : _mm_setzero_ps();
                                for (int l = 0; l < 4; l++) {
                                    if ((mk >> l) & 1) { A4[l] += As; B4[l] += Bs; C4[l] += Cs; }
                                }
                            }
                            _MM_TRANSPOSE4_PS(m0, m1, m2v, m3);
                            zar = _mm256_cvtps_pd(m0);
                            zai = _mm256_cvtps_pd(m1);
                            zbr = _mm256_cvtps_pd(m2v);
                            zbi = _mm256_cvtps_pd(m3);
                            vcfd = vcfd0;
                        } else {
                            double zar4[4], zai4[4], zbr4[4], zbi4[4], cfd4[4];
                            int any_in = 0;
                            for (int l = 0; l < 4; l++) {
                                double fds = fd4[l] + fdd4[l] * t;
                                int32_t ci = vn_col_lookup_find(&col_lk, fds, fdd4[l]);
                                double nu = f4[l] + fd4[l] * t + 0.5 * fdd4[l] * t * t;
                                int64_t b = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                                cfd4[l] = sp->col_fd ? sp->col_fd[ci] : 0.0;
                                if (b >= 0 && b < row_len) {
                                    coh_load_fab(sp, det_stride, seg_stride, col_stride, s, ci, b,
                                                 &zar4[l], &zai4[l], &zbr4[l], &zbi4[l]);
                                    A4[l] += As; B4[l] += Bs; C4[l] += Cs;
                                    any_in = 1;
                                } else {
                                    zar4[l] = zai4[l] = zbr4[l] = zbi4[l] = 0.0;
                                }
                            }
                            if (!any_in) continue;
                            zar = _mm256_loadu_pd(zar4); zai = _mm256_loadu_pd(zai4);
                            zbr = _mm256_loadu_pd(zbr4); zbi = _mm256_loadu_pd(zbi4);
                            vcfd = _mm256_loadu_pd(cfd4);
                        }
                        __m256d vfds = _mm256_fmadd_pd(vfdd, vt, vfd);
                        __m256d vcyc = _mm256_fmadd_pd(vm2h, _mm256_sub_pd(vfds, vcfd),
                                       _mm256_fmadd_pd(vct3, vfdd, _mm256_fmadd_pd(vct2, vfd, _mm256_mul_pd(vt, vf))));
                        __m256d sr, cr;
                        coh_avx2_sincos_cycles_pd(_mm256_xor_pd(vcyc, vneg), &sr, &cr);
                        far = _mm256_fmadd_pd(zar, cr, _mm256_fnmadd_pd(zai, sr, far));
                        fai = _mm256_fmadd_pd(zar, sr, _mm256_fmadd_pd(zai, cr, fai));
                        fbr = _mm256_fmadd_pd(zbr, cr, _mm256_fnmadd_pd(zbi, sr, fbr));
                        fbi = _mm256_fmadd_pd(zbr, sr, _mm256_fmadd_pd(zbi, cr, fbi));
                    }
                    double ar[4], ai[4], br[4], bi[4];
                    _mm256_storeu_pd(ar, far); _mm256_storeu_pd(ai, fai);
                    _mm256_storeu_pd(br, fbr); _mm256_storeu_pd(bi, fbi);
                    for (int l = 0; l < 4; l++) S4[l] += coh_assemble_2f(ar[l], ai[l], br[l], bi[l], A4[l], B4[l], C4[l]);
                }
                for (int l = 0; l < 4; l++) stat[i0 + l] = (float)S4[l];
            }
        }
        for (int64_t i = n4; i < tpl->n; i++) {
            double f = tpl->lam[0][i], fd = tpl->lam[1][i], fdd = tpl->lam[2][i];
            double S = 0.0;
            for (int32_t g = 0; g < N; g++) {
                int32_t s0 = s_start + g * G;
                double far = 0.0, fai = 0.0, fbr = 0.0, fbi = 0.0, A = 0.0, B = 0.0, C = 0.0;
                for (int32_t j = 0; j < G; j++) {
                    int32_t s = s0 + j;
                    if (sp->seg_active && !sp->seg_active[s]) continue;
                    double t = sp->t_mid[s], fds = fd + fdd * t;
                    int32_t ci = vn_col_lookup_find(&col_lk, fds, fdd);
                    double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                    int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                    int64_t b = (int64_t)floor((f + fd * t + 0.5 * fdd * t * t) * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                    if (b < 0 || b >= row_len) continue;
                    double col_fd = sp->col_fd ? sp->col_fd[ci] : 0.0;
                    double cyc = f * t + 0.5 * fd * t * t + (fdd / 6.0) * t * t * t + 0.5 * (fds - col_fd) * m2;
                    cyc -= floor(cyc + 0.5);
                    double ang = -2.0 * M_PI * cyc;
                    double cr = cos(ang), sr = sin(ang), zar, zai, zbr, zbi;
                    coh_load_fab(sp, det_stride, seg_stride, col_stride, s, ci, b, &zar, &zai, &zbr, &zbi);
                    far += zar * cr - zai * sr; fai += zar * sr + zai * cr;
                    fbr += zbr * cr - zbi * sr; fbi += zbr * sr + zbi * cr;
                    A += sp->abc[(size_t)s * 3u + 0u]; B += sp->abc[(size_t)s * 3u + 1u]; C += sp->abc[(size_t)s * 3u + 2u];
                }
                S += coh_assemble_2f(far, fai, fbr, fbi, A, B, C);
            }
            stat[i] = (float)S;
        }
        vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
        vn_count(cnt, VN_U_CHILD_TERM, (uint64_t)tpl->n * (uint64_t)M_act);
        return VN_OK;
    }
#endif

    #pragma omp parallel
    {
        vn_prec_thread_init();
        #pragma omp for schedule(dynamic, 32)
        for (int64_t i = 0; i < tpl->n; i++) {
            double f = tpl->lam[0][i], fd = tpl->lam[1][i], fdd = tpl->lam[2][i];
            double S = 0.0;
            for (int32_t g = 0; g < N; g++) {
                int32_t s0 = s_start + g * G;
                double far = 0.0, fai = 0.0, fbr = 0.0, fbi = 0.0;
                double A = 0.0, B = 0.0, C = 0.0;
                for (int32_t j = 0; j < G; j++) {
                    int32_t s = s0 + j;
                    if (sp->seg_active && !sp->seg_active[s]) continue;
                    double t = sp->t_mid[s];
                    double fds = fd + fdd * t;
                    int32_t ci = vn_col_lookup_find(&col_lk, fds, fdd);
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
                    coh_load_fab(sp, det_stride, seg_stride, col_stride, s, ci, b, &zar, &zai, &zbr, &zbi);
                    far += zar * cr - zai * sr;
                    fai += zar * sr + zai * cr;
                    fbr += zbr * cr - zbi * sr;
                    fbi += zbr * sr + zbi * cr;
                    A += sp->abc[(size_t)s * 3u + 0u];
                    B += sp->abc[(size_t)s * 3u + 1u];
                    C += sp->abc[(size_t)s * 3u + 2u];
                }
                S += coh_assemble_2f(far, fai, fbr, fbi, A, B, C);
            }
            stat[i] = (float)S;
        }
    }

    vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
    vn_count(cnt, VN_U_CHILD_TERM, (uint64_t)tpl->n * (uint64_t)M_act);
    return VN_OK;
}

vn_status vn_coh_direct_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl,
                             float *stat, vn_counters *cnt) {
    if (!sp || !sp->data || !sp->t_mid) return VN_EINVAL;
    vn_status vs = vn_comb_validate_spectra(sp, sp->emit, spec->N);
    if (vs != VN_OK) return vs;
    if (tpl->n == 0) return VN_OK;

    if (sp->emit == VN_EMIT_COMPLEX && (spec->variant == VN_VAR_SPAN_DFT || spec->G > 1)) {
        return coh_direct_dft_list(spec, sp, tpl, stat, cnt);
    }

    const int32_t N = spec->N;
    const int32_t s_start = (sp->n_seg - N) / 2;
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const double inv_df = (double)sp->P * sp->T_seg;

    vn_col_lookup col_lk;
    vn_col_lookup_init(&col_lk, sp);

    if (sp->emit == VN_EMIT_POWER) {
        const size_t seg_stride = (size_t)sp->n_col * (size_t)sp->stride;
#if VN_COMB_AVX2
        if (vn_comb_use_avx2(spec->backend) && spec->impl != 1 && tpl->n >= 8) {
            const int64_t blk = 2048;
            const int64_t n_blk = (tpl->n + blk - 1) / blk;
            const __m256d vinv_df = _mm256_set1_pd(inv_df);
            const __m256d vpad = _mm256_set1_pd((double)sp->pad_bins);
            const __m256d vzero_d = _mm256_setzero_pd();
            const __m256d vrow_d = _mm256_set1_pd((double)row_len);
            #pragma omp parallel
            {
                vn_prec_thread_init();
                _Alignas(64) float acc[2048];
                #pragma omp for schedule(dynamic, 1)
                for (int64_t bi = 0; bi < n_blk; bi++) {
                    int64_t i0 = bi * blk;
                    int64_t len = tpl->n - i0;
                    if (len > blk) len = blk;
                    memset(acc, 0, (size_t)len * sizeof(float));
                    for (int32_t g = 0; g < N; g++) {
                        int32_t s = s_start + g;
                        if (sp->seg_active && !sp->seg_active[s]) continue;
                        double t = sp->t_mid[s];
                        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                        int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                        const float *seg_p = sp->data + (size_t)s * seg_stride;
                        __m256d vt = _mm256_set1_pd(t);
                        __m256d vct2 = _mm256_set1_pd(0.5 * t * t);
                        __m256d vu = _mm256_set1_pd(u_s);
                        __m256d vhalf = _mm256_set1_pd(0.5);
                        __m256d vk0 = _mm256_set1_pd((double)k0s);
                        int64_t i = 0;
                        for (; i + 8 <= len; i += 8) {
                            int64_t idx = i0 + i;
                            __m256d nu0 = _mm256_fmadd_pd(vct2, _mm256_loadu_pd(tpl->lam[2] + idx + 0),
                                          _mm256_fmadd_pd(vt, _mm256_loadu_pd(tpl->lam[1] + idx + 0),
                                                          _mm256_loadu_pd(tpl->lam[0] + idx + 0)));
                            __m256d nu1 = _mm256_fmadd_pd(vct2, _mm256_loadu_pd(tpl->lam[2] + idx + 4),
                                          _mm256_fmadd_pd(vt, _mm256_loadu_pd(tpl->lam[1] + idx + 4),
                                                          _mm256_loadu_pd(tpl->lam[0] + idx + 4)));
                            __m256d xb0 = _mm256_add_pd(_mm256_sub_pd(_mm256_floor_pd(_mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(nu0, vinv_df), vu), vhalf)), vk0), vpad);
                            __m256d xb1 = _mm256_add_pd(_mm256_sub_pd(_mm256_floor_pd(_mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(nu1, vinv_df), vu), vhalf)), vk0), vpad);
                            __m256d in0 = _mm256_and_pd(_mm256_cmp_pd(xb0, vzero_d, _CMP_GE_OQ), _mm256_cmp_pd(xb0, vrow_d, _CMP_LT_OQ));
                            __m256d in1 = _mm256_and_pd(_mm256_cmp_pd(xb1, vzero_d, _CMP_GE_OQ), _mm256_cmp_pd(xb1, vrow_d, _CMP_LT_OQ));
                            int mk = _mm256_movemask_pd(in0) | (_mm256_movemask_pd(in1) << 4);
                            if (!mk) continue;
                            int32_t b8[8];
                            _mm_storeu_si128((__m128i *)(b8 + 0), _mm256_cvttpd_epi32(_mm256_and_pd(xb0, in0)));
                            _mm_storeu_si128((__m128i *)(b8 + 4), _mm256_cvttpd_epi32(_mm256_and_pd(xb1, in1)));
                            if (sp->n_col == 1 && mk == 0xFF) {
                                __m256 v = _mm256_set_ps(seg_p[b8[7]], seg_p[b8[6]], seg_p[b8[5]], seg_p[b8[4]],
                                                         seg_p[b8[3]], seg_p[b8[2]], seg_p[b8[1]], seg_p[b8[0]]);
                                _mm256_store_ps(acc + i, _mm256_add_ps(_mm256_load_ps(acc + i), v));
                            } else {
                                for (int l = 0; l < 8; l++) {
                                    if ((mk >> l) & 1) {
                                        int32_t ci = (sp->n_col > 1) ? vn_col_lookup_find(&col_lk,
                                            tpl->lam[1][idx + l] + tpl->lam[2][idx + l] * t, tpl->lam[2][idx + l]) : 0;
                                        acc[i + l] += seg_p[(size_t)ci * (size_t)sp->stride + (size_t)b8[l]];
                                    }
                                }
                            }
                        }
                        for (; i < len; i++) {
                            int64_t idx = i0 + i;
                            double f = tpl->lam[0][idx], fd = tpl->lam[1][idx], fdd = tpl->lam[2][idx];
                            int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                            int64_t b = (int64_t)floor((f + fd * t + 0.5 * fdd * t * t) * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                            if (b >= 0 && b < row_len) acc[i] += seg_p[(size_t)ci * (size_t)sp->stride + (size_t)b];
                        }
                    }
                    memcpy(stat + i0, acc, (size_t)len * sizeof(float));
                }
            }
            vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
            if (spec->variant == VN_VAR_SPAN_DFT) vn_count(cnt, VN_U_CHILD_TERM, (uint64_t)tpl->n * (uint64_t)N);
            return VN_OK;
        }
#endif
        #pragma omp parallel
        {
            vn_prec_thread_init();
            #pragma omp for schedule(static)
            for (int64_t i = 0; i < tpl->n; i++) {
                double f = tpl->lam[0][i], fd = tpl->lam[1][i], fdd = tpl->lam[2][i];
                float sum = 0.0f;
                for (int32_t g = 0; g < N; g++) {
                    int32_t s = s_start + g;
                    if (sp->seg_active && !sp->seg_active[s]) continue;
                    double t = sp->t_mid[s];
                    int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                    double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                    int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                    double nu = f + fd * t + 0.5 * fdd * t * t;
                    int64_t b = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                    if (b >= 0 && b < row_len) {
                        sum += sp->data[(size_t)s * seg_stride + (size_t)ci * (size_t)sp->stride + (size_t)b];
                    }
                }
                stat[i] = sum;
            }
        }
        vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
        if (spec->variant == VN_VAR_SPAN_DFT) vn_count(cnt, VN_U_CHILD_TERM, (uint64_t)tpl->n * (uint64_t)N);
        return VN_OK;
    }

    /* VN_EMIT_COMPLEX with G <= 1 (span_fft / zoom): direct 2F assembly per segment/template. */
    const size_t col_stride = (size_t)sp->stride * 4u;
    const size_t seg_stride = (size_t)sp->n_col * col_stride;
    /* Baseband frequency bin convention: tpl->lam[0..2] are offsets (f - f_het, fd - fd_c, fdd - fdd_c) at refTime
     * (f_het == tile->f_c on standard runs), and sp->k0[s] is the signed baseband bin index relative to f_het, so
     * bin b = floor((nu * P * T_seg - subbin_u[s]) + 0.5) - k0[s] + pad_bins indexes sp->data consistently for both
     * eager and lazy (zoom / coh_span) spectra providers. */
    const size_t det_stride = (size_t)sp->n_seg * seg_stride;

    double *cB_s = (double *)malloc((size_t)N * 3u * sizeof(double));
    uint8_t *valid_s = (uint8_t *)malloc((size_t)N);
    if (!cB_s || !valid_s) {
        free(cB_s);
        free(valid_s);
        return VN_ENOMEM;
    }
    double *cA_s = cB_s + N;
    double *cC_s = cA_s + N;
    for (int32_t g = 0; g < N; g++) {
        int32_t s = s_start + g;
        if (sp->seg_active && !sp->seg_active[s]) {
            valid_s[g] = 0;
            continue;
        }
        double A = sp->abc[(size_t)s * 3u + 0u];
        double B = sp->abc[(size_t)s * 3u + 1u];
        double C = sp->abc[(size_t)s * 3u + 2u];
        double D = A * B - C * C;
        if (D <= 1.0e-12 * (A * B + 1.0e-300)) {
            valid_s[g] = 0;
        } else {
            double invD2 = 2.0 / D;
            valid_s[g] = 1;
            cB_s[g] = B * invD2;
            cA_s[g] = A * invD2;
            cC_s[g] = -2.0 * C * invD2;
        }
    }

#if VN_COMB_AVX2
    if (vn_comb_use_avx2(spec->backend) && spec->impl != 1 && tpl->n >= 8) {
        static const float zero4[4] = {0.0f, 0.0f, 0.0f, 0.0f};
        const int32_t n_det = sp->n_det_out;
        const int64_t blk = 2048;
        const int64_t n_blk = (tpl->n + blk - 1) / blk;
        const __m256d vinv_df = _mm256_set1_pd(inv_df);
        const __m256d vpad = _mm256_set1_pd((double)sp->pad_bins);
        const __m256d vzero_d = _mm256_setzero_pd();
        const __m256d vrow_d = _mm256_set1_pd((double)row_len);
        #pragma omp parallel
        {
            vn_prec_thread_init();
            _Alignas(64) float acc[2048];
            #pragma omp for schedule(dynamic, 1)
            for (int64_t bi = 0; bi < n_blk; bi++) {
                int64_t i0 = bi * blk;
                int64_t len = tpl->n - i0;
                if (len > blk) len = blk;
                if (N == 1) {
                    if (!valid_s[0]) {
                        memset(stat + i0, 0, (size_t)len * sizeof(float));
                        continue;
                    }
                    int32_t s = s_start;
                    double t = sp->t_mid[s];
                    int t_zero = (t == 0.0);
                    double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                    int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                    const float *seg_p = sp->data + (size_t)s * seg_stride;
                    __m256d vt = _mm256_set1_pd(t);
                    __m256d vct2 = _mm256_set1_pd(0.5 * t * t);
                    __m256d vu = _mm256_set1_pd(u_s);
                    __m256d vhalf = _mm256_set1_pd(0.5);
                    __m256d vk0 = _mm256_set1_pd((double)k0s);
                    __m256 vB = _mm256_set1_ps((float)cB_s[0]);
                    __m256 vA = _mm256_set1_ps((float)cA_s[0]);
                    __m256 vC = _mm256_set1_ps((float)cC_s[0]);
                    int64_t i = 0;
                    for (; i + 8 <= len; i += 8) {
                        int64_t idx = i0 + i;
                        __m256d nu0 = _mm256_loadu_pd(tpl->lam[0] + idx + 0);
                        __m256d nu1 = _mm256_loadu_pd(tpl->lam[0] + idx + 4);
                        if (!t_zero) {
                            nu0 = _mm256_fmadd_pd(vct2, _mm256_loadu_pd(tpl->lam[2] + idx + 0),
                                  _mm256_fmadd_pd(vt, _mm256_loadu_pd(tpl->lam[1] + idx + 0), nu0));
                            nu1 = _mm256_fmadd_pd(vct2, _mm256_loadu_pd(tpl->lam[2] + idx + 4),
                                  _mm256_fmadd_pd(vt, _mm256_loadu_pd(tpl->lam[1] + idx + 4), nu1));
                        }
                        __m256d xb0 = _mm256_add_pd(_mm256_sub_pd(_mm256_floor_pd(_mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(nu0, vinv_df), vu), vhalf)), vk0), vpad);
                        __m256d xb1 = _mm256_add_pd(_mm256_sub_pd(_mm256_floor_pd(_mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(nu1, vinv_df), vu), vhalf)), vk0), vpad);
                        __m256d in0 = _mm256_and_pd(_mm256_cmp_pd(xb0, vzero_d, _CMP_GE_OQ), _mm256_cmp_pd(xb0, vrow_d, _CMP_LT_OQ));
                        __m256d in1 = _mm256_and_pd(_mm256_cmp_pd(xb1, vzero_d, _CMP_GE_OQ), _mm256_cmp_pd(xb1, vrow_d, _CMP_LT_OQ));
                        int mk = _mm256_movemask_pd(in0) | (_mm256_movemask_pd(in1) << 4);
                        if (!mk) {
                            _mm256_storeu_ps(stat + idx, _mm256_setzero_ps());
                            continue;
                        }
                        int32_t b8[8];
                        _mm_storeu_si128((__m128i *)(b8 + 0), _mm256_cvttpd_epi32(_mm256_and_pd(xb0, in0)));
                        _mm_storeu_si128((__m128i *)(b8 + 4), _mm256_cvttpd_epi32(_mm256_and_pd(xb1, in1)));
                        __m256 a0, a1, a2, a3;
                        if (n_det == 1 && sp->n_col == 1 && mk == 0xFF) {
                            a0 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(seg_p + (size_t)b8[0] * 4u)),
                                                      _mm_loadu_ps(seg_p + (size_t)b8[4] * 4u), 1);
                            a1 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(seg_p + (size_t)b8[1] * 4u)),
                                                      _mm_loadu_ps(seg_p + (size_t)b8[5] * 4u), 1);
                            a2 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(seg_p + (size_t)b8[2] * 4u)),
                                                      _mm_loadu_ps(seg_p + (size_t)b8[6] * 4u), 1);
                            a3 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(seg_p + (size_t)b8[3] * 4u)),
                                                      _mm_loadu_ps(seg_p + (size_t)b8[7] * 4u), 1);
                        } else {
                            const float *ptrs[8];
                            for (int l = 0; l < 8; l++) {
                                if ((mk >> l) & 1) {
                                    int32_t ci = (sp->n_col > 1) ? vn_col_lookup_find(&col_lk,
                                        tpl->lam[1][idx + l] + tpl->lam[2][idx + l] * t, tpl->lam[2][idx + l]) : 0;
                                    ptrs[l] = seg_p + (size_t)ci * col_stride + (size_t)b8[l] * 4u;
                                } else {
                                    ptrs[l] = zero4;
                                }
                            }
                            a0 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[0])), _mm_loadu_ps(ptrs[4]), 1);
                            a1 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[1])), _mm_loadu_ps(ptrs[5]), 1);
                            a2 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[2])), _mm_loadu_ps(ptrs[6]), 1);
                            a3 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[3])), _mm_loadu_ps(ptrs[7]), 1);
                            for (int32_t d = 1; d < n_det; d++) {
                                size_t doff = (size_t)d * det_stride;
                                a0 = _mm256_add_ps(a0, _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[0] == zero4 ? zero4 : ptrs[0] + doff)),
                                                                            _mm_loadu_ps(ptrs[4] == zero4 ? zero4 : ptrs[4] + doff), 1));
                                a1 = _mm256_add_ps(a1, _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[1] == zero4 ? zero4 : ptrs[1] + doff)),
                                                                            _mm_loadu_ps(ptrs[5] == zero4 ? zero4 : ptrs[5] + doff), 1));
                                a2 = _mm256_add_ps(a2, _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[2] == zero4 ? zero4 : ptrs[2] + doff)),
                                                                            _mm_loadu_ps(ptrs[6] == zero4 ? zero4 : ptrs[6] + doff), 1));
                                a3 = _mm256_add_ps(a3, _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[3] == zero4 ? zero4 : ptrs[3] + doff)),
                                                                            _mm_loadu_ps(ptrs[7] == zero4 ? zero4 : ptrs[7] + doff), 1));
                            }
                        }
                        __m256 t0 = _mm256_unpacklo_ps(a0, a1), t1 = _mm256_unpackhi_ps(a0, a1);
                        __m256 t2 = _mm256_unpacklo_ps(a2, a3), t3 = _mm256_unpackhi_ps(a2, a3);
                        __m256 far = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(1, 0, 1, 0));
                        __m256 fai = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(3, 2, 3, 2));
                        __m256 fbr = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(1, 0, 1, 0));
                        __m256 fbi = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(3, 2, 3, 2));
                        __m256 n2a = _mm256_fmadd_ps(far, far, _mm256_mul_ps(fai, fai));
                        __m256 n2b = _mm256_fmadd_ps(fbr, fbr, _mm256_mul_ps(fbi, fbi));
                        __m256 dot = _mm256_fmadd_ps(far, fbr, _mm256_mul_ps(fai, fbi));
                        __m256 v = _mm256_fmadd_ps(vC, dot, _mm256_fmadd_ps(vA, n2b, _mm256_mul_ps(vB, n2a)));
                        _mm256_storeu_ps(stat + idx, v);
                    }
                    for (; i < len; i++) {
                        int64_t idx = i0 + i;
                        double f = tpl->lam[0][idx], fd = tpl->lam[1][idx], fdd = tpl->lam[2][idx];
                        int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                        int64_t b = (int64_t)floor((f + fd * t + 0.5 * fdd * t * t) * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                        if (b >= 0 && b < row_len) {
                            double far, fai, fbr, fbi;
                            coh_load_fab(sp, det_stride, seg_stride, col_stride, s, ci, b, &far, &fai, &fbr, &fbi);
                            stat[idx] = (float)(cB_s[0] * (far * far + fai * fai) + cA_s[0] * (fbr * fbr + fbi * fbi) +
                                                cC_s[0] * (far * fbr + fai * fbi));
                        } else {
                            stat[idx] = 0.0f;
                        }
                    }
                    continue;
                }
                memset(acc, 0, (size_t)len * sizeof(float));
                for (int32_t g = 0; g < N; g++) {
                    if (!valid_s[g]) continue;
                    int32_t s = s_start + g;
                    double t = sp->t_mid[s];
                    double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                    int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                    const float *seg_p = sp->data + (size_t)s * seg_stride;
                    __m256d vt = _mm256_set1_pd(t);
                    __m256d vct2 = _mm256_set1_pd(0.5 * t * t);
                    __m256d vu = _mm256_set1_pd(u_s);
                    __m256d vhalf = _mm256_set1_pd(0.5);
                    __m256d vk0 = _mm256_set1_pd((double)k0s);
                    __m256 vB = _mm256_set1_ps((float)cB_s[g]);
                    __m256 vA = _mm256_set1_ps((float)cA_s[g]);
                    __m256 vC = _mm256_set1_ps((float)cC_s[g]);
                    int64_t i = 0;
                    for (; i + 8 <= len; i += 8) {
                        int64_t idx = i0 + i;
                        __m256d nu0 = _mm256_fmadd_pd(vct2, _mm256_loadu_pd(tpl->lam[2] + idx + 0),
                                      _mm256_fmadd_pd(vt, _mm256_loadu_pd(tpl->lam[1] + idx + 0),
                                                      _mm256_loadu_pd(tpl->lam[0] + idx + 0)));
                        __m256d nu1 = _mm256_fmadd_pd(vct2, _mm256_loadu_pd(tpl->lam[2] + idx + 4),
                                      _mm256_fmadd_pd(vt, _mm256_loadu_pd(tpl->lam[1] + idx + 4),
                                                      _mm256_loadu_pd(tpl->lam[0] + idx + 4)));
                        __m256d xb0 = _mm256_add_pd(_mm256_sub_pd(_mm256_floor_pd(_mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(nu0, vinv_df), vu), vhalf)), vk0), vpad);
                        __m256d xb1 = _mm256_add_pd(_mm256_sub_pd(_mm256_floor_pd(_mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(nu1, vinv_df), vu), vhalf)), vk0), vpad);
                        __m256d in0 = _mm256_and_pd(_mm256_cmp_pd(xb0, vzero_d, _CMP_GE_OQ), _mm256_cmp_pd(xb0, vrow_d, _CMP_LT_OQ));
                        __m256d in1 = _mm256_and_pd(_mm256_cmp_pd(xb1, vzero_d, _CMP_GE_OQ), _mm256_cmp_pd(xb1, vrow_d, _CMP_LT_OQ));
                        int mk = _mm256_movemask_pd(in0) | (_mm256_movemask_pd(in1) << 4);
                        if (!mk) continue;
                        int32_t b8[8];
                        _mm_storeu_si128((__m128i *)(b8 + 0), _mm256_cvttpd_epi32(_mm256_and_pd(xb0, in0)));
                        _mm_storeu_si128((__m128i *)(b8 + 4), _mm256_cvttpd_epi32(_mm256_and_pd(xb1, in1)));
                        __m256 a0, a1, a2, a3;
                        if (n_det == 1 && sp->n_col == 1 && mk == 0xFF) {
                            a0 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(seg_p + (size_t)b8[0] * 4u)),
                                                      _mm_loadu_ps(seg_p + (size_t)b8[4] * 4u), 1);
                            a1 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(seg_p + (size_t)b8[1] * 4u)),
                                                      _mm_loadu_ps(seg_p + (size_t)b8[5] * 4u), 1);
                            a2 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(seg_p + (size_t)b8[2] * 4u)),
                                                      _mm_loadu_ps(seg_p + (size_t)b8[6] * 4u), 1);
                            a3 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(seg_p + (size_t)b8[3] * 4u)),
                                                      _mm_loadu_ps(seg_p + (size_t)b8[7] * 4u), 1);
                        } else {
                            const float *ptrs[8];
                            for (int l = 0; l < 8; l++) {
                                if ((mk >> l) & 1) {
                                    int32_t ci = (sp->n_col > 1) ? vn_col_lookup_find(&col_lk,
                                        tpl->lam[1][idx + l] + tpl->lam[2][idx + l] * t, tpl->lam[2][idx + l]) : 0;
                                    ptrs[l] = seg_p + (size_t)ci * col_stride + (size_t)b8[l] * 4u;
                                } else {
                                    ptrs[l] = zero4;
                                }
                            }
                            a0 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[0])), _mm_loadu_ps(ptrs[4]), 1);
                            a1 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[1])), _mm_loadu_ps(ptrs[5]), 1);
                            a2 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[2])), _mm_loadu_ps(ptrs[6]), 1);
                            a3 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[3])), _mm_loadu_ps(ptrs[7]), 1);
                            for (int32_t d = 1; d < n_det; d++) {
                                size_t doff = (size_t)d * det_stride;
                                a0 = _mm256_add_ps(a0, _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[0] == zero4 ? zero4 : ptrs[0] + doff)),
                                                                            _mm_loadu_ps(ptrs[4] == zero4 ? zero4 : ptrs[4] + doff), 1));
                                a1 = _mm256_add_ps(a1, _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[1] == zero4 ? zero4 : ptrs[1] + doff)),
                                                                            _mm_loadu_ps(ptrs[5] == zero4 ? zero4 : ptrs[5] + doff), 1));
                                a2 = _mm256_add_ps(a2, _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[2] == zero4 ? zero4 : ptrs[2] + doff)),
                                                                            _mm_loadu_ps(ptrs[6] == zero4 ? zero4 : ptrs[6] + doff), 1));
                                a3 = _mm256_add_ps(a3, _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(ptrs[3] == zero4 ? zero4 : ptrs[3] + doff)),
                                                                            _mm_loadu_ps(ptrs[7] == zero4 ? zero4 : ptrs[7] + doff), 1));
                            }
                        }
                        __m256 t0 = _mm256_unpacklo_ps(a0, a1), t1 = _mm256_unpackhi_ps(a0, a1);
                        __m256 t2 = _mm256_unpacklo_ps(a2, a3), t3 = _mm256_unpackhi_ps(a2, a3);
                        __m256 far = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(1, 0, 1, 0));
                        __m256 fai = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(3, 2, 3, 2));
                        __m256 fbr = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(1, 0, 1, 0));
                        __m256 fbi = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(3, 2, 3, 2));
                        __m256 n2a = _mm256_fmadd_ps(far, far, _mm256_mul_ps(fai, fai));
                        __m256 n2b = _mm256_fmadd_ps(fbr, fbr, _mm256_mul_ps(fbi, fbi));
                        __m256 dot = _mm256_fmadd_ps(far, fbr, _mm256_mul_ps(fai, fbi));
                        __m256 v = _mm256_fmadd_ps(vC, dot, _mm256_fmadd_ps(vA, n2b, _mm256_mul_ps(vB, n2a)));
                        _mm256_store_ps(acc + i, _mm256_add_ps(_mm256_load_ps(acc + i), v));
                    }
                    for (; i < len; i++) {
                        int64_t idx = i0 + i;
                        double f = tpl->lam[0][idx], fd = tpl->lam[1][idx], fdd = tpl->lam[2][idx];
                        int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                        int64_t b = (int64_t)floor((f + fd * t + 0.5 * fdd * t * t) * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                        if (b >= 0 && b < row_len) {
                            double far, fai, fbr, fbi;
                            coh_load_fab(sp, det_stride, seg_stride, col_stride, s, ci, b, &far, &fai, &fbr, &fbi);
                            acc[i] += (float)(cB_s[g] * (far * far + fai * fai) + cA_s[g] * (fbr * fbr + fbi * fbi) +
                                              cC_s[g] * (far * fbr + fai * fbi));
                        }
                    }
                }
                memcpy(stat + i0, acc, (size_t)len * sizeof(float));
            }
        }
        free(cB_s);
        free(valid_s);
        vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
        vn_count(cnt, VN_U_FSTAT_BIN, (uint64_t)tpl->n * (uint64_t)N);
        return VN_OK;
    }
#endif

    #pragma omp parallel
    {
        vn_prec_thread_init();
        #pragma omp for schedule(static)
        for (int64_t i = 0; i < tpl->n; i++) {
            double f = tpl->lam[0][i], fd = tpl->lam[1][i], fdd = tpl->lam[2][i];
            double S = 0.0;
            for (int32_t g = 0; g < N; g++) {
                if (!valid_s[g]) continue;
                int32_t s = s_start + g;
                double t = sp->t_mid[s];
                int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                double nu = f + fd * t + 0.5 * fdd * t * t;
                int64_t b = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                if (b < 0 || b >= row_len) continue;
                double far, fai, fbr, fbi;
                coh_load_fab(sp, det_stride, seg_stride, col_stride, s, ci, b, &far, &fai, &fbr, &fbi);
                S += cB_s[g] * (far * far + fai * fai) + cA_s[g] * (fbr * fbr + fbi * fbi) +
                     cC_s[g] * (far * fbr + fai * fbi);
            }
            stat[i] = (float)S;
        }
    }
    free(cB_s);
    free(valid_s);
    vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
    vn_count(cnt, VN_U_FSTAT_BIN, (uint64_t)tpl->n * (uint64_t)N);
    return VN_OK;
}

#if VN_COMB_AVX2
/* Deinterleave 8 contiguous (far, fai, fbr, fbi) quads (32 floats) into 4 AVX2 registers. */
static inline void coh_load8_contig_fab_ps(const float *p, int32_t n_det, size_t det_stride,
                                           __m256 *far, __m256 *fai, __m256 *fbr, __m256 *fbi) {
    __m256 a0 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(p +  0)), _mm_loadu_ps(p + 16), 1);
    __m256 a1 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(p +  4)), _mm_loadu_ps(p + 20), 1);
    __m256 a2 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(p +  8)), _mm_loadu_ps(p + 24), 1);
    __m256 a3 = _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(p + 12)), _mm_loadu_ps(p + 28), 1);
    for (int32_t d = 1; d < n_det; d++) {
        const float *pd = p + (size_t)d * det_stride;
        a0 = _mm256_add_ps(a0, _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(pd +  0)), _mm_loadu_ps(pd + 16), 1));
        a1 = _mm256_add_ps(a1, _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(pd +  4)), _mm_loadu_ps(pd + 20), 1));
        a2 = _mm256_add_ps(a2, _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(pd +  8)), _mm_loadu_ps(pd + 24), 1));
        a3 = _mm256_add_ps(a3, _mm256_insertf128_ps(_mm256_castps128_ps256(_mm_loadu_ps(pd + 12)), _mm_loadu_ps(pd + 28), 1));
    }
    __m256 t0 = _mm256_unpacklo_ps(a0, a1);
    __m256 t1 = _mm256_unpackhi_ps(a0, a1);
    __m256 t2 = _mm256_unpacklo_ps(a2, a3);
    __m256 t3 = _mm256_unpackhi_ps(a2, a3);
    *far = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(1, 0, 1, 0));
    *fai = _mm256_shuffle_ps(t0, t2, _MM_SHUFFLE(3, 2, 3, 2));
    *fbr = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(1, 0, 1, 0));
    *fbi = _mm256_shuffle_ps(t1, t3, _MM_SHUFFLE(3, 2, 3, 2));
}
#endif

vn_status vn_coh_direct_full(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                             const vn_box *box, const vn_tile_geom *tile, const vn_select_spec *sel,
                             vn_arena *arena, vn_survivors *out, vn_counters *cnt) {
    if (!sp || !sp->data || !sp->t_mid) return VN_EINVAL;
    vn_status vs = vn_comb_validate_spectra(sp, sp->emit, spec->N);
    if (vs != VN_OK) return vs;

    vn_bank_bounds bb;
    if (!vn_bank_bounds_init(bank, &bb)) {
        return vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
    }

    /* Fast streaming path for N = 1 power spectra (span_fft / zoom) with contiguous f stride. */
    const double inv_df = (double)sp->P * sp->T_seg;
    const float thr = vn_comb_thresh(sel);
    const int use_avx2 = vn_comb_use_avx2(spec->backend);
    const int32_t lat_step = (bank->kind == VN_BANK_A3STAR || bank->kind == VN_BANK_A2STAR) ? 2 : 1;

    if (sp->emit == VN_EMIT_POWER && spec->N == 1 && spec->variant != VN_VAR_SPAN_DFT && bb.f_only_col0) {
        double f_step_bins = (double)lat_step * bank->gen[0][0] * inv_df;
        if (fabs(f_step_bins - 1.0) <= 1.0e-7) {
            const int32_t s = (sp->n_seg - 1) / 2;
            const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
            const size_t seg_stride = (size_t)sp->n_col * (size_t)sp->stride;
            const int64_t n1 = bb.n[1], n2 = bb.n[2], n3 = bb.n[3];
            const int64_t n_cls = n1 * n2 * n3;
            vn_col_lookup col_lk;
            vn_col_lookup_init(&col_lk, sp);

            int max_threads = 1;
#ifdef _OPENMP
            max_threads = omp_get_max_threads();
            if (max_threads < 1) max_threads = 1;
#endif
            if (n_cls < max_threads) max_threads = (int)n_cls;
            vn_surv_vec *t_survs = (vn_surv_vec *)calloc((size_t)max_threads, sizeof *t_survs);
            uint64_t *t_tpls = (uint64_t *)calloc((size_t)max_threads, sizeof(uint64_t));
            if (!t_survs || !t_tpls) {
                free(t_survs);
                free(t_tpls);
                return VN_ENOMEM;
            }
            int oom_flag = 0;
            int col_err_flag = 0;

            double t = sp->t_mid[s];
            double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
            int64_t k0s = sp->k0 ? sp->k0[s] : 0;
            int seg_on = (!sp->seg_active || sp->seg_active[s]);

            #pragma omp parallel num_threads(max_threads)
            {
                vn_prec_thread_init();
                int tid = 0;
#ifdef _OPENMP
                tid = omp_get_thread_num();
#endif
                vn_surv_vec *sv = &t_survs[tid];
                uint64_t local_tpl = 0;
                int local_oom = 0;
                int local_col_err = 0;
                #pragma omp for schedule(dynamic, 16)
                for (int64_t cls = 0; cls < n_cls; cls++) {
                    if (local_oom || local_col_err) continue;
                    int32_t c1 = bb.lo[1] + (int32_t)(cls % n1);
                    int64_t tmp = cls / n1;
                    int32_t c2 = bb.lo[2] + (int32_t)(tmp % n2);
                    int32_t c3 = bb.lo[3] + (int32_t)(tmp / n2);
                    int32_t c_rest[3] = {c1, c2, c3};
                    int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
                    if (vn_comb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step) != VN_OK) {
                        local_col_err = 1;
                        continue;
                    }
                    if (c0_lo > c0_hi) continue;
                    int64_t nk = (int64_t)(c0_hi - c0_lo) / (int64_t)c0_step + 1;
                    local_tpl += (uint64_t)nk;
                    if (!seg_on) {
                        if (thr <= 0.0f) {
                            for (int64_t k = 0; k < nk && !local_oom; k++)
                                if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, 0.0f))
                                    local_oom = 1;
                        }
                        continue;
                    }
                    double lam0[VN_NPHYS];
                    vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
                    int32_t ci = vn_col_lookup_find(&col_lk, lam0[1] + lam0[2] * t, lam0[2]);
                    double nu = lam0[0] + lam0[1] * t + 0.5 * lam0[2] * t * t;
                    int64_t b0 = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                    const float *row = sp->data + (size_t)s * seg_stride + (size_t)ci * (size_t)sp->stride;
                    int64_t klo = (b0 < 0) ? -b0 : 0;
                    int64_t khi = (b0 + nk > row_len) ? (row_len - b0) : nk;
                    if (klo > nk) klo = nk;
                    if (khi < klo) khi = klo;

                    /* Check zero-valued fringes if thr <= 0. */
                    if (thr <= 0.0f) {
                        for (int64_t k = 0; k < klo && !local_oom; k++)
                            if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, 0.0f)) local_oom = 1;
                        for (int64_t k = khi; k < nk && !local_oom; k++)
                            if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, 0.0f)) local_oom = 1;
                    }
                    int64_t k = klo;
#if VN_COMB_AVX2
                    if (use_avx2 && !local_oom) {
                        const __m256 tv = _mm256_set1_ps(thr);
                        for (; k + 8 <= khi; k += 8) {
                            __m256 v = _mm256_loadu_ps(row + b0 + k);
                            int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, tv, _CMP_GE_OQ));
                            if (__builtin_expect(mask != 0, 0)) {
                                float fv[8];
                                _mm256_storeu_ps(fv, v);
                                while (mask) {
                                    int bit = __builtin_ctz(mask);
                                    if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)(k + bit) * c0_step, c1, c2, c3,
                                                       fv[bit])) {
                                        local_oom = 1;
                                        break;
                                    }
                                    mask &= mask - 1;
                                }
                                if (local_oom) break;
                            }
                        }
                    }
#else
                    (void)use_avx2;
#endif
                    for (; k < khi && !local_oom; k++) {
                        float v = row[b0 + k];
                        if (__builtin_expect(v >= thr, 0)) {
                            if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, v)) local_oom = 1;
                        }
                    }
                }
                t_tpls[tid] = local_tpl;
                if (local_oom) {
                    #pragma omp atomic write
                    oom_flag = 1;
                }
                if (local_col_err) {
                    #pragma omp atomic write
                    col_err_flag = 1;
                }
            }
            int64_t total_surv = 0;
            uint64_t total_tpl = 0;
            for (int t_i = 0; t_i < max_threads; t_i++) {
                total_surv += t_survs[t_i].n;
                total_tpl += t_tpls[t_i];
            }
            vn_status st = VN_OK;
            if (col_err_flag) {
                st = VN_EINVAL;
            } else if (oom_flag) {
                st = VN_ENOMEM;
            } else if (total_surv == 0) {
                st = vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
            } else {
                vn_surv_rec *merged = (vn_surv_rec *)malloc((size_t)total_surv * sizeof *merged);
                if (!merged) {
                    st = VN_ENOMEM;
                } else {
                    int64_t pos = 0;
                    for (int t_i = 0; t_i < max_threads; t_i++) {
                        if (t_survs[t_i].n > 0) {
                            memcpy(merged + pos, t_survs[t_i].data, (size_t)t_survs[t_i].n * sizeof *merged);
                            pos += t_survs[t_i].n;
                        }
                    }
                    st = vn_comb_finalize_survivors(out, arena, merged, total_surv, bank->shift_id);
                    free(merged);
                }
            }
            for (int t_i = 0; t_i < max_threads; t_i++) vn_surv_vec_free(&t_survs[t_i]);
            free(t_survs);
            free(t_tpls);
            if (st == VN_OK) vn_count(cnt, VN_U_TEMPLATE, total_tpl);
            return st;
        }
    }

#if VN_COMB_AVX2
    /* Fast AVX2 streaming path for complex spectra (span_fft / zoom, N >= 1, G <= 1) with contiguous f stride.
     * Precomputes (2B/D, 2A/D, -4C/D) once per segment, streams contiguous 8-bin blocks in AVX2 FMA
     * (zero intermediate buffer for N==1, L1-tiled 2048-float accumulator for N>=2) + fused AVX2 threshold scan.
     * Legacy chunked path remains callable via spec->impl == 1 and VN_BACKEND_SCALAR. */
    if (sp->emit == VN_EMIT_COMPLEX && spec->variant != VN_VAR_SPAN_DFT && spec->G <= 1 && bb.f_only_col0 &&
        use_avx2 && spec->impl != 1) {
        double f_step_bins = (double)lat_step * bank->gen[0][0] * inv_df;
        if (fabs(f_step_bins - 1.0) <= 1.0e-7) {
            const int32_t N = spec->N;
            const int32_t s_start = (sp->n_seg - N) / 2;
            const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
            const size_t col_stride = (size_t)sp->stride * 4u;
            const size_t seg_stride = (size_t)sp->n_col * col_stride;
            /* Baseband frequency bin convention: tpl->lam[0..2] are offsets (f - f_het, fd - fd_c, fdd - fdd_c) at refTime
     * (f_het == tile->f_c on standard runs), and sp->k0[s] is the signed baseband bin index relative to f_het, so
     * bin b = floor((nu * P * T_seg - subbin_u[s]) + 0.5) - k0[s] + pad_bins indexes sp->data consistently for both
     * eager and lazy (zoom / coh_span) spectra providers. */
    const size_t det_stride = (size_t)sp->n_seg * seg_stride;
            const int32_t n_det = sp->n_det_out;
            const int64_t n1 = bb.n[1], n2 = bb.n[2], n3 = bb.n[3];
            const int64_t n_cls = n1 * n2 * n3;
            vn_col_lookup col_lk;
            vn_col_lookup_init(&col_lk, sp);

            float *cB_f = (float *)malloc((size_t)N * 3u * sizeof(float));
            uint8_t *seg_valid = (uint8_t *)malloc((size_t)N);
            if (!cB_f || !seg_valid) {
                free(cB_f); free(seg_valid);
                return VN_ENOMEM;
            }
            float *cA_f = cB_f + N;
            float *cC_f = cA_f + N;
            for (int32_t g = 0; g < N; g++) {
                int32_t s = s_start + g;
                if (sp->seg_active && !sp->seg_active[s]) {
                    seg_valid[g] = 0;
                    continue;
                }
                double A = sp->abc[(size_t)s * 3u + 0u];
                double B = sp->abc[(size_t)s * 3u + 1u];
                double C = sp->abc[(size_t)s * 3u + 2u];
                double D = A * B - C * C;
                if (D <= 1.0e-12 * (A * B + 1.0e-300)) {
                    seg_valid[g] = 0;
                } else {
                    double invD2 = 2.0 / D;
                    seg_valid[g] = 1;
                    cB_f[g] = (float)(B * invD2);
                    cA_f[g] = (float)(A * invD2);
                    cC_f[g] = (float)(-2.0 * C * invD2);
                }
            }

            int max_threads = 1;
#ifdef _OPENMP
            max_threads = omp_get_max_threads();
            if (max_threads < 1) max_threads = 1;
#endif
            if (n_cls < max_threads) max_threads = (int)n_cls;
            if (max_threads < 1) max_threads = 1;
            vn_surv_vec *t_survs = (vn_surv_vec *)calloc((size_t)max_threads, sizeof *t_survs);
            uint64_t *t_tpls = (uint64_t *)calloc((size_t)max_threads, sizeof(uint64_t));
            if (!t_survs || !t_tpls) {
                free(cB_f); free(seg_valid); free(t_survs); free(t_tpls);
                return VN_ENOMEM;
            }
            int oom_flag = 0, col_err_flag = 0;

            #pragma omp parallel num_threads(max_threads)
            {
                vn_prec_thread_init();
                int tid = 0;
#ifdef _OPENMP
                tid = omp_get_thread_num();
#endif
                vn_surv_vec *sv = &t_survs[tid];
                uint64_t local_tpl = 0;
                int local_oom = 0, local_col_err = 0;
                const float **row_g = (const float **)malloc((size_t)N * sizeof(const float *));
                int64_t *b0_g = (int64_t *)malloc((size_t)N * sizeof(int64_t));
                if (!row_g || !b0_g) local_oom = 1;
                _Alignas(64) float S_tile[2048];
                const __m256 vthr = _mm256_set1_ps(thr);

                #pragma omp for schedule(dynamic, 16)
                for (int64_t cls = 0; cls < n_cls; cls++) {
                    if (local_oom || local_col_err) continue;
                    int32_t c1 = bb.lo[1] + (int32_t)(cls % n1);
                    int64_t tmp = cls / n1;
                    int32_t c2 = bb.lo[2] + (int32_t)(tmp % n2);
                    int32_t c3 = bb.lo[3] + (int32_t)(tmp / n2);
                    int32_t c_rest[3] = {c1, c2, c3};
                    int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
                    if (vn_comb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step) != VN_OK) {
                        local_col_err = 1;
                        continue;
                    }
                    if (c0_lo > c0_hi) continue;
                    int64_t nk = (int64_t)(c0_hi - c0_lo) / (int64_t)c0_step + 1;
                    local_tpl += (uint64_t)nk;

                    double lam0[VN_NPHYS];
                    vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
                    double f0 = lam0[0], fd = lam0[1], fdd = lam0[2];

                    if (N == 1) {
                        if (!seg_valid[0]) {
                            if (thr <= 0.0f) {
                                for (int64_t k = 0; k < nk && !local_oom; k++)
                                    if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, 0.0f))
                                        local_oom = 1;
                            }
                            continue;
                        }
                        int32_t s = s_start;
                        double t = sp->t_mid[s];
                        int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                        int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                        double nu = f0 + fd * t + 0.5 * fdd * t * t;
                        int64_t b0 = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                        const float *row = sp->data + (size_t)s * seg_stride + (size_t)ci * col_stride;
                        int64_t klo = (b0 < 0) ? -b0 : 0;
                        int64_t khi = (b0 + nk > row_len) ? (row_len - b0) : nk;
                        if (klo > nk) klo = nk;
                        if (khi < klo) khi = klo;
                        if (thr <= 0.0f) {
                            for (int64_t k = 0; k < klo && !local_oom; k++)
                                if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, 0.0f)) local_oom = 1;
                            for (int64_t k = khi; k < nk && !local_oom; k++)
                                if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, 0.0f)) local_oom = 1;
                        }
                        __m256 vB = _mm256_set1_ps(cB_f[0]);
                        __m256 vA = _mm256_set1_ps(cA_f[0]);
                        __m256 vC = _mm256_set1_ps(cC_f[0]);
                        int64_t k = klo;
                        for (; k + 8 <= khi && !local_oom; k += 8) {
                            __m256 far, fai, fbr, fbi;
                            coh_load8_contig_fab_ps(row + (b0 + k) * 4, n_det, det_stride, &far, &fai, &fbr, &fbi);
                            __m256 n2a = _mm256_fmadd_ps(far, far, _mm256_mul_ps(fai, fai));
                            __m256 n2b = _mm256_fmadd_ps(fbr, fbr, _mm256_mul_ps(fbi, fbi));
                            __m256 dot = _mm256_fmadd_ps(far, fbr, _mm256_mul_ps(fai, fbi));
                            __m256 v = _mm256_fmadd_ps(vC, dot, _mm256_fmadd_ps(vA, n2b, _mm256_mul_ps(vB, n2a)));
                            int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, vthr, _CMP_GE_OQ));
                            if (__builtin_expect(mask != 0, 0)) {
                                float fv[8];
                                _mm256_storeu_ps(fv, v);
                                while (mask) {
                                    int bit = __builtin_ctz(mask);
                                    if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)(k + bit) * c0_step, c1, c2, c3, fv[bit])) {
                                        local_oom = 1;
                                        break;
                                    }
                                    mask &= mask - 1;
                                }
                            }
                        }
                        for (; k < khi && !local_oom; k++) {
                            double far, fai, fbr, fbi;
                            coh_load_fab(sp, det_stride, seg_stride, col_stride, s, ci, b0 + k, &far, &fai, &fbr, &fbi);
                            float v = (float)((double)cB_f[0] * (far * far + fai * fai) +
                                              (double)cA_f[0] * (fbr * fbr + fbi * fbi) +
                                              (double)cC_f[0] * (far * fbr + fai * fbi));
                            if (__builtin_expect(v >= thr, 0)) {
                                if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, v)) local_oom = 1;
                            }
                        }
                        continue;
                    }

                    /* N >= 2: L1-tiled 2048-template AVX2 streaming accumulation across segments g = 0..N-1. */
                    int32_t last_valid_g = -1;
                    for (int32_t g = 0; g < N; g++) {
                        if (!seg_valid[g]) { row_g[g] = NULL; b0_g[g] = 0; continue; }
                        int32_t s = s_start + g;
                        double t = sp->t_mid[s];
                        int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                        int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                        double nu = f0 + fd * t + 0.5 * fdd * t * t;
                        b0_g[g] = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                        row_g[g] = sp->data + (size_t)s * seg_stride + (size_t)ci * col_stride;
                        last_valid_g = g;
                    }
                    if (last_valid_g < 0) {
                        if (thr <= 0.0f) {
                            for (int64_t k = 0; k < nk && !local_oom; k++)
                                if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, 0.0f)) local_oom = 1;
                        }
                        continue;
                    }

                    for (int64_t ks = 0; ks < nk && !local_oom; ks += 2048) {
                        int64_t len = nk - ks;
                        if (len > 2048) len = 2048;
                        int tile_inited = 0;
                        for (int32_t g = 0; g <= last_valid_g && !local_oom; g++) {
                            if (!row_g[g]) continue;
                            /* 4-segment register-blocked fast path when g..g+3 are all active & fully in-bounds:
                             * cuts S_tile L1D traffic by 4x and fuses threshold scan on the final quad. */
                            if (g + 3 <= last_valid_g && row_g[g + 1] && row_g[g + 2] && row_g[g + 3] &&
                                b0_g[g + 0] + ks >= 0 && b0_g[g + 0] + ks + len <= row_len &&
                                b0_g[g + 1] + ks >= 0 && b0_g[g + 1] + ks + len <= row_len &&
                                b0_g[g + 2] + ks >= 0 && b0_g[g + 2] + ks + len <= row_len &&
                                b0_g[g + 3] + ks >= 0 && b0_g[g + 3] + ks + len <= row_len) {
                                const float *r0 = row_g[g + 0] + (b0_g[g + 0] + ks) * 4;
                                const float *r1 = row_g[g + 1] + (b0_g[g + 1] + ks) * 4;
                                const float *r2 = row_g[g + 2] + (b0_g[g + 2] + ks) * 4;
                                const float *r3 = row_g[g + 3] + (b0_g[g + 3] + ks) * 4;
                                const __m256 vB0 = _mm256_set1_ps(cB_f[g + 0]), vA0 = _mm256_set1_ps(cA_f[g + 0]), vC0 = _mm256_set1_ps(cC_f[g + 0]);
                                const __m256 vB1 = _mm256_set1_ps(cB_f[g + 1]), vA1 = _mm256_set1_ps(cA_f[g + 1]), vC1 = _mm256_set1_ps(cC_f[g + 1]);
                                const __m256 vB2 = _mm256_set1_ps(cB_f[g + 2]), vA2 = _mm256_set1_ps(cA_f[g + 2]), vC2 = _mm256_set1_ps(cC_f[g + 2]);
                                const __m256 vB3 = _mm256_set1_ps(cB_f[g + 3]), vA3 = _mm256_set1_ps(cA_f[g + 3]), vC3 = _mm256_set1_ps(cC_f[g + 3]);
                                const int is_last4 = (g + 3 == last_valid_g);
                                int64_t i = 0;
                                #define COH_ACC4_VEC(RP, VB, VA, VC, ACC, FIRST) do { \
                                    __m256 _ar, _ai, _br, _bi; \
                                    coh_load8_contig_fab_ps((RP) + i * 4, n_det, det_stride, &_ar, &_ai, &_br, &_bi); \
                                    __m256 _n2a = _mm256_fmadd_ps(_ar, _ar, _mm256_mul_ps(_ai, _ai)); \
                                    __m256 _n2b = _mm256_fmadd_ps(_br, _br, _mm256_mul_ps(_bi, _bi)); \
                                    __m256 _dot = _mm256_fmadd_ps(_ar, _br, _mm256_mul_ps(_ai, _bi)); \
                                    __m256 _v = _mm256_fmadd_ps((VC), _dot, _mm256_fmadd_ps((VA), _n2b, _mm256_mul_ps((VB), _n2a))); \
                                    (ACC) = (FIRST) ? _v : _mm256_add_ps((ACC), _v); \
                                } while (0)
                                for (; i + 8 <= len && !local_oom; i += 8) {
                                    __m256 acc = tile_inited ? _mm256_load_ps(S_tile + i) : _mm256_setzero_ps();
                                    COH_ACC4_VEC(r0, vB0, vA0, vC0, acc, !tile_inited);
                                    COH_ACC4_VEC(r1, vB1, vA1, vC1, acc, 0);
                                    COH_ACC4_VEC(r2, vB2, vA2, vC2, acc, 0);
                                    COH_ACC4_VEC(r3, vB3, vA3, vC3, acc, 0);
                                    if (is_last4) {
                                        int mask = _mm256_movemask_ps(_mm256_cmp_ps(acc, vthr, _CMP_GE_OQ));
                                        if (__builtin_expect(mask != 0, 0)) {
                                            float fv[8]; _mm256_storeu_ps(fv, acc);
                                            while (mask) {
                                                int bit = __builtin_ctz(mask);
                                                if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)(ks + i + bit) * c0_step, c1, c2, c3, fv[bit])) {
                                                    local_oom = 1; break;
                                                }
                                                mask &= mask - 1;
                                            }
                                        }
                                    } else {
                                        _mm256_store_ps(S_tile + i, acc);
                                    }
                                }
                                #undef COH_ACC4_VEC
                                for (; i < len && !local_oom; i++) {
                                    float acc = tile_inited ? S_tile[i] : 0.0f;
                                    for (int32_t q = 0; q < 4; q++) {
                                        const float *p = row_g[g + q] + (b0_g[g + q] + ks + i) * 4;
                                        float ar = p[0], ai = p[1], br = p[2], bi = p[3];
                                        for (int32_t d = 1; d < n_det; d++) {
                                            const float *pd = p + (size_t)d * det_stride;
                                            ar += pd[0]; ai += pd[1]; br += pd[2]; bi += pd[3];
                                        }
                                        acc += cB_f[g + q] * (ar * ar + ai * ai) + cA_f[g + q] * (br * br + bi * bi) +
                                               cC_f[g + q] * (ar * br + ai * bi);
                                    }
                                    if (is_last4) {
                                        if (__builtin_expect(acc >= thr, 0)) {
                                            if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)(ks + i) * c0_step, c1, c2, c3, acc))
                                                local_oom = 1;
                                        }
                                    } else {
                                        S_tile[i] = acc;
                                    }
                                }
                                tile_inited = is_last4 ? 2 : 1;
                                g += 3;
                                continue;
                            }
                            const float *row = row_g[g];
                            int64_t b0 = b0_g[g] + ks;
                            int64_t ilo = (b0 < 0) ? -b0 : 0;
                            int64_t ihi = (b0 + len > row_len) ? (row_len - b0) : len;
                            const int is_last = (g == last_valid_g);
                            if (ilo >= ihi) {
                                if (is_last && !tile_inited) {
                                    if (thr <= 0.0f) {
                                        for (int64_t i = 0; i < len && !local_oom; i++)
                                            if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)(ks + i) * c0_step, c1, c2, c3, 0.0f))
                                                local_oom = 1;
                                    }
                                    tile_inited = 2; /* scan done */
                                }
                                continue;
                            }
                            if (!tile_inited && (ilo > 0 || ihi < len)) {
                                memset(S_tile, 0, (size_t)len * sizeof(float));
                                tile_inited = 1;
                            }
                            __m256 vB = _mm256_set1_ps(cB_f[g]);
                            __m256 vA = _mm256_set1_ps(cA_f[g]);
                            __m256 vC = _mm256_set1_ps(cC_f[g]);
                            int64_t i = ilo;
                            if (!tile_inited) {
                                /* First valid segment covers full tile: store directly (skip memset + load). */
                                if (is_last) {
                                    for (; i + 8 <= ihi && !local_oom; i += 8) {
                                        __m256 far, fai, fbr, fbi;
                                        coh_load8_contig_fab_ps(row + (b0 + i) * 4, n_det, det_stride, &far, &fai, &fbr, &fbi);
                                        __m256 n2a = _mm256_fmadd_ps(far, far, _mm256_mul_ps(fai, fai));
                                        __m256 n2b = _mm256_fmadd_ps(fbr, fbr, _mm256_mul_ps(fbi, fbi));
                                        __m256 dot = _mm256_fmadd_ps(far, fbr, _mm256_mul_ps(fai, fbi));
                                        __m256 v = _mm256_fmadd_ps(vC, dot, _mm256_fmadd_ps(vA, n2b, _mm256_mul_ps(vB, n2a)));
                                        int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, vthr, _CMP_GE_OQ));
                                        if (__builtin_expect(mask != 0, 0)) {
                                            float fv[8]; _mm256_storeu_ps(fv, v);
                                            while (mask) {
                                                int bit = __builtin_ctz(mask);
                                                if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)(ks + i + bit) * c0_step, c1, c2, c3, fv[bit])) {
                                                    local_oom = 1; break;
                                                }
                                                mask &= mask - 1;
                                            }
                                        }
                                    }
                                    for (; i < ihi && !local_oom; i++) {
                                        const float *p = row + (b0 + i) * 4;
                                        float ar = p[0], ai = p[1], br = p[2], bi = p[3];
                                        for (int32_t d = 1; d < n_det; d++) {
                                            const float *pd = p + (size_t)d * det_stride;
                                            ar += pd[0]; ai += pd[1]; br += pd[2]; bi += pd[3];
                                        }
                                        float v = cB_f[g] * (ar * ar + ai * ai) + cA_f[g] * (br * br + bi * bi) + cC_f[g] * (ar * br + ai * bi);
                                        if (__builtin_expect(v >= thr, 0)) {
                                            if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)(ks + i) * c0_step, c1, c2, c3, v)) local_oom = 1;
                                        }
                                    }
                                    tile_inited = 2;
                                } else {
                                    for (; i + 8 <= ihi; i += 8) {
                                        __m256 far, fai, fbr, fbi;
                                        coh_load8_contig_fab_ps(row + (b0 + i) * 4, n_det, det_stride, &far, &fai, &fbr, &fbi);
                                        __m256 n2a = _mm256_fmadd_ps(far, far, _mm256_mul_ps(fai, fai));
                                        __m256 n2b = _mm256_fmadd_ps(fbr, fbr, _mm256_mul_ps(fbi, fbi));
                                        __m256 dot = _mm256_fmadd_ps(far, fbr, _mm256_mul_ps(fai, fbi));
                                        _mm256_store_ps(S_tile + i, _mm256_fmadd_ps(vC, dot, _mm256_fmadd_ps(vA, n2b, _mm256_mul_ps(vB, n2a))));
                                    }
                                    for (; i < ihi; i++) {
                                        const float *p = row + (b0 + i) * 4;
                                        float ar = p[0], ai = p[1], br = p[2], bi = p[3];
                                        for (int32_t d = 1; d < n_det; d++) {
                                            const float *pd = p + (size_t)d * det_stride;
                                            ar += pd[0]; ai += pd[1]; br += pd[2]; bi += pd[3];
                                        }
                                        S_tile[i] = cB_f[g] * (ar * ar + ai * ai) + cA_f[g] * (br * br + bi * bi) + cC_f[g] * (ar * br + ai * bi);
                                    }
                                    tile_inited = 1;
                                }
                            } else if (is_last && ilo == 0 && ihi == len) {
                                /* Last valid segment covers full tile: fuse add + threshold scan (skip store + reload). */
                                for (; i + 8 <= ihi && !local_oom; i += 8) {
                                    __m256 far, fai, fbr, fbi;
                                    coh_load8_contig_fab_ps(row + (b0 + i) * 4, n_det, det_stride, &far, &fai, &fbr, &fbi);
                                    __m256 n2a = _mm256_fmadd_ps(far, far, _mm256_mul_ps(fai, fai));
                                    __m256 n2b = _mm256_fmadd_ps(fbr, fbr, _mm256_mul_ps(fbi, fbi));
                                    __m256 dot = _mm256_fmadd_ps(far, fbr, _mm256_mul_ps(fai, fbi));
                                    __m256 v = _mm256_add_ps(_mm256_load_ps(S_tile + i),
                                                             _mm256_fmadd_ps(vC, dot, _mm256_fmadd_ps(vA, n2b, _mm256_mul_ps(vB, n2a))));
                                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, vthr, _CMP_GE_OQ));
                                    if (__builtin_expect(mask != 0, 0)) {
                                        float fv[8]; _mm256_storeu_ps(fv, v);
                                        while (mask) {
                                            int bit = __builtin_ctz(mask);
                                            if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)(ks + i + bit) * c0_step, c1, c2, c3, fv[bit])) {
                                                local_oom = 1; break;
                                            }
                                            mask &= mask - 1;
                                        }
                                    }
                                }
                                for (; i < ihi && !local_oom; i++) {
                                    const float *p = row + (b0 + i) * 4;
                                    float ar = p[0], ai = p[1], br = p[2], bi = p[3];
                                    for (int32_t d = 1; d < n_det; d++) {
                                        const float *pd = p + (size_t)d * det_stride;
                                        ar += pd[0]; ai += pd[1]; br += pd[2]; bi += pd[3];
                                    }
                                    float v = S_tile[i] + cB_f[g] * (ar * ar + ai * ai) + cA_f[g] * (br * br + bi * bi) +
                                              cC_f[g] * (ar * br + ai * bi);
                                    if (__builtin_expect(v >= thr, 0)) {
                                        if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)(ks + i) * c0_step, c1, c2, c3, v)) local_oom = 1;
                                    }
                                }
                                tile_inited = 2;
                            } else {
                                for (; i + 8 <= ihi; i += 8) {
                                    __m256 far, fai, fbr, fbi;
                                    coh_load8_contig_fab_ps(row + (b0 + i) * 4, n_det, det_stride, &far, &fai, &fbr, &fbi);
                                    __m256 n2a = _mm256_fmadd_ps(far, far, _mm256_mul_ps(fai, fai));
                                    __m256 n2b = _mm256_fmadd_ps(fbr, fbr, _mm256_mul_ps(fbi, fbi));
                                    __m256 dot = _mm256_fmadd_ps(far, fbr, _mm256_mul_ps(fai, fbi));
                                    __m256 v = _mm256_fmadd_ps(vC, dot, _mm256_fmadd_ps(vA, n2b, _mm256_mul_ps(vB, n2a)));
                                    _mm256_storeu_ps(S_tile + i, _mm256_add_ps(_mm256_loadu_ps(S_tile + i), v));
                                }
                                for (; i < ihi; i++) {
                                    const float *p = row + (b0 + i) * 4;
                                    float ar = p[0], ai = p[1], br = p[2], bi = p[3];
                                    for (int32_t d = 1; d < n_det; d++) {
                                        const float *pd = p + (size_t)d * det_stride;
                                        ar += pd[0]; ai += pd[1]; br += pd[2]; bi += pd[3];
                                    }
                                    S_tile[i] += cB_f[g] * (ar * ar + ai * ai) + cA_f[g] * (br * br + bi * bi) +
                                                 cC_f[g] * (ar * br + ai * bi);
                                }
                            }
                        }
                        if (tile_inited == 1 && !local_oom) {
                            int64_t i = 0;
                            for (; i + 8 <= len && !local_oom; i += 8) {
                                __m256 v = _mm256_load_ps(S_tile + i);
                                int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, vthr, _CMP_GE_OQ));
                                if (__builtin_expect(mask != 0, 0)) {
                                    while (mask) {
                                        int bit = __builtin_ctz(mask);
                                        if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)(ks + i + bit) * c0_step, c1, c2, c3,
                                                           S_tile[i + bit])) {
                                            local_oom = 1;
                                            break;
                                        }
                                        mask &= mask - 1;
                                    }
                                }
                            }
                            for (; i < len && !local_oom; i++) {
                                if (__builtin_expect(S_tile[i] >= thr, 0)) {
                                    if (!emit_coh_surv(sv, bank, c0_lo + (int32_t)(ks + i) * c0_step, c1, c2, c3, S_tile[i]))
                                        local_oom = 1;
                                }
                            }
                        }
                    }
                }
                free(row_g);
                free(b0_g);
                t_tpls[tid] = local_tpl;
                if (local_oom) {
                    #pragma omp atomic write
                    oom_flag = 1;
                }
                if (local_col_err) {
                    #pragma omp atomic write
                    col_err_flag = 1;
                }
            }
            free(cB_f);
            free(seg_valid);
            int64_t total_surv = 0;
            uint64_t total_tpl = 0;
            for (int t_i = 0; t_i < max_threads; t_i++) {
                total_surv += t_survs[t_i].n;
                total_tpl += t_tpls[t_i];
            }
            vn_status st = VN_OK;
            if (col_err_flag) st = VN_EINVAL;
            else if (oom_flag) st = VN_ENOMEM;
            else if (total_surv == 0) st = vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
            else {
                vn_surv_rec *merged = (vn_surv_rec *)malloc((size_t)total_surv * sizeof *merged);
                if (!merged) st = VN_ENOMEM;
                else {
                    int64_t pos = 0;
                    for (int t_i = 0; t_i < max_threads; t_i++) {
                        if (t_survs[t_i].n > 0) {
                            memcpy(merged + pos, t_survs[t_i].data, (size_t)t_survs[t_i].n * sizeof *merged);
                            pos += t_survs[t_i].n;
                        }
                    }
                    st = vn_comb_finalize_survivors(out, arena, merged, total_surv, bank->shift_id);
                    free(merged);
                }
            }
            for (int t_i = 0; t_i < max_threads; t_i++) vn_surv_vec_free(&t_survs[t_i]);
            free(t_survs);
            free(t_tpls);
            if (st == VN_OK) {
                vn_count(cnt, VN_U_TEMPLATE, total_tpl);
                vn_count(cnt, VN_U_FSTAT_BIN, total_tpl * (uint64_t)N);
            }
            return st;
        }
    }
#endif

    /* General chunked path (handles complex emission, span_dft, strided/general banks). */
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

    vn_surv_vec surv;
    vn_surv_vec_init(&surv);
    vn_status st = VN_OK;

    int64_t filled = 0;
    for (int32_t c3 = bb.lo[3]; c3 < bb.hi[3] && st == VN_OK; c3++) {
        for (int32_t c2 = bb.lo[2]; c2 < bb.hi[2] && st == VN_OK; c2++) {
            for (int32_t c1 = bb.lo[1]; c1 < bb.hi[1] && st == VN_OK; c1++) {
                int32_t c_rest[3] = {c1, c2, c3};
                int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
                st = vn_comb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step);
                if (st != VN_OK || c0_lo > c0_hi) continue;
                for (int32_t c0 = c0_lo; c0 <= c0_hi && st == VN_OK; c0 += c0_step) {
                    double lam[VN_NPHYS];
                    vn_bank_eval_lam(bank, c0, c1, c2, lam);
                    chunk.c[0][filled] = c0;
                    chunk.c[1][filled] = c1;
                    chunk.c[2][filled] = c2;
                    chunk.c[3][filled] = c3;
                    chunk.lam[0][filled] = lam[0];
                    chunk.lam[1][filled] = lam[1];
                    chunk.lam[2][filled] = lam[2];
                    filled++;
                    if (filled == chunk_cap) {
                        chunk.n = filled;
                        st = vn_coh_direct_list(spec, sp, &chunk, cstat, cnt);
                        for (int64_t i = 0; i < filled && st == VN_OK; i++) {
                            if (cstat[i] >= thr) {
                                vn_surv_rec r;
                                for (int d = 0; d < VN_NDIM; d++) r.c[d] = chunk.c[d][i];
                                for (int d = 0; d < VN_NPHYS; d++) r.lam[d] = chunk.lam[d][i];
                                r.stat = cstat[i];
                                r.aux = 0;
                                if (!vn_surv_vec_push(&surv, &r)) st = VN_ENOMEM;
                            }
                        }
                        filled = 0;
                    }
                }
            }
        }
    }
    if (filled > 0 && st == VN_OK) {
        chunk.n = filled;
        st = vn_coh_direct_list(spec, sp, &chunk, cstat, cnt);
        for (int64_t i = 0; i < filled && st == VN_OK; i++) {
            if (cstat[i] >= thr) {
                vn_surv_rec r;
                for (int d = 0; d < VN_NDIM; d++) r.c[d] = chunk.c[d][i];
                for (int d = 0; d < VN_NPHYS; d++) r.lam[d] = chunk.lam[d][i];
                r.stat = cstat[i];
                r.aux = 0;
                if (!vn_surv_vec_push(&surv, &r)) st = VN_ENOMEM;
            }
        }
    }

    vn_arena_release(arena, mark);
    if (st == VN_OK) st = vn_comb_finalize_survivors(out, arena, surv.data, surv.n, bank->shift_id);
    vn_surv_vec_free(&surv);
    return st;
}
