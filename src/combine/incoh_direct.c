/* SPDX-License-Identifier: GPL-3.0-or-later */
/* INCOH_DIRECT combiner: direct StackSlide sums (row, blk64, bcc, child_batch, auto).
 * AVX2/AVX-512 and scalar incoherent direct-sum kernels for Vernier's ABI. */
#include "combine_internal.h"
#include "../bank/bank_internal.h"
#include "incoh_s0k.h"

/* Fast column range using a precomputed vn__region (avoids per-column vn__region_make / vn__pad / vn__cover_Q). */
static inline vn_status incoh_column_fast(const vn_bank_tile *bank, const vn__region *reg, const vn_box *box,
                                          const vn_tile_geom *tile, const int32_t c_rest[3], int32_t *c0_lo,
                                          int32_t *c0_hi, int32_t *c0_step) {
    if (!reg) return vn_comb_column(bank, box, tile, c_rest, c0_lo, c0_hi, c0_step);
    *c0_step = vn__is_parity(bank->kind) ? 2 : 1;
    *c0_lo = 1;
    *c0_hi = 0;
    if (c_rest[2] != 0) return VN_OK;
    if (c_rest[0] < bank->lo[1] || c_rest[0] >= bank->hi[1] || c_rest[1] < bank->lo[2] || c_rest[1] >= bank->hi[2])
        return VN_OK;
    int64_t N1 = (int64_t)c_rest[0] + reg->nt[1], N2 = (int64_t)c_rest[1] + reg->nt[2], lo, hi;
    if (bank->kind == VN_BANK_A3STAR && ((N1 & 1) != (N2 & 1))) return VN_OK;
    if (vn__column_range(bank, reg, N1, N2, &lo, &hi)) {
        *c0_lo = (int32_t)(lo - reg->nt[0]);
        *c0_hi = (int32_t)(hi - reg->nt[0]);
    }
    return VN_OK;
}

/* Emit survivor helper for a frequency line (c1, c2, c3 fixed, c0 = lo0 + k). */
static inline int emit_line_surv(vn_surv_vec *sv, const vn_bank_tile *bank, int32_t c0, int32_t c1, int32_t c2,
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
static __attribute__((noinline)) int record_mask8_line(int mask, __m256 v, vn_surv_vec *sv, const vn_bank_tile *bank,
                                                       int32_t c0_base, int32_t c0_step, int32_t c1, int32_t c2,
                                                       int32_t c3) {
    float tmp[8];
    _mm256_storeu_ps(tmp, v);
    while (mask) {
        int b = __builtin_ctz(mask);
        if (!emit_line_surv(sv, bank, c0_base + b * c0_step, c1, c2, c3, tmp[b])) return 0;
        mask &= mask - 1;
    }
    return 1;
}
#endif

/* L1-tiled 8-segment batched sum + fused final threshold scan (q0 == 1, zero giant rowbuf, bit-identical). */
#define VN_INT_TILE    2048
#define VN_STRIDE_TILE 1024

static int sum_line_l1tiled(const float *const *ptrs, int32_t M_act, int32_t len, float thr, int use_avx2,
                            vn_surv_vec *sv, const vn_bank_tile *bank, int32_t c0_start, int32_t c0_step, int32_t c1,
                            int32_t c2, int32_t c3) {
#if VN_COMB_AVX2
    if (use_avx2) {
        const __m256 tv = _mm256_set1_ps(thr);
        if (M_act == 1) {
            /* Zero-copy direct AVX2 scan (eliminates memcpy for N=1 such as b1e08). */
            const float *p0 = ptrs[0];
            int32_t k = 0;
            for (; k + 32 <= len; k += 32) {
                __m256 v0 = _mm256_loadu_ps(p0 + k);
                __m256 v1 = _mm256_loadu_ps(p0 + k + 8);
                __m256 v2 = _mm256_loadu_ps(p0 + k + 16);
                __m256 v3 = _mm256_loadu_ps(p0 + k + 24);
                int m0 = _mm256_movemask_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ));
                int m1 = _mm256_movemask_ps(_mm256_cmp_ps(v1, tv, _CMP_GE_OQ));
                int m2 = _mm256_movemask_ps(_mm256_cmp_ps(v2, tv, _CMP_GE_OQ));
                int m3 = _mm256_movemask_ps(_mm256_cmp_ps(v3, tv, _CMP_GE_OQ));
                if (__builtin_expect((m0 | m1 | m2 | m3) != 0, 0)) {
                    if (m0 && !record_mask8_line(m0, v0, sv, bank, c0_start + k * c0_step,        c0_step, c1, c2, c3)) return 0;
                    if (m1 && !record_mask8_line(m1, v1, sv, bank, c0_start + (k + 8) * c0_step,  c0_step, c1, c2, c3)) return 0;
                    if (m2 && !record_mask8_line(m2, v2, sv, bank, c0_start + (k + 16) * c0_step, c0_step, c1, c2, c3)) return 0;
                    if (m3 && !record_mask8_line(m3, v3, sv, bank, c0_start + (k + 24) * c0_step, c0_step, c1, c2, c3)) return 0;
                }
            }
            for (; k + 8 <= len; k += 8) {
                __m256 v0 = _mm256_loadu_ps(p0 + k);
                int m0 = _mm256_movemask_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ));
                if (__builtin_expect(m0 != 0, 0)) {
                    if (!record_mask8_line(m0, v0, sv, bank, c0_start + k * c0_step, c0_step, c1, c2, c3)) return 0;
                }
            }
            for (; k < len; k++) {
                if (__builtin_expect(p0[k] >= thr, 0)) {
                    if (!emit_line_surv(sv, bank, c0_start + k * c0_step, c1, c2, c3, p0[k])) return 0;
                }
            }
            return 1;
        }

        float buf[VN_INT_TILE] __attribute__((aligned(64)));
        for (int32_t k0 = 0; k0 < len; k0 += VN_INT_TILE) {
            int32_t tlen = (len - k0 < VN_INT_TILE) ? (len - k0) : VN_INT_TILE;
            int32_t vlen = tlen & ~31;
            int32_t c0_tile = c0_start + k0 * c0_step;
            if (vlen > 0) {
                if (M_act <= 8) {
                    for (int32_t k = 0; k < vlen; k += 32) {
                        const float *p0 = ptrs[0] + k0 + k;
                        __m256 s0 = _mm256_loadu_ps(p0),      s1 = _mm256_loadu_ps(p0 + 8);
                        __m256 s2 = _mm256_loadu_ps(p0 + 16), s3 = _mm256_loadu_ps(p0 + 24);
                        for (int32_t r = 1; r < M_act; r++) {
                            const float *pr = ptrs[r] + k0 + k;
                            s0 = _mm256_add_ps(s0, _mm256_loadu_ps(pr));
                            s1 = _mm256_add_ps(s1, _mm256_loadu_ps(pr + 8));
                            s2 = _mm256_add_ps(s2, _mm256_loadu_ps(pr + 16));
                            s3 = _mm256_add_ps(s3, _mm256_loadu_ps(pr + 24));
                        }
                        __m256 any = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(s0, tv, _CMP_GE_OQ), _mm256_cmp_ps(s1, tv, _CMP_GE_OQ)),
                                                  _mm256_or_ps(_mm256_cmp_ps(s2, tv, _CMP_GE_OQ), _mm256_cmp_ps(s3, tv, _CMP_GE_OQ)));
                        if (__builtin_expect(_mm256_movemask_ps(any) != 0, 0)) {
                            int m0 = _mm256_movemask_ps(_mm256_cmp_ps(s0, tv, _CMP_GE_OQ));
                            int m1 = _mm256_movemask_ps(_mm256_cmp_ps(s1, tv, _CMP_GE_OQ));
                            int m2 = _mm256_movemask_ps(_mm256_cmp_ps(s2, tv, _CMP_GE_OQ));
                            int m3 = _mm256_movemask_ps(_mm256_cmp_ps(s3, tv, _CMP_GE_OQ));
                            if (m0 && !record_mask8_line(m0, s0, sv, bank, c0_tile + k * c0_step,        c0_step, c1, c2, c3)) return 0;
                            if (m1 && !record_mask8_line(m1, s1, sv, bank, c0_tile + (k + 8) * c0_step,  c0_step, c1, c2, c3)) return 0;
                            if (m2 && !record_mask8_line(m2, s2, sv, bank, c0_tile + (k + 16) * c0_step, c0_step, c1, c2, c3)) return 0;
                            if (m3 && !record_mask8_line(m3, s3, sv, bank, c0_tile + (k + 24) * c0_step, c0_step, c1, c2, c3)) return 0;
                        }
                    }
                } else {
                    const float *q0 = ptrs[0] + k0, *q1 = ptrs[1] + k0, *q2 = ptrs[2] + k0, *q3 = ptrs[3] + k0;
                    const float *q4 = ptrs[4] + k0, *q5 = ptrs[5] + k0, *q6 = ptrs[6] + k0, *q7 = ptrs[7] + k0;
                    for (int32_t k = 0; k < vlen; k += 32) {
                        __m256 s0 = _mm256_loadu_ps(q0 + k),      s1 = _mm256_loadu_ps(q0 + k + 8);
                        __m256 s2 = _mm256_loadu_ps(q0 + k + 16), s3 = _mm256_loadu_ps(q0 + k + 24);
                        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q1 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q1 + k + 8));
                        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q1 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q1 + k + 24));
                        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q2 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q2 + k + 8));
                        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q2 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q2 + k + 24));
                        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q3 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q3 + k + 8));
                        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q3 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q3 + k + 24));
                        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q4 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q4 + k + 8));
                        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q4 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q4 + k + 24));
                        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q5 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q5 + k + 8));
                        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q5 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q5 + k + 24));
                        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q6 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q6 + k + 8));
                        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q6 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q6 + k + 24));
                        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q7 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q7 + k + 8));
                        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q7 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q7 + k + 24));
                        _mm256_store_ps(buf + k, s0);      _mm256_store_ps(buf + k + 8, s1);
                        _mm256_store_ps(buf + k + 16, s2); _mm256_store_ps(buf + k + 24, s3);
                    }
                    int32_t m = 8;
                    for (; m + 8 < M_act; m += 8) {
                        const float *p0 = ptrs[m + 0] + k0, *p1 = ptrs[m + 1] + k0;
                        const float *p2 = ptrs[m + 2] + k0, *p3 = ptrs[m + 3] + k0;
                        const float *p4 = ptrs[m + 4] + k0, *p5 = ptrs[m + 5] + k0;
                        const float *p6 = ptrs[m + 6] + k0, *p7 = ptrs[m + 7] + k0;
                        for (int32_t k = 0; k < vlen; k += 32) {
                            __m256 s0 = _mm256_load_ps(buf + k),      s1 = _mm256_load_ps(buf + k + 8);
                            __m256 s2 = _mm256_load_ps(buf + k + 16), s3 = _mm256_load_ps(buf + k + 24);
                            s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p0 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p0 + k + 8));
                            s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p0 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p0 + k + 24));
                            s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p1 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p1 + k + 8));
                            s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p1 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p1 + k + 24));
                            s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p2 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p2 + k + 8));
                            s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p2 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p2 + k + 24));
                            s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p3 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p3 + k + 8));
                            s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p3 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p3 + k + 24));
                            s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p4 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p4 + k + 8));
                            s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p4 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p4 + k + 24));
                            s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p5 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p5 + k + 8));
                            s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p5 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p5 + k + 24));
                            s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p6 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p6 + k + 8));
                            s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p6 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p6 + k + 24));
                            s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p7 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p7 + k + 8));
                            s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p7 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p7 + k + 24));
                            _mm256_store_ps(buf + k, s0);      _mm256_store_ps(buf + k + 8, s1);
                            _mm256_store_ps(buf + k + 16, s2); _mm256_store_ps(buf + k + 24, s3);
                        }
                    }
                    int32_t rem = M_act - m;
                    const float *pr[8];
                    for (int32_t r = 0; r < rem; r++) pr[r] = ptrs[m + r] + k0;
                    for (int32_t k = 0; k < vlen; k += 32) {
                        __m256 s0 = _mm256_load_ps(buf + k),      s1 = _mm256_load_ps(buf + k + 8);
                        __m256 s2 = _mm256_load_ps(buf + k + 16), s3 = _mm256_load_ps(buf + k + 24);
                        for (int32_t r = 0; r < rem; r++) {
                            s0 = _mm256_add_ps(s0, _mm256_loadu_ps(pr[r] + k));
                            s1 = _mm256_add_ps(s1, _mm256_loadu_ps(pr[r] + k + 8));
                            s2 = _mm256_add_ps(s2, _mm256_loadu_ps(pr[r] + k + 16));
                            s3 = _mm256_add_ps(s3, _mm256_loadu_ps(pr[r] + k + 24));
                        }
                        __m256 any = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(s0, tv, _CMP_GE_OQ), _mm256_cmp_ps(s1, tv, _CMP_GE_OQ)),
                                                  _mm256_or_ps(_mm256_cmp_ps(s2, tv, _CMP_GE_OQ), _mm256_cmp_ps(s3, tv, _CMP_GE_OQ)));
                        if (__builtin_expect(_mm256_movemask_ps(any) != 0, 0)) {
                            int m0 = _mm256_movemask_ps(_mm256_cmp_ps(s0, tv, _CMP_GE_OQ));
                            int m1 = _mm256_movemask_ps(_mm256_cmp_ps(s1, tv, _CMP_GE_OQ));
                            int m2 = _mm256_movemask_ps(_mm256_cmp_ps(s2, tv, _CMP_GE_OQ));
                            int m3 = _mm256_movemask_ps(_mm256_cmp_ps(s3, tv, _CMP_GE_OQ));
                            if (m0 && !record_mask8_line(m0, s0, sv, bank, c0_tile + k * c0_step,        c0_step, c1, c2, c3)) return 0;
                            if (m1 && !record_mask8_line(m1, s1, sv, bank, c0_tile + (k + 8) * c0_step,  c0_step, c1, c2, c3)) return 0;
                            if (m2 && !record_mask8_line(m2, s2, sv, bank, c0_tile + (k + 16) * c0_step, c0_step, c1, c2, c3)) return 0;
                            if (m3 && !record_mask8_line(m3, s3, sv, bank, c0_tile + (k + 24) * c0_step, c0_step, c1, c2, c3)) return 0;
                        }
                    }
                }
            }
            int32_t k_tail = vlen;
            for (; k_tail + 8 <= tlen; k_tail += 8) {
                int32_t kk = k0 + k_tail;
                __m256 s = _mm256_loadu_ps(ptrs[0] + kk);
                for (int32_t m = 1; m < M_act; m++) s = _mm256_add_ps(s, _mm256_loadu_ps(ptrs[m] + kk));
                int m0 = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
                if (__builtin_expect(m0 != 0, 0)) {
                    if (!record_mask8_line(m0, s, sv, bank, c0_tile + k_tail * c0_step, c0_step, c1, c2, c3)) return 0;
                }
            }
            for (int32_t k = k_tail; k < tlen; k++) {
                float v = ptrs[0][k0 + k];
                for (int32_t m = 1; m < M_act; m++) v += ptrs[m][k0 + k];
                if (__builtin_expect(v >= thr, 0)) {
                    if (!emit_line_surv(sv, bank, c0_tile + k * c0_step, c1, c2, c3, v)) return 0;
                }
            }
        }
        return 1;
    }
#else
    (void)use_avx2;
#endif
    for (int32_t k = 0; k < len; k++) {
        float v = ptrs[0][k];
        for (int32_t m = 1; m < M_act; m++) v += ptrs[m][k];
        if (__builtin_expect(v >= thr, 0)) {
            if (!emit_line_surv(sv, bank, c0_start + k * c0_step, c1, c2, c3, v)) return 0;
        }
    }
    return 1;
}

/* Fused 2-line register-blocked 32-wide unit-stride sum (q0 == 1): 8 YMM accumulators (sa0..3, sb0..3),
 * zero buf[] traffic, single movemask per 64 templates, and shared L1D loads whenever pa[m] == pb[m] (EXACT). */
static __attribute__((noinline)) int sum_line2_blk32(const float *const *pa, const float *const *pb, int32_t M_act,
                                                     int32_t len, float thr, int use_avx2, vn_surv_vec *sv,
                                                     const vn_bank_tile *bank, int32_t c0_a, int32_t step_a,
                                                     int32_t c1_a, int32_t c0_b, int32_t step_b, int32_t c1_b,
                                                     int32_t c2, int32_t c3) {
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        const __m256 tv = _mm256_set1_ps(thr);
        for (; k + 32 <= len; k += 32) {
            const float *qa0 = pa[0] + k, *qb0 = pb[0] + k;
            __m256 sa0 = _mm256_loadu_ps(qa0),      sa1 = _mm256_loadu_ps(qa0 + 8);
            __m256 sa2 = _mm256_loadu_ps(qa0 + 16), sa3 = _mm256_loadu_ps(qa0 + 24);
            __m256 sb0, sb1, sb2, sb3;
            if (qa0 == qb0) {
                sb0 = sa0; sb1 = sa1; sb2 = sa2; sb3 = sa3;
            } else {
                sb0 = _mm256_loadu_ps(qb0);      sb1 = _mm256_loadu_ps(qb0 + 8);
                sb2 = _mm256_loadu_ps(qb0 + 16); sb3 = _mm256_loadu_ps(qb0 + 24);
            }
            for (int32_t m = 1; m < M_act; m++) {
                const float *qa = pa[m] + k, *qb = pb[m] + k;
                if (qa == qb) {
                    __m256 v0 = _mm256_loadu_ps(qa),      v1 = _mm256_loadu_ps(qa + 8);
                    __m256 v2 = _mm256_loadu_ps(qa + 16), v3 = _mm256_loadu_ps(qa + 24);
                    sa0 = _mm256_add_ps(sa0, v0); sb0 = _mm256_add_ps(sb0, v0);
                    sa1 = _mm256_add_ps(sa1, v1); sb1 = _mm256_add_ps(sb1, v1);
                    sa2 = _mm256_add_ps(sa2, v2); sb2 = _mm256_add_ps(sb2, v2);
                    sa3 = _mm256_add_ps(sa3, v3); sb3 = _mm256_add_ps(sb3, v3);
                } else {
                    sa0 = _mm256_add_ps(sa0, _mm256_loadu_ps(qa));      sb0 = _mm256_add_ps(sb0, _mm256_loadu_ps(qb));
                    sa1 = _mm256_add_ps(sa1, _mm256_loadu_ps(qa + 8));  sb1 = _mm256_add_ps(sb1, _mm256_loadu_ps(qb + 8));
                    sa2 = _mm256_add_ps(sa2, _mm256_loadu_ps(qa + 16)); sb2 = _mm256_add_ps(sb2, _mm256_loadu_ps(qb + 16));
                    sa3 = _mm256_add_ps(sa3, _mm256_loadu_ps(qa + 24)); sb3 = _mm256_add_ps(sb3, _mm256_loadu_ps(qb + 24));
                }
            }
            __m256 anyA = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(sa0, tv, _CMP_GE_OQ), _mm256_cmp_ps(sa1, tv, _CMP_GE_OQ)),
                                       _mm256_or_ps(_mm256_cmp_ps(sa2, tv, _CMP_GE_OQ), _mm256_cmp_ps(sa3, tv, _CMP_GE_OQ)));
            __m256 anyB = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(sb0, tv, _CMP_GE_OQ), _mm256_cmp_ps(sb1, tv, _CMP_GE_OQ)),
                                       _mm256_or_ps(_mm256_cmp_ps(sb2, tv, _CMP_GE_OQ), _mm256_cmp_ps(sb3, tv, _CMP_GE_OQ)));
            if (__builtin_expect(_mm256_movemask_ps(_mm256_or_ps(anyA, anyB)) != 0, 0)) {
                int ma0 = _mm256_movemask_ps(_mm256_cmp_ps(sa0, tv, _CMP_GE_OQ));
                int ma1 = _mm256_movemask_ps(_mm256_cmp_ps(sa1, tv, _CMP_GE_OQ));
                int ma2 = _mm256_movemask_ps(_mm256_cmp_ps(sa2, tv, _CMP_GE_OQ));
                int ma3 = _mm256_movemask_ps(_mm256_cmp_ps(sa3, tv, _CMP_GE_OQ));
                int mb0 = _mm256_movemask_ps(_mm256_cmp_ps(sb0, tv, _CMP_GE_OQ));
                int mb1 = _mm256_movemask_ps(_mm256_cmp_ps(sb1, tv, _CMP_GE_OQ));
                int mb2 = _mm256_movemask_ps(_mm256_cmp_ps(sb2, tv, _CMP_GE_OQ));
                int mb3 = _mm256_movemask_ps(_mm256_cmp_ps(sb3, tv, _CMP_GE_OQ));
                if (ma0 && !record_mask8_line(ma0, sa0, sv, bank, c0_a + k * step_a,        step_a, c1_a, c2, c3)) return 0;
                if (ma1 && !record_mask8_line(ma1, sa1, sv, bank, c0_a + (k + 8) * step_a,  step_a, c1_a, c2, c3)) return 0;
                if (ma2 && !record_mask8_line(ma2, sa2, sv, bank, c0_a + (k + 16) * step_a, step_a, c1_a, c2, c3)) return 0;
                if (ma3 && !record_mask8_line(ma3, sa3, sv, bank, c0_a + (k + 24) * step_a, step_a, c1_a, c2, c3)) return 0;
                if (mb0 && !record_mask8_line(mb0, sb0, sv, bank, c0_b + k * step_b,        step_b, c1_b, c2, c3)) return 0;
                if (mb1 && !record_mask8_line(mb1, sb1, sv, bank, c0_b + (k + 8) * step_b,  step_b, c1_b, c2, c3)) return 0;
                if (mb2 && !record_mask8_line(mb2, sb2, sv, bank, c0_b + (k + 16) * step_b, step_b, c1_b, c2, c3)) return 0;
                if (mb3 && !record_mask8_line(mb3, sb3, sv, bank, c0_b + (k + 24) * step_b, step_b, c1_b, c2, c3)) return 0;
            }
        }
        for (; k + 8 <= len; k += 8) {
            __m256 sa0 = _mm256_loadu_ps(pa[0] + k);
            __m256 sb0 = _mm256_loadu_ps(pb[0] + k);
            for (int32_t m = 1; m < M_act; m++) {
                sa0 = _mm256_add_ps(sa0, _mm256_loadu_ps(pa[m] + k));
                sb0 = _mm256_add_ps(sb0, _mm256_loadu_ps(pb[m] + k));
            }
            int ma0 = _mm256_movemask_ps(_mm256_cmp_ps(sa0, tv, _CMP_GE_OQ));
            int mb0 = _mm256_movemask_ps(_mm256_cmp_ps(sb0, tv, _CMP_GE_OQ));
            if (__builtin_expect((ma0 | mb0) != 0, 0)) {
                if (ma0 && !record_mask8_line(ma0, sa0, sv, bank, c0_a + k * step_a, step_a, c1_a, c2, c3)) return 0;
                if (mb0 && !record_mask8_line(mb0, sb0, sv, bank, c0_b + k * step_b, step_b, c1_b, c2, c3)) return 0;
            }
        }
    }
#else
    (void)use_avx2;
#endif
    for (; k < len; k++) {
        float va = pa[0][k], vb = pb[0][k];
        for (int32_t m = 1; m < M_act; m++) {
            va += pa[m][k];
            vb += pb[m][k];
        }
        if (__builtin_expect(va >= thr, 0)) {
            if (!emit_line_surv(sv, bank, c0_a + k * step_a, c1_a, c2, c3, va)) return 0;
        }
        if (__builtin_expect(vb >= thr, 0)) {
            if (!emit_line_surv(sv, bank, c0_b + k * step_b, c1_b, c2, c3, vb)) return 0;
        }
    }
    return 1;
}

/* Register-blocked 64-wide sum + fused single-movemask threshold scan over [0, len) with unit f-stride (zero RAM writes). */
static __attribute__((noinline)) int sum_line_blk64(const float *const *ptrs, int32_t M_act, int32_t len, float thr,
                                                    int use_avx2, vn_surv_vec *sv, const vn_bank_tile *bank,
                                                    int32_t c0_start, int32_t c0_step, int32_t c1, int32_t c2,
                                                    int32_t c3) {
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        const __m256 tv = _mm256_set1_ps(thr);
        for (; k + 64 <= len; k += 64) {
            const float *p0 = ptrs[0] + k;
            __m256 a0 = _mm256_loadu_ps(p0),      a1 = _mm256_loadu_ps(p0 + 8);
            __m256 a2 = _mm256_loadu_ps(p0 + 16), a3 = _mm256_loadu_ps(p0 + 24);
            __m256 a4 = _mm256_loadu_ps(p0 + 32), a5 = _mm256_loadu_ps(p0 + 40);
            __m256 a6 = _mm256_loadu_ps(p0 + 48), a7 = _mm256_loadu_ps(p0 + 56);
            for (int32_t m = 1; m < M_act; m++) {
                const float *pm = ptrs[m] + k;
                a0 = _mm256_add_ps(a0, _mm256_loadu_ps(pm));
                a1 = _mm256_add_ps(a1, _mm256_loadu_ps(pm + 8));
                a2 = _mm256_add_ps(a2, _mm256_loadu_ps(pm + 16));
                a3 = _mm256_add_ps(a3, _mm256_loadu_ps(pm + 24));
                a4 = _mm256_add_ps(a4, _mm256_loadu_ps(pm + 32));
                a5 = _mm256_add_ps(a5, _mm256_loadu_ps(pm + 40));
                a6 = _mm256_add_ps(a6, _mm256_loadu_ps(pm + 48));
                a7 = _mm256_add_ps(a7, _mm256_loadu_ps(pm + 56));
            }
            __m256 any0 = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(a0, tv, _CMP_GE_OQ), _mm256_cmp_ps(a1, tv, _CMP_GE_OQ)),
                                       _mm256_or_ps(_mm256_cmp_ps(a2, tv, _CMP_GE_OQ), _mm256_cmp_ps(a3, tv, _CMP_GE_OQ)));
            __m256 any1 = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(a4, tv, _CMP_GE_OQ), _mm256_cmp_ps(a5, tv, _CMP_GE_OQ)),
                                       _mm256_or_ps(_mm256_cmp_ps(a6, tv, _CMP_GE_OQ), _mm256_cmp_ps(a7, tv, _CMP_GE_OQ)));
            if (__builtin_expect(_mm256_movemask_ps(_mm256_or_ps(any0, any1)) != 0, 0)) {
                int m0 = _mm256_movemask_ps(_mm256_cmp_ps(a0, tv, _CMP_GE_OQ));
                int m1 = _mm256_movemask_ps(_mm256_cmp_ps(a1, tv, _CMP_GE_OQ));
                int m2 = _mm256_movemask_ps(_mm256_cmp_ps(a2, tv, _CMP_GE_OQ));
                int m3 = _mm256_movemask_ps(_mm256_cmp_ps(a3, tv, _CMP_GE_OQ));
                int m4 = _mm256_movemask_ps(_mm256_cmp_ps(a4, tv, _CMP_GE_OQ));
                int m5 = _mm256_movemask_ps(_mm256_cmp_ps(a5, tv, _CMP_GE_OQ));
                int m6 = _mm256_movemask_ps(_mm256_cmp_ps(a6, tv, _CMP_GE_OQ));
                int m7 = _mm256_movemask_ps(_mm256_cmp_ps(a7, tv, _CMP_GE_OQ));
                if (m0 && !record_mask8_line(m0, a0, sv, bank, c0_start + k * c0_step,        c0_step, c1, c2, c3)) return 0;
                if (m1 && !record_mask8_line(m1, a1, sv, bank, c0_start + (k + 8) * c0_step,  c0_step, c1, c2, c3)) return 0;
                if (m2 && !record_mask8_line(m2, a2, sv, bank, c0_start + (k + 16) * c0_step, c0_step, c1, c2, c3)) return 0;
                if (m3 && !record_mask8_line(m3, a3, sv, bank, c0_start + (k + 24) * c0_step, c0_step, c1, c2, c3)) return 0;
                if (m4 && !record_mask8_line(m4, a4, sv, bank, c0_start + (k + 32) * c0_step, c0_step, c1, c2, c3)) return 0;
                if (m5 && !record_mask8_line(m5, a5, sv, bank, c0_start + (k + 40) * c0_step, c0_step, c1, c2, c3)) return 0;
                if (m6 && !record_mask8_line(m6, a6, sv, bank, c0_start + (k + 48) * c0_step, c0_step, c1, c2, c3)) return 0;
                if (m7 && !record_mask8_line(m7, a7, sv, bank, c0_start + (k + 56) * c0_step, c0_step, c1, c2, c3)) return 0;
            }
        }
        for (; k + 8 <= len; k += 8) {
            __m256 a0 = _mm256_loadu_ps(ptrs[0] + k);
            for (int32_t m = 1; m < M_act; m++) a0 = _mm256_add_ps(a0, _mm256_loadu_ps(ptrs[m] + k));
            int m0 = _mm256_movemask_ps(_mm256_cmp_ps(a0, tv, _CMP_GE_OQ));
            if (__builtin_expect(m0 != 0, 0)) {
                if (!record_mask8_line(m0, a0, sv, bank, c0_start + k * c0_step, c0_step, c1, c2, c3)) return 0;
            }
        }
    }
#else
    (void)use_avx2;
#endif
    for (; k < len; k++) {
        float v = ptrs[0][k];
        for (int32_t m = 1; m < M_act; m++) v += ptrs[m][k];
        if (__builtin_expect(v >= thr, 0)) {
            if (!emit_line_surv(sv, bank, c0_start + k * c0_step, c1, c2, c3, v)) return 0;
        }
    }
    return 1;
}

#if VN_COMB_AVX2
static inline void pf_row_l2(const float *p, int32_t span) {
    for (int32_t k = 0; k <= span; k += 16) {
        _mm_prefetch((const char *)(p + k), _MM_HINT_T1);
    }
}

/* Permuted-lane strided loads: accumulate all M_act segments in permuted lane order with ZERO
 * cross-lane permutes in the inner loop, and only permute back on the rare threshold hit (mask != 0)!
 *   q0=2: shuffle_ps(a, b, 0x88) -> lanes [0, 2, 8, 10, 4, 6, 12, 14] (1 shuffle, 0 permutes!)
 *   q0=3: blend(blend(v0, v1, 0x92), v2, 0x24) -> lanes [0, 9, 18, 3, 12, 21, 6, 15] (2 blends, 0 permutes!) */
static inline __m256 load8_q2_perm_avx2(const float *p) {
    return _mm256_shuffle_ps(_mm256_loadu_ps(p), _mm256_loadu_ps(p + 8), _MM_SHUFFLE(2, 0, 2, 0));
}

static inline __m256 unperm_q2_avx2(__m256 s) {
    return _mm256_castpd_ps(_mm256_permute4x64_pd(_mm256_castps_pd(s), _MM_SHUFFLE(3, 1, 2, 0)));
}

static inline __m256 load8_q3_perm_avx2(const float *p) {
    __m256 m01 = _mm256_blend_ps(_mm256_loadu_ps(p), _mm256_loadu_ps(p + 8), 0x92);
    return _mm256_blend_ps(m01, _mm256_loadu_ps(p + 16), 0x24);
}

static inline __m256 unperm_q3_avx2(__m256 s) {
    const __m256i p3 = _mm256_setr_epi32(0, 3, 6, 1, 4, 7, 2, 5);
    return _mm256_permutevar8x32_ps(s, p3);
}

static __attribute__((noinline)) void strided_q2_4_init(const float *p0, const float *p1, const float *p2,
                                                        const float *p3, int32_t vlen, float *buf) {
    const int32_t vlen32 = vlen & ~31;
    for (int32_t j = 0; j < vlen32; j += 32) {
        int64_t o = (int64_t)j * 2;
        __m256 s0 = load8_q2_perm_avx2(p0 + o),      s1 = load8_q2_perm_avx2(p0 + o + 16);
        __m256 s2 = load8_q2_perm_avx2(p0 + o + 32), s3 = load8_q2_perm_avx2(p0 + o + 48);
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p1 + o));      s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p1 + o + 16));
        s2 = _mm256_add_ps(s2, load8_q2_perm_avx2(p1 + o + 32)); s3 = _mm256_add_ps(s3, load8_q2_perm_avx2(p1 + o + 48));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p2 + o));      s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p2 + o + 16));
        s2 = _mm256_add_ps(s2, load8_q2_perm_avx2(p2 + o + 32)); s3 = _mm256_add_ps(s3, load8_q2_perm_avx2(p2 + o + 48));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p3 + o));      s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p3 + o + 16));
        s2 = _mm256_add_ps(s2, load8_q2_perm_avx2(p3 + o + 32)); s3 = _mm256_add_ps(s3, load8_q2_perm_avx2(p3 + o + 48));
        _mm256_store_ps(buf + j, s0);      _mm256_store_ps(buf + j + 8, s1);
        _mm256_store_ps(buf + j + 16, s2); _mm256_store_ps(buf + j + 24, s3);
    }
    for (int32_t j = vlen32; j < vlen; j += 8) {
        int64_t o = (int64_t)j * 2;
        __m256 s = load8_q2_perm_avx2(p0 + o);
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p1 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p2 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p3 + o));
        _mm256_store_ps(buf + j, s);
    }
}

static __attribute__((noinline)) void strided_q2_4_accum(const float *p0, const float *p1, const float *p2,
                                                         const float *p3, int32_t vlen, float *buf) {
    const int32_t vlen32 = vlen & ~31;
    for (int32_t j = 0; j < vlen32; j += 32) {
        int64_t o = (int64_t)j * 2;
        __m256 s0 = _mm256_load_ps(buf + j),      s1 = _mm256_load_ps(buf + j + 8);
        __m256 s2 = _mm256_load_ps(buf + j + 16), s3 = _mm256_load_ps(buf + j + 24);
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p0 + o));      s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p0 + o + 16));
        s2 = _mm256_add_ps(s2, load8_q2_perm_avx2(p0 + o + 32)); s3 = _mm256_add_ps(s3, load8_q2_perm_avx2(p0 + o + 48));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p1 + o));      s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p1 + o + 16));
        s2 = _mm256_add_ps(s2, load8_q2_perm_avx2(p1 + o + 32)); s3 = _mm256_add_ps(s3, load8_q2_perm_avx2(p1 + o + 48));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p2 + o));      s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p2 + o + 16));
        s2 = _mm256_add_ps(s2, load8_q2_perm_avx2(p2 + o + 32)); s3 = _mm256_add_ps(s3, load8_q2_perm_avx2(p2 + o + 48));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p3 + o));      s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p3 + o + 16));
        s2 = _mm256_add_ps(s2, load8_q2_perm_avx2(p3 + o + 32)); s3 = _mm256_add_ps(s3, load8_q2_perm_avx2(p3 + o + 48));
        _mm256_store_ps(buf + j, s0);      _mm256_store_ps(buf + j + 8, s1);
        _mm256_store_ps(buf + j + 16, s2); _mm256_store_ps(buf + j + 24, s3);
    }
    for (int32_t j = vlen32; j < vlen; j += 8) {
        int64_t o = (int64_t)j * 2;
        __m256 s = _mm256_load_ps(buf + j);
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p0 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p1 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p2 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p3 + o));
        _mm256_store_ps(buf + j, s);
    }
}

static __attribute__((noinline)) void strided_q3_4_init(const float *p0, const float *p1, const float *p2,
                                                        const float *p3, int32_t vlen, float *buf) {
    const int32_t vlen32 = vlen & ~31;
    for (int32_t j = 0; j < vlen32; j += 32) {
        int64_t o = (int64_t)j * 3;
        __m256 s0 = load8_q3_perm_avx2(p0 + o),      s1 = load8_q3_perm_avx2(p0 + o + 24);
        __m256 s2 = load8_q3_perm_avx2(p0 + o + 48), s3 = load8_q3_perm_avx2(p0 + o + 72);
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p1 + o));      s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p1 + o + 24));
        s2 = _mm256_add_ps(s2, load8_q3_perm_avx2(p1 + o + 48)); s3 = _mm256_add_ps(s3, load8_q3_perm_avx2(p1 + o + 72));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p2 + o));      s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p2 + o + 24));
        s2 = _mm256_add_ps(s2, load8_q3_perm_avx2(p2 + o + 48)); s3 = _mm256_add_ps(s3, load8_q3_perm_avx2(p2 + o + 72));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p3 + o));      s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p3 + o + 24));
        s2 = _mm256_add_ps(s2, load8_q3_perm_avx2(p3 + o + 48)); s3 = _mm256_add_ps(s3, load8_q3_perm_avx2(p3 + o + 72));
        _mm256_store_ps(buf + j, s0);      _mm256_store_ps(buf + j + 8, s1);
        _mm256_store_ps(buf + j + 16, s2); _mm256_store_ps(buf + j + 24, s3);
    }
    for (int32_t j = vlen32; j < vlen; j += 8) {
        int64_t o = (int64_t)j * 3;
        __m256 s = load8_q3_perm_avx2(p0 + o);
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p1 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p2 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p3 + o));
        _mm256_store_ps(buf + j, s);
    }
}

static __attribute__((noinline)) void strided_q3_4_accum(const float *p0, const float *p1, const float *p2,
                                                         const float *p3, int32_t vlen, float *buf) {
    const int32_t vlen32 = vlen & ~31;
    for (int32_t j = 0; j < vlen32; j += 32) {
        int64_t o = (int64_t)j * 3;
        __m256 s0 = _mm256_load_ps(buf + j),      s1 = _mm256_load_ps(buf + j + 8);
        __m256 s2 = _mm256_load_ps(buf + j + 16), s3 = _mm256_load_ps(buf + j + 24);
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p0 + o));      s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p0 + o + 24));
        s2 = _mm256_add_ps(s2, load8_q3_perm_avx2(p0 + o + 48)); s3 = _mm256_add_ps(s3, load8_q3_perm_avx2(p0 + o + 72));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p1 + o));      s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p1 + o + 24));
        s2 = _mm256_add_ps(s2, load8_q3_perm_avx2(p1 + o + 48)); s3 = _mm256_add_ps(s3, load8_q3_perm_avx2(p1 + o + 72));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p2 + o));      s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p2 + o + 24));
        s2 = _mm256_add_ps(s2, load8_q3_perm_avx2(p2 + o + 48)); s3 = _mm256_add_ps(s3, load8_q3_perm_avx2(p2 + o + 72));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p3 + o));      s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p3 + o + 24));
        s2 = _mm256_add_ps(s2, load8_q3_perm_avx2(p3 + o + 48)); s3 = _mm256_add_ps(s3, load8_q3_perm_avx2(p3 + o + 72));
        _mm256_store_ps(buf + j, s0);      _mm256_store_ps(buf + j + 8, s1);
        _mm256_store_ps(buf + j + 16, s2); _mm256_store_ps(buf + j + 24, s3);
    }
    for (int32_t j = vlen32; j < vlen; j += 8) {
        int64_t o = (int64_t)j * 3;
        __m256 s = _mm256_load_ps(buf + j);
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p0 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p1 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p2 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p3 + o));
        _mm256_store_ps(buf + j, s);
    }
}

static __attribute__((noinline)) void strided_q2_8_init(const float *p0, const float *p1, const float *p2,
                                                        const float *p3, const float *p4, const float *p5,
                                                        const float *p6, const float *p7, int32_t vlen, float *buf) {
    const int32_t vlen16 = vlen & ~15;
    for (int32_t j = 0; j < vlen16; j += 16) {
        int64_t o = (int64_t)j * 2;
        __m256 s0 = load8_q2_perm_avx2(p0 + o), s1 = load8_q2_perm_avx2(p0 + o + 16);
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p1 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p1 + o + 16));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p2 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p2 + o + 16));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p3 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p3 + o + 16));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p4 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p4 + o + 16));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p5 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p5 + o + 16));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p6 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p6 + o + 16));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p7 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p7 + o + 16));
        _mm256_store_ps(buf + j, s0);
        _mm256_store_ps(buf + j + 8, s1);
    }
    if (vlen16 < vlen) {
        int64_t o = (int64_t)vlen16 * 2;
        __m256 s = load8_q2_perm_avx2(p0 + o);
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p1 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p2 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p3 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p4 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p5 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p6 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p7 + o));
        _mm256_store_ps(buf + vlen16, s);
    }
}

static __attribute__((noinline)) void strided_q3_8_init(const float *p0, const float *p1, const float *p2,
                                                        const float *p3, const float *p4, const float *p5,
                                                        const float *p6, const float *p7, int32_t vlen, float *buf) {
    const int32_t vlen16 = vlen & ~15;
    for (int32_t j = 0; j < vlen16; j += 16) {
        int64_t o = (int64_t)j * 3;
        __m256 s0 = load8_q3_perm_avx2(p0 + o), s1 = load8_q3_perm_avx2(p0 + o + 24);
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p1 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p1 + o + 24));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p2 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p2 + o + 24));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p3 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p3 + o + 24));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p4 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p4 + o + 24));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p5 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p5 + o + 24));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p6 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p6 + o + 24));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p7 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p7 + o + 24));
        _mm256_store_ps(buf + j, s0);
        _mm256_store_ps(buf + j + 8, s1);
    }
    if (vlen16 < vlen) {
        int64_t o = (int64_t)vlen16 * 3;
        __m256 s = load8_q3_perm_avx2(p0 + o);
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p1 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p2 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p3 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p4 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p5 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p6 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p7 + o));
        _mm256_store_ps(buf + vlen16, s);
    }
}

static __attribute__((noinline)) void strided_q2_8_accum(const float *p0, const float *p1, const float *p2,
                                                         const float *p3, const float *p4, const float *p5,
                                                         const float *p6, const float *p7, int32_t vlen, float *buf) {
    const int32_t vlen16 = vlen & ~15;
    for (int32_t j = 0; j < vlen16; j += 16) {
        int64_t o = (int64_t)j * 2;
        __m256 s0 = _mm256_load_ps(buf + j), s1 = _mm256_load_ps(buf + j + 8);
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p0 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p0 + o + 16));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p1 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p1 + o + 16));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p2 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p2 + o + 16));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p3 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p3 + o + 16));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p4 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p4 + o + 16));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p5 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p5 + o + 16));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p6 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p6 + o + 16));
        s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p7 + o)); s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p7 + o + 16));
        _mm256_store_ps(buf + j, s0);
        _mm256_store_ps(buf + j + 8, s1);
    }
    if (vlen16 < vlen) {
        int64_t o = (int64_t)vlen16 * 2;
        __m256 s = _mm256_load_ps(buf + vlen16);
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p0 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p1 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p2 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p3 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p4 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p5 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p6 + o));
        s = _mm256_add_ps(s, load8_q2_perm_avx2(p7 + o));
        _mm256_store_ps(buf + vlen16, s);
    }
}

static __attribute__((noinline)) void strided_q3_8_accum(const float *p0, const float *p1, const float *p2,
                                                         const float *p3, const float *p4, const float *p5,
                                                         const float *p6, const float *p7, int32_t vlen, float *buf) {
    const int32_t vlen16 = vlen & ~15;
    for (int32_t j = 0; j < vlen16; j += 16) {
        int64_t o = (int64_t)j * 3;
        __m256 s0 = _mm256_load_ps(buf + j), s1 = _mm256_load_ps(buf + j + 8);
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p0 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p0 + o + 24));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p1 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p1 + o + 24));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p2 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p2 + o + 24));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p3 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p3 + o + 24));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p4 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p4 + o + 24));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p5 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p5 + o + 24));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p6 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p6 + o + 24));
        s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p7 + o)); s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p7 + o + 24));
        _mm256_store_ps(buf + j, s0);
        _mm256_store_ps(buf + j + 8, s1);
    }
    if (vlen16 < vlen) {
        int64_t o = (int64_t)vlen16 * 3;
        __m256 s = _mm256_load_ps(buf + vlen16);
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p0 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p1 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p2 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p3 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p4 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p5 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p6 + o));
        s = _mm256_add_ps(s, load8_q3_perm_avx2(p7 + o));
        _mm256_store_ps(buf + vlen16, s);
    }
}

/* L1D-resident m-outer / line-inner multi-line unit-stride sum (q0 == 1, tile <= 256, M_act > 8):
 * shares each 8-segment batch across up to 8 c1 lines in L1d (8 KB bufs + 8 KB segment rows = 16 KB). */
static __attribute__((noinline)) void q1_8_init(const float *p0, const float *p1, const float *p2, const float *p3,
                                                const float *p4, const float *p5, const float *p6, const float *p7,
                                                int32_t vlen, float *buf) {
    const int32_t vlen32 = vlen & ~31;
    for (int32_t j = 0; j < vlen32; j += 32) {
        __m256 s0 = _mm256_loadu_ps(p0 + j),      s1 = _mm256_loadu_ps(p0 + j + 8);
        __m256 s2 = _mm256_loadu_ps(p0 + j + 16), s3 = _mm256_loadu_ps(p0 + j + 24);
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p1 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p1 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p1 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p1 + j + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p2 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p2 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p2 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p2 + j + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p3 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p3 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p3 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p3 + j + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p4 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p4 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p4 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p4 + j + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p5 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p5 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p5 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p5 + j + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p6 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p6 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p6 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p6 + j + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p7 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p7 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p7 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p7 + j + 24));
        _mm256_store_ps(buf + j, s0);      _mm256_store_ps(buf + j + 8, s1);
        _mm256_store_ps(buf + j + 16, s2); _mm256_store_ps(buf + j + 24, s3);
    }
    for (int32_t j = vlen32; j < vlen; j += 8) {
        __m256 s = _mm256_loadu_ps(p0 + j);
        s = _mm256_add_ps(s, _mm256_loadu_ps(p1 + j));
        s = _mm256_add_ps(s, _mm256_loadu_ps(p2 + j));
        s = _mm256_add_ps(s, _mm256_loadu_ps(p3 + j));
        s = _mm256_add_ps(s, _mm256_loadu_ps(p4 + j));
        s = _mm256_add_ps(s, _mm256_loadu_ps(p5 + j));
        s = _mm256_add_ps(s, _mm256_loadu_ps(p6 + j));
        s = _mm256_add_ps(s, _mm256_loadu_ps(p7 + j));
        _mm256_store_ps(buf + j, s);
    }
}

static __attribute__((noinline)) void q1_8_accum(const float *p0, const float *p1, const float *p2, const float *p3,
                                                 const float *p4, const float *p5, const float *p6, const float *p7,
                                                 int32_t vlen, float *buf) {
    const int32_t vlen32 = vlen & ~31;
    for (int32_t j = 0; j < vlen32; j += 32) {
        __m256 s0 = _mm256_load_ps(buf + j),      s1 = _mm256_load_ps(buf + j + 8);
        __m256 s2 = _mm256_load_ps(buf + j + 16), s3 = _mm256_load_ps(buf + j + 24);
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p0 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p0 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p0 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p0 + j + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p1 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p1 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p1 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p1 + j + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p2 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p2 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p2 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p2 + j + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p3 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p3 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p3 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p3 + j + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p4 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p4 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p4 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p4 + j + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p5 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p5 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p5 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p5 + j + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p6 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p6 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p6 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p6 + j + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p7 + j));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p7 + j + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p7 + j + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p7 + j + 24));
        _mm256_store_ps(buf + j, s0);      _mm256_store_ps(buf + j + 8, s1);
        _mm256_store_ps(buf + j + 16, s2); _mm256_store_ps(buf + j + 24, s3);
    }
    for (int32_t j = vlen32; j < vlen; j += 8) {
        __m256 s = _mm256_load_ps(buf + j);
        s = _mm256_add_ps(s, _mm256_loadu_ps(p0 + j));
        s = _mm256_add_ps(s, _mm256_loadu_ps(p1 + j));
        s = _mm256_add_ps(s, _mm256_loadu_ps(p2 + j));
        s = _mm256_add_ps(s, _mm256_loadu_ps(p3 + j));
        s = _mm256_add_ps(s, _mm256_loadu_ps(p4 + j));
        s = _mm256_add_ps(s, _mm256_loadu_ps(p5 + j));
        s = _mm256_add_ps(s, _mm256_loadu_ps(p6 + j));
        s = _mm256_add_ps(s, _mm256_loadu_ps(p7 + j));
        _mm256_store_ps(buf + j, s);
    }
}

static int sum_lines_q1_avx2(const float *const *rows_blk, const int64_t *boffs_blk, const int64_t *max_bo_v,
                             int64_t row_len, int32_t M_act, int32_t n_act, const int *b_idx, const int64_t *ka_v,
                             const int32_t *tlen_v, const int32_t *c0_lo_v, const int32_t *c0_step_v,
                             int32_t c1_start, int32_t c1_inc, float thr, vn_surv_vec *sv, const vn_bank_tile *bank,
                             int32_t c2, int32_t c3) {
    if (n_act <= 0) return 1;
    float bufs[8][256] __attribute__((aligned(64)));
    int32_t vlen_v[8], last_rem_v[8];
    for (int32_t i = 0; i < n_act; i++) {
        int32_t tl = tlen_v[i];
        int32_t vup = (tl + 7) & ~7;
        int b = b_idx[i];
        if (vup > 0 && vup <= 256 && max_bo_v[b] + ka_v[i] + (int64_t)vup <= row_len) {
            vlen_v[i] = vup;
            last_rem_v[i] = tl - (vup - 8);
        } else {
            vlen_v[i] = tl & ~7;
            last_rem_v[i] = 8;
        }
    }

    for (int32_t i = 0; i < n_act; i++) {
        int32_t vlen = vlen_v[i];
        if (vlen <= 0) continue;
        int b = b_idx[i];
        const float *const *rows = rows_blk + (size_t)b * (size_t)M_act;
        const int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
        int64_t off0 = ka_v[i];
        q1_8_init(rows[0] + boffs[0] + off0, rows[1] + boffs[1] + off0,
                  rows[2] + boffs[2] + off0, rows[3] + boffs[3] + off0,
                  rows[4] + boffs[4] + off0, rows[5] + boffs[5] + off0,
                  rows[6] + boffs[6] + off0, rows[7] + boffs[7] + off0, vlen, bufs[i]);
    }
    int32_t m = 8;
    for (; m + 8 < M_act; m += 8) {
        for (int32_t i = 0; i < n_act; i++) {
            int32_t vlen = vlen_v[i];
            if (vlen <= 0) continue;
            int b = b_idx[i];
            const float *const *rows = rows_blk + (size_t)b * (size_t)M_act;
            const int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
            int64_t off0 = ka_v[i];
            q1_8_accum(rows[m + 0] + boffs[m + 0] + off0, rows[m + 1] + boffs[m + 1] + off0,
                       rows[m + 2] + boffs[m + 2] + off0, rows[m + 3] + boffs[m + 3] + off0,
                       rows[m + 4] + boffs[m + 4] + off0, rows[m + 5] + boffs[m + 5] + off0,
                       rows[m + 6] + boffs[m + 6] + off0, rows[m + 7] + boffs[m + 7] + off0, vlen, bufs[i]);
        }
    }
    const __m256 tv = _mm256_set1_ps(thr);
    int32_t rem = M_act - m;
    for (int32_t i = 0; i < n_act; i++) {
        int b = b_idx[i];
        const float *const *rows = rows_blk + (size_t)b * (size_t)M_act;
        const int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
        int64_t off0 = ka_v[i];
        int32_t c0_tile = c0_lo_v[b] + (int32_t)ka_v[i] * c0_step_v[b];
        int32_t c0_step = c0_step_v[b];
        int32_t c1 = c1_start + b * c1_inc;
        int32_t vlen = vlen_v[i];
        int32_t lrem = last_rem_v[i];
        int32_t full_vlen = (lrem == 8) ? vlen : (vlen - 8);
        if (vlen > 0) {
            const float *pr[8];
            for (int32_t r = 0; r < rem; r++) pr[r] = rows[m + r] + boffs[m + r] + off0;
            int32_t vlen32 = full_vlen & ~31;
            for (int32_t j = 0; j < vlen32; j += 32) {
                __m256 s0 = _mm256_load_ps(bufs[i] + j),      s1 = _mm256_load_ps(bufs[i] + j + 8);
                __m256 s2 = _mm256_load_ps(bufs[i] + j + 16), s3 = _mm256_load_ps(bufs[i] + j + 24);
                for (int32_t r = 0; r < rem; r++) {
                    s0 = _mm256_add_ps(s0, _mm256_loadu_ps(pr[r] + j));
                    s1 = _mm256_add_ps(s1, _mm256_loadu_ps(pr[r] + j + 8));
                    s2 = _mm256_add_ps(s2, _mm256_loadu_ps(pr[r] + j + 16));
                    s3 = _mm256_add_ps(s3, _mm256_loadu_ps(pr[r] + j + 24));
                }
                __m256 any = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(s0, tv, _CMP_GE_OQ), _mm256_cmp_ps(s1, tv, _CMP_GE_OQ)),
                                          _mm256_or_ps(_mm256_cmp_ps(s2, tv, _CMP_GE_OQ), _mm256_cmp_ps(s3, tv, _CMP_GE_OQ)));
                if (__builtin_expect(_mm256_movemask_ps(any) != 0, 0)) {
                    int m0 = _mm256_movemask_ps(_mm256_cmp_ps(s0, tv, _CMP_GE_OQ));
                    int m1 = _mm256_movemask_ps(_mm256_cmp_ps(s1, tv, _CMP_GE_OQ));
                    int m2 = _mm256_movemask_ps(_mm256_cmp_ps(s2, tv, _CMP_GE_OQ));
                    int m3 = _mm256_movemask_ps(_mm256_cmp_ps(s3, tv, _CMP_GE_OQ));
                    if (m0 && !record_mask8_line(m0, s0, sv, bank, c0_tile + j * c0_step,        c0_step, c1, c2, c3)) return 0;
                    if (m1 && !record_mask8_line(m1, s1, sv, bank, c0_tile + (j + 8) * c0_step,  c0_step, c1, c2, c3)) return 0;
                    if (m2 && !record_mask8_line(m2, s2, sv, bank, c0_tile + (j + 16) * c0_step, c0_step, c1, c2, c3)) return 0;
                    if (m3 && !record_mask8_line(m3, s3, sv, bank, c0_tile + (j + 24) * c0_step, c0_step, c1, c2, c3)) return 0;
                }
            }
            for (int32_t j = vlen32; j < full_vlen; j += 8) {
                __m256 s = _mm256_load_ps(bufs[i] + j);
                for (int32_t r = 0; r < rem; r++) s = _mm256_add_ps(s, _mm256_loadu_ps(pr[r] + j));
                int m0 = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
                if (__builtin_expect(m0 != 0, 0)) {
                    if (!record_mask8_line(m0, s, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3)) return 0;
                }
            }
            if (lrem < 8) {
                int32_t j = full_vlen;
                __m256 s = _mm256_load_ps(bufs[i] + j);
                for (int32_t r = 0; r < rem; r++) s = _mm256_add_ps(s, _mm256_loadu_ps(pr[r] + j));
                int m0 = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ)) & ((1 << lrem) - 1);
                if (__builtin_expect(m0 != 0, 0)) {
                    if (!record_mask8_line(m0, s, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3)) return 0;
                }
            }
        }
        for (int32_t j = vlen; j < tlen_v[i]; j++) {
            int64_t o = off0 + (int64_t)j;
            float v = rows[0][boffs[0] + o];
            for (int32_t r = 1; r < M_act; r++) v += rows[r][boffs[r] + o];
            if (__builtin_expect(v >= thr, 0)) {
                if (!emit_line_surv(sv, bank, c0_tile + j * c0_step, c1, c2, c3, v)) return 0;
            }
        }
    }
    return 1;
}

/* L1D-resident m-outer / line-inner multi-line strided sum for q0=2 (tile<=384) and q0=3 (tile<=256),
 * sharing each 8-segment batch across up to 8 c1 lines with padded-tail AVX2 lane masking (zero scalar tail). */
static int sum_lines_strided_avx2(const float *const *rows_blk, const int64_t *boffs_blk, const int64_t *max_bo_v,
                                  int64_t row_len, int32_t M_act, int32_t n_act, const int *b_idx,
                                  const int64_t *ka_v, const int32_t *tlen_v, const int *is_last_v,
                                  const int32_t *c0_lo_v, const int32_t *c0_step_v, int32_t c1_start,
                                  int32_t c1_inc, int32_t q0, float thr, vn_surv_vec *sv, const vn_bank_tile *bank,
                                  int32_t c2, int32_t c3) {
    static const uint8_t perm_mask_q2[9] = {0x00, 0x01, 0x03, 0x13, 0x33, 0x37, 0x3F, 0x7F, 0xFF};
    static const uint8_t perm_mask_q3[9] = {0x00, 0x01, 0x09, 0x49, 0x4B, 0x5B, 0xDB, 0xDF, 0xFF};
    if (n_act <= 0) return 1;
    float bufs[8][384] __attribute__((aligned(64)));
    int32_t vlen_v[8], last_rem_v[8];
    const int64_t vec_span = (q0 == 3) ? 23 : 15;
    for (int32_t i = 0; i < n_act; i++) {
        int32_t tl = tlen_v[i];
        int32_t vup = (tl + 7) & ~7;
        int b = b_idx[i];
        if (vup > 0 && vup <= 384 &&
            max_bo_v[b] + (ka_v[i] + (int64_t)(vup - 8)) * (int64_t)q0 + vec_span < row_len) {
            vlen_v[i] = vup;
            last_rem_v[i] = tl - (vup - 8);
        } else {
            int32_t safe_len = is_last_v[i] ? (tl - 1) : tl;
            vlen_v[i] = (safe_len > 0) ? (safe_len & ~7) : 0;
            last_rem_v[i] = 8;
        }
    }

    const int b_ref = b_idx[0];
    const float *const *rows_ref = rows_blk + (size_t)b_ref * (size_t)M_act;
    const int64_t *boffs_ref = boffs_blk + (size_t)b_ref * (size_t)M_act;
    const int64_t off_ref = ka_v[0] * (int64_t)q0;
    const int32_t span_ref = (tlen_v[0] > 1) ? ((tlen_v[0] - 1) * q0) : 0;
    const int do_pf = (span_ref >= 512);

    int32_t m = 0;
    if (M_act > 8) {
        if (do_pf) {
            for (int32_t r = 0; r < 8; r++) pf_row_l2(rows_ref[r] + boffs_ref[r] + off_ref, span_ref);
        }
        for (int32_t i = 0; i < n_act; i++) {
            if (do_pf && 8 + i < M_act) pf_row_l2(rows_ref[8 + i] + boffs_ref[8 + i] + off_ref, span_ref);
            int32_t vlen = vlen_v[i];
            if (vlen <= 0) continue;
            int b = b_idx[i];
            const float *const *rows = rows_blk + (size_t)b * (size_t)M_act;
            const int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
            int64_t off0 = ka_v[i] * (int64_t)q0;
            const float *p0 = rows[0] + boffs[0] + off0, *p1 = rows[1] + boffs[1] + off0;
            const float *p2 = rows[2] + boffs[2] + off0, *p3 = rows[3] + boffs[3] + off0;
            const float *p4 = rows[4] + boffs[4] + off0, *p5 = rows[5] + boffs[5] + off0;
            const float *p6 = rows[6] + boffs[6] + off0, *p7 = rows[7] + boffs[7] + off0;
            if (q0 == 2) strided_q2_8_init(p0, p1, p2, p3, p4, p5, p6, p7, vlen, bufs[i]);
            else strided_q3_8_init(p0, p1, p2, p3, p4, p5, p6, p7, vlen, bufs[i]);
        }
        m = 8;
    } else {
        if (do_pf) {
            for (int32_t r = 0; r < 4 && r < M_act; r++) pf_row_l2(rows_ref[r] + boffs_ref[r] + off_ref, span_ref);
        }
        for (int32_t i = 0; i < n_act; i++) {
            if (do_pf && 4 + i < M_act) pf_row_l2(rows_ref[4 + i] + boffs_ref[4 + i] + off_ref, span_ref);
            int32_t vlen = vlen_v[i];
            if (vlen <= 0) continue;
            int b = b_idx[i];
            const float *const *rows = rows_blk + (size_t)b * (size_t)M_act;
            const int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
            int64_t off0 = ka_v[i] * (int64_t)q0;
            const float *p0 = rows[0] + boffs[0] + off0, *p1 = rows[1] + boffs[1] + off0;
            const float *p2 = rows[2] + boffs[2] + off0, *p3 = rows[3] + boffs[3] + off0;
            if (q0 == 2) strided_q2_4_init(p0, p1, p2, p3, vlen, bufs[i]);
            else strided_q3_4_init(p0, p1, p2, p3, vlen, bufs[i]);
        }
        m = 4;
    }
    for (; m + 8 < M_act; m += 8) {
        for (int32_t i = 0; i < n_act; i++) {
            if (do_pf && m + 8 + i < M_act) pf_row_l2(rows_ref[m + 8 + i] + boffs_ref[m + 8 + i] + off_ref, span_ref);
            int32_t vlen = vlen_v[i];
            if (vlen <= 0) continue;
            int b = b_idx[i];
            const float *const *rows = rows_blk + (size_t)b * (size_t)M_act;
            const int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
            int64_t off0 = ka_v[i] * (int64_t)q0;
            const float *p0 = rows[m + 0] + boffs[m + 0] + off0, *p1 = rows[m + 1] + boffs[m + 1] + off0;
            const float *p2 = rows[m + 2] + boffs[m + 2] + off0, *p3 = rows[m + 3] + boffs[m + 3] + off0;
            const float *p4 = rows[m + 4] + boffs[m + 4] + off0, *p5 = rows[m + 5] + boffs[m + 5] + off0;
            const float *p6 = rows[m + 6] + boffs[m + 6] + off0, *p7 = rows[m + 7] + boffs[m + 7] + off0;
            if (q0 == 2) strided_q2_8_accum(p0, p1, p2, p3, p4, p5, p6, p7, vlen, bufs[i]);
            else strided_q3_8_accum(p0, p1, p2, p3, p4, p5, p6, p7, vlen, bufs[i]);
        }
    }
    if (m + 4 < M_act) {
        for (int32_t i = 0; i < n_act; i++) {
            if (do_pf && m + 4 + i < M_act) pf_row_l2(rows_ref[m + 4 + i] + boffs_ref[m + 4 + i] + off_ref, span_ref);
            int32_t vlen = vlen_v[i];
            if (vlen <= 0) continue;
            int b = b_idx[i];
            const float *const *rows = rows_blk + (size_t)b * (size_t)M_act;
            const int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
            int64_t off0 = ka_v[i] * (int64_t)q0;
            const float *p0 = rows[m + 0] + boffs[m + 0] + off0, *p1 = rows[m + 1] + boffs[m + 1] + off0;
            const float *p2 = rows[m + 2] + boffs[m + 2] + off0, *p3 = rows[m + 3] + boffs[m + 3] + off0;
            if (q0 == 2) strided_q2_4_accum(p0, p1, p2, p3, vlen, bufs[i]);
            else strided_q3_4_accum(p0, p1, p2, p3, vlen, bufs[i]);
        }
        m += 4;
    }
    const __m256 tv = _mm256_set1_ps(thr);
    int32_t rem = M_act - m;
    for (int32_t i = 0; i < n_act; i++) {
        int b = b_idx[i];
        const float *const *rows = rows_blk + (size_t)b * (size_t)M_act;
        const int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
        int64_t off0 = ka_v[i] * (int64_t)q0;
        int32_t c0_tile = c0_lo_v[b] + (int32_t)ka_v[i] * c0_step_v[b];
        int32_t c0_step = c0_step_v[b];
        int32_t c1 = c1_start + b * c1_inc;
        int32_t vlen = vlen_v[i];
        int32_t lrem = last_rem_v[i];
        int32_t full_vlen = (lrem == 8) ? vlen : (vlen - 8);
        if (vlen > 0) {
            const float *pr[4];
            for (int32_t r = 0; r < rem; r++) pr[r] = rows[m + r] + boffs[m + r] + off0;
            if (q0 == 2) {
                for (int32_t j = 0; j < full_vlen; j += 8) {
                    int64_t o = (int64_t)j * 2;
                    __m256 s = _mm256_load_ps(bufs[i] + j);
                    for (int32_t r = 0; r < rem; r++) s = _mm256_add_ps(s, load8_q2_perm_avx2(pr[r] + o));
                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
                    if (__builtin_expect(mask != 0, 0)) {
                        __m256 su = unperm_q2_avx2(s);
                        int mu = _mm256_movemask_ps(_mm256_cmp_ps(su, tv, _CMP_GE_OQ));
                        if (!record_mask8_line(mu, su, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3)) return 0;
                    }
                }
                if (lrem < 8) {
                    int32_t j = full_vlen;
                    int64_t o = (int64_t)j * 2;
                    __m256 s = _mm256_load_ps(bufs[i] + j);
                    for (int32_t r = 0; r < rem; r++) s = _mm256_add_ps(s, load8_q2_perm_avx2(pr[r] + o));
                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ)) & (int)perm_mask_q2[lrem];
                    if (__builtin_expect(mask != 0, 0)) {
                        __m256 su = unperm_q2_avx2(s);
                        int mu = _mm256_movemask_ps(_mm256_cmp_ps(su, tv, _CMP_GE_OQ)) & ((1 << lrem) - 1);
                        if (mu && !record_mask8_line(mu, su, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3)) return 0;
                    }
                }
            } else {
                for (int32_t j = 0; j < full_vlen; j += 8) {
                    int64_t o = (int64_t)j * 3;
                    __m256 s = _mm256_load_ps(bufs[i] + j);
                    for (int32_t r = 0; r < rem; r++) s = _mm256_add_ps(s, load8_q3_perm_avx2(pr[r] + o));
                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
                    if (__builtin_expect(mask != 0, 0)) {
                        __m256 su = unperm_q3_avx2(s);
                        int mu = _mm256_movemask_ps(_mm256_cmp_ps(su, tv, _CMP_GE_OQ));
                        if (!record_mask8_line(mu, su, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3)) return 0;
                    }
                }
                if (lrem < 8) {
                    int32_t j = full_vlen;
                    int64_t o = (int64_t)j * 3;
                    __m256 s = _mm256_load_ps(bufs[i] + j);
                    for (int32_t r = 0; r < rem; r++) s = _mm256_add_ps(s, load8_q3_perm_avx2(pr[r] + o));
                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ)) & (int)perm_mask_q3[lrem];
                    if (__builtin_expect(mask != 0, 0)) {
                        __m256 su = unperm_q3_avx2(s);
                        int mu = _mm256_movemask_ps(_mm256_cmp_ps(su, tv, _CMP_GE_OQ)) & ((1 << lrem) - 1);
                        if (mu && !record_mask8_line(mu, su, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3)) return 0;
                    }
                }
            }
        }
        for (int32_t j = vlen; j < tlen_v[i]; j++) {
            int64_t o = off0 + (int64_t)j * (int64_t)q0;
            float v = rows[0][boffs[0] + o];
            for (int32_t r = 1; r < M_act; r++) v += rows[r][boffs[r] + o];
            if (__builtin_expect(v >= thr, 0)) {
                if (!emit_line_surv(sv, bank, c0_tile + j * c0_step, c1, c2, c3, v)) return 0;
            }
        }
    }
    return 1;
}

typedef struct { const float *r; int64_t lo, hi; uint64_t tick; uint8_t sat; } q3_slot_t;

/* Vectorized phase de-interleave for q0 in {2, 3} into a bounded L2/L3 slab (0-ULP exact). */
static void deint_q23_avx2(const float *src, float *d0, float *d1, float *d2, int64_t n_full, int32_t rem, int32_t q0) {
    int64_t j = 0;
    if (q0 == 3) {
        const __m256i p0 = _mm256_setr_epi32(0,3,6,1,4,7,2,5), p1 = _mm256_setr_epi32(1,4,7,2,5,0,3,6), p2 = _mm256_setr_epi32(2,5,0,3,6,1,4,7);
        for (; j + 8 <= n_full; j += 8) {
            __m256 v0 = _mm256_loadu_ps(src + 3*j), v1 = _mm256_loadu_ps(src + 3*j + 8), v2 = _mm256_loadu_ps(src + 3*j + 16);
            _mm256_storeu_ps(d0 + j, _mm256_permutevar8x32_ps(_mm256_blend_ps(_mm256_blend_ps(v0, v1, 0x92), v2, 0x24), p0));
            _mm256_storeu_ps(d1 + j, _mm256_permutevar8x32_ps(_mm256_blend_ps(_mm256_blend_ps(v0, v1, 0x24), v2, 0x49), p1));
            _mm256_storeu_ps(d2 + j, _mm256_permutevar8x32_ps(_mm256_blend_ps(_mm256_blend_ps(v0, v1, 0x49), v2, 0x92), p2));
        }
        for (; j < n_full; j++) { d0[j] = src[3*j]; d1[j] = src[3*j + 1]; d2[j] = src[3*j + 2]; }
        if (rem) { d0[j] = src[3*j]; d1[j] = (rem > 1) ? src[3*j + 1] : 0.0f; d2[j] = 0.0f; j++; }
    } else {
        const __m256i pe = _mm256_setr_epi32(0, 1, 4, 5, 2, 3, 6, 7);
        for (; j + 8 <= n_full; j += 8) {
            __m256 v0 = _mm256_loadu_ps(src + 2*j), v1 = _mm256_loadu_ps(src + 2*j + 8);
            _mm256_storeu_ps(d0 + j, _mm256_permutevar8x32_ps(_mm256_shuffle_ps(v0, v1, 0x88), pe));
            _mm256_storeu_ps(d1 + j, _mm256_permutevar8x32_ps(_mm256_shuffle_ps(v0, v1, 0xDD), pe));
        }
        for (; j < n_full; j++) { d0[j] = src[2*j]; d1[j] = src[2*j + 1]; }
        if (rem) { d0[j] = src[2*j]; d1[j] = 0.0f; j++; }
    }
    memset(d0 + j, 0, 16 * sizeof(float)); memset(d1 + j, 0, 16 * sizeof(float));
    if (d2) memset(d2 + j, 0, 16 * sizeof(float));
}
#endif

/* ---- AVX-512 variants of the stage-0 multi-line sums ------------------------------------------------------------
 * Runtime dispatch: used only where the CPU (and OS) support AVX-512F and VERNIER_AVX512 is not "0"; the AVX2 kernels
 * above stay the path for machines without AVX-512. Compiled with target attributes inside this
 * AVX2 translation unit, so the Makefile's codegen flags are unchanged.
 * EXACT: each lane is one template; every template's fp32 sum is accumulated left to right over the active segments
 * m = 0, 1, ..., M_act - 1 (the same order as the AVX2 and scalar kernels: (((p0 + p1) + p2) + ...)), only the number
 * of templates per register changes (16 instead of 8). Lanes of padded tails are masked exactly as in AVX2, survivors
 * are emitted in the same order (ascending c0 per line, lines in b order). */
#if VN_COMB_AVX2 && defined(__GNUC__) && !defined(VN_NO_AVX512)
#define VN_ID_AVX512 1
#define VN_T512 __attribute__((target("avx512f")))

/* 1 if the AVX-512 stage-0 kernels may be used: CPU + OS support AVX-512F (cached) and VERNIER_AVX512 != "0". */
static int vn_id_avx512_enabled(void) {
    static int hw = -1;
    int h = __atomic_load_n(&hw, __ATOMIC_RELAXED);
    if (h < 0) {
        __builtin_cpu_init();
        h = __builtin_cpu_supports("avx512f") ? 1 : 0;
        __atomic_store_n(&hw, h, __ATOMIC_RELAXED);
    }
    if (!h) return 0;
    const char *e = getenv("VERNIER_AVX512");
    return !(e && e[0] == '0');
}

/* 1 if the list kernels may replace vgatherdps by scalar loads + vinsertps (AMD CPUs with AVX-512, i.e. Zen 4/5,
 * where hardware gathers are slow); VERNIER_GATHER=hw / =ld forces either way (tests, A/B). Requires AVX-512 enabled. */
static int vn_id_ldgather_enabled(void) {
    if (!vn_id_avx512_enabled()) return 0;
    const char *e = getenv("VERNIER_GATHER");
    if (e && e[0] == 'h') return 0;
    if (e && e[0] == 'l') return 1;
    static int amd = -1;
    int a = __atomic_load_n(&amd, __ATOMIC_RELAXED);
    if (a < 0) {
        __builtin_cpu_init();
        a = __builtin_cpu_is("amd") ? 1 : 0;
        __atomic_store_n(&amd, a, __ATOMIC_RELAXED);
    }
    return a;
}

/* 16 templates j..j+15 of a q0-strided segment row p (pointer at template j), in the lane order of
 * x16_unperm (q0 = 2, 3: permuted lanes, zero cross-lane permutes in the inner loops). Reads p[0 .. 16 q0 - 1]. */
VN_T512 static inline __attribute__((always_inline)) __m512 x16_load_full(const float *p, int q) {
    if (q == 1) return _mm512_loadu_ps(p);
    if (q == 2) return _mm512_shuffle_ps(_mm512_loadu_ps(p), _mm512_loadu_ps(p + 16), _MM_SHUFFLE(2, 0, 2, 0));
    /* q == 3: v0 keeps lanes {0,3,..,15} (3k, k = 0..5), v1 lanes {2,5,..,14} (k = 6..10), v2 lanes {1,4,..,13} */
    __m512 r = _mm512_mask_blend_ps((__mmask16)0x4924, _mm512_loadu_ps(p), _mm512_loadu_ps(p + 16));
    return _mm512_mask_blend_ps((__mmask16)0x2492, r, _mm512_loadu_ps(p + 32));
}

/* Templates j..j+7 only (the 8-template tail), same lane order; reads exactly what the AVX2 8-lane load reads
 * (p[0 .. 8 q0 - 1]); the lanes of templates 8..15 are 0. */
VN_T512 static inline __attribute__((always_inline)) __m512 x16_load_half(const float *p, int q) {
    if (q == 1) return _mm512_maskz_loadu_ps((__mmask16)0x00FF, p);
    if (q == 2) return _mm512_shuffle_ps(_mm512_loadu_ps(p), _mm512_setzero_ps(), _MM_SHUFFLE(2, 0, 2, 0));
    __m512 r = _mm512_mask_blend_ps((__mmask16)0x4924, _mm512_loadu_ps(p),
                                    _mm512_maskz_loadu_ps((__mmask16)0x00FF, p + 16));
    return _mm512_mask_blend_ps((__mmask16)0x2492, r, _mm512_setzero_ps());
}

/* Back to natural template order (lane l = template j + l). */
VN_T512 static inline __attribute__((always_inline)) __m512 x16_unperm(__m512 s, int q) {
    if (q == 1) return s;
    if (q == 2) {
        const __m512i ix = _mm512_setr_epi32(0, 1, 4, 5, 8, 9, 12, 13, 2, 3, 6, 7, 10, 11, 14, 15);
        return _mm512_permutexvar_ps(ix, s);
    }
    const __m512i ix = _mm512_setr_epi32(0, 3, 6, 9, 12, 15, 2, 5, 8, 11, 14, 1, 4, 7, 10, 13);
    return _mm512_permutexvar_ps(ix, s);
}

/* One pass of n (constant) segment rows over a line buffer: init (buf = p0 + p1 + ... ) or accumulate
 * (buf = buf + p0 + p1 + ...), left to right. vlen is a multiple of 8; the buffer holds >= vlen + 8 floats when
 * vlen % 16 == 8 (the 8-template tail is stored as a whole 16-lane register: its lanes are permuted for q0 = 2, 3). */
#ifndef VN_X16_U
#define VN_X16_U 4   /* 2 / 4 / 8 measured equal within 2 % (kernel bound by L1 refills, not latency) */
#endif
VN_T512 static inline __attribute__((always_inline)) void x16_pass(const float *const *pp, int n, int init, int q,
                                                                  int32_t vlen, float *buf) {
    const float *p[8];
    for (int r = 0; r < n; r++) p[r] = pp[r];
    int32_t j = 0;
    /* VN_X16_U independent 16-template accumulators per step: the sums are latency-bound chains of n dependent
     * adds per template, so the number of templates in flight sets the throughput */
    for (; j + 16 * VN_X16_U <= vlen; j += 16 * VN_X16_U) {
        __m512 sa[VN_X16_U];
        int r = 0;
        if (init) {
            for (int u = 0; u < VN_X16_U; u++) sa[u] = x16_load_full(p[0] + (int64_t)(j + 16 * u) * q, q);
            r = 1;
        } else {
            for (int u = 0; u < VN_X16_U; u++) sa[u] = _mm512_load_ps(buf + j + 16 * u);
        }
        for (; r < n; r++)
            for (int u = 0; u < VN_X16_U; u++)
                sa[u] = _mm512_add_ps(sa[u], x16_load_full(p[r] + (int64_t)(j + 16 * u) * q, q));
        for (int u = 0; u < VN_X16_U; u++) _mm512_store_ps(buf + j + 16 * u, sa[u]);
    }
    for (; j + 16 <= vlen; j += 16) {
        const int64_t o = (int64_t)j * q;
        __m512 s;
        int r = 0;
        if (init) { s = x16_load_full(p[0] + o, q); r = 1; }
        else s = _mm512_load_ps(buf + j);
        for (; r < n; r++) s = _mm512_add_ps(s, x16_load_full(p[r] + o, q));
        _mm512_store_ps(buf + j, s);
    }
    if (j < vlen) {   /* 8-template tail */
        const int64_t o = (int64_t)j * q;
        __m512 s;
        int r = 0;
        if (init) { s = x16_load_half(p[0] + o, q); r = 1; }
        else s = _mm512_load_ps(buf + j);
        for (; r < n; r++) s = _mm512_add_ps(s, x16_load_half(p[r] + o, q));
        _mm512_store_ps(buf + j, s);   /* all 16 (permuted) lanes: the line buffers have >= vlen + 8 floats */
    }
}

#define VN_X16_PASS_FN(NAME, N, INIT, Q)                                                                         \
    VN_T512 static __attribute__((noinline)) void NAME(const float *const *pp, int32_t vlen, float *buf) {      \
        x16_pass(pp, N, INIT, Q, vlen, buf);                                                                     \
    }
VN_X16_PASS_FN(x16_q1_8_init, 8, 1, 1)
VN_X16_PASS_FN(x16_q1_8_accum, 8, 0, 1)
VN_X16_PASS_FN(x16_q1_4_accum, 4, 0, 1)
VN_X16_PASS_FN(x16_q2_8_init, 8, 1, 2)
VN_X16_PASS_FN(x16_q2_4_init, 4, 1, 2)
VN_X16_PASS_FN(x16_q2_8_accum, 8, 0, 2)
VN_X16_PASS_FN(x16_q2_4_accum, 4, 0, 2)
VN_X16_PASS_FN(x16_q3_8_init, 8, 1, 3)
VN_X16_PASS_FN(x16_q3_4_init, 4, 1, 3)
VN_X16_PASS_FN(x16_q3_8_accum, 8, 0, 3)
VN_X16_PASS_FN(x16_q3_4_accum, 4, 0, 3)
#undef VN_X16_PASS_FN

typedef void (*x16_pass_fn)(const float *const *, int32_t, float *);

VN_T512 static inline void x16_rows_at(const float *const *rows, const int64_t *boffs, int32_t m, int32_t n,
                                       int64_t off0, const float **out) {
    for (int32_t r = 0; r < n; r++) out[r] = rows[m + r] + boffs[m + r] + off0;
}

/* Record the hits of a 16-template chunk (natural lane order) as two 8-lane records (same order as AVX2). */
VN_T512 static inline int x16_record(unsigned mask, __m512 s, vn_surv_vec *sv, const vn_bank_tile *bank,
                                     int32_t c0_base, int32_t c0_step, int32_t c1, int32_t c2, int32_t c3) {
    int lo = (int)(mask & 0xFFu), hi = (int)(mask >> 8);
    if (lo && !record_mask8_line(lo, _mm512_castps512_ps256(s), sv, bank, c0_base, c0_step, c1, c2, c3)) return 0;
    if (hi && !record_mask8_line(hi, _mm256_castpd_ps(_mm512_extractf64x4_pd(_mm512_castps_pd(s), 1)), sv, bank,
                                 c0_base + 8 * c0_step, c0_step, c1, c2, c3))
        return 0;
    return 1;
}

/* AVX-512 twin of sum_lines_q1_avx2 (q0 = 1, M_act > 8) and sum_lines_strided_avx2 (q0 = 2, 3, M_act > 4):
 * same tiles, same padded-tail admission (vlen, last_rem), same scalar tail, same survivors in the same order. */
VN_T512 static int sum_lines_x16_avx512(const float *const *rows_blk, const int64_t *boffs_blk,
                                        const int64_t *max_bo_v, int64_t row_len, int32_t M_act, int32_t n_act,
                                        const int *b_idx, const int64_t *ka_v, const int32_t *tlen_v,
                                        const int *is_last_v, const int32_t *c0_lo_v, const int32_t *c0_step_v,
                                        int32_t c1_start, int32_t c1_inc, int32_t q0, float thr, vn_surv_vec *sv,
                                        const vn_bank_tile *bank, int32_t c2, int32_t c3) {
    if (n_act <= 0) return 1;
    float bufs[8][384] __attribute__((aligned(64)));
    int32_t vlen_v[8], last_rem_v[8];
    const int32_t vmax = (q0 == 2) ? 384 : 256;
    for (int32_t i = 0; i < n_act; i++) {
        int32_t tl = tlen_v[i];
        int32_t vup = (tl + 7) & ~7;
        int b = b_idx[i];
        int ok;
        if (q0 == 1) ok = vup > 0 && vup <= 256 && max_bo_v[b] + ka_v[i] + (int64_t)vup <= row_len;
        else ok = vup > 0 && vup <= vmax &&
                  max_bo_v[b] + (ka_v[i] + (int64_t)(vup - 8)) * (int64_t)q0 + ((q0 == 3) ? 23 : 15) < row_len;
        if (ok) {
            vlen_v[i] = vup;
            last_rem_v[i] = tl - (vup - 8);
        } else if (q0 == 1) {
            vlen_v[i] = tl & ~7;
            last_rem_v[i] = 8;
        } else {
            int32_t safe_len = is_last_v[i] ? (tl - 1) : tl;
            vlen_v[i] = (safe_len > 0) ? (safe_len & ~7) : 0;
            last_rem_v[i] = 8;
        }
    }
    x16_pass_fn f_init8, f_init4, f_acc8, f_acc4;
    if (q0 == 1) { f_init8 = x16_q1_8_init; f_init4 = NULL; f_acc8 = x16_q1_8_accum; f_acc4 = x16_q1_4_accum; }
    else if (q0 == 2) { f_init8 = x16_q2_8_init; f_init4 = x16_q2_4_init; f_acc8 = x16_q2_8_accum; f_acc4 = x16_q2_4_accum; }
    else { f_init8 = x16_q3_8_init; f_init4 = x16_q3_4_init; f_acc8 = x16_q3_8_accum; f_acc4 = x16_q3_4_accum; }

    /* L2 prefetch of the next rows (strided only), as sum_lines_strided_avx2 */
    const int b_ref = b_idx[0];
    const float *const *rows_ref = rows_blk + (size_t)b_ref * (size_t)M_act;
    const int64_t *boffs_ref = boffs_blk + (size_t)b_ref * (size_t)M_act;
    const int64_t off_ref = ka_v[0] * (int64_t)q0;
    const int32_t span_ref = (tlen_v[0] > 1) ? ((tlen_v[0] - 1) * q0) : 0;
    const int do_pf = (q0 > 1) && (span_ref >= 512);

    const float *pp[8];
    const int32_t n0 = (M_act > 8) ? 8 : 4;   /* q0 == 1 always has M_act > 8 */
    if (do_pf) for (int32_t r = 0; r < n0; r++) pf_row_l2(rows_ref[r] + boffs_ref[r] + off_ref, span_ref);
    for (int32_t i = 0; i < n_act; i++) {
        if (do_pf && n0 + i < M_act) pf_row_l2(rows_ref[n0 + i] + boffs_ref[n0 + i] + off_ref, span_ref);
        if (vlen_v[i] <= 0) continue;
        int b = b_idx[i];
        x16_rows_at(rows_blk + (size_t)b * (size_t)M_act, boffs_blk + (size_t)b * (size_t)M_act, 0, n0,
                    ka_v[i] * (int64_t)q0, pp);
        (n0 == 8 ? f_init8 : f_init4)(pp, vlen_v[i], bufs[i]);
    }
    int32_t m = n0;
    for (; m + 8 < M_act; m += 8) {
        for (int32_t i = 0; i < n_act; i++) {
            if (do_pf && m + 8 + i < M_act) pf_row_l2(rows_ref[m + 8 + i] + boffs_ref[m + 8 + i] + off_ref, span_ref);
            if (vlen_v[i] <= 0) continue;
            int b = b_idx[i];
            x16_rows_at(rows_blk + (size_t)b * (size_t)M_act, boffs_blk + (size_t)b * (size_t)M_act, m, 8,
                        ka_v[i] * (int64_t)q0, pp);
            f_acc8(pp, vlen_v[i], bufs[i]);
        }
    }
    if (m + 4 < M_act) {
        for (int32_t i = 0; i < n_act; i++) {
            if (do_pf && m + 4 + i < M_act) pf_row_l2(rows_ref[m + 4 + i] + boffs_ref[m + 4 + i] + off_ref, span_ref);
            if (vlen_v[i] <= 0) continue;
            int b = b_idx[i];
            x16_rows_at(rows_blk + (size_t)b * (size_t)M_act, boffs_blk + (size_t)b * (size_t)M_act, m, 4,
                        ka_v[i] * (int64_t)q0, pp);
            f_acc4(pp, vlen_v[i], bufs[i]);
        }
        m += 4;
    }
    /* last 1..4 rows fused with the threshold scan */
    const __m512 tv = _mm512_set1_ps(thr);
    const int32_t rem = M_act - m;
    for (int32_t i = 0; i < n_act; i++) {
        int b = b_idx[i];
        const float *const *rows = rows_blk + (size_t)b * (size_t)M_act;
        const int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
        const int64_t off0 = ka_v[i] * (int64_t)q0;
        const int32_t c0_tile = c0_lo_v[b] + (int32_t)ka_v[i] * c0_step_v[b];
        const int32_t c0_step = c0_step_v[b];
        const int32_t c1 = c1_start + b * c1_inc;
        const int32_t vlen = vlen_v[i];
        const int32_t lrem = last_rem_v[i];
        const int32_t lim = (lrem == 8) ? vlen : (vlen - 8 + lrem);   /* templates [0, lim) are real */
        if (vlen > 0) {
            const float *pr[4];
            x16_rows_at(rows, boffs, m, rem, off0, pr);
            int32_t j = 0;
            if (q0 == 1) {
                for (; j + 16 <= vlen; j += 16) {
                    __m512 s = _mm512_load_ps(bufs[i] + j);
                    for (int32_t r = 0; r < rem; r++) s = _mm512_add_ps(s, _mm512_loadu_ps(pr[r] + j));
                    unsigned k = (unsigned)_mm512_cmp_ps_mask(s, tv, _CMP_GE_OQ);
                    if (__builtin_expect(k != 0, 0)) {
                        int32_t nv = lim - j;
                        if (nv < 16) k &= (1u << nv) - 1u;
                        if (k && !x16_record(k, s, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3)) return 0;
                    }
                }
            } else {
                for (; j + 16 <= vlen; j += 16) {
                    const int64_t o = (int64_t)j * q0;
                    __m512 s = _mm512_load_ps(bufs[i] + j);
                    if (q0 == 2) for (int32_t r = 0; r < rem; r++) s = _mm512_add_ps(s, x16_load_full(pr[r] + o, 2));
                    else for (int32_t r = 0; r < rem; r++) s = _mm512_add_ps(s, x16_load_full(pr[r] + o, 3));
                    if (__builtin_expect(_mm512_cmp_ps_mask(s, tv, _CMP_GE_OQ) != 0, 0)) {
                        __m512 su = x16_unperm(s, q0);
                        unsigned k = (unsigned)_mm512_cmp_ps_mask(su, tv, _CMP_GE_OQ);
                        int32_t nv = lim - j;
                        if (nv < 16) k &= (1u << nv) - 1u;
                        if (k && !x16_record(k, su, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3)) return 0;
                    }
                }
            }
            if (j < vlen) {   /* 8-template tail */
                const int64_t o = (int64_t)j * q0;
                __m512 s = _mm512_load_ps(bufs[i] + j);
                if (q0 == 1) for (int32_t r = 0; r < rem; r++) s = _mm512_add_ps(s, x16_load_half(pr[r] + o, 1));
                else if (q0 == 2) for (int32_t r = 0; r < rem; r++) s = _mm512_add_ps(s, x16_load_half(pr[r] + o, 2));
                else for (int32_t r = 0; r < rem; r++) s = _mm512_add_ps(s, x16_load_half(pr[r] + o, 3));
                __m512 su = x16_unperm(s, q0);
                unsigned k = (unsigned)_mm512_cmp_ps_mask(su, tv, _CMP_GE_OQ);
                int32_t nv = lim - j;   /* 1..8 */
                k &= (1u << nv) - 1u;
                if (k && !x16_record(k, su, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3)) return 0;
            }
        }
        for (int32_t j = vlen; j < tlen_v[i]; j++) {
            int64_t o = off0 + (int64_t)j * (int64_t)q0;
            float v = rows[0][boffs[0] + o];
            for (int32_t r = 1; r < M_act; r++) v += rows[r][boffs[r] + o];
            if (__builtin_expect(v >= thr, 0)) {
                if (!emit_line_surv(sv, bank, c0_tile + j * c0_step, c1, c2, c3, v)) return 0;
            }
        }
    }
    return 1;
}
#else
#define VN_ID_AVX512 0
#endif

/* Integer-strided sum (q0 > 1, e.g. contracted A3* BCC stage 0 with q0=2, 3, ...) + fused threshold scan.
 * L1-tiled 8-segment unrolled AVX2 accumulating in permuted lane order (zero cross-lane permutes in inner loop!)
 * for q0=2 and q0=3, and 4-segment unrolled gather for q0>=4; exact bit-identical scalar twin. */
static int sum_line_strided(const float *const *ptrs, int32_t M_act, int32_t len, int32_t q0, float thr, int use_avx2,
                            vn_surv_vec *sv, const vn_bank_tile *bank, int32_t c0_start, int32_t c0_step, int32_t c1,
                            int32_t c2, int32_t c3) {
#if VN_COMB_AVX2
    if (use_avx2 && (int64_t)7 * (int64_t)q0 <= INT32_MAX) {
        const __m256 tv = _mm256_set1_ps(thr);
        float buf[VN_STRIDE_TILE] __attribute__((aligned(64)));

        if (q0 == 2) {
            for (int32_t k0 = 0; k0 < len; k0 += VN_STRIDE_TILE) {
                int32_t tlen = (len - k0 < VN_STRIDE_TILE) ? (len - k0) : VN_STRIDE_TILE;
                /* Keep 1-element right safety margin on final tile so loadu(p+8) stays inside [0, 2*(len-1)]. */
                int32_t safe_len = (k0 + tlen < len) ? tlen : (tlen - 1);
                int32_t vlen = (safe_len > 0) ? (safe_len & ~7) : 0;
                int32_t vlen32 = vlen & ~31;
                int32_t c0_tile = c0_start + k0 * c0_step;
                int64_t off0 = (int64_t)k0 * 2;
                if (vlen > 0) {
                    if (M_act <= 4) {
                        for (int32_t j = 0; j < vlen; j += 8) {
                            int64_t o = off0 + (int64_t)j * 2;
                            __m256 s = load8_q2_perm_avx2(ptrs[0] + o);
                            for (int32_t r = 1; r < M_act; r++) s = _mm256_add_ps(s, load8_q2_perm_avx2(ptrs[r] + o));
                            int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
                            if (__builtin_expect(mask != 0, 0)) {
                                __m256 su = unperm_q2_avx2(s);
                                int mu = _mm256_movemask_ps(_mm256_cmp_ps(su, tv, _CMP_GE_OQ));
                                if (!record_mask8_line(mu, su, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3))
                                    return 0;
                            }
                        }
                    } else {
                        const float *p0 = ptrs[0] + off0, *p1 = ptrs[1] + off0;
                        const float *p2 = ptrs[2] + off0, *p3 = ptrs[3] + off0;
                        for (int32_t j = 0; j < vlen32; j += 32) {
                            int64_t o = (int64_t)j * 2;
                            __m256 s0 = load8_q2_perm_avx2(p0 + o),      s1 = load8_q2_perm_avx2(p0 + o + 16);
                            __m256 s2 = load8_q2_perm_avx2(p0 + o + 32), s3 = load8_q2_perm_avx2(p0 + o + 48);
                            s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p1 + o));      s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p1 + o + 16));
                            s2 = _mm256_add_ps(s2, load8_q2_perm_avx2(p1 + o + 32)); s3 = _mm256_add_ps(s3, load8_q2_perm_avx2(p1 + o + 48));
                            s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p2 + o));      s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p2 + o + 16));
                            s2 = _mm256_add_ps(s2, load8_q2_perm_avx2(p2 + o + 32)); s3 = _mm256_add_ps(s3, load8_q2_perm_avx2(p2 + o + 48));
                            s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p3 + o));      s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p3 + o + 16));
                            s2 = _mm256_add_ps(s2, load8_q2_perm_avx2(p3 + o + 32)); s3 = _mm256_add_ps(s3, load8_q2_perm_avx2(p3 + o + 48));
                            _mm256_store_ps(buf + j, s0);      _mm256_store_ps(buf + j + 8, s1);
                            _mm256_store_ps(buf + j + 16, s2); _mm256_store_ps(buf + j + 24, s3);
                        }
                        for (int32_t j = vlen32; j < vlen; j += 8) {
                            int64_t o = (int64_t)j * 2;
                            __m256 s = load8_q2_perm_avx2(p0 + o);
                            s = _mm256_add_ps(s, load8_q2_perm_avx2(p1 + o));
                            s = _mm256_add_ps(s, load8_q2_perm_avx2(p2 + o));
                            s = _mm256_add_ps(s, load8_q2_perm_avx2(p3 + o));
                            _mm256_store_ps(buf + j, s);
                        }
                        int32_t m = 4;
                        for (; m + 4 < M_act; m += 4) {
                            p0 = ptrs[m + 0] + off0; p1 = ptrs[m + 1] + off0;
                            p2 = ptrs[m + 2] + off0; p3 = ptrs[m + 3] + off0;
                            for (int32_t j = 0; j < vlen32; j += 32) {
                                int64_t o = (int64_t)j * 2;
                                __m256 s0 = _mm256_load_ps(buf + j),      s1 = _mm256_load_ps(buf + j + 8);
                                __m256 s2 = _mm256_load_ps(buf + j + 16), s3 = _mm256_load_ps(buf + j + 24);
                                s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p0 + o));      s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p0 + o + 16));
                                s2 = _mm256_add_ps(s2, load8_q2_perm_avx2(p0 + o + 32)); s3 = _mm256_add_ps(s3, load8_q2_perm_avx2(p0 + o + 48));
                                s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p1 + o));      s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p1 + o + 16));
                                s2 = _mm256_add_ps(s2, load8_q2_perm_avx2(p1 + o + 32)); s3 = _mm256_add_ps(s3, load8_q2_perm_avx2(p1 + o + 48));
                                s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p2 + o));      s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p2 + o + 16));
                                s2 = _mm256_add_ps(s2, load8_q2_perm_avx2(p2 + o + 32)); s3 = _mm256_add_ps(s3, load8_q2_perm_avx2(p2 + o + 48));
                                s0 = _mm256_add_ps(s0, load8_q2_perm_avx2(p3 + o));      s1 = _mm256_add_ps(s1, load8_q2_perm_avx2(p3 + o + 16));
                                s2 = _mm256_add_ps(s2, load8_q2_perm_avx2(p3 + o + 32)); s3 = _mm256_add_ps(s3, load8_q2_perm_avx2(p3 + o + 48));
                                _mm256_store_ps(buf + j, s0);      _mm256_store_ps(buf + j + 8, s1);
                                _mm256_store_ps(buf + j + 16, s2); _mm256_store_ps(buf + j + 24, s3);
                            }
                            for (int32_t j = vlen32; j < vlen; j += 8) {
                                int64_t o = (int64_t)j * 2;
                                __m256 s = _mm256_load_ps(buf + j);
                                s = _mm256_add_ps(s, load8_q2_perm_avx2(p0 + o));
                                s = _mm256_add_ps(s, load8_q2_perm_avx2(p1 + o));
                                s = _mm256_add_ps(s, load8_q2_perm_avx2(p2 + o));
                                s = _mm256_add_ps(s, load8_q2_perm_avx2(p3 + o));
                                _mm256_store_ps(buf + j, s);
                            }
                        }
                        int32_t rem = M_act - m;
                        const float *pr[4];
                        for (int32_t r = 0; r < rem; r++) pr[r] = ptrs[m + r] + off0;
                        for (int32_t j = 0; j < vlen; j += 8) {
                            int64_t o = (int64_t)j * 2;
                            __m256 s = _mm256_load_ps(buf + j);
                            for (int32_t r = 0; r < rem; r++) s = _mm256_add_ps(s, load8_q2_perm_avx2(pr[r] + o));
                            int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
                            if (__builtin_expect(mask != 0, 0)) {
                                __m256 su = unperm_q2_avx2(s);
                                int mu = _mm256_movemask_ps(_mm256_cmp_ps(su, tv, _CMP_GE_OQ));
                                if (!record_mask8_line(mu, su, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3))
                                    return 0;
                            }
                        }
                    }
                }
                for (int32_t j = vlen; j < tlen; j++) {
                    int64_t o = off0 + (int64_t)j * 2;
                    float v = ptrs[0][o];
                    for (int32_t m = 1; m < M_act; m++) v += ptrs[m][o];
                    if (__builtin_expect(v >= thr, 0)) {
                        if (!emit_line_surv(sv, bank, c0_tile + j * c0_step, c1, c2, c3, v)) return 0;
                    }
                }
            }
            return 1;
        }

        if (q0 == 3) {
            for (int32_t k0 = 0; k0 < len; k0 += VN_STRIDE_TILE) {
                int32_t tlen = (len - k0 < VN_STRIDE_TILE) ? (len - k0) : VN_STRIDE_TILE;
                /* Keep 1-element right safety margin on final tile so loadu(p+16) stays inside [0, 3*(len-1)]. */
                int32_t safe_len = (k0 + tlen < len) ? tlen : (tlen - 1);
                int32_t vlen = (safe_len > 0) ? (safe_len & ~7) : 0;
                int32_t vlen32 = vlen & ~31;
                int32_t c0_tile = c0_start + k0 * c0_step;
                int64_t off0 = (int64_t)k0 * 3;
                if (vlen > 0) {
                    if (M_act <= 4) {
                        for (int32_t j = 0; j < vlen; j += 8) {
                            int64_t o = off0 + (int64_t)j * 3;
                            __m256 s = load8_q3_perm_avx2(ptrs[0] + o);
                            for (int32_t r = 1; r < M_act; r++) s = _mm256_add_ps(s, load8_q3_perm_avx2(ptrs[r] + o));
                            int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
                            if (__builtin_expect(mask != 0, 0)) {
                                __m256 su = unperm_q3_avx2(s);
                                int mu = _mm256_movemask_ps(_mm256_cmp_ps(su, tv, _CMP_GE_OQ));
                                if (!record_mask8_line(mu, su, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3))
                                    return 0;
                            }
                        }
                    } else {
                        const float *p0 = ptrs[0] + off0, *p1 = ptrs[1] + off0;
                        const float *p2 = ptrs[2] + off0, *p3 = ptrs[3] + off0;
                        for (int32_t j = 0; j < vlen32; j += 32) {
                            int64_t o = (int64_t)j * 3;
                            __m256 s0 = load8_q3_perm_avx2(p0 + o),      s1 = load8_q3_perm_avx2(p0 + o + 24);
                            __m256 s2 = load8_q3_perm_avx2(p0 + o + 48), s3 = load8_q3_perm_avx2(p0 + o + 72);
                            s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p1 + o));      s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p1 + o + 24));
                            s2 = _mm256_add_ps(s2, load8_q3_perm_avx2(p1 + o + 48)); s3 = _mm256_add_ps(s3, load8_q3_perm_avx2(p1 + o + 72));
                            s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p2 + o));      s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p2 + o + 24));
                            s2 = _mm256_add_ps(s2, load8_q3_perm_avx2(p2 + o + 48)); s3 = _mm256_add_ps(s3, load8_q3_perm_avx2(p2 + o + 72));
                            s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p3 + o));      s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p3 + o + 24));
                            s2 = _mm256_add_ps(s2, load8_q3_perm_avx2(p3 + o + 48)); s3 = _mm256_add_ps(s3, load8_q3_perm_avx2(p3 + o + 72));
                            _mm256_store_ps(buf + j, s0);      _mm256_store_ps(buf + j + 8, s1);
                            _mm256_store_ps(buf + j + 16, s2); _mm256_store_ps(buf + j + 24, s3);
                        }
                        for (int32_t j = vlen32; j < vlen; j += 8) {
                            int64_t o = (int64_t)j * 3;
                            __m256 s = load8_q3_perm_avx2(p0 + o);
                            s = _mm256_add_ps(s, load8_q3_perm_avx2(p1 + o));
                            s = _mm256_add_ps(s, load8_q3_perm_avx2(p2 + o));
                            s = _mm256_add_ps(s, load8_q3_perm_avx2(p3 + o));
                            _mm256_store_ps(buf + j, s);
                        }
                        int32_t m = 4;
                        for (; m + 4 < M_act; m += 4) {
                            p0 = ptrs[m + 0] + off0; p1 = ptrs[m + 1] + off0;
                            p2 = ptrs[m + 2] + off0; p3 = ptrs[m + 3] + off0;
                            for (int32_t j = 0; j < vlen32; j += 32) {
                                int64_t o = (int64_t)j * 3;
                                __m256 s0 = _mm256_load_ps(buf + j),      s1 = _mm256_load_ps(buf + j + 8);
                                __m256 s2 = _mm256_load_ps(buf + j + 16), s3 = _mm256_load_ps(buf + j + 24);
                                s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p0 + o));      s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p0 + o + 24));
                                s2 = _mm256_add_ps(s2, load8_q3_perm_avx2(p0 + o + 48)); s3 = _mm256_add_ps(s3, load8_q3_perm_avx2(p0 + o + 72));
                                s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p1 + o));      s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p1 + o + 24));
                                s2 = _mm256_add_ps(s2, load8_q3_perm_avx2(p1 + o + 48)); s3 = _mm256_add_ps(s3, load8_q3_perm_avx2(p1 + o + 72));
                                s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p2 + o));      s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p2 + o + 24));
                                s2 = _mm256_add_ps(s2, load8_q3_perm_avx2(p2 + o + 48)); s3 = _mm256_add_ps(s3, load8_q3_perm_avx2(p2 + o + 72));
                                s0 = _mm256_add_ps(s0, load8_q3_perm_avx2(p3 + o));      s1 = _mm256_add_ps(s1, load8_q3_perm_avx2(p3 + o + 24));
                                s2 = _mm256_add_ps(s2, load8_q3_perm_avx2(p3 + o + 48)); s3 = _mm256_add_ps(s3, load8_q3_perm_avx2(p3 + o + 72));
                                _mm256_store_ps(buf + j, s0);      _mm256_store_ps(buf + j + 8, s1);
                                _mm256_store_ps(buf + j + 16, s2); _mm256_store_ps(buf + j + 24, s3);
                            }
                            for (int32_t j = vlen32; j < vlen; j += 8) {
                                int64_t o = (int64_t)j * 3;
                                __m256 s = _mm256_load_ps(buf + j);
                                s = _mm256_add_ps(s, load8_q3_perm_avx2(p0 + o));
                                s = _mm256_add_ps(s, load8_q3_perm_avx2(p1 + o));
                                s = _mm256_add_ps(s, load8_q3_perm_avx2(p2 + o));
                                s = _mm256_add_ps(s, load8_q3_perm_avx2(p3 + o));
                                _mm256_store_ps(buf + j, s);
                            }
                        }
                        int32_t rem = M_act - m;
                        const float *pr[4];
                        for (int32_t r = 0; r < rem; r++) pr[r] = ptrs[m + r] + off0;
                        for (int32_t j = 0; j < vlen; j += 8) {
                            int64_t o = (int64_t)j * 3;
                            __m256 s = _mm256_load_ps(buf + j);
                            for (int32_t r = 0; r < rem; r++) s = _mm256_add_ps(s, load8_q3_perm_avx2(pr[r] + o));
                            int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
                            if (__builtin_expect(mask != 0, 0)) {
                                __m256 su = unperm_q3_avx2(s);
                                int mu = _mm256_movemask_ps(_mm256_cmp_ps(su, tv, _CMP_GE_OQ));
                                if (!record_mask8_line(mu, su, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3))
                                    return 0;
                            }
                        }
                    }
                }
                for (int32_t j = vlen; j < tlen; j++) {
                    int64_t o = off0 + (int64_t)j * 3;
                    float v = ptrs[0][o];
                    for (int32_t m = 1; m < M_act; m++) v += ptrs[m][o];
                    if (__builtin_expect(v >= thr, 0)) {
                        if (!emit_line_surv(sv, bank, c0_tile + j * c0_step, c1, c2, c3, v)) return 0;
                    }
                }
            }
            return 1;
        }

        /* General q0 >= 4: L1-tiled 4-segment unrolled AVX2 vgatherdps. */
        const __m256i vidx = _mm256_setr_epi32(0, q0, 2 * q0, 3 * q0, 4 * q0, 5 * q0, 6 * q0, 7 * q0);
        for (int32_t k0 = 0; k0 < len; k0 += VN_STRIDE_TILE) {
            int32_t tlen = (len - k0 < VN_STRIDE_TILE) ? (len - k0) : VN_STRIDE_TILE;
            int32_t vlen = tlen & ~7;
            int32_t c0_tile = c0_start + k0 * c0_step;
            int64_t off0 = (int64_t)k0 * (int64_t)q0;
            if (vlen > 0) {
                if (M_act <= 4) {
                    for (int32_t j = 0; j < vlen; j += 8) {
                        int64_t o = off0 + (int64_t)j * (int64_t)q0;
                        __m256 s = _mm256_i32gather_ps(ptrs[0] + o, vidx, 4);
                        for (int32_t r = 1; r < M_act; r++)
                            s = _mm256_add_ps(s, _mm256_i32gather_ps(ptrs[r] + o, vidx, 4));
                        int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
                        if (__builtin_expect(mask != 0, 0)) {
                            if (!record_mask8_line(mask, s, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3))
                                return 0;
                        }
                    }
                } else {
                    const float *p0 = ptrs[0] + off0, *p1 = ptrs[1] + off0;
                    const float *p2 = ptrs[2] + off0, *p3 = ptrs[3] + off0;
                    for (int32_t j = 0; j < vlen; j += 8) {
                        int64_t o = (int64_t)j * (int64_t)q0;
                        __m256 s = _mm256_i32gather_ps(p0 + o, vidx, 4);
                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p1 + o, vidx, 4));
                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p2 + o, vidx, 4));
                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p3 + o, vidx, 4));
                        _mm256_store_ps(buf + j, s);
                    }
                    int32_t m = 4;
                    for (; m + 4 < M_act; m += 4) {
                        p0 = ptrs[m + 0] + off0; p1 = ptrs[m + 1] + off0;
                        p2 = ptrs[m + 2] + off0; p3 = ptrs[m + 3] + off0;
                        for (int32_t j = 0; j < vlen; j += 8) {
                            int64_t o = (int64_t)j * (int64_t)q0;
                            __m256 s = _mm256_load_ps(buf + j);
                            s = _mm256_add_ps(s, _mm256_i32gather_ps(p0 + o, vidx, 4));
                            s = _mm256_add_ps(s, _mm256_i32gather_ps(p1 + o, vidx, 4));
                            s = _mm256_add_ps(s, _mm256_i32gather_ps(p2 + o, vidx, 4));
                            s = _mm256_add_ps(s, _mm256_i32gather_ps(p3 + o, vidx, 4));
                            _mm256_store_ps(buf + j, s);
                        }
                    }
                    int32_t rem = M_act - m;
                    const float *pr[4];
                    for (int32_t r = 0; r < rem; r++) pr[r] = ptrs[m + r] + off0;
                    for (int32_t j = 0; j < vlen; j += 8) {
                        int64_t o = (int64_t)j * (int64_t)q0;
                        __m256 s = _mm256_load_ps(buf + j);
                        for (int32_t r = 0; r < rem; r++)
                            s = _mm256_add_ps(s, _mm256_i32gather_ps(pr[r] + o, vidx, 4));
                        int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
                        if (__builtin_expect(mask != 0, 0)) {
                            if (!record_mask8_line(mask, s, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3))
                                return 0;
                        }
                    }
                }
            }
            for (int32_t j = vlen; j < tlen; j++) {
                int64_t o = off0 + (int64_t)j * (int64_t)q0;
                float v = ptrs[0][o];
                for (int32_t m = 1; m < M_act; m++) v += ptrs[m][o];
                if (__builtin_expect(v >= thr, 0)) {
                    if (!emit_line_surv(sv, bank, c0_tile + j * c0_step, c1, c2, c3, v)) return 0;
                }
            }
        }
        return 1;
    }
#else
    (void)use_avx2;
#endif
    for (int32_t k = 0; k < len; k++) {
        int64_t off = (int64_t)k * (int64_t)q0;
        float v = ptrs[0][off];
        for (int32_t m = 1; m < M_act; m++) v += ptrs[m][off];
        if (__builtin_expect(v >= thr, 0)) {
            if (!emit_line_surv(sv, bank, c0_start + k * c0_step, c1, c2, c3, v)) return 0;
        }
    }
    return 1;
}

/* Fractional-split helpers for non-integer positive f-stride lines (EXACT fast path for A3* without contraction). */
#define VN_FRAC_BITS   30
#define VN_FRAC_MAX    (1 << VN_FRAC_BITS)
#define VN_FRAC_SCALE  1073741824.0
#define VN_NONINT_TILE 1024

static inline void nonint_split_f(double fb, int64_t *fi_out, int32_t *fq_out) {
    double fi = floor(fb);
    double ff = fb - fi;
    if (ff < 0.0) ff = 0.0;
    if (ff >= 1.0) {
        fi += 1.0;
        ff = 0.0;
    }
    int32_t q = (int32_t)floor(ff * VN_FRAC_SCALE);
    if (q >= VN_FRAC_MAX) q = VN_FRAC_MAX - 1;
    if (q < 0) q = 0;
    *fi_out = (int64_t)fi;
    *fq_out = q;
}

static inline int64_t nonint_idx_at(double f_const, double g00, double c0_lo_sh, double c0_step_d, double inv_df,
                                    int64_t d_int, int32_t thresh_m1, int64_t k) {
    int64_t fi;
    int32_t fq;
    nonint_split_f((f_const + g00 * (c0_lo_sh + (double)k * c0_step_d)) * inv_df, &fi, &fq);
    return fi + d_int + (fq > thresh_m1 ? 1 : 0);
}

#if VN_COMB_AVX2
/* 4-instruction branchless load for a jump-free 8-tuple (f_off[j+r] == fo0 + r for r=0..7). */
static inline __m256 load8_blend_zero(const float *p, int32_t fo0, __m256i vq, __m256i vt) {
    __m256 lo = _mm256_loadu_ps(p + fo0);
    __m256 hi = _mm256_loadu_ps(p + fo0 + 1);
    return _mm256_blendv_ps(lo, hi, _mm256_castsi256_ps(_mm256_cmpgt_epi32(vq, vt)));
}

/* Paired 4+4 branchless load packing two jump-free 4-tuples [f0..f0+3] and [f1..f1+3] into one __m256. */
static inline __m256 load4x2_blend_zero(const float *p, int32_t f0, int32_t f1, __m256i vq, __m256i vt) {
    __m128 lo0 = _mm_loadu_ps(p + f0),     hi0 = _mm_loadu_ps(p + f0 + 1);
    __m128 lo1 = _mm_loadu_ps(p + f1),     hi1 = _mm_loadu_ps(p + f1 + 1);
    __m256 lo  = _mm256_insertf128_ps(_mm256_castps128_ps256(lo0), lo1, 1);
    __m256 hi  = _mm256_insertf128_ps(_mm256_castps128_ps256(hi0), hi1, 1);
    return _mm256_blendv_ps(lo, hi, _mm256_castsi256_ps(_mm256_cmpgt_epi32(vq, vt)));
}

static __attribute__((noinline)) int record_mask4x2_line(int mask, __m256 v, vn_surv_vec *sv, const vn_bank_tile *bank,
                                                         int32_t c0_a, int32_t c0_b, int32_t c0_step, int32_t c1,
                                                         int32_t c2, int32_t c3) {
    float vals[8];
    _mm256_storeu_ps(vals, v);
    while (mask) {
        int lane = __builtin_ctz((unsigned)mask);
        mask &= mask - 1;
        int32_t c0 = (lane < 4) ? (c0_a + lane * c0_step) : (c0_b + (lane - 4) * c0_step);
        if (!emit_line_surv(sv, bank, c0, c1, c2, c3, vals[lane])) return 0;
    }
    return 1;
}

static __attribute__((noinline)) int record_mask8_idx(int mask, __m256 v, vn_surv_vec *sv, const vn_bank_tile *bank,
                                                      int32_t c0_tile, const int32_t *orig_r, int32_t c0_step,
                                                      int32_t c1, int32_t c2, int32_t c3) {
    float vals[8];
    _mm256_storeu_ps(vals, v);
    while (mask) {
        int lane = __builtin_ctz((unsigned)mask);
        mask &= mask - 1;
        if (!emit_line_surv(sv, bank, c0_tile + orig_r[lane] * c0_step, c1, c2, c3, vals[lane])) return 0;
    }
    return 1;
}

/* Partition [0, tlen) into maximal jump-free runs: full 8-tuples (Pass A), paired 4+4 tuples (Pass B),
 * and rare 1..3-element leftovers + any odd 4-tuple (Pass C). Exact partition: nz*8 + np*8 + nr == tlen. */
static inline void nonint_runpack(const int32_t *f_off, const int32_t *f_q, int32_t tlen,
                                  int32_t *fo_z, int32_t *orig_z, int32_t *fq_z, int32_t *nz_out,
                                  int32_t *f0_p, int32_t *f1_p, int32_t *orig_p0, int32_t *orig_p1,
                                  int32_t *fq_p, int32_t *np_out,
                                  int32_t *fo_r, int32_t *fq_r, int32_t *orig_r, int32_t *nr_out) {
    int32_t nz = 0, np = 0, nr = 0;
    int32_t has_pend4 = 0, pend4_fo = 0, pend4_orig = 0;
    int32_t pend4_fq[4] = {0, 0, 0, 0};
    int32_t j = 0;
    while (j < tlen) {
        int32_t a = j;
        int32_t fo_a = f_off[a];
        int32_t b = a + 1;
        while (b < tlen && f_off[b] == fo_a + (b - a)) b++;
        int32_t p = a;
        while (p + 8 <= b) {
            fo_z[nz] = f_off[p];
            orig_z[nz] = p;
            _mm256_store_si256((__m256i *)(fq_z + nz * 8), _mm256_loadu_si256((const __m256i *)(f_q + p)));
            nz++;
            p += 8;
        }
        if (p + 4 <= b) {
            if (!has_pend4) {
                pend4_fo = f_off[p];
                pend4_orig = p;
                for (int r = 0; r < 4; r++) pend4_fq[r] = f_q[p + r];
                has_pend4 = 1;
            } else {
                f0_p[np] = pend4_fo;
                f1_p[np] = f_off[p];
                orig_p0[np] = pend4_orig;
                orig_p1[np] = p;
                for (int r = 0; r < 4; r++) {
                    fq_p[np * 8 + r] = pend4_fq[r];
                    fq_p[np * 8 + 4 + r] = f_q[p + r];
                }
                np++;
                has_pend4 = 0;
            }
            p += 4;
        }
        while (p < b) {
            fo_r[nr] = f_off[p];
            fq_r[nr] = f_q[p];
            orig_r[nr] = p;
            nr++;
            p++;
        }
        j = b;
    }
    if (has_pend4) {
        for (int r = 0; r < 4; r++) {
            fo_r[nr] = pend4_fo + r;
            fq_r[nr] = pend4_fq[r];
            orig_r[nr] = pend4_orig + r;
            nr++;
        }
    }
    *nz_out = nz;
    *np_out = np;
    *nr_out = nr;
}

static __attribute__((noinline)) void nonint_zero4_init(
    const float *p0, const float *p1, const float *p2, const float *p3,
    int32_t tm0, int32_t tm1, int32_t tm2, int32_t tm3,
    const int32_t *fo_z, const int32_t *fq_z, int32_t nz, float *buf_z) {
    const __m256i t0 = _mm256_set1_epi32(tm0), t1 = _mm256_set1_epi32(tm1);
    const __m256i t2 = _mm256_set1_epi32(tm2), t3 = _mm256_set1_epi32(tm3);
    int32_t g = 0;
    for (; g + 4 <= nz; g += 4) {
        int32_t f0 = fo_z[g], f1 = fo_z[g + 1], f2 = fo_z[g + 2], f3 = fo_z[g + 3];
        __m256i q0 = _mm256_load_si256((const __m256i *)(fq_z + g * 8));
        __m256i q1 = _mm256_load_si256((const __m256i *)(fq_z + (g + 1) * 8));
        __m256i q2 = _mm256_load_si256((const __m256i *)(fq_z + (g + 2) * 8));
        __m256i q3 = _mm256_load_si256((const __m256i *)(fq_z + (g + 3) * 8));
        __m256 s0 = load8_blend_zero(p0, f0, q0, t0), s1 = load8_blend_zero(p0, f1, q1, t0);
        __m256 s2 = load8_blend_zero(p0, f2, q2, t0), s3 = load8_blend_zero(p0, f3, q3, t0);
        s0 = _mm256_add_ps(s0, load8_blend_zero(p1, f0, q0, t1)); s1 = _mm256_add_ps(s1, load8_blend_zero(p1, f1, q1, t1));
        s2 = _mm256_add_ps(s2, load8_blend_zero(p1, f2, q2, t1)); s3 = _mm256_add_ps(s3, load8_blend_zero(p1, f3, q3, t1));
        s0 = _mm256_add_ps(s0, load8_blend_zero(p2, f0, q0, t2)); s1 = _mm256_add_ps(s1, load8_blend_zero(p2, f1, q1, t2));
        s2 = _mm256_add_ps(s2, load8_blend_zero(p2, f2, q2, t2)); s3 = _mm256_add_ps(s3, load8_blend_zero(p2, f3, q3, t2));
        s0 = _mm256_add_ps(s0, load8_blend_zero(p3, f0, q0, t3)); s1 = _mm256_add_ps(s1, load8_blend_zero(p3, f1, q1, t3));
        s2 = _mm256_add_ps(s2, load8_blend_zero(p3, f2, q2, t3)); s3 = _mm256_add_ps(s3, load8_blend_zero(p3, f3, q3, t3));
        _mm256_store_ps(buf_z + g * 8, s0);       _mm256_store_ps(buf_z + (g + 1) * 8, s1);
        _mm256_store_ps(buf_z + (g + 2) * 8, s2); _mm256_store_ps(buf_z + (g + 3) * 8, s3);
    }
    for (; g < nz; g++) {
        int32_t f0 = fo_z[g];
        __m256i q0 = _mm256_load_si256((const __m256i *)(fq_z + g * 8));
        __m256 s = load8_blend_zero(p0, f0, q0, t0);
        s = _mm256_add_ps(s, load8_blend_zero(p1, f0, q0, t1));
        s = _mm256_add_ps(s, load8_blend_zero(p2, f0, q0, t2));
        s = _mm256_add_ps(s, load8_blend_zero(p3, f0, q0, t3));
        _mm256_store_ps(buf_z + g * 8, s);
    }
}

static __attribute__((noinline)) void nonint_zero4_accum(
    const float *p0, const float *p1, const float *p2, const float *p3,
    int32_t tm0, int32_t tm1, int32_t tm2, int32_t tm3,
    const int32_t *fo_z, const int32_t *fq_z, int32_t nz, float *buf_z) {
    const __m256i t0 = _mm256_set1_epi32(tm0), t1 = _mm256_set1_epi32(tm1);
    const __m256i t2 = _mm256_set1_epi32(tm2), t3 = _mm256_set1_epi32(tm3);
    int32_t g = 0;
    for (; g + 4 <= nz; g += 4) {
        int32_t f0 = fo_z[g], f1 = fo_z[g + 1], f2 = fo_z[g + 2], f3 = fo_z[g + 3];
        __m256i q0 = _mm256_load_si256((const __m256i *)(fq_z + g * 8));
        __m256i q1 = _mm256_load_si256((const __m256i *)(fq_z + (g + 1) * 8));
        __m256i q2 = _mm256_load_si256((const __m256i *)(fq_z + (g + 2) * 8));
        __m256i q3 = _mm256_load_si256((const __m256i *)(fq_z + (g + 3) * 8));
        __m256 s0 = _mm256_load_ps(buf_z + g * 8),       s1 = _mm256_load_ps(buf_z + (g + 1) * 8);
        __m256 s2 = _mm256_load_ps(buf_z + (g + 2) * 8), s3 = _mm256_load_ps(buf_z + (g + 3) * 8);
        s0 = _mm256_add_ps(s0, load8_blend_zero(p0, f0, q0, t0)); s1 = _mm256_add_ps(s1, load8_blend_zero(p0, f1, q1, t0));
        s2 = _mm256_add_ps(s2, load8_blend_zero(p0, f2, q2, t0)); s3 = _mm256_add_ps(s3, load8_blend_zero(p0, f3, q3, t0));
        s0 = _mm256_add_ps(s0, load8_blend_zero(p1, f0, q0, t1)); s1 = _mm256_add_ps(s1, load8_blend_zero(p1, f1, q1, t1));
        s2 = _mm256_add_ps(s2, load8_blend_zero(p1, f2, q2, t1)); s3 = _mm256_add_ps(s3, load8_blend_zero(p1, f3, q3, t1));
        s0 = _mm256_add_ps(s0, load8_blend_zero(p2, f0, q0, t2)); s1 = _mm256_add_ps(s1, load8_blend_zero(p2, f1, q1, t2));
        s2 = _mm256_add_ps(s2, load8_blend_zero(p2, f2, q2, t2)); s3 = _mm256_add_ps(s3, load8_blend_zero(p2, f3, q3, t2));
        s0 = _mm256_add_ps(s0, load8_blend_zero(p3, f0, q0, t3)); s1 = _mm256_add_ps(s1, load8_blend_zero(p3, f1, q1, t3));
        s2 = _mm256_add_ps(s2, load8_blend_zero(p3, f2, q2, t3)); s3 = _mm256_add_ps(s3, load8_blend_zero(p3, f3, q3, t3));
        _mm256_store_ps(buf_z + g * 8, s0);       _mm256_store_ps(buf_z + (g + 1) * 8, s1);
        _mm256_store_ps(buf_z + (g + 2) * 8, s2); _mm256_store_ps(buf_z + (g + 3) * 8, s3);
    }
    for (; g < nz; g++) {
        int32_t f0 = fo_z[g];
        __m256i q0 = _mm256_load_si256((const __m256i *)(fq_z + g * 8));
        __m256 s = _mm256_load_ps(buf_z + g * 8);
        s = _mm256_add_ps(s, load8_blend_zero(p0, f0, q0, t0));
        s = _mm256_add_ps(s, load8_blend_zero(p1, f0, q0, t1));
        s = _mm256_add_ps(s, load8_blend_zero(p2, f0, q0, t2));
        s = _mm256_add_ps(s, load8_blend_zero(p3, f0, q0, t3));
        _mm256_store_ps(buf_z + g * 8, s);
    }
}

static __attribute__((noinline)) void nonint_zero8_accum(
    const float *p0, const float *p1, const float *p2, const float *p3,
    const float *p4, const float *p5, const float *p6, const float *p7,
    const int32_t *tm, const int32_t *fo_z, const int32_t *fq_z, int32_t nz, float *buf_z) {
    const __m256i t0 = _mm256_set1_epi32(tm[0]), t1 = _mm256_set1_epi32(tm[1]);
    const __m256i t2 = _mm256_set1_epi32(tm[2]), t3 = _mm256_set1_epi32(tm[3]);
    const __m256i t4 = _mm256_set1_epi32(tm[4]), t5 = _mm256_set1_epi32(tm[5]);
    const __m256i t6 = _mm256_set1_epi32(tm[6]), t7 = _mm256_set1_epi32(tm[7]);
    const int32_t nz2 = nz & ~1;
    for (int32_t g = 0; g < nz2; g += 2) {
        int32_t f0 = fo_z[g], f1 = fo_z[g + 1];
        __m256i q0 = _mm256_load_si256((const __m256i *)(fq_z + g * 8));
        __m256i q1 = _mm256_load_si256((const __m256i *)(fq_z + (g + 1) * 8));
        __m256 s0 = _mm256_load_ps(buf_z + g * 8), s1 = _mm256_load_ps(buf_z + (g + 1) * 8);
        s0 = _mm256_add_ps(s0, load8_blend_zero(p0, f0, q0, t0)); s1 = _mm256_add_ps(s1, load8_blend_zero(p0, f1, q1, t0));
        s0 = _mm256_add_ps(s0, load8_blend_zero(p1, f0, q0, t1)); s1 = _mm256_add_ps(s1, load8_blend_zero(p1, f1, q1, t1));
        s0 = _mm256_add_ps(s0, load8_blend_zero(p2, f0, q0, t2)); s1 = _mm256_add_ps(s1, load8_blend_zero(p2, f1, q1, t2));
        s0 = _mm256_add_ps(s0, load8_blend_zero(p3, f0, q0, t3)); s1 = _mm256_add_ps(s1, load8_blend_zero(p3, f1, q1, t3));
        s0 = _mm256_add_ps(s0, load8_blend_zero(p4, f0, q0, t4)); s1 = _mm256_add_ps(s1, load8_blend_zero(p4, f1, q1, t4));
        s0 = _mm256_add_ps(s0, load8_blend_zero(p5, f0, q0, t5)); s1 = _mm256_add_ps(s1, load8_blend_zero(p5, f1, q1, t5));
        s0 = _mm256_add_ps(s0, load8_blend_zero(p6, f0, q0, t6)); s1 = _mm256_add_ps(s1, load8_blend_zero(p6, f1, q1, t6));
        s0 = _mm256_add_ps(s0, load8_blend_zero(p7, f0, q0, t7)); s1 = _mm256_add_ps(s1, load8_blend_zero(p7, f1, q1, t7));
        _mm256_store_ps(buf_z + g * 8, s0);
        _mm256_store_ps(buf_z + (g + 1) * 8, s1);
    }
    if (nz2 < nz) {
        int32_t f0 = fo_z[nz2];
        __m256i q0 = _mm256_load_si256((const __m256i *)(fq_z + nz2 * 8));
        __m256 s = _mm256_load_ps(buf_z + nz2 * 8);
        s = _mm256_add_ps(s, load8_blend_zero(p0, f0, q0, t0));
        s = _mm256_add_ps(s, load8_blend_zero(p1, f0, q0, t1));
        s = _mm256_add_ps(s, load8_blend_zero(p2, f0, q0, t2));
        s = _mm256_add_ps(s, load8_blend_zero(p3, f0, q0, t3));
        s = _mm256_add_ps(s, load8_blend_zero(p4, f0, q0, t4));
        s = _mm256_add_ps(s, load8_blend_zero(p5, f0, q0, t5));
        s = _mm256_add_ps(s, load8_blend_zero(p6, f0, q0, t6));
        s = _mm256_add_ps(s, load8_blend_zero(p7, f0, q0, t7));
        _mm256_store_ps(buf_z + nz2 * 8, s);
    }
}

static __attribute__((noinline)) void nonint_4x2_rem4_init(
    const float *p0, const float *p1, const float *p2, const float *p3,
    int32_t tm0, int32_t tm1, int32_t tm2, int32_t tm3,
    const int32_t *f0_p, const int32_t *f1_p, const int32_t *fq_p, int32_t np,
    const int32_t *fo_r, const int32_t *fq_r, int32_t nr,
    float *buf_p, float *buf_r) {
    const __m256i t0 = _mm256_set1_epi32(tm0), t1 = _mm256_set1_epi32(tm1);
    const __m256i t2 = _mm256_set1_epi32(tm2), t3 = _mm256_set1_epi32(tm3);
    const int32_t np2 = np & ~1;
    for (int32_t g = 0; g < np2; g += 2) {
        int32_t a0 = f0_p[g], a1 = f1_p[g], b0 = f0_p[g + 1], b1 = f1_p[g + 1];
        __m256i qa = _mm256_load_si256((const __m256i *)(fq_p + g * 8));
        __m256i qb = _mm256_load_si256((const __m256i *)(fq_p + (g + 1) * 8));
        __m256 sa = load4x2_blend_zero(p0, a0, a1, qa, t0), sb = load4x2_blend_zero(p0, b0, b1, qb, t0);
        sa = _mm256_add_ps(sa, load4x2_blend_zero(p1, a0, a1, qa, t1)); sb = _mm256_add_ps(sb, load4x2_blend_zero(p1, b0, b1, qb, t1));
        sa = _mm256_add_ps(sa, load4x2_blend_zero(p2, a0, a1, qa, t2)); sb = _mm256_add_ps(sb, load4x2_blend_zero(p2, b0, b1, qb, t2));
        sa = _mm256_add_ps(sa, load4x2_blend_zero(p3, a0, a1, qa, t3)); sb = _mm256_add_ps(sb, load4x2_blend_zero(p3, b0, b1, qb, t3));
        _mm256_store_ps(buf_p + g * 8, sa);
        _mm256_store_ps(buf_p + (g + 1) * 8, sb);
    }
    if (np2 < np) {
        int32_t a0 = f0_p[np2], a1 = f1_p[np2];
        __m256i qa = _mm256_load_si256((const __m256i *)(fq_p + np2 * 8));
        __m256 sa = load4x2_blend_zero(p0, a0, a1, qa, t0);
        sa = _mm256_add_ps(sa, load4x2_blend_zero(p1, a0, a1, qa, t1));
        sa = _mm256_add_ps(sa, load4x2_blend_zero(p2, a0, a1, qa, t2));
        sa = _mm256_add_ps(sa, load4x2_blend_zero(p3, a0, a1, qa, t3));
        _mm256_store_ps(buf_p + np2 * 8, sa);
    }
    int32_t nr8 = nr & ~7;
    for (int32_t u = 0; u < nr8; u += 8) {
        __m256i vo = _mm256_load_si256((const __m256i *)(fo_r + u));
        __m256i vq = _mm256_load_si256((const __m256i *)(fq_r + u));
        __m256 s = _mm256_i32gather_ps(p0, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t0)), 4);
        s = _mm256_add_ps(s, _mm256_i32gather_ps(p1, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t1)), 4));
        s = _mm256_add_ps(s, _mm256_i32gather_ps(p2, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t2)), 4));
        s = _mm256_add_ps(s, _mm256_i32gather_ps(p3, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t3)), 4));
        _mm256_store_ps(buf_r + u, s);
    }
    for (int32_t u = nr8; u < nr; u++) {
        int32_t fo = fo_r[u], fq = fq_r[u];
        float s = p0[fo + (fq > tm0)];
        s += p1[fo + (fq > tm1)];
        s += p2[fo + (fq > tm2)];
        s += p3[fo + (fq > tm3)];
        buf_r[u] = s;
    }
}

static __attribute__((noinline)) void nonint_4x2_rem4_accum(
    const float *p0, const float *p1, const float *p2, const float *p3,
    int32_t tm0, int32_t tm1, int32_t tm2, int32_t tm3,
    const int32_t *f0_p, const int32_t *f1_p, const int32_t *fq_p, int32_t np,
    const int32_t *fo_r, const int32_t *fq_r, int32_t nr,
    float *buf_p, float *buf_r) {
    const __m256i t0 = _mm256_set1_epi32(tm0), t1 = _mm256_set1_epi32(tm1);
    const __m256i t2 = _mm256_set1_epi32(tm2), t3 = _mm256_set1_epi32(tm3);
    const int32_t np2 = np & ~1;
    for (int32_t g = 0; g < np2; g += 2) {
        int32_t a0 = f0_p[g], a1 = f1_p[g], b0 = f0_p[g + 1], b1 = f1_p[g + 1];
        __m256i qa = _mm256_load_si256((const __m256i *)(fq_p + g * 8));
        __m256i qb = _mm256_load_si256((const __m256i *)(fq_p + (g + 1) * 8));
        __m256 sa = _mm256_load_ps(buf_p + g * 8), sb = _mm256_load_ps(buf_p + (g + 1) * 8);
        sa = _mm256_add_ps(sa, load4x2_blend_zero(p0, a0, a1, qa, t0)); sb = _mm256_add_ps(sb, load4x2_blend_zero(p0, b0, b1, qb, t0));
        sa = _mm256_add_ps(sa, load4x2_blend_zero(p1, a0, a1, qa, t1)); sb = _mm256_add_ps(sb, load4x2_blend_zero(p1, b0, b1, qb, t1));
        sa = _mm256_add_ps(sa, load4x2_blend_zero(p2, a0, a1, qa, t2)); sb = _mm256_add_ps(sb, load4x2_blend_zero(p2, b0, b1, qb, t2));
        sa = _mm256_add_ps(sa, load4x2_blend_zero(p3, a0, a1, qa, t3)); sb = _mm256_add_ps(sb, load4x2_blend_zero(p3, b0, b1, qb, t3));
        _mm256_store_ps(buf_p + g * 8, sa);
        _mm256_store_ps(buf_p + (g + 1) * 8, sb);
    }
    if (np2 < np) {
        int32_t a0 = f0_p[np2], a1 = f1_p[np2];
        __m256i qa = _mm256_load_si256((const __m256i *)(fq_p + np2 * 8));
        __m256 sa = _mm256_load_ps(buf_p + np2 * 8);
        sa = _mm256_add_ps(sa, load4x2_blend_zero(p0, a0, a1, qa, t0));
        sa = _mm256_add_ps(sa, load4x2_blend_zero(p1, a0, a1, qa, t1));
        sa = _mm256_add_ps(sa, load4x2_blend_zero(p2, a0, a1, qa, t2));
        sa = _mm256_add_ps(sa, load4x2_blend_zero(p3, a0, a1, qa, t3));
        _mm256_store_ps(buf_p + np2 * 8, sa);
    }
    int32_t nr8 = nr & ~7;
    for (int32_t u = 0; u < nr8; u += 8) {
        __m256i vo = _mm256_load_si256((const __m256i *)(fo_r + u));
        __m256i vq = _mm256_load_si256((const __m256i *)(fq_r + u));
        __m256 s = _mm256_load_ps(buf_r + u);
        s = _mm256_add_ps(s, _mm256_i32gather_ps(p0, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t0)), 4));
        s = _mm256_add_ps(s, _mm256_i32gather_ps(p1, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t1)), 4));
        s = _mm256_add_ps(s, _mm256_i32gather_ps(p2, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t2)), 4));
        s = _mm256_add_ps(s, _mm256_i32gather_ps(p3, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t3)), 4));
        _mm256_store_ps(buf_r + u, s);
    }
    for (int32_t u = nr8; u < nr; u++) {
        int32_t fo = fo_r[u], fq = fq_r[u];
        float s = buf_r[u];
        s += p0[fo + (fq > tm0)];
        s += p1[fo + (fq > tm1)];
        s += p2[fo + (fq > tm2)];
        s += p3[fo + (fq > tm3)];
        buf_r[u] = s;
    }
}

/* L1D-resident m-outer / line-inner multi-line run-packed nonint blend (up to 8 lines sharing segments in L1D!). */
#define VN_ML_TILE 512
#define VN_ML_LINES 8

typedef struct {
    int32_t fo_z[VN_ML_TILE / 8];
    int32_t orig_z[VN_ML_TILE / 8];
    int32_t fq_z[VN_ML_TILE] __attribute__((aligned(64)));
    int32_t f0_p[VN_ML_TILE / 8];
    int32_t f1_p[VN_ML_TILE / 8];
    int32_t orig_p0[VN_ML_TILE / 8];
    int32_t orig_p1[VN_ML_TILE / 8];
    int32_t fq_p[VN_ML_TILE] __attribute__((aligned(64)));
    int32_t fo_r[VN_ML_TILE] __attribute__((aligned(64)));
    int32_t fq_r[VN_ML_TILE] __attribute__((aligned(64)));
    int32_t orig_r[VN_ML_TILE];
    int64_t f_int0;
    int32_t nz, np, nr, tlen, f_off_last;
    double f_const, c0_lo_sh;
    int64_t k0;
} vn_ml_nonint_meta;

static int sum_lines_nonint_blend_avx2(const float *const *rows_blk, const int64_t *boffs_blk,
                                       const int32_t *thresh_blk, int32_t M_act, int32_t n_act,
                                       const int *b_idx, const double *f_const_v, const double *c0_lo_sh_v,
                                       const int64_t *k0_v, const int32_t *tlen_v, const int32_t *c0_lo_v,
                                       const int32_t *c0_step_v, int32_t c1_start, int32_t c1_inc, double g00, double c0_step_d,
                                       double inv_df, float thr, vn_surv_vec *sv, const vn_bank_tile *bank,
                                       int32_t c2, int32_t c3) {
    if (n_act <= 0) return 1;
    vn_ml_nonint_meta metas[VN_ML_LINES];
    int meta_of[VN_ML_LINES];
    int32_t n_meta = 0;
    float bufs[VN_ML_LINES][VN_ML_TILE] __attribute__((aligned(64)));

    const __m256 tv = _mm256_set1_ps(thr);
    const __m256d vg00 = _mm256_set1_pd(g00);
    const __m256d vcst = _mm256_set1_pd(c0_step_d);
    const __m256d vinv = _mm256_set1_pd(inv_df);
    const __m256d vdzero = _mm256_setzero_pd();
    const __m256d vdone = _mm256_set1_pd(1.0);
    const __m256d vsc = _mm256_set1_pd(VN_FRAC_SCALE);
    const __m128i vqmax = _mm_set1_epi32(VN_FRAC_MAX - 1);
    const __m128i vqzero = _mm_setzero_si128();
    const __m256d v0123 = _mm256_setr_pd(0.0, 1.0, 2.0, 3.0);

    int32_t f_off_tmp[VN_ML_TILE] __attribute__((aligned(64)));
    int32_t f_q_tmp[VN_ML_TILE] __attribute__((aligned(64)));

    for (int32_t i = 0; i < n_act; i++) {
        int b = b_idx[i];
        double fc = f_const_v[b], clos = c0_lo_sh_v[b];
        int64_t k0 = k0_v[i];
        int32_t tlen = tlen_v[i];
        int found = -1;
        for (int32_t u = 0; u < n_meta; u++) {
            if (metas[u].f_const == fc && metas[u].c0_lo_sh == clos && metas[u].k0 == k0 && metas[u].tlen == tlen) {
                found = u;
                break;
            }
        }
        if (found >= 0) {
            meta_of[i] = found;
            continue;
        }
        vn_ml_nonint_meta *mt = &metas[n_meta];
        meta_of[i] = n_meta++;
        mt->f_const = fc;
        mt->c0_lo_sh = clos;
        mt->k0 = k0;
        mt->tlen = tlen;

        int64_t f_int0 = 0;
        int32_t fq0 = 0;
        nonint_split_f((fc + g00 * (clos + (double)k0 * c0_step_d)) * inv_df, &f_int0, &fq0);
        mt->f_int0 = f_int0;
        if (i == 0) {
            const float *const *rows0 = rows_blk + (size_t)b * (size_t)M_act;
            const int64_t *boffs0 = boffs_blk + (size_t)b * (size_t)M_act;
            int32_t est_span = tlen - 1;
            for (int32_t r = 0; r < 4 && r < M_act; r++) {
                pf_row_l2(rows0[r] + f_int0 + boffs0[r], est_span);
            }
        }
        f_off_tmp[0] = 0;
        f_q_tmp[0] = fq0;
        int32_t j_sp = 1;
        if (tlen >= 8) {
            const __m256d vfc = _mm256_set1_pd(fc);
            const __m256d vclo = _mm256_set1_pd(clos);
            const __m256d vfi0 = _mm256_set1_pd((double)f_int0);
            for (; j_sp + 4 <= tlen; j_sp += 4) {
                __m256d vk = _mm256_add_pd(_mm256_set1_pd((double)(k0 + j_sp)), v0123);
                __m256d fb = _mm256_mul_pd(_mm256_add_pd(vfc, _mm256_mul_pd(vg00, _mm256_add_pd(vclo, _mm256_mul_pd(vk, vcst)))), vinv);
                __m256d fi = _mm256_floor_pd(fb);
                __m256d ff = _mm256_max_pd(_mm256_sub_pd(fb, fi), vdzero);
                __m256d ge1 = _mm256_cmp_pd(ff, vdone, _CMP_GE_OQ);
                fi = _mm256_add_pd(fi, _mm256_and_pd(ge1, vdone));
                ff = _mm256_andnot_pd(ge1, ff);
                __m128i voff = _mm256_cvttpd_epi32(_mm256_sub_pd(fi, vfi0));
                __m128i vq = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_mul_pd(ff, vsc)));
                vq = _mm_min_epi32(_mm_max_epi32(vq, vqzero), vqmax);
                _mm_storeu_si128((__m128i *)(f_off_tmp + j_sp), voff);
                _mm_storeu_si128((__m128i *)(f_q_tmp + j_sp), vq);
            }
        }
        for (int32_t j = j_sp; j < tlen; j++) {
            int64_t fi;
            int32_t fq;
            nonint_split_f((fc + g00 * (clos + (double)(k0 + j) * c0_step_d)) * inv_df, &fi, &fq);
            f_off_tmp[j] = (int32_t)(fi - f_int0);
            f_q_tmp[j] = fq;
        }
        mt->f_off_last = f_off_tmp[tlen - 1];
        nonint_runpack(f_off_tmp, f_q_tmp, tlen, mt->fo_z, mt->orig_z, mt->fq_z, &mt->nz,
                       mt->f0_p, mt->f1_p, mt->orig_p0, mt->orig_p1, mt->fq_p, &mt->np,
                       mt->fo_r, mt->fq_r, mt->orig_r, &mt->nr);
    }

    const int b_ref = b_idx[0];
    const float *const *rows_ref = rows_blk + (size_t)b_ref * (size_t)M_act;
    const int64_t *boffs_ref = boffs_blk + (size_t)b_ref * (size_t)M_act;
    const int64_t fi0_ref = metas[0].f_int0;
    const int32_t span_ref = metas[0].f_off_last;

    /* m-outer / line-inner with spread L2 prefetching of the next segment batch (hides DRAM latency!). */
    for (int32_t i = 0; i < n_act; i++) {
        if (4 + i < M_act) pf_row_l2(rows_ref[4 + i] + fi0_ref + boffs_ref[4 + i], span_ref);
        int b = b_idx[i];
        const vn_ml_nonint_meta *mt = &metas[meta_of[i]];
        const float *const *rows = rows_blk + (size_t)b * (size_t)M_act;
        const int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
        const int32_t *tm = thresh_blk + (size_t)b * (size_t)M_act;
        int64_t fi0 = mt->f_int0;
        const float *p0 = rows[0] + fi0 + boffs[0], *p1 = rows[1] + fi0 + boffs[1];
        const float *p2 = rows[2] + fi0 + boffs[2], *p3 = rows[3] + fi0 + boffs[3];
        nonint_zero4_init(p0, p1, p2, p3, tm[0], tm[1], tm[2], tm[3], mt->fo_z, mt->fq_z, mt->nz, bufs[i]);
        nonint_4x2_rem4_init(p0, p1, p2, p3, tm[0], tm[1], tm[2], tm[3], mt->f0_p, mt->f1_p, mt->fq_p, mt->np,
                             mt->fo_r, mt->fq_r, mt->nr, bufs[i] + mt->nz * 8, bufs[i] + (mt->nz + mt->np) * 8);
    }
    int32_t m = 4;
    for (; m + 8 < M_act; m += 8) {
        for (int32_t i = 0; i < n_act; i++) {
            if (m + 8 + i < M_act) pf_row_l2(rows_ref[m + 8 + i] + fi0_ref + boffs_ref[m + 8 + i], span_ref);
            int b = b_idx[i];
            const vn_ml_nonint_meta *mt = &metas[meta_of[i]];
            const float *const *rows = rows_blk + (size_t)b * (size_t)M_act;
            const int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
            const int32_t *tm = thresh_blk + (size_t)b * (size_t)M_act;
            int64_t fi0 = mt->f_int0;
            const float *p0 = rows[m + 0] + fi0 + boffs[m + 0], *p1 = rows[m + 1] + fi0 + boffs[m + 1];
            const float *p2 = rows[m + 2] + fi0 + boffs[m + 2], *p3 = rows[m + 3] + fi0 + boffs[m + 3];
            const float *p4 = rows[m + 4] + fi0 + boffs[m + 4], *p5 = rows[m + 5] + fi0 + boffs[m + 5];
            const float *p6 = rows[m + 6] + fi0 + boffs[m + 6], *p7 = rows[m + 7] + fi0 + boffs[m + 7];
            nonint_zero8_accum(p0, p1, p2, p3, p4, p5, p6, p7, tm + m, mt->fo_z, mt->fq_z, mt->nz, bufs[i]);
            nonint_4x2_rem4_accum(p0, p1, p2, p3, tm[m + 0], tm[m + 1], tm[m + 2], tm[m + 3],
                                  mt->f0_p, mt->f1_p, mt->fq_p, mt->np, mt->fo_r, mt->fq_r, mt->nr,
                                  bufs[i] + mt->nz * 8, bufs[i] + (mt->nz + mt->np) * 8);
            nonint_4x2_rem4_accum(p4, p5, p6, p7, tm[m + 4], tm[m + 5], tm[m + 6], tm[m + 7],
                                  mt->f0_p, mt->f1_p, mt->fq_p, mt->np, mt->fo_r, mt->fq_r, mt->nr,
                                  bufs[i] + mt->nz * 8, bufs[i] + (mt->nz + mt->np) * 8);
        }
    }
    if (m + 4 < M_act) {
        for (int32_t i = 0; i < n_act; i++) {
            if (m + 4 + i < M_act) pf_row_l2(rows_ref[m + 4 + i] + fi0_ref + boffs_ref[m + 4 + i], span_ref);
            int b = b_idx[i];
            const vn_ml_nonint_meta *mt = &metas[meta_of[i]];
            const float *const *rows = rows_blk + (size_t)b * (size_t)M_act;
            const int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
            const int32_t *tm = thresh_blk + (size_t)b * (size_t)M_act;
            int64_t fi0 = mt->f_int0;
            const float *p0 = rows[m + 0] + fi0 + boffs[m + 0], *p1 = rows[m + 1] + fi0 + boffs[m + 1];
            const float *p2 = rows[m + 2] + fi0 + boffs[m + 2], *p3 = rows[m + 3] + fi0 + boffs[m + 3];
            nonint_zero4_accum(p0, p1, p2, p3, tm[m + 0], tm[m + 1], tm[m + 2], tm[m + 3],
                               mt->fo_z, mt->fq_z, mt->nz, bufs[i]);
            nonint_4x2_rem4_accum(p0, p1, p2, p3, tm[m + 0], tm[m + 1], tm[m + 2], tm[m + 3],
                                  mt->f0_p, mt->f1_p, mt->fq_p, mt->np, mt->fo_r, mt->fq_r, mt->nr,
                                  bufs[i] + mt->nz * 8, bufs[i] + (mt->nz + mt->np) * 8);
        }
        m += 4;
    }
    int32_t rem = M_act - m;
    for (int32_t i = 0; i < n_act; i++) {
        int b = b_idx[i];
        const vn_ml_nonint_meta *mt = &metas[meta_of[i]];
        const float *const *rows = rows_blk + (size_t)b * (size_t)M_act;
        const int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
        const int32_t *tm = thresh_blk + (size_t)b * (size_t)M_act;
        int64_t fi0 = mt->f_int0;
        int32_t c0_tile = c0_lo_v[b] + (int32_t)k0_v[i] * c0_step_v[b];
        int32_t c0_step = c0_step_v[b];
        int32_t c1 = c1_start + b * c1_inc;
        const float *pr[4];
        __m256i tr[4];
        int32_t tms[4];
        for (int32_t r = 0; r < rem; r++) {
            pr[r] = rows[m + r] + fi0 + boffs[m + r];
            tms[r] = tm[m + r];
            tr[r] = _mm256_set1_epi32(tms[r]);
        }
        float *buf_z = bufs[i];
        float *buf_p = bufs[i] + mt->nz * 8;
        float *buf_r = bufs[i] + (mt->nz + mt->np) * 8;
        const int32_t nz2 = mt->nz & ~1;
        for (int32_t g = 0; g < nz2; g += 2) {
            int32_t f0 = mt->fo_z[g], f1 = mt->fo_z[g + 1];
            __m256i q0 = _mm256_load_si256((const __m256i *)(mt->fq_z + g * 8));
            __m256i q1 = _mm256_load_si256((const __m256i *)(mt->fq_z + (g + 1) * 8));
            __m256 s0 = _mm256_load_ps(buf_z + g * 8), s1 = _mm256_load_ps(buf_z + (g + 1) * 8);
            for (int32_t r = 0; r < rem; r++) {
                s0 = _mm256_add_ps(s0, load8_blend_zero(pr[r], f0, q0, tr[r]));
                s1 = _mm256_add_ps(s1, load8_blend_zero(pr[r], f1, q1, tr[r]));
            }
            __m256 c0 = _mm256_cmp_ps(s0, tv, _CMP_GE_OQ), c1_m = _mm256_cmp_ps(s1, tv, _CMP_GE_OQ);
            if (__builtin_expect(_mm256_movemask_ps(_mm256_or_ps(c0, c1_m)) != 0, 0)) {
                int m0 = _mm256_movemask_ps(c0), m1 = _mm256_movemask_ps(c1_m);
                if (m0 && !record_mask8_line(m0, s0, sv, bank, c0_tile + mt->orig_z[g] * c0_step, c0_step, c1, c2, c3))
                    return 0;
                if (m1 && !record_mask8_line(m1, s1, sv, bank, c0_tile + mt->orig_z[g + 1] * c0_step, c0_step, c1, c2, c3))
                    return 0;
            }
        }
        if (nz2 < mt->nz) {
            int32_t fo0 = mt->fo_z[nz2];
            __m256i vq = _mm256_load_si256((const __m256i *)(mt->fq_z + nz2 * 8));
            __m256 s = _mm256_load_ps(buf_z + nz2 * 8);
            for (int32_t r = 0; r < rem; r++) s = _mm256_add_ps(s, load8_blend_zero(pr[r], fo0, vq, tr[r]));
            int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
            if (__builtin_expect(mask != 0, 0)) {
                if (!record_mask8_line(mask, s, sv, bank, c0_tile + mt->orig_z[nz2] * c0_step, c0_step, c1, c2, c3))
                    return 0;
            }
        }
        for (int32_t g = 0; g < mt->np; g++) {
            int32_t a0 = mt->f0_p[g], a1 = mt->f1_p[g];
            __m256i vq = _mm256_load_si256((const __m256i *)(mt->fq_p + g * 8));
            __m256 s = _mm256_load_ps(buf_p + g * 8);
            for (int32_t r = 0; r < rem; r++) s = _mm256_add_ps(s, load4x2_blend_zero(pr[r], a0, a1, vq, tr[r]));
            int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
            if (__builtin_expect(mask != 0, 0)) {
                if (!record_mask4x2_line(mask, s, sv, bank, c0_tile + mt->orig_p0[g] * c0_step,
                                         c0_tile + mt->orig_p1[g] * c0_step, c0_step, c1, c2, c3))
                    return 0;
            }
        }
        int32_t nr8 = mt->nr & ~7;
        for (int32_t u = 0; u < nr8; u += 8) {
            __m256i vo = _mm256_load_si256((const __m256i *)(mt->fo_r + u));
            __m256i vq = _mm256_load_si256((const __m256i *)(mt->fq_r + u));
            __m256 s = _mm256_load_ps(buf_r + u);
            for (int32_t r = 0; r < rem; r++) {
                s = _mm256_add_ps(s, _mm256_i32gather_ps(pr[r], _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, tr[r])), 4));
            }
            int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
            if (__builtin_expect(mask != 0, 0)) {
                if (!record_mask8_idx(mask, s, sv, bank, c0_tile, mt->orig_r + u, c0_step, c1, c2, c3)) return 0;
            }
        }
        for (int32_t u = nr8; u < mt->nr; u++) {
            int32_t fo = mt->fo_r[u], fq = mt->fq_r[u];
            float s = buf_r[u];
            for (int32_t r = 0; r < rem; r++) s += pr[r][fo + (fq > tms[r])];
            if (__builtin_expect(s >= thr, 0)) {
                if (!emit_line_surv(sv, bank, c0_tile + mt->orig_r[u] * c0_step, c1, c2, c3, s)) return 0;
            }
        }
    }
    return 1;
}

static __attribute__((noinline)) int sum_tile_nonint_blend_avx2(const float *const *rows, const int64_t *d_int,
                                                                const int32_t *thresh_m1, int32_t M_act, int64_t f_int0,
                                                                const int32_t *f_off, const int32_t *f_q, int32_t tlen,
                                                                float *buf, float thr, vn_surv_vec *sv,
                                                                const vn_bank_tile *bank, int32_t c0_tile,
                                                                int32_t c0_step, int32_t c1, int32_t c2, int32_t c3) {
    const __m256 tv = _mm256_set1_ps(thr);
    int32_t fo_z[VN_NONINT_TILE / 8];
    int32_t orig_z[VN_NONINT_TILE / 8];
    int32_t fq_z[VN_NONINT_TILE] __attribute__((aligned(64)));
    int32_t f0_p[VN_NONINT_TILE / 8];
    int32_t f1_p[VN_NONINT_TILE / 8];
    int32_t orig_p0[VN_NONINT_TILE / 8];
    int32_t orig_p1[VN_NONINT_TILE / 8];
    int32_t fq_p[VN_NONINT_TILE] __attribute__((aligned(64)));
    int32_t fo_r[VN_NONINT_TILE] __attribute__((aligned(64)));
    int32_t fq_r[VN_NONINT_TILE] __attribute__((aligned(64)));
    int32_t orig_r[VN_NONINT_TILE];
    int32_t nz = 0, np = 0, nr = 0;

    nonint_runpack(f_off, f_q, tlen, fo_z, orig_z, fq_z, &nz,
                   f0_p, f1_p, orig_p0, orig_p1, fq_p, &np,
                   fo_r, fq_r, orig_r, &nr);

    float *buf_z = buf;
    float *buf_p = buf + nz * 8;
    float *buf_r = buf + (nz + np) * 8;

    if (M_act <= 4) {
        const float *pr[4];
        __m256i vts[4];
        for (int32_t r = 0; r < M_act; r++) {
            pr[r] = rows[r] + f_int0 + d_int[r];
            vts[r] = _mm256_set1_epi32(thresh_m1[r]);
        }
        for (int32_t g = 0; g < nz; g++) {
            int32_t fo0 = fo_z[g];
            __m256i vq = _mm256_load_si256((const __m256i *)(fq_z + g * 8));
            __m256 s = load8_blend_zero(pr[0], fo0, vq, vts[0]);
            for (int32_t r = 1; r < M_act; r++) s = _mm256_add_ps(s, load8_blend_zero(pr[r], fo0, vq, vts[r]));
            int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
            if (__builtin_expect(mask != 0, 0)) {
                if (!record_mask8_line(mask, s, sv, bank, c0_tile + orig_z[g] * c0_step, c0_step, c1, c2, c3)) return 0;
            }
        }
        for (int32_t g = 0; g < np; g++) {
            int32_t a0 = f0_p[g], a1 = f1_p[g];
            __m256i vq = _mm256_load_si256((const __m256i *)(fq_p + g * 8));
            __m256 s = load4x2_blend_zero(pr[0], a0, a1, vq, vts[0]);
            for (int32_t r = 1; r < M_act; r++) s = _mm256_add_ps(s, load4x2_blend_zero(pr[r], a0, a1, vq, vts[r]));
            int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
            if (__builtin_expect(mask != 0, 0)) {
                if (!record_mask4x2_line(mask, s, sv, bank, c0_tile + orig_p0[g] * c0_step,
                                         c0_tile + orig_p1[g] * c0_step, c0_step, c1, c2, c3))
                    return 0;
            }
        }
        int32_t nr8 = nr & ~7;
        for (int32_t u = 0; u < nr8; u += 8) {
            __m256i vo = _mm256_load_si256((const __m256i *)(fo_r + u));
            __m256i vq = _mm256_load_si256((const __m256i *)(fq_r + u));
            __m256 s = _mm256_i32gather_ps(pr[0], _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, vts[0])), 4);
            for (int32_t r = 1; r < M_act; r++) {
                s = _mm256_add_ps(s, _mm256_i32gather_ps(pr[r], _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, vts[r])), 4));
            }
            int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
            if (__builtin_expect(mask != 0, 0)) {
                if (!record_mask8_idx(mask, s, sv, bank, c0_tile, orig_r + u, c0_step, c1, c2, c3)) return 0;
            }
        }
        for (int32_t u = nr8; u < nr; u++) {
            int32_t fo = fo_r[u], fq = fq_r[u];
            float s = pr[0][fo + (fq > thresh_m1[0])];
            for (int32_t r = 1; r < M_act; r++) s += pr[r][fo + (fq > thresh_m1[r])];
            if (__builtin_expect(s >= thr, 0)) {
                if (!emit_line_surv(sv, bank, c0_tile + orig_r[u] * c0_step, c1, c2, c3, s)) return 0;
            }
        }
        return 1;
    }

    {
        const float *p0 = rows[0] + f_int0 + d_int[0], *p1 = rows[1] + f_int0 + d_int[1];
        const float *p2 = rows[2] + f_int0 + d_int[2], *p3 = rows[3] + f_int0 + d_int[3];
        nonint_zero4_init(p0, p1, p2, p3, thresh_m1[0], thresh_m1[1], thresh_m1[2], thresh_m1[3],
                          fo_z, fq_z, nz, buf_z);
        nonint_4x2_rem4_init(p0, p1, p2, p3, thresh_m1[0], thresh_m1[1], thresh_m1[2], thresh_m1[3],
                             f0_p, f1_p, fq_p, np, fo_r, fq_r, nr, buf_p, buf_r);
    }
    int32_t m = 4;
    for (; m + 8 < M_act; m += 8) {
        const float *p0 = rows[m + 0] + f_int0 + d_int[m + 0], *p1 = rows[m + 1] + f_int0 + d_int[m + 1];
        const float *p2 = rows[m + 2] + f_int0 + d_int[m + 2], *p3 = rows[m + 3] + f_int0 + d_int[m + 3];
        const float *p4 = rows[m + 4] + f_int0 + d_int[m + 4], *p5 = rows[m + 5] + f_int0 + d_int[m + 5];
        const float *p6 = rows[m + 6] + f_int0 + d_int[m + 6], *p7 = rows[m + 7] + f_int0 + d_int[m + 7];
        nonint_zero8_accum(p0, p1, p2, p3, p4, p5, p6, p7, thresh_m1 + m, fo_z, fq_z, nz, buf_z);
        nonint_4x2_rem4_accum(p0, p1, p2, p3, thresh_m1[m + 0], thresh_m1[m + 1], thresh_m1[m + 2], thresh_m1[m + 3],
                              f0_p, f1_p, fq_p, np, fo_r, fq_r, nr, buf_p, buf_r);
        nonint_4x2_rem4_accum(p4, p5, p6, p7, thresh_m1[m + 4], thresh_m1[m + 5], thresh_m1[m + 6], thresh_m1[m + 7],
                              f0_p, f1_p, fq_p, np, fo_r, fq_r, nr, buf_p, buf_r);
    }
    if (m + 4 < M_act) {
        const float *p0 = rows[m + 0] + f_int0 + d_int[m + 0], *p1 = rows[m + 1] + f_int0 + d_int[m + 1];
        const float *p2 = rows[m + 2] + f_int0 + d_int[m + 2], *p3 = rows[m + 3] + f_int0 + d_int[m + 3];
        nonint_zero4_accum(p0, p1, p2, p3, thresh_m1[m + 0], thresh_m1[m + 1], thresh_m1[m + 2], thresh_m1[m + 3],
                           fo_z, fq_z, nz, buf_z);
        nonint_4x2_rem4_accum(p0, p1, p2, p3, thresh_m1[m + 0], thresh_m1[m + 1], thresh_m1[m + 2], thresh_m1[m + 3],
                              f0_p, f1_p, fq_p, np, fo_r, fq_r, nr, buf_p, buf_r);
        m += 4;
    }
    int32_t rem = M_act - m;
    const float *pr[4];
    __m256i tr[4];
    int32_t tms[4];
    for (int32_t r = 0; r < rem; r++) {
        pr[r] = rows[m + r] + f_int0 + d_int[m + r];
        tms[r] = thresh_m1[m + r];
        tr[r] = _mm256_set1_epi32(tms[r]);
    }
    for (int32_t g = 0; g < nz; g++) {
        int32_t fo0 = fo_z[g];
        __m256i vq = _mm256_load_si256((const __m256i *)(fq_z + g * 8));
        __m256 s = _mm256_load_ps(buf_z + g * 8);
        for (int32_t r = 0; r < rem; r++) s = _mm256_add_ps(s, load8_blend_zero(pr[r], fo0, vq, tr[r]));
        int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
        if (__builtin_expect(mask != 0, 0)) {
            if (!record_mask8_line(mask, s, sv, bank, c0_tile + orig_z[g] * c0_step, c0_step, c1, c2, c3)) return 0;
        }
    }
    for (int32_t g = 0; g < np; g++) {
        int32_t a0 = f0_p[g], a1 = f1_p[g];
        __m256i vq = _mm256_load_si256((const __m256i *)(fq_p + g * 8));
        __m256 s = _mm256_load_ps(buf_p + g * 8);
        for (int32_t r = 0; r < rem; r++) s = _mm256_add_ps(s, load4x2_blend_zero(pr[r], a0, a1, vq, tr[r]));
        int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
        if (__builtin_expect(mask != 0, 0)) {
            if (!record_mask4x2_line(mask, s, sv, bank, c0_tile + orig_p0[g] * c0_step,
                                     c0_tile + orig_p1[g] * c0_step, c0_step, c1, c2, c3))
                return 0;
        }
    }
    int32_t nr8 = nr & ~7;
    for (int32_t u = 0; u < nr8; u += 8) {
        __m256i vo = _mm256_load_si256((const __m256i *)(fo_r + u));
        __m256i vq = _mm256_load_si256((const __m256i *)(fq_r + u));
        __m256 s = _mm256_load_ps(buf_r + u);
        for (int32_t r = 0; r < rem; r++) {
            s = _mm256_add_ps(s, _mm256_i32gather_ps(pr[r], _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, tr[r])), 4));
        }
        int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
        if (__builtin_expect(mask != 0, 0)) {
            if (!record_mask8_idx(mask, s, sv, bank, c0_tile, orig_r + u, c0_step, c1, c2, c3)) return 0;
        }
    }
    for (int32_t u = nr8; u < nr; u++) {
        int32_t fo = fo_r[u], fq = fq_r[u];
        float s = buf_r[u];
        for (int32_t r = 0; r < rem; r++) s += pr[r][fo + (fq > tms[r])];
        if (__builtin_expect(s >= thr, 0)) {
            if (!emit_line_surv(sv, bank, c0_tile + orig_r[u] * c0_step, c1, c2, c3, s)) return 0;
        }
    }
    return 1;
}

static int sum_tile_nonint_gather_avx2(const float *const *rows, const int64_t *d_int, const int32_t *thresh_m1,
                                       int32_t M_act, int64_t f_int0, const int32_t *f_off, const int32_t *f_q,
                                       int32_t tlen, float *buf, float thr, vn_surv_vec *sv, const vn_bank_tile *bank,
                                       int32_t c0_tile, int32_t c0_step, int32_t c1, int32_t c2, int32_t c3) {
    const __m256 tv = _mm256_set1_ps(thr);
    const int32_t vlen = tlen & ~7;

    if (vlen > 0) {
        if (M_act == 1) {
            const float *p0 = rows[0] + f_int0 + d_int[0];
            __m256i t0 = _mm256_set1_epi32(thresh_m1[0]);
            for (int32_t j = 0; j < vlen; j += 8) {
                __m256i vo = _mm256_load_si256((const __m256i *)(f_off + j));
                __m256i vq = _mm256_load_si256((const __m256i *)(f_q + j));
                __m256 s = _mm256_i32gather_ps(p0, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t0)), 4);
                int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
                if (__builtin_expect(mask != 0, 0)) {
                    if (!record_mask8_line(mask, s, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3)) return 0;
                }
            }
        } else {
            int32_t m = 0;
            if (M_act >= 5) {
                const float *p0 = rows[0] + f_int0 + d_int[0];
                const float *p1 = rows[1] + f_int0 + d_int[1];
                const float *p2 = rows[2] + f_int0 + d_int[2];
                const float *p3 = rows[3] + f_int0 + d_int[3];
                __m256i t0 = _mm256_set1_epi32(thresh_m1[0]);
                __m256i t1 = _mm256_set1_epi32(thresh_m1[1]);
                __m256i t2 = _mm256_set1_epi32(thresh_m1[2]);
                __m256i t3 = _mm256_set1_epi32(thresh_m1[3]);
                for (int32_t j = 0; j < vlen; j += 8) {
                    __m256i vo = _mm256_load_si256((const __m256i *)(f_off + j));
                    __m256i vq = _mm256_load_si256((const __m256i *)(f_q + j));
                    __m256 s = _mm256_i32gather_ps(p0, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t0)), 4);
                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p1, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t1)), 4));
                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p2, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t2)), 4));
                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p3, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t3)), 4));
                    _mm256_store_ps(buf + j, s);
                }
                m = 4;
            } else {
                const float *p0 = rows[0] + f_int0 + d_int[0];
                __m256i t0 = _mm256_set1_epi32(thresh_m1[0]);
                for (int32_t j = 0; j < vlen; j += 8) {
                    __m256i vo = _mm256_load_si256((const __m256i *)(f_off + j));
                    __m256i vq = _mm256_load_si256((const __m256i *)(f_q + j));
                    _mm256_store_ps(buf + j,
                                    _mm256_i32gather_ps(p0, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t0)), 4));
                }
                m = 1;
            }
            for (; m + 4 < M_act; m += 4) {
                const float *p0 = rows[m + 0] + f_int0 + d_int[m + 0];
                const float *p1 = rows[m + 1] + f_int0 + d_int[m + 1];
                const float *p2 = rows[m + 2] + f_int0 + d_int[m + 2];
                const float *p3 = rows[m + 3] + f_int0 + d_int[m + 3];
                __m256i t0 = _mm256_set1_epi32(thresh_m1[m + 0]);
                __m256i t1 = _mm256_set1_epi32(thresh_m1[m + 1]);
                __m256i t2 = _mm256_set1_epi32(thresh_m1[m + 2]);
                __m256i t3 = _mm256_set1_epi32(thresh_m1[m + 3]);
                for (int32_t j = 0; j < vlen; j += 8) {
                    __m256i vo = _mm256_load_si256((const __m256i *)(f_off + j));
                    __m256i vq = _mm256_load_si256((const __m256i *)(f_q + j));
                    __m256 s = _mm256_load_ps(buf + j);
                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p0, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t0)), 4));
                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p1, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t1)), 4));
                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p2, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t2)), 4));
                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p3, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t3)), 4));
                    _mm256_store_ps(buf + j, s);
                }
            }
            int32_t rem = M_act - m;
            const float *pr[4];
            __m256i tr[4];
            for (int32_t r = 0; r < rem; r++) {
                pr[r] = rows[m + r] + f_int0 + d_int[m + r];
                tr[r] = _mm256_set1_epi32(thresh_m1[m + r]);
            }
            for (int32_t j = 0; j < vlen; j += 8) {
                __m256i vo = _mm256_load_si256((const __m256i *)(f_off + j));
                __m256i vq = _mm256_load_si256((const __m256i *)(f_q + j));
                __m256 s = _mm256_load_ps(buf + j);
                for (int32_t r = 0; r < rem; r++) {
                    s = _mm256_add_ps(s,
                                      _mm256_i32gather_ps(pr[r], _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, tr[r])),
                                                          4));
                }
                int mask = _mm256_movemask_ps(_mm256_cmp_ps(s, tv, _CMP_GE_OQ));
                if (__builtin_expect(mask != 0, 0)) {
                    if (!record_mask8_line(mask, s, sv, bank, c0_tile + j * c0_step, c0_step, c1, c2, c3)) return 0;
                }
            }
        }
    }

    for (int32_t j = vlen; j < tlen; j++) {
        int32_t fo = f_off[j], fq = f_q[j];
        float s = rows[0][f_int0 + d_int[0] + fo + (fq > thresh_m1[0])];
        for (int32_t m = 1; m < M_act; m++) {
            s += rows[m][f_int0 + d_int[m] + fo + (fq > thresh_m1[m])];
        }
        if (__builtin_expect(s >= thr, 0)) {
            if (!emit_line_surv(sv, bank, c0_tile + j * c0_step, c1, c2, c3, s)) return 0;
        }
    }
    return 1;
}
#endif

static int sum_line_nonint(const float *const *rows, const int64_t *d_int, const int32_t *thresh_m1, int32_t M_act,
                           double f_const, double g00, double c0_lo_sh, double c0_step_d, double inv_df, int64_t klo,
                           int64_t khi, int use_avx2, int use_blend, float thr, vn_surv_vec *sv,
                           const vn_bank_tile *bank, int32_t c0_lo, int32_t c0_step, int32_t c1, int32_t c2,
                           int32_t c3) {
    float buf[VN_NONINT_TILE] __attribute__((aligned(64)));
    int32_t f_off[VN_NONINT_TILE] __attribute__((aligned(64)));
    int32_t f_q[VN_NONINT_TILE] __attribute__((aligned(64)));

    for (int64_t k0 = klo; k0 < khi; k0 += VN_NONINT_TILE) {
        int32_t tlen = (khi - k0 < VN_NONINT_TILE) ? (int32_t)(khi - k0) : VN_NONINT_TILE;
        int64_t f_int0 = 0;
        int32_t fq0 = 0;
        nonint_split_f((f_const + g00 * (c0_lo_sh + (double)k0 * c0_step_d)) * inv_df, &f_int0, &fq0);
        f_off[0] = 0;
        f_q[0] = fq0;
        int32_t j_sp = 1;
#if VN_COMB_AVX2
        if (use_avx2 && tlen >= 8) {
            const __m256d vfc = _mm256_set1_pd(f_const);
            const __m256d vg00 = _mm256_set1_pd(g00);
            const __m256d vclo = _mm256_set1_pd(c0_lo_sh);
            const __m256d vcst = _mm256_set1_pd(c0_step_d);
            const __m256d vinv = _mm256_set1_pd(inv_df);
            const __m256d vfi0 = _mm256_set1_pd((double)f_int0);
            const __m256d vzero = _mm256_setzero_pd();
            const __m256d vone = _mm256_set1_pd(1.0);
            const __m256d vsc = _mm256_set1_pd(VN_FRAC_SCALE);
            const __m128i vqmax = _mm_set1_epi32(VN_FRAC_MAX - 1);
            const __m128i vqzero = _mm_setzero_si128();
            const __m256d v0123 = _mm256_setr_pd(0.0, 1.0, 2.0, 3.0);
            for (; j_sp + 4 <= tlen; j_sp += 4) {
                __m256d vk = _mm256_add_pd(_mm256_set1_pd((double)(k0 + j_sp)), v0123);
                __m256d fb = _mm256_mul_pd(_mm256_add_pd(vfc, _mm256_mul_pd(vg00, _mm256_add_pd(vclo, _mm256_mul_pd(vk, vcst)))), vinv);
                __m256d fi = _mm256_floor_pd(fb);
                __m256d ff = _mm256_sub_pd(fb, fi);
                ff = _mm256_max_pd(ff, vzero);
                __m256d ge1 = _mm256_cmp_pd(ff, vone, _CMP_GE_OQ);
                fi = _mm256_add_pd(fi, _mm256_and_pd(ge1, vone));
                ff = _mm256_andnot_pd(ge1, ff);
                __m128i voff = _mm256_cvttpd_epi32(_mm256_sub_pd(fi, vfi0));
                __m128i vq = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_mul_pd(ff, vsc)));
                vq = _mm_min_epi32(_mm_max_epi32(vq, vqzero), vqmax);
                _mm_storeu_si128((__m128i *)(f_off + j_sp), voff);
                _mm_storeu_si128((__m128i *)(f_q + j_sp), vq);
            }
        }
#endif
        for (int32_t j = j_sp; j < tlen; j++) {
            int64_t fi;
            int32_t fq;
            nonint_split_f((f_const + g00 * (c0_lo_sh + (double)(k0 + j) * c0_step_d)) * inv_df, &fi, &fq);
            f_off[j] = (int32_t)(fi - f_int0);
            f_q[j] = fq;
        }
        int32_t c0_tile = c0_lo + (int32_t)k0 * c0_step;
#if VN_COMB_AVX2
        if (use_avx2) {
            int ok = use_blend
                         ? sum_tile_nonint_blend_avx2(rows, d_int, thresh_m1, M_act, f_int0, f_off, f_q, tlen, buf, thr,
                                                      sv, bank, c0_tile, c0_step, c1, c2, c3)
                         : sum_tile_nonint_gather_avx2(rows, d_int, thresh_m1, M_act, f_int0, f_off, f_q, tlen, buf,
                                                       thr, sv, bank, c0_tile, c0_step, c1, c2, c3);
            if (!ok) return 0;
            continue;
        }
#else
        (void)use_avx2;
        (void)use_blend;
#endif
        /* Exact scalar twin (bit-identical to AVX2 path). */
        {
            const float *p0 = rows[0] + f_int0 + d_int[0];
            int32_t tm0 = thresh_m1[0];
            for (int32_t j = 0; j < tlen; j++) buf[j] = p0[f_off[j] + (f_q[j] > tm0)];
            for (int32_t m = 1; m < M_act; m++) {
                const float *pm = rows[m] + f_int0 + d_int[m];
                int32_t tmm = thresh_m1[m];
                for (int32_t j = 0; j < tlen; j++) buf[j] += pm[f_off[j] + (f_q[j] > tmm)];
            }
            for (int32_t j = 0; j < tlen; j++) {
                if (__builtin_expect(buf[j] >= thr, 0)) {
                    if (!emit_line_surv(sv, bank, c0_tile + j * c0_step, c1, c2, c3, buf[j])) return 0;
                }
            }
        }
    }
    return 1;
}

static inline void fill_line_rows_boffs_int(
    const float *const *seg_base, const float *const *const_rows, const double *t_act, const double *t2h_act,
    const double *u_act, const int64_t *pk_act, const int32_t *act_s, const double *cu_act,
    int32_t M_act, size_t sp_stride, const vn_col_lookup *col_lk,
    int all_u_zero, int use_avx2, double f0, double fd, double fdd, double inv_df,
    int32_t q0_stride, int64_t nk_col, int64_t row_len,
    const float **rows, int64_t *boffs, int64_t *klo_out, int64_t *khi_out, int64_t *max_bo_out) {
    int64_t klo = 0, khi = nk_col;
    int64_t max_bo = INT64_MIN;
    const int64_t max_bo_safe = row_len - 1 - (int64_t)q0_stride * (nk_col - 1);
    int32_t m = 0;
#if VN_COMB_AVX2
    if (use_avx2 && all_u_zero && (const_rows != NULL || col_lk->uniform_1d) && M_act >= 4) {
        const __m256d vf0 = _mm256_set1_pd(f0);
        const __m256d vfd = _mm256_set1_pd(fd);
        const __m256d vfdd = _mm256_set1_pd(fdd);
        const __m256d vinv_df = _mm256_set1_pd(inv_df);
        const __m256d vhalf = _mm256_set1_pd(0.5);
        const int multi_col = (const_rows == NULL && col_lk->n_col > 1 && col_lk->col_fd != NULL);
        const __m256d vfdc = _mm256_set1_pd((fd - col_lk->fd0) * col_lk->inv_dfd + 0.5);
        const __m256d vfddc = _mm256_set1_pd(fdd * col_lk->inv_dfd);
        const __m256d vzero = _mm256_setzero_pd();
        const __m256d vcmax = _mm256_set1_pd((double)(col_lk->n_col - 1));
        const float *const *base_src = const_rows ? const_rows : seg_base;
        int any_oob = 0;
        const double f0_b = f0 * inv_df;
        const int i32_fast = (fabs(f0_b) < 1.0e9 && row_len < 1000000000ll && pk_act[0] > -1000000000ll && pk_act[0] < 1000000000ll);
        if (!multi_col) {
            memcpy(rows, base_src, (size_t)M_act * sizeof(float *));
            if (i32_fast) {
                const __m128i vzero_i = _mm_setzero_si128();
                const __m128i vsafe_i = _mm_set1_epi32((int32_t)max_bo_safe);
                __m128i vmax_bo = _mm_set1_epi32(INT32_MIN);
                __m128i voob = _mm_setzero_si128();
                for (; m + 4 <= M_act; m += 4) {
                    __m256d vt = _mm256_loadu_pd(t_act + m);
                    __m256d vt2 = _mm256_loadu_pd(t2h_act + m);
                    __m256d nu = _mm256_fmadd_pd(vfdd, vt2, _mm256_fmadd_pd(vfd, vt, vf0));
                    __m256d fb = _mm256_floor_pd(_mm256_fmadd_pd(nu, vinv_df, vhalf));
                    __m128i fbi = _mm256_cvttpd_epi32(fb);
                    __m128i pki = _mm_set_epi32((int32_t)pk_act[m + 3], (int32_t)pk_act[m + 2],
                                                (int32_t)pk_act[m + 1], (int32_t)pk_act[m + 0]);
                    __m128i boi = _mm_add_epi32(fbi, pki);
                    vmax_bo = _mm_max_epi32(vmax_bo, boi);
                    voob = _mm_or_si128(voob, _mm_or_si128(_mm_cmplt_epi32(boi, vzero_i), _mm_cmpgt_epi32(boi, vsafe_i)));
                    _mm256_storeu_si256((__m256i *)(boffs + m), _mm256_cvtepi32_epi64(boi));
                }
                int32_t mba[4];
                _mm_storeu_si128((__m128i *)mba, vmax_bo);
                for (int j = 0; j < 4; j++) if ((int64_t)mba[j] > max_bo) max_bo = (int64_t)mba[j];
                any_oob = (_mm_movemask_epi8(voob) != 0);
            } else {
                for (; m + 4 <= M_act; m += 4) {
                    __m256d vt = _mm256_loadu_pd(t_act + m);
                    __m256d vt2 = _mm256_loadu_pd(t2h_act + m);
                    __m256d nu = _mm256_fmadd_pd(vfdd, vt2, _mm256_fmadd_pd(vfd, vt, vf0));
                    __m256d fb = _mm256_floor_pd(_mm256_fmadd_pd(nu, vinv_df, vhalf));
                    double fba[4];
                    _mm256_storeu_pd(fba, fb);
                    for (int j = 0; j < 4; j++) {
                        int64_t bo = (int64_t)fba[j] + pk_act[m + j];
                        boffs[m + j] = bo;
                        if (bo > max_bo) max_bo = bo;
                        any_oob |= (bo < 0) | (bo > max_bo_safe);
                    }
                }
            }
        } else {
            if (i32_fast) {
                const __m128i vzero_i = _mm_setzero_si128();
                const __m128i vsafe_i = _mm_set1_epi32((int32_t)max_bo_safe);
                __m128i vmax_bo = _mm_set1_epi32(INT32_MIN);
                __m128i voob = _mm_setzero_si128();
                for (; m + 4 <= M_act; m += 4) {
                    __m256d vt = _mm256_loadu_pd(t_act + m);
                    __m256d vt2 = _mm256_loadu_pd(t2h_act + m);
                    __m256d nu = _mm256_fmadd_pd(vfdd, vt2, _mm256_fmadd_pd(vfd, vt, vf0));
                    __m256d fb = _mm256_floor_pd(_mm256_fmadd_pd(nu, vinv_df, vhalf));
                    __m128i fbi = _mm256_cvttpd_epi32(fb);
                    __m128i pki = _mm_set_epi32((int32_t)pk_act[m + 3], (int32_t)pk_act[m + 2],
                                                (int32_t)pk_act[m + 1], (int32_t)pk_act[m + 0]);
                    __m128i boi = _mm_add_epi32(fbi, pki);
                    vmax_bo = _mm_max_epi32(vmax_bo, boi);
                    voob = _mm_or_si128(voob, _mm_or_si128(_mm_cmplt_epi32(boi, vzero_i), _mm_cmpgt_epi32(boi, vsafe_i)));
                    _mm256_storeu_si256((__m256i *)(boffs + m), _mm256_cvtepi32_epi64(boi));
                    int32_t cia[4];
                    __m256d cu = _mm256_fmadd_pd(vfddc, vt, vfdc);
                    if (cu_act) cu = _mm256_sub_pd(cu, _mm256_loadu_pd(cu_act + m));
                    __m256d cv = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(cu), vzero), vcmax);
                    _mm_storeu_si128((__m128i *)cia, _mm256_cvttpd_epi32(cv));
                    rows[m + 0] = seg_base[m + 0] + (size_t)cia[0] * sp_stride;
                    rows[m + 1] = seg_base[m + 1] + (size_t)cia[1] * sp_stride;
                    rows[m + 2] = seg_base[m + 2] + (size_t)cia[2] * sp_stride;
                    rows[m + 3] = seg_base[m + 3] + (size_t)cia[3] * sp_stride;
                }
                int32_t mba[4];
                _mm_storeu_si128((__m128i *)mba, vmax_bo);
                for (int j = 0; j < 4; j++) if ((int64_t)mba[j] > max_bo) max_bo = (int64_t)mba[j];
                any_oob = (_mm_movemask_epi8(voob) != 0);
            } else {
                for (; m + 4 <= M_act; m += 4) {
                    __m256d vt = _mm256_loadu_pd(t_act + m);
                    __m256d vt2 = _mm256_loadu_pd(t2h_act + m);
                    __m256d nu = _mm256_fmadd_pd(vfdd, vt2, _mm256_fmadd_pd(vfd, vt, vf0));
                    __m256d fb = _mm256_floor_pd(_mm256_fmadd_pd(nu, vinv_df, vhalf));
                    double fba[4];
                    _mm256_storeu_pd(fba, fb);
                    int32_t cia[4];
                    __m256d cu = _mm256_fmadd_pd(vfddc, vt, vfdc);
                    if (cu_act) cu = _mm256_sub_pd(cu, _mm256_loadu_pd(cu_act + m));
                    __m256d cv = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(cu), vzero), vcmax);
                    _mm_storeu_si128((__m128i *)cia, _mm256_cvttpd_epi32(cv));
                    for (int j = 0; j < 4; j++) {
                        int64_t bo = (int64_t)fba[j] + pk_act[m + j];
                        rows[m + j] = seg_base[m + j] + (size_t)cia[j] * sp_stride;
                        boffs[m + j] = bo;
                        if (bo > max_bo) max_bo = bo;
                        any_oob |= (bo < 0) | (bo > max_bo_safe);
                    }
                }
            }
        }
        if (__builtin_expect(any_oob, 0)) {
            for (int32_t j = 0; j < m; j++) {
                int64_t bo = boffs[j];
                if (bo < 0) {
                    int64_t lo_m = (-bo + q0_stride - 1) / q0_stride;
                    if (lo_m > klo) klo = lo_m;
                }
                if (bo > max_bo_safe) {
                    int64_t hi_m = (bo >= row_len) ? 0 : ((row_len - 1 - bo) / q0_stride + 1);
                    if (hi_m < khi) khi = hi_m;
                }
            }
        }
    }
#else
    (void)use_avx2;
    (void)all_u_zero;
    (void)cu_act;
#endif
    for (; m < M_act; m++) {
        double t = t_act[m];
        double nu = f0 + fd * t + fdd * t2h_act[m];
        int64_t bo = (int64_t)floor(nu * inv_df - u_act[m] + 0.5) + pk_act[m];
        if (const_rows) {
            rows[m] = const_rows[m];
        } else {
            int32_t ci = vn_col_lookup_find_seg(col_lk, act_s[m], fd + fdd * t, fdd);
            rows[m] = seg_base[m] + (size_t)ci * sp_stride;
        }
        boffs[m] = bo;
        if (bo > max_bo) max_bo = bo;
        if (bo < 0) {
            int64_t lo_m = (-bo + q0_stride - 1) / q0_stride;
            if (lo_m > klo) klo = lo_m;
        }
        if (bo > max_bo_safe) {
            int64_t hi_m = (bo >= row_len) ? 0 : ((row_len - 1 - bo) / q0_stride + 1);
            if (hi_m < khi) khi = hi_m;
        }
    }
    if (klo > nk_col) klo = nk_col;
    if (khi < klo) khi = klo;
    *klo_out = klo;
    *khi_out = khi;
    if (max_bo_out) *max_bo_out = max_bo;
}

/* ============================================================================
 * Fast exact full-bank StackSlide for VN_BANK_FFTGRID
 * (q0_stride == 1, bb.f_only_col0, variant != BCC, n3 == 1).
 * - Compact 16-byte survivor records (no per-hit vn_bank_eval_lam in hot loop)
 * - O(n) 11-bit LSD radix sort finalizer (replaces O(n log n) 56B qsort)
 * - 8-line L1D-shared m-outer accumulation for M_act > 8 and any nk >= 64
 * Bit-for-bit identical to main (exact IEEE-754 left-to-right sum order,
 * exact sort order (c0, c1, c2, c3), exact vn_bank_eval_lam coordinates).
 * ============================================================================ */

typedef struct {
    int32_t c0;
    int32_t c1;
    int32_t c2;
    float   stat;
} fg_surv16;

typedef struct {
    fg_surv16 *data;
    int64_t    n;
    int64_t    cap;
} fg_surv_vec16;

static inline int fg_surv_ensure(fg_surv_vec16 *sv, int64_t add) {
    if (__builtin_expect(sv->n + add <= sv->cap, 1)) return 1;
    int64_t ncap = (sv->cap > 0) ? sv->cap : 256;
    while (ncap < sv->n + add) {
        if (ncap > INT64_MAX / 2) return 0;
        ncap *= 2;
    }
    fg_surv16 *nd = (fg_surv16 *)realloc(sv->data, (size_t)ncap * sizeof *nd);
    if (!nd) return 0;
    sv->data = nd;
    sv->cap = ncap;
    return 1;
}

static inline int fg_surv_push(fg_surv_vec16 *sv, int32_t c0, int32_t c1, int32_t c2, float stat) {
    if (__builtin_expect(sv->n >= sv->cap, 0)) {
        if (!fg_surv_ensure(sv, 1)) return 0;
    }
    fg_surv16 *dst = &sv->data[sv->n++];
    dst->c0 = c0;
    dst->c1 = c1;
    dst->c2 = c2;
    dst->stat = stat;
    return 1;
}

static void fg_radix_pass11(const fg_surv16 *src, fg_surv16 *dst, int64_t n, int field, int32_t base, int shift) {
    int64_t cnt[2048];
    memset(cnt, 0, sizeof cnt);
    const uint32_t ubase = (uint32_t)base;
    if (field == 0) {
        for (int64_t i = 0; i < n; i++) cnt[(((uint32_t)src[i].c0 - ubase) >> shift) & 2047u]++;
    } else if (field == 1) {
        for (int64_t i = 0; i < n; i++) cnt[(((uint32_t)src[i].c1 - ubase) >> shift) & 2047u]++;
    } else {
        for (int64_t i = 0; i < n; i++) cnt[(((uint32_t)src[i].c2 - ubase) >> shift) & 2047u]++;
    }
    int64_t sum = 0;
    for (int b = 0; b < 2048; b++) {
        int64_t c = cnt[b];
        cnt[b] = sum;
        sum += c;
    }
    if (field == 0) {
        for (int64_t i = 0; i < n; i++) dst[cnt[(((uint32_t)src[i].c0 - ubase) >> shift) & 2047u]++] = src[i];
    } else if (field == 1) {
        for (int64_t i = 0; i < n; i++) dst[cnt[(((uint32_t)src[i].c1 - ubase) >> shift) & 2047u]++] = src[i];
    } else {
        for (int64_t i = 0; i < n; i++) dst[cnt[(((uint32_t)src[i].c2 - ubase) >> shift) & 2047u]++] = src[i];
    }
}

static int fg_cmp_surv16(const void *pa, const void *pb) {
    const fg_surv16 *a = (const fg_surv16 *)pa;
    const fg_surv16 *b = (const fg_surv16 *)pb;
    if (a->c0 != b->c0) return (a->c0 < b->c0) ? -1 : 1;
    if (a->c1 != b->c1) return (a->c1 < b->c1) ? -1 : 1;
    if (a->c2 != b->c2) return (a->c2 < b->c2) ? -1 : 1;
    return 0;
}

static vn_status fg_finalize_survivors(vn_survivors *out, vn_arena *arena, fg_surv16 *recs, int64_t n_recs,
                                       const vn_bank_tile *bank, int32_t c3_const) {
    if (n_recs == 0) {
        return vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
    }
    fg_surv16 *sorted = recs;
    fg_surv16 *tmp = NULL;
    if (n_recs > 1 && n_recs < 2048) {
        /* Avoid 16 KiB radix bucket memset for small survivor counts; skip sort if already ordered. */
        int ordered = 1;
        for (int64_t i = 1; i < n_recs; i++) {
            const fg_surv16 *p = &recs[i - 1], *q = &recs[i];
            if (p->c0 > q->c0 || (p->c0 == q->c0 && (p->c1 > q->c1 || (p->c1 == q->c1 && p->c2 > q->c2)))) {
                ordered = 0;
                break;
            }
        }
        if (!ordered) qsort(recs, (size_t)n_recs, sizeof *recs, fg_cmp_surv16);
    } else if (n_recs >= 2048) {
        int32_t min0 = recs[0].c0, max0 = min0;
        int32_t min1 = recs[0].c1, max1 = min1;
        int32_t min2 = recs[0].c2, max2 = min2;
        for (int64_t i = 1; i < n_recs; i++) {
            int32_t v0 = recs[i].c0, v1 = recs[i].c1, v2 = recs[i].c2;
            if (v0 < min0) min0 = v0;
            if (v0 > max0) max0 = v0;
            if (v1 < min1) min1 = v1;
            if (v1 > max1) max1 = v1;
            if (v2 < min2) min2 = v2;
            if (v2 > max2) max2 = v2;
        }
        uint32_t sp0 = (uint32_t)max0 - (uint32_t)min0;
        uint32_t sp1 = (uint32_t)max1 - (uint32_t)min1;
        uint32_t sp2 = (uint32_t)max2 - (uint32_t)min2;
        if (sp0 > 0u || sp1 > 0u || sp2 > 0u) {
            tmp = (fg_surv16 *)malloc((size_t)n_recs * sizeof *tmp);
            if (!tmp) return VN_ENOMEM;
            fg_surv16 *cur = recs;
            fg_surv16 *nxt = tmp;
            /* LSD order: c2 (least significant), then c1, then c0 (most significant). */
            if (sp2 > 0u) {
                fg_radix_pass11(cur, nxt, n_recs, 2, min2, 0);
                { fg_surv16 *sw = cur; cur = nxt; nxt = sw; }
                if (sp2 >= (1u << 11)) {
                    fg_radix_pass11(cur, nxt, n_recs, 2, min2, 11);
                    { fg_surv16 *sw = cur; cur = nxt; nxt = sw; }
                }
                if (sp2 >= (1u << 22)) {
                    fg_radix_pass11(cur, nxt, n_recs, 2, min2, 22);
                    { fg_surv16 *sw = cur; cur = nxt; nxt = sw; }
                }
            }
            if (sp1 > 0u) {
                fg_radix_pass11(cur, nxt, n_recs, 1, min1, 0);
                { fg_surv16 *sw = cur; cur = nxt; nxt = sw; }
                if (sp1 >= (1u << 11)) {
                    fg_radix_pass11(cur, nxt, n_recs, 1, min1, 11);
                    { fg_surv16 *sw = cur; cur = nxt; nxt = sw; }
                }
                if (sp1 >= (1u << 22)) {
                    fg_radix_pass11(cur, nxt, n_recs, 1, min1, 22);
                    { fg_surv16 *sw = cur; cur = nxt; nxt = sw; }
                }
            }
            if (sp0 > 0u) {
                fg_radix_pass11(cur, nxt, n_recs, 0, min0, 0);
                { fg_surv16 *sw = cur; cur = nxt; nxt = sw; }
                if (sp0 >= (1u << 11)) {
                    fg_radix_pass11(cur, nxt, n_recs, 0, min0, 11);
                    { fg_surv16 *sw = cur; cur = nxt; nxt = sw; }
                }
                if (sp0 >= (1u << 22)) {
                    fg_radix_pass11(cur, nxt, n_recs, 0, min0, 22);
                    { fg_surv16 *sw = cur; cur = nxt; nxt = sw; }
                }
            }
            sorted = cur;
        }
    }

    if (!out->stat || out->t.cap < n_recs) {
        int32_t stage = out->stage;
        int64_t need = n_recs > 0 ? n_recs : (out->t.cap > 0 ? out->t.cap : 1);
        vn_status st = vn_survivors_alloc(arena, need, stage, out);
        if (st != VN_OK) {
            free(tmp);
            return st;
        }
    }
    out->t.n = n_recs;
    const uint32_t shift_id = bank->shift_id;
    int32_t *oc0 = out->t.c[0], *oc1 = out->t.c[1], *oc2 = out->t.c[2], *oc3 = out->t.c[3];
    double  *ol0 = out->t.lam[0], *ol1 = out->t.lam[1], *ol2 = out->t.lam[2];
    int64_t *oparent = out->t.parent;
    uint32_t *oshift = out->t.shift_id;
    float   *ostat = out->stat;
    uint32_t *oflags = out->flags;
    uint32_t *oclust = out->cluster;
    int32_t *oaux = out->aux;
    for (int64_t i = 0; i < n_recs; i++) {
        int32_t c0 = sorted[i].c0, c1 = sorted[i].c1, c2 = sorted[i].c2;
        double lam[VN_NPHYS];
        vn_bank_eval_lam(bank, c0, c1, c2, lam);
        oc0[i] = c0;
        oc1[i] = c1;
        oc2[i] = c2;
        oc3[i] = c3_const;
        ol0[i] = lam[0];
        ol1[i] = lam[1];
        ol2[i] = lam[2];
        oparent[i] = -1;
        oshift[i] = shift_id;
        ostat[i] = sorted[i].stat;
        oflags[i] = 0;
        oclust[i] = 0;
        if (oaux) oaux[i] = 0;
    }
    free(tmp);
    return VN_OK;
}

/* fg_incoh_direct_full, AVX2 k-tiled path: L1D budget of one k-tile's M_act row windows, and the
 * single-thread c1 block (lines that re-read the same row windows from L1 instead of streaming the rows from DRAM
 * once per 16 lines). Tuned on mid-band multi-line geometries. */
#define FG_K2_KTILE_BYTES 32768
#define FG_K2_COL_BLK 64
#if VN_COMB_AVX2
static __attribute__((noinline)) int fg_surv_record_mask8(int mask, __m256 v, fg_surv_vec16 *sv,
                                                          int32_t c0_base, int32_t c1, int32_t c2) {
    if (!fg_surv_ensure(sv, 8)) return 0;
    float tmp[8];
    _mm256_storeu_ps(tmp, v);
    fg_surv16 *dst = sv->data + sv->n;
    int64_t cnt = 0;
    while (mask) {
        int b = __builtin_ctz(mask);
        dst[cnt].c0 = c0_base + b;
        dst[cnt].c1 = c1;
        dst[cnt].c2 = c2;
        dst[cnt].stat = tmp[b];
        cnt++;
        mask &= mask - 1;
    }
    sv->n += cnt;
    return 1;
}

/* Fused 2-line register-blocked 32-wide unit-stride sum (q0 == 1) with compact fg_surv16:
 * 8 YMM accumulators (sa0..3, sb0..3), zero buf[] traffic, single combined movemask per 64 templates,
 * and shared loads whenever pa[m] == pb[m]. Strictly preserves left-to-right IEEE-754 order. */
static __attribute__((noinline)) int fg_sum_line2_blk32_avx2(
    const float *const *pa_base, int64_t ra, const float *const *pb_base, int64_t rb, int32_t M_act, int32_t len,
    float thr, int32_t c0_a, int32_t c1_a, int32_t c0_b, int32_t c1_b, int32_t c2, fg_surv_vec16 *sv) {
    /* K2: the row pointers are per-line bases (row + bin offset + klo, set once per task) plus the line's k-tile
     * offset ra / rb, so the caller no longer rebuilds 2 x M_act pointers per k-tile. Same loads, same order. */
    const __m256 tv = _mm256_set1_ps(thr);
    int32_t k = 0;
    for (; k + 32 <= len; k += 32) {
        const float *qa0 = pa_base[0] + ra + k, *qb0 = pb_base[0] + rb + k;
        __m256 sa0 = _mm256_loadu_ps(qa0),      sa1 = _mm256_loadu_ps(qa0 + 8);
        __m256 sa2 = _mm256_loadu_ps(qa0 + 16), sa3 = _mm256_loadu_ps(qa0 + 24);
        __m256 sb0, sb1, sb2, sb3;
        if (qa0 == qb0) {
            sb0 = sa0; sb1 = sa1; sb2 = sa2; sb3 = sa3;
        } else {
            sb0 = _mm256_loadu_ps(qb0);      sb1 = _mm256_loadu_ps(qb0 + 8);
            sb2 = _mm256_loadu_ps(qb0 + 16); sb3 = _mm256_loadu_ps(qb0 + 24);
        }
        for (int32_t m = 1; m < M_act; m++) {
            const float *qa = pa_base[m] + ra + k, *qb = pb_base[m] + rb + k;
            if (qa == qb) {
                __m256 v0 = _mm256_loadu_ps(qa),      v1 = _mm256_loadu_ps(qa + 8);
                __m256 v2 = _mm256_loadu_ps(qa + 16), v3 = _mm256_loadu_ps(qa + 24);
                sa0 = _mm256_add_ps(sa0, v0); sb0 = _mm256_add_ps(sb0, v0);
                sa1 = _mm256_add_ps(sa1, v1); sb1 = _mm256_add_ps(sb1, v1);
                sa2 = _mm256_add_ps(sa2, v2); sb2 = _mm256_add_ps(sb2, v2);
                sa3 = _mm256_add_ps(sa3, v3); sb3 = _mm256_add_ps(sb3, v3);
            } else {
                sa0 = _mm256_add_ps(sa0, _mm256_loadu_ps(qa));      sb0 = _mm256_add_ps(sb0, _mm256_loadu_ps(qb));
                sa1 = _mm256_add_ps(sa1, _mm256_loadu_ps(qa + 8));  sb1 = _mm256_add_ps(sb1, _mm256_loadu_ps(qb + 8));
                sa2 = _mm256_add_ps(sa2, _mm256_loadu_ps(qa + 16)); sb2 = _mm256_add_ps(sb2, _mm256_loadu_ps(qb + 16));
                sa3 = _mm256_add_ps(sa3, _mm256_loadu_ps(qa + 24)); sb3 = _mm256_add_ps(sb3, _mm256_loadu_ps(qb + 24));
            }
        }
        __m256 anyA = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(sa0, tv, _CMP_GE_OQ), _mm256_cmp_ps(sa1, tv, _CMP_GE_OQ)),
                                   _mm256_or_ps(_mm256_cmp_ps(sa2, tv, _CMP_GE_OQ), _mm256_cmp_ps(sa3, tv, _CMP_GE_OQ)));
        __m256 anyB = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(sb0, tv, _CMP_GE_OQ), _mm256_cmp_ps(sb1, tv, _CMP_GE_OQ)),
                                   _mm256_or_ps(_mm256_cmp_ps(sb2, tv, _CMP_GE_OQ), _mm256_cmp_ps(sb3, tv, _CMP_GE_OQ)));
        if (__builtin_expect(_mm256_movemask_ps(_mm256_or_ps(anyA, anyB)) != 0, 0)) {
            int ma0 = _mm256_movemask_ps(_mm256_cmp_ps(sa0, tv, _CMP_GE_OQ));
            int ma1 = _mm256_movemask_ps(_mm256_cmp_ps(sa1, tv, _CMP_GE_OQ));
            int ma2 = _mm256_movemask_ps(_mm256_cmp_ps(sa2, tv, _CMP_GE_OQ));
            int ma3 = _mm256_movemask_ps(_mm256_cmp_ps(sa3, tv, _CMP_GE_OQ));
            if (ma0 && !fg_surv_record_mask8(ma0, sa0, sv, c0_a + k,      c1_a, c2)) return 0;
            if (ma1 && !fg_surv_record_mask8(ma1, sa1, sv, c0_a + k + 8,  c1_a, c2)) return 0;
            if (ma2 && !fg_surv_record_mask8(ma2, sa2, sv, c0_a + k + 16, c1_a, c2)) return 0;
            if (ma3 && !fg_surv_record_mask8(ma3, sa3, sv, c0_a + k + 24, c1_a, c2)) return 0;
            int mb0 = _mm256_movemask_ps(_mm256_cmp_ps(sb0, tv, _CMP_GE_OQ));
            int mb1 = _mm256_movemask_ps(_mm256_cmp_ps(sb1, tv, _CMP_GE_OQ));
            int mb2 = _mm256_movemask_ps(_mm256_cmp_ps(sb2, tv, _CMP_GE_OQ));
            int mb3 = _mm256_movemask_ps(_mm256_cmp_ps(sb3, tv, _CMP_GE_OQ));
            if (mb0 && !fg_surv_record_mask8(mb0, sb0, sv, c0_b + k,      c1_b, c2)) return 0;
            if (mb1 && !fg_surv_record_mask8(mb1, sb1, sv, c0_b + k + 8,  c1_b, c2)) return 0;
            if (mb2 && !fg_surv_record_mask8(mb2, sb2, sv, c0_b + k + 16, c1_b, c2)) return 0;
            if (mb3 && !fg_surv_record_mask8(mb3, sb3, sv, c0_b + k + 24, c1_b, c2)) return 0;
        }
    }
    for (; k + 8 <= len; k += 8) {
        __m256 sa0 = _mm256_loadu_ps(pa_base[0] + ra + k);
        __m256 sb0 = (pa_base[0] + ra == pb_base[0] + rb) ? sa0 : _mm256_loadu_ps(pb_base[0] + rb + k);
        for (int32_t m = 1; m < M_act; m++) {
            const float *qa = pa_base[m] + ra + k, *qb = pb_base[m] + rb + k;
            if (qa == qb) {
                __m256 v0 = _mm256_loadu_ps(qa);
                sa0 = _mm256_add_ps(sa0, v0);
                sb0 = _mm256_add_ps(sb0, v0);
            } else {
                sa0 = _mm256_add_ps(sa0, _mm256_loadu_ps(qa));
                sb0 = _mm256_add_ps(sb0, _mm256_loadu_ps(qb));
            }
        }
        int ma0 = _mm256_movemask_ps(_mm256_cmp_ps(sa0, tv, _CMP_GE_OQ));
        int mb0 = _mm256_movemask_ps(_mm256_cmp_ps(sb0, tv, _CMP_GE_OQ));
        if (__builtin_expect((ma0 | mb0) != 0, 0)) {
            if (ma0 && !fg_surv_record_mask8(ma0, sa0, sv, c0_a + k, c1_a, c2)) return 0;
            if (mb0 && !fg_surv_record_mask8(mb0, sb0, sv, c0_b + k, c1_b, c2)) return 0;
        }
    }
    for (; k < len; k++) {
        float sa = pa_base[0][ra + k], sb = pb_base[0][rb + k];
        for (int32_t m = 1; m < M_act; m++) {
            sa += pa_base[m][ra + k];
            sb += pb_base[m][rb + k];
        }
        if (__builtin_expect(sa >= thr, 0)) {
            if (!fg_surv_push(sv, c0_a + k, c1_a, c2, sa)) return 0;
        }
        if (__builtin_expect(sb >= thr, 0)) {
            if (!fg_surv_push(sv, c0_b + k, c1_b, c2, sb)) return 0;
        }
    }
    return 1;
}

/* K2: three adjacent c1 lines x 32 floats (12 YMM accumulators + the 4-vector shared row window). Adjacent lines'
 * row offsets differ by at most a bin or two, so consecutive lines often read the same row window: the 4 loads are
 * reused while the pointer is unchanged. Each line still adds its rows strictly left to right (m = 0, 1, ...), so every
 * template's fp32 sum is bit-identical to the single-line / scalar paths. Measured 1.4-1.5x over main's pair kernel on
 * e1400/e1500_smooth-like geometries (quad 16-wide: 1.33-1.44x; pair 32-wide with per-task bases: 1.2-1.3x). */
static __attribute__((noinline)) int fg_sum_line3_blk32_avx2(
    const float *const *b0, int64_t r0, const float *const *b1, int64_t r1, const float *const *b2, int64_t r2,
    int32_t M_act, int32_t len, float thr, const int32_t *c0s, int32_t c1_0, int32_t c2, fg_surv_vec16 *sv) {
    int32_t k = 0;
    for (; k + 32 <= len; k += 32) {
        const float *q0 = b0[0] + r0 + k, *q1 = b1[0] + r1 + k, *q2 = b2[0] + r2 + k;
        __m256 v0 = _mm256_loadu_ps(q0), v1 = _mm256_loadu_ps(q0 + 8), v2 = _mm256_loadu_ps(q0 + 16), v3 = _mm256_loadu_ps(q0 + 24);
        __m256 a0 = v0, a1 = v1, a2 = v2, a3 = v3;
        if (q1 != q0) { v0 = _mm256_loadu_ps(q1); v1 = _mm256_loadu_ps(q1 + 8); v2 = _mm256_loadu_ps(q1 + 16); v3 = _mm256_loadu_ps(q1 + 24); }
        __m256 e0 = v0, e1 = v1, e2 = v2, e3 = v3;
        if (q2 != q1) { v0 = _mm256_loadu_ps(q2); v1 = _mm256_loadu_ps(q2 + 8); v2 = _mm256_loadu_ps(q2 + 16); v3 = _mm256_loadu_ps(q2 + 24); }
        __m256 f0 = v0, f1 = v1, f2 = v2, f3 = v3;
        for (int32_t m = 1; m < M_act; m++) {
            q0 = b0[m] + r0 + k; q1 = b1[m] + r1 + k; q2 = b2[m] + r2 + k;
            v0 = _mm256_loadu_ps(q0); v1 = _mm256_loadu_ps(q0 + 8); v2 = _mm256_loadu_ps(q0 + 16); v3 = _mm256_loadu_ps(q0 + 24);
            a0 = _mm256_add_ps(a0, v0); a1 = _mm256_add_ps(a1, v1); a2 = _mm256_add_ps(a2, v2); a3 = _mm256_add_ps(a3, v3);
            if (q1 != q0) { v0 = _mm256_loadu_ps(q1); v1 = _mm256_loadu_ps(q1 + 8); v2 = _mm256_loadu_ps(q1 + 16); v3 = _mm256_loadu_ps(q1 + 24); }
            e0 = _mm256_add_ps(e0, v0); e1 = _mm256_add_ps(e1, v1); e2 = _mm256_add_ps(e2, v2); e3 = _mm256_add_ps(e3, v3);
            if (q2 != q1) { v0 = _mm256_loadu_ps(q2); v1 = _mm256_loadu_ps(q2 + 8); v2 = _mm256_loadu_ps(q2 + 16); v3 = _mm256_loadu_ps(q2 + 24); }
            f0 = _mm256_add_ps(f0, v0); f1 = _mm256_add_ps(f1, v1); f2 = _mm256_add_ps(f2, v2); f3 = _mm256_add_ps(f3, v3);
        }
        const __m256 tv = _mm256_set1_ps(thr);
        __m256 any = _mm256_or_ps(
            _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(a0, tv, _CMP_GE_OQ), _mm256_cmp_ps(a1, tv, _CMP_GE_OQ)),
                         _mm256_or_ps(_mm256_cmp_ps(a2, tv, _CMP_GE_OQ), _mm256_cmp_ps(a3, tv, _CMP_GE_OQ))),
            _mm256_or_ps(_mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(e0, tv, _CMP_GE_OQ), _mm256_cmp_ps(e1, tv, _CMP_GE_OQ)),
                                      _mm256_or_ps(_mm256_cmp_ps(e2, tv, _CMP_GE_OQ), _mm256_cmp_ps(e3, tv, _CMP_GE_OQ))),
                         _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(f0, tv, _CMP_GE_OQ), _mm256_cmp_ps(f1, tv, _CMP_GE_OQ)),
                                      _mm256_or_ps(_mm256_cmp_ps(f2, tv, _CMP_GE_OQ), _mm256_cmp_ps(f3, tv, _CMP_GE_OQ)))));
        if (__builtin_expect(_mm256_movemask_ps(any) != 0, 0)) {
            const __m256 acc[3][4] = {{a0, a1, a2, a3}, {e0, e1, e2, e3}, {f0, f1, f2, f3}};
            for (int l = 0; l < 3; l++) {
                for (int h = 0; h < 4; h++) {
                    int mk = _mm256_movemask_ps(_mm256_cmp_ps(acc[l][h], tv, _CMP_GE_OQ));
                    if (mk && !fg_surv_record_mask8(mk, acc[l][h], sv, c0s[l] + k + 8 * h, c1_0 + l, c2)) return 0;
                }
            }
        }
    }
    for (; k < len; k++) {
        const float *const *bs[3] = {b0, b1, b2};
        const int64_t rs[3] = {r0, r1, r2};
        for (int l = 0; l < 3; l++) {
            float sa = bs[l][0][rs[l] + k];
            for (int32_t m = 1; m < M_act; m++) sa += bs[l][m][rs[l] + k];
            if (__builtin_expect(sa >= thr, 0)) {
                if (!fg_surv_push(sv, c0s[l] + k, c1_0 + l, c2, sa)) return 0;
            }
        }
    }
    return 1;
}

#if VN_ID_AVX512
/* AVX-512 twin of fg_sum_line3_blk32_avx2 (FFT-grid row/blk stage 0): three adjacent c1 lines x 64 templates
 * (12 ZMM accumulators + the 4-register shared row window, reused while adjacent lines read the same window).
 * Each line adds its rows strictly left to right (m = 0, 1, ...): every template's fp32 sum is bit-identical to the
 * AVX2 / scalar paths. The < 64-template tail runs the AVX2 kernel. Survivors are recorded per 8 lanes with the same
 * coordinates; their emission order within a 64-block differs, which is irrelevant (fg_finalize_survivors sorts). */
VN_T512 static __attribute__((noinline)) int fg_sum_line3_blk64_x512(
    const float *const *b0, int64_t r0, const float *const *b1, int64_t r1, const float *const *b2, int64_t r2,
    int32_t M_act, int32_t len, float thr, const int32_t *c0s, int32_t c1_0, int32_t c2, fg_surv_vec16 *sv) {
    const __m512 tv = _mm512_set1_ps(thr);
    int32_t k = 0;
    for (; k + 64 <= len; k += 64) {
        const float *q0 = b0[0] + r0 + k, *q1 = b1[0] + r1 + k, *q2 = b2[0] + r2 + k;
        __m512 v0 = _mm512_loadu_ps(q0), v1 = _mm512_loadu_ps(q0 + 16), v2 = _mm512_loadu_ps(q0 + 32), v3 = _mm512_loadu_ps(q0 + 48);
        __m512 a0 = v0, a1 = v1, a2 = v2, a3 = v3;
        if (q1 != q0) { v0 = _mm512_loadu_ps(q1); v1 = _mm512_loadu_ps(q1 + 16); v2 = _mm512_loadu_ps(q1 + 32); v3 = _mm512_loadu_ps(q1 + 48); }
        __m512 e0 = v0, e1 = v1, e2 = v2, e3 = v3;
        if (q2 != q1) { v0 = _mm512_loadu_ps(q2); v1 = _mm512_loadu_ps(q2 + 16); v2 = _mm512_loadu_ps(q2 + 32); v3 = _mm512_loadu_ps(q2 + 48); }
        __m512 f0 = v0, f1 = v1, f2 = v2, f3 = v3;
        for (int32_t m = 1; m < M_act; m++) {
            q0 = b0[m] + r0 + k; q1 = b1[m] + r1 + k; q2 = b2[m] + r2 + k;
            v0 = _mm512_loadu_ps(q0); v1 = _mm512_loadu_ps(q0 + 16); v2 = _mm512_loadu_ps(q0 + 32); v3 = _mm512_loadu_ps(q0 + 48);
            a0 = _mm512_add_ps(a0, v0); a1 = _mm512_add_ps(a1, v1); a2 = _mm512_add_ps(a2, v2); a3 = _mm512_add_ps(a3, v3);
            if (q1 != q0) { v0 = _mm512_loadu_ps(q1); v1 = _mm512_loadu_ps(q1 + 16); v2 = _mm512_loadu_ps(q1 + 32); v3 = _mm512_loadu_ps(q1 + 48); }
            e0 = _mm512_add_ps(e0, v0); e1 = _mm512_add_ps(e1, v1); e2 = _mm512_add_ps(e2, v2); e3 = _mm512_add_ps(e3, v3);
            if (q2 != q1) { v0 = _mm512_loadu_ps(q2); v1 = _mm512_loadu_ps(q2 + 16); v2 = _mm512_loadu_ps(q2 + 32); v3 = _mm512_loadu_ps(q2 + 48); }
            f0 = _mm512_add_ps(f0, v0); f1 = _mm512_add_ps(f1, v1); f2 = _mm512_add_ps(f2, v2); f3 = _mm512_add_ps(f3, v3);
        }
        const __m512 acc[3][4] = {{a0, a1, a2, a3}, {e0, e1, e2, e3}, {f0, f1, f2, f3}};
        unsigned any = 0;
        for (int l = 0; l < 3; l++)
            for (int h = 0; h < 4; h++) any |= (unsigned)_mm512_cmp_ps_mask(acc[l][h], tv, _CMP_GE_OQ);
        if (__builtin_expect(any != 0, 0)) {
            for (int l = 0; l < 3; l++) {
                for (int h = 0; h < 4; h++) {
                    unsigned mk = (unsigned)_mm512_cmp_ps_mask(acc[l][h], tv, _CMP_GE_OQ);
                    if (!mk) continue;
                    __m256 lo = _mm512_castps512_ps256(acc[l][h]);
                    __m256 hi = _mm256_castpd_ps(_mm512_extractf64x4_pd(_mm512_castps_pd(acc[l][h]), 1));
                    if ((mk & 0xFFu) && !fg_surv_record_mask8((int)(mk & 0xFFu), lo, sv, c0s[l] + k + 16 * h, c1_0 + l, c2))
                        return 0;
                    if ((mk >> 8) && !fg_surv_record_mask8((int)(mk >> 8), hi, sv, c0s[l] + k + 16 * h + 8, c1_0 + l, c2))
                        return 0;
                }
            }
        }
    }
    if (k < len) {
        const int32_t c0k[3] = {c0s[0] + k, c0s[1] + k, c0s[2] + k};
        return fg_sum_line3_blk32_avx2(b0, r0 + k, b1, r1 + k, b2, r2 + k, M_act, len - k, thr, c0k, c1_0, c2, sv);
    }
    return 1;
}
#endif

/* K2: one line, 4 YMM accumulators, rows summed strictly left to right (m = 0, 1, ..., M_act - 1) exactly as
 * fg_sum_line_single_avx2's buf path does, but without the buf store / reload every 8 rows. */
static __attribute__((noinline)) int fg_sum_line1_blk32_avx2(
    const float *const *pa_base, int64_t ra, int32_t M_act, int32_t len, float thr,
    int32_t c0_a, int32_t c1_a, int32_t c2, fg_surv_vec16 *sv) {
    const __m256 tv = _mm256_set1_ps(thr);
    int32_t k = 0;
    for (; k + 32 <= len; k += 32) {
        const float *q0 = pa_base[0] + ra + k;
        __m256 s0 = _mm256_loadu_ps(q0),      s1 = _mm256_loadu_ps(q0 + 8);
        __m256 s2 = _mm256_loadu_ps(q0 + 16), s3 = _mm256_loadu_ps(q0 + 24);
        for (int32_t m = 1; m < M_act; m++) {
            const float *q = pa_base[m] + ra + k;
            s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q));
            s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q + 8));
            s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q + 16));
            s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q + 24));
        }
        int m0 = _mm256_movemask_ps(_mm256_cmp_ps(s0, tv, _CMP_GE_OQ));
        int m1 = _mm256_movemask_ps(_mm256_cmp_ps(s1, tv, _CMP_GE_OQ));
        int m2 = _mm256_movemask_ps(_mm256_cmp_ps(s2, tv, _CMP_GE_OQ));
        int m3 = _mm256_movemask_ps(_mm256_cmp_ps(s3, tv, _CMP_GE_OQ));
        if (__builtin_expect((m0 | m1 | m2 | m3) != 0, 0)) {
            if (m0 && !fg_surv_record_mask8(m0, s0, sv, c0_a + k,      c1_a, c2)) return 0;
            if (m1 && !fg_surv_record_mask8(m1, s1, sv, c0_a + k + 8,  c1_a, c2)) return 0;
            if (m2 && !fg_surv_record_mask8(m2, s2, sv, c0_a + k + 16, c1_a, c2)) return 0;
            if (m3 && !fg_surv_record_mask8(m3, s3, sv, c0_a + k + 24, c1_a, c2)) return 0;
        }
    }
    for (; k + 8 <= len; k += 8) {
        __m256 s0 = _mm256_loadu_ps(pa_base[0] + ra + k);
        for (int32_t m = 1; m < M_act; m++) s0 = _mm256_add_ps(s0, _mm256_loadu_ps(pa_base[m] + ra + k));
        int m0 = _mm256_movemask_ps(_mm256_cmp_ps(s0, tv, _CMP_GE_OQ));
        if (__builtin_expect(m0 != 0, 0)) {
            if (!fg_surv_record_mask8(m0, s0, sv, c0_a + k, c1_a, c2)) return 0;
        }
    }
    for (; k < len; k++) {
        float sa = pa_base[0][ra + k];
        for (int32_t m = 1; m < M_act; m++) sa += pa_base[m][ra + k];
        if (__builtin_expect(sa >= thr, 0)) {
            if (!fg_surv_push(sv, c0_a + k, c1_a, c2, sa)) return 0;
        }
    }
    return 1;
}

static int fg_sum_line_single_avx2(const float *const *rows, const int64_t *boffs, int32_t M_act,
                                   int64_t ka, int32_t len, int32_t c0_start, int32_t c1, int32_t c2,
                                   float thr, fg_surv_vec16 *sv) {
    const __m256 tv = _mm256_set1_ps(thr);
    if (M_act == 1) {
        const float *p0 = rows[0] + boffs[0] + ka;
        int32_t k = 0;
        for (; k + 32 <= len; k += 32) {
            __m256 v0 = _mm256_loadu_ps(p0 + k),      v1 = _mm256_loadu_ps(p0 + k + 8);
            __m256 v2 = _mm256_loadu_ps(p0 + k + 16), v3 = _mm256_loadu_ps(p0 + k + 24);
            __m256 c0 = _mm256_cmp_ps(v0, tv, _CMP_GE_OQ);
            __m256 c1v = _mm256_cmp_ps(v1, tv, _CMP_GE_OQ);
            __m256 c2v = _mm256_cmp_ps(v2, tv, _CMP_GE_OQ);
            __m256 c3v = _mm256_cmp_ps(v3, tv, _CMP_GE_OQ);
            __m256 any = _mm256_or_ps(_mm256_or_ps(c0, c1v), _mm256_or_ps(c2v, c3v));
            if (__builtin_expect(_mm256_movemask_ps(any) != 0, 0)) {
                int m0 = _mm256_movemask_ps(c0);
                int m1 = _mm256_movemask_ps(c1v);
                int m2 = _mm256_movemask_ps(c2v);
                int m3 = _mm256_movemask_ps(c3v);
                if (m0 && !fg_surv_record_mask8(m0, v0, sv, c0_start + k,      c1, c2)) return 0;
                if (m1 && !fg_surv_record_mask8(m1, v1, sv, c0_start + k + 8,  c1, c2)) return 0;
                if (m2 && !fg_surv_record_mask8(m2, v2, sv, c0_start + k + 16, c1, c2)) return 0;
                if (m3 && !fg_surv_record_mask8(m3, v3, sv, c0_start + k + 24, c1, c2)) return 0;
            }
        }
        for (; k + 8 <= len; k += 8) {
            __m256 v0 = _mm256_loadu_ps(p0 + k);
            int m0 = _mm256_movemask_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ));
            if (__builtin_expect(m0 != 0, 0)) {
                if (!fg_surv_record_mask8(m0, v0, sv, c0_start + k, c1, c2)) return 0;
            }
        }
        for (; k < len; k++) {
            if (__builtin_expect(p0[k] >= thr, 0)) {
                if (!fg_surv_push(sv, c0_start + k, c1, c2, p0[k])) return 0;
            }
        }
        return 1;
    }

    if (M_act <= 8) {
        const float *pt[8];
        for (int32_t m = 0; m < M_act; m++) pt[m] = rows[m] + boffs[m] + ka;
        int32_t k = 0;
        for (; k + 32 <= len; k += 32) {
            __m256 s0 = _mm256_loadu_ps(pt[0] + k),      s1 = _mm256_loadu_ps(pt[0] + k + 8);
            __m256 s2 = _mm256_loadu_ps(pt[0] + k + 16), s3 = _mm256_loadu_ps(pt[0] + k + 24);
            for (int32_t m = 1; m < M_act; m++) {
                const float *pm = pt[m] + k;
                s0 = _mm256_add_ps(s0, _mm256_loadu_ps(pm));
                s1 = _mm256_add_ps(s1, _mm256_loadu_ps(pm + 8));
                s2 = _mm256_add_ps(s2, _mm256_loadu_ps(pm + 16));
                s3 = _mm256_add_ps(s3, _mm256_loadu_ps(pm + 24));
            }
            int m0 = _mm256_movemask_ps(_mm256_cmp_ps(s0, tv, _CMP_GE_OQ));
            int m1 = _mm256_movemask_ps(_mm256_cmp_ps(s1, tv, _CMP_GE_OQ));
            int m2 = _mm256_movemask_ps(_mm256_cmp_ps(s2, tv, _CMP_GE_OQ));
            int m3 = _mm256_movemask_ps(_mm256_cmp_ps(s3, tv, _CMP_GE_OQ));
            if (__builtin_expect((m0 | m1 | m2 | m3) != 0, 0)) {
                if (m0 && !fg_surv_record_mask8(m0, s0, sv, c0_start + k,      c1, c2)) return 0;
                if (m1 && !fg_surv_record_mask8(m1, s1, sv, c0_start + k + 8,  c1, c2)) return 0;
                if (m2 && !fg_surv_record_mask8(m2, s2, sv, c0_start + k + 16, c1, c2)) return 0;
                if (m3 && !fg_surv_record_mask8(m3, s3, sv, c0_start + k + 24, c1, c2)) return 0;
            }
        }
        for (; k + 8 <= len; k += 8) {
            __m256 s0 = _mm256_loadu_ps(pt[0] + k);
            for (int32_t m = 1; m < M_act; m++) s0 = _mm256_add_ps(s0, _mm256_loadu_ps(pt[m] + k));
            int m0 = _mm256_movemask_ps(_mm256_cmp_ps(s0, tv, _CMP_GE_OQ));
            if (__builtin_expect(m0 != 0, 0)) {
                if (!fg_surv_record_mask8(m0, s0, sv, c0_start + k, c1, c2)) return 0;
            }
        }
        for (; k < len; k++) {
            float s = pt[0][k];
            for (int32_t m = 1; m < M_act; m++) s += pt[m][k];
            if (__builtin_expect(s >= thr, 0)) {
                if (!fg_surv_push(sv, c0_start + k, c1, c2, s)) return 0;
            }
        }
        return 1;
    }

    float buf[VN_INT_TILE] __attribute__((aligned(64)));
    for (int32_t k0 = 0; k0 < len; k0 += VN_INT_TILE) {
        int32_t tlen = (len - k0 < VN_INT_TILE) ? (len - k0) : VN_INT_TILE;
        int32_t vlen = tlen & ~31;
        int32_t c0_tile = c0_start + k0;
        if (vlen > 0) {
            const float *p0 = rows[0] + boffs[0] + ka + k0;
            const float *p1 = rows[1] + boffs[1] + ka + k0;
            const float *p2 = rows[2] + boffs[2] + ka + k0;
            const float *p3 = rows[3] + boffs[3] + ka + k0;
            const float *p4 = rows[4] + boffs[4] + ka + k0;
            const float *p5 = rows[5] + boffs[5] + ka + k0;
            const float *p6 = rows[6] + boffs[6] + ka + k0;
            const float *p7 = rows[7] + boffs[7] + ka + k0;
            for (int32_t k = 0; k < vlen; k += 32) {
                __m256 s0 = _mm256_loadu_ps(p0 + k),      s1 = _mm256_loadu_ps(p0 + k + 8);
                __m256 s2 = _mm256_loadu_ps(p0 + k + 16), s3 = _mm256_loadu_ps(p0 + k + 24);
                s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p1 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p1 + k + 8));
                s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p1 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p1 + k + 24));
                s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p2 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p2 + k + 8));
                s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p2 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p2 + k + 24));
                s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p3 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p3 + k + 8));
                s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p3 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p3 + k + 24));
                s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p4 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p4 + k + 8));
                s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p4 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p4 + k + 24));
                s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p5 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p5 + k + 8));
                s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p5 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p5 + k + 24));
                s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p6 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p6 + k + 8));
                s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p6 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p6 + k + 24));
                s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p7 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p7 + k + 8));
                s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p7 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p7 + k + 24));
                _mm256_store_ps(buf + k,      s0); _mm256_store_ps(buf + k + 8,  s1);
                _mm256_store_ps(buf + k + 16, s2); _mm256_store_ps(buf + k + 24, s3);
            }
            int32_t m = 8;
            for (; m + 8 < M_act; m += 8) {
                const float *q0 = rows[m + 0] + boffs[m + 0] + ka + k0;
                const float *q1 = rows[m + 1] + boffs[m + 1] + ka + k0;
                const float *q2 = rows[m + 2] + boffs[m + 2] + ka + k0;
                const float *q3 = rows[m + 3] + boffs[m + 3] + ka + k0;
                const float *q4 = rows[m + 4] + boffs[m + 4] + ka + k0;
                const float *q5 = rows[m + 5] + boffs[m + 5] + ka + k0;
                const float *q6 = rows[m + 6] + boffs[m + 6] + ka + k0;
                const float *q7 = rows[m + 7] + boffs[m + 7] + ka + k0;
                for (int32_t k = 0; k < vlen; k += 32) {
                    __m256 s0 = _mm256_load_ps(buf + k),      s1 = _mm256_load_ps(buf + k + 8);
                    __m256 s2 = _mm256_load_ps(buf + k + 16), s3 = _mm256_load_ps(buf + k + 24);
                    s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q0 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q0 + k + 8));
                    s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q0 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q0 + k + 24));
                    s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q1 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q1 + k + 8));
                    s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q1 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q1 + k + 24));
                    s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q2 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q2 + k + 8));
                    s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q2 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q2 + k + 24));
                    s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q3 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q3 + k + 8));
                    s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q3 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q3 + k + 24));
                    s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q4 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q4 + k + 8));
                    s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q4 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q4 + k + 24));
                    s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q5 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q5 + k + 8));
                    s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q5 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q5 + k + 24));
                    s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q6 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q6 + k + 8));
                    s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q6 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q6 + k + 24));
                    s0 = _mm256_add_ps(s0, _mm256_loadu_ps(q7 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(q7 + k + 8));
                    s2 = _mm256_add_ps(s2, _mm256_loadu_ps(q7 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(q7 + k + 24));
                    _mm256_store_ps(buf + k,      s0); _mm256_store_ps(buf + k + 8,  s1);
                    _mm256_store_ps(buf + k + 16, s2); _mm256_store_ps(buf + k + 24, s3);
                }
            }
            const int32_t rem = M_act - m;
            const float *pr[8];
            for (int32_t r = 0; r < rem; r++) pr[r] = rows[m + r] + boffs[m + r] + ka + k0;
            for (int32_t k = 0; k < vlen; k += 32) {
                __m256 s0 = _mm256_load_ps(buf + k),      s1 = _mm256_load_ps(buf + k + 8);
                __m256 s2 = _mm256_load_ps(buf + k + 16), s3 = _mm256_load_ps(buf + k + 24);
                for (int32_t r = 0; r < rem; r++) {
                    s0 = _mm256_add_ps(s0, _mm256_loadu_ps(pr[r] + k));
                    s1 = _mm256_add_ps(s1, _mm256_loadu_ps(pr[r] + k + 8));
                    s2 = _mm256_add_ps(s2, _mm256_loadu_ps(pr[r] + k + 16));
                    s3 = _mm256_add_ps(s3, _mm256_loadu_ps(pr[r] + k + 24));
                }
                __m256 any = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(s0, tv, _CMP_GE_OQ), _mm256_cmp_ps(s1, tv, _CMP_GE_OQ)),
                                          _mm256_or_ps(_mm256_cmp_ps(s2, tv, _CMP_GE_OQ), _mm256_cmp_ps(s3, tv, _CMP_GE_OQ)));
                if (__builtin_expect(_mm256_movemask_ps(any) != 0, 0)) {
                    int m0 = _mm256_movemask_ps(_mm256_cmp_ps(s0, tv, _CMP_GE_OQ));
                    int m1 = _mm256_movemask_ps(_mm256_cmp_ps(s1, tv, _CMP_GE_OQ));
                    int m2 = _mm256_movemask_ps(_mm256_cmp_ps(s2, tv, _CMP_GE_OQ));
                    int m3 = _mm256_movemask_ps(_mm256_cmp_ps(s3, tv, _CMP_GE_OQ));
                    if (m0 && !fg_surv_record_mask8(m0, s0, sv, c0_tile + k,      c1, c2)) return 0;
                    if (m1 && !fg_surv_record_mask8(m1, s1, sv, c0_tile + k + 8,  c1, c2)) return 0;
                    if (m2 && !fg_surv_record_mask8(m2, s2, sv, c0_tile + k + 16, c1, c2)) return 0;
                    if (m3 && !fg_surv_record_mask8(m3, s3, sv, c0_tile + k + 24, c1, c2)) return 0;
                }
            }
        }
        for (int32_t k = vlen; k < tlen; k++) {
            float s = rows[0][boffs[0] + ka + k0 + k];
            for (int32_t m = 1; m < M_act; m++) s += rows[m][boffs[m] + ka + k0 + k];
            if (__builtin_expect(s >= thr, 0)) {
                if (!fg_surv_push(sv, c0_tile + k, c1, c2, s)) return 0;
            }
        }
    }
    return 1;
}
#endif

static int fg_sum_line_scalar(const float *const *rows, const int64_t *boffs, int32_t M_act,
                              int64_t ka, int32_t len, int32_t c0_start, int32_t c1, int32_t c2,
                              float thr, fg_surv_vec16 *sv) {
    float buf[VN_INT_TILE];
    for (int32_t k0 = 0; k0 < len; k0 += VN_INT_TILE) {
        int32_t tlen = (len - k0 < VN_INT_TILE) ? (len - k0) : VN_INT_TILE;
        const float *p0 = rows[0] + boffs[0] + ka + k0;
        memcpy(buf, p0, (size_t)tlen * sizeof(float));
        for (int32_t m = 1; m < M_act; m++) {
            const float *pm = rows[m] + boffs[m] + ka + k0;
            for (int32_t k = 0; k < tlen; k++) buf[k] += pm[k];
        }
        int32_t c0_tile = c0_start + k0;
        for (int32_t k = 0; k < tlen; k++) {
            if (__builtin_expect(buf[k] >= thr, 0)) {
                if (!fg_surv_push(sv, c0_tile + k, c1, c2, buf[k])) return 0;
            }
        }
    }
    return 1;
}

static vn_status fg_incoh_direct_full(const vn_segspectra *sp, const vn_bank_tile *bank,
                                      const vn_box *box, const vn_tile_geom *tile,
                                      vn_arena *arena, size_t mark, vn_survivors *out, vn_counters *cnt,
                                      const vn_bank_bounds *bb, const vn_col_lookup *col_lk,
                                      const int32_t *act_s, int32_t M_act, float thr, double inv_df, int use_avx2) {
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t seg_stride = (size_t)sp->n_col * (size_t)sp->stride;
    const int64_t nk = bb->n[0], n1 = bb->n[1], n2 = bb->n[2];
    const int32_t c3 = bb->lo[3];
    const int n_col_is_1 = (sp->n_col == 1);
#if VN_ID_AVX512
    const int use_x512 = use_avx2 && vn_id_avx512_enabled();
#endif

    int max_threads = 1;
#ifdef _OPENMP
    max_threads = omp_get_max_threads();
    if (max_threads < 1) max_threads = 1;
#endif

    #define FG_COL_BLK FG_K2_COL_BLK
    int64_t c1_blk = 1;
    if (n1 >= 2 && M_act >= 2 && M_act <= 2048 && nk >= 64) {
        int64_t max_blk = (n1 < FG_K2_COL_BLK) ? n1 : FG_K2_COL_BLK;
        if (max_threads > 1 && nk >= 16384 && max_blk > 8) max_blk = 8;
        if (max_threads == 1 || nk >= 4096) {
            c1_blk = max_blk;
        } else {
            int64_t target_c1_blks = ((int64_t)max_threads + n2 - 1) / n2;
            if (target_c1_blks < 1) target_c1_blks = 1;
            c1_blk = n1 / target_c1_blks;
            if (c1_blk > max_blk) c1_blk = max_blk;
            if (c1_blk < 1) c1_blk = 1;
        }
    }
    const int64_t n_c1_blks = (n1 + c1_blk - 1) / c1_blk;
    const int64_t base_tasks = n_c1_blks * n2;
    int64_t k_splits = 1;
    if (max_threads > 1 && base_tasks < (int64_t)2 * max_threads && nk >= 8192) {
        int64_t need = ((int64_t)2 * max_threads + base_tasks - 1) / base_tasks;
        int64_t max_ks = nk / 2048;
        if (max_ks < 1) max_ks = 1;
        k_splits = (need < max_ks) ? need : max_ks;
        if (base_tasks == 1 && k_splits > (int64_t)max_threads) {
            k_splits = (k_splits / (int64_t)max_threads) * (int64_t)max_threads;
        }
        if (k_splits < 1) k_splits = 1;
    }
    const int64_t n_tasks = base_tasks * k_splits;
    if (n_tasks < max_threads) max_threads = (int)n_tasks;

    const size_t t_stride_m = (size_t)c1_blk * (size_t)M_act;
    const float **t_rows = (const float **)vn_arena_alloc(arena, (size_t)max_threads * t_stride_m * sizeof(float *), VN_ALIGN);
    int64_t *t_boffs = (int64_t *)vn_arena_alloc(arena, (size_t)max_threads * t_stride_m * sizeof(int64_t), VN_ALIGN);
    /* K2: per-line row bases rows[m] + boffs[m] + klo (in range whenever klo < khi), set once per task */
    const float **t_bases = (const float **)vn_arena_alloc(arena, (size_t)max_threads * t_stride_m * sizeof(float *), VN_ALIGN);
    if (!t_rows || !t_boffs || !t_bases) {
        vn_arena_release(arena, mark);
        return VN_ENOMEM;
    }

    fg_surv_vec16 *t_survs = (fg_surv_vec16 *)calloc((size_t)max_threads, sizeof *t_survs);
    uint64_t *t_tpls = (uint64_t *)calloc((size_t)max_threads, sizeof(uint64_t));
    if (!t_survs || !t_tpls) {
        free(t_survs);
        free(t_tpls);
        vn_arena_release(arena, mark);
        return VN_ENOMEM;
    }

    int oom_flag = 0;
    int col_err_flag = 0;

    #pragma omp parallel num_threads(max_threads) if (max_threads > 1)
    {
        vn_prec_thread_init();
        int tid = 0;
#ifdef _OPENMP
        tid = omp_get_thread_num();
#endif
        fg_surv_vec16 *sv = &t_survs[tid];
        const float **rows_blk = t_rows + (size_t)tid * t_stride_m;
        int64_t *boffs_blk = t_boffs + (size_t)tid * t_stride_m;
        const float **bases_blk = t_bases + (size_t)tid * t_stride_m;
        uint64_t local_tpl = 0;
        int local_oom = 0;
        int local_col_err = 0;

        #pragma omp for schedule(dynamic, 1)
        for (int64_t task = 0; task < n_tasks; task++) {
            if (local_oom || local_col_err) continue;
            int64_t ks = (k_splits > 1) ? (task % k_splits) : 0;
            int64_t btask = (k_splits > 1) ? (task / k_splits) : task;
            int64_t c1_bi = btask % n_c1_blks;
            int32_t c2 = bb->lo[2] + (int32_t)(btask / n_c1_blks);
            int32_t c1_start = bb->lo[1] + (int32_t)(c1_bi * c1_blk);
            int32_t nb = (int32_t)((n1 - c1_bi * c1_blk < c1_blk) ? (n1 - c1_bi * c1_blk) : c1_blk);

            int32_t c0_lo_v[FG_COL_BLK], c0_hi_v[FG_COL_BLK], c0_step_v[FG_COL_BLK];
            int64_t nk_col_v[FG_COL_BLK];
            int n_nonempty = 0;
            int all_unit = 1;
            for (int b = 0; b < nb; b++) {
                int32_t c_rest[3] = {c1_start + b, c2, c3};
                int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
                if (vn_comb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step) != VN_OK) {
                    local_col_err = 1;
                    break;
                }
                if (c0_lo > c0_hi) {
                    c0_lo_v[b] = c0_lo; c0_hi_v[b] = c0_hi; c0_step_v[b] = c0_step; nk_col_v[b] = 0;
                    continue;
                }
                int64_t nk_col = (int64_t)(c0_hi - c0_lo) / (int64_t)c0_step + 1;
                if (k_splits > 1) {
                    int64_t k_sub_lo = (nk_col * ks) / k_splits;
                    int64_t k_sub_hi = (nk_col * (ks + 1)) / k_splits;
                    if (k_sub_lo >= k_sub_hi) {
                        c0_lo_v[b] = 1; c0_hi_v[b] = 0; c0_step_v[b] = c0_step; nk_col_v[b] = 0;
                        continue;
                    }
                    c0_lo = c0_lo + (int32_t)k_sub_lo * c0_step;
                    c0_hi = c0_lo + (int32_t)(k_sub_hi - k_sub_lo - 1) * c0_step;
                    nk_col = k_sub_hi - k_sub_lo;
                }
                c0_lo_v[b] = c0_lo; c0_hi_v[b] = c0_hi; c0_step_v[b] = c0_step; nk_col_v[b] = nk_col;
                local_tpl += (uint64_t)nk_col;
                n_nonempty++;
                if (c0_step != 1 || nk_col > nk) all_unit = 0;
            }
            if (local_col_err || n_nonempty == 0) continue;

            if (all_unit) {
                int64_t klo_v[FG_COL_BLK], khi_v[FG_COL_BLK], bin0_v[FG_COL_BLK], koff_v[FG_COL_BLK];
                int64_t bin_min = INT64_MAX;
                int has_int = 0;
                for (int b = 0; b < nb && !local_oom; b++) {
                    klo_v[b] = 0; khi_v[b] = 0;
                    if (nk_col_v[b] == 0) continue;
                    int32_t c1 = c1_start + b, c0_lo = c0_lo_v[b];
                    int64_t nk_col = nk_col_v[b];
                    const float **rows = rows_blk + (size_t)b * (size_t)M_act;
                    int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
                    double lam0[VN_NPHYS];
                    vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
                    double f0 = lam0[0], fd = lam0[1], fdd = lam0[2];

                    int64_t klo = 0, khi = nk_col;
                    for (int32_t m = 0; m < M_act; m++) {
                        int32_t s = act_s[m];
                        double t = sp->t_mid[s];
                        int32_t ci = n_col_is_1 ? 0 : vn_col_lookup_find_seg(col_lk, s, fd + fdd * t, fdd);
                        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                        int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                        double nu = f0 + fd * t + 0.5 * fdd * t * t;
                        int64_t bo = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                        rows[m] = sp->data + (size_t)s * seg_stride + (size_t)ci * (size_t)sp->stride;
                        boffs[m] = bo;
                        if (bo < 0 && -bo > klo) klo = -bo;
                        if (bo + nk_col - 1 >= row_len) {
                            int64_t hi_m = (bo >= row_len) ? 0 : (row_len - bo);
                            if (hi_m < khi) khi = hi_m;
                        }
                    }
                    if (klo > nk_col) klo = nk_col;
                    if (khi < klo) khi = klo;
                    klo_v[b] = klo;
                    khi_v[b] = khi;

                    /* Exact left & right boundary fringes. */
                    for (int64_t k = 0; k < klo; k++) {
                        float sum = 0.0f;
                        for (int32_t m = 0; m < M_act; m++) {
                            int64_t idx = boffs[m] + k;
                            if (idx >= 0 && idx < row_len) sum += rows[m][idx];
                        }
                        if (__builtin_expect(sum >= thr, 0)) {
                            if (!fg_surv_push(sv, c0_lo + (int32_t)k, c1, c2, sum)) { local_oom = 1; break; }
                        }
                    }
                    for (int64_t k = khi; k < nk_col && !local_oom; k++) {
                        float sum = 0.0f;
                        for (int32_t m = 0; m < M_act; m++) {
                            int64_t idx = boffs[m] + k;
                            if (idx >= 0 && idx < row_len) sum += rows[m][idx];
                        }
                        if (__builtin_expect(sum >= thr, 0)) {
                            if (!fg_surv_push(sv, c0_lo + (int32_t)k, c1, c2, sum)) { local_oom = 1; break; }
                        }
                    }
                    if (klo < khi) {
                        const float **bases = bases_blk + (size_t)b * (size_t)M_act;
                        for (int32_t m = 0; m < M_act; m++) bases[m] = rows[m] + (boffs[m] + klo);
                        int64_t b0 = boffs[0] + klo;
                        bin0_v[b] = b0;
                        if (b0 < bin_min) bin_min = b0;
                        has_int = 1;
                    }
                }
                if (local_oom || !has_int) continue;

                int64_t max_koff = 0, k_end_max = 0;
                for (int b = 0; b < nb; b++) {
                    if (klo_v[b] >= khi_v[b]) { koff_v[b] = 0; continue; }
                    int64_t ko = bin0_v[b] - bin_min;
                    koff_v[b] = ko;
                    if (ko > max_koff) max_koff = ko;
                    int64_t ke = ko + (khi_v[b] - klo_v[b]);
                    if (ke > k_end_max) k_end_max = ke;
                }

#if VN_COMB_AVX2
                if (use_avx2 && nb >= 2 && n_nonempty >= 2 && M_act >= 2 && max_koff <= 8192) {
                    /* K2: k-tile sized for L1D residency of the M_act row windows (all lines of the c1 block re-read
                     * them at shifts of a few bins), >= 32 floats; the row bases are per-task (no per-k-tile pointer
                     * rebuild), so short k-tiles cost no setup. Pairs share loads where rows coincide. */
                    int64_t k_tile = FG_K2_KTILE_BYTES / ((int64_t)M_act * 4);
                    k_tile = (k_tile / 32) * 32;
                    if (k_tile < 32) k_tile = 32;
                    if (k_tile > 512) k_tile = 512;
                    for (int64_t kt = 0; kt < k_end_max && !local_oom; kt += k_tile) {
                        int b_act[FG_COL_BLK];
                        int64_t rel_act[FG_COL_BLK];
                        int32_t tlen_act[FG_COL_BLK];
                        int32_t n_act = 0;
                        for (int b = 0; b < nb; b++) {
                            int64_t ilen = khi_v[b] - klo_v[b];
                            if (ilen <= 0) continue;
                            int64_t rel_a = kt - koff_v[b];
                            if (rel_a < 0) rel_a = 0;
                            int64_t rel_b = kt + k_tile - koff_v[b];
                            if (rel_b > ilen) rel_b = ilen;
                            if (rel_a >= rel_b) continue;
                            b_act[n_act] = b;
                            rel_act[n_act] = rel_a;
                            tlen_act[n_act] = (int32_t)(rel_b - rel_a);
                            n_act++;
                        }
                        int32_t ai = 0;
                        while (ai < n_act && !local_oom) {
                            if (ai + 2 < n_act && tlen_act[ai] == tlen_act[ai + 1] && tlen_act[ai] == tlen_act[ai + 2] &&
                                b_act[ai + 2] == b_act[ai] + 2) {
                                int32_t c0s[3];
                                const float *const *bq[3];
                                for (int l = 0; l < 3; l++) {
                                    int bl = b_act[ai + l];
                                    c0s[l] = c0_lo_v[bl] + (int32_t)(klo_v[bl] + rel_act[ai + l]);
                                    bq[l] = bases_blk + (size_t)bl * (size_t)M_act;
                                }
                                int ok3;
#if VN_ID_AVX512
                                if (use_x512)
                                    ok3 = fg_sum_line3_blk64_x512(bq[0], rel_act[ai], bq[1], rel_act[ai + 1], bq[2],
                                                                  rel_act[ai + 2], M_act, tlen_act[ai], thr, c0s,
                                                                  c1_start + b_act[ai], c2, sv);
                                else
#endif
                                    ok3 = fg_sum_line3_blk32_avx2(bq[0], rel_act[ai], bq[1], rel_act[ai + 1], bq[2],
                                                                  rel_act[ai + 2], M_act, tlen_act[ai], thr, c0s,
                                                                  c1_start + b_act[ai], c2, sv);
                                if (!ok3) {
                                    local_oom = 1;
                                    break;
                                }
                                ai += 3;
                            } else if (ai + 1 < n_act && tlen_act[ai] == tlen_act[ai + 1]) {
                                int ba = b_act[ai], bb2 = b_act[ai + 1];
                                int64_t kaa = klo_v[ba] + rel_act[ai], kab = klo_v[bb2] + rel_act[ai + 1];
                                if (!fg_sum_line2_blk32_avx2(bases_blk + (size_t)ba * (size_t)M_act, rel_act[ai],
                                                             bases_blk + (size_t)bb2 * (size_t)M_act, rel_act[ai + 1],
                                                             M_act, tlen_act[ai], thr,
                                                             c0_lo_v[ba] + (int32_t)kaa, c1_start + ba,
                                                             c0_lo_v[bb2] + (int32_t)kab, c1_start + bb2, c2, sv)) {
                                    local_oom = 1;
                                    break;
                                }
                                ai += 2;
                            } else {
                                int b = b_act[ai];
                                int64_t ka = klo_v[b] + rel_act[ai];
                                if (!fg_sum_line1_blk32_avx2(bases_blk + (size_t)b * (size_t)M_act, rel_act[ai], M_act,
                                                             tlen_act[ai], thr, c0_lo_v[b] + (int32_t)ka,
                                                             c1_start + b, c2, sv)) {
                                    local_oom = 1;
                                    break;
                                }
                                ai++;
                            }
                        }
                    }
                    continue;
                }
                if (use_avx2) {
                    for (int b = 0; b < nb && !local_oom; b++) {
                        int64_t ilen = khi_v[b] - klo_v[b];
                        if (ilen <= 0) continue;
                        if (!fg_sum_line_single_avx2(rows_blk + (size_t)b * (size_t)M_act,
                                                     boffs_blk + (size_t)b * (size_t)M_act, M_act, klo_v[b],
                                                     (int32_t)ilen, c0_lo_v[b] + (int32_t)klo_v[b], c1_start + b, c2,
                                                     thr, sv)) {
                            local_oom = 1;
                            break;
                        }
                    }
                    continue;
                }
#else
                (void)use_avx2;
                (void)bases_blk;
                (void)koff_v;
                (void)max_koff;
                (void)k_end_max;
#endif
                for (int b = 0; b < nb && !local_oom; b++) {
                    int64_t ilen = khi_v[b] - klo_v[b];
                    if (ilen <= 0) continue;
                    if (!fg_sum_line_scalar(rows_blk + (size_t)b * (size_t)M_act,
                                            boffs_blk + (size_t)b * (size_t)M_act, M_act, klo_v[b], (int32_t)ilen,
                                            c0_lo_v[b] + (int32_t)klo_v[b], c1_start + b, c2, thr, sv)) {
                        local_oom = 1;
                        break;
                    }
                }
            } else {
                /* General fallback if any column has c0_step != 1. */
                for (int b = 0; b < nb && !local_oom; b++) {
                    if (nk_col_v[b] == 0) continue;
                    int32_t c1 = c1_start + b;
                    for (int32_t c0 = c0_lo_v[b]; c0 <= c0_hi_v[b]; c0 += c0_step_v[b]) {
                        double lam[VN_NPHYS];
                        vn_bank_eval_lam(bank, c0, c1, c2, lam);
                        double f = lam[0], fd = lam[1], fdd = lam[2];
                        float sum = 0.0f;
                        for (int32_t m = 0; m < M_act; m++) {
                            int32_t s = act_s[m];
                            double t = sp->t_mid[s];
                            int32_t ci = n_col_is_1 ? 0 : vn_col_lookup_find_seg(col_lk, s, fd + fdd * t, fdd);
                            double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                            int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                            double nu = f + fd * t + 0.5 * fdd * t * t;
                            int64_t idx = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                            if (idx >= 0 && idx < row_len) {
                                sum += sp->data[((size_t)s * (size_t)sp->n_col + (size_t)ci) * (size_t)sp->stride +
                                                (size_t)idx];
                            }
                        }
                        if (__builtin_expect(sum >= thr, 0)) {
                            if (!fg_surv_push(sv, c0, c1, c2, sum)) { local_oom = 1; break; }
                        }
                    }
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

    vn_arena_release(arena, mark);

    int64_t total_surv = 0;
    uint64_t total_tpl = 0;
    for (int t = 0; t < max_threads; t++) {
        total_surv += t_survs[t].n;
        total_tpl += t_tpls[t];
    }

    vn_status st = VN_OK;
    if (col_err_flag) {
        st = VN_EINVAL;
    } else if (oom_flag) {
        st = VN_ENOMEM;
    } else if (total_surv == 0) {
        st = vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
    } else if (max_threads == 1) {
        st = fg_finalize_survivors(out, arena, t_survs[0].data, total_surv, bank, c3);
    } else {
        fg_surv16 *merged = (fg_surv16 *)malloc((size_t)total_surv * sizeof *merged);
        if (!merged) {
            st = VN_ENOMEM;
        } else {
            int64_t pos = 0;
            for (int t = 0; t < max_threads; t++) {
                if (t_survs[t].n > 0) {
                    memcpy(merged + pos, t_survs[t].data, (size_t)t_survs[t].n * sizeof *merged);
                    pos += t_survs[t].n;
                }
            }
            st = fg_finalize_survivors(out, arena, merged, total_surv, bank, c3);
            free(merged);
        }
    }

    for (int t = 0; t < max_threads; t++) free(t_survs[t].data);
    free(t_survs);
    free(t_tpls);

    if (st == VN_OK) {
        vn_count(cnt, VN_U_TEMPLATE, total_tpl);
        vn_count(cnt, VN_U_SUM_TERM, total_tpl * (uint64_t)M_act);
    }
    return st;
}

vn_status vn_incoh_direct_full(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                               const vn_box *box, const vn_tile_geom *tile, const vn_select_spec *sel,
                               vn_arena *arena, vn_survivors *out, vn_counters *cnt) {
    vn_status vs = vn_comb_validate_spectra(sp, VN_EMIT_POWER, spec->N);
    if (vs != VN_OK) return vs;

    vn_bank_bounds bb;
    if (!vn_bank_bounds_init(bank, &bb)) {
        return vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
    }

    const int32_t N = spec->N;
    const int32_t s_start = (sp->n_seg - N) / 2;
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t seg_stride = (size_t)sp->n_col * (size_t)sp->stride;
    const double df = 1.0 / ((double)sp->P * sp->T_seg);
    const double inv_df = 1.0 / df;
    const float thr = vn_comb_thresh(sel);
    const int use_avx2 = vn_comb_use_avx2(spec->backend);
#if VN_ID_AVX512
    const int use_avx512 = use_avx2 && vn_id_avx512_enabled();
#endif
    /* s0k kernels (default on the sc_bcc stage 0; impl "ref" or VERNIER_S0K=0: previous kernels): exact uint16 screen +
     * shared pair / quad sums on the integer-stride line tasks */
    vn_s0k_opts s0k_o;
    vn_s0k_screen s0k_sc;
#if VN_ID_AVX512
    vn_s0k_opts_resolve(spec->impl, (int32_t)spec->variant, use_avx2, use_avx512, &s0k_o);
#else
    vn_s0k_opts_resolve(spec->impl, (int32_t)spec->variant, use_avx2, 0, &s0k_o);
#endif
    if (s0k_o.on && !vn_s0k_screen_make(thr, spec->N, &s0k_sc)) s0k_o.on = 0;

    vn_col_lookup col_lk;
    vn_col_lookup_init(&col_lk, sp);

    /* Collect active segment indices. */
    size_t mark = vn_arena_mark(arena);
    int32_t *act_s = (int32_t *)vn_arena_alloc(arena, (size_t)N * sizeof(int32_t), 0);
    if (!act_s) return VN_ENOMEM;
    int32_t M_act = 0;
    for (int32_t g = 0; g < N; g++) {
        int32_t s = s_start + g;
        if (!sp->seg_active || sp->seg_active[s]) act_s[M_act++] = s;
    }

    if (M_act == 0) {
        /* All segments inactive: statistic is 0 everywhere. */
        vn_surv_vec all;
        vn_surv_vec_init(&all);
        int oom = 0;
        uint64_t total_tpl = 0;
        vn_status col_st = VN_OK;
        for (int32_t c3 = bb.lo[3]; c3 < bb.hi[3] && !oom && col_st == VN_OK; c3++)
            for (int32_t c2 = bb.lo[2]; c2 < bb.hi[2] && !oom && col_st == VN_OK; c2++)
                for (int32_t c1 = bb.lo[1]; c1 < bb.hi[1] && !oom && col_st == VN_OK; c1++) {
                    int32_t c_rest[3] = {c1, c2, c3};
                    int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
                    col_st = vn_comb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step);
                    if (col_st != VN_OK || c0_lo > c0_hi) continue;
                    total_tpl += (uint64_t)((c0_hi - c0_lo) / c0_step + 1);
                    if (0.0f >= thr) {
                        for (int32_t c0 = c0_lo; c0 <= c0_hi && !oom; c0 += c0_step)
                            if (!emit_line_surv(&all, bank, c0, c1, c2, c3, 0.0f)) oom = 1;
                    }
                }
        vn_arena_release(arena, mark);
        vn_status st = (col_st != VN_OK) ? col_st
                       : (oom ? VN_ENOMEM : vn_comb_finalize_survivors(out, arena, all.data, all.n, bank->shift_id));
        vn_surv_vec_free(&all);
        if (st == VN_OK) {
            vn_count(cnt, VN_U_TEMPLATE, total_tpl);
        }
        return st;
    }

    if (s0k_o.on && !vn_s0k_screen_make(thr, M_act, &s0k_sc)) s0k_o.on = 0;
    vn_s0k_qcopy s0k_qc;
    memset(&s0k_qc, 0, sizeof s0k_qc);

    /* Precompute region once when (box, tile) is supplied (avoids millions of vn__region_make calls). */
    vn__region bank_reg;
    const vn__region *reg_ptr = NULL;
    if (box && tile && bank->gen[0][0] > 0.0) {
        if (vn__region_make(bank, box, tile, 1, &bank_reg) == VN_OK) reg_ptr = &bank_reg;
    }

    /* Precompute active segment metadata once before the parallel region. */
    double *t_act = (double *)vn_arena_alloc(arena, (size_t)M_act * sizeof(double), VN_ALIGN);
    double *t2h_act = (double *)vn_arena_alloc(arena, (size_t)M_act * sizeof(double), VN_ALIGN);
    double *u_act = (double *)vn_arena_alloc(arena, (size_t)M_act * sizeof(double), VN_ALIGN);
    double *cu_act = sp->col_fd_u ? (double *)vn_arena_alloc(arena, (size_t)M_act * sizeof(double), VN_ALIGN) : NULL;
    int64_t *pk_act = (int64_t *)vn_arena_alloc(arena, (size_t)M_act * sizeof(int64_t), VN_ALIGN);
    const float **seg_base = (const float **)vn_arena_alloc(arena, (size_t)M_act * sizeof(float *), VN_ALIGN);
    if (!t_act || !t2h_act || !u_act || (sp->col_fd_u && !cu_act) || !pk_act || !seg_base) {
        vn_arena_release(arena, mark);
        return VN_ENOMEM;
    }
    int all_u_zero = 1;
    for (int32_t m = 0; m < M_act; m++) {
        int32_t s = act_s[m];
        double t = sp->t_mid[s];
        t_act[m] = t;
        t2h_act[m] = 0.5 * t * t;
        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
        u_act[m] = u_s;
        if (cu_act) cu_act[m] = sp->col_fd_u[s];
        if (u_s != 0.0) all_u_zero = 0;
        pk_act[m] = (int64_t)sp->pad_bins - (sp->k0 ? sp->k0[s] : 0);
        seg_base[m] = sp->data + (size_t)s * seg_stride;
    }
    const size_t sp_stride = (size_t)sp->stride;

    /* Check integer f-stride along c[0] taking lattice parity step (2 on A3* and A2*, 1 otherwise) into account. */
    const int32_t lat_step = (bank->kind == VN_BANK_A3STAR || bank->kind == VN_BANK_A2STAR) ? 2 : 1;
    const int32_t c1_inc = (bank->kind == VN_BANK_A3STAR) ? 2 : 1;
    double f_step_bins = (double)lat_step * bank->gen[0][0] * inv_df;
    int32_t q0_stride = 0;
    if (bb.f_only_col0 && f_step_bins > 0.5) {
        double q_rnd = floor(f_step_bins + 0.5);
        if (q_rnd >= 1.0 && q_rnd < 1e6 && fabs(f_step_bins - q_rnd) <= 1.0e-7 * q_rnd) {
            q0_stride = (int32_t)q_rnd;
        }
    }

    if (bank->kind == VN_BANK_FFTGRID && q0_stride == 1 && bb.f_only_col0 &&
        spec->variant != VN_VAR_BCC && bb.n[3] == 1 && M_act >= 1) {
        return fg_incoh_direct_full(sp, bank, box, tile, arena, mark, out, cnt, &bb, &col_lk,
                                    act_s, M_act, thr, inv_df, use_avx2);
    }

    /* Resolve variant dispatch: row (L1-tiled) vs blk64 vs bcc. */
    int use_row = 0;
    if (spec->variant == VN_VAR_ROW) {
        use_row = 1;
    } else if (spec->variant == VN_VAR_BLK64) {
        use_row = 0;
    } else if (spec->variant == VN_VAR_BCC) {
        use_row = (q0_stride == 1 && (M_act == 1 || M_act >= 16));
    } else {
        /* VN_VAR_AUTO (or CHILD_BATCH fallback on full bank) */
        use_row = (q0_stride == 1 && (M_act == 1 || M_act >= 16));
    }

    const int64_t nk = bb.n[0];
    const int64_t n1 = bb.n[1], n2 = bb.n[2], n3 = bb.n[3];
    const int64_t n1_eff = (c1_inc == 2) ? ((n1 + 1) / 2) : n1;

    int max_threads = 1;
#ifdef _OPENMP
    max_threads = omp_get_max_threads();
    if (max_threads < 1) max_threads = 1;
#endif

    /* c1-blocked L1/L2 frequency tiling + frequency-chunk OpenMP splitting:
     * Pack only matching-parity c1 lines (c1_inc = 2 for A3*) and enable blocking whenever nk >= 32
     * so narrow slices and high-budget sc_bcc tiles also share L1D/L2 rows across c1_blk lines. */
    if (s0k_o.on && s0k_o.by_default && q0_stride != 1) s0k_o.on = 0;   /* default rule: q0 = 1 strides only */
    /* s0k code copy: q0 = 1 multi-line row path and (impl "s0k" / VERNIER_S0K=1) q0 = 2, 3 multi-line path */
    if (s0k_o.on && !(use_avx2 && ((q0_stride == 1 && use_row && M_act > 8) || ((q0_stride == 2 || q0_stride == 3) && M_act > 4)) &&
                      n1_eff >= 2 && bb.f_only_col0 && bank->gen[0][0] > 0.0 &&
                      vn_s0k_qcopy_alloc(&s0k_qc, seg_base, M_act, sp->n_col, sp_stride, row_len, q0_stride, s0k_sc.A,
                                         s0k_o.isa)))
        s0k_o.on = 0;
    #define VN_COL_BLK VN_S0K_NB_MAX   /* array bound; the block cap is 16 lines (main) or VN_S0K_NB_MAX (s0k) */
    /* s0k: larger c1 blocks on the q0 = 1 row path share each pair / quad array among more lines */
    const int s0k_blk = s0k_o.on;
    int64_t col_cap = s0k_blk ? VN_S0K_NB_MAX : 16;
    if (s0k_blk) {   /* VERNIER_S0K_NB: line block cap for tuning (2 .. VN_S0K_NB_MAX) */
        const char *e = getenv("VERNIER_S0K_NB");
        long v = (e && e[0]) ? atol(e) : 0;
        if (v >= 2 && v <= VN_S0K_NB_MAX) col_cap = v;
    }
    int64_t c1_blk = 1;
    if (n1_eff >= 2 && M_act >= 4 && M_act <= 2048 && nk >= 32 && bb.f_only_col0 && bank->gen[0][0] > 0.0) {
        int64_t max_blk = (n1_eff < col_cap) ? n1_eff : col_cap;
        if (max_threads > 1 && nk >= 16384 && max_blk > 8 && !s0k_blk) max_blk = 8;
        int64_t avail_outer = n2 * n3;
        if (max_threads > 1 && nk >= 16384) {
            /* Preserve full 8-line L1D/L2 sharing; parallelism comes from k_splits along frequency. */
            c1_blk = max_blk;
        } else {
            int64_t target_c1_blks = ((int64_t)max_threads + avail_outer - 1) / avail_outer;
            if (target_c1_blks < 1) target_c1_blks = 1;
            c1_blk = n1_eff / target_c1_blks;
            if (c1_blk > max_blk) c1_blk = max_blk;
            if (c1_blk < 1) c1_blk = 1;
        }
    }
    const int64_t n_c1_blks = (n1_eff + c1_blk - 1) / c1_blk;
    const int64_t base_tasks = n_c1_blks * n2 * n3;
    int64_t k_splits = 1;
    if (max_threads > 1 && base_tasks < (int64_t)2 * max_threads && nk >= 8192 && bb.f_only_col0 &&
        bank->gen[0][0] > 0.0) {
        int64_t need = ((int64_t)2 * max_threads + base_tasks - 1) / base_tasks;
        int64_t max_ks = nk / 2048;
        if (max_ks < 1) max_ks = 1;
        k_splits = (need < max_ks) ? need : max_ks;
        if (base_tasks == 1 && k_splits > (int64_t)max_threads) {
            /* Keep k_splits a clean multiple of max_threads when single-block to avoid tail load imbalance. */
            k_splits = (k_splits / (int64_t)max_threads) * (int64_t)max_threads;
        }
        if (k_splits < 1) k_splits = 1;
    }

    /* Bounded per-segment L2/L3 slab cache in tile arena (<= 4 MiB/worker, <= 8 MiB total).
     * When the 8-bit screen tier is eligible on q0 = 2, 3, store uint8 codes instead of fp32 in an 8-way LRU
     * slab inside the same <= 4 MiB/worker arena budget (zero extra global RAM) and replay candidates exactly in fp32. */
    float *t_deint = NULL;
#if VN_COMB_AVX2
    uint8_t *t_q8slab = NULL;
    vn_q8_screen q8_sc;
    memset(&q8_sc, 0, sizeof q8_sc);
    size_t d_slots = 0, d_sfloats = 0; int64_t d_ssub = 0, d_striples = 0; int32_t d_ways = 2;
    const float **t_drows = NULL; int64_t *t_dboffs = NULL; q3_slot_t *t_qslots = NULL;
    const uint8_t **t_q8ptrs = NULL;
    if (use_avx2 && (q0_stride == 2 || q0_stride == 3) && M_act > 8 && c1_blk >= 2 && bb.f_only_col0 && bank->gen[0][0] > 0.0 &&
        !s0k_o.on) {   /* s0k reads its code copy: no slab cache (and no k-splits for it) */
#if VN_ID_AVX512
        const int q8_avx512 = use_avx512;
#else
        const int q8_avx512 = 0;
#endif
        int q8_ok = vn_q8_screen_make(thr, M_act, spec->impl, (int32_t)spec->variant, use_avx2, q8_avx512, &q8_sc);
        if (q8_ok) {
            /* Same <= 4 MiB/thread (<= 8 MiB total) arena budget as the fp32 slab cache, but 1 byte/code gives 8-way LRU
             * caching (covers high-n_col designs where the 2-way fp32 cache fell back 100%, and cuts slab misses 3-5x). */
            size_t per_thr = ((size_t)8u << 20) / (size_t)max_threads;
            if (per_thr > ((size_t)4u << 20)) per_thr = (size_t)4u << 20;
            int32_t ways = 8;
            int64_t raw_ssub = (int64_t)((per_thr / ((size_t)ways * (size_t)M_act)) / (size_t)q0_stride);
            while (ways > 2 && raw_ssub < 640) {
                ways /= 2;
                raw_ssub = (int64_t)((per_thr / ((size_t)ways * (size_t)M_act)) / (size_t)q0_stride);
            }
            /* Odd multiple of 64 bytes: 64B-aligned while avoiding 4 KiB L1D set aliasing */
            int64_t ssub = (raw_ssub >= 192) ? (((raw_ssub - 64) & ~127ll) + 64ll) : 0;
            if (ssub >= 576) {
                d_ways = ways;
                d_slots = (size_t)ways * (size_t)M_act; d_ssub = ssub; d_striples = ssub - 72;
                d_sfloats = (size_t)q0_stride * (size_t)ssub;
                int64_t tgt = d_striples - 512;
                int64_t tgt_cap = (d_striples * 4) / 5;
                if (tgt > tgt_cap) tgt = tgt_cap;
                if (tgt < (d_striples * 3) / 5) tgt = (d_striples * 3) / 5;
                int64_t ksn = (tgt > 0) ? ((nk / (int64_t)lat_step + tgt - 1) / tgt) : 1;
                if (ksn > k_splits) k_splits = ksn;
            } else {
                q8_sc.ok = 0;
            }
        }
        if (!q8_sc.ok) {
            size_t per_thr = ((size_t)2u << 20) / (size_t)max_threads;
            if (per_thr > ((size_t)1u << 20)) per_thr = (size_t)1u << 20;
            int64_t ssub = (int64_t)((per_thr / (2u * (size_t)M_act)) / (size_t)q0_stride) & ~15ll;
            if (ssub >= 528) {
                d_slots = 2u * (size_t)M_act; d_ssub = ssub; d_striples = ssub - 16; d_sfloats = (size_t)q0_stride * (size_t)ssub;
                int64_t tgt = (d_striples * 3) / 5, ksn = (tgt > 0) ? ((nk / (int64_t)lat_step + tgt - 1) / tgt) : 1;
                if (ksn > k_splits) k_splits = ksn;
            }
        }
    }
#endif
    const int64_t n_tasks = base_tasks * k_splits;
    if (n_tasks < max_threads) max_threads = (int)n_tasks;

    /* Pre-allocate per-thread pointer/offset scratch in arena (2*M_act ptrs for fused 2-line q0=1). */
    const size_t t_stride_m = (size_t)c1_blk * (size_t)M_act;
    const float **t_ptrs = (const float **)vn_arena_alloc(arena, (size_t)max_threads * 2u * (size_t)M_act * sizeof(float *), VN_ALIGN);
    int64_t *t_boffs = (int64_t *)vn_arena_alloc(arena, (size_t)max_threads * t_stride_m * sizeof(int64_t), VN_ALIGN);
    const float **t_rows = (const float **)vn_arena_alloc(arena, (size_t)max_threads * t_stride_m * sizeof(float *), VN_ALIGN);
    int32_t *t_thresh = (int32_t *)vn_arena_alloc(arena, (size_t)max_threads * t_stride_m * sizeof(int32_t), VN_ALIGN);
    if (!t_ptrs || !t_boffs || !t_rows || !t_thresh) { vn_arena_release(arena, mark); return VN_ENOMEM; }
#if VN_COMB_AVX2
    if (d_slots > 0) {
        size_t d_mark = vn_arena_mark(arena);
        if (q8_sc.ok) {
            t_q8slab = (uint8_t *)vn_arena_alloc(arena, (size_t)max_threads * d_slots * d_sfloats * sizeof(uint8_t), VN_ALIGN);
            t_q8ptrs = (const uint8_t **)vn_arena_alloc(arena, (size_t)max_threads * t_stride_m * sizeof(uint8_t *), VN_ALIGN);
            t_qslots = (q3_slot_t *)vn_arena_alloc(arena, (size_t)max_threads * d_slots * sizeof(q3_slot_t), VN_ALIGN);
            if (!t_q8slab || !t_q8ptrs || !t_qslots) { t_q8slab = NULL; q8_sc.ok = 0; vn_arena_release(arena, d_mark); }
        } else {
            t_deint = (float *)vn_arena_alloc(arena, (size_t)max_threads * d_slots * d_sfloats * sizeof(float), VN_ALIGN);
            t_drows = (const float **)vn_arena_alloc(arena, (size_t)max_threads * t_stride_m * sizeof(float *), VN_ALIGN);
            t_dboffs = (int64_t *)vn_arena_alloc(arena, (size_t)max_threads * t_stride_m * sizeof(int64_t), VN_ALIGN);
            t_qslots = (q3_slot_t *)vn_arena_alloc(arena, (size_t)max_threads * d_slots * sizeof(q3_slot_t), VN_ALIGN);
            if (!t_deint || !t_drows || !t_dboffs || !t_qslots) { t_deint = NULL; vn_arena_release(arena, d_mark); }
        }
    }
#endif

    vn_surv_vec *t_survs = (vn_surv_vec *)calloc((size_t)max_threads, sizeof *t_survs);
    uint64_t *t_tpls = (uint64_t *)calloc((size_t)max_threads, sizeof(uint64_t));
    if (!t_survs || !t_tpls) {
        free(t_survs);
        free(t_tpls);
        vn_arena_release(arena, mark);
        return VN_ENOMEM;
    }

    int oom_flag = 0;
    int col_err_flag = 0;

    #pragma omp parallel num_threads(max_threads)
    {
        vn_prec_thread_init();
        int tid = 0;
#ifdef _OPENMP
        tid = omp_get_thread_num();
#endif
        vn_surv_vec *sv = &t_survs[tid];
        const float **ptrs = t_ptrs + (size_t)tid * 2u * (size_t)M_act;
        const float **ptrs_b = ptrs + (size_t)M_act;
        int64_t *boffs_blk = t_boffs + (size_t)tid * t_stride_m;
        const float **rows_blk = t_rows + (size_t)tid * t_stride_m;
        int32_t *thresh_blk = t_thresh + (size_t)tid * t_stride_m;
#if VN_COMB_AVX2
        float *deint_buf = t_deint ? (t_deint + (size_t)tid * d_slots * d_sfloats) : NULL;
        const float **d_rows = t_deint ? (t_drows + (size_t)tid * t_stride_m) : NULL;
        int64_t *d_boffs = t_deint ? (t_dboffs + (size_t)tid * t_stride_m) : NULL;
        uint8_t *q8_buf = t_q8slab ? (t_q8slab + (size_t)tid * d_slots * d_sfloats) : NULL;
        const uint8_t **q8_ptrs = t_q8slab ? (t_q8ptrs + (size_t)tid * t_stride_m) : NULL;
        q3_slot_t *qslots = (t_deint || t_q8slab) ? (t_qslots + (size_t)tid * d_slots) : NULL;
        if (qslots) memset(qslots, 0, d_slots * sizeof(q3_slot_t));
        vn_q8_cand q8_cand;
        memset(&q8_cand, 0, sizeof q8_cand);
        uint64_t q8_tick = 0;
#endif
        uint64_t local_tpl = 0;
        int local_oom = 0, local_col_err = 0;
        vn_s0k_ws *s0k_ws = s0k_o.on ? vn_s0k_ws_new(M_act) : NULL;   /* NULL: main kernels */

#if VN_COMB_AVX2
        const int64_t omp_chunk = ((t_deint || t_q8slab) && n2 > 1) ? n2 : 1;
#else
        const int64_t omp_chunk = (t_deint && n2 > 1) ? n2 : 1;
#endif
        #pragma omp for schedule(dynamic, omp_chunk)
        for (int64_t task = 0; task < n_tasks; task++) {
            if (local_oom || local_col_err) continue;
            int64_t ks = (k_splits > 1) ? (task % k_splits) : 0, btask = (k_splits > 1) ? (task / k_splits) : task;
            int64_t c1_bi = btask % n_c1_blks, tmp = btask / n_c1_blks;
            int32_t c2 = bb.lo[2] + (int32_t)(tmp % n2), c3 = bb.lo[3] + (int32_t)(tmp / n2);
#if VN_COMB_AVX2
            if (t_deint || t_q8slab) {
                int64_t t1 = task / n2, t2 = t1 / n_c1_blks;
                c1_bi = t1 % n_c1_blks;
                int64_t c2_off = task % n2;
                if (t_q8slab && (c1_bi & 1)) c2_off = n2 - 1 - c2_off;   /* boustrophedon c2 sweep: keep LRU hot */
                c2 = bb.lo[2] + (int32_t)c2_off;
                ks = (k_splits > 1) ? (t2 % k_splits) : 0; c3 = bb.lo[3] + (int32_t)((k_splits > 1) ? (t2 / k_splits) : t2);
            }
#else
            if (t_deint) {
                int64_t t1 = task / n2, t2 = t1 / n_c1_blks;
                c2 = bb.lo[2] + (int32_t)(task % n2); c1_bi = t1 % n_c1_blks;
                ks = (k_splits > 1) ? (t2 % k_splits) : 0; c3 = bb.lo[3] + (int32_t)((k_splits > 1) ? (t2 / k_splits) : t2);
            }
#endif
            int32_t c1_base_c2 = bb.lo[1] + ((c1_inc == 2 && (((bb.lo[1] ^ c2) & 1) != 0)) ? 1 : 0);
            int32_t c1_start = c1_base_c2 + (int32_t)(c1_bi * c1_blk) * c1_inc;
            if (c1_start >= bb.hi[1]) continue;
            int64_t rem_c1 = (int64_t)(bb.hi[1] - 1 - c1_start) / (int64_t)c1_inc + 1;
            int32_t nb = (int32_t)((rem_c1 < c1_blk) ? rem_c1 : c1_blk);

            int32_t c0_lo_v[VN_COL_BLK], c0_hi_v[VN_COL_BLK], c0_step_v[VN_COL_BLK];
            int64_t nk_col_v[VN_COL_BLK];
            int n_nonempty = 0;
            int all_int = (q0_stride >= 1);
            int all_nonint = (q0_stride == 0 && bb.f_only_col0 && bank->gen[0][0] > 0.0);
            int32_t ref_step = 0;
            for (int b = 0; b < nb; b++) {
                int32_t c_rest[3] = {c1_start + b * c1_inc, c2, c3};
                int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
                if (incoh_column_fast(bank, reg_ptr, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step) != VN_OK) {
                    local_col_err = 1;
                    break;
                }
                if (c0_lo > c0_hi) {
                    c0_lo_v[b] = c0_lo;
                    c0_hi_v[b] = c0_hi;
                    c0_step_v[b] = c0_step;
                    nk_col_v[b] = 0;
                    continue;
                }
                int64_t nk_col = (int64_t)(c0_hi - c0_lo) / (int64_t)c0_step + 1;
                if (k_splits > 1) {
                    int64_t k_sub_lo = (nk_col * ks) / k_splits;
                    int64_t k_sub_hi = (nk_col * (ks + 1)) / k_splits;
                    if (k_sub_lo >= k_sub_hi) {
                        c0_lo_v[b] = 1;
                        c0_hi_v[b] = 0;
                        c0_step_v[b] = c0_step;
                        nk_col_v[b] = 0;
                        continue;
                    }
                    c0_lo = c0_lo + (int32_t)k_sub_lo * c0_step;
                    c0_hi = c0_lo + (int32_t)(k_sub_hi - k_sub_lo - 1) * c0_step;
                    nk_col = k_sub_hi - k_sub_lo;
                }
                c0_lo_v[b] = c0_lo;
                c0_hi_v[b] = c0_hi;
                c0_step_v[b] = c0_step;
                nk_col_v[b] = nk_col;
                local_tpl += (uint64_t)nk_col;
                n_nonempty++;
                if (c0_step != lat_step || nk_col > nk) all_int = 0;
                if (c0_step <= 0 || (double)c0_step * bank->gen[0][0] * inv_df >= 1.0e6) {
                    all_nonint = 0;
                } else {
                    if (ref_step == 0) ref_step = c0_step;
                    else if (c0_step != ref_step) all_nonint = 0;
                }
            }
            if (local_col_err || n_nonempty == 0) continue;

            if (nb >= 2 && n_nonempty >= 2 && all_int) {
                /* L2-tiled multi-column integer-stride path: shares M_act rows in L2 across <= 8 c1 lines. */
                int64_t klo_v[VN_COL_BLK], khi_v[VN_COL_BLK], bin0_v[VN_COL_BLK], koff_v[VN_COL_BLK], max_bo_v[VN_COL_BLK];
                int64_t bin_min = INT64_MAX;
                int has_int = 0;
                /* Hoist per-block constant column pointers when all nb c1 lines map to the same column per segment. */
                const float *const *const_rows_blk = NULL;
                if (col_lk.uniform_1d && col_lk.n_col > 1 && col_lk.col_fd != NULL &&
                    bank->gen[1][0] == 0.0 && bank->gen[2][0] == 0.0 && bank->gen[2][1] == 0.0) {
                    int b_first = -1, b_last = -1;
                    for (int b = 0; b < nb; b++) {
                        if (nk_col_v[b] > 0) { if (b_first < 0) b_first = b; b_last = b; }
                    }
                    double l_a[VN_NPHYS], l_b[VN_NPHYS];
                    vn_bank_eval_lam(bank, c0_lo_v[b_first], c1_start + b_first * c1_inc, c2, l_a);
                    vn_bank_eval_lam(bank, c0_lo_v[b_last], c1_start + b_last * c1_inc, c2, l_b);
                    double fd_lo = (l_a[1] < l_b[1]) ? l_a[1] : l_b[1];
                    double fd_hi = (l_a[1] > l_b[1]) ? l_a[1] : l_b[1];
                    double fdd_c = l_a[2];
                    int all_same_c = 1;
                    for (int32_t m = 0; m < M_act; m++) {
                        double fdt = fdd_c * t_act[m];
                        double cu_m = cu_act ? cu_act[m] : 0.0;
                        double u_lo = (fd_lo + fdt - col_lk.fd0) * col_lk.inv_dfd - cu_m + 0.5;
                        double u_hi = (fd_hi + fdt - col_lk.fd0) * col_lk.inv_dfd - cu_m + 0.5;
                        double eps = 1.0e-9 * (fabs(u_lo) + fabs(u_hi) + 1.0);
                        int32_t c_lo = (int32_t)floor(u_lo - eps);
                        int32_t c_hi = (int32_t)floor(u_hi + eps);
                        if (c_lo < 0) c_lo = 0; else if (c_lo >= col_lk.n_col) c_lo = col_lk.n_col - 1;
                        if (c_hi < 0) c_hi = 0; else if (c_hi >= col_lk.n_col) c_hi = col_lk.n_col - 1;
                        if (c_lo != c_hi) { all_same_c = 0; break; }
                        ptrs[m] = seg_base[m] + (size_t)c_lo * sp_stride;
                    }
                    if (all_same_c) const_rows_blk = ptrs;
                }
                for (int b = 0; b < nb && !local_oom; b++) {
                    klo_v[b] = 0;
                    khi_v[b] = 0;
                    max_bo_v[b] = row_len;
                    if (nk_col_v[b] == 0) continue;
                    int32_t c1 = c1_start + b * c1_inc, c0_lo = c0_lo_v[b], c0_step = c0_step_v[b];
                    int64_t nk_col = nk_col_v[b];
                    const float **rows = rows_blk + (size_t)b * (size_t)M_act;
                    int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
                    double lam0[VN_NPHYS];
                    vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
                    double f0 = lam0[0], fd = lam0[1], fdd = lam0[2];

                    int64_t klo = 0, khi = nk_col, max_bo = row_len;
                    fill_line_rows_boffs_int(seg_base, const_rows_blk, t_act, t2h_act, u_act, pk_act, act_s, cu_act,
                                             M_act, sp_stride, &col_lk, all_u_zero, use_avx2, f0, fd, fdd, inv_df,
                                             q0_stride, nk_col, row_len, rows, boffs, &klo, &khi, &max_bo);
                    klo_v[b] = klo;
                    khi_v[b] = khi;
                    max_bo_v[b] = max_bo;

                    /* Left & right boundary fringes. */
                    for (int64_t k = 0; k < klo; k++) {
                        float sum = 0.0f;
                        for (int32_t m = 0; m < M_act; m++) {
                            int64_t idx = boffs[m] + k * (int64_t)q0_stride;
                            if (idx >= 0 && idx < row_len) sum += rows[m][idx];
                        }
                        if (__builtin_expect(sum >= thr, 0)) {
                            if (!emit_line_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, sum)) {
                                local_oom = 1;
                                break;
                            }
                        }
                    }
                    for (int64_t k = khi; k < nk_col && !local_oom; k++) {
                        float sum = 0.0f;
                        for (int32_t m = 0; m < M_act; m++) {
                            int64_t idx = boffs[m] + k * (int64_t)q0_stride;
                            if (idx >= 0 && idx < row_len) sum += rows[m][idx];
                        }
                        if (__builtin_expect(sum >= thr, 0)) {
                            if (!emit_line_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, sum)) {
                                local_oom = 1;
                                break;
                            }
                        }
                    }
                    if (klo < khi) {
                        int64_t b0 = boffs[0] + klo * (int64_t)q0_stride;
                        bin0_v[b] = b0;
                        if (b0 < bin_min) bin_min = b0;
                        has_int = 1;
                    }
                }
                if (local_oom || !has_int) continue;
                (void)max_bo_v;

                int64_t max_koff = 0, k_end_max = 0;
                for (int b = 0; b < nb; b++) {
                    if (klo_v[b] >= khi_v[b]) { koff_v[b] = 0; continue; }
                    int64_t ko = (bin0_v[b] - bin_min) / (int64_t)q0_stride;
                    koff_v[b] = ko;
                    if (ko > max_koff) max_koff = ko;
                    int64_t ke = ko + (khi_v[b] - klo_v[b]);
                    if (ke > k_end_max) k_end_max = ke;
                }

                if (max_koff <= 8192) {
#if VN_COMB_AVX2
                    if (use_avx2 && (q0_stride == 2 || q0_stride == 3) && M_act > 4) {
                        int s0k_r = s0k_ws ? vn_s0k_task(s0k_ws, &s0k_o, &s0k_sc, &s0k_qc, rows_blk, boffs_blk, M_act, nb, klo_v,
                                                         khi_v, koff_v, k_end_max, row_len, q0_stride, c0_lo_v, c0_step_v,
                                                         c1_start, c1_inc, c2, c3, thr, sv, bank)
                                           : -1;
                        if (s0k_r == 0) local_oom = 1;
                        if (s0k_r < 0) {
                        const int64_t d_max_bo[VN_COL_BLK] = {0};
                        int q8_used = 0;
                        if (q8_buf != NULL) {
                            int q8_ok = 1;
                            for (int32_t m = 0; m < M_act && q8_ok; m++) {
                                const float *ru[8]; int8_t b_ru[VN_COL_BLK]; int n_ru = 0;
                                int64_t lo_u[8], hi_u[8];
                                for (int b = 0; b < nb; b++) {
                                    if (klo_v[b] >= khi_v[b]) continue;
                                    const float *r = rows_blk[(size_t)b * (size_t)M_act + (size_t)m];
                                    int u = 0;
                                    while (u < n_ru && ru[u] != r) u++;
                                    if (u == n_ru) {
                                        if (n_ru == d_ways) { q8_ok = 0; break; }
                                        ru[n_ru] = r;
                                        lo_u[n_ru] = INT64_MAX;
                                        hi_u[n_ru] = INT64_MIN;
                                        n_ru++;
                                    }
                                    b_ru[b] = (int8_t)u;
                                    int64_t bo = boffs_blk[(size_t)b * (size_t)M_act + (size_t)m];
                                    int64_t a0 = bo + klo_v[b] * (int64_t)q0_stride, a1 = bo + (khi_v[b] - 1) * (int64_t)q0_stride + 1;
                                    if (a0 < lo_u[u]) lo_u[u] = a0;
                                    if (a1 > hi_u[u]) hi_u[u] = a1;
                                }
                                if (!q8_ok) break;
                                int s0 = d_ways * m;
                                int sl_u[8]; uint8_t pinned[8] = {0};
                                for (int u = 0; u < n_ru; u++) {
                                    sl_u[u] = -1;
                                    for (int w = 0; w < d_ways; w++) {
                                        if (qslots[s0 + w].r == ru[u]) { sl_u[u] = s0 + w; pinned[w] = 1; break; }
                                    }
                                }
                                for (int u = 0; u < n_ru; u++) {
                                    if (sl_u[u] >= 0) continue;
                                    int best_w = -1; uint64_t best_t = UINT64_MAX;
                                    for (int w = 0; w < d_ways; w++) {
                                        if (pinned[w]) continue;
                                        if (best_w < 0 || qslots[s0 + w].tick < best_t) { best_w = w; best_t = qslots[s0 + w].tick; }
                                    }
                                    sl_u[u] = s0 + best_w;
                                    pinned[best_w] = 1;
                                }
                                for (int u = 0; u < n_ru && q8_ok; u++) {
                                    int sl = sl_u[u];
                                    uint8_t *db = q8_buf + (size_t)sl * d_sfloats;
                                    if (!(qslots[sl].r == ru[u] && lo_u[u] >= qslots[sl].lo && hi_u[u] <= qslots[sl].hi)) {
                                        int64_t lo_q = (lo_u[u] / (int64_t)q0_stride) * (int64_t)q0_stride;
                                        int64_t need_q = (hi_u[u] - lo_q + (int64_t)q0_stride - 1) / (int64_t)q0_stride;
                                        if (need_q > d_striples) { q8_ok = 0; break; }
                                        int64_t fill_q = need_q + 256;
                                        if (fill_q > d_striples) fill_q = d_striples;
                                        int64_t c_lo = lo_q - ((fill_q - need_q) / 2) * (int64_t)q0_stride, c_hi;
                                        if (c_lo < 0) c_lo = 0;
                                        c_hi = c_lo + fill_q * (int64_t)q0_stride;
                                        if (c_hi > row_len) {
                                            c_hi = row_len;
                                            int64_t mlo = ((c_hi / (int64_t)q0_stride) - fill_q) * (int64_t)q0_stride;
                                            c_lo = (mlo < 0) ? 0 : ((mlo < lo_q) ? mlo : lo_q);
                                        }
                                        int sat = vn_q8_deint_q23(ru[u] + c_lo, db, db + d_ssub,
                                                                  (q0_stride == 3) ? (db + 2 * d_ssub) : NULL,
                                                                  (c_hi - c_lo) / (int64_t)q0_stride,
                                                                  (int32_t)((c_hi - c_lo) % (int64_t)q0_stride),
                                                                  q0_stride, q8_sc.A, q8_sc.isa);
                                        qslots[sl] = (q3_slot_t){ru[u], c_lo, c_hi, ++q8_tick, (uint8_t)sat};
                                    } else {
                                        qslots[sl].tick = ++q8_tick;
                                    }
                                    if (!q8_sc.u8_acc && qslots[sl].sat) { q8_ok = 0; break; }
                                    for (int b = 0; b < nb; b++) {
                                        if (klo_v[b] >= khi_v[b] || b_ru[b] != u) continue;
                                        int64_t bo0 = boffs_blk[(size_t)b * (size_t)M_act + (size_t)m] + klo_v[b] * (int64_t)q0_stride;
                                        q8_ptrs[(size_t)b * (size_t)M_act + (size_t)m] =
                                            db + (size_t)(bo0 % (int64_t)q0_stride) * (size_t)d_ssub +
                                            (size_t)((bo0 - qslots[sl].lo) / (int64_t)q0_stride);
                                    }
                                }
                            }
                            if (q8_ok) {
                                q8_used = 1;
                                const int64_t q8_tile = (M_act <= 72) ? 512 : 256;
                                for (int64_t kt = 0; kt < k_end_max && !local_oom; kt += q8_tile) {
                                    int b_act[VN_COL_BLK]; int64_t ka_act[VN_COL_BLK], off_act[VN_COL_BLK];
                                    int32_t tlen_act[VN_COL_BLK], n_act = 0;
                                    for (int b = 0; b < nb; b++) {
                                        int64_t ilen = khi_v[b] - klo_v[b], rel_a = kt - koff_v[b], rel_b = kt + q8_tile - koff_v[b];
                                        if (rel_a < 0) rel_a = 0;
                                        if (rel_b > ilen) rel_b = ilen;
                                        if (ilen <= 0 || rel_a >= rel_b) continue;
                                        b_act[n_act] = b; ka_act[n_act] = klo_v[b] + rel_a; off_act[n_act] = rel_a;
                                        tlen_act[n_act] = (int32_t)(rel_b - rel_a); n_act++;
                                    }
                                    if (n_act > 0 && !vn_q8_tile_screen(&q8_cand, &q8_sc, q8_ptrs, M_act, n_act, b_act,
                                                                        ka_act, off_act, tlen_act, rows_blk, boffs_blk,
                                                                        q0_stride, c0_lo_v, c0_step_v, c1_start, c1_inc,
                                                                        c2, c3, thr, sv, bank)) {
                                        local_oom = 1;
                                        break;
                                    }
                                }
                                if (!local_oom && !vn_q8_replay(&q8_cand, rows_blk, boffs_blk, M_act, q0_stride,
                                                                c0_lo_v, c0_step_v, c1_start, c1_inc, c2, c3, thr, sv, bank))
                                    local_oom = 1;
                            }
                        }
                        if (!q8_used) {
                        int slab_ok = (deint_buf != NULL);
                        for (int32_t m = 0; m < M_act && slab_ok; m++) {
                            const float *ru[2] = {NULL, NULL}; int8_t b_ru[VN_COL_BLK]; int n_ru = 0;
                            int64_t lo_u[2] = {INT64_MAX, INT64_MAX}, hi_u[2] = {INT64_MIN, INT64_MIN};
                            for (int b = 0; b < nb; b++) {
                                if (klo_v[b] >= khi_v[b]) continue;
                                const float *r = rows_blk[(size_t)b * (size_t)M_act + (size_t)m];
                                int u = (n_ru && ru[0] == r) ? 0 : ((n_ru == 2 && ru[1] == r) ? 1 : n_ru);
                                if (u == 2) { slab_ok = 0; break; }
                                if (u == n_ru) ru[n_ru++] = r;
                                b_ru[b] = (int8_t)u;
                                int64_t bo = boffs_blk[(size_t)b * (size_t)M_act + (size_t)m];
                                int64_t a0 = bo + klo_v[b] * (int64_t)q0_stride, a1 = bo + (khi_v[b] - 1) * (int64_t)q0_stride + 1;
                                if (a0 < lo_u[u]) lo_u[u] = a0;
                                if (a1 > hi_u[u]) hi_u[u] = a1;
                            }
                            int s0 = 2 * m, w0 = (qslots[s0].r == ru[0]) ? 0 : ((qslots[s0 + 1].r == ru[0] || (n_ru == 2 && qslots[s0].r == ru[1])) ? 1 : 0);
                            for (int u = 0; u < n_ru && slab_ok; u++) {
                                int sl = s0 + (u ? (1 - w0) : w0);
                                float *db = deint_buf + (size_t)sl * d_sfloats;
                                if (!(qslots[sl].r == ru[u] && lo_u[u] >= qslots[sl].lo && hi_u[u] <= qslots[sl].hi)) {
                                    int64_t lo_q = (lo_u[u] / (int64_t)q0_stride) * (int64_t)q0_stride;
                                    int64_t need_q = (hi_u[u] - lo_q + (int64_t)q0_stride - 1) / (int64_t)q0_stride;
                                    if (need_q > d_striples) { slab_ok = 0; break; }
                                    int64_t c_lo = lo_q - ((d_striples - need_q) / 2) * (int64_t)q0_stride, c_hi;
                                    if (c_lo < 0) c_lo = 0;
                                    c_hi = c_lo + d_striples * (int64_t)q0_stride;
                                    if (c_hi > row_len) {
                                        c_hi = row_len;
                                        int64_t mlo = ((c_hi / (int64_t)q0_stride) - d_striples) * (int64_t)q0_stride;
                                        c_lo = (mlo < 0) ? 0 : ((mlo < lo_q) ? mlo : lo_q);
                                    }
                                    deint_q23_avx2(ru[u] + c_lo, db, db + d_ssub, (q0_stride == 3) ? (db + 2 * d_ssub) : NULL,
                                                   (c_hi - c_lo) / (int64_t)q0_stride, (int32_t)((c_hi - c_lo) % (int64_t)q0_stride), q0_stride);
                                    qslots[sl] = (q3_slot_t){ru[u], c_lo, c_hi, 0, 0};
                                }
                                for (int b = 0; b < nb; b++) {
                                    if (klo_v[b] >= khi_v[b] || b_ru[b] != u) continue;
                                    int64_t bo0 = boffs_blk[(size_t)b * (size_t)M_act + (size_t)m] + klo_v[b] * (int64_t)q0_stride;
                                    d_rows[(size_t)b * (size_t)M_act + (size_t)m] = db + (size_t)(bo0 % (int64_t)q0_stride) * (size_t)d_ssub;
                                    d_boffs[(size_t)b * (size_t)M_act + (size_t)m] = ((bo0 - qslots[sl].lo) / (int64_t)q0_stride) - klo_v[b];
                                }
                            }
                        }
                        const float **r_use = slab_ok ? d_rows : rows_blk; int64_t *bo_use = slab_ok ? d_boffs : boffs_blk;
                        const int64_t *mbo_use = slab_ok ? d_max_bo : max_bo_v, rlen_use = slab_ok ? (INT64_MAX / 2) : row_len;
                        const int32_t q_use = slab_ok ? 1 : q0_stride; const int64_t ml_tile = slab_ok ? 256 : ((q0_stride == 2) ? 384 : 256);
                        for (int b0 = 0; b0 < nb && !local_oom; b0 += VN_ML_LINES) {
                            int b_lim = (b0 + VN_ML_LINES < nb) ? (b0 + VN_ML_LINES) : nb;
                            for (int64_t kt = 0; kt < k_end_max && !local_oom; kt += ml_tile) {
                                int b_act[VN_ML_LINES], is_last_act[VN_ML_LINES]; int64_t ka_act[VN_ML_LINES]; int32_t tlen_act[VN_ML_LINES], n_act = 0;
                                for (int b = b0; b < b_lim; b++) {
                                    int64_t ilen = khi_v[b] - klo_v[b], rel_a = kt - koff_v[b], rel_b = kt + ml_tile - koff_v[b];
                                    if (rel_a < 0) rel_a = 0;
                                    if (rel_b > ilen) rel_b = ilen;
                                    if (ilen <= 0 || rel_a >= rel_b) continue;
                                    b_act[n_act] = b; ka_act[n_act] = klo_v[b] + rel_a;
                                    tlen_act[n_act] = (int32_t)(rel_b - rel_a); is_last_act[n_act] = (rel_b == ilen); n_act++;
                                }
                                if (n_act >= 2) {
                                    int ok_lines;
#if VN_ID_AVX512
                                    if (use_avx512) ok_lines = sum_lines_x16_avx512(r_use, bo_use, mbo_use, rlen_use, M_act, n_act, b_act, ka_act, tlen_act, slab_ok ? NULL : is_last_act, c0_lo_v, c0_step_v, c1_start, c1_inc, q_use, thr, sv, bank, c2, c3);
                                    else
#endif
                                        ok_lines = slab_ok
                                            ? sum_lines_q1_avx2(r_use, bo_use, mbo_use, rlen_use, M_act, n_act, b_act, ka_act, tlen_act, c0_lo_v, c0_step_v, c1_start, c1_inc, thr, sv, bank, c2, c3)
                                            : sum_lines_strided_avx2(r_use, bo_use, mbo_use, rlen_use, M_act, n_act, b_act, ka_act, tlen_act, is_last_act, c0_lo_v, c0_step_v, c1_start, c1_inc, q_use, thr, sv, bank, c2, c3);
                                    if (!ok_lines) { local_oom = 1; break; }
                                } else if (n_act == 1) {
                                    int b = b_act[0]; const float **rows = r_use + (size_t)b * (size_t)M_act; int64_t *boffs = bo_use + (size_t)b * (size_t)M_act;
                                    for (int32_t m = 0; m < M_act; m++) ptrs[m] = rows[m] + boffs[m] + ka_act[0] * (int64_t)q_use;
                                    int32_t c0_ka = c0_lo_v[b] + (int32_t)ka_act[0] * c0_step_v[b];
                                    int ok1 = slab_ok ? sum_line_l1tiled(ptrs, M_act, tlen_act[0], thr, use_avx2, sv, bank, c0_ka, c0_step_v[b], c1_start + b * c1_inc, c2, c3)
                                                      : sum_line_strided(ptrs, M_act, tlen_act[0], q_use, thr, use_avx2, sv, bank, c0_ka, c0_step_v[b], c1_start + b * c1_inc, c2, c3);
                                    if (!ok1) { local_oom = 1; break; }
                                }
                            }
                        }
                        }
                        }
                    } else if (use_avx2 && q0_stride == 1 && use_row && M_act > 8) {
                        const int64_t q1_tile = 256;
                        int s0k_r = s0k_ws ? vn_s0k_task(s0k_ws, &s0k_o, &s0k_sc, &s0k_qc, rows_blk, boffs_blk, M_act, nb, klo_v,
                                                         khi_v, koff_v, k_end_max, row_len, 1, c0_lo_v, c0_step_v,
                                                         c1_start, c1_inc, c2, c3, thr, sv, bank)
                                           : -1;
                        if (s0k_r == 0) local_oom = 1;
                        for (int b0 = 0; b0 < nb && !local_oom && s0k_r < 0; b0 += VN_ML_LINES) {
                            int b_lim = (b0 + VN_ML_LINES < nb) ? (b0 + VN_ML_LINES) : nb;
                            for (int64_t kt = 0; kt < k_end_max && !local_oom; kt += q1_tile) {
                                int b_act[VN_ML_LINES];
                                int64_t ka_act[VN_ML_LINES];
                                int32_t tlen_act[VN_ML_LINES];
                                int32_t n_act = 0;
                                for (int b = b0; b < b_lim; b++) {
                                    int64_t ilen = khi_v[b] - klo_v[b];
                                    if (ilen <= 0) continue;
                                    int64_t rel_a = kt - koff_v[b];
                                    if (rel_a < 0) rel_a = 0;
                                    int64_t rel_b = kt + q1_tile - koff_v[b];
                                    if (rel_b > ilen) rel_b = ilen;
                                    if (rel_a >= rel_b) continue;
                                    b_act[n_act] = b;
                                    ka_act[n_act] = klo_v[b] + rel_a;
                                    tlen_act[n_act] = (int32_t)(rel_b - rel_a);
                                    n_act++;
                                }
                                if (n_act >= 2) {
                                    int ok_lines;
#if VN_ID_AVX512
                                    if (use_avx512)
                                        ok_lines = sum_lines_x16_avx512(rows_blk, boffs_blk, max_bo_v, row_len, M_act,
                                                                        n_act, b_act, ka_act, tlen_act, NULL, c0_lo_v,
                                                                        c0_step_v, c1_start, c1_inc, 1, thr, sv, bank,
                                                                        c2, c3);
                                    else
#endif
                                        ok_lines = sum_lines_q1_avx2(rows_blk, boffs_blk, max_bo_v, row_len, M_act,
                                                                     n_act, b_act, ka_act, tlen_act, c0_lo_v,
                                                                     c0_step_v, c1_start, c1_inc, thr, sv, bank, c2,
                                                                     c3);
                                    if (!ok_lines) {
                                        local_oom = 1;
                                        break;
                                    }
                                } else if (n_act == 1) {
                                    int b = b_act[0];
                                    const float **rows = rows_blk + (size_t)b * (size_t)M_act;
                                    int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
                                    for (int32_t m = 0; m < M_act; m++) ptrs[m] = rows[m] + boffs[m] + ka_act[0];
                                    int32_t c0_ka = c0_lo_v[b] + (int32_t)ka_act[0] * c0_step_v[b];
                                    if (!sum_line_l1tiled(ptrs, M_act, tlen_act[0], thr, use_avx2, sv, bank,
                                                          c0_ka, c0_step_v[b], c1_start + b * c1_inc, c2, c3)) {
                                        local_oom = 1;
                                        break;
                                    }
                                }
                            }
                        }
                    } else
#endif
                    {
                    int64_t bytes_per_tpl = (int64_t)M_act * (int64_t)q0_stride * 4;
                    int64_t k_tile;
                    if (q0_stride == 1) {
                        /* Target ~28 KB L1D residency across M_act rows for all lines in the c1 block. */
                        k_tile = (bytes_per_tpl > 0) ? (28672 / bytes_per_tpl) : 256;
                        k_tile = (k_tile / 128) * 128;
                        if (k_tile < 256) k_tile = 256;
                        if (k_tile > 512) k_tile = 512;
                    } else {
                        /* Target ~512 KB L2 residency for strided q0 >= 2 lines. */
                        k_tile = (bytes_per_tpl > 0) ? (524288 / bytes_per_tpl) : 1024;
                        k_tile = (k_tile / 256) * 256;
                        if (k_tile < 512) k_tile = 512;
                        if (k_tile > 1024) k_tile = 1024;
                    }

                    for (int64_t kt = 0; kt < k_end_max && !local_oom; kt += k_tile) {
                        for (int b = 0; b < nb; ) {
                            int64_t ilen = khi_v[b] - klo_v[b];
                            if (ilen <= 0) { b++; continue; }
                            int64_t rel_a = kt - koff_v[b];
                            if (rel_a < 0) rel_a = 0;
                            int64_t rel_b = kt + k_tile - koff_v[b];
                            if (rel_b > ilen) rel_b = ilen;
                            if (rel_a >= rel_b) { b++; continue; }
                            int64_t ka = klo_v[b] + rel_a;
                            int32_t slen = (int32_t)(rel_b - rel_a);
                            const float **rows = rows_blk + (size_t)b * (size_t)M_act;
                            int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
                            for (int32_t m = 0; m < M_act; m++) ptrs[m] = rows[m] + boffs[m] + ka * (int64_t)q0_stride;
                            int32_t c0_ka = c0_lo_v[b] + (int32_t)ka * c0_step_v[b];
                            if (q0_stride == 1 && M_act >= 2 && M_act <= 64 && slen >= 32 && b + 1 < nb) {
                                int64_t ilen2 = khi_v[b + 1] - klo_v[b + 1];
                                if (ilen2 > 0) {
                                    int64_t r2a = kt - koff_v[b + 1];
                                    if (r2a < 0) r2a = 0;
                                    int64_t r2b = kt + k_tile - koff_v[b + 1];
                                    if (r2b > ilen2) r2b = ilen2;
                                    if (r2b - r2a == (int64_t)slen) {
                                        int64_t ka2 = klo_v[b + 1] + r2a;
                                        const float **rows2 = rows_blk + (size_t)(b + 1) * (size_t)M_act;
                                        int64_t *boffs2 = boffs_blk + (size_t)(b + 1) * (size_t)M_act;
                                        for (int32_t m = 0; m < M_act; m++) ptrs_b[m] = rows2[m] + boffs2[m] + ka2;
                                        int32_t c0_ka2 = c0_lo_v[b + 1] + (int32_t)ka2 * c0_step_v[b + 1];
                                        if (!sum_line2_blk32(ptrs, ptrs_b, M_act, slen, thr, use_avx2, sv, bank,
                                                             c0_ka, c0_step_v[b], c1_start + b * c1_inc, c0_ka2,
                                                             c0_step_v[b + 1], c1_start + (b + 1) * c1_inc, c2, c3)) {
                                            local_oom = 1;
                                            break;
                                        }
                                        b += 2;
                                        continue;
                                    }
                                }
                            }
                            int ok;
                            if (q0_stride == 1) {
                                ok = use_row
                                         ? sum_line_l1tiled(ptrs, M_act, slen, thr, use_avx2, sv, bank, c0_ka,
                                                            c0_step_v[b], c1_start + b * c1_inc, c2, c3)
                                         : sum_line_blk64(ptrs, M_act, slen, thr, use_avx2, sv, bank, c0_ka,
                                                          c0_step_v[b], c1_start + b * c1_inc, c2, c3);
                            } else {
                                ok = sum_line_strided(ptrs, M_act, slen, q0_stride, thr, use_avx2, sv, bank, c0_ka,
                                                      c0_step_v[b], c1_start + b * c1_inc, c2, c3);
                            }
                            if (!ok) { local_oom = 1; break; }
                            b++;
                        }
                    }
                    }
                } else {
                    for (int b = 0; b < nb && !local_oom; b++) {
                        int64_t ilen = khi_v[b] - klo_v[b];
                        if (ilen <= 0) continue;
                        const float **rows = rows_blk + (size_t)b * (size_t)M_act;
                        int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
                        for (int32_t m = 0; m < M_act; m++) ptrs[m] = rows[m] + boffs[m] + klo_v[b] * (int64_t)q0_stride;
                        int32_t c0_klo = c0_lo_v[b] + (int32_t)klo_v[b] * c0_step_v[b];
                        int ok;
                        if (q0_stride == 1) {
                            ok = use_row
                                     ? sum_line_l1tiled(ptrs, M_act, (int32_t)ilen, thr, use_avx2, sv, bank, c0_klo,
                                                        c0_step_v[b], c1_start + b * c1_inc, c2, c3)
                                     : sum_line_blk64(ptrs, M_act, (int32_t)ilen, thr, use_avx2, sv, bank, c0_klo,
                                                      c0_step_v[b], c1_start + b * c1_inc, c2, c3);
                        } else {
                            ok = sum_line_strided(ptrs, M_act, (int32_t)ilen, q0_stride, thr, use_avx2, sv, bank,
                                                  c0_klo, c0_step_v[b], c1_start + b * c1_inc, c2, c3);
                        }
                        if (!ok) { local_oom = 1; break; }
                    }
                }
                continue;
            }

            if (nb >= 2 && n_nonempty >= 2 && all_nonint) {
                /* L2-tiled multi-column non-integer positive f-stride path. */
                const double g00 = bank->gen[0][0];
                const double c0_step_d = (double)ref_step;
                const double alpha = c0_step_d * g00 * inv_df;
                const int use_blend = (use_avx2 && alpha >= 1.0 && alpha <= 1.25 && row_len >= 3);
                const int64_t idx_lo_lim = 1;
                const int64_t idx_hi_lim = use_blend ? (row_len - 2) : (row_len - 1);
                double f_const_v[VN_COL_BLK], c0_lo_sh_v[VN_COL_BLK];
                int64_t klo_v[VN_COL_BLK], khi_v[VN_COL_BLK], bin0_v[VN_COL_BLK], koff_v[VN_COL_BLK];
                int64_t bin_min = INT64_MAX;
                int has_int = 0;

                const double f_const_base = bank->origin[0] + bank->gen[0][1] * ((double)c1_start + bank->shift[1]) +
                                            bank->gen[0][2] * ((double)c2 + bank->shift[2]);
                int has_c0_base = 0;
                int32_t c0_lo_base = 0;
                double c0_lo_sh_base = 0.0;
                for (int b = 0; b < nb && !local_oom; b++) {
                    klo_v[b] = 0;
                    khi_v[b] = 0;
                    if (nk_col_v[b] == 0) continue;
                    int32_t c1 = c1_start + b * c1_inc, c0_lo = c0_lo_v[b], c0_step = c0_step_v[b];
                    int64_t nk_col = nk_col_v[b];
                    const float **rows = rows_blk + (size_t)b * (size_t)M_act;
                    int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
                    int32_t *thresh_m1 = thresh_blk + (size_t)b * (size_t)M_act;

                    if (!has_c0_base) {
                        c0_lo_base = c0_lo;
                        c0_lo_sh_base = (double)c0_lo + bank->shift[0];
                        has_c0_base = 1;
                    }
                    double lam0[VN_NPHYS];
                    vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
                    const double fd = lam0[1], fdd = lam0[2];
                    /* Fold line-constant (b * c1_inc) * gen[0][1] + g00 * (c0_lo - c0_lo_base) into per-segment db
                     * so all lines in the c1 block share a single (f_const, c0_lo_sh) metadata table! */
                    const double df_b = bank->gen[0][1] * (double)(b * c1_inc) + g00 * (double)(c0_lo - c0_lo_base);
                    const double f_const = f_const_base;
                    const double c0_lo_sh = c0_lo_sh_base;
                    f_const_v[b] = f_const;
                    c0_lo_sh_v[b] = c0_lo_sh;

                    int64_t klo = 0, khi = nk_col;
                    for (int32_t m = 0; m < M_act; m++) {
                        int32_t s = act_s[m];
                        double t = sp->t_mid[s];
                        double fdl = fd + fdd * t;
                        int32_t ci = vn_col_lookup_find_seg(&col_lk, s, fdl, fdd);
                        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                        int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                        double db = (df_b + fd * t + 0.5 * fdd * t * t) * inv_df - u_s + 0.5;
                        double di = floor(db);
                        double df_m = db - di;
                        if (df_m < 0.0) df_m = 0.0;
                        if (df_m >= 1.0) { di += 1.0; df_m = 0.0; }
                        int32_t tq = (int32_t)ceil((1.0 - df_m) * VN_FRAC_SCALE);
                        if (tq < 1) tq = 1;
                        if (tq > VN_FRAC_MAX) tq = VN_FRAC_MAX;
                        rows[m] = sp->data + (size_t)s * seg_stride + (size_t)ci * (size_t)sp->stride;
                        boffs[m] = (int64_t)di - k0s + (int64_t)sp->pad_bins;
                        thresh_m1[m] = tq - 1;

                        if (klo < khi) {
                            int64_t idx_first = nonint_idx_at(f_const, g00, c0_lo_sh, c0_step_d, inv_df, boffs[m],
                                                              thresh_m1[m], 0);
                            int64_t idx_last = nonint_idx_at(f_const, g00, c0_lo_sh, c0_step_d, inv_df, boffs[m],
                                                             thresh_m1[m], nk_col - 1);
                            if (idx_last < idx_lo_lim || idx_first > idx_hi_lim || idx_lo_lim > idx_hi_lim) {
                                klo = nk_col;
                                khi = nk_col;
                            } else {
                                if (idx_first < idx_lo_lim) {
                                    int64_t lo_m = (int64_t)ceil((double)(idx_lo_lim - idx_first) / alpha);
                                    if (lo_m < 0) lo_m = 0;
                                    if (lo_m > nk_col) lo_m = nk_col;
                                    while (lo_m > 0 && nonint_idx_at(f_const, g00, c0_lo_sh, c0_step_d, inv_df,
                                                                     boffs[m], thresh_m1[m], lo_m - 1) >= idx_lo_lim)
                                        lo_m--;
                                    while (lo_m < nk_col && nonint_idx_at(f_const, g00, c0_lo_sh, c0_step_d, inv_df,
                                                                          boffs[m], thresh_m1[m], lo_m) < idx_lo_lim)
                                        lo_m++;
                                    if (lo_m > klo) klo = lo_m;
                                }
                                if (idx_last > idx_hi_lim) {
                                    int64_t hi_m = (int64_t)floor((double)(idx_hi_lim - idx_first) / alpha) + 1;
                                    if (hi_m < 0) hi_m = 0;
                                    if (hi_m > nk_col) hi_m = nk_col;
                                    while (hi_m > 0 && nonint_idx_at(f_const, g00, c0_lo_sh, c0_step_d, inv_df,
                                                                     boffs[m], thresh_m1[m], hi_m - 1) > idx_hi_lim)
                                        hi_m--;
                                    while (hi_m < nk_col && nonint_idx_at(f_const, g00, c0_lo_sh, c0_step_d, inv_df,
                                                                          boffs[m], thresh_m1[m], hi_m) <= idx_hi_lim)
                                        hi_m++;
                                    if (hi_m < khi) khi = hi_m;
                                }
                            }
                        }
                    }
                    if (klo > nk_col) klo = nk_col;
                    if (khi < klo) khi = klo;
                    klo_v[b] = klo;
                    khi_v[b] = khi;

                    /* Left & right fringes. */
                    for (int64_t k = 0; k < klo; k++) {
                        int64_t fi;
                        int32_t fq;
                        nonint_split_f((f_const + g00 * (c0_lo_sh + (double)k * c0_step_d)) * inv_df, &fi, &fq);
                        float sum = 0.0f;
                        for (int32_t m = 0; m < M_act; m++) {
                            int64_t idx = fi + boffs[m] + (fq > thresh_m1[m] ? 1 : 0);
                            if (idx >= 0 && idx < row_len) sum += rows[m][idx];
                        }
                        if (__builtin_expect(sum >= thr, 0)) {
                            if (!emit_line_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, sum)) {
                                local_oom = 1;
                                break;
                            }
                        }
                    }
                    for (int64_t k = khi; k < nk_col && !local_oom; k++) {
                        int64_t fi;
                        int32_t fq;
                        nonint_split_f((f_const + g00 * (c0_lo_sh + (double)k * c0_step_d)) * inv_df, &fi, &fq);
                        float sum = 0.0f;
                        for (int32_t m = 0; m < M_act; m++) {
                            int64_t idx = fi + boffs[m] + (fq > thresh_m1[m] ? 1 : 0);
                            if (idx >= 0 && idx < row_len) sum += rows[m][idx];
                        }
                        if (__builtin_expect(sum >= thr, 0)) {
                            if (!emit_line_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, sum)) {
                                local_oom = 1;
                                break;
                            }
                        }
                    }
                    if (klo < khi) {
                        int64_t b0 = nonint_idx_at(f_const, g00, c0_lo_sh, c0_step_d, inv_df, boffs[0], thresh_m1[0],
                                                   klo);
                        bin0_v[b] = b0;
                        if (b0 < bin_min) bin_min = b0;
                        has_int = 1;
                    }
                }
                if (local_oom || !has_int) continue;

                int64_t max_koff = 0, k_end_max = 0;
                for (int b = 0; b < nb; b++) {
                    if (klo_v[b] >= khi_v[b]) { koff_v[b] = 0; continue; }
                    int64_t ko = (int64_t)floor((double)(bin0_v[b] - bin_min) / alpha + 0.5);
                    if (ko < 0) ko = 0;
                    koff_v[b] = ko;
                    if (ko > max_koff) max_koff = ko;
                }
                /* When all lines in the c1 block start within <= 64 bins (~4 cache lines), align tile starts
                 * (koff_v[b] = 0) so every line shares k0 and reuses 1 single run-packed metadata table! */
                if (max_koff <= 64) {
                    for (int b = 0; b < nb; b++) koff_v[b] = 0;
                    max_koff = 0;
                }
                for (int b = 0; b < nb; b++) {
                    if (klo_v[b] >= khi_v[b]) continue;
                    int64_t ke = koff_v[b] + (khi_v[b] - klo_v[b]);
                    if (ke > k_end_max) k_end_max = ke;
                }

                if (max_koff <= 8192) {
#if VN_COMB_AVX2
                    if (use_avx2 && use_blend && M_act > 4) {
                        for (int b0 = 0; b0 < nb && !local_oom; b0 += VN_ML_LINES) {
                            int b_lim = (b0 + VN_ML_LINES < nb) ? (b0 + VN_ML_LINES) : nb;
                            for (int64_t kt = 0; kt < k_end_max && !local_oom; kt += VN_ML_TILE) {
                                int b_act[VN_ML_LINES];
                                int64_t k0_act[VN_ML_LINES];
                                int32_t tlen_act[VN_ML_LINES];
                                int32_t n_act = 0;
                                for (int b = b0; b < b_lim; b++) {
                                    int64_t ilen = khi_v[b] - klo_v[b];
                                    if (ilen <= 0) continue;
                                    int64_t rel_a = kt - koff_v[b];
                                    if (rel_a < 0) rel_a = 0;
                                    int64_t rel_b = kt + VN_ML_TILE - koff_v[b];
                                    if (rel_b > ilen) rel_b = ilen;
                                    if (rel_a >= rel_b) continue;
                                    b_act[n_act] = b;
                                    k0_act[n_act] = klo_v[b] + rel_a;
                                    tlen_act[n_act] = (int32_t)(rel_b - rel_a);
                                    n_act++;
                                }
                                if (n_act >= 2) {
                                    if (!sum_lines_nonint_blend_avx2(rows_blk, boffs_blk, thresh_blk, M_act, n_act,
                                                                     b_act, f_const_v, c0_lo_sh_v, k0_act, tlen_act,
                                                                     c0_lo_v, c0_step_v, c1_start, c1_inc, g00,
                                                                     c0_step_d, inv_df, thr, sv, bank, c2, c3)) {
                                        local_oom = 1;
                                        break;
                                    }
                                } else if (n_act == 1) {
                                    int b = b_act[0];
                                    const float **rows = rows_blk + (size_t)b * (size_t)M_act;
                                    int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
                                    int32_t *thresh_m1 = thresh_blk + (size_t)b * (size_t)M_act;
                                    if (!sum_line_nonint(rows, boffs, thresh_m1, M_act, f_const_v[b], g00,
                                                         c0_lo_sh_v[b], c0_step_d, inv_df, k0_act[0],
                                                         k0_act[0] + tlen_act[0], use_avx2, use_blend, thr, sv, bank,
                                                         c0_lo_v[b], c0_step_v[b], c1_start + b * c1_inc, c2, c3)) {
                                        local_oom = 1;
                                        break;
                                    }
                                }
                            }
                        }
                    } else
#endif
                    {
                        double bytes_per_tpl = (double)M_act * alpha * 4.0;
                        int64_t k_tile = (bytes_per_tpl > 0.0) ? (int64_t)(524288.0 / bytes_per_tpl) : VN_NONINT_TILE;
                        k_tile = (k_tile / 512) * 512;
                        if (k_tile < 512) k_tile = 512;
                        if (k_tile > 2048) k_tile = 2048;

                        for (int64_t kt = 0; kt < k_end_max && !local_oom; kt += k_tile) {
                            for (int b = 0; b < nb; b++) {
                                int64_t ilen = khi_v[b] - klo_v[b];
                                if (ilen <= 0) continue;
                                int64_t rel_a = kt - koff_v[b];
                                if (rel_a < 0) rel_a = 0;
                                int64_t rel_b = kt + k_tile - koff_v[b];
                                if (rel_b > ilen) rel_b = ilen;
                                if (rel_a >= rel_b) continue;
                                const float **rows = rows_blk + (size_t)b * (size_t)M_act;
                                int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
                                int32_t *thresh_m1 = thresh_blk + (size_t)b * (size_t)M_act;
                                if (!sum_line_nonint(rows, boffs, thresh_m1, M_act, f_const_v[b], g00, c0_lo_sh_v[b],
                                                     c0_step_d, inv_df, klo_v[b] + rel_a, klo_v[b] + rel_b, use_avx2,
                                                     use_blend, thr, sv, bank, c0_lo_v[b], c0_step_v[b],
                                                     c1_start + b * c1_inc, c2, c3)) {
                                    local_oom = 1;
                                    break;
                                }
                            }
                        }
                    }
                } else {
                    for (int b = 0; b < nb && !local_oom; b++) {
                        if (klo_v[b] >= khi_v[b]) continue;
                        const float **rows = rows_blk + (size_t)b * (size_t)M_act;
                        int64_t *boffs = boffs_blk + (size_t)b * (size_t)M_act;
                        int32_t *thresh_m1 = thresh_blk + (size_t)b * (size_t)M_act;
                        if (!sum_line_nonint(rows, boffs, thresh_m1, M_act, f_const_v[b], g00, c0_lo_sh_v[b],
                                             c0_step_d, inv_df, klo_v[b], khi_v[b], use_avx2, use_blend, thr, sv, bank,
                                             c0_lo_v[b], c0_step_v[b], c1_start + b * c1_inc, c2, c3)) {
                            local_oom = 1;
                            break;
                        }
                    }
                }
                continue;
            }

            /* Single-line path (nb == 1 or mixed/general fallback). */
            const float **rows = rows_blk;
            int64_t *boffs = boffs_blk;
            int32_t *thresh_m1 = thresh_blk;
            for (int b = 0; b < nb && !local_oom; b++) {
                if (nk_col_v[b] == 0) continue;
                int32_t c1 = c1_start + b * c1_inc;
                int32_t c0_lo = c0_lo_v[b], c0_hi = c0_hi_v[b], c0_step = c0_step_v[b];
                int64_t nk_col = nk_col_v[b];

            if (q0_stride >= 1 && c0_step == lat_step && nk_col <= nk) {
                double lam0[VN_NPHYS];
                vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
                double f0 = lam0[0], fd = lam0[1], fdd = lam0[2];

                int64_t klo = 0, khi = nk_col;
                fill_line_rows_boffs_int(seg_base, NULL, t_act, t2h_act, u_act, pk_act, act_s, cu_act,
                                         M_act, sp_stride, &col_lk, all_u_zero, use_avx2, f0, fd, fdd, inv_df,
                                         q0_stride, nk_col, row_len, rows, boffs, &klo, &khi, NULL);

                /* Left boundary fringe [0, klo) with exact bounds checking. */
                for (int64_t k = 0; k < klo; k++) {
                    float sum = 0.0f;
                    for (int32_t m = 0; m < M_act; m++) {
                        int64_t idx = boffs[m] + k * (int64_t)q0_stride;
                        if (idx >= 0 && idx < row_len) sum += rows[m][idx];
                    }
                    if (__builtin_expect(sum >= thr, 0)) {
                        if (!emit_line_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, sum)) {
                            local_oom = 1;
                            break;
                        }
                    }
                }
                if (local_oom) continue;

                /* Interior [klo, khi): branch-free fast path. */
                if (klo < khi) {
                    int32_t len = (int32_t)(khi - klo);
                    for (int32_t m = 0; m < M_act; m++) {
                        ptrs[m] = rows[m] + boffs[m] + klo * (int64_t)q0_stride;
                    }
                    int ok;
                    int32_t c0_klo = c0_lo + (int32_t)klo * c0_step;
                    if (q0_stride == 1) {
                        if (use_row) {
                            ok = sum_line_l1tiled(ptrs, M_act, len, thr, use_avx2, sv, bank,
                                                  c0_klo, c0_step, c1, c2, c3);
                        } else {
                            ok = sum_line_blk64(ptrs, M_act, len, thr, use_avx2, sv, bank,
                                                c0_klo, c0_step, c1, c2, c3);
                        }
                    } else {
                        ok = sum_line_strided(ptrs, M_act, len, q0_stride, thr, use_avx2, sv, bank,
                                              c0_klo, c0_step, c1, c2, c3);
                    }
                    if (!ok) {
                        local_oom = 1;
                        continue;
                    }
                }

                /* Right boundary fringe [khi, nk_col) with exact bounds checking. */
                for (int64_t k = khi; k < nk_col; k++) {
                    float sum = 0.0f;
                    for (int32_t m = 0; m < M_act; m++) {
                        int64_t idx = boffs[m] + k * (int64_t)q0_stride;
                        if (idx >= 0 && idx < row_len) sum += rows[m][idx];
                    }
                    if (__builtin_expect(sum >= thr, 0)) {
                        if (!emit_line_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, sum)) {
                            local_oom = 1;
                            break;
                        }
                    }
                }
            } else if (bb.f_only_col0 && bank->gen[0][0] > 0.0 && c0_step > 0 &&
                       (double)c0_step * bank->gen[0][0] * inv_df < 1.0e6) {
                /* Non-integer positive f-stride fast path (hoisted column lookup + L1-tiled fractional split). */
                double lam0[VN_NPHYS];
                vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
                const double fd = lam0[1], fdd = lam0[2];
                const double g00 = bank->gen[0][0];
                const double c0_lo_sh = (double)c0_lo + bank->shift[0];
                const double c0_step_d = (double)c0_step;
                const double f_const = bank->origin[0] + bank->gen[0][1] * ((double)c1 + bank->shift[1]) +
                                       bank->gen[0][2] * ((double)c2 + bank->shift[2]);
                const double alpha = c0_step_d * g00 * inv_df;
                const int use_blend = (use_avx2 && alpha >= 1.0 && alpha <= 1.25 && row_len >= 3);
                const int64_t idx_lo_lim = 1;
                const int64_t idx_hi_lim = use_blend ? (row_len - 2) : (row_len - 1);

                int64_t klo = 0, khi = nk_col;
                for (int32_t m = 0; m < M_act; m++) {
                    int32_t s = act_s[m];
                    double t = sp->t_mid[s];
                    double fdl = fd + fdd * t;
                    int32_t ci = vn_col_lookup_find_seg(&col_lk, s, fdl, fdd);
                    double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                    int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                    double db = (fd * t + 0.5 * fdd * t * t) * inv_df - u_s + 0.5;
                    double di = floor(db);
                    double df_m = db - di;
                    if (df_m < 0.0) df_m = 0.0;
                    if (df_m >= 1.0) {
                        di += 1.0;
                        df_m = 0.0;
                    }
                    int32_t tq = (int32_t)ceil((1.0 - df_m) * VN_FRAC_SCALE);
                    if (tq < 1) tq = 1;
                    if (tq > VN_FRAC_MAX) tq = VN_FRAC_MAX;
                    rows[m] = sp->data + (size_t)s * seg_stride + (size_t)ci * (size_t)sp->stride;
                    boffs[m] = (int64_t)di - k0s + (int64_t)sp->pad_bins;
                    thresh_m1[m] = tq - 1;

                    if (klo < khi) {
                        int64_t idx_first =
                            nonint_idx_at(f_const, g00, c0_lo_sh, c0_step_d, inv_df, boffs[m], thresh_m1[m], 0);
                        int64_t idx_last = nonint_idx_at(f_const, g00, c0_lo_sh, c0_step_d, inv_df, boffs[m],
                                                         thresh_m1[m], nk_col - 1);
                        if (idx_last < idx_lo_lim || idx_first > idx_hi_lim || idx_lo_lim > idx_hi_lim) {
                            klo = nk_col;
                            khi = nk_col;
                        } else {
                            if (idx_first < idx_lo_lim) {
                                int64_t lo_m = (int64_t)ceil((double)(idx_lo_lim - idx_first) / alpha);
                                if (lo_m < 0) lo_m = 0;
                                if (lo_m > nk_col) lo_m = nk_col;
                                while (lo_m > 0 && nonint_idx_at(f_const, g00, c0_lo_sh, c0_step_d, inv_df, boffs[m],
                                                                 thresh_m1[m], lo_m - 1) >= idx_lo_lim)
                                    lo_m--;
                                while (lo_m < nk_col &&
                                       nonint_idx_at(f_const, g00, c0_lo_sh, c0_step_d, inv_df, boffs[m], thresh_m1[m],
                                                     lo_m) < idx_lo_lim)
                                    lo_m++;
                                if (lo_m > klo) klo = lo_m;
                            }
                            if (idx_last > idx_hi_lim) {
                                int64_t hi_m = (int64_t)floor((double)(idx_hi_lim - idx_first) / alpha) + 1;
                                if (hi_m < 0) hi_m = 0;
                                if (hi_m > nk_col) hi_m = nk_col;
                                while (hi_m > 0 && nonint_idx_at(f_const, g00, c0_lo_sh, c0_step_d, inv_df, boffs[m],
                                                                 thresh_m1[m], hi_m - 1) > idx_hi_lim)
                                    hi_m--;
                                while (hi_m < nk_col &&
                                       nonint_idx_at(f_const, g00, c0_lo_sh, c0_step_d, inv_df, boffs[m], thresh_m1[m],
                                                     hi_m) <= idx_hi_lim)
                                    hi_m++;
                                if (hi_m < khi) khi = hi_m;
                            }
                        }
                    }
                }
                if (klo > nk_col) klo = nk_col;
                if (khi < klo) khi = klo;

                /* Left boundary fringe [0, klo). */
                for (int64_t k = 0; k < klo; k++) {
                    int64_t fi;
                    int32_t fq;
                    nonint_split_f((f_const + g00 * (c0_lo_sh + (double)k * c0_step_d)) * inv_df, &fi, &fq);
                    float sum = 0.0f;
                    for (int32_t m = 0; m < M_act; m++) {
                        int64_t idx = fi + boffs[m] + (fq > thresh_m1[m] ? 1 : 0);
                        if (idx >= 0 && idx < row_len) sum += rows[m][idx];
                    }
                    if (__builtin_expect(sum >= thr, 0)) {
                        if (!emit_line_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, sum)) {
                            local_oom = 1;
                            break;
                        }
                    }
                }
                if (local_oom) continue;

                /* Interior [klo, khi): branch-free L1-tiled AVX2/scalar fast path. */
                if (klo < khi) {
                    if (!sum_line_nonint(rows, boffs, thresh_m1, M_act, f_const, g00, c0_lo_sh, c0_step_d, inv_df, klo,
                                         khi, use_avx2, use_blend, thr, sv, bank, c0_lo, c0_step, c1, c2, c3)) {
                        local_oom = 1;
                        continue;
                    }
                }

                /* Right boundary fringe [khi, nk_col). */
                for (int64_t k = khi; k < nk_col; k++) {
                    int64_t fi;
                    int32_t fq;
                    nonint_split_f((f_const + g00 * (c0_lo_sh + (double)k * c0_step_d)) * inv_df, &fi, &fq);
                    float sum = 0.0f;
                    for (int32_t m = 0; m < M_act; m++) {
                        int64_t idx = fi + boffs[m] + (fq > thresh_m1[m] ? 1 : 0);
                        if (idx >= 0 && idx < row_len) sum += rows[m][idx];
                    }
                    if (__builtin_expect(sum >= thr, 0)) {
                        if (!emit_line_surv(sv, bank, c0_lo + (int32_t)k * c0_step, c1, c2, c3, sum)) {
                            local_oom = 1;
                            break;
                        }
                    }
                }
            } else {
                /* General fallback (coupled gen matrix or non-positive f-step). */
                for (int32_t c0 = c0_lo; c0 <= c0_hi; c0 += c0_step) {
                    double lam[VN_NPHYS];
                    vn_bank_eval_lam(bank, c0, c1, c2, lam);
                    double f = lam[0], fd = lam[1], fdd = lam[2];
                    float sum = 0.0f;
                    for (int32_t m = 0; m < M_act; m++) {
                        int32_t s = act_s[m];
                        double t = sp->t_mid[s];
                        double fdl = fd + fdd * t;
                        int32_t ci = vn_col_lookup_find_seg(&col_lk, s, fdl, fdd);
                        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                        int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                        double nu = f + fd * t + 0.5 * fdd * t * t;
                        int64_t idx = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                        if (idx >= 0 && idx < row_len) {
                            sum += sp->data[((size_t)s * (size_t)sp->n_col + (size_t)ci) * (size_t)sp->stride +
                                            (size_t)idx];
                        }
                    }
                    if (__builtin_expect(sum >= thr, 0)) {
                        if (!emit_line_surv(sv, bank, c0, c1, c2, c3, sum)) {
                            local_oom = 1;
                            break;
                        }
                    }
                }
            }
            }
        }

        vn_s0k_ws_free(s0k_ws);
#if VN_COMB_AVX2
        vn_q8_cand_free(&q8_cand);
#endif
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

    vn_s0k_qcopy_free(&s0k_qc);
    vn_s0k_prof_dump();
    vn_arena_release(arena, mark);

    int64_t total_surv = 0;
    uint64_t total_tpl = 0;
    for (int t = 0; t < max_threads; t++) {
        total_surv += t_survs[t].n;
        total_tpl += t_tpls[t];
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
            for (int t = 0; t < max_threads; t++) {
                if (t_survs[t].n > 0) {
                    memcpy(merged + pos, t_survs[t].data, (size_t)t_survs[t].n * sizeof *merged);
                    pos += t_survs[t].n;
                }
            }
            st = vn_comb_finalize_survivors(out, arena, merged, total_surv, bank->shift_id);
            free(merged);
        }
    }

    if (st == VN_OK) vn_s0k_digest(out, s0k_o.on);
    for (int t = 0; t < max_threads; t++) vn_surv_vec_free(&t_survs[t]);
    free(t_survs);
    free(t_tpls);

    if (st == VN_OK) {
        vn_count(cnt, VN_U_TEMPLATE, total_tpl);
        vn_count(cnt, VN_U_SUM_TERM, total_tpl * (uint64_t)M_act);
    }
    return st;
}

/* ---------- INCOH_DIRECT vn_combine_list (including class-batched child_batch) ---------- */
#define VN_CHILD_TILE 2048

typedef struct {
    double f;
    double fd;
    double fdd;
    int64_t idx;
} vn_cls_item;

typedef struct {
    int64_t a;
    int64_t b;
} vn_child_task;

static int cmp_cls_item(const void *pa, const void *pb) {
    const vn_cls_item *a = (const vn_cls_item *)pa;
    const vn_cls_item *b = (const vn_cls_item *)pb;
    if (a->fdd < b->fdd) return -1;
    if (a->fdd > b->fdd) return 1;
    if (a->fd < b->fd) return -1;
    if (a->fd > b->fd) return 1;
    if (a->idx < b->idx) return -1;
    if (a->idx > b->idx) return 1;
    return 0;
}

/* O(n) 256-bucket frequency clustering inside a large (fd, fdd) class for L1/L2 cache locality. */
static void bucket_cluster_f(vn_cls_item *items, int64_t a, int64_t b, vn_cls_item *scratch) {
    int64_t n = b - a;
    if (n <= 512) return;
    double flo = items[a].f, fhi = flo;
    for (int64_t i = a + 1; i < b; i++) {
        double v = items[i].f;
        if (v < flo) flo = v;
        if (v > fhi) fhi = v;
    }
    double span = fhi - flo;
    if (!(span > 0.0)) return;
    const double scale = 255.0 / span;
    int64_t cnt[256];
    memset(cnt, 0, sizeof cnt);
    for (int64_t i = a; i < b; i++) {
        int bk = (int)((items[i].f - flo) * scale);
        if (bk < 0) bk = 0;
        if (bk > 255) bk = 255;
        cnt[bk]++;
    }
    int64_t pos[256];
    pos[0] = 0;
    for (int k = 1; k < 256; k++) pos[k] = pos[k - 1] + cnt[k - 1];
    for (int64_t i = a; i < b; i++) {
        int bk = (int)((items[i].f - flo) * scale);
        if (bk < 0) bk = 0;
        if (bk > 255) bk = 255;
        scratch[pos[bk]++] = items[i];
    }
    memcpy(items + a, scratch, (size_t)n * sizeof *items);
}

static inline int child_seg_in_bounds(int64_t fmin, int64_t d_int, int64_t span, int64_t row_len) {
    int64_t base = fmin + d_int;
    return (base >= 0 && base + span + 1 < row_len);
}

#if VN_COMB_AVX2
/* Safe bounds check when dense 8-tuples issue 8-float loadu(base + o0) with o0 <= d_max_o0. */
static inline int child_seg_in_bounds_dense(int64_t base, int64_t max_off, int32_t d_max_o0, int64_t row_len) {
    return (base >= 0 && base + max_off < row_len && (d_max_o0 < 0 || base + (int64_t)d_max_o0 + 8 <= row_len));
}

/* L1-resident radix sort on 16-bit f_off[0..clen-1]; returns pointer to sorted index array (ord0 or ord1). */
static const uint16_t *child_radix_sort_off(const int32_t *f_off, int32_t clen, int32_t span,
                                            uint16_t *ord0, uint16_t *ord1) {
    int32_t cnt[256];
    memset(cnt, 0, sizeof cnt);
    for (int32_t j = 0; j < clen; j++) cnt[f_off[j] & 255]++;
    int32_t sum = 0;
    for (int b = 0; b < 256; b++) { int32_t c = cnt[b]; cnt[b] = sum; sum += c; }
    for (int32_t j = 0; j < clen; j++) ord0[cnt[f_off[j] & 255]++] = (uint16_t)j;
    if (span < 256) return ord0;
    memset(cnt, 0, sizeof cnt);
    for (int32_t j = 0; j < clen; j++) cnt[(f_off[ord0[j]] >> 8) & 255]++;
    sum = 0;
    for (int b = 0; b < 256; b++) { int32_t c = cnt[b]; cnt[b] = sum; sum += c; }
    for (int32_t j = 0; j < clen; j++) {
        uint16_t p = ord0[j];
        ord1[cnt[(f_off[p] >> 8) & 255]++] = p;
    }
    return ord1;
}

/* L1D-resident m-outer (m += 4, k += 32) unit-stride sum with L2 prefetch of the next 4 segments (30+ GB/s).
 * Preserves exact left-to-right IEEE-754 summation order (bit-identical to scalar). */
static __attribute__((noinline)) void child_binsum_m4_init(
    const float *p0, const float *p1, const float *p2, const float *p3, int32_t slen, float *bin_sum) {
    int32_t k = 0;
    for (; k + 32 <= slen; k += 32) {
        __m256 s0 = _mm256_loadu_ps(p0 + k),      s1 = _mm256_loadu_ps(p0 + k + 8);
        __m256 s2 = _mm256_loadu_ps(p0 + k + 16), s3 = _mm256_loadu_ps(p0 + k + 24);
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p1 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p1 + k + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p1 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p1 + k + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p2 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p2 + k + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p2 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p2 + k + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p3 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p3 + k + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p3 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p3 + k + 24));
        _mm256_store_ps(bin_sum + k,      s0); _mm256_store_ps(bin_sum + k + 8,  s1);
        _mm256_store_ps(bin_sum + k + 16, s2); _mm256_store_ps(bin_sum + k + 24, s3);
    }
    for (; k + 8 <= slen; k += 8) {
        __m256 s0 = _mm256_loadu_ps(p0 + k);
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p1 + k));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p2 + k));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p3 + k));
        _mm256_store_ps(bin_sum + k, s0);
    }
    for (; k < slen; k++) {
        float s = p0[k];
        s += p1[k]; s += p2[k]; s += p3[k];
        bin_sum[k] = s;
    }
}

static __attribute__((noinline)) void child_binsum_m4_accum_pf(
    const float *p0, const float *p1, const float *p2, const float *p3,
    const float *q0, const float *q1, const float *q2, const float *q3,
    int32_t slen, float *bin_sum) {
    int32_t k = 0;
    for (; k + 32 <= slen; k += 32) {
        _mm_prefetch((const char *)(q0 + k), _MM_HINT_T1);
        _mm_prefetch((const char *)(q0 + k + 16), _MM_HINT_T1);
        _mm_prefetch((const char *)(q1 + k), _MM_HINT_T1);
        _mm_prefetch((const char *)(q1 + k + 16), _MM_HINT_T1);
        _mm_prefetch((const char *)(q2 + k), _MM_HINT_T1);
        _mm_prefetch((const char *)(q2 + k + 16), _MM_HINT_T1);
        _mm_prefetch((const char *)(q3 + k), _MM_HINT_T1);
        _mm_prefetch((const char *)(q3 + k + 16), _MM_HINT_T1);
        __m256 s0 = _mm256_load_ps(bin_sum + k),      s1 = _mm256_load_ps(bin_sum + k + 8);
        __m256 s2 = _mm256_load_ps(bin_sum + k + 16), s3 = _mm256_load_ps(bin_sum + k + 24);
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p0 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p0 + k + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p0 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p0 + k + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p1 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p1 + k + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p1 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p1 + k + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p2 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p2 + k + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p2 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p2 + k + 24));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p3 + k));      s1 = _mm256_add_ps(s1, _mm256_loadu_ps(p3 + k + 8));
        s2 = _mm256_add_ps(s2, _mm256_loadu_ps(p3 + k + 16)); s3 = _mm256_add_ps(s3, _mm256_loadu_ps(p3 + k + 24));
        _mm256_store_ps(bin_sum + k,      s0); _mm256_store_ps(bin_sum + k + 8,  s1);
        _mm256_store_ps(bin_sum + k + 16, s2); _mm256_store_ps(bin_sum + k + 24, s3);
    }
    for (; k + 8 <= slen; k += 8) {
        __m256 s0 = _mm256_load_ps(bin_sum + k);
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p0 + k));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p1 + k));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p2 + k));
        s0 = _mm256_add_ps(s0, _mm256_loadu_ps(p3 + k));
        _mm256_store_ps(bin_sum + k, s0);
    }
    for (; k < slen; k++) {
        float s = bin_sum[k];
        s += p0[k]; s += p1[k]; s += p2[k]; s += p3[k];
        bin_sum[k] = s;
    }
}

static __attribute__((noinline)) void child_binsum_slice(const float *const *ptrs, int32_t M_act, int32_t off_base,
                                                         int32_t slen, float *bin_sum) {
    /* Tile k in 2048-float (8 KB) chunks so bin_sum (8 KB) + 4 active segment slices (32 KB) stay in 48 KB L1D. */
    for (int32_t k0 = 0; k0 < slen; k0 += 2048) {
        int32_t clen = (slen - k0 < 2048) ? (slen - k0) : 2048;
        int32_t off = off_base + k0;
        float *bs = bin_sum + k0;
        int32_t m = 0;
        if (M_act >= 4) {
            child_binsum_m4_init(ptrs[0] + off, ptrs[1] + off, ptrs[2] + off, ptrs[3] + off, clen, bs);
            m = 4;
            for (; m + 4 <= M_act; m += 4) {
                int32_t qm = (m + 8 <= M_act) ? (m + 4) : m;
                child_binsum_m4_accum_pf(ptrs[m + 0] + off, ptrs[m + 1] + off, ptrs[m + 2] + off, ptrs[m + 3] + off,
                                         ptrs[qm + 0] + off, ptrs[qm + 1] + off, ptrs[qm + 2] + off, ptrs[qm + 3] + off,
                                         clen, bs);
            }
        } else {
            memcpy(bs, ptrs[0] + off, (size_t)clen * sizeof(float));
            m = 1;
        }
        for (; m < M_act; m++) {
            const float *pm = ptrs[m] + off;
            int32_t k = 0;
            for (; k + 8 <= clen; k += 8) {
                _mm256_store_ps(bs + k, _mm256_add_ps(_mm256_load_ps(bs + k), _mm256_loadu_ps(pm + k)));
            }
            for (; k < clen; k++) bs[k] += pm[k];
        }
    }
}

/* Zero-spill dual-accumulator (j += 16) dense 8-segment kernels for child_batch (breaks 8-deep vaddps chain,
 * preserves exact left-to-right IEEE-754 summation order). */
static __attribute__((noinline)) void child_dense8_eq_accum(
    const float *const *p, const int32_t *b0, const int32_t *br, int32_t d_pos, float *acc) {
    const float *p0 = p[0], *p1 = p[1], *p2 = p[2], *p3 = p[3];
    const float *p4 = p[4], *p5 = p[5], *p6 = p[6], *p7 = p[7];
    const int32_t d16 = d_pos & ~15;
    for (int32_t j = 0; j < d16; j += 16) {
        int32_t o0 = b0[j >> 3], o1 = b0[(j >> 3) + 1];
        __m256i vr0 = _mm256_load_si256((const __m256i *)(br + j));
        __m256i vr1 = _mm256_load_si256((const __m256i *)(br + j + 8));
        __m256 s0 = _mm256_load_ps(acc + j), s1 = _mm256_load_ps(acc + j + 8);
        s0 = _mm256_add_ps(s0, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p0 + o0), vr0));
        s1 = _mm256_add_ps(s1, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p0 + o1), vr1));
        s0 = _mm256_add_ps(s0, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p1 + o0), vr0));
        s1 = _mm256_add_ps(s1, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p1 + o1), vr1));
        s0 = _mm256_add_ps(s0, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p2 + o0), vr0));
        s1 = _mm256_add_ps(s1, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p2 + o1), vr1));
        s0 = _mm256_add_ps(s0, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p3 + o0), vr0));
        s1 = _mm256_add_ps(s1, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p3 + o1), vr1));
        s0 = _mm256_add_ps(s0, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p4 + o0), vr0));
        s1 = _mm256_add_ps(s1, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p4 + o1), vr1));
        s0 = _mm256_add_ps(s0, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p5 + o0), vr0));
        s1 = _mm256_add_ps(s1, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p5 + o1), vr1));
        s0 = _mm256_add_ps(s0, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p6 + o0), vr0));
        s1 = _mm256_add_ps(s1, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p6 + o1), vr1));
        s0 = _mm256_add_ps(s0, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p7 + o0), vr0));
        s1 = _mm256_add_ps(s1, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p7 + o1), vr1));
        _mm256_store_ps(acc + j, s0);
        _mm256_store_ps(acc + j + 8, s1);
    }
    if (d16 < d_pos) {
        int32_t o0 = b0[d16 >> 3];
        __m256i vr = _mm256_load_si256((const __m256i *)(br + d16));
        __m256 s = _mm256_load_ps(acc + d16);
        s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p0 + o0), vr));
        s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p1 + o0), vr));
        s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p2 + o0), vr));
        s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p3 + o0), vr));
        s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p4 + o0), vr));
        s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p5 + o0), vr));
        s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p6 + o0), vr));
        s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p7 + o0), vr));
        _mm256_store_ps(acc + d16, s);
    }
}

static __attribute__((noinline)) void child_dense8_q_accum(
    const float *const *p, const int32_t *tm, const int32_t *b0, const int32_t *br,
    const int32_t *bq, int32_t d_pos, float *acc) {
    const int32_t d16 = d_pos & ~15;
    for (int32_t j = 0; j < d16; j += 16) {
        int32_t o0 = b0[j >> 3], o1 = b0[(j >> 3) + 1];
        __m256i vr0 = _mm256_load_si256((const __m256i *)(br + j));
        __m256i vr1 = _mm256_load_si256((const __m256i *)(br + j + 8));
        __m256i vq0 = _mm256_load_si256((const __m256i *)(bq + j));
        __m256i vq1 = _mm256_load_si256((const __m256i *)(bq + j + 8));
        __m256 s0 = _mm256_load_ps(acc + j), s1 = _mm256_load_ps(acc + j + 8);
        for (int r = 0; r < 8; r++) {
            const float *pr = p[r];
            __m256i tr = _mm256_set1_epi32(tm[r]);
            s0 = _mm256_add_ps(s0, _mm256_permutevar8x32_ps(_mm256_loadu_ps(pr + o0), _mm256_sub_epi32(vr0, _mm256_cmpgt_epi32(vq0, tr))));
            s1 = _mm256_add_ps(s1, _mm256_permutevar8x32_ps(_mm256_loadu_ps(pr + o1), _mm256_sub_epi32(vr1, _mm256_cmpgt_epi32(vq1, tr))));
        }
        _mm256_store_ps(acc + j, s0);
        _mm256_store_ps(acc + j + 8, s1);
    }
    if (d16 < d_pos) {
        int32_t o0 = b0[d16 >> 3];
        __m256i vr = _mm256_load_si256((const __m256i *)(br + d16));
        __m256i vq = _mm256_load_si256((const __m256i *)(bq + d16));
        __m256 s = _mm256_load_ps(acc + d16);
        for (int r = 0; r < 8; r++) {
            const float *pr = p[r];
            __m256i tr = _mm256_set1_epi32(tm[r]);
            s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(pr + o0), _mm256_sub_epi32(vr, _mm256_cmpgt_epi32(vq, tr))));
        }
        _mm256_store_ps(acc + d16, s);
    }
}
#endif

/* O(1) deterministic sample check: returns 1 when the template list has many distinct (fd, fdd)
 * classes (estimated mean class size < 12, e.g. A3* lattice children where mean_clen ~ 2.6). */
static int child_has_many_classes(const vn_templates *tpl) {
    int64_t n = tpl->n;
    if (n < 64) return 0;
    const double *fd_a = tpl->lam[1], *fdd_a = tpl->lam[2];
    const int64_t S = (n < 512) ? n : 512;
    const int64_t step = n / S;
    uint64_t hk1[1024], hk2[1024];
    uint8_t used[1024];
    memset(used, 0, sizeof used);
    int64_t n_uniq = 0;
    for (int64_t k = 0; k < S; k++) {
        int64_t idx = k * step;
        uint64_t u1 = 0, u2 = 0;
        memcpy(&u1, &fd_a[idx], 8);
        memcpy(&u2, &fdd_a[idx], 8);
        uint64_t h = (u1 * 0x9E3779B97F4A7C15ull) ^ (u2 * 0xBF58476D1CE4E5B9ull);
        h ^= h >> 33;
        uint32_t pos = (uint32_t)h & 1023u;
        while (used[pos]) {
            if (hk1[pos] == u1 && hk2[pos] == u2) goto seen;
            pos = (pos + 1u) & 1023u;
        }
        used[pos] = 1;
        hk1[pos] = u1;
        hk2[pos] = u2;
        n_uniq++;
    seen:;
    }
    return (n_uniq * 12 > S);
}

#if VN_COMB_AVX2
/* Exact AVX2 8-wide nonint_split_f(f * inv_df) matching scalar nonint_split_f bit-for-bit (NO FMA). */
static inline void mc_split_f8_avx2(__m256d vf0, __m256d vf1, __m256d vinv_df, __m256i *vfi_out, __m256i *vfq_out) {
    const __m256d vzero = _mm256_setzero_pd();
    const __m256d vone = _mm256_set1_pd(1.0);
    const __m256d vsc = _mm256_set1_pd(VN_FRAC_SCALE);
    const __m128i vqzero = _mm_setzero_si128();
    const __m128i vqmax = _mm_set1_epi32(VN_FRAC_MAX - 1);

    __m256d fb0 = _mm256_mul_pd(vf0, vinv_df);
    __m256d fi0 = _mm256_floor_pd(fb0);
    __m256d ff0 = _mm256_max_pd(_mm256_sub_pd(fb0, fi0), vzero);
    __m256d ge0 = _mm256_cmp_pd(ff0, vone, _CMP_GE_OQ);
    fi0 = _mm256_add_pd(fi0, _mm256_and_pd(ge0, vone));
    ff0 = _mm256_andnot_pd(ge0, ff0);
    __m128i q0 = _mm_min_epi32(_mm_max_epi32(_mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_mul_pd(ff0, vsc))), vqzero), vqmax);

    __m256d fb1 = _mm256_mul_pd(vf1, vinv_df);
    __m256d fi1 = _mm256_floor_pd(fb1);
    __m256d ff1 = _mm256_max_pd(_mm256_sub_pd(fb1, fi1), vzero);
    __m256d ge1 = _mm256_cmp_pd(ff1, vone, _CMP_GE_OQ);
    fi1 = _mm256_add_pd(fi1, _mm256_and_pd(ge1, vone));
    ff1 = _mm256_andnot_pd(ge1, ff1);
    __m128i q1 = _mm_min_epi32(_mm_max_epi32(_mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_mul_pd(ff1, vsc))), vqzero), vqmax);

    *vfi_out = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(fi0)), _mm256_cvttpd_epi32(fi1), 1);
    *vfq_out = _mm256_inserti128_si256(_mm256_castsi128_si256(q0), q1, 1);
}

/* Exact AVX2 8-wide bin index using split/carry arithmetic matching class-batched & GPU bit-for-bit (NO FMA).
 * Mathematical identity: for integer fq in [0, 2^30-1], ffq = fq * 2^-30 is IEEE-754 exact, and
 * fq >= ceil((1 - dfm) * 2^30)  <==>  ffq >= (1 - dfm) (exact for all dfm in [0, 1], including dfm == 1.0
 * where di = -1 and ffq >= 0 adds +1 -> 0). Uses vt_half = 0.5 * vt (exact exponent decrement). */
static inline __m256i mc_bin8_split_avx2(__m256i vfi, __m256d vffq0, __m256d vffq1, __m256d vfd0, __m256d vfd1,
                                         __m256d vfdd0, __m256d vfdd1, __m256d vt, __m256d vt_half,
                                         __m256d vu, int use_u, __m256d vinv_df, __m256i vpk) {
    const __m256d vhalf = _mm256_set1_pd(0.5);
    const __m256d vone = _mm256_set1_pd(1.0);

    __m256d d0 = _mm256_add_pd(_mm256_mul_pd(vfd0, vt), _mm256_mul_pd(_mm256_mul_pd(vfdd0, vt_half), vt));
    __m256d d1 = _mm256_add_pd(_mm256_mul_pd(vfd1, vt), _mm256_mul_pd(_mm256_mul_pd(vfdd1, vt_half), vt));
    __m256d db0 = use_u ? _mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(d0, vinv_df), vu), vhalf)
                        : _mm256_add_pd(_mm256_mul_pd(d0, vinv_df), vhalf);
    __m256d db1 = use_u ? _mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(d1, vinv_df), vu), vhalf)
                        : _mm256_add_pd(_mm256_mul_pd(d1, vinv_df), vhalf);

    __m256d di0 = _mm256_floor_pd(db0);
    __m256d c0 = _mm256_cmp_pd(vffq0, _mm256_sub_pd(vone, _mm256_sub_pd(db0, di0)), _CMP_GE_OQ);
    di0 = _mm256_add_pd(di0, _mm256_and_pd(c0, vone));

    __m256d di1 = _mm256_floor_pd(db1);
    __m256d c1 = _mm256_cmp_pd(vffq1, _mm256_sub_pd(vone, _mm256_sub_pd(db1, di1)), _CMP_GE_OQ);
    di1 = _mm256_add_pd(di1, _mm256_and_pd(c1, vone));

    __m256i vdi = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(di0)), _mm256_cvttpd_epi32(di1), 1);
    return _mm256_add_epi32(_mm256_add_epi32(vfi, vdi), vpk);
}

/* Exact AVX2 8-wide uniform-1D column lookup matching vn_col_lookup_find bit-for-bit (NO FMA). */
static inline __m256i mc_col8_avx2(__m256d vfd0, __m256d vfd1, __m256d vfdd0, __m256d vfdd1, __m256d vt,
                                   __m256d vfd0_lk, __m256d vinv_dfd, __m256d vcmax_d) {
    const __m256d vzero = _mm256_setzero_pd();
    const __m256d vhalf = _mm256_set1_pd(0.5);
    __m256d fds0 = _mm256_add_pd(vfd0, _mm256_mul_pd(vfdd0, vt));
    __m256d fds1 = _mm256_add_pd(vfd1, _mm256_mul_pd(vfdd1, vt));
    __m256d c0 = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_add_pd(_mm256_mul_pd(_mm256_sub_pd(fds0, vfd0_lk), vinv_dfd), vhalf)), vzero), vcmax_d);
    __m256d c1 = _mm256_min_pd(_mm256_max_pd(_mm256_floor_pd(_mm256_add_pd(_mm256_mul_pd(_mm256_sub_pd(fds1, vfd0_lk), vinv_dfd), vhalf)), vzero), vcmax_d);
    return _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(c0)), _mm256_cvttpd_epi32(c1), 1);
}

/* Exact AVX2 8-wide uniform-1D column lookup when u is proven in [0, n_col): floor/clamp are no-ops (NO FMA). */
static inline __m256i mc_col8_inb_avx2(__m256d vfd0, __m256d vfd1, __m256d vfdd0, __m256d vfdd1, __m256d vt,
                                       __m256d vfd0_lk, __m256d vinv_dfd) {
    const __m256d vhalf = _mm256_set1_pd(0.5);
    __m256d fds0 = _mm256_add_pd(vfd0, _mm256_mul_pd(vfdd0, vt));
    __m256d fds1 = _mm256_add_pd(vfd1, _mm256_mul_pd(vfdd1, vt));
    __m256d u0 = _mm256_add_pd(_mm256_mul_pd(_mm256_sub_pd(fds0, vfd0_lk), vinv_dfd), vhalf);
    __m256d u1 = _mm256_add_pd(_mm256_mul_pd(_mm256_sub_pd(fds1, vfd0_lk), vinv_dfd), vhalf);
    return _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(u0)), _mm256_cvttpd_epi32(u1), 1);
}

/* Exact AVX2 8-class base bin offset (di + pk) and int32 carry threshold (tq - 1) matching scalar & GPU bit-for-bit (NO FMA).
 * Mathematical invariants for any finite db with |db| < 2^30:
 * - dfm = db - floor(db) >= 0.0 always; only db in [-2^-53, 0) can yield dfm == 1.0 (handled by ge1 -> di += 1, dfm = 0).
 * - Thus dfm in [0.0, 1.0) -> (1.0 - dfm) in (0.0, 1.0] -> ceil((1.0 - dfm) * 2^30) is guaranteed in [1, 2^30]. */
static inline void mc_class8_base_thr_avx2(__m256d vfd0, __m256d vfd1, __m256d vfdd0, __m256d vfdd1,
                                           __m256d vt, __m256d vt_half, __m256d vu, int use_u,
                                           __m256d vinv_df, __m256i vpk,
                                           __m256i *vbase_out, __m256i *vthrm1_out) {
    const __m256d vhalf = _mm256_set1_pd(0.5);
    const __m256d vone = _mm256_set1_pd(1.0);
    const __m256d vscale = _mm256_set1_pd(VN_FRAC_SCALE);

    __m256d d0 = _mm256_add_pd(_mm256_mul_pd(vfd0, vt), _mm256_mul_pd(_mm256_mul_pd(vfdd0, vt_half), vt));
    __m256d d1 = _mm256_add_pd(_mm256_mul_pd(vfd1, vt), _mm256_mul_pd(_mm256_mul_pd(vfdd1, vt_half), vt));
    __m256d db0 = use_u ? _mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(d0, vinv_df), vu), vhalf)
                        : _mm256_add_pd(_mm256_mul_pd(d0, vinv_df), vhalf);
    __m256d db1 = use_u ? _mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(d1, vinv_df), vu), vhalf)
                        : _mm256_add_pd(_mm256_mul_pd(d1, vinv_df), vhalf);

    __m256d di0 = _mm256_floor_pd(db0);
    __m256d dfm0 = _mm256_sub_pd(db0, di0);
    __m256d ge1_0 = _mm256_cmp_pd(dfm0, vone, _CMP_GE_OQ);
    di0 = _mm256_add_pd(di0, _mm256_and_pd(ge1_0, vone));
    dfm0 = _mm256_andnot_pd(ge1_0, dfm0);
    __m256d tq0 = _mm256_ceil_pd(_mm256_mul_pd(_mm256_sub_pd(vone, dfm0), vscale));

    __m256d di1 = _mm256_floor_pd(db1);
    __m256d dfm1 = _mm256_sub_pd(db1, di1);
    __m256d ge1_1 = _mm256_cmp_pd(dfm1, vone, _CMP_GE_OQ);
    di1 = _mm256_add_pd(di1, _mm256_and_pd(ge1_1, vone));
    dfm1 = _mm256_andnot_pd(ge1_1, dfm1);
    __m256d tq1 = _mm256_ceil_pd(_mm256_mul_pd(_mm256_sub_pd(vone, dfm1), vscale));

    __m256i vdi = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(di0)), _mm256_cvttpd_epi32(di1), 1);
    __m256i vtq = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm256_cvttpd_epi32(tq0)), _mm256_cvttpd_epi32(tq1), 1);
    *vbase_out = _mm256_add_epi32(vdi, vpk);
    *vthrm1_out = _mm256_sub_epi32(vtq, _mm256_set1_epi32(1));
}

/* Class-grouped 8-class x K-template AVX2 register-resident g-outer strip kernels (K in {4, 3, 2, 1}):
 * keeps acc[0..K-1] and (vfd, vfdd) in YMM registers across the entire m0..m1 segment strip,
 * shares exact (di + pk, tq - 1, col) across all K templates of each class, and preserves
 * exact left-to-right IEEE-754 summation order and exact split/carry bin arithmetic (bit-identical). */
#define DEFINE_INCOH_CLSK_STRIP(K, SFX, GATHER8, MGATHER8) \
static __attribute__((noinline)) void incoh_list_cls##K##_strip_##SFX( \
    const float *const *seg_ptrs, const double *t_act, const double *t_half, const double *u_act, \
    const int32_t *pk_act, const uint8_t *seg_inb, const int32_t *b_const_ci, int32_t m0, int32_t m1, \
    int32_t n_col, int32_t stride, int64_t row_len, double inv_df, const double *fd0_act, double inv_dfd, \
    int all_u_zero, int const_col_run, int col_inb_run, \
    const double *restrict g_fd, const double *restrict g_fdd, \
    const int32_t *restrict g_fi, const int32_t *restrict g_fq, \
    float *restrict g_acc, int64_t n_grp, int first_strip) { \
    const __m256d vinv_df = _mm256_set1_pd(inv_df); \
    const __m256d vinv_dfd = _mm256_set1_pd(inv_dfd); \
    const __m256d vzero_d = _mm256_setzero_pd(); \
    const __m256d vcmax_d = _mm256_set1_pd((double)(n_col - 1)); \
    const __m256i vstride = _mm256_set1_epi32(stride); \
    const __m256i vzero_i = _mm256_setzero_si256(); \
    const __m256i vrow_i = _mm256_set1_epi32((int32_t)row_len); \
    const int multi_col = (n_col > 1 && !const_col_run); \
    int all_inb = 1; \
    for (int32_t m = m0; m < m1; m++) { \
        if (!seg_inb[m]) { all_inb = 0; break; } \
    } \
    if (all_inb && !multi_col && all_u_zero) { \
        for (int64_t g = 0; g < n_grp; g++) { \
            const __m256d vfd0 = _mm256_load_pd(g_fd + g * 8); \
            const __m256d vfd1 = _mm256_load_pd(g_fd + g * 8 + 4); \
            const __m256d vfdd0 = _mm256_load_pd(g_fdd + g * 8); \
            const __m256d vfdd1 = _mm256_load_pd(g_fdd + g * 8 + 4); \
            const int32_t *fi_p = g_fi + g * ((int64_t)(K) * 8); \
            const int32_t *fq_p = g_fq + g * ((int64_t)(K) * 8); \
            float *acc_p = g_acc + g * ((int64_t)(K) * 8); \
            __m256 acc[K]; \
            __m256i vfi_r[K], vfq_r[K]; \
            for (int k = 0; k < (K); k++) { \
                acc[k] = first_strip ? _mm256_setzero_ps() : _mm256_load_ps(acc_p + k * 8); \
                if ((K) <= 2) { \
                    vfi_r[k] = _mm256_load_si256((const __m256i *)(fi_p + k * 8)); \
                    vfq_r[k] = _mm256_load_si256((const __m256i *)(fq_p + k * 8)); \
                } \
            } \
            for (int32_t m = m0; m < m1; m++) { \
                __m256i vbase, vthrm1; \
                mc_class8_base_thr_avx2(vfd0, vfd1, vfdd0, vfdd1, _mm256_set1_pd(t_act[m]), _mm256_set1_pd(t_half[m]), \
                                        vzero_d, 0, vinv_df, _mm256_set1_epi32(pk_act[m]), &vbase, &vthrm1); \
                const float *sp_m = seg_ptrs[m]; \
                for (int k = 0; k < (K); k++) { \
                    __m256i vfi = ((K) <= 2) ? vfi_r[k] : _mm256_load_si256((const __m256i *)(fi_p + k * 8)); \
                    __m256i vfq = ((K) <= 2) ? vfq_r[k] : _mm256_load_si256((const __m256i *)(fq_p + k * 8)); \
                    __m256i voff = _mm256_sub_epi32(_mm256_add_epi32(vbase, vfi), _mm256_cmpgt_epi32(vfq, vthrm1)); \
                    acc[k] = _mm256_add_ps(acc[k], GATHER8(sp_m, voff)); \
                } \
            } \
            for (int k = 0; k < (K); k++) _mm256_store_ps(acc_p + k * 8, acc[k]); \
        } \
    } else if (all_inb && multi_col && all_u_zero && col_inb_run) { \
        for (int64_t g = 0; g < n_grp; g++) { \
            const __m256d vfd0 = _mm256_load_pd(g_fd + g * 8); \
            const __m256d vfd1 = _mm256_load_pd(g_fd + g * 8 + 4); \
            const __m256d vfdd0 = _mm256_load_pd(g_fdd + g * 8); \
            const __m256d vfdd1 = _mm256_load_pd(g_fdd + g * 8 + 4); \
            const int32_t *fi_p = g_fi + g * ((int64_t)(K) * 8); \
            const int32_t *fq_p = g_fq + g * ((int64_t)(K) * 8); \
            float *acc_p = g_acc + g * ((int64_t)(K) * 8); \
            __m256 acc[K]; \
            __m256i vfi_r[K], vfq_r[K]; \
            for (int k = 0; k < (K); k++) { \
                acc[k] = first_strip ? _mm256_setzero_ps() : _mm256_load_ps(acc_p + k * 8); \
                if ((K) <= 2) { \
                    vfi_r[k] = _mm256_load_si256((const __m256i *)(fi_p + k * 8)); \
                    vfq_r[k] = _mm256_load_si256((const __m256i *)(fq_p + k * 8)); \
                } \
            } \
            for (int32_t m = m0; m < m1; m++) { \
                const __m256d vt = _mm256_set1_pd(t_act[m]); \
                __m256i vbase, vthrm1; \
                mc_class8_base_thr_avx2(vfd0, vfd1, vfdd0, vfdd1, vt, _mm256_set1_pd(t_half[m]), \
                                        vzero_d, 0, vinv_df, _mm256_set1_epi32(pk_act[m]), &vbase, &vthrm1); \
                __m256i vci = mc_col8_inb_avx2(vfd0, vfd1, vfdd0, vfdd1, vt, _mm256_set1_pd(fd0_act[m]), vinv_dfd); \
                vbase = _mm256_add_epi32(_mm256_mullo_epi32(vci, vstride), vbase); \
                const float *sp_m = seg_ptrs[m]; \
                for (int k = 0; k < (K); k++) { \
                    __m256i vfi = ((K) <= 2) ? vfi_r[k] : _mm256_load_si256((const __m256i *)(fi_p + k * 8)); \
                    __m256i vfq = ((K) <= 2) ? vfq_r[k] : _mm256_load_si256((const __m256i *)(fq_p + k * 8)); \
                    __m256i voff = _mm256_sub_epi32(_mm256_add_epi32(vbase, vfi), _mm256_cmpgt_epi32(vfq, vthrm1)); \
                    acc[k] = _mm256_add_ps(acc[k], GATHER8(sp_m, voff)); \
                } \
            } \
            for (int k = 0; k < (K); k++) _mm256_store_ps(acc_p + k * 8, acc[k]); \
        } \
    } else if (all_inb && multi_col && all_u_zero) { \
        for (int64_t g = 0; g < n_grp; g++) { \
            const __m256d vfd0 = _mm256_load_pd(g_fd + g * 8); \
            const __m256d vfd1 = _mm256_load_pd(g_fd + g * 8 + 4); \
            const __m256d vfdd0 = _mm256_load_pd(g_fdd + g * 8); \
            const __m256d vfdd1 = _mm256_load_pd(g_fdd + g * 8 + 4); \
            const int32_t *fi_p = g_fi + g * ((int64_t)(K) * 8); \
            const int32_t *fq_p = g_fq + g * ((int64_t)(K) * 8); \
            float *acc_p = g_acc + g * ((int64_t)(K) * 8); \
            __m256 acc[K]; \
            for (int k = 0; k < (K); k++) acc[k] = first_strip ? _mm256_setzero_ps() : _mm256_load_ps(acc_p + k * 8); \
            for (int32_t m = m0; m < m1; m++) { \
                const __m256d vt = _mm256_set1_pd(t_act[m]); \
                __m256i vbase, vthrm1; \
                mc_class8_base_thr_avx2(vfd0, vfd1, vfdd0, vfdd1, vt, _mm256_set1_pd(t_half[m]), \
                                        vzero_d, 0, vinv_df, _mm256_set1_epi32(pk_act[m]), &vbase, &vthrm1); \
                const __m256d vfd0_m = _mm256_set1_pd(fd0_act[m]); \
                __m256i vci = (b_const_ci[m] == -2) ? mc_col8_inb_avx2(vfd0, vfd1, vfdd0, vfdd1, vt, vfd0_m, vinv_dfd) \
                                                    : mc_col8_avx2(vfd0, vfd1, vfdd0, vfdd1, vt, vfd0_m, vinv_dfd, vcmax_d); \
                vbase = _mm256_add_epi32(_mm256_mullo_epi32(vci, vstride), vbase); \
                const float *sp_m = seg_ptrs[m]; \
                for (int k = 0; k < (K); k++) { \
                    __m256i vfi = _mm256_load_si256((const __m256i *)(fi_p + k * 8)); \
                    __m256i vfq = _mm256_load_si256((const __m256i *)(fq_p + k * 8)); \
                    __m256i voff = _mm256_sub_epi32(_mm256_add_epi32(vbase, vfi), _mm256_cmpgt_epi32(vfq, vthrm1)); \
                    acc[k] = _mm256_add_ps(acc[k], GATHER8(sp_m, voff)); \
                } \
            } \
            for (int k = 0; k < (K); k++) _mm256_store_ps(acc_p + k * 8, acc[k]); \
        } \
    } else { \
        for (int64_t g = 0; g < n_grp; g++) { \
            const __m256d vfd0 = _mm256_load_pd(g_fd + g * 8); \
            const __m256d vfd1 = _mm256_load_pd(g_fd + g * 8 + 4); \
            const __m256d vfdd0 = _mm256_load_pd(g_fdd + g * 8); \
            const __m256d vfdd1 = _mm256_load_pd(g_fdd + g * 8 + 4); \
            const int32_t *fi_p = g_fi + g * ((int64_t)(K) * 8); \
            const int32_t *fq_p = g_fq + g * ((int64_t)(K) * 8); \
            float *acc_p = g_acc + g * ((int64_t)(K) * 8); \
            __m256 acc[K]; \
            for (int k = 0; k < (K); k++) acc[k] = first_strip ? _mm256_setzero_ps() : _mm256_load_ps(acc_p + k * 8); \
            for (int32_t m = m0; m < m1; m++) { \
                const __m256d vt = _mm256_set1_pd(t_act[m]); \
                __m256i vbase, vthrm1; \
                mc_class8_base_thr_avx2(vfd0, vfd1, vfdd0, vfdd1, vt, _mm256_set1_pd(t_half[m]), \
                                        _mm256_set1_pd(u_act[m]), !all_u_zero, vinv_df, _mm256_set1_epi32(pk_act[m]), &vbase, &vthrm1); \
                __m256i vcoff = vzero_i; \
                if (multi_col) { \
                    const __m256d vfd0_m = _mm256_set1_pd(fd0_act[m]); \
                    __m256i vci = (b_const_ci[m] == -2) ? mc_col8_inb_avx2(vfd0, vfd1, vfdd0, vfdd1, vt, vfd0_m, vinv_dfd) \
                                                        : mc_col8_avx2(vfd0, vfd1, vfdd0, vfdd1, vt, vfd0_m, vinv_dfd, vcmax_d); \
                    vcoff = _mm256_mullo_epi32(vci, vstride); \
                } \
                const float *sp_m = seg_ptrs[m]; \
                if (seg_inb[m]) { \
                    __m256i vbo = multi_col ? _mm256_add_epi32(vcoff, vbase) : vbase; \
                    for (int k = 0; k < (K); k++) { \
                        __m256i vfi = _mm256_load_si256((const __m256i *)(fi_p + k * 8)); \
                        __m256i vfq = _mm256_load_si256((const __m256i *)(fq_p + k * 8)); \
                        __m256i voff = _mm256_sub_epi32(_mm256_add_epi32(vbo, vfi), _mm256_cmpgt_epi32(vfq, vthrm1)); \
                        acc[k] = _mm256_add_ps(acc[k], GATHER8(sp_m, voff)); \
                    } \
                } else { \
                    for (int k = 0; k < (K); k++) { \
                        __m256i vfi = _mm256_load_si256((const __m256i *)(fi_p + k * 8)); \
                        __m256i vfq = _mm256_load_si256((const __m256i *)(fq_p + k * 8)); \
                        __m256i vb = _mm256_sub_epi32(_mm256_add_epi32(vbase, vfi), _mm256_cmpgt_epi32(vfq, vthrm1)); \
                        __m256i mask = _mm256_andnot_si256(_mm256_cmpgt_epi32(vzero_i, vb), _mm256_cmpgt_epi32(vrow_i, vb)); \
                        __m256i voff = _mm256_and_si256(multi_col ? _mm256_add_epi32(vcoff, vb) : vb, mask); \
                        acc[k] = _mm256_add_ps(acc[k], MGATHER8(sp_m, voff, mask)); \
                    } \
                } \
            } \
            for (int k = 0; k < (K); k++) _mm256_store_ps(acc_p + k * 8, acc[k]); \
        } \
    } \
}

#define VN_HW_GATHER8(b, voff) _mm256_i32gather_ps((b), (voff), 4)
#define VN_HW_MGATHER8(b, voff, mask) _mm256_mask_i32gather_ps(_mm256_setzero_ps(), (b), (voff), _mm256_castsi256_ps(mask), 4)
DEFINE_INCOH_CLSK_STRIP(4, avx2, VN_HW_GATHER8, VN_HW_MGATHER8)
DEFINE_INCOH_CLSK_STRIP(3, avx2, VN_HW_GATHER8, VN_HW_MGATHER8)
DEFINE_INCOH_CLSK_STRIP(2, avx2, VN_HW_GATHER8, VN_HW_MGATHER8)
DEFINE_INCOH_CLSK_STRIP(1, avx2, VN_HW_GATHER8, VN_HW_MGATHER8)
#if VN_ID_AVX512
/* Zen 4/5 twins (dispatched with the AVX-512 kernels on AMD CPUs): vgatherdps is slow there (EPYC 4565P:
 * 0.61 elements/cycle for ymm, 0.81 for zmm gathers), 8 scalar loads + vinsertps reach ~1.5 elements/cycle.
 * The same 8 floats are loaded and added in the same order: bit-identical to the gather kernels. Masked lanes read
 * b[0] (offset 0 is in the segment row, exactly what the AVX2 masked path passes as the masked offset) and are zeroed,
 * as the masked gather's zero source. */
static inline __attribute__((always_inline)) __m256 vn_ld_gather8(const float *b, __m256i voff) {
    int32_t o[8] __attribute__((aligned(32)));
    _mm256_store_si256((__m256i *)o, voff);
    /* keep the store + 8 scalar reloads (store-to-load forwarded): without this gcc emits vpextrd (2 uops each) */
    __asm__("" : "+m"(*(int32_t(*)[8])o));
    __m128 x0 = _mm_load_ss(b + o[0]);
    x0 = _mm_insert_ps(x0, _mm_load_ss(b + o[1]), 0x10);
    x0 = _mm_insert_ps(x0, _mm_load_ss(b + o[2]), 0x20);
    x0 = _mm_insert_ps(x0, _mm_load_ss(b + o[3]), 0x30);
    __m128 x1 = _mm_load_ss(b + o[4]);
    x1 = _mm_insert_ps(x1, _mm_load_ss(b + o[5]), 0x10);
    x1 = _mm_insert_ps(x1, _mm_load_ss(b + o[6]), 0x20);
    x1 = _mm_insert_ps(x1, _mm_load_ss(b + o[7]), 0x30);
    return _mm256_insertf128_ps(_mm256_castps128_ps256(x0), x1, 1);
}
#define VN_LD_GATHER8(b, voff) vn_ld_gather8((b), (voff))
#define VN_LD_MGATHER8(b, voff, mask) _mm256_and_ps(vn_ld_gather8((b), (voff)), _mm256_castsi256_ps(mask))
DEFINE_INCOH_CLSK_STRIP(4, ldg, VN_LD_GATHER8, VN_LD_MGATHER8)
DEFINE_INCOH_CLSK_STRIP(3, ldg, VN_LD_GATHER8, VN_LD_MGATHER8)
DEFINE_INCOH_CLSK_STRIP(2, ldg, VN_LD_GATHER8, VN_LD_MGATHER8)
DEFINE_INCOH_CLSK_STRIP(1, ldg, VN_LD_GATHER8, VN_LD_MGATHER8)
#endif

#if VN_ID_AVX512
/* 16-class AVX-512 twins of the class strips (two consecutive 8-class groups per register): the exact double
 * split/carry arithmetic of mc_class8_base_thr_avx2 / mc_col8(_inb)_avx2 on 8 doubles per ZMM (same operations, same
 * order, NO FMA: -std=c17 implies -ffp-contract=off), 16 int32 offsets per register, 16 scalar-load gathers, and the
 * same left-to-right per-template additions. One generic body (the general formula of the AVX2 kernel's last branch,
 * which the AVX2 kernel's specialised branches reproduce exactly); an odd last group runs the 8-class _ldg kernel. */
VN_T512 static inline __attribute__((always_inline)) __m512 vn_ld_gather16(const float *b, __m512i voff) {
    int32_t o[16] __attribute__((aligned(64)));
    _mm512_store_si512((void *)o, voff);
    __asm__("" : "+m"(*(int32_t(*)[16])o));
    __m128 x[4];
    for (int q = 0; q < 4; q++) {
        __m128 v = _mm_load_ss(b + o[4 * q]);
        v = _mm_insert_ps(v, _mm_load_ss(b + o[4 * q + 1]), 0x10);
        v = _mm_insert_ps(v, _mm_load_ss(b + o[4 * q + 2]), 0x20);
        v = _mm_insert_ps(v, _mm_load_ss(b + o[4 * q + 3]), 0x30);
        x[q] = v;
    }
    __m512 r = _mm512_castps128_ps512(x[0]);
    r = _mm512_insertf32x4(r, x[1], 1);
    r = _mm512_insertf32x4(r, x[2], 2);
    return _mm512_insertf32x4(r, x[3], 3);
}

/* 8 classes (one group): db -> (di + pk, tq - 1) exactly as mc_class8_base_thr_avx2 (per lane identical ops) */
VN_T512 static inline __attribute__((always_inline)) void mc_class8_base_thr_x512(
    __m512d vfd, __m512d vfdd, __m512d vt, __m512d vt_half, __m512d vu, int use_u, __m512d vinv_df,
    __m256i *vdi_out, __m256i *vtq_out) {
    const __m512d vhalf = _mm512_set1_pd(0.5), vone = _mm512_set1_pd(1.0), vscale = _mm512_set1_pd(VN_FRAC_SCALE);
    __m512d d = _mm512_add_pd(_mm512_mul_pd(vfd, vt), _mm512_mul_pd(_mm512_mul_pd(vfdd, vt_half), vt));
    __m512d db = use_u ? _mm512_add_pd(_mm512_sub_pd(_mm512_mul_pd(d, vinv_df), vu), vhalf)
                       : _mm512_add_pd(_mm512_mul_pd(d, vinv_df), vhalf);
    __m512d di = _mm512_roundscale_pd(db, _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
    __m512d dfm = _mm512_sub_pd(db, di);
    __mmask8 ge1 = _mm512_cmp_pd_mask(dfm, vone, _CMP_GE_OQ);
    di = _mm512_mask_add_pd(di, ge1, di, vone);
    dfm = _mm512_mask_mov_pd(dfm, ge1, _mm512_setzero_pd());
    __m512d tq = _mm512_roundscale_pd(_mm512_mul_pd(_mm512_sub_pd(vone, dfm), vscale),
                                      _MM_FROUND_TO_POS_INF | _MM_FROUND_NO_EXC);
    *vdi_out = _mm512_cvttpd_epi32(di);
    *vtq_out = _mm512_cvttpd_epi32(tq);
}

/* 8 classes: column index exactly as mc_col8_inb_avx2 (inb) / mc_col8_avx2 (clamped) */
VN_T512 static inline __attribute__((always_inline)) __m256i mc_col8_x512(__m512d vfd, __m512d vfdd, __m512d vt,
                                                                         __m512d vfd0_lk, __m512d vinv_dfd,
                                                                         __m512d vcmax, int inb) {
    const __m512d vhalf = _mm512_set1_pd(0.5);
    __m512d fds = _mm512_add_pd(vfd, _mm512_mul_pd(vfdd, vt));
    __m512d u = _mm512_add_pd(_mm512_mul_pd(_mm512_sub_pd(fds, vfd0_lk), vinv_dfd), vhalf);
    if (inb) return _mm512_cvttpd_epi32(u);
    __m512d c = _mm512_min_pd(_mm512_max_pd(_mm512_roundscale_pd(u, _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC),
                                            _mm512_setzero_pd()), vcmax);
    return _mm512_cvttpd_epi32(c);
}

#define VN_I512(lo, hi) _mm512_inserti64x4(_mm512_castsi256_si512(lo), (hi), 1)
#define VN_F512(lo, hi) _mm512_castpd_ps(_mm512_insertf64x4(_mm512_castpd256_pd512(_mm256_castps_pd(lo)), _mm256_castps_pd(hi), 1))

VN_T512 static inline __attribute__((always_inline)) __m512 vn_gather16_from_u64(const float *b,
                                                                                 const uint64_t u[8]) {
    __m128 x[4];
    for (int q = 0; q < 4; q++) {
        uint64_t p01 = u[2 * q], p23 = u[2 * q + 1];
        __m128 v = _mm_load_ss(b + (int32_t)p01);
        v = _mm_insert_ps(v, _mm_load_ss(b + (int32_t)(p01 >> 32)), 0x10);
        v = _mm_insert_ps(v, _mm_load_ss(b + (int32_t)p23), 0x20);
        v = _mm_insert_ps(v, _mm_load_ss(b + (int32_t)(p23 >> 32)), 0x30);
        x[q] = v;
    }
    __m512 r = _mm512_castps128_ps512(x[0]);
    r = _mm512_insertf32x4(r, x[1], 1);
    r = _mm512_insertf32x4(r, x[2], 2);
    return _mm512_insertf32x4(r, x[3], 3);
}

#define DEFINE_INCOH_CLSK_STRIP16(K) \
VN_T512 static __attribute__((noinline)) void incoh_list_cls##K##_strip_x16( \
    const float *const *seg_ptrs, const double *t_act, const double *t_half, const double *u_act, \
    const int32_t *pk_act, const uint8_t *seg_inb, const int32_t *b_const_ci, int32_t m0, int32_t m1, \
    int32_t n_col, int32_t stride, int64_t row_len, double inv_df, const double *fd0_act, double inv_dfd, \
    int all_u_zero, int const_col_run, int col_inb_run, \
    const double *restrict g_fd, const double *restrict g_fdd, \
    const int32_t *restrict g_fi, const int32_t *restrict g_fq, \
    float *restrict g_acc, int64_t n_grp, int first_strip) { \
    const __m512d vinv_df = _mm512_set1_pd(inv_df); \
    const __m512d vinv_dfd = _mm512_set1_pd(inv_dfd), vcmax = _mm512_set1_pd((double)(n_col - 1)); \
    const __m512i vstride = _mm512_set1_epi32(stride), vrow = _mm512_set1_epi32((int32_t)row_len); \
    const __m512i vone_i = _mm512_set1_epi32(1); \
    const __m512i vzero_i = _mm512_setzero_si512(); \
    const int multi_col = (n_col > 1 && !const_col_run); \
    const int64_t n2 = n_grp & ~(int64_t)1; \
    const int32_t pf_d = ((K) <= 2) ? 3 : 2; \
    union { \
        int32_t  i32[16][K][16]; \
        uint64_t u64[16][K][8]; \
    } off_u __attribute__((aligned(64))); \
    uint16_t ok_m[16][K]; \
    for (int32_t ms = m0; ms < m1; ms += 16) { \
        const int32_t me = (ms + 16 < m1) ? (ms + 16) : m1; \
        const int32_t cnt_m = me - ms; \
        const int is_first = (first_strip && ms == m0); \
        int all_inb = 1; \
        for (int32_t r = 0; r < cnt_m; r++) { \
            if (!seg_inb[ms + r]) { all_inb = 0; break; } \
        } \
        for (int64_t g = 0; g < n2; g += 2) { \
            const __m512d vfdA = _mm512_loadu_pd(g_fd + g * 8), vfdB = _mm512_loadu_pd(g_fd + g * 8 + 8); \
            const __m512d vfddA = _mm512_loadu_pd(g_fdd + g * 8), vfddB = _mm512_loadu_pd(g_fdd + g * 8 + 8); \
            const int32_t *fiA = g_fi + g * ((int64_t)(K) * 8), *fiB = fiA + (int64_t)(K) * 8; \
            const int32_t *fqA = g_fq + g * ((int64_t)(K) * 8), *fqB = fqA + (int64_t)(K) * 8; \
            float *accA = g_acc + g * ((int64_t)(K) * 8), *accB = accA + (int64_t)(K) * 8; \
            __m512i vfi[K], vfq[K]; \
            for (int k = 0; k < (K); k++) { \
                vfi[k] = VN_I512(_mm256_load_si256((const __m256i *)(fiA + k * 8)), \
                                 _mm256_load_si256((const __m256i *)(fiB + k * 8))); \
                vfq[k] = VN_I512(_mm256_load_si256((const __m256i *)(fqA + k * 8)), \
                                 _mm256_load_si256((const __m256i *)(fqB + k * 8))); \
            } \
            /* Phase 1: compute all cnt_m <= 16 segment offsets in pure AVX-512 (zero acc live -> 0 spills). */ \
            if (all_inb && !multi_col) { \
                for (int32_t r = 0; r < cnt_m; r++) { \
                    const int32_t m = ms + r; \
                    const __m512d vt = _mm512_set1_pd(t_act[m]), vth = _mm512_set1_pd(t_half[m]); \
                    const __m512d vu = _mm512_set1_pd(u_act[m]); \
                    __m256i diA, tqA, diB, tqB; \
                    mc_class8_base_thr_x512(vfdA, vfddA, vt, vth, vu, !all_u_zero, vinv_df, &diA, &tqA); \
                    mc_class8_base_thr_x512(vfdB, vfddB, vt, vth, vu, !all_u_zero, vinv_df, &diB, &tqB); \
                    const __m512i vbase = _mm512_add_epi32(VN_I512(diA, diB), _mm512_set1_epi32(pk_act[m])); \
                    const __m512i vthrm1 = _mm512_sub_epi32(VN_I512(tqA, tqB), vone_i); \
                    for (int k = 0; k < (K); k++) { \
                        __mmask16 cy = _mm512_cmpgt_epi32_mask(vfq[k], vthrm1); \
                        __m512i v = _mm512_add_epi32(vbase, vfi[k]); \
                        v = _mm512_mask_add_epi32(v, cy, v, vone_i); \
                        _mm512_store_si512((void *)off_u.i32[r][k], v); \
                    } \
                } \
            } else if (all_inb && multi_col) { \
                if (col_inb_run) { \
                    for (int32_t r = 0; r < cnt_m; r++) { \
                        const int32_t m = ms + r; \
                        const __m512d vt = _mm512_set1_pd(t_act[m]), vth = _mm512_set1_pd(t_half[m]); \
                        const __m512d vu = _mm512_set1_pd(u_act[m]); \
                        __m256i diA, tqA, diB, tqB; \
                        mc_class8_base_thr_x512(vfdA, vfddA, vt, vth, vu, !all_u_zero, vinv_df, &diA, &tqA); \
                        mc_class8_base_thr_x512(vfdB, vfddB, vt, vth, vu, !all_u_zero, vinv_df, &diB, &tqB); \
                        const __m512i vbase = _mm512_add_epi32(VN_I512(diA, diB), _mm512_set1_epi32(pk_act[m])); \
                        const __m512i vthrm1 = _mm512_sub_epi32(VN_I512(tqA, tqB), vone_i); \
                        __m512i vci = VN_I512(mc_col8_x512(vfdA, vfddA, vt, _mm512_set1_pd(fd0_act[m]), vinv_dfd, vcmax, 1), \
                                              mc_col8_x512(vfdB, vfddB, vt, _mm512_set1_pd(fd0_act[m]), vinv_dfd, vcmax, 1)); \
                        const __m512i vbo = _mm512_add_epi32(_mm512_mullo_epi32(vci, vstride), vbase); \
                        for (int k = 0; k < (K); k++) { \
                            __mmask16 cy = _mm512_cmpgt_epi32_mask(vfq[k], vthrm1); \
                            __m512i v = _mm512_add_epi32(vbo, vfi[k]); \
                            v = _mm512_mask_add_epi32(v, cy, v, vone_i); \
                            _mm512_store_si512((void *)off_u.i32[r][k], v); \
                        } \
                    } \
                } else { \
                    for (int32_t r = 0; r < cnt_m; r++) { \
                        const int32_t m = ms + r; \
                        const __m512d vt = _mm512_set1_pd(t_act[m]), vth = _mm512_set1_pd(t_half[m]); \
                        const __m512d vu = _mm512_set1_pd(u_act[m]); \
                        __m256i diA, tqA, diB, tqB; \
                        mc_class8_base_thr_x512(vfdA, vfddA, vt, vth, vu, !all_u_zero, vinv_df, &diA, &tqA); \
                        mc_class8_base_thr_x512(vfdB, vfddB, vt, vth, vu, !all_u_zero, vinv_df, &diB, &tqB); \
                        const __m512i vbase = _mm512_add_epi32(VN_I512(diA, diB), _mm512_set1_epi32(pk_act[m])); \
                        const __m512i vthrm1 = _mm512_sub_epi32(VN_I512(tqA, tqB), vone_i); \
                        const int inb = (b_const_ci[m] == -2); \
                        __m512i vci = VN_I512(mc_col8_x512(vfdA, vfddA, vt, _mm512_set1_pd(fd0_act[m]), vinv_dfd, vcmax, inb), \
                                              mc_col8_x512(vfdB, vfddB, vt, _mm512_set1_pd(fd0_act[m]), vinv_dfd, vcmax, inb)); \
                        const __m512i vbo = _mm512_add_epi32(_mm512_mullo_epi32(vci, vstride), vbase); \
                        for (int k = 0; k < (K); k++) { \
                            __mmask16 cy = _mm512_cmpgt_epi32_mask(vfq[k], vthrm1); \
                            __m512i v = _mm512_add_epi32(vbo, vfi[k]); \
                            v = _mm512_mask_add_epi32(v, cy, v, vone_i); \
                            _mm512_store_si512((void *)off_u.i32[r][k], v); \
                        } \
                    } \
                } \
            } else { \
                for (int32_t r = 0; r < cnt_m; r++) { \
                    const int32_t m = ms + r; \
                    const __m512d vt = _mm512_set1_pd(t_act[m]), vth = _mm512_set1_pd(t_half[m]); \
                    const __m512d vu = _mm512_set1_pd(u_act[m]); \
                    __m256i diA, tqA, diB, tqB; \
                    mc_class8_base_thr_x512(vfdA, vfddA, vt, vth, vu, !all_u_zero, vinv_df, &diA, &tqA); \
                    mc_class8_base_thr_x512(vfdB, vfddB, vt, vth, vu, !all_u_zero, vinv_df, &diB, &tqB); \
                    const __m512i vbase = _mm512_add_epi32(VN_I512(diA, diB), _mm512_set1_epi32(pk_act[m])); \
                    const __m512i vthrm1 = _mm512_sub_epi32(VN_I512(tqA, tqB), vone_i); \
                    __m512i vcoff = vzero_i; \
                    if (multi_col) { \
                        const int inb = (b_const_ci[m] == -2); \
                        __m512i vci = VN_I512(mc_col8_x512(vfdA, vfddA, vt, _mm512_set1_pd(fd0_act[m]), vinv_dfd, vcmax, inb), \
                                              mc_col8_x512(vfdB, vfddB, vt, _mm512_set1_pd(fd0_act[m]), vinv_dfd, vcmax, inb)); \
                        vcoff = _mm512_mullo_epi32(vci, vstride); \
                    } \
                    if (seg_inb[m]) { \
                        const __m512i vbo = multi_col ? _mm512_add_epi32(vcoff, vbase) : vbase; \
                        for (int k = 0; k < (K); k++) { \
                            __mmask16 cy = _mm512_cmpgt_epi32_mask(vfq[k], vthrm1); \
                            __m512i v = _mm512_add_epi32(vbo, vfi[k]); \
                            v = _mm512_mask_add_epi32(v, cy, v, vone_i); \
                            _mm512_store_si512((void *)off_u.i32[r][k], v); \
                            ok_m[r][k] = 0xFFFFu; \
                        } \
                    } else { \
                        for (int k = 0; k < (K); k++) { \
                            __mmask16 cy = _mm512_cmpgt_epi32_mask(vfq[k], vthrm1); \
                            __m512i vb = _mm512_add_epi32(vbase, vfi[k]); \
                            vb = _mm512_mask_add_epi32(vb, cy, vb, vone_i); \
                            __mmask16 ok = _mm512_cmpge_epi32_mask(vb, vzero_i) & \
                                           _mm512_cmplt_epi32_mask(vb, vrow); \
                            __m512i voff = _mm512_maskz_mov_epi32(ok, multi_col ? _mm512_add_epi32(vcoff, vb) : vb); \
                            _mm512_store_si512((void *)off_u.i32[r][k], voff); \
                            ok_m[r][k] = (uint16_t)ok; \
                        } \
                    } \
                } \
            } \
            /* Phase 2: 64-bit paired index loads + pre-loop & pf_d-ahead prefetch + scalar gather (0 STLF stalls). */ \
            const int32_t pf0 = (pf_d < cnt_m) ? pf_d : cnt_m; \
            for (int32_t r = 0; r < pf0; r++) { \
                const float *sp_pf = seg_ptrs[ms + r]; \
                const uint64_t *pfu = off_u.u64[r][0]; \
                for (int q = 0; q < 8; q++) { \
                    uint64_t p = pfu[q]; \
                    _mm_prefetch((const char *)(sp_pf + (int32_t)p), _MM_HINT_T0); \
                    _mm_prefetch((const char *)(sp_pf + (int32_t)(p >> 32)), _MM_HINT_T0); \
                } \
            } \
            __m512 acc[K]; \
            for (int k = 0; k < (K); k++) { \
                acc[k] = is_first ? _mm512_setzero_ps() \
                                  : VN_F512(_mm256_load_ps(accA + k * 8), _mm256_load_ps(accB + k * 8)); \
            } \
            if (all_inb) { \
                for (int32_t r = 0; r < cnt_m; r++) { \
                    if (r + pf_d < cnt_m) { \
                        const float *sp_pf = seg_ptrs[ms + r + pf_d]; \
                        const uint64_t *pfu = off_u.u64[r + pf_d][0]; \
                        for (int q = 0; q < 8; q++) { \
                            uint64_t p = pfu[q]; \
                            _mm_prefetch((const char *)(sp_pf + (int32_t)p), _MM_HINT_T0); \
                            _mm_prefetch((const char *)(sp_pf + (int32_t)(p >> 32)), _MM_HINT_T0); \
                        } \
                    } \
                    const float *sp_m = seg_ptrs[ms + r]; \
                    for (int k = 0; k < (K); k++) { \
                        acc[k] = _mm512_add_ps(acc[k], vn_gather16_from_u64(sp_m, off_u.u64[r][k])); \
                    } \
                } \
            } else { \
                for (int32_t r = 0; r < cnt_m; r++) { \
                    if (r + pf_d < cnt_m) { \
                        const float *sp_pf = seg_ptrs[ms + r + pf_d]; \
                        const uint64_t *pfu = off_u.u64[r + pf_d][0]; \
                        for (int q = 0; q < 8; q++) { \
                            uint64_t p = pfu[q]; \
                            _mm_prefetch((const char *)(sp_pf + (int32_t)p), _MM_HINT_T0); \
                            _mm_prefetch((const char *)(sp_pf + (int32_t)(p >> 32)), _MM_HINT_T0); \
                        } \
                    } \
                    const float *sp_m = seg_ptrs[ms + r]; \
                    for (int k = 0; k < (K); k++) { \
                        __m512 gval = vn_gather16_from_u64(sp_m, off_u.u64[r][k]); \
                        acc[k] = _mm512_add_ps(acc[k], _mm512_maskz_mov_ps((__mmask16)ok_m[r][k], gval)); \
                    } \
                } \
            } \
            for (int k = 0; k < (K); k++) { \
                _mm256_store_ps(accA + k * 8, _mm512_castps512_ps256(acc[k])); \
                _mm256_store_ps(accB + k * 8, _mm256_castpd_ps(_mm512_extractf64x4_pd(_mm512_castps_pd(acc[k]), 1))); \
            } \
        } \
    } \
    if (n2 < n_grp) \
        incoh_list_cls##K##_strip_ldg(seg_ptrs, t_act, t_half, u_act, pk_act, seg_inb, b_const_ci, m0, m1, n_col, \
                                      stride, row_len, inv_df, fd0_act, inv_dfd, all_u_zero, const_col_run, \
                                      col_inb_run, g_fd + n2 * 8, g_fdd + n2 * 8, g_fi + n2 * ((int64_t)(K) * 8), \
                                      g_fq + n2 * ((int64_t)(K) * 8), g_acc + n2 * ((int64_t)(K) * 8), n_grp - n2, \
                                      first_strip); \
}
DEFINE_INCOH_CLSK_STRIP16(4)
DEFINE_INCOH_CLSK_STRIP16(3)
DEFINE_INCOH_CLSK_STRIP16(2)
DEFINE_INCOH_CLSK_STRIP16(1)
#undef DEFINE_INCOH_CLSK_STRIP16
#endif
#undef DEFINE_INCOH_CLSK_STRIP

/* Direct multi-class AVX2 segment-strip kernel for fd-bucketed lattice child batches:
 * consumes precomputed (fi_b, fq_b) (avoiding redundant f/df splitting per strip), hoists
 * constant-column segments (zero mc_col8_avx2 / mullo_epi32, 1 column per segment in L1d/L2),
 * overlaps m+=2 vgatherdps with zero register spills, and preserves exact left-to-right segment
 * summation order and exact split/carry bin arithmetic (100% bit-identical to class-batched & GPU). */
static __attribute__((noinline)) void incoh_list_multiclass_strip_avx2(
    const float *const *seg_ptrs, const double *t_act, const double *t_half, const double *u_act,
    const int32_t *pk_act, const uint8_t *seg_inb, int32_t m0, int32_t m1, int32_t n_col, int32_t stride,
    int64_t row_len, double inv_df, const double *fd0_act, double inv_dfd, int all_u_zero, int const_col_run,
    const int32_t *fi_arr, const int32_t *fq_arr, const double *fd_arr, const double *fdd_arr,
    int64_t i_lo, int64_t i_hi, float *stat, int first_strip) {
    const __m256d vinv_df = _mm256_set1_pd(inv_df);
    const __m256d vinv_dfd = _mm256_set1_pd(inv_dfd);
    const __m256d vzero_d = _mm256_setzero_pd();
    const __m256d vcmax_d = _mm256_set1_pd((double)(n_col - 1));
    const __m256i vstride = _mm256_set1_epi32(stride);
    const __m256i vzero_i = _mm256_setzero_si256();
    const __m256i vrow_i = _mm256_set1_epi32((int32_t)row_len);
    const int multi_col = (n_col > 1 && !const_col_run);

    int all_inb = 1;
    for (int32_t m = m0; m < m1; m++) {
        if (!seg_inb[m]) { all_inb = 0; break; }
    }

    const __m256d vinv_sc = _mm256_set1_pd(1.0 / VN_FRAC_SCALE);
    int64_t i = i_lo;
    if (all_inb && !multi_col && all_u_zero) {
        for (; i + 8 <= i_hi; i += 8) {
            const __m256i vfi = _mm256_loadu_si256((const __m256i *)(fi_arr + i));
            const __m256d vffq0 = _mm256_mul_pd(_mm256_cvtepi32_pd(_mm_loadu_si128((const __m128i *)(fq_arr + i))), vinv_sc);
            const __m256d vffq1 = _mm256_mul_pd(_mm256_cvtepi32_pd(_mm_loadu_si128((const __m128i *)(fq_arr + i + 4))), vinv_sc);
            const __m256d vfd0 = _mm256_loadu_pd(fd_arr + i);
            const __m256d vfd1 = _mm256_loadu_pd(fd_arr + i + 4);
            const __m256d vfdd0 = _mm256_loadu_pd(fdd_arr + i);
            const __m256d vfdd1 = _mm256_loadu_pd(fdd_arr + i + 4);
            __m256 acc = first_strip ? _mm256_setzero_ps() : _mm256_loadu_ps(stat + i);
            int32_t m = m0;
            for (; m + 2 <= m1; m += 2) {
                __m256i vb_a = mc_bin8_split_avx2(vfi, vffq0, vffq1, vfd0, vfd1, vfdd0, vfdd1,
                                                  _mm256_set1_pd(t_act[m]), _mm256_set1_pd(t_half[m]),
                                                  vzero_d, 0, vinv_df, _mm256_set1_epi32(pk_act[m]));
                __m256i vb_b = mc_bin8_split_avx2(vfi, vffq0, vffq1, vfd0, vfd1, vfdd0, vfdd1,
                                                  _mm256_set1_pd(t_act[m + 1]), _mm256_set1_pd(t_half[m + 1]),
                                                  vzero_d, 0, vinv_df, _mm256_set1_epi32(pk_act[m + 1]));
                __m256 va = _mm256_i32gather_ps(seg_ptrs[m], vb_a, 4);
                __m256 vb_v = _mm256_i32gather_ps(seg_ptrs[m + 1], vb_b, 4);
                acc = _mm256_add_ps(_mm256_add_ps(acc, va), vb_v);
            }
            for (; m < m1; m++) {
                __m256i vb = mc_bin8_split_avx2(vfi, vffq0, vffq1, vfd0, vfd1, vfdd0, vfdd1,
                                                _mm256_set1_pd(t_act[m]), _mm256_set1_pd(t_half[m]),
                                                vzero_d, 0, vinv_df, _mm256_set1_epi32(pk_act[m]));
                acc = _mm256_add_ps(acc, _mm256_i32gather_ps(seg_ptrs[m], vb, 4));
            }
            _mm256_storeu_ps(stat + i, acc);
        }
    } else if (all_inb && multi_col && all_u_zero) {
        for (; i + 8 <= i_hi; i += 8) {
            const __m256i vfi = _mm256_loadu_si256((const __m256i *)(fi_arr + i));
            const __m256d vffq0 = _mm256_mul_pd(_mm256_cvtepi32_pd(_mm_loadu_si128((const __m128i *)(fq_arr + i))), vinv_sc);
            const __m256d vffq1 = _mm256_mul_pd(_mm256_cvtepi32_pd(_mm_loadu_si128((const __m128i *)(fq_arr + i + 4))), vinv_sc);
            const __m256d vfd0 = _mm256_loadu_pd(fd_arr + i);
            const __m256d vfd1 = _mm256_loadu_pd(fd_arr + i + 4);
            const __m256d vfdd0 = _mm256_loadu_pd(fdd_arr + i);
            const __m256d vfdd1 = _mm256_loadu_pd(fdd_arr + i + 4);
            __m256 acc = first_strip ? _mm256_setzero_ps() : _mm256_loadu_ps(stat + i);
            int32_t m = m0;
            for (; m + 2 <= m1; m += 2) {
                const __m256d vt_a = _mm256_set1_pd(t_act[m]);
                __m256i vb_a = mc_bin8_split_avx2(vfi, vffq0, vffq1, vfd0, vfd1, vfdd0, vfdd1,
                                                  vt_a, _mm256_set1_pd(t_half[m]),
                                                  vzero_d, 0, vinv_df, _mm256_set1_epi32(pk_act[m]));
                __m256i vci_a = mc_col8_avx2(vfd0, vfd1, vfdd0, vfdd1, vt_a, _mm256_set1_pd(fd0_act[m]), vinv_dfd, vcmax_d);
                __m256i voff_a = _mm256_add_epi32(_mm256_mullo_epi32(vci_a, vstride), vb_a);

                const __m256d vt_b = _mm256_set1_pd(t_act[m + 1]);
                __m256i vb_b = mc_bin8_split_avx2(vfi, vffq0, vffq1, vfd0, vfd1, vfdd0, vfdd1,
                                                  vt_b, _mm256_set1_pd(t_half[m + 1]),
                                                  vzero_d, 0, vinv_df, _mm256_set1_epi32(pk_act[m + 1]));
                __m256i vci_b = mc_col8_avx2(vfd0, vfd1, vfdd0, vfdd1, vt_b, _mm256_set1_pd(fd0_act[m + 1]), vinv_dfd, vcmax_d);
                __m256i voff_b = _mm256_add_epi32(_mm256_mullo_epi32(vci_b, vstride), vb_b);

                __m256 va = _mm256_i32gather_ps(seg_ptrs[m], voff_a, 4);
                __m256 vb_v = _mm256_i32gather_ps(seg_ptrs[m + 1], voff_b, 4);
                acc = _mm256_add_ps(_mm256_add_ps(acc, va), vb_v);
            }
            for (; m < m1; m++) {
                const __m256d vt = _mm256_set1_pd(t_act[m]);
                __m256i vb = mc_bin8_split_avx2(vfi, vffq0, vffq1, vfd0, vfd1, vfdd0, vfdd1,
                                                vt, _mm256_set1_pd(t_half[m]),
                                                vzero_d, 0, vinv_df, _mm256_set1_epi32(pk_act[m]));
                __m256i vci = mc_col8_avx2(vfd0, vfd1, vfdd0, vfdd1, vt, _mm256_set1_pd(fd0_act[m]), vinv_dfd, vcmax_d);
                __m256i voff = _mm256_add_epi32(_mm256_mullo_epi32(vci, vstride), vb);
                acc = _mm256_add_ps(acc, _mm256_i32gather_ps(seg_ptrs[m], voff, 4));
            }
            _mm256_storeu_ps(stat + i, acc);
        }
    } else {
        for (; i + 8 <= i_hi; i += 8) {
            const __m256i vfi = _mm256_loadu_si256((const __m256i *)(fi_arr + i));
            const __m256d vffq0 = _mm256_mul_pd(_mm256_cvtepi32_pd(_mm_loadu_si128((const __m128i *)(fq_arr + i))), vinv_sc);
            const __m256d vffq1 = _mm256_mul_pd(_mm256_cvtepi32_pd(_mm_loadu_si128((const __m128i *)(fq_arr + i + 4))), vinv_sc);
            const __m256d vfd0 = _mm256_loadu_pd(fd_arr + i);
            const __m256d vfd1 = _mm256_loadu_pd(fd_arr + i + 4);
            const __m256d vfdd0 = _mm256_loadu_pd(fdd_arr + i);
            const __m256d vfdd1 = _mm256_loadu_pd(fdd_arr + i + 4);
            __m256 acc = first_strip ? _mm256_setzero_ps() : _mm256_loadu_ps(stat + i);
            for (int32_t m = m0; m < m1; m++) {
                const __m256d vt = _mm256_set1_pd(t_act[m]);
                const __m256d vu = _mm256_set1_pd(u_act[m]);
                const __m256i vpk = _mm256_set1_epi32(pk_act[m]);
                __m256i vb = mc_bin8_split_avx2(vfi, vffq0, vffq1, vfd0, vfd1, vfdd0, vfdd1, vt, _mm256_set1_pd(t_half[m]),
                                                vu, 1, vinv_df, vpk);
                __m256i vci = multi_col ? mc_col8_avx2(vfd0, vfd1, vfdd0, vfdd1, vt, _mm256_set1_pd(fd0_act[m]), vinv_dfd, vcmax_d) : vzero_i;
                if (seg_inb[m]) {
                    __m256i voff = multi_col ? _mm256_add_epi32(_mm256_mullo_epi32(vci, vstride), vb) : vb;
                    acc = _mm256_add_ps(acc, _mm256_i32gather_ps(seg_ptrs[m], voff, 4));
                } else {
                    __m256i mask = _mm256_andnot_si256(_mm256_cmpgt_epi32(vzero_i, vb), _mm256_cmpgt_epi32(vrow_i, vb));
                    __m256i voff = _mm256_and_si256(multi_col ? _mm256_add_epi32(_mm256_mullo_epi32(vci, vstride), vb) : vb, mask);
                    __m256 val = _mm256_mask_i32gather_ps(_mm256_setzero_ps(), seg_ptrs[m], voff, _mm256_castsi256_ps(mask), 4);
                    acc = _mm256_add_ps(acc, val);
                }
            }
            _mm256_storeu_ps(stat + i, acc);
        }
    }
    for (; i < i_hi; i++) {
        int64_t fi = (int64_t)fi_arr[i];
        int32_t fq = fq_arr[i];
        double fd = fd_arr[i], fdd = fdd_arr[i];
        float sum = first_strip ? 0.0f : stat[i];
        for (int32_t m = m0; m < m1; m++) {
            double t = t_act[m];
            int32_t ci = 0;
            if (multi_col) {
                ci = (int32_t)floor((fd + fdd * t - fd0_act[m]) * inv_dfd + 0.5);
                if (ci < 0) ci = 0;
                if (ci >= n_col) ci = n_col - 1;
            }
            double db = (fd * t + 0.5 * fdd * t * t) * inv_df - u_act[m] + 0.5;
            double di = floor(db);
            double df_m = db - di;
            if (df_m < 0.0) df_m = 0.0;
            if (df_m >= 1.0) { di += 1.0; df_m = 0.0; }
            int32_t tq = (int32_t)ceil((1.0 - df_m) * VN_FRAC_SCALE);
            if (tq < 1) tq = 1;
            if (tq > VN_FRAC_MAX) tq = VN_FRAC_MAX;
            int64_t idx = fi + (int64_t)di + (int64_t)pk_act[m] + (fq > (tq - 1) ? 1 : 0);
            if (idx >= 0 && idx < row_len) sum += seg_ptrs[m][(size_t)ci * (size_t)stride + (size_t)idx];
        }
        stat[i] = sum;
    }
}

/* Precompute split (fi, fq) = nonint_split_f(f * inv_df) for n templates into int32 arrays. */
static inline void mc_split_f_chunk_avx2(const double *f_arr, int64_t n, double inv_df,
                                         int32_t *fi_out, int32_t *fq_out) {
    const __m256d vinv_df = _mm256_set1_pd(inv_df);
    int64_t k = 0;
    for (; k + 8 <= n; k += 8) {
        __m256i vfi, vfq;
        mc_split_f8_avx2(_mm256_loadu_pd(f_arr + k), _mm256_loadu_pd(f_arr + k + 4), vinv_df, &vfi, &vfq);
        _mm256_storeu_si256((__m256i *)(fi_out + k), vfi);
        _mm256_storeu_si256((__m256i *)(fq_out + k), vfq);
    }
    for (; k < n; k++) {
        int64_t fi;
        int32_t fq;
        nonint_split_f(f_arr[k] * inv_df, &fi, &fq);
        fi_out[k] = (int32_t)fi;
        fq_out[k] = fq;
    }
}

#if VN_ID_AVX512
/* Exact AVX-512 8-wide twin of mc_split_f8_avx2 (NO FMA, bit-identical). */
VN_T512 static inline void mc_split_f8_x512(__m512d vf, __m512d vinv_df, __m256i *vfi_out, __m256i *vfq_out) {
    const __m512d vzero = _mm512_setzero_pd();
    const __m512d vone  = _mm512_set1_pd(1.0);
    const __m512d vsc   = _mm512_set1_pd(VN_FRAC_SCALE);
    const __m256i vqzero = _mm256_setzero_si256();
    const __m256i vqmax  = _mm256_set1_epi32(VN_FRAC_MAX - 1);
    __m512d fb = _mm512_mul_pd(vf, vinv_df);
    __m512d fi = _mm512_roundscale_pd(fb, _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
    __m512d ff = _mm512_max_pd(_mm512_sub_pd(fb, fi), vzero);
    __mmask8 ge = _mm512_cmp_pd_mask(ff, vone, _CMP_GE_OQ);
    fi = _mm512_mask_add_pd(fi, ge, fi, vone);
    ff = _mm512_mask_mov_pd(ff, ge, vzero);
    __m256i q = _mm512_cvttpd_epi32(_mm512_roundscale_pd(_mm512_mul_pd(ff, vsc),
                                                         _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC));
    q = _mm256_min_epi32(_mm256_max_epi32(q, vqzero), vqmax);
    *vfi_out = _mm512_cvttpd_epi32(fi);
    *vfq_out = q;
}

VN_T512 static __attribute__((noinline)) void mc_split_f_chunk_x512(const double *f_arr, int64_t n, double inv_df,
                                                                    int32_t *fi_out, int32_t *fq_out) {
    const __m512d vinv_df = _mm512_set1_pd(inv_df);
    int64_t k = 0;
    for (; k + 8 <= n; k += 8) {
        __m256i vfi, vfq;
        mc_split_f8_x512(_mm512_loadu_pd(f_arr + k), vinv_df, &vfi, &vfq);
        _mm256_storeu_si256((__m256i *)(fi_out + k), vfi);
        _mm256_storeu_si256((__m256i *)(fq_out + k), vfq);
    }
    for (; k < n; k++) {
        int64_t fi;
        int32_t fq;
        nonint_split_f(f_arr[k] * inv_df, &fi, &fq);
        fi_out[k] = (int32_t)fi;
        fq_out[k] = fq;
    }
}
#endif

static inline int32_t mc_col_clamp_1d(double u, int32_t n_col) {
    int32_t c = (int32_t)floor(u);
    if (c < 0) c = 0;
    if (c >= n_col) c = n_col - 1;
    return c;
}
#endif

/* ============================================================================================
 * Exact single-column (sp->n_col == 1) child_batch fast path.
 *   - Eliminates O(n log n) qsort, per-batch malloc/page-faults, and per-class ceil@plt loops.
 *   - Uses O(n) open-addressed hash grouping by canonical (fd, fdd), then dispatches to:
 *       Path A (mean class len >= 8): AVX2 vectorized segment offsets + run-packed 8/4-wide
 *         contiguous loads (zero gathers for contiguous fftgrid windows) or dense bin_sum.
 *       Path B (mean class len < 8): fd-bucketed L1D/L2-tiled run-fused multi-class AVX2 strip
 *         kernel (r4 2..4-wide contiguous loads + r1 8-wide gather) with exact split/carry
 *         bin arithmetic (ffq >= 1.0 - df_m, non-FMA, bit-identical to main & GPU).
 * ============================================================================================ */

typedef struct {
    uint64_t fd_bits;
    uint64_t fdd_bits;
    int32_t  cid;
    int32_t  pad;
} fg_ht_slot;

static inline uint64_t fg_canon_bits(double v) {
    uint64_t b = 0;
    memcpy(&b, &v, sizeof b);
    return ((b << 1) == 0ULL) ? 0ULL : b;
}

static inline uint64_t fg_hash_bits(uint64_t h1, uint64_t h2) {
    uint64_t h = h1 ^ (h2 * 0x9e3779b97f4a7c15ULL);
    h ^= h >> 33;
    h *= 0xff51afd7ed558ccdULL;
    h ^= h >> 33;
    h *= 0xc4ceb9fe1a85ec53ULL;
    h ^= h >> 33;
    return h;
}

static inline void fg_seg_split_scalar(double fd, double hfdd, double t, double inv_df, double u_s,
                                       int64_t *di_out, int32_t *tm1_out) {
    double db = (fd * t + (hfdd * t) * t) * inv_df - u_s + 0.5;
    double di = floor(db);
    double df_m = db - di;
    if (df_m < 0.0) df_m = 0.0;
    if (df_m >= 1.0) {
        di += 1.0;
        df_m = 0.0;
    }
    int32_t tq = (int32_t)ceil((1.0 - df_m) * VN_FRAC_SCALE);
    if (tq < 1) tq = 1;
    if (tq > VN_FRAC_MAX) tq = VN_FRAC_MAX;
    *di_out = (int64_t)di;
    *tm1_out = tq - 1;
}

static void fg_isort_class(int32_t *foff, int32_t *fq, int32_t *idx, int32_t n) {
    if (fq) {
        for (int32_t i = 1; i < n; i++) {
            int32_t fo = foff[i], q = fq[i], ix = idx[i];
            int32_t j = i - 1;
            while (j >= 0 && foff[j] > fo) {
                foff[j + 1] = foff[j];
                fq[j + 1] = fq[j];
                idx[j + 1] = idx[j];
                j--;
            }
            foff[j + 1] = fo;
            fq[j + 1] = q;
            idx[j + 1] = ix;
        }
    } else {
        for (int32_t i = 1; i < n; i++) {
            int32_t fo = foff[i], ix = idx[i];
            int32_t j = i - 1;
            while (j >= 0 && foff[j] > fo) {
                foff[j + 1] = foff[j];
                idx[j + 1] = idx[j];
                j--;
            }
            foff[j + 1] = fo;
            idx[j + 1] = ix;
        }
    }
}

typedef struct {
    int32_t fo;
    int32_t fq;
    int32_t idx;
} fg_cls_sort_item;

static int fg_cmp_foff(const void *pa, const void *pb) {
    const fg_cls_sort_item *a = (const fg_cls_sort_item *)pa;
    const fg_cls_sort_item *b = (const fg_cls_sort_item *)pb;
    if (a->fo < b->fo) return -1;
    if (a->fo > b->fo) return 1;
    return (a->idx < b->idx) ? -1 : (a->idx > b->idx ? 1 : 0);
}

static void fg_sort_class_by_foff(int32_t *foff, int32_t *fq, int32_t *idx, int32_t n) {
    if (n <= 32) {
        fg_isort_class(foff, fq, idx, n);
        return;
    }
    fg_cls_sort_item *tmp = (fg_cls_sort_item *)malloc((size_t)n * sizeof *tmp);
    if (!tmp) {
        fg_isort_class(foff, fq, idx, n);
        return;
    }
    for (int32_t i = 0; i < n; i++) {
        tmp[i].fo = foff[i];
        tmp[i].fq = fq ? fq[i] : 0;
        tmp[i].idx = idx[i];
    }
    qsort(tmp, (size_t)n, sizeof *tmp, fg_cmp_foff);
    if (fq) {
        for (int32_t i = 0; i < n; i++) {
            foff[i] = tmp[i].fo;
            fq[i] = tmp[i].fq;
            idx[i] = tmp[i].idx;
        }
    } else {
        for (int32_t i = 0; i < n; i++) {
            foff[i] = tmp[i].fo;
            idx[i] = tmp[i].idx;
        }
    }
    free(tmp);
}

#if VN_COMB_AVX2
/* Exact AVX2 4-wide split/carry index helper (non-FMA, zero register spills, no vinserti128).
 * Computes rel_idx[k] = fi[k] + di[k] + (ffq[k] >= 1.0 - df_m[k]) for k = 0..3.
 * Note: for any finite double db, df = db - floor(db) is in [0, 1]. When df == 1.0 (rare negative
 * sub-ulp wrap), 1.0 - df == 0.0 <= ffq ALWAYS, so (ffq >= 1.0 - df) automatically adds the exact
 * +1 carry without a separate ge1 branch!
 * When fdd_mode == 1, vhfdd_or_tt = _mm256_set1_pd((hfdd_c * t) * t) is hoisted per segment! */
static inline __m128i fg_mc_idx4_avx2(__m128i vfi, __m256d vffq, __m256d vfd, __m256d vhfdd_or_tt,
                                      __m256d vt, __m256d vinv_df, __m256d vu, int fdd_mode) {
    const __m256d vone  = _mm256_set1_pd(1.0);
    const __m256d vhalf = _mm256_set1_pd(0.5);
    __m256d s = _mm256_mul_pd(vfd, vt);
    if (fdd_mode == 1) {
        s = _mm256_add_pd(s, vhfdd_or_tt);
    } else if (fdd_mode == 2) {
        s = _mm256_add_pd(s, _mm256_mul_pd(_mm256_mul_pd(vhfdd_or_tt, vt), vt));
    }
    __m256d db = _mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(s, vinv_df), vu), vhalf);
    __m256d di = _mm256_floor_pd(db);
    __m256d df = _mm256_sub_pd(db, di);
    __m256d cy = _mm256_cmp_pd(vffq, _mm256_sub_pd(vone, df), _CMP_GE_OQ);
    di = _mm256_add_pd(di, _mm256_and_pd(cy, vone));
    return _mm_add_epi32(vfi, _mm256_cvttpd_epi32(di));
}

/* Exact AVX2 8-wide split/carry index helper (non-FMA; uses unified carry identity). */
static inline __m256i fg_mc_idx8_avx2(__m256i vfi, __m256d vffq0, __m256d vffq1,
                                      __m256d vfd0, __m256d vfd1, __m256d vhfdd0, __m256d vhfdd1,
                                      __m256d vt, __m256d vinv_df, __m256d vu, int fdd_mode) {
    const __m256d vone  = _mm256_set1_pd(1.0);
    const __m256d vhalf = _mm256_set1_pd(0.5);
    __m256d s0 = _mm256_mul_pd(vfd0, vt);
    __m256d s1 = _mm256_mul_pd(vfd1, vt);
    if (fdd_mode == 1) {
        s0 = _mm256_add_pd(s0, vhfdd0);
        s1 = _mm256_add_pd(s1, vhfdd0);
    } else if (fdd_mode == 2) {
        s0 = _mm256_add_pd(s0, _mm256_mul_pd(_mm256_mul_pd(vhfdd0, vt), vt));
        s1 = _mm256_add_pd(s1, _mm256_mul_pd(_mm256_mul_pd(vhfdd1, vt), vt));
    }
    __m256d db0 = _mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(s0, vinv_df), vu), vhalf);
    __m256d db1 = _mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(s1, vinv_df), vu), vhalf);
    __m256d di0 = _mm256_floor_pd(db0);
    __m256d di1 = _mm256_floor_pd(db1);
    __m256d df0 = _mm256_sub_pd(db0, di0);
    __m256d df1 = _mm256_sub_pd(db1, di1);
    __m256d cy0 = _mm256_cmp_pd(vffq0, _mm256_sub_pd(vone, df0), _CMP_GE_OQ);
    __m256d cy1 = _mm256_cmp_pd(vffq1, _mm256_sub_pd(vone, df1), _CMP_GE_OQ);
    di0 = _mm256_add_pd(di0, _mm256_and_pd(cy0, vone));
    di1 = _mm256_add_pd(di1, _mm256_and_pd(cy1, vone));
    __m128i di0_i = _mm256_cvttpd_epi32(di0);
    __m128i di1_i = _mm256_cvttpd_epi32(di1);
    __m256i vdi = _mm256_insertf128_si256(_mm256_castsi128_si256(di0_i), di1_i, 1);
    return _mm256_add_epi32(vfi, vdi);
}

/* Vectorized per-class segment base offset computation for constant ffq0 (m += 4 AVX2, zero ceil@plt). */
static inline void fg_cls_segoff_qeq_avx2(double fd, double hfdd, double inv_df, double ffq0,
                                          int64_t fmin_plus_fo0, int32_t M_act,
                                          const double *t_act, const double *u_act, const int64_t *pk_act,
                                          int64_t *seg_off) {
    const __m256d vfd = _mm256_set1_pd(fd);
    const __m256d vhfdd = _mm256_set1_pd(hfdd);
    const __m256d vinv = _mm256_set1_pd(inv_df);
    const __m256d vffq = _mm256_set1_pd(ffq0);
    const __m256d vone = _mm256_set1_pd(1.0);
    const __m256d vhalf = _mm256_set1_pd(0.5);
    const int fdd_zero = (hfdd == 0.0);
    int32_t m = 0;
    for (; m + 4 <= M_act; m += 4) {
        __m256d vt = _mm256_loadu_pd(t_act + m);
        __m256d vu = _mm256_loadu_pd(u_act + m);
        __m256d s = _mm256_mul_pd(vfd, vt);
        if (!fdd_zero) s = _mm256_add_pd(s, _mm256_mul_pd(_mm256_mul_pd(vhfdd, vt), vt));
        __m256d db = _mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(s, vinv), vu), vhalf);
        __m256d di = _mm256_floor_pd(db);
        __m256d df = _mm256_sub_pd(db, di);
        __m256d cy = _mm256_cmp_pd(vffq, _mm256_sub_pd(vone, df), _CMP_GE_OQ);
        di = _mm256_add_pd(di, _mm256_and_pd(cy, vone));
        double d_out[4];
        _mm256_storeu_pd(d_out, di);
        seg_off[m + 0] = (int64_t)d_out[0] + pk_act[m + 0] + fmin_plus_fo0;
        seg_off[m + 1] = (int64_t)d_out[1] + pk_act[m + 1] + fmin_plus_fo0;
        seg_off[m + 2] = (int64_t)d_out[2] + pk_act[m + 2] + fmin_plus_fo0;
        seg_off[m + 3] = (int64_t)d_out[3] + pk_act[m + 3] + fmin_plus_fo0;
    }
    for (; m < M_act; m++) {
        int64_t di_s = 0;
        int32_t tm_s = 0;
        fg_seg_split_scalar(fd, hfdd, t_act[m], inv_df, u_act[m], &di_s, &tm_s);
        int32_t fq0_i = (int32_t)(ffq0 * VN_FRAC_SCALE);
        seg_off[m] = di_s + pk_act[m] + fmin_plus_fo0 + (fq0_i > tm_s ? 1 : 0);
    }
}

/* Class-centric run-packed 4-wide (m += 8 unrolled) contiguous accumulation (zero gathers, exact order). */
static __attribute__((noinline)) void fg_cls_r4_m8_accum(
    const float *const *p, const int32_t *r4_off, int32_t n_r4, float *acc4, int is_first) {
    const float *p0 = p[0], *p1 = p[1], *p2 = p[2], *p3 = p[3];
    const float *p4 = p[4], *p5 = p[5], *p6 = p[6], *p7 = p[7];
    int32_t j = 0;
    if (is_first) {
        for (; j + 4 <= n_r4; j += 4) {
            int32_t o0 = r4_off[j + 0], o1 = r4_off[j + 1], o2 = r4_off[j + 2], o3 = r4_off[j + 3];
            __m128 a0 = _mm_loadu_ps(p0 + o0), a1 = _mm_loadu_ps(p0 + o1);
            __m128 a2 = _mm_loadu_ps(p0 + o2), a3 = _mm_loadu_ps(p0 + o3);
            a0 = _mm_add_ps(a0, _mm_loadu_ps(p1 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p1 + o1));
            a2 = _mm_add_ps(a2, _mm_loadu_ps(p1 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p1 + o3));
            a0 = _mm_add_ps(a0, _mm_loadu_ps(p2 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p2 + o1));
            a2 = _mm_add_ps(a2, _mm_loadu_ps(p2 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p2 + o3));
            a0 = _mm_add_ps(a0, _mm_loadu_ps(p3 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p3 + o1));
            a2 = _mm_add_ps(a2, _mm_loadu_ps(p3 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p3 + o3));
            a0 = _mm_add_ps(a0, _mm_loadu_ps(p4 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p4 + o1));
            a2 = _mm_add_ps(a2, _mm_loadu_ps(p4 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p4 + o3));
            a0 = _mm_add_ps(a0, _mm_loadu_ps(p5 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p5 + o1));
            a2 = _mm_add_ps(a2, _mm_loadu_ps(p5 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p5 + o3));
            a0 = _mm_add_ps(a0, _mm_loadu_ps(p6 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p6 + o1));
            a2 = _mm_add_ps(a2, _mm_loadu_ps(p6 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p6 + o3));
            a0 = _mm_add_ps(a0, _mm_loadu_ps(p7 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p7 + o1));
            a2 = _mm_add_ps(a2, _mm_loadu_ps(p7 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p7 + o3));
            _mm_store_ps(acc4 + (j + 0) * 4, a0); _mm_store_ps(acc4 + (j + 1) * 4, a1);
            _mm_store_ps(acc4 + (j + 2) * 4, a2); _mm_store_ps(acc4 + (j + 3) * 4, a3);
        }
        for (; j < n_r4; j++) {
            int32_t o0 = r4_off[j];
            __m128 a0 = _mm_loadu_ps(p0 + o0);
            a0 = _mm_add_ps(a0, _mm_loadu_ps(p1 + o0)); a0 = _mm_add_ps(a0, _mm_loadu_ps(p2 + o0));
            a0 = _mm_add_ps(a0, _mm_loadu_ps(p3 + o0)); a0 = _mm_add_ps(a0, _mm_loadu_ps(p4 + o0));
            a0 = _mm_add_ps(a0, _mm_loadu_ps(p5 + o0)); a0 = _mm_add_ps(a0, _mm_loadu_ps(p6 + o0));
            a0 = _mm_add_ps(a0, _mm_loadu_ps(p7 + o0));
            _mm_store_ps(acc4 + j * 4, a0);
        }
        return;
    }
    for (; j + 4 <= n_r4; j += 4) {
        int32_t o0 = r4_off[j + 0], o1 = r4_off[j + 1], o2 = r4_off[j + 2], o3 = r4_off[j + 3];
        __m128 a0 = _mm_load_ps(acc4 + (j + 0) * 4), a1 = _mm_load_ps(acc4 + (j + 1) * 4);
        __m128 a2 = _mm_load_ps(acc4 + (j + 2) * 4), a3 = _mm_load_ps(acc4 + (j + 3) * 4);
        a0 = _mm_add_ps(a0, _mm_loadu_ps(p0 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p0 + o1));
        a2 = _mm_add_ps(a2, _mm_loadu_ps(p0 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p0 + o3));
        a0 = _mm_add_ps(a0, _mm_loadu_ps(p1 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p1 + o1));
        a2 = _mm_add_ps(a2, _mm_loadu_ps(p1 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p1 + o3));
        a0 = _mm_add_ps(a0, _mm_loadu_ps(p2 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p2 + o1));
        a2 = _mm_add_ps(a2, _mm_loadu_ps(p2 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p2 + o3));
        a0 = _mm_add_ps(a0, _mm_loadu_ps(p3 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p3 + o1));
        a2 = _mm_add_ps(a2, _mm_loadu_ps(p3 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p3 + o3));
        a0 = _mm_add_ps(a0, _mm_loadu_ps(p4 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p4 + o1));
        a2 = _mm_add_ps(a2, _mm_loadu_ps(p4 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p4 + o3));
        a0 = _mm_add_ps(a0, _mm_loadu_ps(p5 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p5 + o1));
        a2 = _mm_add_ps(a2, _mm_loadu_ps(p5 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p5 + o3));
        a0 = _mm_add_ps(a0, _mm_loadu_ps(p6 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p6 + o1));
        a2 = _mm_add_ps(a2, _mm_loadu_ps(p6 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p6 + o3));
        a0 = _mm_add_ps(a0, _mm_loadu_ps(p7 + o0)); a1 = _mm_add_ps(a1, _mm_loadu_ps(p7 + o1));
        a2 = _mm_add_ps(a2, _mm_loadu_ps(p7 + o2)); a3 = _mm_add_ps(a3, _mm_loadu_ps(p7 + o3));
        _mm_store_ps(acc4 + (j + 0) * 4, a0); _mm_store_ps(acc4 + (j + 1) * 4, a1);
        _mm_store_ps(acc4 + (j + 2) * 4, a2); _mm_store_ps(acc4 + (j + 3) * 4, a3);
    }
    for (; j < n_r4; j++) {
        int32_t o0 = r4_off[j];
        __m128 a0 = _mm_load_ps(acc4 + j * 4);
        a0 = _mm_add_ps(a0, _mm_loadu_ps(p0 + o0)); a0 = _mm_add_ps(a0, _mm_loadu_ps(p1 + o0));
        a0 = _mm_add_ps(a0, _mm_loadu_ps(p2 + o0)); a0 = _mm_add_ps(a0, _mm_loadu_ps(p3 + o0));
        a0 = _mm_add_ps(a0, _mm_loadu_ps(p4 + o0)); a0 = _mm_add_ps(a0, _mm_loadu_ps(p5 + o0));
        a0 = _mm_add_ps(a0, _mm_loadu_ps(p6 + o0)); a0 = _mm_add_ps(a0, _mm_loadu_ps(p7 + o0));
        _mm_store_ps(acc4 + j * 4, a0);
    }
}

static __attribute__((noinline)) void fg_cls_r8_m8_accum(
    const float *const *p, const int32_t *r8_off, int32_t n_r8, float *acc8, int is_first) {
    const float *p0 = p[0], *p1 = p[1], *p2 = p[2], *p3 = p[3];
    const float *p4 = p[4], *p5 = p[5], *p6 = p[6], *p7 = p[7];
    int32_t j = 0;
    if (is_first) {
        for (; j + 2 <= n_r8; j += 2) {
            int32_t o0 = r8_off[j + 0], o1 = r8_off[j + 1];
            __m256 a0 = _mm256_loadu_ps(p0 + o0), a1 = _mm256_loadu_ps(p0 + o1);
            a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p1 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p1 + o1));
            a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p2 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p2 + o1));
            a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p3 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p3 + o1));
            a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p4 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p4 + o1));
            a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p5 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p5 + o1));
            a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p6 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p6 + o1));
            a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p7 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p7 + o1));
            _mm256_store_ps(acc8 + (j + 0) * 8, a0); _mm256_store_ps(acc8 + (j + 1) * 8, a1);
        }
        if (j < n_r8) {
            int32_t o0 = r8_off[j];
            __m256 a0 = _mm256_loadu_ps(p0 + o0);
            a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p1 + o0)); a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p2 + o0));
            a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p3 + o0)); a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p4 + o0));
            a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p5 + o0)); a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p6 + o0));
            a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p7 + o0));
            _mm256_store_ps(acc8 + j * 8, a0);
        }
        return;
    }
    for (; j + 2 <= n_r8; j += 2) {
        int32_t o0 = r8_off[j + 0], o1 = r8_off[j + 1];
        __m256 a0 = _mm256_load_ps(acc8 + (j + 0) * 8), a1 = _mm256_load_ps(acc8 + (j + 1) * 8);
        a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p0 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p0 + o1));
        a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p1 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p1 + o1));
        a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p2 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p2 + o1));
        a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p3 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p3 + o1));
        a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p4 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p4 + o1));
        a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p5 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p5 + o1));
        a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p6 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p6 + o1));
        a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p7 + o0)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(p7 + o1));
        _mm256_store_ps(acc8 + (j + 0) * 8, a0); _mm256_store_ps(acc8 + (j + 1) * 8, a1);
    }
    if (j < n_r8) {
        int32_t o0 = r8_off[j];
        __m256 a0 = _mm256_load_ps(acc8 + j * 8);
        a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p0 + o0)); a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p1 + o0));
        a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p2 + o0)); a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p3 + o0));
        a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p4 + o0)); a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p5 + o0));
        a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p6 + o0)); a0 = _mm256_add_ps(a0, _mm256_loadu_ps(p7 + o0));
        _mm256_store_ps(acc8 + j * 8, a0);
    }
}

/* Scalar split/carry bin offset using exact ffq >= 1.0 - df_m (zero ceil@plt!). */
static inline int64_t fg_seg_idx_exact_scalar(int32_t fi_rel, int64_t pk64, double fd, double hfdd,
                                              double t, double inv_df, double u_s, double ffq) {
    double db = (fd * t + (hfdd * t) * t) * inv_df - u_s + 0.5;
    double di = floor(db);
    double df_m = db - di;
    if (df_m < 0.0) df_m = 0.0;
    if (df_m >= 1.0) {
        di += 1.0;
        df_m = 0.0;
    }
    int64_t carry = (ffq >= (1.0 - df_m)) ? 1 : 0;
    return (int64_t)fi_rel + pk64 + (int64_t)di + carry;
}

/* Path B inner kernel: zero-spill r += 4 x m += 4 L1D-tiled strip over 2..4-wide contiguous runs (r4).
 * fdd_mode: 0 = fdd==0, 1 = constant hfdd_c across bucket (hoisted per segment), 2 = general per-run hfdd. */
static __attribute__((noinline)) void fg_mc_r4_strip_avx2(
    const float *const *seg_ptrs, const double *t_act, const double *u_act,
    const int64_t *pk_i64, const uint8_t *seg_inb, int32_t m0, int32_t m1,
    int64_t row_len, double inv_df, double ffq0, int fdd_mode, double hfdd_c,
    const int32_t *r4_fi, const double *r4_fd, const double *r4_hfdd, const uint8_t *r4_len,
    int32_t r_cnt, float *acc4, int is_first) {
    if (is_first) memset(acc4, 0, (size_t)r_cnt * 4u * sizeof(float));
    const __m256d vinv = _mm256_set1_pd(inv_df);
    const __m256d vffq = _mm256_set1_pd(ffq0);
    const int32_t r4n = r_cnt & ~3;
    int32_t m = m0;
    while (m < m1) {
        if (m + 4 <= m1 && seg_inb[m] && seg_inb[m + 1] && seg_inb[m + 2] && seg_inb[m + 3]) {
            const float *pm0 = seg_ptrs[m + 0] + pk_i64[m + 0];
            const float *pm1 = seg_ptrs[m + 1] + pk_i64[m + 1];
            const float *pm2 = seg_ptrs[m + 2] + pk_i64[m + 2];
            const float *pm3 = seg_ptrs[m + 3] + pk_i64[m + 3];
            const double tm0 = t_act[m + 0], tm1 = t_act[m + 1], tm2 = t_act[m + 2], tm3 = t_act[m + 3];
            const double um0 = u_act[m + 0], um1 = u_act[m + 1], um2 = u_act[m + 2], um3 = u_act[m + 3];
            const double tt0 = (fdd_mode == 1) ? ((hfdd_c * tm0) * tm0) : 0.0;
            const double tt1 = (fdd_mode == 1) ? ((hfdd_c * tm1) * tm1) : 0.0;
            const double tt2 = (fdd_mode == 1) ? ((hfdd_c * tm2) * tm2) : 0.0;
            const double tt3 = (fdd_mode == 1) ? ((hfdd_c * tm3) * tm3) : 0.0;

            if (fdd_mode == 1) {
                for (int32_t r = 0; r < r4n; r += 4) {
                    __m128i vfi = _mm_loadu_si128((const __m128i *)(r4_fi + r));
                    __m256d vfd = _mm256_loadu_pd(r4_fd + r);
                    float *ap = acc4 + r * 4;
                    __m128 a0 = _mm_load_ps(ap + 0), a1 = _mm_load_ps(ap + 4);
                    __m128 a2 = _mm_load_ps(ap + 8), a3 = _mm_load_ps(ap + 12);
                    int32_t b[4];
                    __m128i ix;

                    ix = fg_mc_idx4_avx2(vfi, vffq, vfd, _mm256_set1_pd(tt0), _mm256_set1_pd(tm0), vinv,
                                         _mm256_set1_pd(um0), 1);
                    _mm_storeu_si128((__m128i *)b, ix);
                    a0 = _mm_add_ps(a0, _mm_loadu_ps(pm0 + b[0])); a1 = _mm_add_ps(a1, _mm_loadu_ps(pm0 + b[1]));
                    a2 = _mm_add_ps(a2, _mm_loadu_ps(pm0 + b[2])); a3 = _mm_add_ps(a3, _mm_loadu_ps(pm0 + b[3]));

                    ix = fg_mc_idx4_avx2(vfi, vffq, vfd, _mm256_set1_pd(tt1), _mm256_set1_pd(tm1), vinv,
                                         _mm256_set1_pd(um1), 1);
                    _mm_storeu_si128((__m128i *)b, ix);
                    a0 = _mm_add_ps(a0, _mm_loadu_ps(pm1 + b[0])); a1 = _mm_add_ps(a1, _mm_loadu_ps(pm1 + b[1]));
                    a2 = _mm_add_ps(a2, _mm_loadu_ps(pm1 + b[2])); a3 = _mm_add_ps(a3, _mm_loadu_ps(pm1 + b[3]));

                    ix = fg_mc_idx4_avx2(vfi, vffq, vfd, _mm256_set1_pd(tt2), _mm256_set1_pd(tm2), vinv,
                                         _mm256_set1_pd(um2), 1);
                    _mm_storeu_si128((__m128i *)b, ix);
                    a0 = _mm_add_ps(a0, _mm_loadu_ps(pm2 + b[0])); a1 = _mm_add_ps(a1, _mm_loadu_ps(pm2 + b[1]));
                    a2 = _mm_add_ps(a2, _mm_loadu_ps(pm2 + b[2])); a3 = _mm_add_ps(a3, _mm_loadu_ps(pm2 + b[3]));

                    ix = fg_mc_idx4_avx2(vfi, vffq, vfd, _mm256_set1_pd(tt3), _mm256_set1_pd(tm3), vinv,
                                         _mm256_set1_pd(um3), 1);
                    _mm_storeu_si128((__m128i *)b, ix);
                    a0 = _mm_add_ps(a0, _mm_loadu_ps(pm3 + b[0])); a1 = _mm_add_ps(a1, _mm_loadu_ps(pm3 + b[1]));
                    a2 = _mm_add_ps(a2, _mm_loadu_ps(pm3 + b[2])); a3 = _mm_add_ps(a3, _mm_loadu_ps(pm3 + b[3]));

                    _mm_store_ps(ap + 0, a0); _mm_store_ps(ap + 4, a1);
                    _mm_store_ps(ap + 8, a2); _mm_store_ps(ap + 12, a3);
                }
            } else if (fdd_mode == 0) {
                for (int32_t r = 0; r < r4n; r += 4) {
                    __m128i vfi = _mm_loadu_si128((const __m128i *)(r4_fi + r));
                    __m256d vfd = _mm256_loadu_pd(r4_fd + r);
                    float *ap = acc4 + r * 4;
                    __m128 a0 = _mm_load_ps(ap + 0), a1 = _mm_load_ps(ap + 4);
                    __m128 a2 = _mm_load_ps(ap + 8), a3 = _mm_load_ps(ap + 12);
                    int32_t b[4];
                    __m128i ix;

                    ix = fg_mc_idx4_avx2(vfi, vffq, vfd, _mm256_setzero_pd(), _mm256_set1_pd(tm0), vinv,
                                         _mm256_set1_pd(um0), 0);
                    _mm_storeu_si128((__m128i *)b, ix);
                    a0 = _mm_add_ps(a0, _mm_loadu_ps(pm0 + b[0])); a1 = _mm_add_ps(a1, _mm_loadu_ps(pm0 + b[1]));
                    a2 = _mm_add_ps(a2, _mm_loadu_ps(pm0 + b[2])); a3 = _mm_add_ps(a3, _mm_loadu_ps(pm0 + b[3]));

                    ix = fg_mc_idx4_avx2(vfi, vffq, vfd, _mm256_setzero_pd(), _mm256_set1_pd(tm1), vinv,
                                         _mm256_set1_pd(um1), 0);
                    _mm_storeu_si128((__m128i *)b, ix);
                    a0 = _mm_add_ps(a0, _mm_loadu_ps(pm1 + b[0])); a1 = _mm_add_ps(a1, _mm_loadu_ps(pm1 + b[1]));
                    a2 = _mm_add_ps(a2, _mm_loadu_ps(pm1 + b[2])); a3 = _mm_add_ps(a3, _mm_loadu_ps(pm1 + b[3]));

                    ix = fg_mc_idx4_avx2(vfi, vffq, vfd, _mm256_setzero_pd(), _mm256_set1_pd(tm2), vinv,
                                         _mm256_set1_pd(um2), 0);
                    _mm_storeu_si128((__m128i *)b, ix);
                    a0 = _mm_add_ps(a0, _mm_loadu_ps(pm2 + b[0])); a1 = _mm_add_ps(a1, _mm_loadu_ps(pm2 + b[1]));
                    a2 = _mm_add_ps(a2, _mm_loadu_ps(pm2 + b[2])); a3 = _mm_add_ps(a3, _mm_loadu_ps(pm2 + b[3]));

                    ix = fg_mc_idx4_avx2(vfi, vffq, vfd, _mm256_setzero_pd(), _mm256_set1_pd(tm3), vinv,
                                         _mm256_set1_pd(um3), 0);
                    _mm_storeu_si128((__m128i *)b, ix);
                    a0 = _mm_add_ps(a0, _mm_loadu_ps(pm3 + b[0])); a1 = _mm_add_ps(a1, _mm_loadu_ps(pm3 + b[1]));
                    a2 = _mm_add_ps(a2, _mm_loadu_ps(pm3 + b[2])); a3 = _mm_add_ps(a3, _mm_loadu_ps(pm3 + b[3]));

                    _mm_store_ps(ap + 0, a0); _mm_store_ps(ap + 4, a1);
                    _mm_store_ps(ap + 8, a2); _mm_store_ps(ap + 12, a3);
                }
            } else {
                for (int32_t r = 0; r < r4n; r += 4) {
                    __m128i vfi = _mm_loadu_si128((const __m128i *)(r4_fi + r));
                    __m256d vfd = _mm256_loadu_pd(r4_fd + r);
                    __m256d vh  = _mm256_loadu_pd(r4_hfdd + r);
                    float *ap = acc4 + r * 4;
                    __m128 a0 = _mm_load_ps(ap + 0), a1 = _mm_load_ps(ap + 4);
                    __m128 a2 = _mm_load_ps(ap + 8), a3 = _mm_load_ps(ap + 12);
                    int32_t b[4];
                    __m128i ix;

                    ix = fg_mc_idx4_avx2(vfi, vffq, vfd, vh, _mm256_set1_pd(tm0), vinv,
                                         _mm256_set1_pd(um0), 2);
                    _mm_storeu_si128((__m128i *)b, ix);
                    a0 = _mm_add_ps(a0, _mm_loadu_ps(pm0 + b[0])); a1 = _mm_add_ps(a1, _mm_loadu_ps(pm0 + b[1]));
                    a2 = _mm_add_ps(a2, _mm_loadu_ps(pm0 + b[2])); a3 = _mm_add_ps(a3, _mm_loadu_ps(pm0 + b[3]));

                    ix = fg_mc_idx4_avx2(vfi, vffq, vfd, vh, _mm256_set1_pd(tm1), vinv,
                                         _mm256_set1_pd(um1), 2);
                    _mm_storeu_si128((__m128i *)b, ix);
                    a0 = _mm_add_ps(a0, _mm_loadu_ps(pm1 + b[0])); a1 = _mm_add_ps(a1, _mm_loadu_ps(pm1 + b[1]));
                    a2 = _mm_add_ps(a2, _mm_loadu_ps(pm1 + b[2])); a3 = _mm_add_ps(a3, _mm_loadu_ps(pm1 + b[3]));

                    ix = fg_mc_idx4_avx2(vfi, vffq, vfd, vh, _mm256_set1_pd(tm2), vinv,
                                         _mm256_set1_pd(um2), 2);
                    _mm_storeu_si128((__m128i *)b, ix);
                    a0 = _mm_add_ps(a0, _mm_loadu_ps(pm2 + b[0])); a1 = _mm_add_ps(a1, _mm_loadu_ps(pm2 + b[1]));
                    a2 = _mm_add_ps(a2, _mm_loadu_ps(pm2 + b[2])); a3 = _mm_add_ps(a3, _mm_loadu_ps(pm2 + b[3]));

                    ix = fg_mc_idx4_avx2(vfi, vffq, vfd, vh, _mm256_set1_pd(tm3), vinv,
                                         _mm256_set1_pd(um3), 2);
                    _mm_storeu_si128((__m128i *)b, ix);
                    a0 = _mm_add_ps(a0, _mm_loadu_ps(pm3 + b[0])); a1 = _mm_add_ps(a1, _mm_loadu_ps(pm3 + b[1]));
                    a2 = _mm_add_ps(a2, _mm_loadu_ps(pm3 + b[2])); a3 = _mm_add_ps(a3, _mm_loadu_ps(pm3 + b[3]));

                    _mm_store_ps(ap + 0, a0); _mm_store_ps(ap + 4, a1);
                    _mm_store_ps(ap + 8, a2); _mm_store_ps(ap + 12, a3);
                }
            }
            for (int32_t r = r4n; r < r_cnt; r++) {
                int64_t idx0 = fg_seg_idx_exact_scalar(r4_fi[r], 0, r4_fd[r], r4_hfdd[r], tm0, inv_df, um0, ffq0);
                int64_t idx1 = fg_seg_idx_exact_scalar(r4_fi[r], 0, r4_fd[r], r4_hfdd[r], tm1, inv_df, um1, ffq0);
                int64_t idx2 = fg_seg_idx_exact_scalar(r4_fi[r], 0, r4_fd[r], r4_hfdd[r], tm2, inv_df, um2, ffq0);
                int64_t idx3 = fg_seg_idx_exact_scalar(r4_fi[r], 0, r4_fd[r], r4_hfdd[r], tm3, inv_df, um3, ffq0);
                __m128 a = _mm_load_ps(acc4 + r * 4);
                a = _mm_add_ps(a, _mm_loadu_ps(pm0 + idx0));
                a = _mm_add_ps(a, _mm_loadu_ps(pm1 + idx1));
                a = _mm_add_ps(a, _mm_loadu_ps(pm2 + idx2));
                a = _mm_add_ps(a, _mm_loadu_ps(pm3 + idx3));
                _mm_store_ps(acc4 + r * 4, a);
            }
            m += 4;
        } else if (seg_inb[m]) {
            const float *pm0 = seg_ptrs[m] + pk_i64[m];
            const __m256d vt0 = _mm256_set1_pd(t_act[m]);
            const __m256d vu0 = _mm256_set1_pd(u_act[m]);
            const __m256d vtt = _mm256_set1_pd((fdd_mode == 1) ? ((hfdd_c * t_act[m]) * t_act[m]) : 0.0);
            for (int32_t r = 0; r < r4n; r += 4) {
                __m128i vfi = _mm_loadu_si128((const __m128i *)(r4_fi + r));
                __m256d vfd = _mm256_loadu_pd(r4_fd + r);
                __m256d vh  = (fdd_mode == 2) ? _mm256_loadu_pd(r4_hfdd + r) : vtt;
                __m128i ix  = fg_mc_idx4_avx2(vfi, vffq, vfd, vh, vt0, vinv, vu0, fdd_mode);
                int32_t b[4];
                _mm_storeu_si128((__m128i *)b, ix);
                float *ap = acc4 + r * 4;
                _mm_store_ps(ap + 0,  _mm_add_ps(_mm_load_ps(ap + 0),  _mm_loadu_ps(pm0 + b[0])));
                _mm_store_ps(ap + 4,  _mm_add_ps(_mm_load_ps(ap + 4),  _mm_loadu_ps(pm0 + b[1])));
                _mm_store_ps(ap + 8,  _mm_add_ps(_mm_load_ps(ap + 8),  _mm_loadu_ps(pm0 + b[2])));
                _mm_store_ps(ap + 12, _mm_add_ps(_mm_load_ps(ap + 12), _mm_loadu_ps(pm0 + b[3])));
            }
            for (int32_t r = r4n; r < r_cnt; r++) {
                int64_t idx0 = fg_seg_idx_exact_scalar(r4_fi[r], 0, r4_fd[r], r4_hfdd[r], t_act[m], inv_df, u_act[m], ffq0);
                _mm_store_ps(acc4 + r * 4, _mm_add_ps(_mm_load_ps(acc4 + r * 4), _mm_loadu_ps(pm0 + idx0)));
            }
            m++;
        } else {
            const float *pm0 = seg_ptrs[m];
            double tm = t_act[m], um = u_act[m];
            int64_t pkm = pk_i64[m];
            for (int32_t r = 0; r < r_cnt; r++) {
                int64_t base = fg_seg_idx_exact_scalar(r4_fi[r], pkm, r4_fd[r], r4_hfdd[r], tm, inv_df, um, ffq0);
                int len = (int)r4_len[r];
                for (int l = 0; l < len; l++) {
                    int64_t idx = base + l;
                    if (idx >= 0 && idx < row_len) acc4[r * 4 + l] += pm0[idx];
                }
            }
            m++;
        }
    }
}

/* Path B inner kernel: L1D-tiled strip over singleton runs (r1), supporting constant or general ffq, m += 2. */
static __attribute__((noinline)) void fg_mc_r1_strip_avx2(
    const float *const *seg_ptrs, const double *t_act, const double *u_act,
    const int64_t *pk_i64, const uint8_t *seg_inb, int32_t m0, int32_t m1,
    int64_t row_len, double inv_df, int all_q_eq, double ffq0, int fdd_mode, double hfdd_c,
    const int32_t *r1_fi, const double *r1_ffq, const double *r1_fd, const double *r1_hfdd,
    int32_t r_cnt, float *acc1, int is_first) {
    if (is_first) memset(acc1, 0, (size_t)r_cnt * sizeof(float));
    const __m256d vinv = _mm256_set1_pd(inv_df);
    const __m256d vffq_c = _mm256_set1_pd(ffq0);
    const int32_t r8 = r_cnt & ~7;
    int32_t m = m0;
    while (m < m1) {
        if (m + 2 <= m1 && seg_inb[m] && seg_inb[m + 1]) {
            const float *pm0 = seg_ptrs[m] + pk_i64[m], *pm1 = seg_ptrs[m + 1] + pk_i64[m + 1];
            const __m256d vt0 = _mm256_set1_pd(t_act[m]),     vt1 = _mm256_set1_pd(t_act[m + 1]);
            const __m256d vu0 = _mm256_set1_pd(u_act[m]),     vu1 = _mm256_set1_pd(u_act[m + 1]);
            const __m256d tt0 = _mm256_set1_pd((fdd_mode == 1) ? ((hfdd_c * t_act[m]) * t_act[m]) : 0.0);
            const __m256d tt1 = _mm256_set1_pd((fdd_mode == 1) ? ((hfdd_c * t_act[m + 1]) * t_act[m + 1]) : 0.0);
            for (int32_t r = 0; r < r8; r += 8) {
                __m256i vfi = _mm256_loadu_si256((const __m256i *)(r1_fi + r));
                __m256d fq0 = all_q_eq ? vffq_c : _mm256_loadu_pd(r1_ffq + r);
                __m256d fq1 = all_q_eq ? vffq_c : _mm256_loadu_pd(r1_ffq + r + 4);
                __m256d fd0 = _mm256_loadu_pd(r1_fd + r),     fd1 = _mm256_loadu_pd(r1_fd + r + 4);
                __m256d h0  = (fdd_mode == 2) ? _mm256_loadu_pd(r1_hfdd + r) : tt0;
                __m256d h1  = (fdd_mode == 2) ? _mm256_loadu_pd(r1_hfdd + r + 4) : tt0;
                __m256i ix0 = fg_mc_idx8_avx2(vfi, fq0, fq1, fd0, fd1, h0, h1, vt0, vinv, vu0, fdd_mode);
                __m256 s = _mm256_load_ps(acc1 + r);
                s = _mm256_add_ps(s, _mm256_i32gather_ps(pm0, ix0, 4));
                __m256d k0  = (fdd_mode == 2) ? h0 : tt1;
                __m256d k1  = (fdd_mode == 2) ? h1 : tt1;
                __m256i ix1 = fg_mc_idx8_avx2(vfi, fq0, fq1, fd0, fd1, k0, k1, vt1, vinv, vu1, fdd_mode);
                s = _mm256_add_ps(s, _mm256_i32gather_ps(pm1, ix1, 4));
                _mm256_store_ps(acc1 + r, s);
            }
            for (int32_t r = r8; r < r_cnt; r++) {
                double fqr = all_q_eq ? ffq0 : r1_ffq[r];
                int64_t idx0 = fg_seg_idx_exact_scalar(r1_fi[r], 0, r1_fd[r], r1_hfdd[r], t_act[m], inv_df, u_act[m], fqr);
                int64_t idx1 = fg_seg_idx_exact_scalar(r1_fi[r], 0, r1_fd[r], r1_hfdd[r], t_act[m + 1], inv_df, u_act[m + 1], fqr);
                float s = acc1[r];
                s += pm0[idx0];
                s += pm1[idx1];
                acc1[r] = s;
            }
            m += 2;
        } else if (seg_inb[m]) {
            const float *pm0 = seg_ptrs[m] + pk_i64[m];
            const __m256d vt0 = _mm256_set1_pd(t_act[m]);
            const __m256d vu0 = _mm256_set1_pd(u_act[m]);
            const __m256d tt0 = _mm256_set1_pd((fdd_mode == 1) ? ((hfdd_c * t_act[m]) * t_act[m]) : 0.0);
            for (int32_t r = 0; r < r8; r += 8) {
                __m256i vfi = _mm256_loadu_si256((const __m256i *)(r1_fi + r));
                __m256d fq0 = all_q_eq ? vffq_c : _mm256_loadu_pd(r1_ffq + r);
                __m256d fq1 = all_q_eq ? vffq_c : _mm256_loadu_pd(r1_ffq + r + 4);
                __m256d fd0 = _mm256_loadu_pd(r1_fd + r),     fd1 = _mm256_loadu_pd(r1_fd + r + 4);
                __m256d h0  = (fdd_mode == 2) ? _mm256_loadu_pd(r1_hfdd + r) : tt0;
                __m256d h1  = (fdd_mode == 2) ? _mm256_loadu_pd(r1_hfdd + r + 4) : tt0;
                __m256i ix0 = fg_mc_idx8_avx2(vfi, fq0, fq1, fd0, fd1, h0, h1, vt0, vinv, vu0, fdd_mode);
                __m256 s = _mm256_load_ps(acc1 + r);
                s = _mm256_add_ps(s, _mm256_i32gather_ps(pm0, ix0, 4));
                _mm256_store_ps(acc1 + r, s);
            }
            for (int32_t r = r8; r < r_cnt; r++) {
                double fqr = all_q_eq ? ffq0 : r1_ffq[r];
                int64_t idx0 = fg_seg_idx_exact_scalar(r1_fi[r], 0, r1_fd[r], r1_hfdd[r], t_act[m], inv_df, u_act[m], fqr);
                acc1[r] += pm0[idx0];
            }
            m++;
        } else {
            const float *pm0 = seg_ptrs[m];
            double tm = t_act[m], um = u_act[m];
            int64_t pkm = pk_i64[m];
            for (int32_t r = 0; r < r_cnt; r++) {
                double fqr = all_q_eq ? ffq0 : r1_ffq[r];
                int64_t idx = fg_seg_idx_exact_scalar(r1_fi[r], pkm, r1_fd[r], r1_hfdd[r], tm, inv_df, um, fqr);
                if (idx >= 0 && idx < row_len) acc1[r] += pm0[idx];
            }
            m++;
        }
    }
}

/* Cold exact double fixup for the ~0.4% of lanes whose centered-float frac(x) lands within eps of an integer. */
static __attribute__((noinline)) void fg_fixup_near8(
    int near, int32_t *ix_row, const int32_t *r_fi, const double *r_fd, const double *r_hfdd,
    int64_t pk_m, int64_t pk_base_m, double t_m, double inv_df, double u_m, double ffq0) {
    while (near) {
        int lane = __builtin_ctz(near);
        int64_t exact = fg_seg_idx_exact_scalar(r_fi[lane], pk_m, r_fd[lane], r_hfdd[lane],
                                                t_m, inv_df, u_m, ffq0);
        ix_row[lane] = (int32_t)(exact - pk_base_m);
        near &= near - 1;
    }
}

/* Cold exact double fixup across a strip when any_near != 0: recomputes ONLY the ~0.4% flagged (j, lane) pairs. */
static __attribute__((noinline)) void fg_fixup_strip16(
    int32_t ix_buf[16][8], int32_t cnt_m, __m256 vdfd, __m256 vdhf, int bfmode,
    const float *seg_s1, const float *seg_s2, const float *seg_base_f, const float *seg_guard,
    const int32_t *r_fi, const double *r_fd, const double *r_hfdd,
    const int64_t *pk_i64, const int64_t *seg_pk_base,
    const double *t_act, double inv_df, const double *u_act, double ffq0) {
    const __m256 vsign = _mm256_set1_ps(-0.0f);
    for (int32_t j = 0; j < cnt_m; j++) {
        __m256 y = _mm256_fmadd_ps(vdfd, _mm256_set1_ps(seg_s1[j]), _mm256_set1_ps(seg_base_f[j]));
        if (bfmode == 2) y = _mm256_fmadd_ps(vdhf, _mm256_set1_ps(seg_s2[j]), y);
        __m256 rn = _mm256_round_ps(y, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
        __m256 dst = _mm256_andnot_ps(vsign, _mm256_sub_ps(y, rn));
        int near = _mm256_movemask_ps(_mm256_cmp_ps(dst, _mm256_set1_ps(seg_guard[j]), _CMP_NLE_UQ));
        if (near) {
            fg_fixup_near8(near, ix_buf[j], r_fi, r_fd, r_hfdd,
                           pk_i64[j], seg_pk_base[j], t_act[j], inv_df, u_act[j], ffq0);
        }
    }
}

/* 2-phase centered-float exact-guarded 8-run x 16-segment microkernel for r4 (2..4-wide contiguous runs).
 * Phase 1: Branchless 6-op AVX2 float round-nearest on y = x - 0.5f with deferred any_near check after all 16 segs.
 * Phase 2: 64-bit paired index loads (4 loads instead of 8) into 8 XMM accumulators held in registers across all 16 segs. */
static __attribute__((noinline)) void fg_mc_r4_strip16_fast_avx2(
    const float *const *seg_pm, const float *seg_s1, const float *seg_s2,
    const float *seg_base_f, const float *seg_guard,
    const double *t_act, const double *u_act, const int64_t *pk_i64, const int64_t *seg_pk_base,
    int32_t cnt_m, double inv_df, double ffq0, int bfmode,
    const int32_t *r4_fi, const float *b_dfd, const float *b_dhfdd,
    const double *r4_fd, const double *r4_hfdd, int32_t r_cnt, float *acc4, int is_first) {
    union {
        int32_t  i32[16][8];
        uint64_t u64[16][4];
    } ix_u __attribute__((aligned(32)));
    const __m256 vsign = _mm256_set1_ps(-0.0f);
    float g_min = seg_guard[0];
    for (int32_t j = 1; j < cnt_m; j++) {
        if (seg_guard[j] < g_min) g_min = seg_guard[j];
    }
    const __m256 vguard = _mm256_set1_ps(g_min);
    const int32_t r8n = r_cnt & ~7;
    for (int32_t r = 0; r < r8n; r += 8) {
        __m256i vfi  = _mm256_loadu_si256((const __m256i *)(r4_fi + r));
        __m256  vdfd = _mm256_loadu_ps(b_dfd + r);
        __m256  vdhf = (bfmode == 2) ? _mm256_loadu_ps(b_dhfdd + r) : _mm256_setzero_ps();
        __m256  any_near = _mm256_setzero_ps();
        if (bfmode == 2) {
            for (int32_t j = 0; j < cnt_m; j++) {
                __m256 y   = _mm256_fmadd_ps(vdfd, _mm256_set1_ps(seg_s1[j]), _mm256_set1_ps(seg_base_f[j]));
                y          = _mm256_fmadd_ps(vdhf, _mm256_set1_ps(seg_s2[j]), y);
                __m256 rn  = _mm256_round_ps(y, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
                __m256 dst = _mm256_andnot_ps(vsign, _mm256_sub_ps(y, rn));
                any_near   = _mm256_or_ps(any_near, _mm256_cmp_ps(dst, vguard, _CMP_NLE_UQ));
                _mm256_store_si256((__m256i *)ix_u.i32[j], _mm256_add_epi32(vfi, _mm256_cvttps_epi32(rn)));
            }
        } else {
            for (int32_t j = 0; j < cnt_m; j++) {
                __m256 y   = _mm256_fmadd_ps(vdfd, _mm256_set1_ps(seg_s1[j]), _mm256_set1_ps(seg_base_f[j]));
                __m256 rn  = _mm256_round_ps(y, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
                __m256 dst = _mm256_andnot_ps(vsign, _mm256_sub_ps(y, rn));
                any_near   = _mm256_or_ps(any_near, _mm256_cmp_ps(dst, vguard, _CMP_NLE_UQ));
                _mm256_store_si256((__m256i *)ix_u.i32[j], _mm256_add_epi32(vfi, _mm256_cvttps_epi32(rn)));
            }
        }
        if (__builtin_expect(_mm256_movemask_ps(any_near) != 0, 0)) {
            fg_fixup_strip16(ix_u.i32, cnt_m, vdfd, vdhf, bfmode,
                             seg_s1, seg_s2, seg_base_f, seg_guard,
                             r4_fi + r, r4_fd + r, r4_hfdd + r,
                             pk_i64, seg_pk_base, t_act, inv_df, u_act, ffq0);
        }
        float *ap = acc4 + r * 4;
        __m128 a0, a1, a2, a3, a4, a5, a6, a7;
        int32_t j0 = 0;
        if (is_first) {
            const float *pm = seg_pm[0];
            uint64_t p01 = ix_u.u64[0][0], p23 = ix_u.u64[0][1], p45 = ix_u.u64[0][2], p67 = ix_u.u64[0][3];
            a0 = _mm_loadu_ps(pm + (int32_t)p01); a1 = _mm_loadu_ps(pm + (int32_t)(p01 >> 32));
            a2 = _mm_loadu_ps(pm + (int32_t)p23); a3 = _mm_loadu_ps(pm + (int32_t)(p23 >> 32));
            a4 = _mm_loadu_ps(pm + (int32_t)p45); a5 = _mm_loadu_ps(pm + (int32_t)(p45 >> 32));
            a6 = _mm_loadu_ps(pm + (int32_t)p67); a7 = _mm_loadu_ps(pm + (int32_t)(p67 >> 32));
            j0 = 1;
        } else {
            a0 = _mm_load_ps(ap + 0);  a1 = _mm_load_ps(ap + 4);
            a2 = _mm_load_ps(ap + 8);  a3 = _mm_load_ps(ap + 12);
            a4 = _mm_load_ps(ap + 16); a5 = _mm_load_ps(ap + 20);
            a6 = _mm_load_ps(ap + 24); a7 = _mm_load_ps(ap + 28);
        }
        for (int32_t j = j0; j < cnt_m; j++) {
            const float *pm = seg_pm[j];
            uint64_t p01 = ix_u.u64[j][0], p23 = ix_u.u64[j][1], p45 = ix_u.u64[j][2], p67 = ix_u.u64[j][3];
            a0 = _mm_add_ps(a0, _mm_loadu_ps(pm + (int32_t)p01)); a1 = _mm_add_ps(a1, _mm_loadu_ps(pm + (int32_t)(p01 >> 32)));
            a2 = _mm_add_ps(a2, _mm_loadu_ps(pm + (int32_t)p23)); a3 = _mm_add_ps(a3, _mm_loadu_ps(pm + (int32_t)(p23 >> 32)));
            a4 = _mm_add_ps(a4, _mm_loadu_ps(pm + (int32_t)p45)); a5 = _mm_add_ps(a5, _mm_loadu_ps(pm + (int32_t)(p45 >> 32)));
            a6 = _mm_add_ps(a6, _mm_loadu_ps(pm + (int32_t)p67)); a7 = _mm_add_ps(a7, _mm_loadu_ps(pm + (int32_t)(p67 >> 32)));
        }
        _mm_store_ps(ap + 0,  a0); _mm_store_ps(ap + 4,  a1);
        _mm_store_ps(ap + 8,  a2); _mm_store_ps(ap + 12, a3);
        _mm_store_ps(ap + 16, a4); _mm_store_ps(ap + 20, a5);
        _mm_store_ps(ap + 24, a6); _mm_store_ps(ap + 28, a7);
    }
    for (int32_t r = r8n; r < r_cnt; r++) {
        __m128 a = is_first ? _mm_setzero_ps() : _mm_load_ps(acc4 + r * 4);
        for (int32_t j = 0; j < cnt_m; j++) {
            int64_t exact = fg_seg_idx_exact_scalar(r4_fi[r], pk_i64[j], r4_fd[r], r4_hfdd[r],
                                                    t_act[j], inv_df, u_act[j], ffq0);
            a = _mm_add_ps(a, _mm_loadu_ps(seg_pm[j] + (exact - seg_pk_base[j])));
        }
        _mm_store_ps(acc4 + r * 4, a);
    }
}

/* 2-phase centered-float exact-guarded 8-run x 16-segment microkernel for r8 (5..8-wide contiguous runs). */
static __attribute__((noinline)) void fg_mc_r8_strip16_fast_avx2(
    const float *const *seg_pm, const float *seg_s1, const float *seg_s2,
    const float *seg_base_f, const float *seg_guard,
    const double *t_act, const double *u_act, const int64_t *pk_i64, const int64_t *seg_pk_base,
    int32_t cnt_m, double inv_df, double ffq0, int bfmode,
    const int32_t *r8_fi, const float *b_dfd, const float *b_dhfdd,
    const double *r8_fd, const double *r8_hfdd, int32_t r_cnt, float *acc8, int is_first) {
    union {
        int32_t  i32[16][8];
        uint64_t u64[16][4];
    } ix_u __attribute__((aligned(32)));
    const __m256 vsign = _mm256_set1_ps(-0.0f);
    float g_min = seg_guard[0];
    for (int32_t j = 1; j < cnt_m; j++) {
        if (seg_guard[j] < g_min) g_min = seg_guard[j];
    }
    const __m256 vguard = _mm256_set1_ps(g_min);
    const int32_t r8n = r_cnt & ~7;
    for (int32_t r = 0; r < r8n; r += 8) {
        __m256i vfi  = _mm256_loadu_si256((const __m256i *)(r8_fi + r));
        __m256  vdfd = _mm256_loadu_ps(b_dfd + r);
        __m256  vdhf = (bfmode == 2) ? _mm256_loadu_ps(b_dhfdd + r) : _mm256_setzero_ps();
        __m256  any_near = _mm256_setzero_ps();
        if (bfmode == 2) {
            for (int32_t j = 0; j < cnt_m; j++) {
                __m256 y   = _mm256_fmadd_ps(vdfd, _mm256_set1_ps(seg_s1[j]), _mm256_set1_ps(seg_base_f[j]));
                y          = _mm256_fmadd_ps(vdhf, _mm256_set1_ps(seg_s2[j]), y);
                __m256 rn  = _mm256_round_ps(y, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
                __m256 dst = _mm256_andnot_ps(vsign, _mm256_sub_ps(y, rn));
                any_near   = _mm256_or_ps(any_near, _mm256_cmp_ps(dst, vguard, _CMP_NLE_UQ));
                _mm256_store_si256((__m256i *)ix_u.i32[j], _mm256_add_epi32(vfi, _mm256_cvttps_epi32(rn)));
            }
        } else {
            for (int32_t j = 0; j < cnt_m; j++) {
                __m256 y   = _mm256_fmadd_ps(vdfd, _mm256_set1_ps(seg_s1[j]), _mm256_set1_ps(seg_base_f[j]));
                __m256 rn  = _mm256_round_ps(y, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
                __m256 dst = _mm256_andnot_ps(vsign, _mm256_sub_ps(y, rn));
                any_near   = _mm256_or_ps(any_near, _mm256_cmp_ps(dst, vguard, _CMP_NLE_UQ));
                _mm256_store_si256((__m256i *)ix_u.i32[j], _mm256_add_epi32(vfi, _mm256_cvttps_epi32(rn)));
            }
        }
        if (__builtin_expect(_mm256_movemask_ps(any_near) != 0, 0)) {
            fg_fixup_strip16(ix_u.i32, cnt_m, vdfd, vdhf, bfmode,
                             seg_s1, seg_s2, seg_base_f, seg_guard,
                             r8_fi + r, r8_fd + r, r8_hfdd + r,
                             pk_i64, seg_pk_base, t_act, inv_df, u_act, ffq0);
        }
        float *ap = acc8 + r * 8;
        __m256 a0, a1, a2, a3, a4, a5, a6, a7;
        int32_t j0 = 0;
        if (is_first) {
            const float *pm = seg_pm[0];
            uint64_t p01 = ix_u.u64[0][0], p23 = ix_u.u64[0][1], p45 = ix_u.u64[0][2], p67 = ix_u.u64[0][3];
            a0 = _mm256_loadu_ps(pm + (int32_t)p01); a1 = _mm256_loadu_ps(pm + (int32_t)(p01 >> 32));
            a2 = _mm256_loadu_ps(pm + (int32_t)p23); a3 = _mm256_loadu_ps(pm + (int32_t)(p23 >> 32));
            a4 = _mm256_loadu_ps(pm + (int32_t)p45); a5 = _mm256_loadu_ps(pm + (int32_t)(p45 >> 32));
            a6 = _mm256_loadu_ps(pm + (int32_t)p67); a7 = _mm256_loadu_ps(pm + (int32_t)(p67 >> 32));
            j0 = 1;
        } else {
            a0 = _mm256_load_ps(ap + 0);  a1 = _mm256_load_ps(ap + 8);
            a2 = _mm256_load_ps(ap + 16); a3 = _mm256_load_ps(ap + 24);
            a4 = _mm256_load_ps(ap + 32); a5 = _mm256_load_ps(ap + 40);
            a6 = _mm256_load_ps(ap + 48); a7 = _mm256_load_ps(ap + 56);
        }
        for (int32_t j = j0; j < cnt_m; j++) {
            const float *pm = seg_pm[j];
            uint64_t p01 = ix_u.u64[j][0], p23 = ix_u.u64[j][1], p45 = ix_u.u64[j][2], p67 = ix_u.u64[j][3];
            a0 = _mm256_add_ps(a0, _mm256_loadu_ps(pm + (int32_t)p01)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(pm + (int32_t)(p01 >> 32)));
            a2 = _mm256_add_ps(a2, _mm256_loadu_ps(pm + (int32_t)p23)); a3 = _mm256_add_ps(a3, _mm256_loadu_ps(pm + (int32_t)(p23 >> 32)));
            a4 = _mm256_add_ps(a4, _mm256_loadu_ps(pm + (int32_t)p45)); a5 = _mm256_add_ps(a5, _mm256_loadu_ps(pm + (int32_t)(p45 >> 32)));
            a6 = _mm256_add_ps(a6, _mm256_loadu_ps(pm + (int32_t)p67)); a7 = _mm256_add_ps(a7, _mm256_loadu_ps(pm + (int32_t)(p67 >> 32)));
        }
        _mm256_store_ps(ap + 0,  a0); _mm256_store_ps(ap + 8,  a1);
        _mm256_store_ps(ap + 16, a2); _mm256_store_ps(ap + 24, a3);
        _mm256_store_ps(ap + 32, a4); _mm256_store_ps(ap + 40, a5);
        _mm256_store_ps(ap + 48, a6); _mm256_store_ps(ap + 56, a7);
    }
    for (int32_t r = r8n; r < r_cnt; r++) {
        __m256 a = is_first ? _mm256_setzero_ps() : _mm256_load_ps(acc8 + r * 8);
        for (int32_t j = 0; j < cnt_m; j++) {
            int64_t exact = fg_seg_idx_exact_scalar(r8_fi[r], pk_i64[j], r8_fd[r], r8_hfdd[r],
                                                    t_act[j], inv_df, u_act[j], ffq0);
            a = _mm256_add_ps(a, _mm256_loadu_ps(seg_pm[j] + (exact - seg_pk_base[j])));
        }
        _mm256_store_ps(acc8 + r * 8, a);
    }
}

/* Fallback exact strip kernel for r8 (boundary or non-fast segments). */
static __attribute__((noinline)) void fg_mc_r8_strip_exact(
    const float *const *seg_ptrs, const double *t_act, const double *u_act,
    const int64_t *pk_i64, const uint8_t *seg_inb, int32_t m0, int32_t m1,
    int64_t row_len, double inv_df, double ffq0,
    const int32_t *r8_fi, const double *r8_fd, const double *r8_hfdd, const uint8_t *r8_len,
    int32_t r_cnt, float *acc8, int is_first) {
    if (is_first) memset(acc8, 0, (size_t)r_cnt * 8u * sizeof(float));
    for (int32_t m = m0; m < m1; m++) {
        const float *rm = seg_ptrs[m];
        double tm = t_act[m], um = u_act[m];
        int64_t pkm = pk_i64[m];
        if (seg_inb[m]) {
            const float *pm = rm + pkm;
            for (int32_t r = 0; r < r_cnt; r++) {
                int64_t base = fg_seg_idx_exact_scalar(r8_fi[r], 0, r8_fd[r], r8_hfdd[r], tm, inv_df, um, ffq0);
                _mm256_store_ps(acc8 + r * 8, _mm256_add_ps(_mm256_load_ps(acc8 + r * 8), _mm256_loadu_ps(pm + base)));
            }
        } else {
            for (int32_t r = 0; r < r_cnt; r++) {
                int64_t base = fg_seg_idx_exact_scalar(r8_fi[r], pkm, r8_fd[r], r8_hfdd[r], tm, inv_df, um, ffq0);
                int len = (int)r8_len[r];
                for (int l = 0; l < len; l++) {
                    int64_t idx = base + l;
                    if (idx >= 0 && idx < row_len) acc8[r * 8 + l] += rm[idx];
                }
            }
        }
    }
}

/* Centered-float exact-guarded 8-wide gather 16-segment microkernel for r1 (all_q_eq == 1). */
static __attribute__((noinline)) void fg_mc_r1_strip16_fast_avx2(
    const float *const *seg_pm, const float *seg_s1, const float *seg_s2,
    const float *seg_base_f, const float *seg_guard,
    const double *t_act, const double *u_act, const int64_t *pk_i64, const int64_t *seg_pk_base,
    int32_t cnt_m, double inv_df, double ffq0, int bfmode,
    const int32_t *r1_fi, const float *b_dfd, const float *b_dhfdd,
    const double *r1_fd, const double *r1_hfdd, int32_t r_cnt, float *acc1, int is_first) {
    const __m256 vsign = _mm256_set1_ps(-0.0f);
    const int32_t r8n = r_cnt & ~7;
    for (int32_t r = 0; r < r8n; r += 8) {
        __m256i vfi  = _mm256_loadu_si256((const __m256i *)(r1_fi + r));
        __m256  vdfd = _mm256_loadu_ps(b_dfd + r);
        __m256  vdhf = (bfmode == 2) ? _mm256_loadu_ps(b_dhfdd + r) : _mm256_setzero_ps();
        __m256  s    = is_first ? _mm256_setzero_ps() : _mm256_load_ps(acc1 + r);
        for (int32_t j = 0; j < cnt_m; j++) {
            __m256 y = _mm256_fmadd_ps(vdfd, _mm256_set1_ps(seg_s1[j]), _mm256_set1_ps(seg_base_f[j]));
            if (bfmode == 2) y = _mm256_fmadd_ps(vdhf, _mm256_set1_ps(seg_s2[j]), y);
            __m256 rn = _mm256_round_ps(y, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
            __m256 dist = _mm256_andnot_ps(vsign, _mm256_sub_ps(y, rn));
            int near = _mm256_movemask_ps(_mm256_cmp_ps(dist, _mm256_set1_ps(seg_guard[j]), _CMP_NLE_UQ));
            __m256i ix = _mm256_add_epi32(vfi, _mm256_cvttps_epi32(rn));
            if (__builtin_expect(near != 0, 0)) {
                int32_t tmp[8] __attribute__((aligned(32)));
                _mm256_store_si256((__m256i *)tmp, ix);
                fg_fixup_near8(near, tmp, r1_fi + r, r1_fd + r, r1_hfdd + r,
                               pk_i64[j], seg_pk_base[j], t_act[j], inv_df, u_act[j], ffq0);
                ix = _mm256_load_si256((const __m256i *)tmp);
            }
            s = _mm256_add_ps(s, _mm256_i32gather_ps(seg_pm[j], ix, 4));
        }
        _mm256_store_ps(acc1 + r, s);
    }
    for (int32_t r = r8n; r < r_cnt; r++) {
        float s = is_first ? 0.0f : acc1[r];
        for (int32_t j = 0; j < cnt_m; j++) {
            int64_t exact = fg_seg_idx_exact_scalar(r1_fi[r], pk_i64[j], r1_fd[r], r1_hfdd[r],
                                                    t_act[j], inv_df, u_act[j], ffq0);
            s += seg_pm[j][exact - seg_pk_base[j]];
        }
        acc1[r] = s;
    }
}

#if VN_ID_AVX512
/* Cold exact double fixup for 16-wide AVX-512 Path-B strip kernels (~0.4% boundary lanes). */
static __attribute__((noinline)) void fg_fixup_near16(
    unsigned near, int32_t *ix_row, const int32_t *r_fi, const double *r_fd, const double *r_hfdd,
    int64_t pk_m, int64_t pk_base_m, double t_m, double inv_df, double u_m, double ffq0) {
    while (near) {
        int lane = __builtin_ctz(near);
        int64_t exact = fg_seg_idx_exact_scalar(r_fi[lane], pk_m, r_fd[lane], r_hfdd[lane],
                                                t_m, inv_df, u_m, ffq0);
        ix_row[lane] = (int32_t)(exact - pk_base_m);
        near &= near - 1u;
    }
}

VN_T512 static __attribute__((noinline)) void fg_fixup_strip16_x512(
    int32_t ix_buf[16][16], int32_t cnt_m, __m512 vdfd, __m512 vdhf, int bfmode,
    const float *seg_s1, const float *seg_s2, const float *seg_base_f, const float *seg_guard,
    const int32_t *r_fi, const double *r_fd, const double *r_hfdd,
    const int64_t *pk_i64, const int64_t *seg_pk_base,
    const double *t_act, double inv_df, const double *u_act, double ffq0) {
    const __m512i vabs = _mm512_set1_epi32(0x7FFFFFFF);
    for (int32_t j = 0; j < cnt_m; j++) {
        __m512 y = _mm512_fmadd_ps(vdfd, _mm512_set1_ps(seg_s1[j]), _mm512_set1_ps(seg_base_f[j]));
        if (bfmode == 2) y = _mm512_fmadd_ps(vdhf, _mm512_set1_ps(seg_s2[j]), y);
        __m512 rn = _mm512_roundscale_ps(y, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
        __m512 dst = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(_mm512_sub_ps(y, rn)), vabs));
        unsigned near = (unsigned)_mm512_cmp_ps_mask(dst, _mm512_set1_ps(seg_guard[j]), _CMP_NLE_UQ);
        if (near) {
            fg_fixup_near16(near, ix_buf[j], r_fi, r_fd, r_hfdd,
                            pk_i64[j], seg_pk_base[j], t_act[j], inv_df, u_act[j], ffq0);
        }
    }
}

/* 2-phase 16-run x 16-segment AVX-512 microkernel for Path B r4 (2..4-wide contiguous runs, bit-identical).
 * Phase 1: 16-wide ZMM centered-float index computation with single mask-register deferred near check.
 * Phase 2: 16 XMM accumulators held in xmm0..xmm15 (0 spills) with 64-bit paired index loads and 2x MLP. */
VN_T512 static __attribute__((noinline)) void fg_mc_r4_strip16_fast_x512(
    const float *const *seg_pm, const float *seg_s1, const float *seg_s2,
    const float *seg_base_f, const float *seg_guard,
    const double *t_act, const double *u_act, const int64_t *pk_i64, const int64_t *seg_pk_base,
    int32_t cnt_m, double inv_df, double ffq0, int bfmode,
    const int32_t *r4_fi, const float *b_dfd, const float *b_dhfdd,
    const double *r4_fd, const double *r4_hfdd, int32_t r_cnt, float *acc4, int is_first) {
    union {
        int32_t  i32[16][16];
        uint64_t u64[16][8];
    } ix_u __attribute__((aligned(64)));
    const __m512i vabs = _mm512_set1_epi32(0x7FFFFFFF);
    float g_min = seg_guard[0];
    for (int32_t j = 1; j < cnt_m; j++) {
        if (seg_guard[j] < g_min) g_min = seg_guard[j];
    }
    const __m512 vguard = _mm512_set1_ps(g_min);
    const int32_t r16n = r_cnt & ~15;
    for (int32_t r = 0; r < r16n; r += 16) {
        __m512i vfi  = _mm512_loadu_si512((const void *)(r4_fi + r));
        __m512  vdfd = _mm512_loadu_ps(b_dfd + r);
        __m512  vdhf = (bfmode == 2) ? _mm512_loadu_ps(b_dhfdd + r) : _mm512_setzero_ps();
        __mmask16 any_near = 0;
        if (bfmode == 2) {
            for (int32_t j = 0; j < cnt_m; j++) {
                __m512 y   = _mm512_fmadd_ps(vdfd, _mm512_set1_ps(seg_s1[j]), _mm512_set1_ps(seg_base_f[j]));
                y          = _mm512_fmadd_ps(vdhf, _mm512_set1_ps(seg_s2[j]), y);
                __m512 rn  = _mm512_roundscale_ps(y, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
                __m512 dst = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(_mm512_sub_ps(y, rn)), vabs));
                any_near  |= _mm512_cmp_ps_mask(dst, vguard, _CMP_NLE_UQ);
                _mm512_store_si512((void *)ix_u.i32[j], _mm512_add_epi32(vfi, _mm512_cvttps_epi32(rn)));
            }
        } else {
            for (int32_t j = 0; j < cnt_m; j++) {
                __m512 y   = _mm512_fmadd_ps(vdfd, _mm512_set1_ps(seg_s1[j]), _mm512_set1_ps(seg_base_f[j]));
                __m512 rn  = _mm512_roundscale_ps(y, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
                __m512 dst = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(_mm512_sub_ps(y, rn)), vabs));
                any_near  |= _mm512_cmp_ps_mask(dst, vguard, _CMP_NLE_UQ);
                _mm512_store_si512((void *)ix_u.i32[j], _mm512_add_epi32(vfi, _mm512_cvttps_epi32(rn)));
            }
        }
        if (__builtin_expect(any_near != 0, 0)) {
            fg_fixup_strip16_x512(ix_u.i32, cnt_m, vdfd, vdhf, bfmode,
                                  seg_s1, seg_s2, seg_base_f, seg_guard,
                                  r4_fi + r, r4_fd + r, r4_hfdd + r,
                                  pk_i64, seg_pk_base, t_act, inv_df, u_act, ffq0);
        }
        float *ap = acc4 + r * 4;
        __m128 a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, aa, ab, ac, ad, ae, af;
        int32_t j0 = 0;
        if (is_first) {
            const float *pm = seg_pm[0];
            uint64_t p01 = ix_u.u64[0][0], p23 = ix_u.u64[0][1], p45 = ix_u.u64[0][2], p67 = ix_u.u64[0][3];
            uint64_t p89 = ix_u.u64[0][4], pab = ix_u.u64[0][5], pcd = ix_u.u64[0][6], pef = ix_u.u64[0][7];
            a0 = _mm_loadu_ps(pm + (int32_t)p01); a1 = _mm_loadu_ps(pm + (int32_t)(p01 >> 32));
            a2 = _mm_loadu_ps(pm + (int32_t)p23); a3 = _mm_loadu_ps(pm + (int32_t)(p23 >> 32));
            a4 = _mm_loadu_ps(pm + (int32_t)p45); a5 = _mm_loadu_ps(pm + (int32_t)(p45 >> 32));
            a6 = _mm_loadu_ps(pm + (int32_t)p67); a7 = _mm_loadu_ps(pm + (int32_t)(p67 >> 32));
            a8 = _mm_loadu_ps(pm + (int32_t)p89); a9 = _mm_loadu_ps(pm + (int32_t)(p89 >> 32));
            aa = _mm_loadu_ps(pm + (int32_t)pab); ab = _mm_loadu_ps(pm + (int32_t)(pab >> 32));
            ac = _mm_loadu_ps(pm + (int32_t)pcd); ad = _mm_loadu_ps(pm + (int32_t)(pcd >> 32));
            ae = _mm_loadu_ps(pm + (int32_t)pef); af = _mm_loadu_ps(pm + (int32_t)(pef >> 32));
            j0 = 1;
        } else {
            a0 = _mm_load_ps(ap + 0);  a1 = _mm_load_ps(ap + 4);  a2 = _mm_load_ps(ap + 8);  a3 = _mm_load_ps(ap + 12);
            a4 = _mm_load_ps(ap + 16); a5 = _mm_load_ps(ap + 20); a6 = _mm_load_ps(ap + 24); a7 = _mm_load_ps(ap + 28);
            a8 = _mm_load_ps(ap + 32); a9 = _mm_load_ps(ap + 36); aa = _mm_load_ps(ap + 40); ab = _mm_load_ps(ap + 44);
            ac = _mm_load_ps(ap + 48); ad = _mm_load_ps(ap + 52); ae = _mm_load_ps(ap + 56); af = _mm_load_ps(ap + 60);
        }
        for (int32_t j = j0; j < cnt_m; j++) {
            const float *pm = seg_pm[j];
            uint64_t p01 = ix_u.u64[j][0], p23 = ix_u.u64[j][1], p45 = ix_u.u64[j][2], p67 = ix_u.u64[j][3];
            uint64_t p89 = ix_u.u64[j][4], pab = ix_u.u64[j][5], pcd = ix_u.u64[j][6], pef = ix_u.u64[j][7];
            a0 = _mm_add_ps(a0, _mm_loadu_ps(pm + (int32_t)p01)); a1 = _mm_add_ps(a1, _mm_loadu_ps(pm + (int32_t)(p01 >> 32)));
            a2 = _mm_add_ps(a2, _mm_loadu_ps(pm + (int32_t)p23)); a3 = _mm_add_ps(a3, _mm_loadu_ps(pm + (int32_t)(p23 >> 32)));
            a4 = _mm_add_ps(a4, _mm_loadu_ps(pm + (int32_t)p45)); a5 = _mm_add_ps(a5, _mm_loadu_ps(pm + (int32_t)(p45 >> 32)));
            a6 = _mm_add_ps(a6, _mm_loadu_ps(pm + (int32_t)p67)); a7 = _mm_add_ps(a7, _mm_loadu_ps(pm + (int32_t)(p67 >> 32)));
            a8 = _mm_add_ps(a8, _mm_loadu_ps(pm + (int32_t)p89)); a9 = _mm_add_ps(a9, _mm_loadu_ps(pm + (int32_t)(p89 >> 32)));
            aa = _mm_add_ps(aa, _mm_loadu_ps(pm + (int32_t)pab)); ab = _mm_add_ps(ab, _mm_loadu_ps(pm + (int32_t)(pab >> 32)));
            ac = _mm_add_ps(ac, _mm_loadu_ps(pm + (int32_t)pcd)); ad = _mm_add_ps(ad, _mm_loadu_ps(pm + (int32_t)(pcd >> 32)));
            ae = _mm_add_ps(ae, _mm_loadu_ps(pm + (int32_t)pef)); af = _mm_add_ps(af, _mm_loadu_ps(pm + (int32_t)(pef >> 32)));
        }
        _mm_store_ps(ap + 0,  a0); _mm_store_ps(ap + 4,  a1); _mm_store_ps(ap + 8,  a2); _mm_store_ps(ap + 12, a3);
        _mm_store_ps(ap + 16, a4); _mm_store_ps(ap + 20, a5); _mm_store_ps(ap + 24, a6); _mm_store_ps(ap + 28, a7);
        _mm_store_ps(ap + 32, a8); _mm_store_ps(ap + 36, a9); _mm_store_ps(ap + 40, aa); _mm_store_ps(ap + 44, ab);
        _mm_store_ps(ap + 48, ac); _mm_store_ps(ap + 52, ad); _mm_store_ps(ap + 56, ae); _mm_store_ps(ap + 60, af);
    }
    if (r16n < r_cnt) {
        fg_mc_r4_strip16_fast_avx2(seg_pm, seg_s1, seg_s2, seg_base_f, seg_guard,
                                   t_act, u_act, pk_i64, seg_pk_base, cnt_m, inv_df, ffq0, bfmode,
                                   r4_fi + r16n, b_dfd + r16n, b_dhfdd + r16n,
                                   r4_fd + r16n, r4_hfdd + r16n, r_cnt - r16n, acc4 + r16n * 4, is_first);
    }
}

/* 2-phase 16-run x 16-segment AVX-512 microkernel for Path B r8 (5..8-wide contiguous runs, bit-identical). */
VN_T512 static __attribute__((noinline)) void fg_mc_r8_strip16_fast_x512(
    const float *const *seg_pm, const float *seg_s1, const float *seg_s2,
    const float *seg_base_f, const float *seg_guard,
    const double *t_act, const double *u_act, const int64_t *pk_i64, const int64_t *seg_pk_base,
    int32_t cnt_m, double inv_df, double ffq0, int bfmode,
    const int32_t *r8_fi, const float *b_dfd, const float *b_dhfdd,
    const double *r8_fd, const double *r8_hfdd, int32_t r_cnt, float *acc8, int is_first) {
    union {
        int32_t  i32[16][16];
        uint64_t u64[16][8];
    } ix_u __attribute__((aligned(64)));
    const __m512i vabs = _mm512_set1_epi32(0x7FFFFFFF);
    float g_min = seg_guard[0];
    for (int32_t j = 1; j < cnt_m; j++) {
        if (seg_guard[j] < g_min) g_min = seg_guard[j];
    }
    const __m512 vguard = _mm512_set1_ps(g_min);
    const int32_t r16n = r_cnt & ~15;
    for (int32_t r = 0; r < r16n; r += 16) {
        __m512i vfi  = _mm512_loadu_si512((const void *)(r8_fi + r));
        __m512  vdfd = _mm512_loadu_ps(b_dfd + r);
        __m512  vdhf = (bfmode == 2) ? _mm512_loadu_ps(b_dhfdd + r) : _mm512_setzero_ps();
        __mmask16 any_near = 0;
        if (bfmode == 2) {
            for (int32_t j = 0; j < cnt_m; j++) {
                __m512 y   = _mm512_fmadd_ps(vdfd, _mm512_set1_ps(seg_s1[j]), _mm512_set1_ps(seg_base_f[j]));
                y          = _mm512_fmadd_ps(vdhf, _mm512_set1_ps(seg_s2[j]), y);
                __m512 rn  = _mm512_roundscale_ps(y, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
                __m512 dst = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(_mm512_sub_ps(y, rn)), vabs));
                any_near  |= _mm512_cmp_ps_mask(dst, vguard, _CMP_NLE_UQ);
                _mm512_store_si512((void *)ix_u.i32[j], _mm512_add_epi32(vfi, _mm512_cvttps_epi32(rn)));
            }
        } else {
            for (int32_t j = 0; j < cnt_m; j++) {
                __m512 y   = _mm512_fmadd_ps(vdfd, _mm512_set1_ps(seg_s1[j]), _mm512_set1_ps(seg_base_f[j]));
                __m512 rn  = _mm512_roundscale_ps(y, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
                __m512 dst = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(_mm512_sub_ps(y, rn)), vabs));
                any_near  |= _mm512_cmp_ps_mask(dst, vguard, _CMP_NLE_UQ);
                _mm512_store_si512((void *)ix_u.i32[j], _mm512_add_epi32(vfi, _mm512_cvttps_epi32(rn)));
            }
        }
        if (__builtin_expect(any_near != 0, 0)) {
            fg_fixup_strip16_x512(ix_u.i32, cnt_m, vdfd, vdhf, bfmode,
                                  seg_s1, seg_s2, seg_base_f, seg_guard,
                                  r8_fi + r, r8_fd + r, r8_hfdd + r,
                                  pk_i64, seg_pk_base, t_act, inv_df, u_act, ffq0);
        }
        float *ap = acc8 + r * 8;
        __m256 a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, aa, ab, ac, ad, ae, af;
        int32_t j0 = 0;
        if (is_first) {
            const float *pm = seg_pm[0];
            uint64_t p01 = ix_u.u64[0][0], p23 = ix_u.u64[0][1], p45 = ix_u.u64[0][2], p67 = ix_u.u64[0][3];
            uint64_t p89 = ix_u.u64[0][4], pab = ix_u.u64[0][5], pcd = ix_u.u64[0][6], pef = ix_u.u64[0][7];
            a0 = _mm256_loadu_ps(pm + (int32_t)p01); a1 = _mm256_loadu_ps(pm + (int32_t)(p01 >> 32));
            a2 = _mm256_loadu_ps(pm + (int32_t)p23); a3 = _mm256_loadu_ps(pm + (int32_t)(p23 >> 32));
            a4 = _mm256_loadu_ps(pm + (int32_t)p45); a5 = _mm256_loadu_ps(pm + (int32_t)(p45 >> 32));
            a6 = _mm256_loadu_ps(pm + (int32_t)p67); a7 = _mm256_loadu_ps(pm + (int32_t)(p67 >> 32));
            a8 = _mm256_loadu_ps(pm + (int32_t)p89); a9 = _mm256_loadu_ps(pm + (int32_t)(p89 >> 32));
            aa = _mm256_loadu_ps(pm + (int32_t)pab); ab = _mm256_loadu_ps(pm + (int32_t)(pab >> 32));
            ac = _mm256_loadu_ps(pm + (int32_t)pcd); ad = _mm256_loadu_ps(pm + (int32_t)(pcd >> 32));
            ae = _mm256_loadu_ps(pm + (int32_t)pef); af = _mm256_loadu_ps(pm + (int32_t)(pef >> 32));
            j0 = 1;
        } else {
            a0 = _mm256_load_ps(ap + 0);   a1 = _mm256_load_ps(ap + 8);   a2 = _mm256_load_ps(ap + 16);  a3 = _mm256_load_ps(ap + 24);
            a4 = _mm256_load_ps(ap + 32);  a5 = _mm256_load_ps(ap + 40);  a6 = _mm256_load_ps(ap + 48);  a7 = _mm256_load_ps(ap + 56);
            a8 = _mm256_load_ps(ap + 64);  a9 = _mm256_load_ps(ap + 72);  aa = _mm256_load_ps(ap + 80);  ab = _mm256_load_ps(ap + 88);
            ac = _mm256_load_ps(ap + 96);  ad = _mm256_load_ps(ap + 104); ae = _mm256_load_ps(ap + 112); af = _mm256_load_ps(ap + 120);
        }
        for (int32_t j = j0; j < cnt_m; j++) {
            const float *pm = seg_pm[j];
            uint64_t p01 = ix_u.u64[j][0], p23 = ix_u.u64[j][1], p45 = ix_u.u64[j][2], p67 = ix_u.u64[j][3];
            uint64_t p89 = ix_u.u64[j][4], pab = ix_u.u64[j][5], pcd = ix_u.u64[j][6], pef = ix_u.u64[j][7];
            a0 = _mm256_add_ps(a0, _mm256_loadu_ps(pm + (int32_t)p01)); a1 = _mm256_add_ps(a1, _mm256_loadu_ps(pm + (int32_t)(p01 >> 32)));
            a2 = _mm256_add_ps(a2, _mm256_loadu_ps(pm + (int32_t)p23)); a3 = _mm256_add_ps(a3, _mm256_loadu_ps(pm + (int32_t)(p23 >> 32)));
            a4 = _mm256_add_ps(a4, _mm256_loadu_ps(pm + (int32_t)p45)); a5 = _mm256_add_ps(a5, _mm256_loadu_ps(pm + (int32_t)(p45 >> 32)));
            a6 = _mm256_add_ps(a6, _mm256_loadu_ps(pm + (int32_t)p67)); a7 = _mm256_add_ps(a7, _mm256_loadu_ps(pm + (int32_t)(p67 >> 32)));
            a8 = _mm256_add_ps(a8, _mm256_loadu_ps(pm + (int32_t)p89)); a9 = _mm256_add_ps(a9, _mm256_loadu_ps(pm + (int32_t)(p89 >> 32)));
            aa = _mm256_add_ps(aa, _mm256_loadu_ps(pm + (int32_t)pab)); ab = _mm256_add_ps(ab, _mm256_loadu_ps(pm + (int32_t)(pab >> 32)));
            ac = _mm256_add_ps(ac, _mm256_loadu_ps(pm + (int32_t)pcd)); ad = _mm256_add_ps(ad, _mm256_loadu_ps(pm + (int32_t)(pcd >> 32)));
            ae = _mm256_add_ps(ae, _mm256_loadu_ps(pm + (int32_t)pef)); af = _mm256_add_ps(af, _mm256_loadu_ps(pm + (int32_t)(pef >> 32)));
        }
        _mm256_store_ps(ap + 0,   a0); _mm256_store_ps(ap + 8,   a1); _mm256_store_ps(ap + 16,  a2); _mm256_store_ps(ap + 24,  a3);
        _mm256_store_ps(ap + 32,  a4); _mm256_store_ps(ap + 40,  a5); _mm256_store_ps(ap + 48,  a6); _mm256_store_ps(ap + 56,  a7);
        _mm256_store_ps(ap + 64,  a8); _mm256_store_ps(ap + 72,  a9); _mm256_store_ps(ap + 80,  aa); _mm256_store_ps(ap + 88,  ab);
        _mm256_store_ps(ap + 96,  ac); _mm256_store_ps(ap + 104, ad); _mm256_store_ps(ap + 112, ae); _mm256_store_ps(ap + 120, af);
    }
    if (r16n < r_cnt) {
        fg_mc_r8_strip16_fast_avx2(seg_pm, seg_s1, seg_s2, seg_base_f, seg_guard,
                                   t_act, u_act, pk_i64, seg_pk_base, cnt_m, inv_df, ffq0, bfmode,
                                   r8_fi + r16n, b_dfd + r16n, b_dhfdd + r16n,
                                   r8_fd + r16n, r8_hfdd + r16n, r_cnt - r16n, acc8 + r16n * 8, is_first);
    }
}

/* 2-phase 16-wide AVX-512 microkernel for Path B r1 (singletons, all_q_eq == 1, bit-identical):
 * replaces slow AVX2 vgatherdps with 16-wide Phase 1 + scalar-load gather Phase 2 (zero STLF stalls). */
VN_T512 static __attribute__((noinline)) void fg_mc_r1_strip16_fast_x512(
    const float *const *seg_pm, const float *seg_s1, const float *seg_s2,
    const float *seg_base_f, const float *seg_guard,
    const double *t_act, const double *u_act, const int64_t *pk_i64, const int64_t *seg_pk_base,
    int32_t cnt_m, double inv_df, double ffq0, int bfmode,
    const int32_t *r1_fi, const float *b_dfd, const float *b_dhfdd,
    const double *r1_fd, const double *r1_hfdd, int32_t r_cnt, float *acc1, int is_first) {
    union {
        int32_t  i32[16][16];
        uint64_t u64[16][8];
    } ix_u __attribute__((aligned(64)));
    const __m512i vabs = _mm512_set1_epi32(0x7FFFFFFF);
    float g_min = seg_guard[0];
    for (int32_t j = 1; j < cnt_m; j++) {
        if (seg_guard[j] < g_min) g_min = seg_guard[j];
    }
    const __m512 vguard = _mm512_set1_ps(g_min);
    const int32_t r16n = r_cnt & ~15;
    for (int32_t r = 0; r < r16n; r += 16) {
        __m512i vfi  = _mm512_loadu_si512((const void *)(r1_fi + r));
        __m512  vdfd = _mm512_loadu_ps(b_dfd + r);
        __m512  vdhf = (bfmode == 2) ? _mm512_loadu_ps(b_dhfdd + r) : _mm512_setzero_ps();
        __mmask16 any_near = 0;
        if (bfmode == 2) {
            for (int32_t j = 0; j < cnt_m; j++) {
                __m512 y   = _mm512_fmadd_ps(vdfd, _mm512_set1_ps(seg_s1[j]), _mm512_set1_ps(seg_base_f[j]));
                y          = _mm512_fmadd_ps(vdhf, _mm512_set1_ps(seg_s2[j]), y);
                __m512 rn  = _mm512_roundscale_ps(y, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
                __m512 dst = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(_mm512_sub_ps(y, rn)), vabs));
                any_near  |= _mm512_cmp_ps_mask(dst, vguard, _CMP_NLE_UQ);
                _mm512_store_si512((void *)ix_u.i32[j], _mm512_add_epi32(vfi, _mm512_cvttps_epi32(rn)));
            }
        } else {
            for (int32_t j = 0; j < cnt_m; j++) {
                __m512 y   = _mm512_fmadd_ps(vdfd, _mm512_set1_ps(seg_s1[j]), _mm512_set1_ps(seg_base_f[j]));
                __m512 rn  = _mm512_roundscale_ps(y, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
                __m512 dst = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(_mm512_sub_ps(y, rn)), vabs));
                any_near  |= _mm512_cmp_ps_mask(dst, vguard, _CMP_NLE_UQ);
                _mm512_store_si512((void *)ix_u.i32[j], _mm512_add_epi32(vfi, _mm512_cvttps_epi32(rn)));
            }
        }
        if (__builtin_expect(any_near != 0, 0)) {
            fg_fixup_strip16_x512(ix_u.i32, cnt_m, vdfd, vdhf, bfmode,
                                  seg_s1, seg_s2, seg_base_f, seg_guard,
                                  r1_fi + r, r1_fd + r, r1_hfdd + r,
                                  pk_i64, seg_pk_base, t_act, inv_df, u_act, ffq0);
        }
        __m512 s = is_first ? _mm512_setzero_ps() : _mm512_loadu_ps(acc1 + r);
        for (int32_t j = 0; j < cnt_m; j++) {
            s = _mm512_add_ps(s, vn_gather16_from_u64(seg_pm[j], ix_u.u64[j]));
        }
        _mm512_storeu_ps(acc1 + r, s);
    }
    if (r16n < r_cnt) {
        fg_mc_r1_strip16_fast_avx2(seg_pm, seg_s1, seg_s2, seg_base_f, seg_guard,
                                   t_act, u_act, pk_i64, seg_pk_base, cnt_m, inv_df, ffq0, bfmode,
                                   r1_fi + r16n, b_dfd + r16n, b_dhfdd + r16n,
                                   r1_fd + r16n, r1_hfdd + r16n, r_cnt - r16n, acc1 + r16n, is_first);
    }
}
#endif

/* Precompute per-segment centered-float fast-path metadata for one Path-B bucket.
 * Stores seg_base_f[m] = (float)(base_d - base_i_d) - 0.5f so round_nearest(y) == floor(x) and |y - rn(y)| == |frac(x) - 0.5|. */
static void fg_bucket_prep_fast(
    int32_t M_act, const float *const *seg_ptrs, size_t col_off, const double *t_act, const double *u_act,
    const int64_t *pk_i64, const uint8_t *inb_b, int64_t row_len, double inv_df, double ffq0,
    int bfmode, double fd_mid, double fd_rad, double hf_mid, double hf_rad,
    uint8_t *seg_fast, const float **seg_pm, int64_t *seg_pk_base,
    float *seg_base_f, float *seg_s1, float *seg_s2, float *seg_guard) {
    for (int32_t m = 0; m < M_act; m++) {
        if (!inb_b[m]) { seg_fast[m] = 0; continue; }
        double t = t_act[m], u = u_act[m];
        double s1_d = t * inv_df;
        double s2_d = (t * t) * inv_df;
        double max_shift = fd_rad * fabs(s1_d) + (bfmode == 2 ? hf_rad * fabs(s2_d) : 0.0);
        double base_d = (fd_mid * t + (hf_mid * t) * t) * inv_df - u + 0.5 + ffq0;
        double max_db = fabs(base_d) + max_shift + 2.0;
        double eps_d = 6.0e-7 * max_shift + 5.0e-6 + 2.0e-11 * max_db;
        if (eps_d < 2.0e-5) eps_d = 2.0e-5;
        if (isfinite(s1_d) && isfinite(s2_d) && isfinite(base_d) &&
            max_shift < 16384.0 && fabs(base_d) < 1e9 &&
            fabs(s1_d) < 1e30 && fabs(s2_d) < 1e30 &&
            fabs(fd_rad) < 1e30 && fabs(hf_rad) < 1e30 && eps_d < 0.05) {
            double base_i_d = floor(base_d);
            int64_t base_i = (int64_t)base_i_d;
            int64_t pk_base = pk_i64[m] + base_i;
            if (pk_base >= 0 && pk_base <= row_len) {
                seg_fast[m] = 1;
                seg_pm[m] = seg_ptrs[m] + col_off + pk_base;
                seg_pk_base[m] = pk_base;
                seg_base_f[m] = (float)(base_d - base_i_d) - 0.5f;
                seg_s1[m] = (float)s1_d;
                seg_s2[m] = (float)s2_d;
                seg_guard[m] = 0.5f - (float)eps_d;
                continue;
            }
        }
        seg_fast[m] = 0;
    }
}

/* Compute tight per-bucket in-bounds mask for segment range [0, M_act).
 * Also verifies pk_rel >= 0 && pk_rel < row_len so seg_ptrs[m] + pk_rel is strictly in-bounds. */
static void fg_bucket_inb(int32_t M_act, const double *t_act, const double *u_act, const int64_t *pk_i64,
                          int64_t row_len, double inv_df,
                          int32_t fi_lo, int32_t fi_hi, double fd_lo, double fd_hi,
                          double hfdd_lo, double hfdd_hi, int pad_hi, uint8_t *inb_out) {
    for (int32_t m = 0; m < M_act; m++) {
        double t = t_act[m], u = u_act[m];
        int64_t pk_rel = pk_i64[m];
        double fd_t_lo = (t >= 0.0) ? (fd_lo * t) : (fd_hi * t);
        double fd_t_hi = (t >= 0.0) ? (fd_hi * t) : (fd_lo * t);
        double fdd_t_lo = (hfdd_lo * t) * t;
        double fdd_t_hi = (hfdd_hi * t) * t;
        double db_lo = (fd_t_lo + fdd_t_lo) * inv_df - u + 0.5;
        double db_hi = (fd_t_hi + fdd_t_hi) * inv_df - u + 0.5;
        int ok = isfinite(db_lo) && isfinite(db_hi) &&
                 fabs(db_lo) < 1.0e9 && fabs(db_hi) < 1.0e9 &&
                 pk_rel >= 0 && pk_rel < row_len;
        int64_t idx_lo = ok ? (pk_rel + (int64_t)fi_lo + (int64_t)floor(db_lo) - 1) : -1;
        int64_t idx_hi = ok ? (pk_rel + (int64_t)fi_hi + (int64_t)ceil(db_hi) + 2) : row_len;
        inb_out[m] = (uint8_t)(ok && idx_lo >= 0 && idx_hi + (int64_t)pad_hi < row_len);
    }
}
typedef struct {
    double  fdd;
    double  fd;
    int32_t cid;
    int32_t col;
} fg_cls_ord;

static int fg_cmp_cls_ord(const void *pa, const void *pb) {
    const fg_cls_ord *a = (const fg_cls_ord *)pa;
    const fg_cls_ord *b = (const fg_cls_ord *)pb;
    if (a->col != b->col) return (a->col < b->col) ? -1 : 1;
    if (a->fdd < b->fdd) return -1;
    if (a->fdd > b->fdd) return 1;
    if (a->fd < b->fd) return -1;
    if (a->fd > b->fd) return 1;
    return (a->cid < b->cid) ? -1 : (a->cid > b->cid ? 1 : 0);
}
#endif

static int vn_mcfg_enabled(void) {
    static volatile int cached = -1;
    int v = cached;
    if (v < 0) {
        const char *e = getenv("VERNIER_MCFG");
        v = (e && e[0] == '0') ? 0 : 1;
        cached = v;
    }
    return v;
}

/* 1 while vn_incoh_direct_list runs the per-column path (multi-column residual list) (or the self-check reference) */
static _Thread_local int vn_mcfg_off = 0;
#ifdef VN_MCFG_SELFCHECK
#include <stdio.h>
#endif
vn_status vn_incoh_direct_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl,
                               float *stat, vn_counters *cnt);

/* Exactly vn_col_lookup_find's uniform-1D branch; *ok = 0 when u is outside the monotone (int32-safe) range. */
static inline int32_t mcfg_col_uni(const vn_col_lookup *lk, double fd_loc, int *ok) {
    double u = (fd_loc - lk->fd0) * lk->inv_dfd + 0.5;
    if (!(fabs(u) < 1.0e9)) {
        *ok = 0;
        return 0;
    }
    int32_t ci = (int32_t)floor(u);
    if (ci < 0) ci = 0;
    if (ci >= lk->n_col) ci = lk->n_col - 1;
    return ci;
}

/* Fused single- and multi-column FFT-grid list path (EXACT).
 * When lk == NULL (sp->n_col == 1): single-column path unchanged.
 * When lk != NULL (sp->n_col > 1): evaluates mcfg_col_uni once per unique (fd, fdd) class inside Pass 0+1, runs
 * all constant-column classes in ONE fg_incoh_direct_list call (grouping buckets/blocks by column with zero per-column
 * re-entry or pre/post template scatter), and routes only column-changing residual templates (~5%) to vn_incoh_direct_list. */
static __attribute__((noinline)) vn_status fg_incoh_direct_list(const vn_combine_spec *spec, const vn_segspectra *sp,
                                      const vn_templates *tpl, const vn_col_lookup *lk,
                                      const int32_t *act_s, int32_t M_act, int64_t row_len,
                                      size_t seg_stride, double inv_df, int use_avx2, float *stat) {
    const int64_t n = tpl->n;
    const int is_mcol = (lk != NULL);
    const int32_t n_col = is_mcol ? sp->n_col : 1;
    const size_t sp_stride = (size_t)sp->stride;
    if (n > 1048576 || row_len >= 1000000000ll || M_act <= 0) return VN_ENOTIMPL;
    double mcol_t0 = 0.0, mcol_t1 = 0.0;
    if (is_mcol) {
        if (n < 8 || n_col <= 1 || n_col > 65535 || !lk->col_fd || !lk->uniform_1d || lk->n_col != n_col)
            return VN_ENOTIMPL;
        mcol_t0 = sp->t_mid[act_s[0]];
        mcol_t1 = sp->t_mid[act_s[M_act - 1]];
        for (int32_t m = 0; m < M_act; m++) {
            const double t = sp->t_mid[act_s[m]];
            if (!isfinite(t)) return VN_ENOTIMPL;
            if (m > 0 && !(t >= sp->t_mid[act_s[m - 1]])) return VN_ENOTIMPL;
        }
        /* Fast O(1) sample check: bail out before Pass 0+1 hash grouping when >50% of templates change fd-column
         * across [mcol_t0, mcol_t1] (e.g. a3star multi-column child batches, which otherwise waste Pass 0+1 before
         * hitting the n_res * 2 > n check below). Exact: fallback path computes the identical statistic. */
        if (n >= 256) {
            const int64_t step = n >> 8;   /* up to ~256 evenly spaced samples */
            int32_t s_tot = 0, s_res = 0;
            for (int64_t i = 0; i < n; i += step) {
                double fdc = tpl->lam[1][i], fddc = tpl->lam[2][i];
                if (!isfinite(fdc) || !isfinite(fddc)) return VN_ENOTIMPL;
                int ok = 1;
                int32_t c0 = mcfg_col_uni(lk, fdc + fddc * mcol_t0, &ok);
                int32_t c1 = mcfg_col_uni(lk, fdc + fddc * mcol_t1, &ok);
                if (!ok) return VN_ENOTIMPL;
                if (c0 != c1) s_res++;
                s_tot++;
            }
            if (s_res * 2 > s_tot) return VN_ENOTIMPL;
        }
    }
    const double *f_arr = tpl->lam[0];
    const double *fd_arr = tpl->lam[1];
    const double *fdd_arr = tpl->lam[2];

    /* Persistent per-calling-thread scratch buffers (avoids mmap/page-fault overhead across batches). */
    static _Thread_local unsigned char *tls_buf = NULL;
    static _Thread_local size_t tls_cap = 0;
    static _Thread_local fg_ht_slot *tls_ht = NULL;
    static _Thread_local size_t tls_ht_cap = 0;
    static _Thread_local size_t tls_last_H = 4096;
    static _Thread_local unsigned char *tls_res_buf = NULL;
    static _Thread_local size_t tls_res_cap = 0;
    static _Thread_local unsigned char *tls_r1_buf = NULL;
    static _Thread_local size_t tls_r1_cap = 0;

    /* Adaptive L1D/L2-sized inline hash table: remember previous batch's H (zero rehashes on steady-state tiles!),
     * clamped to [4096, next_pow2(2*n)]. Storing (fd_bits, fdd_bits, cid) inline eliminates 2 extra cache misses per probe. */
    size_t H_max = 64;
    while (H_max < (size_t)(2 * n)) H_max <<= 1;
    size_t H = tls_last_H;
    if (H < 4096) H = 4096;
    if (H > H_max) H = H_max;
    if (H > tls_ht_cap) {
        fg_ht_slot *nht = (fg_ht_slot *)malloc(H * sizeof(fg_ht_slot));
        if (!nht) return VN_ENOMEM;
        for (size_t i = 0; i < H; i++) nht[i].cid = -1;
        free(tls_ht);
        tls_ht = nht;
        tls_ht_cap = H;
    }

    size_t sn = (size_t)n;
    size_t sm = (size_t)M_act;
    size_t sn8 = (sn / 5u + 16u);
    size_t sz_fi64 = (sn * sizeof(int64_t) + 63u) & ~(size_t)63u;
    size_t sz_i4n  = (sn * sizeof(int32_t) + 63u) & ~(size_t)63u;
    size_t sz_i4n1 = ((sn + 1u) * sizeof(int32_t) + 63u) & ~(size_t)63u;
    size_t sz_d8n  = (sn * sizeof(double) + 63u) & ~(size_t)63u;
    size_t sz_u1n  = (sn * sizeof(uint8_t) + 63u) & ~(size_t)63u;
    size_t sz_u2n  = (sn * sizeof(uint16_t) + 63u) & ~(size_t)63u;
    size_t sz_r8_i4 = (sn8 * sizeof(int32_t) + 63u) & ~(size_t)63u;
    size_t sz_r8_d8 = (sn8 * sizeof(double) + 63u) & ~(size_t)63u;
    size_t sz_r8_o  = (sn8 * 8u * sizeof(int32_t) + 63u) & ~(size_t)63u;
    size_t sz_r8_u1 = (sn8 * sizeof(uint8_t) + 63u) & ~(size_t)63u;
    size_t sz_r8_u2 = (sn8 * sizeof(uint16_t) + 63u) & ~(size_t)63u;
    size_t sz_pm   = (sm * sizeof(float *) + 63u) & ~(size_t)63u;
    size_t sz_d8m  = (sm * sizeof(double) + 63u) & ~(size_t)63u;
    size_t sz_i8m  = (sm * sizeof(int64_t) + 63u) & ~(size_t)63u;
    size_t sz_i4m  = (sm * sizeof(int32_t) + 63u) & ~(size_t)63u;
    size_t sz_u1m  = (sm * sizeof(uint8_t) + 63u) & ~(size_t)63u;
    size_t need = sz_fi64
                  + 7u * sz_i4n + 2u * sz_i4n1 + 2u * sz_d8n
                  + 2u * sz_i4n + 4u * sz_d8n + 4u * sz_i4n + sz_u1n + 2u * sz_u2n
                  + 2u * (sz_r8_i4 + 2u * sz_r8_d8 + sz_r8_o + sz_r8_u1) + sz_r8_u2
                  + sz_pm + 2u * sz_d8m + sz_i8m + sz_i4m + 2u * sz_u1m;
    if (need > tls_cap) {
        unsigned char *nb = (unsigned char *)malloc(need + 64u);
        if (!nb) return VN_ENOMEM;
        free(tls_buf);
        tls_buf = nb;
        tls_cap = need;
    }
    uintptr_t p_cur = ((uintptr_t)tls_buf + 63u) & ~(uintptr_t)63u;
    int64_t *fi_raw   = (int64_t *)p_cur; p_cur += sz_fi64;
    int32_t *fq_raw   = (int32_t *)p_cur; p_cur += sz_i4n;
    int32_t *item_cid = (int32_t *)p_cur; p_cur += sz_i4n;
    int32_t *cls_cnt  = (int32_t *)p_cur; p_cur += sz_i4n;
    int32_t *touched  = (int32_t *)p_cur; p_cur += sz_i4n;
    int32_t *ord_idx  = (int32_t *)p_cur; p_cur += sz_i4n;
    int32_t *ord_foff = (int32_t *)p_cur; p_cur += sz_i4n;
    int32_t *cls_col  = (int32_t *)p_cur; p_cur += sz_i4n;
    int32_t *ord_fq   = (int32_t *)p_cur; p_cur += sz_i4n1;
    int32_t *cls_off  = (int32_t *)p_cur; p_cur += sz_i4n1;
    double  *cls_fd   = (double  *)p_cur; p_cur += sz_d8n;
    double  *cls_fdd  = (double  *)p_cur; p_cur += sz_d8n;
    /* Path B scratch slices (non-overlapping for zero-memcpy pointer-swapped bucketing). */
    int32_t *r4_fi    = (int32_t *)p_cur; p_cur += sz_i4n;
    int32_t *r1_fi    = (int32_t *)p_cur; p_cur += sz_i4n;
    double  *r4_fd    = (double  *)p_cur; p_cur += sz_d8n;
    double  *r4_hfdd  = (double  *)p_cur; p_cur += sz_d8n;
    double  *r1_fd    = (double  *)p_cur; p_cur += sz_d8n;
    double  *r1_hfdd  = (double  *)p_cur; p_cur += sz_d8n;
    int32_t *r4_out   = (int32_t *)p_cur; p_cur += 2u * sz_i4n;
    int32_t *r1_out   = (int32_t *)p_cur; p_cur += sz_i4n;
    int32_t *r1_fq    = (int32_t *)p_cur; p_cur += sz_i4n;
    uint8_t *r4_len   = (uint8_t *)p_cur; p_cur += sz_u1n;
    uint16_t *r4_col  = (uint16_t *)p_cur; p_cur += sz_u2n;
    uint16_t *r1_col  = (uint16_t *)p_cur; p_cur += sz_u2n;
    int32_t *r8_fi    = (int32_t *)p_cur; p_cur += sz_r8_i4;
    double  *r8_fd    = (double  *)p_cur; p_cur += sz_r8_d8;
    double  *r8_hfdd  = (double  *)p_cur; p_cur += sz_r8_d8;
    int32_t *r8_out   = (int32_t *)p_cur; p_cur += sz_r8_o;
    uint8_t *r8_len   = (uint8_t *)p_cur; p_cur += sz_r8_u1;
    uint16_t *r8_col  = (uint16_t *)p_cur; p_cur += sz_r8_u2;
    int32_t *t8_fi    = (int32_t *)p_cur; p_cur += sz_r8_i4;
    double  *t8_fd    = (double  *)p_cur; p_cur += sz_r8_d8;
    double  *t8_hfdd  = (double  *)p_cur; p_cur += sz_r8_d8;
    int32_t *t8_out   = (int32_t *)p_cur; p_cur += sz_r8_o;
    uint8_t *t8_len   = (uint8_t *)p_cur; p_cur += sz_r8_u1;
    const float **seg_ptrs = (const float **)p_cur; p_cur += sz_pm;
    double  *t_act    = (double  *)p_cur; p_cur += sz_d8m;
    double  *u_act    = (double  *)p_cur; p_cur += sz_d8m;
    int64_t *pk_i64   = (int64_t *)p_cur;

    /* Pass 0 + Pass 1 fused: split f * inv_df (reusing prev_f on 99%+ identical-f runs!), gather ranges,
     * and group by canonical (fd, fdd) using an L1D-resident adaptive open-addressed hash table. */
    if (!isfinite(f_arr[0])) return VN_ENOTIMPL;
    double prev_f = f_arr[0];
    int64_t prev_fi = 0;
    int32_t prev_fq = 0;
    nonint_split_f(prev_f * inv_df, &prev_fi, &prev_fq);
    int64_t fmin_i = prev_fi, fmax_i = prev_fi;
    int32_t fq0_i = prev_fq;
    int all_q_eq = 1;
    int all_fdd_zero = 1;
    int f_monotone = 1;
    int have_const_rng = 0;
    double fd_min = 0.0, fd_max = 0.0;
    double fdd_min = 0.0, fdd_max = 0.0;
    int64_t n_res = 0;
    int32_t n_cls_const = 0;

    fg_ht_slot *ht = tls_ht;
    size_t mask = H - 1u;
    int32_t n_cls = 0;
    for (int64_t i = 0; i < n; i++) {
        if (i + 16 < n) {
            uint64_t fdp_b  = fg_canon_bits(fd_arr[i + 16]);
            uint64_t fddp_b = fg_canon_bits(fdd_arr[i + 16]);
            __builtin_prefetch(&ht[fg_hash_bits(fdp_b, fddp_b) & mask], 0, 1);
        }
        double fv = f_arr[i];
        int64_t fi;
        int32_t fq;
        if (__builtin_expect(fv == prev_f, 1)) {
            fi = prev_fi;
            fq = prev_fq;
        } else {
            if (!isfinite(fv)) {
                for (int32_t c = 0; c < n_cls; c++) ht[touched[c]].cid = -1;
                return VN_ENOTIMPL;
            }
            nonint_split_f(fv * inv_df, &fi, &fq);
            if (fi < fmin_i) fmin_i = fi;
            if (fi > fmax_i) fmax_i = fi;
            if (fq != fq0_i) all_q_eq = 0;
            if (fi < prev_fi) f_monotone = 0;
            prev_f = fv;
            prev_fi = fi;
            prev_fq = fq;
        }
        fi_raw[i] = fi;
        fq_raw[i] = fq;

        double fd_raw = fd_arr[i], fdd_raw = fdd_arr[i];
        uint64_t fd_b  = fg_canon_bits(fd_raw);
        uint64_t fdd_b = fg_canon_bits(fdd_raw);
        if (__builtin_expect(((fd_b & 0x7ff0000000000000ULL) == 0x7ff0000000000000ULL) ||
                             ((fdd_b & 0x7ff0000000000000ULL) == 0x7ff0000000000000ULL), 0)) {
            for (int32_t c = 0; c < n_cls; c++) ht[touched[c]].cid = -1;
            return VN_ENOTIMPL;
        }

        size_t slot = (size_t)(fg_hash_bits(fd_b, fdd_b) & mask);
        int32_t cid;
        for (;;) {
            fg_ht_slot *st = &ht[slot];
            int32_t cur = st->cid;
            if (cur < 0) {
                double fd_c  = (fd_b == 0ULL) ? 0.0 : fd_raw;
                double fdd_c = (fdd_b == 0ULL) ? 0.0 : fdd_raw;
                int32_t c_col = 0;
                if (is_mcol) {
                    int ok = 1;
                    int32_t c0 = mcfg_col_uni(lk, fd_c + fdd_c * mcol_t0, &ok);
                    int32_t c1 = mcfg_col_uni(lk, fd_c + fdd_c * mcol_t1, &ok);
                    if (!ok) {
                        for (int32_t c = 0; c < n_cls; c++) ht[touched[c]].cid = -1;
                        return VN_ENOTIMPL;
                    }
                    c_col = (c0 == c1) ? c0 : -1;
                }
                cid = n_cls++;
                st->fd_bits = fd_b;
                st->fdd_bits = fdd_b;
                st->cid = cid;
                touched[cid] = (int32_t)slot;
                cls_fd[cid]  = fd_c;
                cls_fdd[cid] = fdd_c;
                cls_col[cid] = c_col;
                cls_cnt[cid] = 1;
                if (c_col >= 0) {
                    n_cls_const++;
                    if (!have_const_rng) {
                        fd_min = fd_max = fd_c;
                        fdd_min = fdd_max = fdd_c;
                        have_const_rng = 1;
                    } else {
                        if (fd_c < fd_min) fd_min = fd_c;
                        if (fd_c > fd_max) fd_max = fd_c;
                        if (fdd_c < fdd_min) fdd_min = fdd_c;
                        if (fdd_c > fdd_max) fdd_max = fdd_c;
                    }
                    if (fdd_b != 0ULL) all_fdd_zero = 0;
                } else {
                    n_res++;
                    if (n_res * 2 > n) {
                        for (int32_t c = 0; c < n_cls; c++) ht[touched[c]].cid = -1;
                        return VN_ENOTIMPL;
                    }
                }
                if (__builtin_expect((size_t)n_cls * 2u >= H, 0)) {
                    for (int32_t c = 0; c < n_cls; c++) ht[touched[c]].cid = -1;
                    size_t H_new = H << 1;
                    if (H_new > tls_ht_cap) {
                        fg_ht_slot *nht = (fg_ht_slot *)malloc(H_new * sizeof(fg_ht_slot));
                        if (!nht) return VN_ENOMEM;
                        for (size_t k = 0; k < H_new; k++) nht[k].cid = -1;
                        free(tls_ht);
                        tls_ht = nht;
                        tls_ht_cap = H_new;
                        ht = nht;
                    }
                    H = H_new;
                    mask = H - 1u;
                    for (int32_t c = 0; c < n_cls; c++) {
                        uint64_t cb1 = fg_canon_bits(cls_fd[c]);
                        uint64_t cb2 = fg_canon_bits(cls_fdd[c]);
                        size_t s2 = (size_t)(fg_hash_bits(cb1, cb2) & mask);
                        while (ht[s2].cid >= 0) s2 = (s2 + 1u) & mask;
                        ht[s2].fd_bits = cb1;
                        ht[s2].fdd_bits = cb2;
                        ht[s2].cid = c;
                        touched[c] = (int32_t)s2;
                    }
                }
                break;
            }
            if (st->fd_bits == fd_b && st->fdd_bits == fdd_b) {
                cid = cur;
                cls_cnt[cid]++;
                if (is_mcol && cls_col[cid] < 0) {
                    n_res++;
                    if (n_res * 2 > n) {
                        for (int32_t c = 0; c < n_cls; c++) ht[touched[c]].cid = -1;
                        return VN_ENOTIMPL;
                    }
                }
                break;
            }
            slot = (slot + 1u) & mask;
        }
        item_cid[i] = cid;
    }
    for (int32_t c = 0; c < n_cls; c++) ht[touched[c]].cid = -1;
    {
        size_t H_fit = 4096;
        while (H_fit < (size_t)(2 * n_cls + 16)) H_fit <<= 1;
        tls_last_H = H_fit;
    }

    if (is_mcol && n_res * 2 > n) return VN_ENOTIMPL;
    const int64_t n_const = n - n_res;
    if (!have_const_rng || n_const <= 0 || !(fd_max - fd_min >= 0.0) || !(fdd_max - fdd_min >= 0.0) ||
        fmax_i < fmin_i || (fmax_i - fmin_i) >= 1000000000ll) {
        return VN_ENOTIMPL;
    }

    /* Residual buffer (only for column-changing templates when is_mcol && n_res > 0; ~5% on ss_chain). */
    double *res_f = NULL, *res_fd = NULL, *res_fdd = NULL;
    float *res_stat = NULL;
    int32_t *res_idx = NULL;
    if (is_mcol && n_res > 0) {
        size_t sr = (size_t)n_res;
        size_t sz_rd = (sr * sizeof(double) + 63u) & ~(size_t)63u;
        size_t sz_rf = (sr * sizeof(float) + 63u) & ~(size_t)63u;
        size_t sz_ri = (sr * sizeof(int32_t) + 63u) & ~(size_t)63u;
        size_t rneed = 3u * sz_rd + sz_rf + sz_ri;
        if (rneed > tls_res_cap) {
            unsigned char *nr = (unsigned char *)malloc(rneed + 64u);
            if (!nr) return VN_ENOMEM;
            free(tls_res_buf);
            tls_res_buf = nr;
            tls_res_cap = rneed;
        }
        uintptr_t rp = ((uintptr_t)tls_res_buf + 63u) & ~(uintptr_t)63u;
        res_f    = (double  *)rp; rp += sz_rd;
        res_fd   = (double  *)rp; rp += sz_rd;
        res_fdd  = (double  *)rp; rp += sz_rd;
        res_stat = (float   *)rp; rp += sz_rf;
        res_idx  = (int32_t *)rp;
    }

    /* Pass 2: counting-sort scatter into contiguous constant-column classes (preserves ascending f order!). */
    cls_off[0] = 0;
    for (int32_t c = 0; c < n_cls; c++) {
        int32_t add = (is_mcol && cls_col[c] < 0) ? 0 : cls_cnt[c];
        cls_off[c + 1] = cls_off[c] + add;
        cls_cnt[c] = cls_off[c];
    }
    int64_t res_w = 0;
    if (all_q_eq) {
        if (!is_mcol || n_res == 0) {
            for (int64_t i = 0; i < n; i++) {
                int32_t pos = cls_cnt[item_cid[i]]++;
                ord_idx[pos] = (int32_t)i;
                ord_foff[pos] = (int32_t)(fi_raw[i] - fmin_i);
            }
        } else {
            for (int64_t i = 0; i < n; i++) {
                int32_t cid = item_cid[i];
                if (cls_col[cid] < 0) {
                    res_f[res_w] = f_arr[i];
                    res_fd[res_w] = fd_arr[i];
                    res_fdd[res_w] = fdd_arr[i];
                    res_idx[res_w] = (int32_t)i;
                    res_w++;
                } else {
                    int32_t pos = cls_cnt[cid]++;
                    ord_idx[pos] = (int32_t)i;
                    ord_foff[pos] = (int32_t)(fi_raw[i] - fmin_i);
                }
            }
        }
    } else {
        if (!is_mcol || n_res == 0) {
            for (int64_t i = 0; i < n; i++) {
                int32_t pos = cls_cnt[item_cid[i]]++;
                ord_idx[pos] = (int32_t)i;
                ord_foff[pos] = (int32_t)(fi_raw[i] - fmin_i);
                ord_fq[pos] = fq_raw[i];
            }
        } else {
            for (int64_t i = 0; i < n; i++) {
                int32_t cid = item_cid[i];
                if (cls_col[cid] < 0) {
                    res_f[res_w] = f_arr[i];
                    res_fd[res_w] = fd_arr[i];
                    res_fdd[res_w] = fdd_arr[i];
                    res_idx[res_w] = (int32_t)i;
                    res_w++;
                } else {
                    int32_t pos = cls_cnt[cid]++;
                    ord_idx[pos] = (int32_t)i;
                    ord_foff[pos] = (int32_t)(fi_raw[i] - fmin_i);
                    ord_fq[pos] = fq_raw[i];
                }
            }
        }
    }

    /* Segment metadata: column 0 base; multi-column buckets/classes add (size_t)col * sp_stride. */
    const int64_t pad_b = (int64_t)sp->pad_bins;
    for (int32_t m = 0; m < M_act; m++) {
        int32_t s = act_s[m];
        double t = sp->t_mid[s];
        double u = sp->subbin_u ? sp->subbin_u[s] : 0.0;
        int64_t k0s = sp->k0 ? sp->k0[s] : 0;
        seg_ptrs[m] = sp->data + (size_t)s * seg_stride;
        t_act[m] = t;
        u_act[m] = u;
        int64_t pk_rel = fmin_i + pad_b - k0s;
        pk_i64[m] = pk_rel;
    }

    const double ffq0 = (double)fq0_i * (1.0 / VN_FRAC_SCALE);
    int max_threads = 1;
#ifdef _OPENMP
    max_threads = omp_get_max_threads();
    if (max_threads < 1) max_threads = 1;
#endif
    vn_status body_st = VN_OK;
    int body_done = 0;

#if VN_COMB_AVX2
    /* ========================================================================================
     * PATH A: L1D/L2 cache-tiled segment-strip-outer + frequency-chunked class-centric kernel
     *         (mean_cl >= 8 -> e1100_jagged, e1200, e1300, g1e12, g1e12p5, h_e1600_fix).
     * ======================================================================================== */
    const int32_t pa_fspan = (int32_t)(fmax_i - fmin_i);
    const int32_t pa_fchunk = (pa_fspan >= 4096) ? 4096 : (pa_fspan + 1);
    const int32_t pa_nchunks = (pa_fspan / pa_fchunk) + 1;
    const int pa_dense = ((int64_t)n_cls_const * 8 * (int64_t)pa_nchunks <= n_const);
    if (use_avx2 && pa_dense && all_q_eq && M_act >= 16 && n_cls_const >= 8) {
        /* Sort classes by (col, fdd, fd) so consecutive classes share column and adjacent spectrum cache lines. */
        fg_cls_ord *c_ord = (fg_cls_ord *)r4_fd; /* dead scratch slice of >= n doubles; n_cls_const <= n_const/8 */
        int32_t cw = 0;
        for (int32_t c = 0; c < n_cls; c++) {
            if (is_mcol && cls_col[c] < 0) continue;
            c_ord[cw].col = is_mcol ? cls_col[c] : 0;
            c_ord[cw].fdd = cls_fdd[c];
            c_ord[cw].fd  = cls_fd[c];
            c_ord[cw].cid = c;
            cw++;
            if (!f_monotone) {
                int32_t a = cls_off[c], b = cls_off[c + 1];
                if (b - a > 1) fg_sort_class_by_foff(ord_foff + a, NULL, ord_idx + a, b - a);
            }
        }
        qsort(c_ord, (size_t)n_cls_const, sizeof *c_ord, fg_cmp_cls_ord);

        const int32_t fspan = (int32_t)(fmax_i - fmin_i);
        const int32_t F_CHUNK = (fspan >= 4096) ? 4096 : (fspan + 1);
        const int32_t n_chunks = (fspan / F_CHUNK) + 1;

        int n_thr = (n_cls_const < max_threads) ? n_cls_const : max_threads;
        if (n_thr < 1) n_thr = 1;
        int oom = 0;

        #pragma omp parallel num_threads(n_thr) if (n_thr > 1)
        {
            vn_prec_thread_init();
            int tid = 0;
#ifdef _OPENMP
            tid = omp_get_thread_num();
#endif
            int nt_team = 1;
#ifdef _OPENMP
            nt_team = omp_get_num_threads();   /* nested region: the team may be smaller than n_thr */
#endif
            int32_t ci_lo = (int32_t)(((int64_t)n_cls_const * tid) / nt_team);
            int32_t ci_hi = (int32_t)(((int64_t)n_cls_const * (tid + 1)) / nt_team);
            int32_t my_cls = ci_hi - ci_lo;
            int64_t my_tpl = 0;
            for (int32_t ci = ci_lo; ci < ci_hi; ci++) {
                int32_t c = c_ord[ci].cid;
                my_tpl += (int64_t)(cls_off[c + 1] - cls_off[c]);
            }

            if (my_cls > 0 && my_tpl > 0) {
                /* Persistent per-thread Path-A buffers (zero per-batch malloc/free!). */
                static _Thread_local unsigned char *pa_buf = NULL;
                static _Thread_local size_t pa_cap = 0;
                size_t st = (size_t)my_tpl;
                size_t sc = (size_t)my_cls;
                size_t sz_cur  = (sc * sizeof(int32_t) + 63u) & ~(size_t)63u;
                size_t sz_c1   = ((sc + 1u) * sizeof(int32_t) + 63u) & ~(size_t)63u;
                size_t sz_r8o  = ((st / 8u + 16u) * sizeof(int32_t) + 63u) & ~(size_t)63u;
                size_t sz_r8x  = ((st + 16u) * sizeof(int32_t) + 63u) & ~(size_t)63u;
                size_t sz_a8   = ((st + 16u) * sizeof(float) + 63u) & ~(size_t)63u;
                size_t sz_r4o  = ((st / 2u + 16u) * sizeof(int32_t) + 63u) & ~(size_t)63u;
                size_t sz_r4x  = ((st * 2u + 32u) * sizeof(int32_t) + 63u) & ~(size_t)63u;
                size_t sz_r4l  = ((st / 2u + 16u) * sizeof(uint8_t) + 63u) & ~(size_t)63u;
                size_t sz_a4   = ((st * 2u + 32u) * sizeof(float) + 63u) & ~(size_t)63u;
                size_t sz_r1o  = ((st + 16u) * sizeof(int32_t) + 63u) & ~(size_t)63u;
                size_t sz_a1   = ((st + 16u) * sizeof(float) + 63u) & ~(size_t)63u;
                size_t need_pa = 3u * sz_cur + 3u * sz_c1
                                 + sz_r8o + sz_r8x + sz_a8
                                 + sz_r4o + sz_r4x + sz_r4l + sz_a4
                                 + 2u * sz_r1o + sz_a1;
                if (need_pa > pa_cap) {
                    unsigned char *np = (unsigned char *)malloc(need_pa + 64u);
                    if (np) { free(pa_buf); pa_buf = np; pa_cap = need_pa; }
                }
                if (need_pa > pa_cap) {
                    #pragma omp atomic write
                    oom = 1;
                } else {
                    uintptr_t pp = ((uintptr_t)pa_buf + 63u) & ~(uintptr_t)63u;
                    int32_t *c_pos     = (int32_t *)pp; pp += sz_cur;
                    int32_t *c_fomin   = (int32_t *)pp; pp += sz_cur;
                    int32_t *c_maxsafe = (int32_t *)pp; pp += sz_cur;
                    int32_t *c_r8_off  = (int32_t *)pp; pp += sz_c1;
                    int32_t *c_r4_off  = (int32_t *)pp; pp += sz_c1;
                    int32_t *c_r1_off  = (int32_t *)pp; pp += sz_c1;
                    int32_t *pa_r8_off = (int32_t *)pp; pp += sz_r8o;
                    int32_t *pa_r8_out = (int32_t *)pp; pp += sz_r8x;
                    float   *pa_acc8   = (float   *)pp; pp += sz_a8;
                    int32_t *pa_r4_off = (int32_t *)pp; pp += sz_r4o;
                    int32_t *pa_r4_out = (int32_t *)pp; pp += sz_r4x;
                    uint8_t *pa_r4_len = (uint8_t *)pp; pp += sz_r4l;
                    float   *pa_acc4   = (float   *)pp; pp += sz_a4;
                    int32_t *pa_r1_off = (int32_t *)pp; pp += sz_r1o;
                    int32_t *pa_r1_out = (int32_t *)pp; pp += sz_r1o;
                    float   *pa_acc1   = (float   *)pp;

                    for (int32_t li = 0; li < my_cls; li++) c_pos[li] = cls_off[c_ord[ci_lo + li].cid];

                    for (int32_t ch = 0; ch < n_chunks; ch++) {
                        int32_t fo_lim = (ch + 1 < n_chunks) ? ((ch + 1) * F_CHUNK) : (fspan + 1);
                        int32_t n_r8_tot = 0, n_r4_tot = 0, n_r1_tot = 0;
                        c_r8_off[0] = 0; c_r4_off[0] = 0; c_r1_off[0] = 0;
                        for (int32_t li = 0; li < my_cls; li++) {
                            int32_t c = c_ord[ci_lo + li].cid;
                            int32_t b_end = cls_off[c + 1];
                            int32_t p0 = c_pos[li];
                            int32_t p1 = p0;
                            while (p1 < b_end && ord_foff[p1] < fo_lim) p1++;
                            c_pos[li] = p1;
                            int32_t clen = p1 - p0;
                            if (clen <= 0) {
                                c_fomin[li] = 0; c_maxsafe[li] = -1;
                                c_r8_off[li + 1] = n_r8_tot;
                                c_r4_off[li + 1] = n_r4_tot;
                                c_r1_off[li + 1] = n_r1_tot;
                                continue;
                            }
                            const int32_t *fo = ord_foff + p0;
                            const int32_t *ix = ord_idx + p0;
                            int32_t fo0 = fo[0];
                            int32_t max_safe = 0;
                            int32_t j = 0;
                            while (j < clen) {
                                int32_t o = fo[j] - fo0;
                                int32_t run = 1;
                                while (j + run < clen && (fo[j + run] - fo0) == o + run) run++;
                                int32_t p = 0;
                                while (p + 8 <= run) {
                                    pa_r8_off[n_r8_tot] = o + p;
                                    for (int l = 0; l < 8; l++) pa_r8_out[n_r8_tot * 8 + l] = ix[j + p + l];
                                    if (o + p + 7 > max_safe) max_safe = o + p + 7;
                                    n_r8_tot++;
                                    p += 8;
                                }
                                while (p + 2 <= run) {
                                    int32_t take = (run - p >= 4) ? 4 : (run - p);
                                    pa_r4_off[n_r4_tot] = o + p;
                                    pa_r4_len[n_r4_tot] = (uint8_t)take;
                                    for (int l = 0; l < take; l++) pa_r4_out[n_r4_tot * 4 + l] = ix[j + p + l];
                                    if (o + p + 3 > max_safe) max_safe = o + p + 3;
                                    n_r4_tot++;
                                    p += take;
                                }
                                while (p < run) {
                                    pa_r1_off[n_r1_tot] = o + p;
                                    pa_r1_out[n_r1_tot] = ix[j + p];
                                    if (o + p > max_safe) max_safe = o + p;
                                    n_r1_tot++;
                                    p++;
                                }
                                j += run;
                            }
                            c_fomin[li] = fo0;
                            c_maxsafe[li] = max_safe;
                            c_r8_off[li + 1] = n_r8_tot;
                            c_r4_off[li + 1] = n_r4_tot;
                            c_r1_off[li + 1] = n_r1_tot;
                        }
                        if (n_r8_tot == 0 && n_r4_tot == 0 && n_r1_tot == 0) continue;

                        /* Segment-strip outer (M_STRIP = 8) + 8-class vectorized centered-float exact-guarded seg_off:
                         * 8 segments x chunk_span stays L1D/L2-resident across all classes with unrolled m8 microkernels! */
                        const __m256 vsign = _mm256_set1_ps(-0.0f);
                        for (int32_t m0 = 0; m0 < M_act; m0 += 8) {
                            int32_t cnt_m = (M_act - m0 < 8) ? (M_act - m0) : 8;
                            int is_first = (m0 == 0);
                            for (int32_t li0 = 0; li0 < my_cls; ) {
                                const int32_t col0 = c_ord[ci_lo + li0].col;
                                const size_t col_off = is_mcol ? (size_t)col0 * sp_stride : (size_t)0;
                                int32_t blk = 1;
                                while (blk < 8 && li0 + blk < my_cls && c_ord[ci_lo + li0 + blk].col == col0) blk++;
                                int any_act = 0;
                                double fd8[8], hf8[8];
                                int32_t fo8[8] __attribute__((aligned(32)));
                                double fd_lo = 0.0, fd_hi = 0.0, hf_lo = 0.0, hf_hi = 0.0;
                                for (int32_t b = 0; b < blk; b++) {
                                    int32_t li = li0 + b;
                                    int act = (c_maxsafe[li] >= 0);
                                    double fdv = c_ord[ci_lo + li].fd;
                                    double hfv = 0.5 * c_ord[ci_lo + li].fdd;
                                    fd8[b] = fdv;
                                    hf8[b] = hfv;
                                    fo8[b] = c_fomin[li];
                                    if (act) {
                                        if (!any_act) { fd_lo = fd_hi = fdv; hf_lo = hf_hi = hfv; }
                                        else {
                                            if (fdv < fd_lo) fd_lo = fdv;
                                            if (fdv > fd_hi) fd_hi = fdv;
                                            if (hfv < hf_lo) hf_lo = hfv;
                                            if (hfv > hf_hi) hf_hi = hfv;
                                        }
                                        any_act = 1;
                                    }
                                }
                                if (!any_act) { li0 += blk; continue; }
                                for (int32_t b = blk; b < 8; b++) { fd8[b] = fd_lo; hf8[b] = hf_lo; fo8[b] = 0; }

                                double fd_mid = 0.5 * (fd_lo + fd_hi), fd_rad = 0.5 * (fd_hi - fd_lo);
                                double hf_mid = 0.5 * (hf_lo + hf_hi), hf_rad = 0.5 * (hf_hi - hf_lo);
                                int bfmode = (hf_rad > 0.0) ? 2 : (hf_mid != 0.0 ? 1 : 0);
                                float dfd8[8] __attribute__((aligned(32)));
                                float dhf8[8] __attribute__((aligned(32)));
                                for (int b = 0; b < 8; b++) {
                                    dfd8[b] = (float)(fd8[b] - fd_mid);
                                    dhf8[b] = (float)(hf8[b] - hf_mid);
                                }
                                __m256  vdfd = _mm256_load_ps(dfd8);
                                __m256  vdhf = (bfmode == 2) ? _mm256_load_ps(dhf8) : _mm256_setzero_ps();
                                __m256i vfo  = _mm256_load_si256((const __m256i *)fo8);

                                int64_t seg_off_blk[8][8];
                                for (int32_t r = 0; r < cnt_m; r++) {
                                    int32_t m = m0 + r;
                                    double t = t_act[m], u = u_act[m];
                                    double s1_d = t * inv_df;
                                    double s2_d = (t * t) * inv_df;
                                    double max_shift = fd_rad * fabs(s1_d) + (bfmode == 2 ? hf_rad * fabs(s2_d) : 0.0);
                                    double base_d = (fd_mid * t + (hf_mid * t) * t) * inv_df - u + 0.5 + ffq0;
                                    double max_db = fabs(base_d) + max_shift + 2.0;
                                    double eps_d = 6.0e-7 * max_shift + 5.0e-6 + 2.0e-11 * max_db;
                                    if (eps_d < 2.0e-5) eps_d = 2.0e-5;
                                    if (isfinite(s1_d) && isfinite(s2_d) && isfinite(base_d) &&
                                        max_shift < 16384.0 && fabs(base_d) < 1e9 &&
                                        fabs(s1_d) < 1e30 && fabs(s2_d) < 1e30 &&
                                        fabs(fd_rad) < 1e30 && fabs(hf_rad) < 1e30 && eps_d < 0.05) {
                                        double base_i_d = floor(base_d);
                                        int64_t pk_base = pk_i64[m] + (int64_t)base_i_d;
                                        float base_f = (float)(base_d - base_i_d) - 0.5f;
                                        __m256 y = _mm256_fmadd_ps(vdfd, _mm256_set1_ps((float)s1_d), _mm256_set1_ps(base_f));
                                        if (bfmode == 2) y = _mm256_fmadd_ps(vdhf, _mm256_set1_ps((float)s2_d), y);
                                        __m256 rn = _mm256_round_ps(y, _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
                                        __m256 dist = _mm256_andnot_ps(vsign, _mm256_sub_ps(y, rn));
                                        int near = _mm256_movemask_ps(_mm256_cmp_ps(dist, _mm256_set1_ps(0.5f - (float)eps_d), _CMP_NLE_UQ));
                                        __m256i vrel = _mm256_add_epi32(vfo, _mm256_cvttps_epi32(rn));
                                        int32_t rel8[8] __attribute__((aligned(32)));
                                        _mm256_store_si256((__m256i *)rel8, vrel);
                                        for (int32_t b = 0; b < blk; b++) seg_off_blk[b][r] = pk_base + (int64_t)rel8[b];
                                        if (__builtin_expect(near != 0, 0)) {
                                            uint32_t nm = (uint32_t)near & ((1u << blk) - 1u);
                                            while (nm) {
                                                int b = __builtin_ctz(nm);
                                                nm &= nm - 1u;
                                                seg_off_blk[b][r] = fg_seg_idx_exact_scalar(
                                                    fo8[b], pk_i64[m], fd8[b], hf8[b], t, inv_df, u, ffq0);
                                            }
                                        }
                                    } else {
                                        for (int32_t b = 0; b < blk; b++) {
                                            seg_off_blk[b][r] = fg_seg_idx_exact_scalar(
                                                fo8[b], pk_i64[m], fd8[b], hf8[b], t, inv_df, u, ffq0);
                                        }
                                    }
                                }

                                for (int32_t b = 0; b < blk; b++) {
                                    int32_t li = li0 + b;
                                    int32_t r8a = c_r8_off[li], n_r8 = c_r8_off[li + 1] - r8a;
                                    int32_t r4a = c_r4_off[li], n_r4 = c_r4_off[li + 1] - r4a;
                                    int32_t r1a = c_r1_off[li], n_r1 = c_r1_off[li + 1] - r1a;
                                    if ((n_r8 | n_r4 | n_r1) == 0) continue;
                                    int32_t max_safe = c_maxsafe[li];
                                    const int64_t *so = seg_off_blk[b];
                                    int ok8 = (cnt_m == 8);
                                    if (ok8) {
                                        for (int r = 0; r < 8; r++) {
                                            if (so[r] < 0 || so[r] + (int64_t)max_safe >= row_len) { ok8 = 0; break; }
                                        }
                                    }
                                    if (ok8) {
                                        const float *p8[8];
                                        for (int r = 0; r < 8; r++) p8[r] = seg_ptrs[m0 + r] + col_off + so[r];
                                        if (n_r8 > 0) fg_cls_r8_m8_accum(p8, pa_r8_off + r8a, n_r8, pa_acc8 + r8a * 8, is_first);
                                        if (n_r4 > 0) fg_cls_r4_m8_accum(p8, pa_r4_off + r4a, n_r4, pa_acc4 + r4a * 4, is_first);
                                        if (n_r1 > 0) {
                                            const int32_t *ro1 = pa_r1_off + r1a;
                                            float *a1 = pa_acc1 + r1a;
                                            int32_t n_r1_v = n_r1 & ~7;
                                            for (int32_t u = 0; u < n_r1_v; u += 8) {
                                                __m256i vo = _mm256_loadu_si256((const __m256i *)(ro1 + u));
                                                __m256 s = is_first ? _mm256_i32gather_ps(p8[0], vo, 4)
                                                                    : _mm256_add_ps(_mm256_loadu_ps(a1 + u), _mm256_i32gather_ps(p8[0], vo, 4));
                                                s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[1], vo, 4));
                                                s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[2], vo, 4));
                                                s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[3], vo, 4));
                                                s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[4], vo, 4));
                                                s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[5], vo, 4));
                                                s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[6], vo, 4));
                                                s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[7], vo, 4));
                                                _mm256_storeu_ps(a1 + u, s);
                                            }
                                            for (int32_t u = n_r1_v; u < n_r1; u++) {
                                                int32_t oo = ro1[u];
                                                float s = is_first ? p8[0][oo] : (a1[u] + p8[0][oo]);
                                                s += p8[1][oo]; s += p8[2][oo]; s += p8[3][oo];
                                                s += p8[4][oo]; s += p8[5][oo]; s += p8[6][oo]; s += p8[7][oo];
                                                a1[u] = s;
                                            }
                                        }
                                    } else {
                                        if (is_first) {
                                            if (n_r8 > 0) memset(pa_acc8 + r8a * 8, 0, (size_t)n_r8 * 8u * sizeof(float));
                                            if (n_r4 > 0) memset(pa_acc4 + r4a * 4, 0, (size_t)n_r4 * 4u * sizeof(float));
                                            if (n_r1 > 0) memset(pa_acc1 + r1a,     0, (size_t)n_r1 * sizeof(float));
                                        }
                                        for (int32_t r = 0; r < cnt_m; r++) {
                                            int64_t base = so[r];
                                            const float *rm = seg_ptrs[m0 + r] + col_off;
                                            if (base >= 0 && base + (int64_t)max_safe < row_len) {
                                                const float *p0 = rm + base;
                                                for (int32_t u = 0; u < n_r8; u++) {
                                                    _mm256_store_ps(pa_acc8 + (r8a + u) * 8,
                                                                    _mm256_add_ps(_mm256_load_ps(pa_acc8 + (r8a + u) * 8), _mm256_loadu_ps(p0 + pa_r8_off[r8a + u])));
                                                }
                                                for (int32_t u = 0; u < n_r4; u++) {
                                                    _mm_store_ps(pa_acc4 + (r4a + u) * 4,
                                                                 _mm_add_ps(_mm_load_ps(pa_acc4 + (r4a + u) * 4), _mm_loadu_ps(p0 + pa_r4_off[r4a + u])));
                                                }
                                                for (int32_t u = 0; u < n_r1; u++) pa_acc1[r1a + u] += p0[pa_r1_off[r1a + u]];
                                            } else {
                                                for (int32_t u = 0; u < n_r8; u++) {
                                                    int64_t ob = base + (int64_t)pa_r8_off[r8a + u];
                                                    for (int l = 0; l < 8; l++) {
                                                        int64_t idx = ob + l;
                                                        if (idx >= 0 && idx < row_len) pa_acc8[(r8a + u) * 8 + l] += rm[idx];
                                                    }
                                                }
                                                for (int32_t u = 0; u < n_r4; u++) {
                                                    int64_t ob = base + (int64_t)pa_r4_off[r4a + u];
                                                    int len = (int)pa_r4_len[r4a + u];
                                                    for (int l = 0; l < len; l++) {
                                                        int64_t idx = ob + l;
                                                        if (idx >= 0 && idx < row_len) pa_acc4[(r4a + u) * 4 + l] += rm[idx];
                                                    }
                                                }
                                                for (int32_t u = 0; u < n_r1; u++) {
                                                    int64_t idx = base + (int64_t)pa_r1_off[r1a + u];
                                                    if (idx >= 0 && idx < row_len) pa_acc1[r1a + u] += rm[idx];
                                                }
                                            }
                                        }
                                    }
                                }
                                li0 += blk;
                            }
                        }
                        for (int32_t u = 0; u < n_r8_tot; u++) {
                            for (int l = 0; l < 8; l++) stat[pa_r8_out[u * 8 + l]] = pa_acc8[u * 8 + l];
                        }
                        for (int32_t u = 0; u < n_r4_tot; u++) {
                            int len = (int)pa_r4_len[u];
                            for (int l = 0; l < len; l++) stat[pa_r4_out[u * 4 + l]] = pa_acc4[u * 4 + l];
                        }
                        for (int32_t u = 0; u < n_r1_tot; u++) stat[pa_r1_out[u]] = pa_acc1[u];
                    }
                }
            }
        }
        body_st = oom ? VN_ENOMEM : VN_OK;
        body_done = 1;
    }

    /* PATH A fallback (small M_act < 16, few classes n_cls_const < 8, or !all_q_eq). */
    if (!body_done && use_avx2 && pa_dense) {
        int n_thr = (n_cls_const < max_threads) ? n_cls_const : max_threads;
        if (n_thr < 1) n_thr = 1;
        int oom = 0;
        #pragma omp parallel num_threads(n_thr) if (n_thr > 1)
        {
            vn_prec_thread_init();
            int64_t *seg_off = (int64_t *)malloc((size_t)M_act * sizeof(int64_t));
            int32_t *tm_arr  = (int32_t *)malloc((size_t)M_act * sizeof(int32_t));
            const float **bs_ptrs = (const float **)malloc((size_t)M_act * sizeof(float *));
            float bin_sum[4096] __attribute__((aligned(64)));
            if (!seg_off || !tm_arr || !bs_ptrs) {
                #pragma omp atomic write
                oom = 1;
            } else {
                /* Per-thread dynamic buffers for a single class tile (<= VN_CHILD_TILE). */
                int32_t r8_off[VN_CHILD_TILE / 8];
                int32_t r8_out[VN_CHILD_TILE];
                float   acc8[VN_CHILD_TILE] __attribute__((aligned(64)));
                int32_t r4_off[VN_CHILD_TILE / 2];
                int32_t r4_out_c[VN_CHILD_TILE * 2];
                uint8_t r4_len_c[VN_CHILD_TILE / 2];
                float   acc4[VN_CHILD_TILE * 2] __attribute__((aligned(64)));
                int32_t r1_off[VN_CHILD_TILE] __attribute__((aligned(64)));
                int32_t r1_out_c[VN_CHILD_TILE];
                float   acc1[VN_CHILD_TILE] __attribute__((aligned(64)));

                #pragma omp for schedule(dynamic, 1)
                for (int32_t c = 0; c < n_cls; c++) {
                    if (is_mcol && cls_col[c] < 0) continue;
                    const size_t col_off = is_mcol ? (size_t)cls_col[c] * sp_stride : (size_t)0;
                    int32_t a = cls_off[c], b = cls_off[c + 1];
                    int32_t clen_all = b - a;
                    if (clen_all <= 0) continue;
                    double fd = cls_fd[c], hfdd = 0.5 * cls_fdd[c];
                    if (!f_monotone && clen_all > 1) {
                        fg_sort_class_by_foff(ord_foff + a, all_q_eq ? NULL : (ord_fq + a), ord_idx + a, clen_all);
                    }
                    if (all_q_eq) {
                        /* Precompute exact seg_off[m] = di + pad_b - k0s + fmin_i + carry once per class. */
                        const int64_t pk_zero = 0;
                        /* Note: pk_i64[m] already contains fmin_i + pad_b - k0s. */
                        fg_cls_segoff_qeq_avx2(fd, hfdd, inv_df, ffq0, pk_zero, M_act, t_act, u_act, pk_i64, seg_off);

                        for (int32_t t0 = 0; t0 < clen_all; t0 += VN_CHILD_TILE) {
                            int32_t clen = (clen_all - t0 < VN_CHILD_TILE) ? (clen_all - t0) : VN_CHILD_TILE;
                            const int32_t *fo = ord_foff + a + t0;
                            const int32_t *ix = ord_idx + a + t0;
                            int32_t fo0 = fo[0];
                            int32_t span = fo[clen - 1] - fo0;

                            /* Dense bin_sum when slen >= 16 and compact. */
                            if (span + 1 >= 16 && span + 1 <= 4096 && span + 1 <= 2 * clen) {
                                int32_t slen = span + 1;
                                int all_in = 1;
                                for (int32_t m = 0; m < M_act; m++) {
                                    int64_t base = seg_off[m] + (int64_t)fo0;
                                    if (base < 0 || base + slen > row_len) { all_in = 0; break; }
                                    bs_ptrs[m] = seg_ptrs[m] + col_off + base;
                                }
                                if (all_in) {
                                    child_binsum_slice(bs_ptrs, M_act, 0, slen, bin_sum);
                                    for (int32_t j = 0; j < clen; j++) stat[ix[j]] = bin_sum[fo[j] - fo0];
                                    continue;
                                }
                            }

                            /* Run-pack sorted fo[0..clen-1] into 8-wide, 2..4-wide contiguous loads, and 1-wide singles. */
                            int32_t n_r8 = 0, n_r4 = 0, n_r1 = 0;
                            int32_t max_safe = 0;
                            int32_t j = 0;
                            while (j < clen) {
                                int32_t o = fo[j] - fo0;
                                int32_t run = 1;
                                while (j + run < clen && (fo[j + run] - fo0) == o + run) run++;
                                int32_t p = 0;
                                while (p + 8 <= run) {
                                    r8_off[n_r8] = o + p;
                                    for (int l = 0; l < 8; l++) r8_out[n_r8 * 8 + l] = ix[j + p + l];
                                    if (o + p + 7 > max_safe) max_safe = o + p + 7;
                                    n_r8++;
                                    p += 8;
                                }
                                while (p + 2 <= run) {
                                    int32_t take = (run - p >= 4) ? 4 : (run - p);
                                    r4_off[n_r4] = o + p;
                                    r4_len_c[n_r4] = (uint8_t)take;
                                    for (int l = 0; l < take; l++) r4_out_c[n_r4 * 4 + l] = ix[j + p + l];
                                    if (o + p + 3 > max_safe) max_safe = o + p + 3;
                                    n_r4++;
                                    p += take;
                                }
                                while (p < run) {
                                    r1_off[n_r1] = o + p;
                                    r1_out_c[n_r1] = ix[j + p];
                                    if (o + p > max_safe) max_safe = o + p;
                                    n_r1++;
                                    p++;
                                }
                                j += run;
                            }
                            if (n_r8 > 0) memset(acc8, 0, (size_t)n_r8 * 8u * sizeof(float));
                            if (n_r4 > 0) memset(acc4, 0, (size_t)n_r4 * 4u * sizeof(float));
                            if (n_r1 > 0) memset(acc1, 0, (size_t)n_r1 * sizeof(float));
                            const int32_t n_r1_v = n_r1 & ~7;

                            int32_t m = 0;
                            while (m < M_act) {
                                int ok8 = 0;
                                if (m + 8 <= M_act) {
                                    ok8 = 1;
                                    for (int r = 0; r < 8; r++) {
                                        int64_t base = seg_off[m + r] + (int64_t)fo0;
                                        if (base < 0 || base + max_safe >= row_len) { ok8 = 0; break; }
                                    }
                                }
                                if (ok8) {
                                    const float *p8[8];
                                    for (int r = 0; r < 8; r++) p8[r] = seg_ptrs[m + r] + col_off + seg_off[m + r] + (int64_t)fo0;
                                    if (n_r8 > 0) fg_cls_r8_m8_accum(p8, r8_off, n_r8, acc8, 0);
                                    if (n_r4 > 0) fg_cls_r4_m8_accum(p8, r4_off, n_r4, acc4, 0);
                                    for (int32_t u = 0; u < n_r1_v; u += 8) {
                                        __m256i vo = _mm256_load_si256((const __m256i *)(r1_off + u));
                                        __m256 s = _mm256_load_ps(acc1 + u);
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[0], vo, 4));
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[1], vo, 4));
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[2], vo, 4));
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[3], vo, 4));
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[4], vo, 4));
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[5], vo, 4));
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[6], vo, 4));
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p8[7], vo, 4));
                                        _mm256_store_ps(acc1 + u, s);
                                    }
                                    for (int32_t u = n_r1_v; u < n_r1; u++) {
                                        int32_t oo = r1_off[u];
                                        float s = acc1[u];
                                        s += p8[0][oo]; s += p8[1][oo]; s += p8[2][oo]; s += p8[3][oo];
                                        s += p8[4][oo]; s += p8[5][oo]; s += p8[6][oo]; s += p8[7][oo];
                                        acc1[u] = s;
                                    }
                                    m += 8;
                                } else {
                                    int64_t base = seg_off[m] + (int64_t)fo0;
                                    const float *rm = seg_ptrs[m] + col_off;
                                    if (base >= 0 && base + max_safe < row_len) {
                                        const float *p0 = rm + base;
                                        for (int32_t u = 0; u < n_r8; u++) {
                                            _mm256_store_ps(acc8 + u * 8,
                                                            _mm256_add_ps(_mm256_load_ps(acc8 + u * 8), _mm256_loadu_ps(p0 + r8_off[u])));
                                        }
                                        for (int32_t u = 0; u < n_r4; u++) {
                                            _mm_store_ps(acc4 + u * 4,
                                                         _mm_add_ps(_mm_load_ps(acc4 + u * 4), _mm_loadu_ps(p0 + r4_off[u])));
                                        }
                                        for (int32_t u = 0; u < n_r1_v; u += 8) {
                                            __m256i vo = _mm256_load_si256((const __m256i *)(r1_off + u));
                                            _mm256_store_ps(acc1 + u, _mm256_add_ps(_mm256_load_ps(acc1 + u), _mm256_i32gather_ps(p0, vo, 4)));
                                        }
                                        for (int32_t u = n_r1_v; u < n_r1; u++) acc1[u] += p0[r1_off[u]];
                                    } else {
                                        for (int32_t u = 0; u < n_r8; u++) {
                                            int64_t ob = base + (int64_t)r8_off[u];
                                            for (int l = 0; l < 8; l++) {
                                                int64_t idx = ob + l;
                                                if (idx >= 0 && idx < row_len) acc8[u * 8 + l] += rm[idx];
                                            }
                                        }
                                        for (int32_t u = 0; u < n_r4; u++) {
                                            int64_t ob = base + (int64_t)r4_off[u];
                                            int len = (int)r4_len_c[u];
                                            for (int l = 0; l < len; l++) {
                                                int64_t idx = ob + l;
                                                if (idx >= 0 && idx < row_len) acc4[u * 4 + l] += rm[idx];
                                            }
                                        }
                                        for (int32_t u = 0; u < n_r1; u++) {
                                            int64_t idx = base + (int64_t)r1_off[u];
                                            if (idx >= 0 && idx < row_len) acc1[u] += rm[idx];
                                        }
                                    }
                                    m++;
                                }
                            }
                            for (int32_t u = 0; u < n_r8; u++) {
                                for (int l = 0; l < 8; l++) stat[r8_out[u * 8 + l]] = acc8[u * 8 + l];
                            }
                            for (int32_t u = 0; u < n_r4; u++) {
                                int len = (int)r4_len_c[u];
                                for (int l = 0; l < len; l++) stat[r4_out_c[u * 4 + l]] = acc4[u * 4 + l];
                            }
                            for (int32_t u = 0; u < n_r1; u++) stat[r1_out_c[u]] = acc1[u];
                        }
                    } else {
                        /* General !all_q_eq class: exact split/carry scalar accumulation (rare). */
                        for (int32_t m = 0; m < M_act; m++) {
                            int64_t di_s = 0;
                            fg_seg_split_scalar(fd, hfdd, t_act[m], inv_df, u_act[m], &di_s, &tm_arr[m]);
                            seg_off[m] = di_s + pk_i64[m];
                        }
                        for (int32_t j = 0; j < clen_all; j++) {
                            int32_t fo = ord_foff[a + j], fq = ord_fq[a + j];
                            float s = 0.0f;
                            for (int32_t m = 0; m < M_act; m++) {
                                int64_t idx = seg_off[m] + (int64_t)fo + (fq > tm_arr[m] ? 1 : 0);
                                if (idx >= 0 && idx < row_len) s += seg_ptrs[m][col_off + (size_t)idx];
                            }
                            stat[ord_idx[a + j]] = s;
                        }
                    }
                }
            }
            free(seg_off);
            free(tm_arr);
            free(bs_ptrs);
        }
        body_st = oom ? VN_ENOMEM : VN_OK;
        body_done = 1;
    }

    /* ========================================================================================
     * PATH B: Run-fused multi-class centered-float exact-guarded 16-seg AVX2 microkernel
     *         (mean_cl < 8 -> e1400..e1800, mtf_e1500..e1725, g1e13p5, g1e14).
     * ======================================================================================== */
    if (!body_done && use_avx2) {
        int32_t n_r8 = 0, n_r4 = 0, n_r1 = 0;
        if (all_q_eq) {
            for (int32_t c = 0; c < n_cls; c++) {
                if (is_mcol && cls_col[c] < 0) continue;
                const uint16_t ccol = is_mcol ? (uint16_t)cls_col[c] : (uint16_t)0;
                int32_t a = cls_off[c], b = cls_off[c + 1];
                int32_t clen = b - a;
                double fd = cls_fd[c], hfdd = 0.5 * cls_fdd[c];
                if (!f_monotone && clen > 1) {
                    fg_sort_class_by_foff(ord_foff + a, NULL, ord_idx + a, clen);
                }
                int32_t j = 0;
                while (j < clen) {
                    int32_t o = ord_foff[a + j];
                    int32_t run = 1;
                    while (j + run < clen && ord_foff[a + j + run] == o + run) run++;
                    int32_t p = 0;
                    while (p + 5 <= run) {
                        int32_t take = (run - p >= 8) ? 8 : (run - p);
                        r8_fi[n_r8] = o + p;
                        r8_fd[n_r8] = fd;
                        r8_hfdd[n_r8] = hfdd;
                        r8_len[n_r8] = (uint8_t)take;
                        r8_col[n_r8] = ccol;
                        for (int l = 0; l < take; l++) r8_out[n_r8 * 8 + l] = ord_idx[a + j + p + l];
                        n_r8++;
                        p += take;
                    }
                    while (p + 2 <= run) {
                        int32_t take = (run - p >= 4) ? 4 : (run - p);
                        r4_fi[n_r4] = o + p;
                        r4_fd[n_r4] = fd;
                        r4_hfdd[n_r4] = hfdd;
                        r4_len[n_r4] = (uint8_t)take;
                        r4_col[n_r4] = ccol;
                        for (int l = 0; l < take; l++) r4_out[n_r4 * 4 + l] = ord_idx[a + j + p + l];
                        n_r4++;
                        p += take;
                    }
                    while (p < run) {
                        r1_fi[n_r1] = o + p;
                        r1_fd[n_r1] = fd;
                        r1_hfdd[n_r1] = hfdd;
                        r1_out[n_r1] = ord_idx[a + j + p];
                        r1_fq[n_r1] = fq0_i;
                        r1_col[n_r1] = ccol;
                        n_r1++;
                        p++;
                    }
                    j += run;
                }
            }
        } else {
            /* Non-constant fq: place all constant-column templates into r1 with per-template ffq. */
            for (int64_t i = 0; i < n; i++) {
                int32_t col = is_mcol ? cls_col[item_cid[i]] : 0;
                if (col < 0) continue;
                r1_fi[n_r1] = (int32_t)(fi_raw[i] - fmin_i);
                r1_fd[n_r1] = fd_arr[i];
                r1_hfdd[n_r1] = 0.5 * fdd_arr[i];
                r1_out[n_r1] = (int32_t)i;
                r1_fq[n_r1] = fq_raw[i];
                r1_col[n_r1] = (uint16_t)col;
                n_r1++;
            }
        }

        /* Smart 2D (fd, fdd) bucketing (zero memcpy via pointer swap); multi-column groups by column
         * directly inside the same single pass so each bucket has one constant column with zero re-entry. */
        #define FG_MC_MAXB  128
        #define FG_MC_STRIP 16
        #define FG_MC_RBLK  512
        const int max_b = (is_mcol ? ((n_col > 512) ? n_col : 512) : FG_MC_MAXB);
        static _Thread_local unsigned char *tls_bm = NULL;
        static _Thread_local size_t tls_bm_cap = 0;
        {
            size_t mb = (size_t)max_b;
            size_t nc = (size_t)n_col;
            size_t sz_bo  = ((mb + 1u) * sizeof(int32_t) + 63u) & ~(size_t)63u;
            size_t sz_bh  = (mb * sizeof(double) + 63u) & ~(size_t)63u;
            size_t sz_bi  = (mb * sizeof(int32_t) + 63u) & ~(size_t)63u;
            size_t sz_ci  = (nc * sizeof(int32_t) + 63u) & ~(size_t)63u;
            size_t sz_cd  = (nc * sizeof(double) + 63u) & ~(size_t)63u;
            size_t bneed  = 3u * (sz_bo + sz_bh + 2u * sz_bi) + 2u * sz_bi + 2u * sz_ci + 2u * sz_cd;
            if (bneed > tls_bm_cap) {
                unsigned char *nb = (unsigned char *)malloc(bneed + 64u);
                if (!nb) return VN_ENOMEM;
                free(tls_bm);
                tls_bm = nb;
                tls_bm_cap = bneed;
            }
        }
        uintptr_t bp_cur = ((uintptr_t)tls_bm + 63u) & ~(uintptr_t)63u;
        size_t sz_bo = (((size_t)max_b + 1u) * sizeof(int32_t) + 63u) & ~(size_t)63u;
        size_t sz_bh = ((size_t)max_b * sizeof(double) + 63u) & ~(size_t)63u;
        size_t sz_bi = ((size_t)max_b * sizeof(int32_t) + 63u) & ~(size_t)63u;
        size_t sz_ci = ((size_t)n_col * sizeof(int32_t) + 63u) & ~(size_t)63u;
        size_t sz_cd = ((size_t)n_col * sizeof(double) + 63u) & ~(size_t)63u;
        int32_t *r8_boff   = (int32_t *)bp_cur; bp_cur += sz_bo;
        int32_t *r4_boff   = (int32_t *)bp_cur; bp_cur += sz_bo;
        int32_t *r1_boff   = (int32_t *)bp_cur; bp_cur += sz_bo;
        double  *r8_bhfdd  = (double  *)bp_cur; bp_cur += sz_bh;
        double  *r4_bhfdd  = (double  *)bp_cur; bp_cur += sz_bh;
        double  *r1_bhfdd  = (double  *)bp_cur; bp_cur += sz_bh;
        int32_t *r8_bfmode = (int32_t *)bp_cur; bp_cur += sz_bi;
        int32_t *r4_bfmode = (int32_t *)bp_cur; bp_cur += sz_bi;
        int32_t *r1_bfmode = (int32_t *)bp_cur; bp_cur += sz_bi;
        int32_t *r8_bcol   = (int32_t *)bp_cur; bp_cur += sz_bi;
        int32_t *r4_bcol   = (int32_t *)bp_cur; bp_cur += sz_bi;
        int32_t *r1_bcol   = (int32_t *)bp_cur; bp_cur += sz_bi;
        int32_t *bcnt_tmp  = (int32_t *)bp_cur; bp_cur += sz_bi;
        int32_t *bpos_tmp  = (int32_t *)bp_cur; bp_cur += sz_bi;
        int32_t *col_rank  = (int32_t *)bp_cur; bp_cur += sz_ci;
        int32_t *rank_col  = (int32_t *)bp_cur; bp_cur += sz_ci;
        double  *col_fd_lo = (double  *)bp_cur; bp_cur += sz_cd;
        double  *col_fd_hi = (double  *)bp_cur;

        double max_t = 0.0;
        for (int32_t m = 0; m < M_act; m++) {
            double at = fabs(t_act[m]);
            if (at > max_t) max_t = at;
        }
        const double sh_fd_tot  = (fd_max - fd_min) * max_t * inv_df;
        const double sh_fdd_tot = 0.5 * (fdd_max - fdd_min) * max_t * max_t * inv_df;

        int n_b8 = 1, n_b4 = 1, n_b1 = 1;
        r8_boff[0] = 0; r8_boff[1] = n_r8; r8_bhfdd[0] = 0.0; r8_bfmode[0] = all_fdd_zero ? 0 : 2; r8_bcol[0] = 0;
        r4_boff[0] = 0; r4_boff[1] = n_r4; r4_bhfdd[0] = 0.0; r4_bfmode[0] = all_fdd_zero ? 0 : 2; r4_bcol[0] = 0;
        r1_boff[0] = 0; r1_boff[1] = n_r1; r1_bhfdd[0] = 0.0; r1_bfmode[0] = all_fdd_zero ? 0 : 2; r1_bcol[0] = 0;

        /* Active pointers for r8, r4, r1 (swapped to scratch targets when bucketed -> zero memcpy!). */
        int32_t *p_r8_fi = r8_fi, *p_r8_out = r8_out;
        double  *p_r8_fd = r8_fd, *p_r8_hfdd = r8_hfdd;
        uint8_t *p_r8_len = r8_len;

        int32_t *p_r4_fi = r4_fi, *p_r4_out = r4_out;
        double  *p_r4_fd = r4_fd, *p_r4_hfdd = r4_hfdd;
        uint8_t *p_r4_len = r4_len;

        int32_t *p_r1_fi = r1_fi, *p_r1_out = r1_out;
        double  *p_r1_fd = r1_fd, *p_r1_hfdd = r1_hfdd;

        if (n_r4 > 0 && !is_mcol) {
            double u_hfdd[8];
            int n_uf = 0, exact_fdd = 1;
            for (int32_t r = 0; r < n_r4; r++) {
                double h = r4_hfdd[r];
                int found = -1;
                for (int u = 0; u < n_uf; u++) {
                    if (u_hfdd[u] == h) { found = u; break; }
                }
                if (found < 0) {
                    if (n_uf < 8) u_hfdd[n_uf++] = h;
                    else { exact_fdd = 0; break; }
                }
            }
            if (exact_fdd && n_uf >= 1 && (n_uf > 1 || (M_act >= 16 && fd_max > fd_min && n_r4 >= 128))) {
                int fd_sub = (fd_max > fd_min && M_act >= 16) ? (FG_MC_MAXB / n_uf) : 1;
                int want_sub = (int)(sh_fd_tot / 256.0) + 1;
                if (want_sub < 16) want_sub = 16;
                if (want_sub > 64) want_sub = 64;
                if (fd_sub > want_sub) fd_sub = want_sub;
                if (fd_sub < 1) fd_sub = 1;
                if (fd_sub > 64) fd_sub = 64;
                int max_sub = (n_r4 / (n_uf * 128));
                if (max_sub < 1) max_sub = 1;
                if (fd_sub > max_sub) fd_sub = max_sub;
                int nb = n_uf * fd_sub;
                const double sc = (fd_sub > 1) ? ((double)(fd_sub - 1) / (fd_max - fd_min)) : 0.0;
                int32_t bcnt[FG_MC_MAXB];
                memset(bcnt, 0, (size_t)nb * sizeof(int32_t));
                uint8_t *bk_id = (uint8_t *)item_cid;
                for (int32_t r = 0; r < n_r4; r++) {
                    double h = r4_hfdd[r];
                    int fi_u = 0;
                    for (int u = 0; u < n_uf; u++) {
                        if (u_hfdd[u] == h) { fi_u = u; break; }
                    }
                    int s = 0;
                    if (fd_sub > 1) {
                        s = (int)((r4_fd[r] - fd_min) * sc);
                        if (s < 0) s = 0;
                        if (s >= fd_sub) s = fd_sub - 1;
                    }
                    int bk = fi_u * fd_sub + s;
                    bk_id[r] = (uint8_t)bk;
                    bcnt[bk]++;
                }
                r4_boff[0] = 0;
                int32_t bpos[FG_MC_MAXB];
                for (int b = 0; b < nb; b++) {
                    bpos[b] = r4_boff[b];
                    r4_boff[b + 1] = r4_boff[b] + bcnt[b];
                    double hc = u_hfdd[b / fd_sub];
                    r4_bhfdd[b] = hc;
                    r4_bfmode[b] = (hc == 0.0) ? 0 : 1;
                }
                int32_t *t_fi   = ord_idx;
                double  *t_fd   = cls_fd;
                double  *t_hfdd = cls_fdd;
                uint8_t *t_len  = (uint8_t *)touched;
                int32_t *t_out  = (int32_t *)fi_raw;
                for (int32_t r = 0; r < n_r4; r++) {
                    int32_t p = bpos[bk_id[r]]++;
                    t_fi[p] = r4_fi[r];
                    t_fd[p] = r4_fd[r];
                    t_hfdd[p] = r4_hfdd[r];
                    t_len[p] = r4_len[r];
                    t_out[p * 4 + 0] = r4_out[r * 4 + 0];
                    t_out[p * 4 + 1] = r4_out[r * 4 + 1];
                    t_out[p * 4 + 2] = r4_out[r * 4 + 2];
                    t_out[p * 4 + 3] = r4_out[r * 4 + 3];
                }
                p_r4_fi = t_fi; p_r4_fd = t_fd; p_r4_hfdd = t_hfdd; p_r4_len = t_len; p_r4_out = t_out;
                n_b4 = nb;
            } else if (exact_fdd && n_uf == 1) {
                r4_bhfdd[0] = u_hfdd[0];
                r4_bfmode[0] = (u_hfdd[0] == 0.0) ? 0 : 1;
            } else if (M_act >= 16 && (fd_max > fd_min || fdd_max > fdd_min) && n_r4 >= 128) {
                int n_fdd_b = 1, n_fd_b = 1;
                int max_nb = n_r4 / 128;
                if (max_nb > FG_MC_MAXB) max_nb = FG_MC_MAXB;
                if (max_nb < 1) max_nb = 1;
                if (fdd_max > fdd_min && sh_fdd_tot > 32.0) {
                    if (sh_fdd_tot >= sh_fd_tot) n_fdd_b = 8;
                    else if (sh_fdd_tot * 4.0 >= sh_fd_tot) n_fdd_b = 4;
                    else n_fdd_b = 2;
                    if (n_fdd_b > max_nb) n_fdd_b = max_nb;
                }
                n_fd_b = (fd_max > fd_min) ? (max_nb / n_fdd_b) : 1;
                int want_fd = (int)(sh_fd_tot / 256.0) + 1;
                if (want_fd < 16) want_fd = 16;
                if (want_fd > 64) want_fd = 64;
                if (n_fd_b > want_fd) n_fd_b = want_fd;
                if (n_fd_b < 1) n_fd_b = 1;
                if (n_fd_b > 64) n_fd_b = 64;
                int nb = n_fdd_b * n_fd_b;
                const double sc_fd  = (n_fd_b  > 1) ? ((double)(n_fd_b  - 1) / (fd_max  - fd_min))  : 0.0;
                const double sc_fdd = (n_fdd_b > 1) ? ((double)(n_fdd_b - 1) / (0.5 * (fdd_max - fdd_min))) : 0.0;
                const double hfdd_min = 0.5 * fdd_min;
                int32_t bcnt[FG_MC_MAXB];
                memset(bcnt, 0, (size_t)nb * sizeof(int32_t));
                uint8_t *bk_id = (uint8_t *)item_cid;
                for (int32_t r = 0; r < n_r4; r++) {
                    int sf = 0, sd = 0;
                    if (n_fd_b > 1) {
                        sf = (int)((r4_fd[r] - fd_min) * sc_fd);
                        if (sf < 0) sf = 0;
                        if (sf >= n_fd_b) sf = n_fd_b - 1;
                    }
                    if (n_fdd_b > 1) {
                        sd = (int)((r4_hfdd[r] - hfdd_min) * sc_fdd);
                        if (sd < 0) sd = 0;
                        if (sd >= n_fdd_b) sd = n_fdd_b - 1;
                    }
                    int bk = sd * n_fd_b + sf;
                    bk_id[r] = (uint8_t)bk;
                    bcnt[bk]++;
                }
                r4_boff[0] = 0;
                int32_t bpos[FG_MC_MAXB];
                for (int b = 0; b < nb; b++) {
                    bpos[b] = r4_boff[b];
                    r4_boff[b + 1] = r4_boff[b] + bcnt[b];
                    r4_bhfdd[b] = 0.0;
                    r4_bfmode[b] = all_fdd_zero ? 0 : 2;
                }
                int32_t *t_fi   = ord_idx;
                double  *t_fd   = cls_fd;
                double  *t_hfdd = cls_fdd;
                uint8_t *t_len  = (uint8_t *)touched;
                int32_t *t_out  = (int32_t *)fi_raw;
                for (int32_t r = 0; r < n_r4; r++) {
                    int32_t p = bpos[bk_id[r]]++;
                    t_fi[p] = r4_fi[r];
                    t_fd[p] = r4_fd[r];
                    t_hfdd[p] = r4_hfdd[r];
                    t_len[p] = r4_len[r];
                    t_out[p * 4 + 0] = r4_out[r * 4 + 0];
                    t_out[p * 4 + 1] = r4_out[r * 4 + 1];
                    t_out[p * 4 + 2] = r4_out[r * 4 + 2];
                    t_out[p * 4 + 3] = r4_out[r * 4 + 3];
                }
                p_r4_fi = t_fi; p_r4_fd = t_fd; p_r4_hfdd = t_hfdd; p_r4_len = t_len; p_r4_out = t_out;
                n_b4 = nb;
            }
        } else if (n_r4 > 0 && is_mcol) {
            for (int32_t c = 0; c < n_col; c++) col_rank[c] = -1;
            int32_t n_acol = 0;
            double u_hfdd[8];
            int n_uf = 0, exact_fdd = 1;
            for (int32_t r = 0; r < n_r4; r++) {
                int32_t c = (int32_t)r4_col[r];
                int32_t rk = col_rank[c];
                double fd = r4_fd[r];
                if (rk < 0) {
                    rk = n_acol++;
                    col_rank[c] = rk;
                    rank_col[rk] = c;
                    col_fd_lo[rk] = col_fd_hi[rk] = fd;
                } else {
                    if (fd < col_fd_lo[rk]) col_fd_lo[rk] = fd;
                    if (fd > col_fd_hi[rk]) col_fd_hi[rk] = fd;
                }
                if (exact_fdd) {
                    double h = r4_hfdd[r];
                    int found = -1;
                    for (int u = 0; u < n_uf; u++) { if (u_hfdd[u] == h) { found = u; break; } }
                    if (found < 0) {
                        if (n_uf < 8) u_hfdd[n_uf++] = h;
                        else exact_fdd = 0;
                    }
                }
            }
            double max_col_dfd = 0.0;
            for (int32_t rk = 0; rk < n_acol; rk++) {
                double d = col_fd_hi[rk] - col_fd_lo[rk];
                if (d > max_col_dfd) max_col_dfd = d;
            }
            const double sh_fd_col = max_col_dfd * max_t * inv_df;
            int32_t *bk_id = item_cid;
            int nb = n_acol;
            if (exact_fdd && n_uf >= 1 && (int64_t)n_acol * n_uf <= max_b) {
                int fd_sub = 1;
                if (sh_fd_col > 256.0 && M_act >= 16) {
                    int want = (int)(sh_fd_col / 256.0) + 1;
                    int lim_b = max_b / (n_acol * n_uf);
                    int lim_n = (int)(n_r4 / (n_acol * n_uf * 128));
                    if (lim_n < 1) lim_n = 1;
                    fd_sub = want;
                    if (fd_sub > 64) fd_sub = 64;
                    if (fd_sub > lim_b) fd_sub = lim_b;
                    if (fd_sub > lim_n) fd_sub = lim_n;
                    if (fd_sub < 1) fd_sub = 1;
                }
                nb = n_acol * n_uf * fd_sub;
                memset(bcnt_tmp, 0, (size_t)nb * sizeof(int32_t));
                for (int32_t r = 0; r < n_r4; r++) {
                    int32_t rk = col_rank[r4_col[r]];
                    double h = r4_hfdd[r];
                    int fi_u = 0;
                    for (int u = 0; u < n_uf; u++) { if (u_hfdd[u] == h) { fi_u = u; break; } }
                    int s = 0;
                    if (fd_sub > 1 && col_fd_hi[rk] > col_fd_lo[rk]) {
                        s = (int)((r4_fd[r] - col_fd_lo[rk]) * ((double)(fd_sub - 1) / (col_fd_hi[rk] - col_fd_lo[rk])));
                        if (s < 0) s = 0;
                        if (s >= fd_sub) s = fd_sub - 1;
                    }
                    int32_t bk = (rk * n_uf + fi_u) * fd_sub + s;
                    bk_id[r] = bk;
                    bcnt_tmp[bk]++;
                }
                r4_boff[0] = 0;
                for (int b = 0; b < nb; b++) {
                    bpos_tmp[b] = r4_boff[b];
                    r4_boff[b + 1] = r4_boff[b] + bcnt_tmp[b];
                    r4_bcol[b] = rank_col[b / (n_uf * fd_sub)];
                    double hc = u_hfdd[(b / fd_sub) % n_uf];
                    r4_bhfdd[b] = hc;
                    r4_bfmode[b] = (hc == 0.0) ? 0 : 1;
                }
            } else {
                int n_fdd_b = 1, n_fd_b = 1;
                if (fdd_max > fdd_min && sh_fdd_tot > 32.0 && M_act >= 16) {
                    int want_d = (sh_fdd_tot >= sh_fd_col) ? 8 : (sh_fdd_tot * 4.0 >= sh_fd_col ? 4 : 2);
                    int lim_b = max_b / n_acol;
                    int lim_n = (int)(n_r4 / (n_acol * 128));
                    if (lim_n < 1) lim_n = 1;
                    n_fdd_b = want_d;
                    if (n_fdd_b > lim_b) n_fdd_b = lim_b;
                    if (n_fdd_b > lim_n) n_fdd_b = lim_n;
                    if (n_fdd_b < 1) n_fdd_b = 1;
                }
                if (sh_fd_col > 256.0 && M_act >= 16) {
                    int want_f = (int)(sh_fd_col / 256.0) + 1;
                    int lim_b = max_b / (n_acol * n_fdd_b);
                    int lim_n = (int)(n_r4 / (n_acol * n_fdd_b * 128));
                    if (lim_n < 1) lim_n = 1;
                    n_fd_b = want_f;
                    if (n_fd_b > 64) n_fd_b = 64;
                    if (n_fd_b > lim_b) n_fd_b = lim_b;
                    if (n_fd_b > lim_n) n_fd_b = lim_n;
                    if (n_fd_b < 1) n_fd_b = 1;
                }
                nb = n_acol * n_fdd_b * n_fd_b;
                const double hfdd_min = 0.5 * fdd_min;
                const double sc_fdd = (n_fdd_b > 1 && fdd_max > fdd_min)
                                          ? ((double)(n_fdd_b - 1) / (0.5 * (fdd_max - fdd_min)))
                                          : 0.0;
                memset(bcnt_tmp, 0, (size_t)nb * sizeof(int32_t));
                for (int32_t r = 0; r < n_r4; r++) {
                    int32_t rk = col_rank[r4_col[r]];
                    int sd = 0, sf = 0;
                    if (n_fdd_b > 1) {
                        sd = (int)((r4_hfdd[r] - hfdd_min) * sc_fdd);
                        if (sd < 0) sd = 0;
                        if (sd >= n_fdd_b) sd = n_fdd_b - 1;
                    }
                    if (n_fd_b > 1 && col_fd_hi[rk] > col_fd_lo[rk]) {
                        sf = (int)((r4_fd[r] - col_fd_lo[rk]) * ((double)(n_fd_b - 1) / (col_fd_hi[rk] - col_fd_lo[rk])));
                        if (sf < 0) sf = 0;
                        if (sf >= n_fd_b) sf = n_fd_b - 1;
                    }
                    int32_t bk = (rk * n_fdd_b + sd) * n_fd_b + sf;
                    bk_id[r] = bk;
                    bcnt_tmp[bk]++;
                }
                r4_boff[0] = 0;
                for (int b = 0; b < nb; b++) {
                    bpos_tmp[b] = r4_boff[b];
                    r4_boff[b + 1] = r4_boff[b] + bcnt_tmp[b];
                    r4_bcol[b] = rank_col[b / (n_fdd_b * n_fd_b)];
                    r4_bhfdd[b] = 0.0;
                    r4_bfmode[b] = all_fdd_zero ? 0 : 2;
                }
            }
            if (nb > 1) {
                int32_t *t_fi   = ord_idx;
                double  *t_fd   = cls_fd;
                double  *t_hfdd = cls_fdd;
                uint8_t *t_len  = (uint8_t *)touched;
                int32_t *t_out  = (int32_t *)fi_raw;
                for (int32_t r = 0; r < n_r4; r++) {
                    int32_t p = bpos_tmp[bk_id[r]]++;
                    t_fi[p] = r4_fi[r];
                    t_fd[p] = r4_fd[r];
                    t_hfdd[p] = r4_hfdd[r];
                    t_len[p] = r4_len[r];
                    t_out[p * 4 + 0] = r4_out[r * 4 + 0];
                    t_out[p * 4 + 1] = r4_out[r * 4 + 1];
                    t_out[p * 4 + 2] = r4_out[r * 4 + 2];
                    t_out[p * 4 + 3] = r4_out[r * 4 + 3];
                }
                p_r4_fi = t_fi; p_r4_fd = t_fd; p_r4_hfdd = t_hfdd; p_r4_len = t_len; p_r4_out = t_out;
            }
            n_b4 = nb;
        }

        if (n_r8 > 0 && !is_mcol && M_act >= 16 && fd_max > fd_min && n_r8 >= 128) {
            int nb = n_r8 / 128;
            if (nb > 64) nb = 64;
            if (nb < 1) nb = 1;
            if (nb > 1) {
                const double sc = (double)(nb - 1) / (fd_max - fd_min);
                int32_t bcnt[FG_MC_MAXB];
                memset(bcnt, 0, (size_t)nb * sizeof(int32_t));
                uint8_t *bk_id = (uint8_t *)item_cid;
                for (int32_t r = 0; r < n_r8; r++) {
                    int bk = (int)((r8_fd[r] - fd_min) * sc);
                    if (bk < 0) bk = 0;
                    if (bk >= nb) bk = nb - 1;
                    bk_id[r] = (uint8_t)bk;
                    bcnt[bk]++;
                }
                r8_boff[0] = 0;
                int32_t bpos[FG_MC_MAXB];
                for (int b = 0; b < nb; b++) {
                    bpos[b] = r8_boff[b];
                    r8_boff[b + 1] = r8_boff[b] + bcnt[b];
                    r8_bhfdd[b] = 0.0;
                    r8_bfmode[b] = all_fdd_zero ? 0 : 2;
                }
                for (int32_t r = 0; r < n_r8; r++) {
                    int32_t p = bpos[bk_id[r]]++;
                    t8_fi[p] = r8_fi[r];
                    t8_fd[p] = r8_fd[r];
                    t8_hfdd[p] = r8_hfdd[r];
                    t8_len[p] = r8_len[r];
                    for (int l = 0; l < 8; l++) t8_out[p * 8 + l] = r8_out[r * 8 + l];
                }
                p_r8_fi = t8_fi; p_r8_fd = t8_fd; p_r8_hfdd = t8_hfdd; p_r8_len = t8_len; p_r8_out = t8_out;
                n_b8 = nb;
            }
        } else if (n_r8 > 0 && is_mcol) {
            for (int32_t c = 0; c < n_col; c++) col_rank[c] = -1;
            int32_t n_acol = 0;
            for (int32_t r = 0; r < n_r8; r++) {
                int32_t c = (int32_t)r8_col[r];
                int32_t rk = col_rank[c];
                double fd = r8_fd[r];
                if (rk < 0) {
                    rk = n_acol++;
                    col_rank[c] = rk;
                    rank_col[rk] = c;
                    col_fd_lo[rk] = col_fd_hi[rk] = fd;
                } else {
                    if (fd < col_fd_lo[rk]) col_fd_lo[rk] = fd;
                    if (fd > col_fd_hi[rk]) col_fd_hi[rk] = fd;
                }
            }
            double max_col_dfd = 0.0;
            for (int32_t rk = 0; rk < n_acol; rk++) {
                double d = col_fd_hi[rk] - col_fd_lo[rk];
                if (d > max_col_dfd) max_col_dfd = d;
            }
            const double sh_fd_col = max_col_dfd * max_t * inv_df;
            int fd_sub = 1;
            if (sh_fd_col > 256.0 && M_act >= 16) {
                int want = (int)(sh_fd_col / 256.0) + 1;
                int lim_b = max_b / n_acol;
                int lim_n = (int)(n_r8 / (n_acol * 128));
                if (lim_n < 1) lim_n = 1;
                fd_sub = want;
                if (fd_sub > 64) fd_sub = 64;
                if (fd_sub > lim_b) fd_sub = lim_b;
                if (fd_sub > lim_n) fd_sub = lim_n;
                if (fd_sub < 1) fd_sub = 1;
            }
            int nb = n_acol * fd_sub;
            int32_t *bk_id = item_cid;
            memset(bcnt_tmp, 0, (size_t)nb * sizeof(int32_t));
            for (int32_t r = 0; r < n_r8; r++) {
                int32_t rk = col_rank[r8_col[r]];
                int s = 0;
                if (fd_sub > 1 && col_fd_hi[rk] > col_fd_lo[rk]) {
                    s = (int)((r8_fd[r] - col_fd_lo[rk]) * ((double)(fd_sub - 1) / (col_fd_hi[rk] - col_fd_lo[rk])));
                    if (s < 0) s = 0;
                    if (s >= fd_sub) s = fd_sub - 1;
                }
                int32_t bk = rk * fd_sub + s;
                bk_id[r] = bk;
                bcnt_tmp[bk]++;
            }
            r8_boff[0] = 0;
            for (int b = 0; b < nb; b++) {
                bpos_tmp[b] = r8_boff[b];
                r8_boff[b + 1] = r8_boff[b] + bcnt_tmp[b];
                r8_bcol[b] = rank_col[b / fd_sub];
                r8_bhfdd[b] = 0.0;
                r8_bfmode[b] = all_fdd_zero ? 0 : 2;
            }
            if (nb > 1) {
                for (int32_t r = 0; r < n_r8; r++) {
                    int32_t p = bpos_tmp[bk_id[r]]++;
                    t8_fi[p] = r8_fi[r];
                    t8_fd[p] = r8_fd[r];
                    t8_hfdd[p] = r8_hfdd[r];
                    t8_len[p] = r8_len[r];
                    for (int l = 0; l < 8; l++) t8_out[p * 8 + l] = r8_out[r * 8 + l];
                }
                p_r8_fi = t8_fi; p_r8_fd = t8_fd; p_r8_hfdd = t8_hfdd; p_r8_len = t8_len; p_r8_out = t8_out;
            }
            n_b8 = nb;
        }

        if (!is_mcol && all_q_eq && M_act >= 16 && fd_max > fd_min && n_r1 >= 256) {
            int nb = 16;
            const double sc = (double)(nb - 1) / (fd_max - fd_min);
            int32_t bcnt[FG_MC_MAXB];
            memset(bcnt, 0, (size_t)nb * sizeof(int32_t));
            uint8_t *bk_id = (uint8_t *)item_cid;
            for (int32_t r = 0; r < n_r1; r++) {
                int bk = (int)((r1_fd[r] - fd_min) * sc);
                if (bk < 0) bk = 0;
                if (bk >= nb) bk = nb - 1;
                bk_id[r] = (uint8_t)bk;
                bcnt[bk]++;
            }
            r1_boff[0] = 0;
            int32_t bpos[FG_MC_MAXB];
            for (int b = 0; b < nb; b++) {
                bpos[b] = r1_boff[b];
                r1_boff[b + 1] = r1_boff[b] + bcnt[b];
                r1_bhfdd[b] = 0.0;
                r1_bfmode[b] = all_fdd_zero ? 0 : 2;
            }
            /* Note: r4_* arrays are free to reuse ONLY if p_r4_* was swapped; safest is r1_fi/r1_out copy via ord_foff/cls_cnt/r1_fq. */
            int32_t *t_fi   = ord_foff;
            int32_t *t_out  = cls_cnt;
            double  *t_fd   = (double *)malloc((size_t)n_r1 * sizeof(double));
            double  *t_hfdd = (double *)malloc((size_t)n_r1 * sizeof(double));
            if (t_fd && t_hfdd) {
                for (int32_t r = 0; r < n_r1; r++) {
                    int32_t p = bpos[bk_id[r]]++;
                    t_fi[p] = r1_fi[r];
                    t_out[p] = r1_out[r];
                    t_fd[p] = r1_fd[r];
                    t_hfdd[p] = r1_hfdd[r];
                }
                memcpy(r1_fi,   t_fi,   (size_t)n_r1 * sizeof(int32_t));
                memcpy(r1_out,  t_out,  (size_t)n_r1 * sizeof(int32_t));
                memcpy(r1_fd,   t_fd,   (size_t)n_r1 * sizeof(double));
                memcpy(r1_hfdd, t_hfdd, (size_t)n_r1 * sizeof(double));
                n_b1 = nb;
            }
            free(t_fd);
            free(t_hfdd);
        } else if (is_mcol && n_r1 > 0) {
            for (int32_t c = 0; c < n_col; c++) col_rank[c] = -1;
            int32_t n_acol = 0;
            for (int32_t r = 0; r < n_r1; r++) {
                int32_t c = (int32_t)r1_col[r];
                int32_t rk = col_rank[c];
                double fd = r1_fd[r];
                if (rk < 0) {
                    rk = n_acol++;
                    col_rank[c] = rk;
                    rank_col[rk] = c;
                    col_fd_lo[rk] = col_fd_hi[rk] = fd;
                } else {
                    if (fd < col_fd_lo[rk]) col_fd_lo[rk] = fd;
                    if (fd > col_fd_hi[rk]) col_fd_hi[rk] = fd;
                }
            }
            double max_col_dfd = 0.0;
            for (int32_t rk = 0; rk < n_acol; rk++) {
                double d = col_fd_hi[rk] - col_fd_lo[rk];
                if (d > max_col_dfd) max_col_dfd = d;
            }
            const double sh_fd_col = max_col_dfd * max_t * inv_df;
            int fd_sub = 1;
            if (all_q_eq && sh_fd_col > 256.0 && M_act >= 16 && n_r1 >= 256) {
                int want = (int)(sh_fd_col / 256.0) + 1;
                int lim_b = max_b / n_acol;
                int lim_n = (int)(n_r1 / (n_acol * 128));
                if (lim_n < 1) lim_n = 1;
                fd_sub = want;
                if (fd_sub > 16) fd_sub = 16;
                if (fd_sub > lim_b) fd_sub = lim_b;
                if (fd_sub > lim_n) fd_sub = lim_n;
                if (fd_sub < 1) fd_sub = 1;
            }
            int nb = n_acol * fd_sub;
            int32_t *bk_id = item_cid;
            memset(bcnt_tmp, 0, (size_t)nb * sizeof(int32_t));
            for (int32_t r = 0; r < n_r1; r++) {
                int32_t rk = col_rank[r1_col[r]];
                int s = 0;
                if (fd_sub > 1 && col_fd_hi[rk] > col_fd_lo[rk]) {
                    s = (int)((r1_fd[r] - col_fd_lo[rk]) * ((double)(fd_sub - 1) / (col_fd_hi[rk] - col_fd_lo[rk])));
                    if (s < 0) s = 0;
                    if (s >= fd_sub) s = fd_sub - 1;
                }
                int32_t bk = rk * fd_sub + s;
                bk_id[r] = bk;
                bcnt_tmp[bk]++;
            }
            r1_boff[0] = 0;
            for (int b = 0; b < nb; b++) {
                bpos_tmp[b] = r1_boff[b];
                r1_boff[b + 1] = r1_boff[b] + bcnt_tmp[b];
                r1_bcol[b] = rank_col[b / fd_sub];
                r1_bhfdd[b] = 0.0;
                r1_bfmode[b] = all_fdd_zero ? 0 : 2;
            }
            if (nb > 1) {
                size_t sr1 = (size_t)n_r1;
                size_t sz_1d = (sr1 * sizeof(double) + 63u) & ~(size_t)63u;
                size_t r1need = 2u * sz_1d;
                if (r1need > tls_r1_cap) {
                    unsigned char *n1 = (unsigned char *)malloc(r1need + 64u);
                    if (!n1) return VN_ENOMEM;
                    free(tls_r1_buf);
                    tls_r1_buf = n1;
                    tls_r1_cap = r1need;
                }
                uintptr_t p1 = ((uintptr_t)tls_r1_buf + 63u) & ~(uintptr_t)63u;
                double  *t_fd   = (double *)p1; p1 += sz_1d;
                double  *t_hfdd = (double *)p1;
                int32_t *t_fi   = ord_foff;
                int32_t *t_out  = cls_cnt;
                int32_t *t_fq   = ord_fq;
                if (all_q_eq) {
                    for (int32_t r = 0; r < n_r1; r++) {
                        int32_t p = bpos_tmp[bk_id[r]]++;
                        t_fi[p] = r1_fi[r];
                        t_out[p] = r1_out[r];
                        t_fd[p] = r1_fd[r];
                        t_hfdd[p] = r1_hfdd[r];
                    }
                } else {
                    for (int32_t r = 0; r < n_r1; r++) {
                        int32_t p = bpos_tmp[bk_id[r]]++;
                        t_fi[p] = r1_fi[r];
                        t_out[p] = r1_out[r];
                        t_fd[p] = r1_fd[r];
                        t_hfdd[p] = r1_hfdd[r];
                        t_fq[p] = r1_fq[r];
                    }
                    memcpy(r1_fq, t_fq, (size_t)n_r1 * sizeof(int32_t));
                }
                p_r1_fi = t_fi; p_r1_out = t_out; p_r1_fd = t_fd; p_r1_hfdd = t_hfdd;
            }
            n_b1 = nb;
        }

        double *r1_ffq = NULL;
        if (!all_q_eq && n_r1 > 0) {
            r1_ffq = cls_fd; /* dead buffer of size >= n doubles (r4/r8 are empty when !all_q_eq) */
            for (int32_t r = 0; r < n_r1; r++) r1_ffq[r] = (double)r1_fq[r] * (1.0 / VN_FRAC_SCALE);
        }

        int n_thr = max_threads;
        if (n_thr > 1 && (n_r8 + n_r4 + n_r1) < 512) n_thr = 1;
#if VN_ID_AVX512
        const int use_fg512 = use_avx2 && vn_id_avx512_enabled();
#endif

        /* Persistent per-worker scratch buffers (eliminates per-batch malloc/aligned_alloc/free!). */
        if (n_r4 > 0) {
            int oom4 = 0;
            #pragma omp parallel num_threads(n_thr) if (n_thr > 1 && n_b4 > 1)
            {
                vn_prec_thread_init();
                static _Thread_local unsigned char *w_mbuf = NULL;
                static _Thread_local size_t w_mcap = 0;
                static _Thread_local float *w_acc = NULL;
                static _Thread_local int32_t w_acc_cap = 0;
                static _Thread_local float *w_df = NULL;
                static _Thread_local int32_t w_df_cap = 0;

                size_t sz_mp  = ((size_t)M_act * sizeof(float *) + 63u) & ~(size_t)63u;
                size_t sz_mi8 = ((size_t)M_act * sizeof(int64_t) + 63u) & ~(size_t)63u;
                size_t sz_mf4 = ((size_t)M_act * sizeof(float)   + 63u) & ~(size_t)63u;
                size_t sz_mu1 = ((size_t)M_act * sizeof(uint8_t) + 63u) & ~(size_t)63u;
                size_t mneed = 2u * sz_mp + sz_mi8 + 4u * sz_mf4 + 2u * sz_mu1;
                if (mneed > w_mcap) {
                    unsigned char *nm = (unsigned char *)malloc(mneed + 64u);
                    if (nm) { free(w_mbuf); w_mbuf = nm; w_mcap = mneed; }
                }
                if (mneed > w_mcap) {
                    #pragma omp atomic write
                    oom4 = 1;
                } else {
                    uintptr_t mp = ((uintptr_t)w_mbuf + 63u) & ~(uintptr_t)63u;
                    const float **seg_pm       = (const float **)mp; mp += sz_mp;
                    const float **seg_col_ptrs = (const float **)mp; mp += sz_mp;
                    int64_t *seg_pk_base = (int64_t *)mp;      mp += sz_mi8;
                    float *seg_base_f    = (float *)mp;        mp += sz_mf4;
                    float *seg_s1        = (float *)mp;        mp += sz_mf4;
                    float *seg_s2        = (float *)mp;        mp += sz_mf4;
                    float *seg_guard     = (float *)mp;        mp += sz_mf4;
                    uint8_t *inb_b       = (uint8_t *)mp;      mp += sz_mu1;
                    uint8_t *seg_fast    = (uint8_t *)mp;

                    #pragma omp for schedule(dynamic, 1)
                    for (int b = 0; b < n_b4; b++) {
                        int32_t blo = r4_boff[b], bhi = r4_boff[b + 1];
                        int32_t bcnt = bhi - blo;
                        if (bcnt <= 0) continue;
                        const size_t col_off = is_mcol ? (size_t)r4_bcol[b] * sp_stride : (size_t)0;
                        int have_col_ptrs = 0;
                        if (bcnt > w_acc_cap) {
                            float *na = (float *)aligned_alloc(64u, (((size_t)bcnt * 4u * sizeof(float) + 63u) & ~(size_t)63u));
                            if (!na) {
                                #pragma omp atomic write
                                oom4 = 1;
                                continue;
                            }
                            free(w_acc); w_acc = na; w_acc_cap = bcnt;
                        }
                        if (bcnt > w_df_cap) {
                            float *nd = (float *)aligned_alloc(64u, (((size_t)bcnt * 2u * sizeof(float) + 63u) & ~(size_t)63u));
                            if (!nd) {
                                #pragma omp atomic write
                                oom4 = 1;
                                continue;
                            }
                            free(w_df); w_df = nd; w_df_cap = bcnt;
                        }
                        float *b_dfd = w_df;
                        float *b_dhfdd = w_df + bcnt;

                        int32_t fi_lo = p_r4_fi[blo], fi_hi = fi_lo;
                        double fd_lo = p_r4_fd[blo], fd_hi = fd_lo;
                        double hf_lo = p_r4_hfdd[blo], hf_hi = hf_lo;
                        for (int32_t r = blo + 1; r < bhi; r++) {
                            int32_t fi = p_r4_fi[r];
                            if (fi < fi_lo) fi_lo = fi;
                            if (fi > fi_hi) fi_hi = fi;
                            double fd = p_r4_fd[r], hf = p_r4_hfdd[r];
                            if (fd < fd_lo) fd_lo = fd;
                            if (fd > fd_hi) fd_hi = fd;
                            if (hf < hf_lo) hf_lo = hf;
                            if (hf > hf_hi) hf_hi = hf;
                        }
                        int bfmode = r4_bfmode[b];
                        double bhfdd = r4_bhfdd[b];
                        if (bfmode == 2 && hf_lo == hf_hi) {
                            bhfdd = hf_lo;
                            bfmode = (hf_lo == 0.0) ? 0 : 1;
                        }
                        double fd_mid = 0.5 * (fd_lo + fd_hi), fd_rad = 0.5 * (fd_hi - fd_lo);
                        double hf_mid = (bfmode == 1) ? bhfdd : (bfmode == 0 ? 0.0 : 0.5 * (hf_lo + hf_hi));
                        double hf_rad = (bfmode == 2) ? 0.5 * (hf_hi - hf_lo) : 0.0;
                        for (int32_t r = 0; r < bcnt; r++) b_dfd[r] = (float)(p_r4_fd[blo + r] - fd_mid);
                        if (bfmode == 2) {
                            for (int32_t r = 0; r < bcnt; r++) b_dhfdd[r] = (float)(p_r4_hfdd[blo + r] - hf_mid);
                        }
                        fg_bucket_inb(M_act, t_act, u_act, pk_i64, row_len, inv_df,
                                      fi_lo, fi_hi, fd_lo, fd_hi, hf_lo, hf_hi, 3, inb_b);
                        fg_bucket_prep_fast(M_act, seg_ptrs, col_off, t_act, u_act, pk_i64, inb_b, row_len, inv_df, ffq0,
                                            bfmode, fd_mid, fd_rad, hf_mid, hf_rad,
                                            seg_fast, seg_pm, seg_pk_base, seg_base_f, seg_s1, seg_s2, seg_guard);
                        int32_t m = 0;
                        while (m < M_act) {
                            if (seg_fast[m]) {
                                int32_t m1 = m + 1;
                                while (m1 < M_act && m1 - m < FG_MC_STRIP && seg_fast[m1]) m1++;
                                int32_t cnt_m = m1 - m;
                                for (int32_t off = 0; off < bcnt; off += FG_MC_RBLK) {
                                    int32_t r_cnt = (bcnt - off < FG_MC_RBLK) ? (bcnt - off) : FG_MC_RBLK;
#if VN_ID_AVX512
                                    (use_fg512 ? fg_mc_r4_strip16_fast_x512 : fg_mc_r4_strip16_fast_avx2)(
                                        seg_pm + m, seg_s1 + m, seg_s2 + m,
                                        seg_base_f + m, seg_guard + m,
                                        t_act + m, u_act + m, pk_i64 + m, seg_pk_base + m,
                                        cnt_m, inv_df, ffq0, bfmode,
                                        p_r4_fi + blo + off, b_dfd + off, b_dhfdd + off,
                                        p_r4_fd + blo + off, p_r4_hfdd + blo + off,
                                        r_cnt, w_acc + off * 4, m == 0);
#else
                                    fg_mc_r4_strip16_fast_avx2(seg_pm + m, seg_s1 + m, seg_s2 + m,
                                                               seg_base_f + m, seg_guard + m,
                                                               t_act + m, u_act + m, pk_i64 + m, seg_pk_base + m,
                                                               cnt_m, inv_df, ffq0, bfmode,
                                                               p_r4_fi + blo + off, b_dfd + off, b_dhfdd + off,
                                                               p_r4_fd + blo + off, p_r4_hfdd + blo + off,
                                                               r_cnt, w_acc + off * 4, m == 0);
#endif
                                }
                                m = m1;
                            } else {
                                if (is_mcol && !have_col_ptrs) {
                                    for (int32_t mc = 0; mc < M_act; mc++) seg_col_ptrs[mc] = seg_ptrs[mc] + col_off;
                                    have_col_ptrs = 1;
                                }
                                const float *const *sp_use = is_mcol ? seg_col_ptrs : seg_ptrs;
                                int32_t m1 = m + 1;
                                while (m1 < M_act && m1 - m < FG_MC_STRIP && !seg_fast[m1]) m1++;
                                for (int32_t off = 0; off < bcnt; off += FG_MC_RBLK) {
                                    int32_t r_cnt = (bcnt - off < FG_MC_RBLK) ? (bcnt - off) : FG_MC_RBLK;
                                    fg_mc_r4_strip_avx2(sp_use, t_act, u_act, pk_i64, inb_b,
                                                        m, m1, row_len, inv_df, ffq0, bfmode, bhfdd,
                                                        p_r4_fi + blo + off, p_r4_fd + blo + off, p_r4_hfdd + blo + off,
                                                        p_r4_len + blo + off, r_cnt, w_acc + off * 4, m == 0);
                                }
                                m = m1;
                            }
                        }
                        for (int32_t r = 0; r < bcnt; r++) {
                            int len = (int)p_r4_len[blo + r];
                            const int32_t *outp = p_r4_out + (blo + r) * 4;
                            for (int l = 0; l < len; l++) stat[outp[l]] = w_acc[r * 4 + l];
                        }
                    }
                }
            }
            if (oom4) return VN_ENOMEM;
        }

        if (n_r8 > 0) {
            int oom8 = 0;
            #pragma omp parallel num_threads(n_thr) if (n_thr > 1 && n_b8 > 1)
            {
                vn_prec_thread_init();
                static _Thread_local unsigned char *w8_mbuf = NULL;
                static _Thread_local size_t w8_mcap = 0;
                static _Thread_local float *w8_acc = NULL;
                static _Thread_local int32_t w8_acc_cap = 0;
                static _Thread_local float *w8_df = NULL;
                static _Thread_local int32_t w8_df_cap = 0;

                size_t sz_mp  = ((size_t)M_act * sizeof(float *) + 63u) & ~(size_t)63u;
                size_t sz_mi8 = ((size_t)M_act * sizeof(int64_t) + 63u) & ~(size_t)63u;
                size_t sz_mf4 = ((size_t)M_act * sizeof(float)   + 63u) & ~(size_t)63u;
                size_t sz_mu1 = ((size_t)M_act * sizeof(uint8_t) + 63u) & ~(size_t)63u;
                size_t mneed = 2u * sz_mp + sz_mi8 + 4u * sz_mf4 + 2u * sz_mu1;
                if (mneed > w8_mcap) {
                    unsigned char *nm = (unsigned char *)malloc(mneed + 64u);
                    if (nm) { free(w8_mbuf); w8_mbuf = nm; w8_mcap = mneed; }
                }
                if (mneed > w8_mcap) {
                    #pragma omp atomic write
                    oom8 = 1;
                } else {
                    uintptr_t mp = ((uintptr_t)w8_mbuf + 63u) & ~(uintptr_t)63u;
                    const float **seg_pm       = (const float **)mp; mp += sz_mp;
                    const float **seg_col_ptrs = (const float **)mp; mp += sz_mp;
                    int64_t *seg_pk_base = (int64_t *)mp;      mp += sz_mi8;
                    float *seg_base_f    = (float *)mp;        mp += sz_mf4;
                    float *seg_s1        = (float *)mp;        mp += sz_mf4;
                    float *seg_s2        = (float *)mp;        mp += sz_mf4;
                    float *seg_guard     = (float *)mp;        mp += sz_mf4;
                    uint8_t *inb_b       = (uint8_t *)mp;      mp += sz_mu1;
                    uint8_t *seg_fast    = (uint8_t *)mp;

                    #pragma omp for schedule(dynamic, 1)
                    for (int b = 0; b < n_b8; b++) {
                        int32_t blo = r8_boff[b], bhi = r8_boff[b + 1];
                        int32_t bcnt = bhi - blo;
                        if (bcnt <= 0) continue;
                        const size_t col_off = is_mcol ? (size_t)r8_bcol[b] * sp_stride : (size_t)0;
                        int have_col_ptrs = 0;
                        if (bcnt > w8_acc_cap) {
                            float *na = (float *)aligned_alloc(64u, (((size_t)bcnt * 8u * sizeof(float) + 63u) & ~(size_t)63u));
                            if (!na) {
                                #pragma omp atomic write
                                oom8 = 1;
                                continue;
                            }
                            free(w8_acc); w8_acc = na; w8_acc_cap = bcnt;
                        }
                        if (bcnt > w8_df_cap) {
                            float *nd = (float *)aligned_alloc(64u, (((size_t)bcnt * 2u * sizeof(float) + 63u) & ~(size_t)63u));
                            if (!nd) {
                                #pragma omp atomic write
                                oom8 = 1;
                                continue;
                            }
                            free(w8_df); w8_df = nd; w8_df_cap = bcnt;
                        }
                        float *b_dfd = w8_df;
                        float *b_dhfdd = w8_df + bcnt;

                        int32_t fi_lo = p_r8_fi[blo], fi_hi = fi_lo;
                        double fd_lo = p_r8_fd[blo], fd_hi = fd_lo;
                        double hf_lo = p_r8_hfdd[blo], hf_hi = hf_lo;
                        for (int32_t r = blo + 1; r < bhi; r++) {
                            int32_t fi = p_r8_fi[r];
                            if (fi < fi_lo) fi_lo = fi;
                            if (fi > fi_hi) fi_hi = fi;
                            double fd = p_r8_fd[r], hf = p_r8_hfdd[r];
                            if (fd < fd_lo) fd_lo = fd;
                            if (fd > fd_hi) fd_hi = fd;
                            if (hf < hf_lo) hf_lo = hf;
                            if (hf > hf_hi) hf_hi = hf;
                        }
                        int bfmode = r8_bfmode[b];
                        double bhfdd = r8_bhfdd[b];
                        if (bfmode == 2 && hf_lo == hf_hi) {
                            bhfdd = hf_lo;
                            bfmode = (hf_lo == 0.0) ? 0 : 1;
                        }
                        double fd_mid = 0.5 * (fd_lo + fd_hi), fd_rad = 0.5 * (fd_hi - fd_lo);
                        double hf_mid = (bfmode == 1) ? bhfdd : (bfmode == 0 ? 0.0 : 0.5 * (hf_lo + hf_hi));
                        double hf_rad = (bfmode == 2) ? 0.5 * (hf_hi - hf_lo) : 0.0;
                        for (int32_t r = 0; r < bcnt; r++) b_dfd[r] = (float)(p_r8_fd[blo + r] - fd_mid);
                        if (bfmode == 2) {
                            for (int32_t r = 0; r < bcnt; r++) b_dhfdd[r] = (float)(p_r8_hfdd[blo + r] - hf_mid);
                        }
                        fg_bucket_inb(M_act, t_act, u_act, pk_i64, row_len, inv_df,
                                      fi_lo, fi_hi, fd_lo, fd_hi, hf_lo, hf_hi, 7, inb_b);
                        fg_bucket_prep_fast(M_act, seg_ptrs, col_off, t_act, u_act, pk_i64, inb_b, row_len, inv_df, ffq0,
                                            bfmode, fd_mid, fd_rad, hf_mid, hf_rad,
                                            seg_fast, seg_pm, seg_pk_base, seg_base_f, seg_s1, seg_s2, seg_guard);
                        int32_t m = 0;
                        while (m < M_act) {
                            if (seg_fast[m]) {
                                int32_t m1 = m + 1;
                                while (m1 < M_act && m1 - m < FG_MC_STRIP && seg_fast[m1]) m1++;
                                int32_t cnt_m = m1 - m;
                                for (int32_t off = 0; off < bcnt; off += FG_MC_RBLK) {
                                    int32_t r_cnt = (bcnt - off < FG_MC_RBLK) ? (bcnt - off) : FG_MC_RBLK;
#if VN_ID_AVX512
                                    (use_fg512 ? fg_mc_r8_strip16_fast_x512 : fg_mc_r8_strip16_fast_avx2)(
                                        seg_pm + m, seg_s1 + m, seg_s2 + m,
                                        seg_base_f + m, seg_guard + m,
                                        t_act + m, u_act + m, pk_i64 + m, seg_pk_base + m,
                                        cnt_m, inv_df, ffq0, bfmode,
                                        p_r8_fi + blo + off, b_dfd + off, b_dhfdd + off,
                                        p_r8_fd + blo + off, p_r8_hfdd + blo + off,
                                        r_cnt, w8_acc + off * 8, m == 0);
#else
                                    fg_mc_r8_strip16_fast_avx2(seg_pm + m, seg_s1 + m, seg_s2 + m,
                                                               seg_base_f + m, seg_guard + m,
                                                               t_act + m, u_act + m, pk_i64 + m, seg_pk_base + m,
                                                               cnt_m, inv_df, ffq0, bfmode,
                                                               p_r8_fi + blo + off, b_dfd + off, b_dhfdd + off,
                                                               p_r8_fd + blo + off, p_r8_hfdd + blo + off,
                                                               r_cnt, w8_acc + off * 8, m == 0);
#endif
                                }
                                m = m1;
                            } else {
                                if (is_mcol && !have_col_ptrs) {
                                    for (int32_t mc = 0; mc < M_act; mc++) seg_col_ptrs[mc] = seg_ptrs[mc] + col_off;
                                    have_col_ptrs = 1;
                                }
                                const float *const *sp_use = is_mcol ? seg_col_ptrs : seg_ptrs;
                                int32_t m1 = m + 1;
                                while (m1 < M_act && m1 - m < FG_MC_STRIP && !seg_fast[m1]) m1++;
                                for (int32_t off = 0; off < bcnt; off += FG_MC_RBLK) {
                                    int32_t r_cnt = (bcnt - off < FG_MC_RBLK) ? (bcnt - off) : FG_MC_RBLK;
                                    fg_mc_r8_strip_exact(sp_use, t_act, u_act, pk_i64, inb_b,
                                                         m, m1, row_len, inv_df, ffq0,
                                                         p_r8_fi + blo + off, p_r8_fd + blo + off, p_r8_hfdd + blo + off,
                                                         p_r8_len + blo + off, r_cnt, w8_acc + off * 8, m == 0);
                                }
                                m = m1;
                            }
                        }
                        for (int32_t r = 0; r < bcnt; r++) {
                            int len = (int)p_r8_len[blo + r];
                            const int32_t *outp = p_r8_out + (blo + r) * 8;
                            for (int l = 0; l < len; l++) stat[outp[l]] = w8_acc[r * 8 + l];
                        }
                    }
                }
            }
            if (oom8) return VN_ENOMEM;
        }

        if (n_r1 > 0) {
            int oom1 = 0;
            #pragma omp parallel num_threads(n_thr) if (n_thr > 1 && n_b1 > 1)
            {
                vn_prec_thread_init();
                static _Thread_local unsigned char *w1_mbuf = NULL;
                static _Thread_local size_t w1_mcap = 0;
                static _Thread_local float *w1_acc = NULL;
                static _Thread_local int32_t w1_acc_cap = 0;
                static _Thread_local float *w1_df = NULL;
                static _Thread_local int32_t w1_df_cap = 0;

                size_t sz_mp  = ((size_t)M_act * sizeof(float *) + 63u) & ~(size_t)63u;
                size_t sz_mi8 = ((size_t)M_act * sizeof(int64_t) + 63u) & ~(size_t)63u;
                size_t sz_mf4 = ((size_t)M_act * sizeof(float)   + 63u) & ~(size_t)63u;
                size_t sz_mu1 = ((size_t)M_act * sizeof(uint8_t) + 63u) & ~(size_t)63u;
                size_t mneed = 2u * sz_mp + sz_mi8 + 4u * sz_mf4 + 2u * sz_mu1;
                if (mneed > w1_mcap) {
                    unsigned char *nm = (unsigned char *)malloc(mneed + 64u);
                    if (nm) { free(w1_mbuf); w1_mbuf = nm; w1_mcap = mneed; }
                }
                if (mneed > w1_mcap) {
                    #pragma omp atomic write
                    oom1 = 1;
                } else {
                    uintptr_t mp = ((uintptr_t)w1_mbuf + 63u) & ~(uintptr_t)63u;
                    const float **seg_pm       = (const float **)mp; mp += sz_mp;
                    const float **seg_col_ptrs = (const float **)mp; mp += sz_mp;
                    int64_t *seg_pk_base = (int64_t *)mp;      mp += sz_mi8;
                    float *seg_base_f    = (float *)mp;        mp += sz_mf4;
                    float *seg_s1        = (float *)mp;        mp += sz_mf4;
                    float *seg_s2        = (float *)mp;        mp += sz_mf4;
                    float *seg_guard     = (float *)mp;        mp += sz_mf4;
                    uint8_t *inb_b       = (uint8_t *)mp;      mp += sz_mu1;
                    uint8_t *seg_fast    = (uint8_t *)mp;

                    #pragma omp for schedule(dynamic, 1)
                    for (int b = 0; b < n_b1; b++) {
                        int32_t blo = r1_boff[b], bhi = r1_boff[b + 1];
                        int32_t bcnt = bhi - blo;
                        if (bcnt <= 0) continue;
                        const size_t col_off = is_mcol ? (size_t)r1_bcol[b] * sp_stride : (size_t)0;
                        int have_col_ptrs = 0;
                        if (bcnt > w1_acc_cap) {
                            float *na = (float *)aligned_alloc(64u, (((size_t)bcnt * sizeof(float) + 63u) & ~(size_t)63u));
                            if (!na) {
                                #pragma omp atomic write
                                oom1 = 1;
                                continue;
                            }
                            free(w1_acc); w1_acc = na; w1_acc_cap = bcnt;
                        }
                        if (bcnt > w1_df_cap) {
                            float *nd = (float *)aligned_alloc(64u, (((size_t)bcnt * 2u * sizeof(float) + 63u) & ~(size_t)63u));
                            if (!nd) {
                                #pragma omp atomic write
                                oom1 = 1;
                                continue;
                            }
                            free(w1_df); w1_df = nd; w1_df_cap = bcnt;
                        }
                        float *b_dfd = w1_df;
                        float *b_dhfdd = w1_df + bcnt;

                        int32_t fi_lo = p_r1_fi[blo], fi_hi = fi_lo;
                        double fd_lo = p_r1_fd[blo], fd_hi = fd_lo;
                        double hf_lo = p_r1_hfdd[blo], hf_hi = hf_lo;
                        for (int32_t r = blo + 1; r < bhi; r++) {
                            int32_t fi = p_r1_fi[r];
                            if (fi < fi_lo) fi_lo = fi;
                            if (fi > fi_hi) fi_hi = fi;
                            double fd = p_r1_fd[r], hf = p_r1_hfdd[r];
                            if (fd < fd_lo) fd_lo = fd;
                            if (fd > fd_hi) fd_hi = fd;
                            if (hf < hf_lo) hf_lo = hf;
                            if (hf > hf_hi) hf_hi = hf;
                        }
                        fg_bucket_inb(M_act, t_act, u_act, pk_i64, row_len, inv_df,
                                      fi_lo, fi_hi, fd_lo, fd_hi, hf_lo, hf_hi, 0, inb_b);
                        if (all_q_eq) {
                            int bfmode = r1_bfmode[b];
                            double bhfdd = r1_bhfdd[b];
                            if (bfmode == 2 && hf_lo == hf_hi) {
                                bhfdd = hf_lo;
                                bfmode = (hf_lo == 0.0) ? 0 : 1;
                            }
                            double fd_mid = 0.5 * (fd_lo + fd_hi), fd_rad = 0.5 * (fd_hi - fd_lo);
                            double hf_mid = (bfmode == 1) ? bhfdd : (bfmode == 0 ? 0.0 : 0.5 * (hf_lo + hf_hi));
                            double hf_rad = (bfmode == 2) ? 0.5 * (hf_hi - hf_lo) : 0.0;
                            for (int32_t r = 0; r < bcnt; r++) b_dfd[r] = (float)(p_r1_fd[blo + r] - fd_mid);
                            if (bfmode == 2) {
                                for (int32_t r = 0; r < bcnt; r++) b_dhfdd[r] = (float)(p_r1_hfdd[blo + r] - hf_mid);
                            }
                            fg_bucket_prep_fast(M_act, seg_ptrs, col_off, t_act, u_act, pk_i64, inb_b, row_len, inv_df, ffq0,
                                                bfmode, fd_mid, fd_rad, hf_mid, hf_rad,
                                                seg_fast, seg_pm, seg_pk_base, seg_base_f, seg_s1, seg_s2, seg_guard);
                            int32_t m = 0;
                            while (m < M_act) {
                                if (seg_fast[m]) {
                                    int32_t m1 = m + 1;
                                    while (m1 < M_act && m1 - m < FG_MC_STRIP && seg_fast[m1]) m1++;
                                    int32_t cnt_m = m1 - m;
                                    for (int32_t off = 0; off < bcnt; off += FG_MC_RBLK) {
                                        int32_t r_cnt = (bcnt - off < FG_MC_RBLK) ? (bcnt - off) : FG_MC_RBLK;
#if VN_ID_AVX512
                                        (use_fg512 ? fg_mc_r1_strip16_fast_x512 : fg_mc_r1_strip16_fast_avx2)(
                                            seg_pm + m, seg_s1 + m, seg_s2 + m,
                                            seg_base_f + m, seg_guard + m,
                                            t_act + m, u_act + m, pk_i64 + m, seg_pk_base + m,
                                            cnt_m, inv_df, ffq0, bfmode,
                                            p_r1_fi + blo + off, b_dfd + off, b_dhfdd + off,
                                            p_r1_fd + blo + off, p_r1_hfdd + blo + off,
                                            r_cnt, w1_acc + off, m == 0);
#else
                                        fg_mc_r1_strip16_fast_avx2(seg_pm + m, seg_s1 + m, seg_s2 + m,
                                                                   seg_base_f + m, seg_guard + m,
                                                                   t_act + m, u_act + m, pk_i64 + m, seg_pk_base + m,
                                                                   cnt_m, inv_df, ffq0, bfmode,
                                                                   p_r1_fi + blo + off, b_dfd + off, b_dhfdd + off,
                                                                   p_r1_fd + blo + off, p_r1_hfdd + blo + off,
                                                                   r_cnt, w1_acc + off, m == 0);
#endif
                                    }
                                    m = m1;
                                } else {
                                    if (is_mcol && !have_col_ptrs) {
                                        for (int32_t mc = 0; mc < M_act; mc++) seg_col_ptrs[mc] = seg_ptrs[mc] + col_off;
                                        have_col_ptrs = 1;
                                    }
                                    const float *const *sp_use = is_mcol ? seg_col_ptrs : seg_ptrs;
                                    int32_t m1 = m + 1;
                                    while (m1 < M_act && m1 - m < FG_MC_STRIP && !seg_fast[m1]) m1++;
                                    for (int32_t off = 0; off < bcnt; off += FG_MC_RBLK) {
                                        int32_t r_cnt = (bcnt - off < FG_MC_RBLK) ? (bcnt - off) : FG_MC_RBLK;
                                        fg_mc_r1_strip_avx2(sp_use, t_act, u_act, pk_i64, inb_b,
                                                            m, m1, row_len, inv_df, 1, ffq0, bfmode, bhfdd,
                                                            p_r1_fi + blo + off, NULL,
                                                            p_r1_fd + blo + off, p_r1_hfdd + blo + off,
                                                            r_cnt, w1_acc + off, m == 0);
                                    }
                                    m = m1;
                                }
                            }
                        } else {
                            if (is_mcol && !have_col_ptrs) {
                                for (int32_t mc = 0; mc < M_act; mc++) seg_col_ptrs[mc] = seg_ptrs[mc] + col_off;
                                have_col_ptrs = 1;
                            }
                            const float *const *sp_use = is_mcol ? seg_col_ptrs : seg_ptrs;
                            for (int32_t m0 = 0; m0 < M_act; m0 += FG_MC_STRIP) {
                                int32_t m1 = (m0 + FG_MC_STRIP < M_act) ? (m0 + FG_MC_STRIP) : M_act;
                                for (int32_t off = 0; off < bcnt; off += FG_MC_RBLK) {
                                    int32_t r_cnt = (bcnt - off < FG_MC_RBLK) ? (bcnt - off) : FG_MC_RBLK;
                                    fg_mc_r1_strip_avx2(sp_use, t_act, u_act, pk_i64, inb_b,
                                                        m0, m1, row_len, inv_df, 0, ffq0, r1_bfmode[b], r1_bhfdd[b],
                                                        p_r1_fi + blo + off, r1_ffq ? (r1_ffq + blo + off) : NULL,
                                                        p_r1_fd + blo + off, p_r1_hfdd + blo + off,
                                                        r_cnt, w1_acc + off, m0 == 0);
                                }
                            }
                        }
                        for (int32_t r = 0; r < bcnt; r++) stat[p_r1_out[blo + r]] = w1_acc[r];
                    }
                }
            }
            if (oom1) return VN_ENOMEM;
        }
        body_st = VN_OK;
        body_done = 1;
    }
#else
    (void)use_avx2;
    (void)all_fdd_zero;
    (void)f_monotone;
    (void)ffq0;
    (void)n_col;
    (void)n_const;
    (void)tls_r1_buf;
    (void)tls_r1_cap;
    (void)r4_fi; (void)r1_fi; (void)r4_fd; (void)r4_hfdd; (void)r1_fd; (void)r1_hfdd;
    (void)r4_out; (void)r1_out; (void)r1_fq; (void)r4_len; (void)r4_col; (void)r1_col;
    (void)r8_fi; (void)r8_fd; (void)r8_hfdd; (void)r8_out; (void)r8_len; (void)r8_col;
    (void)t8_fi; (void)t8_fd; (void)t8_hfdd; (void)t8_out; (void)t8_len;
    (void)fg_sort_class_by_foff;
#endif

    /* Exact scalar twin (bit-identical to AVX2 path & main's class-batched path). */
    if (!body_done) {
        int n_thr = (n_cls_const < max_threads) ? n_cls_const : max_threads;
        if (n_thr < 1) n_thr = 1;
        int oom = 0;
        #pragma omp parallel num_threads(n_thr) if (n_thr > 1)
        {
            vn_prec_thread_init();
            int64_t *d_int_s = (int64_t *)malloc((size_t)M_act * sizeof(int64_t));
            int32_t *tm_s    = (int32_t *)malloc((size_t)M_act * sizeof(int32_t));
            if (!d_int_s || !tm_s) {
                #pragma omp atomic write
                oom = 1;
            } else {
                #pragma omp for schedule(dynamic, 1)
                for (int32_t c = 0; c < n_cls; c++) {
                    if (is_mcol && cls_col[c] < 0) continue;
                    const size_t col_off = is_mcol ? (size_t)cls_col[c] * sp_stride : (size_t)0;
                    int32_t a = cls_off[c], b = cls_off[c + 1];
                    if (b <= a) continue;
                    double fd = cls_fd[c], hfdd = 0.5 * cls_fdd[c];
                    for (int32_t m = 0; m < M_act; m++) {
                        int64_t di_m = 0;
                        fg_seg_split_scalar(fd, hfdd, t_act[m], inv_df, u_act[m], &di_m, &tm_s[m]);
                        d_int_s[m] = di_m + pk_i64[m];
                    }
                    for (int32_t j = a; j < b; j++) {
                        int32_t fo = ord_foff[j], fq = all_q_eq ? fq0_i : ord_fq[j];
                        float s = 0.0f;
                        for (int32_t m = 0; m < M_act; m++) {
                            int64_t idx = d_int_s[m] + (int64_t)fo + (fq > tm_s[m] ? 1 : 0);
                            if (idx >= 0 && idx < row_len) s += seg_ptrs[m][col_off + (size_t)idx];
                        }
                        stat[ord_idx[j]] = s;
                    }
                }
            }
            free(d_int_s);
            free(tm_s);
        }
        body_st = oom ? VN_ENOMEM : VN_OK;
    }
    if (body_st != VN_OK) return body_st;

    /* Run residual column-changing templates (if any) once through today's multi-column class strips. */
    if (is_mcol && n_res > 0) {
        vn_templates sub;
        memset(&sub, 0, sizeof sub);
        sub.n = n_res;
        sub.cap = n_res;
        sub.lam[0] = res_f;
        sub.lam[1] = res_fd;
        sub.lam[2] = res_fdd;
        const int off_prev = vn_mcfg_off;
        vn_mcfg_off = 1;
        vn_status rs = vn_incoh_direct_list(spec, sp, &sub, res_stat, NULL);
        vn_mcfg_off = off_prev;
        if (rs != VN_OK) return rs;
        for (int64_t q = 0; q < n_res; q++) stat[res_idx[q]] = res_stat[q];
    }
#ifdef VN_MCFG_SELFCHECK
    if (is_mcol)
        fprintf(stderr, "MCFGSTAT n=%lld M=%d ncol=%d residual=%lld\n", (long long)n, M_act, n_col, (long long)n_res);
#endif
    return VN_OK;
}

    /* Multi-column: fused directly into fg_incoh_direct_list above (zero per-column re-entry or pre/post scatter). */

vn_status vn_incoh_direct_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl,
                               float *stat, vn_counters *cnt) {
    vn_status vs = vn_comb_validate_spectra(sp, VN_EMIT_POWER, spec->N);
    if (vs != VN_OK) return vs;
    if (tpl->n == 0) return VN_OK;

    const int32_t N = spec->N;
    const int32_t s_start = (sp->n_seg - N) / 2;
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t seg_stride = (size_t)sp->n_col * (size_t)sp->stride;
    const double df = 1.0 / ((double)sp->P * sp->T_seg);
    const double inv_df = 1.0 / df;
    const int use_avx2 = vn_comb_use_avx2(spec->backend);
#if VN_ID_AVX512
    /* 0: AVX2 vgatherdps strips; 1: 8-class scalar-load-gather strips; 2: 16-class AVX-512 strips (default where
     * load-gathers are enabled; VERNIER_LIST16=0 keeps the 8-class _ldg strips) */
    int use_ldg = use_avx2 && vn_id_ldgather_enabled();
#if VN_ID_AVX512
    if (use_ldg) {
        const char *e16 = getenv("VERNIER_LIST16");
        if (!(e16 && e16[0] == '0')) use_ldg = 2;
    }
#endif
#else
#define incoh_list_cls4_strip_ldg incoh_list_cls4_strip_avx2
#define incoh_list_cls3_strip_ldg incoh_list_cls3_strip_avx2
#define incoh_list_cls2_strip_ldg incoh_list_cls2_strip_avx2
#define incoh_list_cls1_strip_ldg incoh_list_cls1_strip_avx2
#define incoh_list_cls4_strip_x16 incoh_list_cls4_strip_avx2
#define incoh_list_cls3_strip_x16 incoh_list_cls3_strip_avx2
#define incoh_list_cls2_strip_x16 incoh_list_cls2_strip_avx2
#define incoh_list_cls1_strip_x16 incoh_list_cls1_strip_avx2
    const int use_ldg = 0;
    (void)use_ldg;   /* the strip call sites are AVX2-only */
#endif

    vn_col_lookup col_lk;
    vn_col_lookup_init(&col_lk, sp);

    int32_t *act_s = (int32_t *)malloc((size_t)N * sizeof(int32_t));
    if (!act_s) return VN_ENOMEM;
    int32_t M_act = 0;
    for (int32_t g = 0; g < N; g++) {
        int32_t s = s_start + g;
        if (!sp->seg_active || sp->seg_active[s]) act_s[M_act++] = s;
    }

    if (M_act == 0) {
        memset(stat, 0, (size_t)tpl->n * sizeof(float));
        free(act_s);
        vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
        return VN_OK;
    }

    const int use_batch = (spec->variant == VN_VAR_CHILD_BATCH || spec->variant == VN_VAR_SHARED ||
                           (spec->variant == VN_VAR_AUTO && tpl->n >= 8));

    if (!use_batch) {
        #pragma omp parallel
        {
            vn_prec_thread_init();
            #pragma omp for schedule(static)
            for (int64_t i = 0; i < tpl->n; i++) {
                double f = tpl->lam[0][i], fd = tpl->lam[1][i], fdd = tpl->lam[2][i];
                float sum = 0.0f;
                for (int32_t m = 0; m < M_act; m++) {
                    int32_t s = act_s[m];
                    double t = sp->t_mid[s];
                    int32_t ci = vn_col_lookup_find_seg(&col_lk, s, fd + fdd * t, fdd);
                    double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                    int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                    double nu = f + fd * t + 0.5 * fdd * t * t;
                    int64_t idx = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                    if (idx >= 0 && idx < row_len) {
                        sum += sp->data[((size_t)s * (size_t)sp->n_col + (size_t)ci) * (size_t)sp->stride +
                                        (size_t)idx];
                    }
                }
                stat[i] = sum;
            }
        }
        free(act_s);
        vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
        vn_count(cnt, VN_U_SUM_TERM, (uint64_t)tpl->n * (uint64_t)M_act);
        return VN_OK;
    }

    const double fd0 = tpl->lam[1][0], fdd0 = tpl->lam[2][0];
    int single_class = 1;
    double fmin_d = tpl->lam[0][0], fmax_d = fmin_d;
    double fdmin_d = fd0, fdmax_d = fd0, fddmin_d = fdd0, fddmax_d = fdd0;
    /* Single-column multi-class lists take the fftgrid path first, with its early
     * class check (no full min / max scan); the many-class path below serves multi-column (lattice) lists. */
    if (sp->n_col == 1 && tpl->n >= 8) {
        int multi = 0;
        for (int64_t i = 1; i < tpl->n; i++) {
            if (tpl->lam[1][i] != fd0 || tpl->lam[2][i] != fdd0) {
                multi = 1;
                break;
            }
        }
        if (multi) {
            vn_status fg_st = fg_incoh_direct_list(spec, sp, tpl, NULL, act_s, M_act, row_len, seg_stride, inv_df, use_avx2, stat);
            if (fg_st == VN_OK) {
                free(act_s);
                vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
                vn_count(cnt, VN_U_SUM_TERM, (uint64_t)tpl->n * (uint64_t)M_act);
                return VN_OK;
            }
            if (fg_st != VN_ENOTIMPL) {
                free(act_s);
                return fg_st;
            }
        }
    }
    /* Fused multi-column FFT-grid list path (one call across all columns + residual list). */
    if (sp->n_col > 1 && !sp->col_fd_u && tpl->n >= 8 && !vn_mcfg_off && vn_mcfg_enabled()) {
        int multi = 0;
        for (int64_t i = 1; i < tpl->n; i++) {
            if (tpl->lam[1][i] != fd0 || tpl->lam[2][i] != fdd0) {
                multi = 1;
                break;
            }
        }
        if (multi) {
            vn_status fg_st = fg_incoh_direct_list(spec, sp, tpl, &col_lk, act_s, M_act, row_len, seg_stride, inv_df, use_avx2, stat);
#ifdef VN_MCFG_SELFCHECK
            {
                /* self-check build: rerun the list on today's path and compare bit for bit */
                float *ref = (float *)malloc((size_t)tpl->n * sizeof(float));
                if (ref) {
                    vn_mcfg_off = 1;
                    vn_status rs = vn_incoh_direct_list(spec, sp, tpl, ref, NULL);
                    vn_mcfg_off = 0;   /* top-level call only (fg_mcol_list restores its own) */
                    int64_t bad = -1;
                    if (fg_st == VN_OK && rs == VN_OK) {
                        for (int64_t i = 0; i < tpl->n; i++) {
                            if (memcmp(ref + i, stat + i, 4) != 0) { bad = i; break; }
                        }
                    }
                    fprintf(stderr, "MCFGCHECK n=%lld ncol=%d M=%d st=%d ref=%d %s\n", (long long)tpl->n, sp->n_col,
                            M_act, (int)fg_st, (int)rs, bad < 0 ? "SAME" : "DIFF");
                    if (bad >= 0) {
                        fprintf(stderr, "MCFGCHECK first diff i=%lld new=%.9g ref=%.9g\n", (long long)bad,
                                (double)stat[bad], (double)ref[bad]);
                        abort();
                    }
                    free(ref);
                }
            }
#endif
            if (fg_st == VN_OK) {
                free(act_s);
                vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
                vn_count(cnt, VN_U_SUM_TERM, (uint64_t)tpl->n * (uint64_t)M_act);
                return VN_OK;
            }
            if (fg_st != VN_ENOTIMPL) {
                free(act_s);
                return fg_st;
            }
        }
    }
    for (int64_t i = 0; i < tpl->n; i++) {
        double fi_v = tpl->lam[0][i], fdi_v = tpl->lam[1][i], fddi_v = tpl->lam[2][i];
        if (fi_v < fmin_d) fmin_d = fi_v;
        if (fi_v > fmax_d) fmax_d = fi_v;
        if (fdi_v != fd0 || fddi_v != fdd0) {
            single_class = 0;
            if (fdi_v < fdmin_d) fdmin_d = fdi_v;
            if (fdi_v > fdmax_d) fdmax_d = fdi_v;
            if (fddi_v < fddmin_d) fddmin_d = fddi_v;
            if (fddi_v > fddmax_d) fddmax_d = fddi_v;
        }
    }

    /* Direct multi-class path for lattice child batches (many distinct (fd, fdd) classes, mean_clen < 12):
     * skips O(n log n) qsort and millions of per-class setup/ceil() calls; vectorizes 8 arbitrary templates
     * per AVX2 gather in 16-segment L2-resident strips using exact split/carry bin arithmetic (EXACT,
     * bit-identical to the class-batched path and GPU). */
    if (!single_class && child_has_many_classes(tpl)) {
#if VN_COMB_AVX2
        int pk_ok = (seg_stride <= (size_t)INT32_MAX && row_len <= (int64_t)INT32_MAX && col_lk.uniform_1d &&
                     fabs(fmin_d * inv_df) < 1.0e9 && fabs(fmax_d * inv_df) < 1.0e9);
        if (use_avx2 && pk_ok) {
            const float **seg_ptrs = (const float **)malloc((size_t)M_act * sizeof(float *));
            double *t_act = (double *)malloc((size_t)M_act * sizeof(double));
            double *t_half = (double *)malloc((size_t)M_act * sizeof(double));
            double *u_act = (double *)malloc((size_t)M_act * sizeof(double));
            double *fd0_act = (double *)malloc((size_t)M_act * sizeof(double));
            int32_t *pk_act = (int32_t *)malloc((size_t)M_act * sizeof(int32_t));
            uint8_t *seg_inb = (uint8_t *)malloc((size_t)M_act * sizeof(uint8_t));
            if (seg_ptrs && t_act && t_half && u_act && fd0_act && pk_act && seg_inb) {
                int all_u_zero = 1;
                int all_i32_ok = 1;
                int64_t fi_min = (int64_t)floor(fmin_d * inv_df);
                int64_t fi_max = (int64_t)floor(fmax_d * inv_df) + 1;
                for (int32_t m = 0; m < M_act; m++) {
                    int32_t s = act_s[m];
                    double t = sp->t_mid[s];
                    double t2 = 0.5 * t * t;
                    double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                    int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                    int64_t pk = (int64_t)sp->pad_bins - k0s;
                    if (pk < -1000000000ll || pk > 1000000000ll) { all_i32_ok = 0; break; }
                    if (u_s != 0.0) all_u_zero = 0;
                    double d_lo = (t >= 0.0 ? fdmin_d * t : fdmax_d * t) + fddmin_d * t2;
                    double d_hi = (t >= 0.0 ? fdmax_d * t : fdmin_d * t) + fddmax_d * t2;
                    double db_lo = d_lo * inv_df - u_s + 0.5;
                    double db_hi = d_hi * inv_df - u_s + 0.5;
                    if (fabs(db_lo) >= 1.0e9 || fabs(db_hi) >= 1.0e9) { all_i32_ok = 0; break; }
                    int64_t idx_lo = fi_min + (int64_t)floor(db_lo) + pk;
                    int64_t idx_hi = fi_max + (int64_t)floor(db_hi) + pk + 2;
                    seg_ptrs[m] = sp->data + (size_t)s * seg_stride;
                    t_act[m] = t;
                    t_half[m] = 0.5 * t;
                    u_act[m] = u_s;
                    fd0_act[m] = col_lk.fd0 + (sp->col_fd_u ? sp->col_fd_u[s] * sp->col_dfd : 0.0);
                    pk_act[m] = (int32_t)pk;
                    seg_inb[m] = (uint8_t)(idx_lo >= 2 && idx_hi <= row_len - 3);
                }
                if (all_i32_ok) {
                    const int32_t MC_STRIP = 16;
                    const int64_t MC_CH_SZ = 32768;
                    const int64_t MC_TBLK = 2048;
                    const int64_t n_tpl = tpl->n;
                    const int32_t n_col = sp->n_col;
                    const int32_t stride_i32 = (int32_t)sp->stride;
                    const double fd0_lk = col_lk.fd0;
                    const double inv_dfd = col_lk.inv_dfd;
                    const double *f_src = tpl->lam[0], *fd_src = tpl->lam[1], *fdd_src = tpl->lam[2];
                    int n_thr = 1;
#ifdef _OPENMP
                    n_thr = omp_get_max_threads();
                    if (n_thr < 1) n_thr = 1;
                    int64_t max_t = n_tpl / 512;
                    if (max_t < 1) max_t = 1;
                    if ((int64_t)n_thr > max_t) n_thr = (int)max_t;
#endif
                    int mc_oom = 0;
                    #pragma omp parallel num_threads(n_thr) if (n_thr > 1)
                    {
                        vn_prec_thread_init();
                        int tid = 0, nt_act = 1;
#ifdef _OPENMP
                        tid = omp_get_thread_num();
                        nt_act = omp_get_num_threads();
#endif
                        int64_t i_lo = ((n_tpl * (int64_t)tid) / nt_act) & ~7ll;
                        int64_t i_hi = (tid + 1 == nt_act) ? n_tpl : (((n_tpl * (int64_t)(tid + 1)) / nt_act) & ~7ll);
                        if (i_lo < i_hi) {
                            /* Reusable per-thread L2/L3-resident chunk scratch (avoids mmap page-faults across batches). */
                            static _Thread_local unsigned char *tls_mc_buf = NULL;
                            static _Thread_local size_t tls_mc_cap = 0;
                            int64_t max_cn = i_hi - i_lo;
                            if (max_cn > MC_CH_SZ) max_cn = MC_CH_SZ;
                            int64_t max_H = 64;
                            while (max_H < max_cn) max_H <<= 1;
                            typedef struct { uint64_t ufd, ufdd; int32_t hd, cnt; } mc_cls_rec;
                            size_t sz_i4 = ((size_t)max_cn * sizeof(int32_t) + 63u) & ~(size_t)63u;
                            size_t sz_ip = ((size_t)(max_cn + 128) * sizeof(int32_t) + 63u) & ~(size_t)63u;
                            size_t sz_d8 = ((size_t)max_cn * sizeof(double) + 63u) & ~(size_t)63u;
                            size_t sz_dp = ((size_t)(max_cn + 64) * sizeof(double) + 63u) & ~(size_t)63u;
                            size_t sz_cr = ((size_t)max_cn * sizeof(mc_cls_rec) + 63u) & ~(size_t)63u;
                            size_t sz_ht = ((size_t)max_H * sizeof(uint32_t) + 63u) & ~(size_t)63u;
                            size_t sz_b2 = ((size_t)max_cn * sizeof(uint16_t) + 63u) & ~(size_t)63u;
                            size_t sz_mp = ((size_t)M_act * sizeof(float *) + 63u) & ~(size_t)63u;
                            size_t sz_mc = ((size_t)M_act * sizeof(int32_t) + 63u) & ~(size_t)63u;
                            size_t need = 6u * sz_i4 + 4u * sz_ip + 2u * sz_d8 + 2u * sz_dp + sz_cr + sz_ht + sz_b2 + sz_mp + sz_mc;
                            if (need > tls_mc_cap) {
                                void *nb = NULL;
                                if (posix_memalign(&nb, 64, need) == 0 && nb) {
                                    free(tls_mc_buf);
                                    tls_mc_buf = (unsigned char *)nb;
                                    tls_mc_cap = need;
                                }
                            }
                            if (!tls_mc_buf || need > tls_mc_cap) {
                                #pragma omp atomic write
                                mc_oom = 1;
                            } else {
                                size_t off_b = 0;
                                int32_t *fi_raw   = (int32_t *)(tls_mc_buf + off_b); off_b += sz_i4;
                                int32_t *fq_raw   = (int32_t *)(tls_mc_buf + off_b); off_b += sz_i4;
                                int32_t *fi_b     = (int32_t *)(tls_mc_buf + off_b); off_b += sz_i4;
                                int32_t *fq_b     = (int32_t *)(tls_mc_buf + off_b); off_b += sz_i4;
                                int32_t *perm     = (int32_t *)(tls_mc_buf + off_b); off_b += sz_i4;
                                float   *stat_b   = (float   *)(tls_mc_buf + off_b); off_b += sz_i4;
                                int32_t *g_fi     = (int32_t *)(tls_mc_buf + off_b); off_b += sz_ip;
                                int32_t *g_fq     = (int32_t *)(tls_mc_buf + off_b); off_b += sz_ip;
                                int32_t *g_idx    = (int32_t *)(tls_mc_buf + off_b); off_b += sz_ip;
                                float   *g_acc    = (float   *)(tls_mc_buf + off_b); off_b += sz_ip;
                                double  *fd_b     = (double  *)(tls_mc_buf + off_b); off_b += sz_d8;
                                double  *fdd_b    = (double  *)(tls_mc_buf + off_b); off_b += sz_d8;
                                double  *g_fd     = (double  *)(tls_mc_buf + off_b); off_b += sz_dp;
                                double  *g_fdd    = (double  *)(tls_mc_buf + off_b); off_b += sz_dp;
                                mc_cls_rec *crec  = (mc_cls_rec *)(tls_mc_buf + off_b); off_b += sz_cr;
                                uint32_t *ht_slot = (uint32_t *)(tls_mc_buf + off_b); off_b += sz_ht;
                                uint16_t *bidx    = (uint16_t *)(tls_mc_buf + off_b); off_b += sz_b2;
                                const float **b_ptrs = (const float **)(tls_mc_buf + off_b); off_b += sz_mp;
                                int32_t *b_const_ci  = (int32_t *)(tls_mc_buf + off_b);
                                /* Alias next_idx/cls_ord with unused fi_b/fq_b during class-grouped path. */
                                int32_t *next_idx = fi_b;
                                int32_t *cls_ord  = fq_b;

                                double t_abs_max = 0.0;
                                for (int32_t m = 0; m < M_act; m++) {
                                    double ta = fabs(t_act[m]);
                                    if (ta > t_abs_max) t_abs_max = ta;
                                }

                                for (int64_t ch0 = i_lo; ch0 < i_hi; ch0 += MC_CH_SZ) {
                                    int64_t ch1 = (ch0 + MC_CH_SZ < i_hi) ? (ch0 + MC_CH_SZ) : i_hi;
                                    int64_t cn = ch1 - ch0;
#if VN_ID_AVX512
                                    if (use_ldg == 2) mc_split_f_chunk_x512(f_src + ch0, cn, inv_df, fi_raw, fq_raw);
                                    else
#endif
                                    mc_split_f_chunk_avx2(f_src + ch0, cn, inv_df, fi_raw, fq_raw);

                                    /* O(cn) L2-resident compact 32-bit tagged hash-table grouping (256 KB max). */
                                    int64_t H = 64;
                                    while (H < cn) H <<= 1;
                                    uint32_t hmask = (uint32_t)(H - 1);
                                    int32_t cls_lim = (int32_t)((cn * 3) / 4);
                                    if (cls_lim > (int32_t)((H * 3) / 4)) cls_lim = (int32_t)((H * 3) / 4);
                                    if (cls_lim > 65534) cls_lim = 65534;
                                    int32_t n_cls = 0;
                                    int cls_ok = (cn >= 64);
                                    const double *fd_ch = fd_src + ch0, *fdd_ch = fdd_src + ch0;
                                    if (cls_ok) {
                                        memset(ht_slot, 0, (size_t)H * sizeof(uint32_t));
                                        for (int64_t k = 0; k < cn; k++) {
                                            if (k + 12 < cn) {
                                                uint64_t p1 = 0, p2 = 0;
                                                memcpy(&p1, fd_ch + k + 12, 8);
                                                memcpy(&p2, fdd_ch + k + 12, 8);
                                                uint64_t phv = (p1 * 0x9E3779B97F4A7C15ull) ^ (p2 * 0xBF58476D1CE4E5B9ull);
                                                phv ^= phv >> 33;
                                                __builtin_prefetch(&ht_slot[(uint32_t)phv & hmask], 0, 1);
                                            }
                                            uint64_t u1 = 0, u2 = 0;
                                            memcpy(&u1, fd_ch + k, 8);
                                            memcpy(&u2, fdd_ch + k, 8);
                                            uint64_t hv = (u1 * 0x9E3779B97F4A7C15ull) ^ (u2 * 0xBF58476D1CE4E5B9ull);
                                            hv ^= hv >> 33;
                                            uint32_t tag = (uint32_t)(hv >> 48);
                                            uint32_t pos = (uint32_t)hv & hmask;
                                            int32_t cid;
                                            for (;;) {
                                                uint32_t sl = ht_slot[pos];
                                                if (sl == 0) {
                                                    if (n_cls >= cls_lim) { cls_ok = 0; goto mc_cls_done; }
                                                    cid = n_cls++;
                                                    ht_slot[pos] = (tag << 16) | (uint32_t)(cid + 1);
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
                                            next_idx[k] = crec[cid].hd;
                                            crec[cid].hd = (int32_t)k;
                                            crec[cid].cnt++;
                                        }
                                    }
                                mc_cls_done:
                                    if (cls_ok) {
                                        /* Class-grouped 8-class x K-template AVX2 path (K in {4,3,2,1}):
                                         * shares exact (di, tq-1, col) across all K templates of each class. */
                                        int32_t B = 1;
                                        int32_t boff[513];
                                        double b_fdmin[512], b_fdmax[512], b_fddmin[512], b_fddmax[512];
                                        if (n_col > 1 && fdmax_d > fdmin_d && n_cls >= 64) {
                                            /* Keep chunk L2-resident (32K) and <= 64 buckets for dense 16-class groups,
                                             * while balancing (B_fd, B_fdd) when n_col * B_fdd > 64 instead of collapsing
                                             * B_fdd to 1 (which otherwise sweeps all n_col columns at outer segments). */
                                            const int32_t MC_BMAX = 64;
                                            const double abs_inv_dfd = fabs(inv_dfd);
                                            const double fdd_cols = (fddmax_d > fddmin_d && t_abs_max > 0.0)
                                                ? ((fddmax_d - fddmin_d) * t_abs_max * abs_inv_dfd) : 0.0;
                                            int32_t B_fdd = 1;
                                            if (fdd_cols > 0.0 && isfinite(fdd_cols)) {
                                                double bfdd_d = ceil(fdd_cols * 1.5);
                                                B_fdd = (bfdd_d >= 16.0) ? 16 : ((bfdd_d < 1.0) ? 1 : (int32_t)bfdd_d);
                                            }
                                            int32_t fd_mult = 2;
                                            if ((int64_t)n_col * 2 * B_fdd > MC_BMAX) fd_mult = 1;
                                            int32_t B_fd = n_col * fd_mult;
                                            int use_col_align = 1;
                                            if ((int64_t)B_fd * B_fdd > MC_BMAX) {
                                                const double fd_cols = (fdmax_d - fdmin_d) * abs_inv_dfd;
                                                const double fdd_half = 0.5 * fdd_cols;
                                                if (fdd_half > 0.5 && isfinite(fdd_half) && isfinite(fd_cols) && fddmax_d > fddmin_d) {
                                                    double fc = (fd_cols > 1.0) ? fd_cols : 1.0;
                                                    double b_fd_d = sqrt((double)MC_BMAX * fc / fdd_half);
                                                    int32_t b_fd = (b_fd_d >= (double)MC_BMAX) ? MC_BMAX : (int32_t)lrint(b_fd_d);
                                                    if (b_fd < 1) b_fd = 1;
                                                    if (b_fd > n_col) b_fd = n_col;
                                                    int32_t b_fdd = MC_BMAX / b_fd;
                                                    if (b_fdd < 1) b_fdd = 1;
                                                    double fdd_cap_d = ceil(fdd_cols * 1.5);
                                                    int32_t fdd_cap = (fdd_cap_d >= (double)MC_BMAX) ? MC_BMAX : ((fdd_cap_d < 1.0) ? 1 : (int32_t)fdd_cap_d);
                                                    if (b_fdd > fdd_cap) {
                                                        b_fdd = fdd_cap;
                                                        b_fd = MC_BMAX / b_fdd;
                                                        if (b_fd > n_col) b_fd = n_col;
                                                        if (b_fd < 1) b_fd = 1;
                                                    }
                                                    B_fd = b_fd;
                                                    B_fdd = b_fdd;
                                                    fd_mult = 1;
                                                    use_col_align = (B_fd == n_col);
                                                } else {
                                                    B_fdd = 1;
                                                    B_fd = (n_col < MC_BMAX) ? n_col : MC_BMAX;
                                                    fd_mult = 1;
                                                    use_col_align = (B_fd == n_col);
                                                }
                                            }
                                            B = B_fd * B_fdd;
                                            const double inv_bfd = (B_fd > 1) ? ((double)(B_fd - 1) / (fdmax_d - fdmin_d)) : 0.0;
                                            const double inv_bfdd = (B_fdd > 1) ? ((double)(B_fdd - 1) / (fddmax_d - fddmin_d)) : 0.0;
                                            int32_t bcnt[512];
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
                                                    ? (int32_t)floor(((fdv - fd0_lk) * inv_dfd + 0.5) * (double)fd_mult)
                                                    : (int32_t)((fdv - fdmin_d) * inv_bfd);
                                                if (b1 < 0) b1 = 0; else if (b1 >= B_fd) b1 = B_fd - 1;
                                                int32_t b2 = 0;
                                                if (B_fdd > 1) {
                                                    b2 = (int32_t)((fddv - fddmin_d) * inv_bfdd);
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
                                            int32_t bcur[512];
                                            memcpy(bcur, boff, (size_t)B * sizeof(int32_t));
                                            for (int32_t cid = 0; cid < n_cls; cid++) cls_ord[bcur[bidx[cid]]++] = cid;
                                        } else {
                                            B = 1; boff[0] = 0; boff[1] = n_cls;
                                            b_fdmin[0] = fdmin_d; b_fdmax[0] = fdmax_d;
                                            b_fddmin[0] = fddmin_d; b_fddmax[0] = fddmax_d;
                                            for (int32_t cid = 0; cid < n_cls; cid++) cls_ord[cid] = cid;
                                        }

                                        float *stat_ch = stat + ch0;
                                        for (int32_t b = 0; b < B; b++) {
                                            int32_t clo = boff[b], chi = boff[b + 1];
                                            if (clo >= chi) continue;

                                            /* Count slices per pool K in {1, 2, 3, 4} for this bucket. */
                                            int32_t n_sl[5] = {0, 0, 0, 0, 0};
                                            for (int32_t c = clo; c < chi; c++) {
                                                int32_t L = crec[cls_ord[c]].cnt;
                                                n_sl[4] += L >> 2;
                                                int32_t rem = L & 3;
                                                if (rem) n_sl[rem]++;
                                            }
                                            int32_t n_grp[5] = {0, (n_sl[1] + 7) >> 3, (n_sl[2] + 7) >> 3,
                                                                (n_sl[3] + 7) >> 3, (n_sl[4] + 7) >> 3};
                                            int32_t grp_off[5], tpl_off[5];
                                            int32_t g_tot = 0, t_tot = 0;
                                            for (int K = 4; K >= 1; K--) {
                                                grp_off[K] = g_tot;
                                                tpl_off[K] = t_tot;
                                                g_tot += n_grp[K];
                                                t_tot += n_grp[K] * K * 8;
                                            }

                                            /* Pack slices into 32-byte-aligned 8-class SoA groups for each pool K. */
                                            int32_t sl_cur[5] = {0, 0, 0, 0, 0};
                                            for (int32_t c = clo; c < chi; c++) {
                                                int32_t cid = cls_ord[c];
                                                double fdv = 0.0, fddv = 0.0;
                                                memcpy(&fdv, &crec[cid].ufd, 8);
                                                memcpy(&fddv, &crec[cid].ufdd, 8);
                                                int32_t cur = crec[cid].hd;
                                                int32_t rem = crec[cid].cnt;
                                                while (rem >= 4) {
                                                    int32_t s = sl_cur[4]++;
                                                    int32_t g = grp_off[4] + (s >> 3), lane = s & 7;
                                                    g_fd[g * 8 + lane] = fdv;
                                                    g_fdd[g * 8 + lane] = fddv;
                                                    int32_t base_t = tpl_off[4] + (s >> 3) * 32 + lane;
                                                    for (int k = 0; k < 4; k++) {
                                                        g_fi[base_t + k * 8] = fi_raw[cur];
                                                        g_fq[base_t + k * 8] = fq_raw[cur];
                                                        g_idx[base_t + k * 8] = cur;
                                                        cur = next_idx[cur];
                                                    }
                                                    rem -= 4;
                                                }
                                                if (rem > 0) {
                                                    int K = rem;
                                                    int32_t s = sl_cur[K]++;
                                                    int32_t g = grp_off[K] + (s >> 3), lane = s & 7;
                                                    g_fd[g * 8 + lane] = fdv;
                                                    g_fdd[g * 8 + lane] = fddv;
                                                    int32_t base_t = tpl_off[K] + (s >> 3) * (K * 8) + lane;
                                                    for (int k = 0; k < K; k++) {
                                                        g_fi[base_t + k * 8] = fi_raw[cur];
                                                        g_fq[base_t + k * 8] = fq_raw[cur];
                                                        g_idx[base_t + k * 8] = cur;
                                                        cur = next_idx[cur];
                                                    }
                                                }
                                            }
                                            /* Pad partial last 8-slice group of each pool with valid lane 0 (g_idx = -1). */
                                            for (int K = 4; K >= 1; K--) {
                                                int32_t tail = n_sl[K] & 7;
                                                if (tail > 0) {
                                                    int32_t glast = n_grp[K] - 1;
                                                    int32_t g = grp_off[K] + glast;
                                                    int32_t base_t = tpl_off[K] + glast * (K * 8);
                                                    for (int32_t lane = tail; lane < 8; lane++) {
                                                        g_fd[g * 8 + lane] = g_fd[g * 8];
                                                        g_fdd[g * 8 + lane] = g_fdd[g * 8];
                                                        for (int k = 0; k < K; k++) {
                                                            g_fi[base_t + k * 8 + lane] = g_fi[base_t + k * 8];
                                                            g_fq[base_t + k * 8 + lane] = g_fq[base_t + k * 8];
                                                            g_idx[base_t + k * 8 + lane] = -1;
                                                        }
                                                    }
                                                }
                                            }

                                            /* Precompute per-segment constant-col / col-in-bounds flags for this bucket. */
                                            double fd_lo = b_fdmin[b], fd_hi = b_fdmax[b];
                                            double fdd_lo = b_fddmin[b], fdd_hi = b_fddmax[b];
                                            for (int32_t m = 0; m < M_act; m++) {
                                                if (n_col == 1) {
                                                    b_const_ci[m] = 0;
                                                    b_ptrs[m] = seg_ptrs[m];
                                                } else {
                                                    double t = t_act[m];
                                                    double fds_lo = fd_lo + (t >= 0.0 ? fdd_lo * t : fdd_hi * t);
                                                    double fds_hi = fd_hi + (t >= 0.0 ? fdd_hi * t : fdd_lo * t);
                                                    double u_lo = (fds_lo - fd0_act[m]) * inv_dfd + 0.5;
                                                    double u_hi = (fds_hi - fd0_act[m]) * inv_dfd + 0.5;
                                                    if (u_lo > u_hi) { double u_sw = u_lo; u_lo = u_hi; u_hi = u_sw; }   /* column spacing < 0 */
                                                    double eps = 1.0e-9 * (fabs(u_lo) + fabs(u_hi) + 1.0);
                                                    int32_t ci_lo = mc_col_clamp_1d(u_lo - eps, n_col);
                                                    int32_t ci_hi = mc_col_clamp_1d(u_hi + eps, n_col);
                                                    if (ci_lo == ci_hi) {
                                                        b_const_ci[m] = ci_lo;
                                                        b_ptrs[m] = seg_ptrs[m] + (size_t)ci_lo * (size_t)stride_i32;
                                                    } else {
                                                        b_const_ci[m] = (u_lo - eps >= 0.0 && u_hi + eps < (double)n_col) ? -2 : -1;
                                                        b_ptrs[m] = seg_ptrs[m];
                                                    }
                                                }
                                            }

                                            /* Stream all 4 pools of this bucket through each L2-resident segment strip. */
                                            int32_t m0 = 0;
                                            while (m0 < M_act) {
                                                int is_const = (b_const_ci[m0] >= 0);
                                                int32_t m1 = m0 + 1;
                                                int32_t m_lim = (m0 + MC_STRIP < M_act) ? (m0 + MC_STRIP) : M_act;
                                                while (m1 < m_lim && ((b_const_ci[m1] >= 0) == is_const)) m1++;
                                                int col_inb_run = 1;
                                                if (!is_const) {
                                                    for (int32_t mm = m0; mm < m1; mm++) {
                                                        if (b_const_ci[mm] != -2) { col_inb_run = 0; break; }
                                                    }
                                                }
                                                if (n_grp[4] > 0) {
                                                    (use_ldg == 2 ? incoh_list_cls4_strip_x16 : use_ldg ? incoh_list_cls4_strip_ldg : incoh_list_cls4_strip_avx2)(
                                                        b_ptrs, t_act, t_half, u_act, pk_act, seg_inb, b_const_ci, m0, m1,
                                                        n_col, stride_i32, row_len, inv_df, fd0_act, inv_dfd,
                                                        all_u_zero, is_const, col_inb_run,
                                                        g_fd + grp_off[4] * 8, g_fdd + grp_off[4] * 8,
                                                        g_fi + tpl_off[4], g_fq + tpl_off[4],
                                                        g_acc + tpl_off[4], n_grp[4], m0 == 0);
                                                }
                                                if (n_grp[3] > 0) {
                                                    (use_ldg == 2 ? incoh_list_cls3_strip_x16 : use_ldg ? incoh_list_cls3_strip_ldg : incoh_list_cls3_strip_avx2)(
                                                        b_ptrs, t_act, t_half, u_act, pk_act, seg_inb, b_const_ci, m0, m1,
                                                        n_col, stride_i32, row_len, inv_df, fd0_act, inv_dfd,
                                                        all_u_zero, is_const, col_inb_run,
                                                        g_fd + grp_off[3] * 8, g_fdd + grp_off[3] * 8,
                                                        g_fi + tpl_off[3], g_fq + tpl_off[3],
                                                        g_acc + tpl_off[3], n_grp[3], m0 == 0);
                                                }
                                                if (n_grp[2] > 0) {
                                                    (use_ldg == 2 ? incoh_list_cls2_strip_x16 : use_ldg ? incoh_list_cls2_strip_ldg : incoh_list_cls2_strip_avx2)(
                                                        b_ptrs, t_act, t_half, u_act, pk_act, seg_inb, b_const_ci, m0, m1,
                                                        n_col, stride_i32, row_len, inv_df, fd0_act, inv_dfd,
                                                        all_u_zero, is_const, col_inb_run,
                                                        g_fd + grp_off[2] * 8, g_fdd + grp_off[2] * 8,
                                                        g_fi + tpl_off[2], g_fq + tpl_off[2],
                                                        g_acc + tpl_off[2], n_grp[2], m0 == 0);
                                                }
                                                if (n_grp[1] > 0) {
                                                    (use_ldg == 2 ? incoh_list_cls1_strip_x16 : use_ldg ? incoh_list_cls1_strip_ldg : incoh_list_cls1_strip_avx2)(
                                                        b_ptrs, t_act, t_half, u_act, pk_act, seg_inb, b_const_ci, m0, m1,
                                                        n_col, stride_i32, row_len, inv_df, fd0_act, inv_dfd,
                                                        all_u_zero, is_const, col_inb_run,
                                                        g_fd + grp_off[1] * 8, g_fdd + grp_off[1] * 8,
                                                        g_fi + tpl_off[1], g_fq + tpl_off[1],
                                                        g_acc + tpl_off[1], n_grp[1], m0 == 0);
                                                }
                                                m0 = m1;
                                            }

                                            for (int32_t t = 0; t < t_tot; t++) {
                                                int32_t idx = g_idx[t];
                                                if (idx >= 0) stat_ch[idx] = g_acc[t];
                                            }
                                        }
                                    } else if (n_col > 1 && fdmax_d > fdmin_d && cn >= 256) {
                                        const int32_t MC_BMAX = 256;
                                        int32_t B_fdd = 1;
                                        if (fddmax_d > fddmin_d && t_abs_max > 0.0) {
                                            double fdd_cols = (fddmax_d - fddmin_d) * t_abs_max * inv_dfd;
                                            B_fdd = (int32_t)ceil(fdd_cols * 1.5);
                                            if (B_fdd < 1) B_fdd = 1;
                                            if (B_fdd > 12) B_fdd = 12;
                                        }
                                        int32_t fd_mult = 2;
                                        if (n_col * 2 * B_fdd > MC_BMAX) fd_mult = 1;
                                        int32_t B_fd = n_col * fd_mult;
                                        int use_col_align = 1;
                                        if (B_fd * B_fdd > MC_BMAX) {
                                            B_fdd = MC_BMAX / B_fd;
                                            if (B_fdd < 1) { B_fdd = 1; B_fd = MC_BMAX; use_col_align = 0; }
                                        }
                                        int32_t B = B_fd * B_fdd;
                                        const double inv_bfd = (double)(B_fd - 1) / (fdmax_d - fdmin_d);
                                        const double inv_bfdd = (B_fdd > 1) ? ((double)(B_fdd - 1) / (fddmax_d - fddmin_d)) : 0.0;
                                        int32_t bcnt[512], boff[513];
                                        double b_fdmin[512], b_fdmax[512], b_fddmin[512], b_fddmax[512];
                                        memset(bcnt, 0, (size_t)B * sizeof(int32_t));
                                        for (int32_t b = 0; b < B; b++) {
                                            b_fdmin[b] = 1e300; b_fdmax[b] = -1e300;
                                            b_fddmin[b] = 1e300; b_fddmax[b] = -1e300;
                                        }
                                        for (int64_t k = 0; k < cn; k++) {
                                            double fdv = fd_src[ch0 + k], fddv = fdd_src[ch0 + k];
                                            int32_t b1 = use_col_align
                                                ? (int32_t)floor(((fdv - fd0_lk) * inv_dfd + 0.5) * (double)fd_mult)
                                                : (int32_t)((fdv - fdmin_d) * inv_bfd);
                                            if (b1 < 0) b1 = 0; else if (b1 >= B_fd) b1 = B_fd - 1;
                                            int32_t b2 = 0;
                                            if (B_fdd > 1) {
                                                b2 = (int32_t)((fddv - fddmin_d) * inv_bfdd);
                                                if (b2 < 0) b2 = 0; else if (b2 >= B_fdd) b2 = B_fdd - 1;
                                            }
                                            int32_t b = b1 * B_fdd + b2;
                                            bidx[k] = (uint16_t)b;
                                            bcnt[b]++;
                                            if (fdv < b_fdmin[b]) b_fdmin[b] = fdv;
                                            if (fdv > b_fdmax[b]) b_fdmax[b] = fdv;
                                            if (fddv < b_fddmin[b]) b_fddmin[b] = fddv;
                                            if (fddv > b_fddmax[b]) b_fddmax[b] = fddv;
                                        }
                                        boff[0] = 0;
                                        for (int32_t b = 0; b < B; b++) boff[b + 1] = boff[b] + bcnt[b];
                                        int32_t bcur[512];
                                        memcpy(bcur, boff, (size_t)B * sizeof(int32_t));
                                        for (int64_t k = 0; k < cn; k++) {
                                            int32_t pos = bcur[bidx[k]]++;
                                            fi_b[pos] = fi_raw[k];
                                            fq_b[pos] = fq_raw[k];
                                            fd_b[pos] = fd_src[ch0 + k];
                                            fdd_b[pos] = fdd_src[ch0 + k];
                                            perm[pos] = (int32_t)k;
                                        }

                                        /* Bucket-outer / strip-inner keeps each bucket's (fi, fq, fd, fdd, stat)
                                         * L1d-resident across all M_act segments in exact ascending m order. */
                                        for (int32_t b = 0; b < B; b++) {
                                            int64_t blo = (int64_t)boff[b], bhi = (int64_t)boff[b + 1];
                                            if (blo >= bhi) continue;
                                            double fd_lo = b_fdmin[b], fd_hi = b_fdmax[b];
                                            double fdd_lo = b_fddmin[b], fdd_hi = b_fddmax[b];
                                            for (int32_t m = 0; m < M_act; m++) {
                                                double t = t_act[m];
                                                double fds_lo = fd_lo + (t >= 0.0 ? fdd_lo * t : fdd_hi * t);
                                                double fds_hi = fd_hi + (t >= 0.0 ? fdd_hi * t : fdd_lo * t);
                                                double u_lo = (fds_lo - fd0_act[m]) * inv_dfd + 0.5;
                                                double u_hi = (fds_hi - fd0_act[m]) * inv_dfd + 0.5;
                                                if (u_lo > u_hi) { double u_sw = u_lo; u_lo = u_hi; u_hi = u_sw; }   /* column spacing < 0 */
                                                double eps = 1.0e-9 * (fabs(u_lo) + fabs(u_hi) + 1.0);
                                                int32_t ci_lo = mc_col_clamp_1d(u_lo - eps, n_col);
                                                int32_t ci_hi = mc_col_clamp_1d(u_hi + eps, n_col);
                                                if (ci_lo == ci_hi) {
                                                    b_const_ci[m] = ci_lo;
                                                    b_ptrs[m] = seg_ptrs[m] + (size_t)ci_lo * (size_t)stride_i32;
                                                } else {
                                                    b_const_ci[m] = -1;
                                                    b_ptrs[m] = seg_ptrs[m];
                                                }
                                            }
                                            int32_t m0 = 0;
                                            while (m0 < M_act) {
                                                int is_const = (b_const_ci[m0] >= 0);
                                                int32_t m1 = m0 + 1;
                                                int32_t m_lim = (m0 + MC_STRIP < M_act) ? (m0 + MC_STRIP) : M_act;
                                                while (m1 < m_lim && ((b_const_ci[m1] >= 0) == is_const)) m1++;
                                                for (int64_t t0 = blo; t0 < bhi; t0 += MC_TBLK) {
                                                    int64_t t1 = (t0 + MC_TBLK < bhi) ? (t0 + MC_TBLK) : bhi;
                                                    incoh_list_multiclass_strip_avx2(
                                                        b_ptrs, t_act, t_half, u_act, pk_act, seg_inb, m0, m1,
                                                        n_col, stride_i32, row_len, inv_df,
                                                        fd0_act, inv_dfd, all_u_zero, is_const,
                                                        fi_b, fq_b, fd_b, fdd_b, t0, t1, stat_b, m0 == 0);
                                                }
                                                m0 = m1;
                                            }
                                        }
                                        float *stat_ch = stat + ch0;
                                        for (int64_t k = 0; k < cn; k++) stat_ch[perm[k]] = stat_b[k];
                                    } else {
                                        for (int32_t m0 = 0; m0 < M_act; m0 += MC_STRIP) {
                                            int32_t m1 = (m0 + MC_STRIP < M_act) ? (m0 + MC_STRIP) : M_act;
                                            for (int64_t t0 = 0; t0 < cn; t0 += MC_TBLK) {
                                                int64_t t1 = (t0 + MC_TBLK < cn) ? (t0 + MC_TBLK) : cn;
                                                incoh_list_multiclass_strip_avx2(
                                                    seg_ptrs, t_act, t_half, u_act, pk_act, seg_inb, m0, m1,
                                                    n_col, stride_i32, row_len, inv_df,
                                                    fd0_act, inv_dfd, all_u_zero, (n_col == 1),
                                                    fi_raw, fq_raw, fd_src + ch0, fdd_src + ch0,
                                                    t0, t1, stat + ch0, m0 == 0);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if (!mc_oom) {
                        free(seg_ptrs); free(t_act); free(t_half); free(u_act); free(fd0_act); free(pk_act); free(seg_inb);
                        free(act_s);
                        vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
                        vn_count(cnt, VN_U_SUM_TERM, (uint64_t)tpl->n * (uint64_t)M_act);
                        return VN_OK;
                    }
                }
            }
            free(seg_ptrs); free(t_act); free(t_half); free(u_act); free(fd0_act); free(pk_act); free(seg_inb);
        }
#endif
        /* Exact scalar fallback for many-class lists using split/carry bin arithmetic (matches class-batched & GPU). */
        #pragma omp parallel
        {
            vn_prec_thread_init();
            #pragma omp for schedule(static)
            for (int64_t i = 0; i < tpl->n; i++) {
                double f = tpl->lam[0][i], fd = tpl->lam[1][i], fdd = tpl->lam[2][i];
                int64_t fi;
                int32_t fq;
                nonint_split_f(f * inv_df, &fi, &fq);
                float sum = 0.0f;
                for (int32_t m = 0; m < M_act; m++) {
                    int32_t s = act_s[m];
                    double t = sp->t_mid[s];
                    int32_t ci = vn_col_lookup_find_seg(&col_lk, s, fd + fdd * t, fdd);
                    double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                    int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                    double db = (fd * t + 0.5 * fdd * t * t) * inv_df - u_s + 0.5;
                    double di = floor(db);
                    double df_m = db - di;
                    if (df_m < 0.0) df_m = 0.0;
                    if (df_m >= 1.0) { di += 1.0; df_m = 0.0; }
                    int32_t tq = (int32_t)ceil((1.0 - df_m) * VN_FRAC_SCALE);
                    if (tq < 1) tq = 1;
                    if (tq > VN_FRAC_MAX) tq = VN_FRAC_MAX;
                    int64_t idx = fi + (int64_t)di - k0s + (int64_t)sp->pad_bins + (fq > (tq - 1) ? 1 : 0);
                    if (idx >= 0 && idx < row_len) {
                        sum += sp->data[((size_t)s * (size_t)sp->n_col + (size_t)ci) * (size_t)sp->stride +
                                        (size_t)idx];
                    }
                }
                stat[i] = sum;
            }
        }
        free(act_s);
        vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
        vn_count(cnt, VN_U_SUM_TERM, (uint64_t)tpl->n * (uint64_t)M_act);
        return VN_OK;
    }

#if VN_COMB_AVX2
    /* Zero-malloc single-class dense bin-sum fast path: avoids 2x mmap/munmap page-faults on large lists
     * (t1_i40k n=65536, b1e14 n=8012), sums each unique bin ONCE with L1D-tiled m+=8 unit-stride AVX2,
     * parallelizes cleanly across bin chunks (zero overlap across threads), and is 100% bit-identical to scalar. */
    if (use_avx2 && single_class && tpl->n >= 64) {
        int64_t fmin_i = 0, fmax_i = 0;
        int32_t fq_tmp = 0;
        nonint_split_f(fmin_d * inv_df, &fmin_i, &fq_tmp);
        nonint_split_f(fmax_d * inv_df, &fmax_i, &fq_tmp);
        int64_t span_all = fmax_i - fmin_i;
        if (span_all >= 0 && span_all + 2 <= 8192 && span_all + 2 <= 2 * tpl->n) {
            int32_t slen = (int32_t)span_all + 2;
            const float **bs_ptrs = (const float **)malloc((size_t)M_act * sizeof(float *));
            if (bs_ptrs) {
                int all_tm_eq = 1, all_in = 1;
                int32_t tm0 = 0;
                for (int32_t m = 0; m < M_act; m++) {
                    int32_t s = act_s[m];
                    double t = sp->t_mid[s];
                    int32_t ci = vn_col_lookup_find_seg(&col_lk, s, fd0 + fdd0 * t, fdd0);
                    double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                    int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                    double db = (fd0 * t + 0.5 * fdd0 * t * t) * inv_df - u_s + 0.5;
                    double di = floor(db);
                    double df_m = db - di;
                    if (df_m < 0.0) df_m = 0.0;
                    if (df_m >= 1.0) { di += 1.0; df_m = 0.0; }
                    int32_t tq = (int32_t)ceil((1.0 - df_m) * VN_FRAC_SCALE);
                    if (tq < 1) tq = 1;
                    if (tq > VN_FRAC_MAX) tq = VN_FRAC_MAX;
                    int32_t tmm = tq - 1;
                    if (m == 0) tm0 = tmm;
                    else if (tmm != tm0) { all_tm_eq = 0; break; }
                    int64_t base = fmin_i + (int64_t)di - k0s + (int64_t)sp->pad_bins;
                    if (base < 0 || base + slen > row_len) { all_in = 0; break; }
                    bs_ptrs[m] = sp->data + (size_t)s * seg_stride + (size_t)ci * (size_t)sp->stride + base;
                }
                if (all_tm_eq && all_in) {
                    float bin_sum[8192] __attribute__((aligned(64)));
                    int n_thr = 1;
#ifdef _OPENMP
                    n_thr = omp_get_max_threads();
                    if (n_thr < 1) n_thr = 1;
#endif
                    int32_t n_blk = (slen + 63) / 64;
                    if (n_blk < n_thr) n_thr = n_blk;
                    if (n_thr < 1) n_thr = 1;
                    const double *f_arr = tpl->lam[0];
                    const int64_t n_tpl = tpl->n;
                    #pragma omp parallel num_threads(n_thr)
                    {
                        vn_prec_thread_init();
                        int tid = 0, nt_act = 1;
#ifdef _OPENMP
                        tid = omp_get_thread_num();
                        nt_act = omp_get_num_threads();
#endif
                        /* Partition slen on 16-float (64 B cache-line) boundaries for zero false sharing. */
                        int32_t n16 = (slen + 15) / 16;
                        int32_t b_lo = (int32_t)((int64_t)tid * n16 / nt_act) * 16;
                        int32_t b_hi = (tid + 1 == nt_act) ? slen : (int32_t)((int64_t)(tid + 1) * n16 / nt_act) * 16;
                        if (b_hi > slen) b_hi = slen;
                        if (b_lo < b_hi) {
                            child_binsum_slice(bs_ptrs, M_act, b_lo, b_hi - b_lo, bin_sum + b_lo);
                        }
                        #pragma omp barrier
                        const __m256d vinv = _mm256_set1_pd(inv_df);
                        const __m256d vfi0 = _mm256_set1_pd((double)fmin_i);
                        const __m256d vdzero = _mm256_setzero_pd();
                        const __m256d vdone = _mm256_set1_pd(1.0);
                        const __m256d vsc = _mm256_set1_pd(VN_FRAC_SCALE);
                        const __m128i vqmax = _mm_set1_epi32(VN_FRAC_MAX - 1);
                        const __m128i vqzero = _mm_setzero_si128();
                        const __m128i vtm0 = _mm_set1_epi32(tm0);
                        int64_t i_lo = (int64_t)tid * n_tpl / nt_act;
                        int64_t i_hi = (int64_t)(tid + 1) * n_tpl / nt_act;
                        int64_t i = i_lo;
                        for (; i + 4 <= i_hi; i += 4) {
                            __m256d fb = _mm256_mul_pd(_mm256_loadu_pd(f_arr + i), vinv);
                            __m256d fi = _mm256_floor_pd(fb);
                            __m256d ff = _mm256_max_pd(_mm256_sub_pd(fb, fi), vdzero);
                            __m256d ge1 = _mm256_cmp_pd(ff, vdone, _CMP_GE_OQ);
                            fi = _mm256_add_pd(fi, _mm256_and_pd(ge1, vdone));
                            ff = _mm256_andnot_pd(ge1, ff);
                            __m128i voff = _mm256_cvttpd_epi32(_mm256_sub_pd(fi, vfi0));
                            __m128i vq = _mm256_cvttpd_epi32(_mm256_floor_pd(_mm256_mul_pd(ff, vsc)));
                            vq = _mm_min_epi32(_mm_max_epi32(vq, vqzero), vqmax);
                            __m128i vidx = _mm_sub_epi32(voff, _mm_cmpgt_epi32(vq, vtm0));
                            int32_t bi[4];
                            _mm_storeu_si128((__m128i *)bi, vidx);
                            stat[i + 0] = bin_sum[bi[0]];
                            stat[i + 1] = bin_sum[bi[1]];
                            stat[i + 2] = bin_sum[bi[2]];
                            stat[i + 3] = bin_sum[bi[3]];
                        }
                        for (; i < i_hi; i++) {
                            int64_t fi;
                            int32_t fq;
                            nonint_split_f(f_arr[i] * inv_df, &fi, &fq);
                            stat[i] = bin_sum[(int32_t)(fi - fmin_i) + (fq > tm0)];
                        }
                    }
                    free(bs_ptrs);
                    free(act_s);
                    vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
                    vn_count(cnt, VN_U_SUM_TERM, (uint64_t)tpl->n * (uint64_t)M_act);
                    return VN_OK;
                }
                free(bs_ptrs);
            }
        }
    }
#else
    (void)fmin_d;
    (void)fmax_d;
#endif

    /* Class-batched child kernel: group by identical (fd, fdd) (O(n) fast check when single class,
     * segments outer, children inner with high L1/L2 cache locality and AVX2 gather. */
    vn_cls_item *items = (vn_cls_item *)malloc((size_t)tpl->n * sizeof *items);
    if (!items) {
        free(act_s);
        return VN_ENOMEM;
    }
    for (int64_t i = 0; i < tpl->n; i++) {
        items[i].f = tpl->lam[0][i];
        items[i].fd = tpl->lam[1][i];
        items[i].fdd = tpl->lam[2][i];
        items[i].idx = i;
    }
    if (!single_class) {
        qsort(items, (size_t)tpl->n, sizeof *items, cmp_cls_item);
    }

    int max_threads = 1;
#ifdef _OPENMP
    max_threads = omp_get_max_threads();
    if (max_threads < 1) max_threads = 1;
#endif

    /* Partition identical (fd, fdd) runs into L1-friendly child tasks of size <= tile_cb. */
    int64_t tile_cb = VN_CHILD_TILE;
    if (max_threads > 1 && tpl->n >= 256 && tpl->n < (int64_t)2 * max_threads * VN_CHILD_TILE) {
        int64_t split = (tpl->n + (int64_t)2 * max_threads - 1) / ((int64_t)2 * max_threads);
        split = VN_ROUND_UP(split, 8);
        if (split < 256) split = 256;
        if (split < tile_cb) tile_cb = split;
    }

    int64_t n_tasks = 0;
    int64_t max_cls_len = 0;
    for (int64_t i = 0; i < tpl->n; ) {
        int64_t j = single_class ? tpl->n : (i + 1);
        if (!single_class) {
            while (j < tpl->n && items[j].fd == items[i].fd && items[j].fdd == items[i].fdd) j++;
        }
        int64_t cl = j - i;
        if (cl > max_cls_len) max_cls_len = cl;
        n_tasks += (cl + tile_cb - 1) / tile_cb;
        i = j;
    }
    vn_child_task *tasks = (vn_child_task *)malloc((size_t)n_tasks * sizeof *tasks);
    if (!tasks) {
        free(items);
        free(act_s);
        return VN_ENOMEM;
    }
    vn_cls_item *bscratch = NULL;
    if (max_cls_len > tile_cb) {
        bscratch = (vn_cls_item *)malloc((size_t)max_cls_len * sizeof *bscratch);
    }
    int64_t nt = 0;
    for (int64_t i = 0; i < tpl->n; ) {
        int64_t j = single_class ? tpl->n : (i + 1);
        if (!single_class) {
            while (j < tpl->n && items[j].fd == items[i].fd && items[j].fdd == items[i].fdd) j++;
        }
        if (bscratch && (j - i) > tile_cb) bucket_cluster_f(items, i, j, bscratch);
        for (int64_t k = i; k < j; k += tile_cb) {
            tasks[nt].a = k;
            tasks[nt].b = (k + tile_cb < j) ? (k + tile_cb) : j;
            nt++;
        }
        i = j;
    }
    free(bscratch);
    if (n_tasks < max_threads) max_threads = (int)n_tasks;

    int oom_flag = 0;
    #pragma omp parallel num_threads(max_threads)
    {
        vn_prec_thread_init();
        const float **rows = (const float **)malloc((size_t)M_act * sizeof(float *));
        const float **bs_ptrs = (const float **)malloc((size_t)M_act * sizeof(float *));
        int64_t *d_int = (int64_t *)malloc((size_t)M_act * sizeof(int64_t));
        int32_t *thresh_m1 = (int32_t *)malloc((size_t)M_act * sizeof(int32_t));
        int64_t *k0_act = (int64_t *)malloc((size_t)M_act * sizeof(int64_t));
        float acc[VN_CHILD_TILE] __attribute__((aligned(64)));
        int32_t f_off[VN_CHILD_TILE] __attribute__((aligned(64)));
        int32_t f_q[VN_CHILD_TILE] __attribute__((aligned(64)));
        int64_t f_int[VN_CHILD_TILE];
#if VN_COMB_AVX2
        float bin_sum[4096] __attribute__((aligned(64)));
        int32_t bo[VN_CHILD_TILE] __attribute__((aligned(64)));
        int32_t br[VN_CHILD_TILE] __attribute__((aligned(64)));
        int32_t bq[VN_CHILD_TILE] __attribute__((aligned(64)));
        int32_t b0[VN_CHILD_TILE / 8] __attribute__((aligned(64)));
        int64_t out_idx[VN_CHILD_TILE];
        uint16_t ord0[VN_CHILD_TILE], ord1[VN_CHILD_TILE];
#endif
        if (!rows || !bs_ptrs || !d_int || !thresh_m1 || !k0_act) {
            #pragma omp atomic write
            oom_flag = 1;
        } else {
            for (int32_t m = 0; m < M_act; m++) k0_act[m] = sp->k0 ? sp->k0[act_s[m]] : 0;
            int have_class = 0;
            int all_tm_eq = 0;
            double prev_fd = 0.0, prev_fdd = 0.0;

            #pragma omp for schedule(dynamic, 1)
            for (int64_t ti = 0; ti < n_tasks; ti++) {
                int64_t a = tasks[ti].a, b = tasks[ti].b;
                int32_t clen = (int32_t)(b - a);
                double fd = items[a].fd, fdd = items[a].fdd;

                if (!have_class || fd != prev_fd || fdd != prev_fdd) {
                    int tm_eq = 1;
                    for (int32_t m = 0; m < M_act; m++) {
                        int32_t s = act_s[m];
                        double t = sp->t_mid[s];
                        int32_t ci = vn_col_lookup_find_seg(&col_lk, s, fd + fdd * t, fdd);
                        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                        double db = (fd * t + 0.5 * fdd * t * t) * inv_df - u_s + 0.5;
                        double di = floor(db);
                        double df_m = db - di;
                        if (df_m < 0.0) df_m = 0.0;
                        if (df_m >= 1.0) {
                            di += 1.0;
                            df_m = 0.0;
                        }
                        int32_t tq = (int32_t)ceil((1.0 - df_m) * VN_FRAC_SCALE);
                        if (tq < 1) tq = 1;
                        if (tq > VN_FRAC_MAX) tq = VN_FRAC_MAX;
                        rows[m] = sp->data + (size_t)s * seg_stride + (size_t)ci * (size_t)sp->stride;
                        d_int[m] = (int64_t)di - k0_act[m] + (int64_t)sp->pad_bins;
                        thresh_m1[m] = tq - 1;
                        if (m > 0 && thresh_m1[m] != thresh_m1[0]) tm_eq = 0;
                    }
                    all_tm_eq = tm_eq;
                    prev_fd = fd;
                    prev_fdd = fdd;
                    have_class = 1;
                }

                if (clen == 1) {
                    int64_t fi;
                    int32_t fq;
                    nonint_split_f(items[a].f * inv_df, &fi, &fq);
                    float sum = 0.0f;
                    for (int32_t m = 0; m < M_act; m++) {
                        int64_t idx = fi + d_int[m] + (fq > thresh_m1[m] ? 1 : 0);
                        if (idx >= 0 && idx < row_len) sum += rows[m][idx];
                    }
                    stat[items[a].idx] = sum;
                    continue;
                }

                int64_t fmin = INT64_MAX, fmax = INT64_MIN;
                int all_q_eq = 1;
                int is_sorted = 1;
                for (int32_t j = 0; j < clen; j++) {
                    nonint_split_f(items[a + j].f * inv_df, &f_int[j], &f_q[j]);
                    if (f_int[j] < fmin) fmin = f_int[j];
                    if (f_int[j] > fmax) fmax = f_int[j];
                    if (j > 0) {
                        if (f_q[j] != f_q[0]) all_q_eq = 0;
                        if (f_int[j] < f_int[j - 1]) is_sorted = 0;
                    }
                }
                int64_t span = fmax - fmin;
                int fit_i32 = (span >= 0 && span < 1000000000ll);
                if (fit_i32) {
                    for (int32_t j = 0; j < clen; j++) f_off[j] = (int32_t)(f_int[j] - fmin);
                }
                memset(acc, 0, (size_t)clen * sizeof(float));

#if VN_COMB_AVX2
                /* Exact dense bin-sum fast path: when all segments share thresh_m1 OR all children share f_q,
                 * the bin offset per child is independent of m. Sum each unique bin ONCE with 64-wide unit-stride
                 * AVX2 vaddps (bit-identical left-to-right order), then scatter to stat[]. */
                if (use_avx2 && fit_i32 && (all_tm_eq || all_q_eq) && span + 2 <= 4096 &&
                    span + 2 <= 2 * (int64_t)clen) {
                    int32_t slen = (int32_t)span + (all_q_eq ? 1 : 2);
                    int all_in = 1;
                    if (all_q_eq) {
                        const int32_t fq0 = f_q[0];
                        for (int32_t m = 0; m < M_act; m++) {
                            int64_t base = fmin + d_int[m] + (fq0 > thresh_m1[m]);
                            if (base < 0 || base + slen > row_len) { all_in = 0; break; }
                            bs_ptrs[m] = rows[m] + base;
                        }
                    } else {
                        for (int32_t m = 0; m < M_act; m++) {
                            int64_t base = fmin + d_int[m];
                            if (base < 0 || base + slen > row_len) { all_in = 0; break; }
                            bs_ptrs[m] = rows[m] + base;
                        }
                    }
                    if (all_in) {
                        child_binsum_slice(bs_ptrs, M_act, 0, slen, bin_sum);
                        if (all_q_eq) {
                            for (int32_t j = 0; j < clen; j++) stat[items[a + j].idx] = bin_sum[f_off[j]];
                        } else {
                            const int32_t tm0 = thresh_m1[0];
                            for (int32_t j = 0; j < clen; j++) {
                                stat[items[a + j].idx] = bin_sum[f_off[j] + (f_q[j] > tm0)];
                            }
                        }
                        continue;
                    }
                }
                if (use_avx2 && fit_i32 && clen >= 8) {
                    const int32_t vlen = clen & ~7;
                    const uint16_t *ord = NULL;
                    if (!is_sorted && span > 0 && span < 65536) {
                        ord = child_radix_sort_off(f_off, clen, (int32_t)span, ord0, ord1);
                    }
                    /* Partition 8-tuples into dense (o7 - o0 <= max_diff -> loadu + permutevar8x32)
                     * and sparse (gather tail) so contiguous frequency groups use zero gathers. */
                    const int32_t max_diff = all_q_eq ? 7 : 6;
                    int32_t d_pos = 0, s_pos = vlen, d_max_o0 = -1;
                    for (int32_t j = 0; j < vlen; j += 8) {
                        int32_t p0i = ord ? (int32_t)ord[j] : j;
                        int32_t p7i = ord ? (int32_t)ord[j + 7] : (j + 7);
                        int32_t o0 = f_off[p0i], o7 = f_off[p7i];
                        int is_dense = 0;
                        if (o0 <= o7 && (o7 - o0) <= max_diff) {
                            is_dense = 1;
                            if (!ord && !is_sorted) {
                                /* Verify all middle elements lie in [o0, o0 + max_diff] when unsorted. */
                                for (int l = 1; l < 7; l++) {
                                    int32_t ol = f_off[j + l];
                                    if (ol < o0 || ol > o0 + max_diff) { is_dense = 0; break; }
                                }
                            }
                        }
                        if (is_dense) {
                            b0[d_pos >> 3] = o0;
                            if (o0 > d_max_o0) d_max_o0 = o0;
                            for (int l = 0; l < 8; l++) {
                                int32_t pi = ord ? (int32_t)ord[j + l] : (j + l);
                                bo[d_pos + l] = f_off[pi];
                                br[d_pos + l] = f_off[pi] - o0;
                                bq[d_pos + l] = f_q[pi];
                                out_idx[d_pos + l] = items[a + pi].idx;
                            }
                            d_pos += 8;
                        } else {
                            s_pos -= 8;
                            for (int l = 0; l < 8; l++) {
                                int32_t pi = ord ? (int32_t)ord[j + l] : (j + l);
                                bo[s_pos + l] = f_off[pi];
                                bq[s_pos + l] = f_q[pi];
                                out_idx[s_pos + l] = items[a + pi].idx;
                            }
                        }
                    }
                    for (int32_t j = vlen; j < clen; j++) {
                        int32_t pi = ord ? (int32_t)ord[j] : j;
                        bo[j] = f_off[pi];
                        bq[j] = f_q[pi];
                        out_idx[j] = items[a + pi].idx;
                    }

                    int32_t m = 0;
                    if (all_q_eq) {
                        const int32_t fq0 = f_q[0];
                        while (m < M_act) {
                            int ok8 = 0;
                            if (m + 8 <= M_act) {
                                ok8 = 1;
                                for (int r = 0; r < 8; r++) {
                                    int64_t base = fmin + d_int[m + r] + (fq0 > thresh_m1[m + r]);
                                    if (!child_seg_in_bounds_dense(base, span, d_max_o0, row_len)) { ok8 = 0; break; }
                                }
                            }
                            if (ok8) {
                                const float *p0 = rows[m + 0] + fmin + d_int[m + 0] + (fq0 > thresh_m1[m + 0]);
                                const float *p1 = rows[m + 1] + fmin + d_int[m + 1] + (fq0 > thresh_m1[m + 1]);
                                const float *p2 = rows[m + 2] + fmin + d_int[m + 2] + (fq0 > thresh_m1[m + 2]);
                                const float *p3 = rows[m + 3] + fmin + d_int[m + 3] + (fq0 > thresh_m1[m + 3]);
                                const float *p4 = rows[m + 4] + fmin + d_int[m + 4] + (fq0 > thresh_m1[m + 4]);
                                const float *p5 = rows[m + 5] + fmin + d_int[m + 5] + (fq0 > thresh_m1[m + 5]);
                                const float *p6 = rows[m + 6] + fmin + d_int[m + 6] + (fq0 > thresh_m1[m + 6]);
                                const float *p7 = rows[m + 7] + fmin + d_int[m + 7] + (fq0 > thresh_m1[m + 7]);
                                const float *p8[8] = {p0, p1, p2, p3, p4, p5, p6, p7};
                                if (d_pos > 0) {
                                    child_dense8_eq_accum(p8, b0, br, d_pos, acc);
                                }
                                for (int32_t j = d_pos; j < vlen; j += 8) {
                                    __m256i vo = _mm256_load_si256((const __m256i *)(bo + j));
                                    __m256 s = _mm256_load_ps(acc + j);
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p0, vo, 4));
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p1, vo, 4));
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p2, vo, 4));
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p3, vo, 4));
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p4, vo, 4));
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p5, vo, 4));
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p6, vo, 4));
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p7, vo, 4));
                                    _mm256_store_ps(acc + j, s);
                                }
                                for (int32_t j = vlen; j < clen; j++) {
                                    int32_t fo = bo[j];
                                    float s = acc[j];
                                    s += p0[fo]; s += p1[fo]; s += p2[fo]; s += p3[fo];
                                    s += p4[fo]; s += p5[fo]; s += p6[fo]; s += p7[fo];
                                    acc[j] = s;
                                }
                                m += 8;
                            } else if (m + 4 <= M_act &&
                                       child_seg_in_bounds_dense(fmin + d_int[m + 0] + (fq0 > thresh_m1[m + 0]), span, d_max_o0, row_len) &&
                                       child_seg_in_bounds_dense(fmin + d_int[m + 1] + (fq0 > thresh_m1[m + 1]), span, d_max_o0, row_len) &&
                                       child_seg_in_bounds_dense(fmin + d_int[m + 2] + (fq0 > thresh_m1[m + 2]), span, d_max_o0, row_len) &&
                                       child_seg_in_bounds_dense(fmin + d_int[m + 3] + (fq0 > thresh_m1[m + 3]), span, d_max_o0, row_len)) {
                                const float *p0 = rows[m + 0] + fmin + d_int[m + 0] + (fq0 > thresh_m1[m + 0]);
                                const float *p1 = rows[m + 1] + fmin + d_int[m + 1] + (fq0 > thresh_m1[m + 1]);
                                const float *p2 = rows[m + 2] + fmin + d_int[m + 2] + (fq0 > thresh_m1[m + 2]);
                                const float *p3 = rows[m + 3] + fmin + d_int[m + 3] + (fq0 > thresh_m1[m + 3]);
                                for (int32_t j = 0; j < d_pos; j += 8) {
                                    int32_t o0 = b0[j >> 3];
                                    __m256i vr = _mm256_load_si256((const __m256i *)(br + j));
                                    __m256 s = _mm256_load_ps(acc + j);
                                    s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p0 + o0), vr));
                                    s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p1 + o0), vr));
                                    s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p2 + o0), vr));
                                    s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p3 + o0), vr));
                                    _mm256_store_ps(acc + j, s);
                                }
                                for (int32_t j = d_pos; j < vlen; j += 8) {
                                    __m256i vo = _mm256_load_si256((const __m256i *)(bo + j));
                                    __m256 s = _mm256_load_ps(acc + j);
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p0, vo, 4));
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p1, vo, 4));
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p2, vo, 4));
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p3, vo, 4));
                                    _mm256_store_ps(acc + j, s);
                                }
                                for (int32_t j = vlen; j < clen; j++) {
                                    int32_t fo = bo[j];
                                    float s = acc[j];
                                    s += p0[fo]; s += p1[fo]; s += p2[fo]; s += p3[fo];
                                    acc[j] = s;
                                }
                                m += 4;
                            } else if (child_seg_in_bounds_dense(fmin + d_int[m] + (fq0 > thresh_m1[m]), span, d_max_o0, row_len)) {
                                const float *p0 = rows[m] + fmin + d_int[m] + (fq0 > thresh_m1[m]);
                                for (int32_t j = 0; j < d_pos; j += 8) {
                                    int32_t o0 = b0[j >> 3];
                                    __m256i vr = _mm256_load_si256((const __m256i *)(br + j));
                                    __m256 s = _mm256_load_ps(acc + j);
                                    s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p0 + o0), vr));
                                    _mm256_store_ps(acc + j, s);
                                }
                                for (int32_t j = d_pos; j < vlen; j += 8) {
                                    __m256i vo = _mm256_load_si256((const __m256i *)(bo + j));
                                    __m256 s = _mm256_load_ps(acc + j);
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p0, vo, 4));
                                    _mm256_store_ps(acc + j, s);
                                }
                                for (int32_t j = vlen; j < clen; j++) acc[j] += p0[bo[j]];
                                m++;
                            } else {
                                int64_t base_m = fmin + d_int[m] + (fq0 > thresh_m1[m]);
                                const float *rm = rows[m];
                                for (int32_t j = 0; j < clen; j++) {
                                    int64_t idx = base_m + (int64_t)bo[j];
                                    if (idx >= 0 && idx < row_len) acc[j] += rm[idx];
                                }
                                m++;
                            }
                        }
                    } else {
                        while (m < M_act) {
                            int ok8 = 0;
                            if (m + 8 <= M_act) {
                                ok8 = 1;
                                for (int r = 0; r < 8; r++) {
                                    if (!child_seg_in_bounds_dense(fmin + d_int[m + r], span + 1, d_max_o0, row_len)) {
                                        ok8 = 0; break;
                                    }
                                }
                            }
                            if (ok8) {
                                const float *p0 = rows[m + 0] + fmin + d_int[m + 0];
                                const float *p1 = rows[m + 1] + fmin + d_int[m + 1];
                                const float *p2 = rows[m + 2] + fmin + d_int[m + 2];
                                const float *p3 = rows[m + 3] + fmin + d_int[m + 3];
                                const float *p4 = rows[m + 4] + fmin + d_int[m + 4];
                                const float *p5 = rows[m + 5] + fmin + d_int[m + 5];
                                const float *p6 = rows[m + 6] + fmin + d_int[m + 6];
                                const float *p7 = rows[m + 7] + fmin + d_int[m + 7];
                                const float *p8[8] = {p0, p1, p2, p3, p4, p5, p6, p7};
                                if (d_pos > 0) {
                                    child_dense8_q_accum(p8, thresh_m1 + m, b0, br, bq, d_pos, acc);
                                }
                                if (d_pos < vlen) {
                                    __m256i t0 = _mm256_set1_epi32(thresh_m1[m + 0]);
                                    __m256i t1 = _mm256_set1_epi32(thresh_m1[m + 1]);
                                    __m256i t2 = _mm256_set1_epi32(thresh_m1[m + 2]);
                                    __m256i t3 = _mm256_set1_epi32(thresh_m1[m + 3]);
                                    __m256i t4 = _mm256_set1_epi32(thresh_m1[m + 4]);
                                    __m256i t5 = _mm256_set1_epi32(thresh_m1[m + 5]);
                                    __m256i t6 = _mm256_set1_epi32(thresh_m1[m + 6]);
                                    __m256i t7 = _mm256_set1_epi32(thresh_m1[m + 7]);
                                    for (int32_t j = d_pos; j < vlen; j += 8) {
                                        __m256i vo = _mm256_load_si256((const __m256i *)(bo + j));
                                        __m256i vq = _mm256_load_si256((const __m256i *)(bq + j));
                                        __m256 s = _mm256_load_ps(acc + j);
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p0, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t0)), 4));
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p1, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t1)), 4));
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p2, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t2)), 4));
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p3, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t3)), 4));
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p4, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t4)), 4));
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p5, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t5)), 4));
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p6, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t6)), 4));
                                        s = _mm256_add_ps(s, _mm256_i32gather_ps(p7, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t7)), 4));
                                        _mm256_store_ps(acc + j, s);
                                    }
                                }
                                for (int32_t j = vlen; j < clen; j++) {
                                    int32_t fo = bo[j], fq = bq[j];
                                    float s = acc[j];
                                    s += p0[fo + (fq > thresh_m1[m + 0])];
                                    s += p1[fo + (fq > thresh_m1[m + 1])];
                                    s += p2[fo + (fq > thresh_m1[m + 2])];
                                    s += p3[fo + (fq > thresh_m1[m + 3])];
                                    s += p4[fo + (fq > thresh_m1[m + 4])];
                                    s += p5[fo + (fq > thresh_m1[m + 5])];
                                    s += p6[fo + (fq > thresh_m1[m + 6])];
                                    s += p7[fo + (fq > thresh_m1[m + 7])];
                                    acc[j] = s;
                                }
                                m += 8;
                            } else if (m + 4 <= M_act &&
                                       child_seg_in_bounds_dense(fmin + d_int[m + 0], span + 1, d_max_o0, row_len) &&
                                       child_seg_in_bounds_dense(fmin + d_int[m + 1], span + 1, d_max_o0, row_len) &&
                                       child_seg_in_bounds_dense(fmin + d_int[m + 2], span + 1, d_max_o0, row_len) &&
                                       child_seg_in_bounds_dense(fmin + d_int[m + 3], span + 1, d_max_o0, row_len)) {
                                const float *p0 = rows[m + 0] + fmin + d_int[m + 0];
                                const float *p1 = rows[m + 1] + fmin + d_int[m + 1];
                                const float *p2 = rows[m + 2] + fmin + d_int[m + 2];
                                const float *p3 = rows[m + 3] + fmin + d_int[m + 3];
                                __m256i t0 = _mm256_set1_epi32(thresh_m1[m + 0]);
                                __m256i t1 = _mm256_set1_epi32(thresh_m1[m + 1]);
                                __m256i t2 = _mm256_set1_epi32(thresh_m1[m + 2]);
                                __m256i t3 = _mm256_set1_epi32(thresh_m1[m + 3]);
                                for (int32_t j = 0; j < d_pos; j += 8) {
                                    int32_t o0 = b0[j >> 3];
                                    __m256i vr = _mm256_load_si256((const __m256i *)(br + j));
                                    __m256i vq = _mm256_load_si256((const __m256i *)(bq + j));
                                    __m256 s = _mm256_load_ps(acc + j);
                                    s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p0 + o0), _mm256_sub_epi32(vr, _mm256_cmpgt_epi32(vq, t0))));
                                    s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p1 + o0), _mm256_sub_epi32(vr, _mm256_cmpgt_epi32(vq, t1))));
                                    s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p2 + o0), _mm256_sub_epi32(vr, _mm256_cmpgt_epi32(vq, t2))));
                                    s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p3 + o0), _mm256_sub_epi32(vr, _mm256_cmpgt_epi32(vq, t3))));
                                    _mm256_store_ps(acc + j, s);
                                }
                                for (int32_t j = d_pos; j < vlen; j += 8) {
                                    __m256i vo = _mm256_load_si256((const __m256i *)(bo + j));
                                    __m256i vq = _mm256_load_si256((const __m256i *)(bq + j));
                                    __m256 s = _mm256_load_ps(acc + j);
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p0, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t0)), 4));
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p1, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t1)), 4));
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p2, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t2)), 4));
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p3, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t3)), 4));
                                    _mm256_store_ps(acc + j, s);
                                }
                                for (int32_t j = vlen; j < clen; j++) {
                                    int32_t fo = bo[j], fq = bq[j];
                                    float s = acc[j];
                                    s += p0[fo + (fq > thresh_m1[m + 0])];
                                    s += p1[fo + (fq > thresh_m1[m + 1])];
                                    s += p2[fo + (fq > thresh_m1[m + 2])];
                                    s += p3[fo + (fq > thresh_m1[m + 3])];
                                    acc[j] = s;
                                }
                                m += 4;
                            } else if (child_seg_in_bounds_dense(fmin + d_int[m], span + 1, d_max_o0, row_len)) {
                                const float *p0 = rows[m] + fmin + d_int[m];
                                __m256i t0 = _mm256_set1_epi32(thresh_m1[m]);
                                for (int32_t j = 0; j < d_pos; j += 8) {
                                    int32_t o0 = b0[j >> 3];
                                    __m256i vr = _mm256_load_si256((const __m256i *)(br + j));
                                    __m256i vq = _mm256_load_si256((const __m256i *)(bq + j));
                                    __m256 s = _mm256_load_ps(acc + j);
                                    s = _mm256_add_ps(s, _mm256_permutevar8x32_ps(_mm256_loadu_ps(p0 + o0), _mm256_sub_epi32(vr, _mm256_cmpgt_epi32(vq, t0))));
                                    _mm256_store_ps(acc + j, s);
                                }
                                for (int32_t j = d_pos; j < vlen; j += 8) {
                                    __m256i vo = _mm256_load_si256((const __m256i *)(bo + j));
                                    __m256i vq = _mm256_load_si256((const __m256i *)(bq + j));
                                    __m256 s = _mm256_load_ps(acc + j);
                                    s = _mm256_add_ps(s, _mm256_i32gather_ps(p0, _mm256_sub_epi32(vo, _mm256_cmpgt_epi32(vq, t0)), 4));
                                    _mm256_store_ps(acc + j, s);
                                }
                                for (int32_t j = vlen; j < clen; j++) acc[j] += p0[bo[j] + (bq[j] > thresh_m1[m])];
                                m++;
                            } else {
                                int64_t base_m = fmin + d_int[m];
                                int32_t tm_m = thresh_m1[m];
                                const float *rm = rows[m];
                                for (int32_t j = 0; j < clen; j++) {
                                    int64_t idx = base_m + (int64_t)bo[j] + (bq[j] > tm_m ? 1 : 0);
                                    if (idx >= 0 && idx < row_len) acc[j] += rm[idx];
                                }
                                m++;
                            }
                        }
                    }
                    for (int32_t j = 0; j < clen; j++) stat[out_idx[j]] = acc[j];
                } else
#else
                (void)use_avx2;
                (void)all_q_eq;
                (void)all_tm_eq;
                (void)is_sorted;
#endif
                {
                    /* Exact scalar twin (bit-identical to AVX2 path). */
                    for (int32_t m = 0; m < M_act; m++) {
                        int64_t di_m = d_int[m];
                        int32_t tm_m = thresh_m1[m];
                        const float *rm = rows[m];
                        if (fit_i32 && child_seg_in_bounds(fmin, di_m, span, row_len)) {
                            const float *p0 = rm + fmin + di_m;
                            for (int32_t j = 0; j < clen; j++) acc[j] += p0[f_off[j] + (f_q[j] > tm_m)];
                        } else {
                            for (int32_t j = 0; j < clen; j++) {
                                int64_t idx = f_int[j] + di_m + (f_q[j] > tm_m ? 1 : 0);
                                if (idx >= 0 && idx < row_len) acc[j] += rm[idx];
                            }
                        }
                    }
                    for (int32_t j = 0; j < clen; j++) stat[items[a + j].idx] = acc[j];
                }
            }
        }
        free(rows);
        free(bs_ptrs);
        free(d_int);
        free(thresh_m1);
        free(k0_act);
    }

    free(tasks);
    free(items);
    free(act_s);

    if (oom_flag) return VN_ENOMEM;
    vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
    vn_count(cnt, VN_U_SUM_TERM, (uint64_t)tpl->n * (uint64_t)M_act);
    return VN_OK;
}
