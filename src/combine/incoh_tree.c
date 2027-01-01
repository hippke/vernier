/* SPDX-License-Identifier: GPL-3.0-or-later */
/* INCOH_TREE combiner: cache-tiled AVX2/scalar Brady FDMT, MC-FDMT and 2-half cubic-sharing CS-FDMT (N3 Theorem MTF).
 * Incoherent tree (FDMT / radix-2/4) combiner for Vernier's ABI with arena memory, OpenMP parallelism,
 * dynamic wrap support (qH in [qH_lo, qH_hi]), safe edge-tile clamping and deterministic survivor ordering.
 * Lever 3: depth-first post-order Brady recursion (L1/L2 cache resident), zero-copy compact SL/SR output,
 * fused top-level right-half butterfly + paired root scan, minimal-range zero-copy tile prep, hoisted column bounds,
 * and power-of-2 slope sub-stripping for L3 residency at large L. */
#include "combine_internal.h"

/* ---------- Vector helpers (AVX2 + exact scalar twin) ---------- */
static inline void tree_vec_add(const float *restrict A, const float *restrict B, float *restrict O, int32_t n,
                                int use_avx2) {
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        for (; k + 32 <= n; k += 32) {
            _mm256_storeu_ps(O + k,      _mm256_add_ps(_mm256_loadu_ps(A + k),      _mm256_loadu_ps(B + k)));
            _mm256_storeu_ps(O + k + 8,  _mm256_add_ps(_mm256_loadu_ps(A + k + 8),  _mm256_loadu_ps(B + k + 8)));
            _mm256_storeu_ps(O + k + 16, _mm256_add_ps(_mm256_loadu_ps(A + k + 16), _mm256_loadu_ps(B + k + 16)));
            _mm256_storeu_ps(O + k + 24, _mm256_add_ps(_mm256_loadu_ps(A + k + 24), _mm256_loadu_ps(B + k + 24)));
        }
        for (; k + 8 <= n; k += 8) {
            _mm256_storeu_ps(O + k, _mm256_add_ps(_mm256_loadu_ps(A + k), _mm256_loadu_ps(B + k)));
        }
    }
#else
    (void)use_avx2;
#endif
    for (; k < n; k++) O[k] = A[k] + B[k];
}

/* Shared-A pair butterfly: O0 = A + B0, O1 = A + B1 (loads A once, 32-wide unroll, zero port-5 shuffles). */
static inline void tree_vec_add_pair(const float *restrict A, const float *restrict B0, const float *restrict B1,
                                     float *restrict O0, float *restrict O1, int32_t n, int use_avx2) {
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        for (; k + 32 <= n; k += 32) {
            __m256 a0 = _mm256_loadu_ps(A + k);
            __m256 a1 = _mm256_loadu_ps(A + k + 8);
            __m256 a2 = _mm256_loadu_ps(A + k + 16);
            __m256 a3 = _mm256_loadu_ps(A + k + 24);
            _mm256_storeu_ps(O0 + k,      _mm256_add_ps(a0, _mm256_loadu_ps(B0 + k)));
            _mm256_storeu_ps(O0 + k + 8,  _mm256_add_ps(a1, _mm256_loadu_ps(B0 + k + 8)));
            _mm256_storeu_ps(O0 + k + 16, _mm256_add_ps(a2, _mm256_loadu_ps(B0 + k + 16)));
            _mm256_storeu_ps(O0 + k + 24, _mm256_add_ps(a3, _mm256_loadu_ps(B0 + k + 24)));
            _mm256_storeu_ps(O1 + k,      _mm256_add_ps(a0, _mm256_loadu_ps(B1 + k)));
            _mm256_storeu_ps(O1 + k + 8,  _mm256_add_ps(a1, _mm256_loadu_ps(B1 + k + 8)));
            _mm256_storeu_ps(O1 + k + 16, _mm256_add_ps(a2, _mm256_loadu_ps(B1 + k + 16)));
            _mm256_storeu_ps(O1 + k + 24, _mm256_add_ps(a3, _mm256_loadu_ps(B1 + k + 24)));
        }
        for (; k + 8 <= n; k += 8) {
            __m256 a0 = _mm256_loadu_ps(A + k);
            _mm256_storeu_ps(O0 + k, _mm256_add_ps(a0, _mm256_loadu_ps(B0 + k)));
            _mm256_storeu_ps(O1 + k, _mm256_add_ps(a0, _mm256_loadu_ps(B1 + k)));
        }
    }
#else
    (void)use_avx2;
#endif
    for (; k < n; k++) {
        float a = A[k];
        O0[k] = a + B0[k];
        O1[k] = a + B1[k];
    }
}

/* Fused level 1+2 / radix-4 Brady butterfly (4 inputs -> 4 rows, zero spills via noinline, zero shuffles, 16-wide). */
static __attribute__((noinline)) void tree_brady_l2_quad(const float *restrict p0, const float *restrict p1,
                                                         const float *restrict p2, const float *restrict p3,
                                                         float *restrict O0, float *restrict O1, float *restrict O2,
                                                         float *restrict O3, int32_t n, int use_avx2) {
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        for (; k + 16 <= n; k += 16) {
            __m256 a0 = _mm256_loadu_ps(p0 + k);
            __m256 l0 = _mm256_add_ps(a0, _mm256_loadu_ps(p1 + k));
            __m256 l1 = _mm256_add_ps(a0, _mm256_loadu_ps(p1 + k - 1));
            __m256 a2_1 = _mm256_loadu_ps(p2 + k - 1);
            __m256 r0 = _mm256_add_ps(_mm256_loadu_ps(p2 + k), _mm256_loadu_ps(p3 + k));
            __m256 r0_1 = _mm256_add_ps(a2_1, _mm256_loadu_ps(p3 + k - 1));
            __m256 r1_1 = _mm256_add_ps(a2_1, _mm256_loadu_ps(p3 + k - 2));
            __m256 r1_2 = _mm256_add_ps(_mm256_loadu_ps(p2 + k - 2), _mm256_loadu_ps(p3 + k - 3));
            _mm256_storeu_ps(O0 + k, _mm256_add_ps(l0, r0));
            _mm256_storeu_ps(O1 + k, _mm256_add_ps(l0, r0_1));
            _mm256_storeu_ps(O2 + k, _mm256_add_ps(l1, r1_1));
            _mm256_storeu_ps(O3 + k, _mm256_add_ps(l1, r1_2));

            __m256 b0 = _mm256_loadu_ps(p0 + k + 8);
            __m256 m0 = _mm256_add_ps(b0, _mm256_loadu_ps(p1 + k + 8));
            __m256 m1 = _mm256_add_ps(b0, _mm256_loadu_ps(p1 + k + 7));
            __m256 b2_1 = _mm256_loadu_ps(p2 + k + 7);
            __m256 s0 = _mm256_add_ps(_mm256_loadu_ps(p2 + k + 8), _mm256_loadu_ps(p3 + k + 8));
            __m256 s0_1 = _mm256_add_ps(b2_1, _mm256_loadu_ps(p3 + k + 7));
            __m256 s1_1 = _mm256_add_ps(b2_1, _mm256_loadu_ps(p3 + k + 6));
            __m256 s1_2 = _mm256_add_ps(_mm256_loadu_ps(p2 + k + 6), _mm256_loadu_ps(p3 + k + 5));
            _mm256_storeu_ps(O0 + k + 8, _mm256_add_ps(m0, s0));
            _mm256_storeu_ps(O1 + k + 8, _mm256_add_ps(m0, s0_1));
            _mm256_storeu_ps(O2 + k + 8, _mm256_add_ps(m1, s1_1));
            _mm256_storeu_ps(O3 + k + 8, _mm256_add_ps(m1, s1_2));
        }
        for (; k + 8 <= n; k += 8) {
            __m256 a0 = _mm256_loadu_ps(p0 + k);
            __m256 l0 = _mm256_add_ps(a0, _mm256_loadu_ps(p1 + k));
            __m256 l1 = _mm256_add_ps(a0, _mm256_loadu_ps(p1 + k - 1));
            __m256 a2_1 = _mm256_loadu_ps(p2 + k - 1);
            __m256 r0 = _mm256_add_ps(_mm256_loadu_ps(p2 + k), _mm256_loadu_ps(p3 + k));
            __m256 r0_1 = _mm256_add_ps(a2_1, _mm256_loadu_ps(p3 + k - 1));
            __m256 r1_1 = _mm256_add_ps(a2_1, _mm256_loadu_ps(p3 + k - 2));
            __m256 r1_2 = _mm256_add_ps(_mm256_loadu_ps(p2 + k - 2), _mm256_loadu_ps(p3 + k - 3));
            _mm256_storeu_ps(O0 + k, _mm256_add_ps(l0, r0));
            _mm256_storeu_ps(O1 + k, _mm256_add_ps(l0, r0_1));
            _mm256_storeu_ps(O2 + k, _mm256_add_ps(l1, r1_1));
            _mm256_storeu_ps(O3 + k, _mm256_add_ps(l1, r1_2));
        }
    }
#else
    (void)use_avx2;
#endif
    for (; k < n; k++) {
        float l0 = p0[k] + p1[k];
        float l1 = p0[k] + p1[k - 1];
        O0[k] = l0 + (p2[k] + p3[k]);
        O1[k] = l0 + (p2[k - 1] + p3[k - 1]);
        O2[k] = l1 + (p2[k - 1] + p3[k - 2]);
        O3[k] = l1 + (p2[k - 2] + p3[k - 3]);
    }
}

/* Fused level 1+2 pair (d in {0,1} or {2,3}, zero shuffles, 16-wide unroll). */
static inline void tree_brady_l2_pair(const float *restrict q0, const float *restrict q1, const float *restrict q2,
                                      const float *restrict q3, float *restrict O0, float *restrict O1, int32_t n,
                                      int use_avx2) {
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        const float *q2_1 = q2 - 1, *q3_1 = q3 - 1;
        for (; k + 16 <= n; k += 16) {
            __m256 l0 = _mm256_add_ps(_mm256_loadu_ps(q0 + k), _mm256_loadu_ps(q1 + k));
            __m256 r0 = _mm256_add_ps(_mm256_loadu_ps(q2 + k), _mm256_loadu_ps(q3 + k));
            __m256 r0m = _mm256_add_ps(_mm256_loadu_ps(q2_1 + k), _mm256_loadu_ps(q3_1 + k));
            _mm256_storeu_ps(O0 + k, _mm256_add_ps(l0, r0));
            _mm256_storeu_ps(O1 + k, _mm256_add_ps(l0, r0m));
            __m256 l1 = _mm256_add_ps(_mm256_loadu_ps(q0 + k + 8), _mm256_loadu_ps(q1 + k + 8));
            __m256 r1 = _mm256_add_ps(_mm256_loadu_ps(q2 + k + 8), _mm256_loadu_ps(q3 + k + 8));
            __m256 r1m = _mm256_add_ps(_mm256_loadu_ps(q2_1 + k + 8), _mm256_loadu_ps(q3_1 + k + 8));
            _mm256_storeu_ps(O0 + k + 8, _mm256_add_ps(l1, r1));
            _mm256_storeu_ps(O1 + k + 8, _mm256_add_ps(l1, r1m));
        }
        for (; k + 8 <= n; k += 8) {
            __m256 l0 = _mm256_add_ps(_mm256_loadu_ps(q0 + k), _mm256_loadu_ps(q1 + k));
            __m256 r0 = _mm256_add_ps(_mm256_loadu_ps(q2 + k), _mm256_loadu_ps(q3 + k));
            __m256 r0m = _mm256_add_ps(_mm256_loadu_ps(q2_1 + k), _mm256_loadu_ps(q3_1 + k));
            _mm256_storeu_ps(O0 + k, _mm256_add_ps(l0, r0));
            _mm256_storeu_ps(O1 + k, _mm256_add_ps(l0, r0m));
        }
    }
#else
    (void)use_avx2;
#endif
    for (; k < n; k++) {
        float l = q0[k] + q1[k];
        O0[k] = l + (q2[k] + q3[k]);
        O1[k] = l + (q2[k - 1] + q3[k - 1]);
    }
}

/* Fused level 1+2 single slope: O0[k] = (q0[k] + q1[k]) + (q2[k] + q3[k]), 32-wide unrolled. */
static inline void tree_brady_l2_single(const float *restrict q0, const float *restrict q1, const float *restrict q2,
                                        const float *restrict q3, float *restrict O0, int32_t n, int use_avx2) {
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        for (; k + 32 <= n; k += 32) {
            __m256 l0 = _mm256_add_ps(_mm256_loadu_ps(q0 + k),      _mm256_loadu_ps(q1 + k));
            __m256 r0 = _mm256_add_ps(_mm256_loadu_ps(q2 + k),      _mm256_loadu_ps(q3 + k));
            __m256 l1 = _mm256_add_ps(_mm256_loadu_ps(q0 + k + 8),  _mm256_loadu_ps(q1 + k + 8));
            __m256 r1 = _mm256_add_ps(_mm256_loadu_ps(q2 + k + 8),  _mm256_loadu_ps(q3 + k + 8));
            __m256 l2 = _mm256_add_ps(_mm256_loadu_ps(q0 + k + 16), _mm256_loadu_ps(q1 + k + 16));
            __m256 r2 = _mm256_add_ps(_mm256_loadu_ps(q2 + k + 16), _mm256_loadu_ps(q3 + k + 16));
            __m256 l3 = _mm256_add_ps(_mm256_loadu_ps(q0 + k + 24), _mm256_loadu_ps(q1 + k + 24));
            __m256 r3 = _mm256_add_ps(_mm256_loadu_ps(q2 + k + 24), _mm256_loadu_ps(q3 + k + 24));
            _mm256_storeu_ps(O0 + k,      _mm256_add_ps(l0, r0));
            _mm256_storeu_ps(O0 + k + 8,  _mm256_add_ps(l1, r1));
            _mm256_storeu_ps(O0 + k + 16, _mm256_add_ps(l2, r2));
            _mm256_storeu_ps(O0 + k + 24, _mm256_add_ps(l3, r3));
        }
        for (; k + 8 <= n; k += 8) {
            __m256 l0 = _mm256_add_ps(_mm256_loadu_ps(q0 + k), _mm256_loadu_ps(q1 + k));
            __m256 r0 = _mm256_add_ps(_mm256_loadu_ps(q2 + k), _mm256_loadu_ps(q3 + k));
            _mm256_storeu_ps(O0 + k, _mm256_add_ps(l0, r0));
        }
    }
#else
    (void)use_avx2;
#endif
    for (; k < n; k++) O0[k] = (q0[k] + q1[k]) + (q2[k] + q3[k]);
}

/* Collapse G consecutive segment pointers at [x0, x0 + len) into out[0..len-1]. */
static inline void tree_collapse_leaf(const float *const *seg_ptrs, int32_t G, int32_t x0, int32_t len,
                                      float *restrict out, int use_avx2) {
    if (G == 1) {
        memcpy(out, seg_ptrs[0] + x0, (size_t)len * sizeof(float));
        return;
    }
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        for (; k + 32 <= len; k += 32) {
            const float *p0 = seg_ptrs[0] + x0 + k;
            __m256 a0 = _mm256_loadu_ps(p0),      a1 = _mm256_loadu_ps(p0 + 8);
            __m256 a2 = _mm256_loadu_ps(p0 + 16), a3 = _mm256_loadu_ps(p0 + 24);
            for (int32_t g = 1; g < G; g++) {
                const float *pg = seg_ptrs[g] + x0 + k;
                a0 = _mm256_add_ps(a0, _mm256_loadu_ps(pg));
                a1 = _mm256_add_ps(a1, _mm256_loadu_ps(pg + 8));
                a2 = _mm256_add_ps(a2, _mm256_loadu_ps(pg + 16));
                a3 = _mm256_add_ps(a3, _mm256_loadu_ps(pg + 24));
            }
            _mm256_storeu_ps(out + k,      a0);
            _mm256_storeu_ps(out + k + 8,  a1);
            _mm256_storeu_ps(out + k + 16, a2);
            _mm256_storeu_ps(out + k + 24, a3);
        }
        for (; k + 8 <= len; k += 8) {
            __m256 a0 = _mm256_loadu_ps(seg_ptrs[0] + x0 + k);
            for (int32_t g = 1; g < G; g++) a0 = _mm256_add_ps(a0, _mm256_loadu_ps(seg_ptrs[g] + x0 + k));
            _mm256_storeu_ps(out + k, a0);
        }
    }
#else
    (void)use_avx2;
#endif
    for (; k < len; k++) {
        float s = seg_ptrs[0][x0 + k];
        for (int32_t g = 1; g < G; g++) s += seg_ptrs[g][x0 + k];
        out[k] = s;
    }
}

/* Compact 20-byte tree survivor staging record (defers vn_bank_eval_lam to finalization). */
typedef struct {
    int32_t c0, c1, c2, c3;
    float stat;
} vn_tree_surv;

typedef struct {
    vn_tree_surv *data;
    int64_t n;
    int64_t cap;
} vn_tree_surv_vec;

static __attribute__((noinline)) int tree_surv_vec_grow(vn_tree_surv_vec *v) {
    int64_t ncap = v->cap ? v->cap * 2 : 1024;
    if (ncap < v->n + 1) ncap = v->n + 1;
    vn_tree_surv *nd = (vn_tree_surv *)realloc(v->data, (size_t)ncap * sizeof *nd);
    if (!nd) return 0;
    v->data = nd;
    v->cap = ncap;
    return 1;
}

static inline void tree_surv_vec_free(vn_tree_surv_vec *v) {
    free(v->data);
    v->data = NULL;
    v->n = 0;
    v->cap = 0;
}

static inline int emit_tree_surv(vn_tree_surv_vec *sv, int32_t c0, int32_t c1, int32_t c2, int32_t c3, float val) {
    if (__builtin_expect(sv->n == sv->cap, 0)) {
        if (!tree_surv_vec_grow(sv)) return 0;
    }
    vn_tree_surv *r = &sv->data[sv->n++];
    r->c0 = c0;
    r->c1 = c1;
    r->c2 = c2;
    r->c3 = c3;
    r->stat = val;
    return 1;
}

#if VN_COMB_AVX2
static inline int record_mask8_tree_inl(int mask, __m256 v, vn_tree_surv_vec *sv, int32_t c0_base, int32_t c1,
                                        int32_t c2, int32_t c3) {
    float tmp[8];
    _mm256_storeu_ps(tmp, v);
    while (mask) {
        int b = __builtin_ctz(mask);
        if (!emit_tree_surv(sv, c0_base + b, c1, c2, c3, tmp[b])) return 0;
        mask &= mask - 1;
    }
    return 1;
}

static __attribute__((noinline)) int record_mask8_tree(int mask, __m256 v, vn_tree_surv_vec *sv, int32_t c0_base,
                                                       int32_t c1, int32_t c2, int32_t c3) {
    return record_mask8_tree_inl(mask, v, sv, c0_base, c1, c2, c3);
}

static __attribute__((noinline)) int record_quad_tree(__m256 v0, __m256 v1, __m256 v2, __m256 v3, __m256 tv,
                                                      vn_tree_surv_vec *sv, int32_t c0_base, int32_t c1_0, int32_t c2,
                                                      int32_t c3) {
    int m0 = _mm256_movemask_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ));
    int m1 = _mm256_movemask_ps(_mm256_cmp_ps(v1, tv, _CMP_GE_OQ));
    int m2 = _mm256_movemask_ps(_mm256_cmp_ps(v2, tv, _CMP_GE_OQ));
    int m3 = _mm256_movemask_ps(_mm256_cmp_ps(v3, tv, _CMP_GE_OQ));
    if (m0 && !record_mask8_tree_inl(m0, v0, sv, c0_base, c1_0,     c2, c3)) return 0;
    if (m1 && !record_mask8_tree_inl(m1, v1, sv, c0_base, c1_0 + 1, c2, c3)) return 0;
    if (m2 && !record_mask8_tree_inl(m2, v2, sv, c0_base, c1_0 + 2, c2, c3)) return 0;
    if (m3 && !record_mask8_tree_inl(m3, v3, sv, c0_base, c1_0 + 3, c2, c3)) return 0;
    return 1;
}

static __attribute__((noinline)) int record_oct8_avx2_cold(
    const float *p0, const float *p1, const float *p2, const float *p3,
    const float *pRLa, const float *pRRa0, const float *pRLb, const float *pRRb0,
    float thr, vn_tree_surv_vec *sv, int32_t c0_base, int32_t c1_0, int32_t c2, int32_t c3) {
    const __m256 tv = _mm256_set1_ps(thr);
    __m256 a0 = _mm256_loadu_ps(p0);
    __m256 l0 = _mm256_add_ps(a0, _mm256_loadu_ps(p1));
    __m256 l1 = _mm256_add_ps(a0, _mm256_loadu_ps(p1 - 1));
    __m256 a2_1 = _mm256_loadu_ps(p2 - 1);
    __m256 sl0 = _mm256_add_ps(l0, _mm256_add_ps(_mm256_loadu_ps(p2), _mm256_loadu_ps(p3)));
    __m256 sl1 = _mm256_add_ps(l0, _mm256_add_ps(a2_1, _mm256_loadu_ps(p3 - 1)));
    __m256 sl2 = _mm256_add_ps(l1, _mm256_add_ps(a2_1, _mm256_loadu_ps(p3 - 2)));
    __m256 sl3 = _mm256_add_ps(l1, _mm256_add_ps(_mm256_loadu_ps(p2 - 2), _mm256_loadu_ps(p3 - 3)));

    __m256 rla_m1 = _mm256_loadu_ps(pRLa - 1);
    __m256 v0 = _mm256_add_ps(sl0, _mm256_add_ps(_mm256_loadu_ps(pRLa), _mm256_loadu_ps(pRRa0)));
    __m256 v1 = _mm256_add_ps(sl0, _mm256_add_ps(rla_m1, _mm256_loadu_ps(pRRa0 - 1)));
    __m256 v2 = _mm256_add_ps(sl1, _mm256_add_ps(rla_m1, _mm256_loadu_ps(pRRa0 - 2)));
    __m256 v3 = _mm256_add_ps(sl1, _mm256_add_ps(_mm256_loadu_ps(pRLa - 2), _mm256_loadu_ps(pRRa0 - 3)));
    float tmp[64];
    _mm256_storeu_ps(tmp,      v0);
    _mm256_storeu_ps(tmp + 8,  v1);
    _mm256_storeu_ps(tmp + 16, v2);
    _mm256_storeu_ps(tmp + 24, v3);
    uint32_t ma = (uint32_t)_mm256_movemask_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ)) |
                  ((uint32_t)_mm256_movemask_ps(_mm256_cmp_ps(v1, tv, _CMP_GE_OQ)) << 8) |
                  ((uint32_t)_mm256_movemask_ps(_mm256_cmp_ps(v2, tv, _CMP_GE_OQ)) << 16) |
                  ((uint32_t)_mm256_movemask_ps(_mm256_cmp_ps(v3, tv, _CMP_GE_OQ)) << 24);

    __m256 rlb_m1 = _mm256_loadu_ps(pRLb - 1);
    __m256 v4 = _mm256_add_ps(sl2, _mm256_add_ps(_mm256_loadu_ps(pRLb), _mm256_loadu_ps(pRRb0)));
    __m256 v5 = _mm256_add_ps(sl2, _mm256_add_ps(rlb_m1, _mm256_loadu_ps(pRRb0 - 1)));
    __m256 v6 = _mm256_add_ps(sl3, _mm256_add_ps(rlb_m1, _mm256_loadu_ps(pRRb0 - 2)));
    __m256 v7 = _mm256_add_ps(sl3, _mm256_add_ps(_mm256_loadu_ps(pRLb - 2), _mm256_loadu_ps(pRRb0 - 3)));
    _mm256_storeu_ps(tmp + 32, v4);
    _mm256_storeu_ps(tmp + 40, v5);
    _mm256_storeu_ps(tmp + 48, v6);
    _mm256_storeu_ps(tmp + 56, v7);
    uint32_t mb = (uint32_t)_mm256_movemask_ps(_mm256_cmp_ps(v4, tv, _CMP_GE_OQ)) |
                  ((uint32_t)_mm256_movemask_ps(_mm256_cmp_ps(v5, tv, _CMP_GE_OQ)) << 8) |
                  ((uint32_t)_mm256_movemask_ps(_mm256_cmp_ps(v6, tv, _CMP_GE_OQ)) << 16) |
                  ((uint32_t)_mm256_movemask_ps(_mm256_cmp_ps(v7, tv, _CMP_GE_OQ)) << 24);
    uint64_t mask = (uint64_t)ma | ((uint64_t)mb << 32);
    while (mask) {
        int idx = __builtin_ctzll(mask);
        if (!emit_tree_surv(sv, c0_base + (idx & 7), c1_0 + (idx >> 3), c2, c3, tmp[idx])) return 0;
        mask &= mask - 1;
    }
    return 1;
}
#endif

static int cmp_tree_surv(const void *pa, const void *pb) {
    const vn_tree_surv *a = (const vn_tree_surv *)pa;
    const vn_tree_surv *b = (const vn_tree_surv *)pb;
    if (a->c0 != b->c0) return (a->c0 < b->c0) ? -1 : 1;
    if (a->c1 != b->c1) return (a->c1 < b->c1) ? -1 : 1;
    if (a->c2 != b->c2) return (a->c2 < b->c2) ? -1 : 1;
    if (a->c3 != b->c3) return (a->c3 < b->c3) ? -1 : 1;
    return 0;
}

static inline int tree_bits_for_span(uint64_t span) {
    return span ? (64 - __builtin_clzll(span)) : 0;
}

typedef struct {
    uint32_t key;
    uint32_t idx;
} vn_radix32;

typedef struct {
    uint64_t key;
    uint32_t idx;
} vn_radix64;

static inline void tree_write_surv_out(vn_survivors *out, const vn_bank_tile *bank, int64_t dst_i,
                                       const vn_tree_surv *r, const vn_tree_fexec *fx) {
    out->t.c[0][dst_i] = r->c0;
    out->t.c[1][dst_i] = r->c1;
    out->t.c[2][dst_i] = r->c2;
    out->t.c[3][dst_i] = r->c3;
    double lam[VN_NPHYS];
    vn_bank_eval_lam(bank, r->c0, r->c1, r->c2, lam);
    out->t.lam[0][dst_i] = lam[0] + vn_tree_fexec_shift(fx, r->c1, r->c2); /* executed track centre */
    out->t.lam[1][dst_i] = lam[1];
    out->t.lam[2][dst_i] = lam[2];
    out->t.parent[dst_i] = -1;
    out->t.shift_id[dst_i] = bank->shift_id;
    out->stat[dst_i] = r->stat;
    out->flags[dst_i] = 0;
    out->cluster[dst_i] = 0;
    if (out->aux) out->aux[dst_i] = 0;
}

/* Deterministic O(N) radix-sort survivor finalization (exact canonical (c0, c1, c2, c3) ascending order, aux = 0). */
static vn_status tree_finalize_survivors(vn_survivors *out, vn_arena *arena, const vn_bank_tile *bank,
                                         vn_tree_surv_vec *t_survs, int max_threads, int64_t total_surv,
                                         const vn_tree_fexec *fx) {
    if (!out || !arena) return VN_EINVAL;
    if (!out->stat || out->t.cap < total_surv) {
        int32_t stage = out->stage;
        int64_t need = total_surv > 0 ? total_surv : (out->t.cap > 0 ? out->t.cap : 1);
        vn_status st = vn_survivors_alloc(arena, need, stage, out);
        if (st != VN_OK) return st;
    }
    out->t.n = total_surv;
    if (total_surv == 0) return VN_OK;

    int non_empty_t = -1, n_non_empty = 0;
    for (int t = 0; t < max_threads; t++) {
        if (t_survs[t].n > 0) {
            non_empty_t = t;
            n_non_empty++;
        }
    }
    vn_tree_surv *recs = NULL;
    vn_tree_surv *merged = NULL;
    if (n_non_empty == 1) {
        recs = t_survs[non_empty_t].data;
    } else {
        merged = (vn_tree_surv *)malloc((size_t)total_surv * sizeof *merged);
        if (!merged) return VN_ENOMEM;
        int64_t pos = 0;
        for (int t = 0; t < max_threads; t++) {
            if (t_survs[t].n > 0) {
                memcpy(merged + pos, t_survs[t].data, (size_t)t_survs[t].n * sizeof *merged);
                pos += t_survs[t].n;
            }
        }
        recs = merged;
    }

    if (total_surv == 1) {
        tree_write_surv_out(out, bank, 0, &recs[0], fx);
        free(merged);
        return VN_OK;
    }

    int use_radix = (total_surv >= 256 && total_surv <= (int64_t)UINT32_MAX);
    int32_t min0 = recs[0].c0, max0 = recs[0].c0;
    int32_t min1 = recs[0].c1, max1 = recs[0].c1;
    int32_t min2 = recs[0].c2, max2 = recs[0].c2;
    int32_t min3 = recs[0].c3, max3 = recs[0].c3;
    int b0 = 0, b1 = 0, b2 = 0, b3 = 0, tot_bits = 0;
    if (use_radix) {
        for (int64_t i = 1; i < total_surv; i++) {
            int32_t v0 = recs[i].c0, v1 = recs[i].c1, v2 = recs[i].c2, v3 = recs[i].c3;
            if (v0 < min0) min0 = v0;
            if (v0 > max0) max0 = v0;
            if (v1 < min1) min1 = v1;
            if (v1 > max1) max1 = v1;
            if (v2 < min2) min2 = v2;
            if (v2 > max2) max2 = v2;
            if (v3 < min3) min3 = v3;
            if (v3 > max3) max3 = v3;
        }
        b0 = tree_bits_for_span((uint64_t)((int64_t)max0 - (int64_t)min0));
        b1 = tree_bits_for_span((uint64_t)((int64_t)max1 - (int64_t)min1));
        b2 = tree_bits_for_span((uint64_t)((int64_t)max2 - (int64_t)min2));
        b3 = tree_bits_for_span((uint64_t)((int64_t)max3 - (int64_t)min3));
        tot_bits = b0 + b1 + b2 + b3;
        if (tot_bits > 64) use_radix = 0;
    }

    if (use_radix && tot_bits <= 32) {
        uint32_t n_u = (uint32_t)total_surv;
        vn_radix32 *buf = (vn_radix32 *)malloc(2u * (size_t)n_u * sizeof *buf);
        if (buf) {
            vn_radix32 *cur = buf;
            vn_radix32 *nxt = buf + n_u;
            int n_pass = (tot_bits + 10) / 11;
            uint32_t hist[3][2048];
            if (n_pass > 0) memset(hist, 0, (size_t)n_pass * 2048u * sizeof(uint32_t));
            for (uint32_t i = 0; i < n_u; i++) {
                uint64_t k64 = (uint64_t)((int64_t)recs[i].c0 - (int64_t)min0);
                if (b1) k64 = (k64 << b1) | (uint64_t)((int64_t)recs[i].c1 - (int64_t)min1);
                if (b2) k64 = (k64 << b2) | (uint64_t)((int64_t)recs[i].c2 - (int64_t)min2);
                if (b3) k64 = (k64 << b3) | (uint64_t)((int64_t)recs[i].c3 - (int64_t)min3);
                uint32_t k32 = (uint32_t)k64;
                cur[i].key = k32;
                cur[i].idx = i;
                if (n_pass > 0) hist[0][k32 & 2047u]++;
                if (n_pass > 1) hist[1][(k32 >> 11) & 2047u]++;
                if (n_pass > 2) hist[2][(k32 >> 22) & 2047u]++;
            }
            for (int p = 0; p < n_pass; p++) {
                int sh = p * 11;
                uint32_t d0 = (cur[0].key >> sh) & 2047u;
                if (hist[p][d0] == n_u) continue;
                uint32_t sum = 0;
                for (int b = 0; b < 2048; b++) {
                    uint32_t c = hist[p][b];
                    hist[p][b] = sum;
                    sum += c;
                }
                for (uint32_t i = 0; i < n_u; i++) {
                    uint32_t d = (cur[i].key >> sh) & 2047u;
                    nxt[hist[p][d]++] = cur[i];
                }
                vn_radix32 *tmp = cur;
                cur = nxt;
                nxt = tmp;
            }
            for (uint32_t i = 0; i < n_u; i++) {
                tree_write_surv_out(out, bank, (int64_t)i, &recs[cur[i].idx], fx);
            }
            free(buf);
            free(merged);
            return VN_OK;
        }
    } else if (use_radix) {
        uint32_t n_u = (uint32_t)total_surv;
        vn_radix64 *buf = (vn_radix64 *)malloc(2u * (size_t)n_u * sizeof *buf);
        if (buf) {
            vn_radix64 *cur = buf;
            vn_radix64 *nxt = buf + n_u;
            int n_pass = (tot_bits + 10) / 11;
            uint32_t hist[6][2048];
            memset(hist, 0, (size_t)n_pass * 2048u * sizeof(uint32_t));
            for (uint32_t i = 0; i < n_u; i++) {
                uint64_t k64 = (uint64_t)((int64_t)recs[i].c0 - (int64_t)min0);
                if (b1) k64 = (k64 << b1) | (uint64_t)((int64_t)recs[i].c1 - (int64_t)min1);
                if (b2) k64 = (k64 << b2) | (uint64_t)((int64_t)recs[i].c2 - (int64_t)min2);
                if (b3) k64 = (k64 << b3) | (uint64_t)((int64_t)recs[i].c3 - (int64_t)min3);
                cur[i].key = k64;
                cur[i].idx = i;
                for (int p = 0; p < n_pass; p++) {
                    hist[p][(uint32_t)((k64 >> (p * 11)) & 2047u)]++;
                }
            }
            for (int p = 0; p < n_pass; p++) {
                int sh = p * 11;
                uint32_t d0 = (uint32_t)((cur[0].key >> sh) & 2047u);
                if (hist[p][d0] == n_u) continue;
                uint32_t sum = 0;
                for (int b = 0; b < 2048; b++) {
                    uint32_t c = hist[p][b];
                    hist[p][b] = sum;
                    sum += c;
                }
                for (uint32_t i = 0; i < n_u; i++) {
                    uint32_t d = (uint32_t)((cur[i].key >> sh) & 2047u);
                    nxt[hist[p][d]++] = cur[i];
                }
                vn_radix64 *tmp = cur;
                cur = nxt;
                nxt = tmp;
            }
            for (uint32_t i = 0; i < n_u; i++) {
                tree_write_surv_out(out, bank, (int64_t)i, &recs[cur[i].idx], fx);
            }
            free(buf);
            free(merged);
            return VN_OK;
        }
    }

    qsort(recs, (size_t)total_surv, sizeof *recs, cmp_tree_surv);
    for (int64_t i = 0; i < total_surv; i++) {
        tree_write_surv_out(out, bank, i, &recs[i], fx);
    }
    free(merged);
    return VN_OK;
}

/* Fused root add + threshold scan (zero RAM writes for root output!). */
static int tree_root_scan(const float *restrict A, const float *restrict B, int32_t n, float thr, int use_avx2,
                          vn_tree_surv_vec *sv, int32_t c0_start, int32_t c1, int32_t c2, int32_t c3) {
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        const __m256 tv = _mm256_set1_ps(thr);
        for (; k + 32 <= n; k += 32) {
            __m256 v0 = _mm256_add_ps(_mm256_loadu_ps(A + k),      _mm256_loadu_ps(B + k));
            __m256 v1 = _mm256_add_ps(_mm256_loadu_ps(A + k + 8),  _mm256_loadu_ps(B + k + 8));
            __m256 v2 = _mm256_add_ps(_mm256_loadu_ps(A + k + 16), _mm256_loadu_ps(B + k + 16));
            __m256 v3 = _mm256_add_ps(_mm256_loadu_ps(A + k + 24), _mm256_loadu_ps(B + k + 24));
            __m256 any = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ), _mm256_cmp_ps(v1, tv, _CMP_GE_OQ)),
                                      _mm256_or_ps(_mm256_cmp_ps(v2, tv, _CMP_GE_OQ), _mm256_cmp_ps(v3, tv, _CMP_GE_OQ)));
            if (__builtin_expect(_mm256_movemask_ps(any) != 0, 0)) {
                int m0 = _mm256_movemask_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ));
                int m1 = _mm256_movemask_ps(_mm256_cmp_ps(v1, tv, _CMP_GE_OQ));
                int m2 = _mm256_movemask_ps(_mm256_cmp_ps(v2, tv, _CMP_GE_OQ));
                int m3 = _mm256_movemask_ps(_mm256_cmp_ps(v3, tv, _CMP_GE_OQ));
                if (m0 && !record_mask8_tree(m0, v0, sv, c0_start + k,      c1, c2, c3)) return 0;
                if (m1 && !record_mask8_tree(m1, v1, sv, c0_start + k + 8,  c1, c2, c3)) return 0;
                if (m2 && !record_mask8_tree(m2, v2, sv, c0_start + k + 16, c1, c2, c3)) return 0;
                if (m3 && !record_mask8_tree(m3, v3, sv, c0_start + k + 24, c1, c2, c3)) return 0;
            }
        }
        for (; k + 8 <= n; k += 8) {
            __m256 v0 = _mm256_add_ps(_mm256_loadu_ps(A + k), _mm256_loadu_ps(B + k));
            int m0 = _mm256_movemask_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ));
            if (__builtin_expect(m0 != 0, 0)) {
                if (!record_mask8_tree(m0, v0, sv, c0_start + k, c1, c2, c3)) return 0;
            }
        }
    }
#else
    (void)use_avx2;
#endif
    for (; k < n; k++) {
        float v = A[k] + B[k];
        if (__builtin_expect(v >= thr, 0)) {
            if (!emit_tree_surv(sv, c0_start + k, c1, c2, c3, v)) return 0;
        }
    }
    return 1;
}

/* Shared-A paired root scan: scans A + B0 (c1_0) and A + B1 (c1_1) in one pass (loads A once, 32-wide / 1 movemask per 64 tpls). */
static int tree_root_scan_pair(const float *restrict A, const float *restrict B0, const float *restrict B1, int32_t n,
                               float thr, int use_avx2, vn_tree_surv_vec *sv, int32_t c0_start, int32_t c1_0,
                               int32_t c1_1, int32_t c2, int32_t c3) {
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        const __m256 tv = _mm256_set1_ps(thr);
        for (; k + 32 <= n; k += 32) {
            __m256 a0 = _mm256_loadu_ps(A + k),      a1 = _mm256_loadu_ps(A + k + 8);
            __m256 a2 = _mm256_loadu_ps(A + k + 16), a3 = _mm256_loadu_ps(A + k + 24);
            __m256 u0 = _mm256_add_ps(a0, _mm256_loadu_ps(B0 + k));
            __m256 u1 = _mm256_add_ps(a1, _mm256_loadu_ps(B0 + k + 8));
            __m256 u2 = _mm256_add_ps(a2, _mm256_loadu_ps(B0 + k + 16));
            __m256 u3 = _mm256_add_ps(a3, _mm256_loadu_ps(B0 + k + 24));
            __m256 v0 = _mm256_add_ps(a0, _mm256_loadu_ps(B1 + k));
            __m256 v1 = _mm256_add_ps(a1, _mm256_loadu_ps(B1 + k + 8));
            __m256 v2 = _mm256_add_ps(a2, _mm256_loadu_ps(B1 + k + 16));
            __m256 v3 = _mm256_add_ps(a3, _mm256_loadu_ps(B1 + k + 24));
            __m256 anyU = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(u0, tv, _CMP_GE_OQ), _mm256_cmp_ps(u1, tv, _CMP_GE_OQ)),
                                       _mm256_or_ps(_mm256_cmp_ps(u2, tv, _CMP_GE_OQ), _mm256_cmp_ps(u3, tv, _CMP_GE_OQ)));
            __m256 anyV = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ), _mm256_cmp_ps(v1, tv, _CMP_GE_OQ)),
                                       _mm256_or_ps(_mm256_cmp_ps(v2, tv, _CMP_GE_OQ), _mm256_cmp_ps(v3, tv, _CMP_GE_OQ)));
            if (__builtin_expect(_mm256_movemask_ps(_mm256_or_ps(anyU, anyV)) != 0, 0)) {
                if (_mm256_movemask_ps(anyU)) {
                    int mu0 = _mm256_movemask_ps(_mm256_cmp_ps(u0, tv, _CMP_GE_OQ));
                    int mu1 = _mm256_movemask_ps(_mm256_cmp_ps(u1, tv, _CMP_GE_OQ));
                    int mu2 = _mm256_movemask_ps(_mm256_cmp_ps(u2, tv, _CMP_GE_OQ));
                    int mu3 = _mm256_movemask_ps(_mm256_cmp_ps(u3, tv, _CMP_GE_OQ));
                    if (mu0 && !record_mask8_tree(mu0, u0, sv, c0_start + k,      c1_0, c2, c3)) return 0;
                    if (mu1 && !record_mask8_tree(mu1, u1, sv, c0_start + k + 8,  c1_0, c2, c3)) return 0;
                    if (mu2 && !record_mask8_tree(mu2, u2, sv, c0_start + k + 16, c1_0, c2, c3)) return 0;
                    if (mu3 && !record_mask8_tree(mu3, u3, sv, c0_start + k + 24, c1_0, c2, c3)) return 0;
                }
                if (_mm256_movemask_ps(anyV)) {
                    int mv0 = _mm256_movemask_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ));
                    int mv1 = _mm256_movemask_ps(_mm256_cmp_ps(v1, tv, _CMP_GE_OQ));
                    int mv2 = _mm256_movemask_ps(_mm256_cmp_ps(v2, tv, _CMP_GE_OQ));
                    int mv3 = _mm256_movemask_ps(_mm256_cmp_ps(v3, tv, _CMP_GE_OQ));
                    if (mv0 && !record_mask8_tree(mv0, v0, sv, c0_start + k,      c1_1, c2, c3)) return 0;
                    if (mv1 && !record_mask8_tree(mv1, v1, sv, c0_start + k + 8,  c1_1, c2, c3)) return 0;
                    if (mv2 && !record_mask8_tree(mv2, v2, sv, c0_start + k + 16, c1_1, c2, c3)) return 0;
                    if (mv3 && !record_mask8_tree(mv3, v3, sv, c0_start + k + 24, c1_1, c2, c3)) return 0;
                }
            }
        }
        for (; k + 8 <= n; k += 8) {
            __m256 a0 = _mm256_loadu_ps(A + k);
            __m256 u0 = _mm256_add_ps(a0, _mm256_loadu_ps(B0 + k));
            __m256 v0 = _mm256_add_ps(a0, _mm256_loadu_ps(B1 + k));
            int m0 = _mm256_movemask_ps(_mm256_cmp_ps(u0, tv, _CMP_GE_OQ));
            int m2 = _mm256_movemask_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ));
            if (__builtin_expect((m0 | m2) != 0, 0)) {
                if (m0 && !record_mask8_tree(m0, u0, sv, c0_start + k, c1_0, c2, c3)) return 0;
                if (m2 && !record_mask8_tree(m2, v0, sv, c0_start + k, c1_1, c2, c3)) return 0;
            }
        }
    }
#else
    (void)use_avx2;
#endif
    for (; k < n; k++) {
        float a = A[k];
        float v0 = a + B0[k];
        if (__builtin_expect(v0 >= thr, 0)) {
            if (!emit_tree_surv(sv, c0_start + k, c1_0, c2, c3, v0)) return 0;
        }
        float v1 = a + B1[k];
        if (__builtin_expect(v1 >= thr, 0)) {
            if (!emit_tree_surv(sv, c0_start + k, c1_1, c2, c3, v1)) return 0;
        }
    }
    return 1;
}

/* Quad-fused top-level right-half butterfly + root add + threshold scan (zero tmpR stores/loads!).
 * Evaluates 4 consecutive root slopes d = 2q, 2q+1, 2q+2, 2q+3 sharing RL[qp], RR[qp] and SL[q], SL[q+1].
 * Requires dm = msh(2q+2) - msh(2q) in {0, -1}, msh(2q)==msh(2q+1), msh(2q+2)==msh(2q+3). */
static __attribute__((noinline)) int tree_fused_root_quad(const float *restrict pRL, const float *restrict pRR0, const float *restrict pRR1,
                                const float *restrict pSL0, const float *restrict pSL1, int32_t n, int32_t dm,
                                float thr, int use_avx2, vn_tree_surv_vec *sv, int32_t c0_start, int32_t c1_0,
                                int32_t c2, int32_t c3) {
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2 && n >= 8) {
        const __m256 tv = _mm256_set1_ps(thr);
        __m256 r0_prev = _mm256_set1_ps(pRL[-1] + pRR0[-1]);
        __m256 r1_prev;
        if (dm == 0) {
            r1_prev = _mm256_setr_ps(0.0f, 0.0f, 0.0f, 0.0f, 0.0f, 0.0f, pRL[-2] + pRR1[-2], pRL[-1] + pRR1[-1]);
            for (; k + 8 <= n; k += 8) {
                __m256 rl = _mm256_loadu_ps(pRL + k);
                __m256 r0 = _mm256_add_ps(rl, _mm256_loadu_ps(pRR0 + k));
                __m256 r1 = _mm256_add_ps(rl, _mm256_loadu_ps(pRR1 + k));
                __m256 mid0 = _mm256_permute2f128_ps(r0_prev, r0, 0x21);
                __m256 r0_m1 = _mm256_castsi256_ps(_mm256_alignr_epi8(_mm256_castps_si256(r0), _mm256_castps_si256(mid0), 12));
                __m256 mid1 = _mm256_permute2f128_ps(r1_prev, r1, 0x21);
                __m256 r1_m1 = _mm256_castsi256_ps(_mm256_alignr_epi8(_mm256_castps_si256(r1), _mm256_castps_si256(mid1), 12));
                __m256 r1_m2 = _mm256_castsi256_ps(_mm256_alignr_epi8(_mm256_castps_si256(r1), _mm256_castps_si256(mid1), 8));
                __m256 sl0 = _mm256_loadu_ps(pSL0 + k);
                __m256 sl1 = _mm256_loadu_ps(pSL1 + k);
                __m256 v0 = _mm256_add_ps(sl0, r0);
                __m256 v1 = _mm256_add_ps(sl0, r0_m1);
                __m256 v2 = _mm256_add_ps(sl1, r1_m1);
                __m256 v3 = _mm256_add_ps(sl1, r1_m2);
                __m256 any = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ), _mm256_cmp_ps(v1, tv, _CMP_GE_OQ)),
                                          _mm256_or_ps(_mm256_cmp_ps(v2, tv, _CMP_GE_OQ), _mm256_cmp_ps(v3, tv, _CMP_GE_OQ)));
                if (__builtin_expect(_mm256_movemask_ps(any) != 0, 0)) {
                    if (!record_quad_tree(v0, v1, v2, v3, tv, sv, c0_start + k, c1_0, c2, c3)) return 0;
                }
                r0_prev = r0;
                r1_prev = r1;
            }
        } else {
            /* dm == -1 */
            r1_prev = _mm256_setr_ps(0.0f, 0.0f, 0.0f, 0.0f, 0.0f, pRL[-3] + pRR1[-3], pRL[-2] + pRR1[-2],
                                     pRL[-1] + pRR1[-1]);
            for (; k + 8 <= n; k += 8) {
                __m256 rl = _mm256_loadu_ps(pRL + k);
                __m256 r0 = _mm256_add_ps(rl, _mm256_loadu_ps(pRR0 + k));
                __m256 r1 = _mm256_add_ps(rl, _mm256_loadu_ps(pRR1 + k));
                __m256 mid0 = _mm256_permute2f128_ps(r0_prev, r0, 0x21);
                __m256 r0_m1 = _mm256_castsi256_ps(_mm256_alignr_epi8(_mm256_castps_si256(r0), _mm256_castps_si256(mid0), 12));
                __m256 mid1 = _mm256_permute2f128_ps(r1_prev, r1, 0x21);
                __m256 r1_m2 = _mm256_castsi256_ps(_mm256_alignr_epi8(_mm256_castps_si256(r1), _mm256_castps_si256(mid1), 8));
                __m256 r1_m3 = _mm256_castsi256_ps(_mm256_alignr_epi8(_mm256_castps_si256(r1), _mm256_castps_si256(mid1), 4));
                __m256 sl0 = _mm256_loadu_ps(pSL0 + k);
                __m256 sl1 = _mm256_loadu_ps(pSL1 + k);
                __m256 v0 = _mm256_add_ps(sl0, r0);
                __m256 v1 = _mm256_add_ps(sl0, r0_m1);
                __m256 v2 = _mm256_add_ps(sl1, r1_m2);
                __m256 v3 = _mm256_add_ps(sl1, r1_m3);
                __m256 any = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ), _mm256_cmp_ps(v1, tv, _CMP_GE_OQ)),
                                          _mm256_or_ps(_mm256_cmp_ps(v2, tv, _CMP_GE_OQ), _mm256_cmp_ps(v3, tv, _CMP_GE_OQ)));
                if (__builtin_expect(_mm256_movemask_ps(any) != 0, 0)) {
                    if (!record_quad_tree(v0, v1, v2, v3, tv, sv, c0_start + k, c1_0, c2, c3)) return 0;
                }
                r0_prev = r0;
                r1_prev = r1;
            }
        }
    }
#else
    (void)use_avx2;
#endif
    for (; k < n; k++) {
        float sl0 = pSL0[k], sl1 = pSL1[k];
        float v0 = sl0 + (pRL[k] + pRR0[k]);
        if (__builtin_expect(v0 >= thr, 0)) {
            if (!emit_tree_surv(sv, c0_start + k, c1_0, c2, c3, v0)) return 0;
        }
        float v1 = sl0 + (pRL[k - 1] + pRR0[k - 1]);
        if (__builtin_expect(v1 >= thr, 0)) {
            if (!emit_tree_surv(sv, c0_start + k, c1_0 + 1, c2, c3, v1)) return 0;
        }
        float v2 = sl1 + (pRL[k + dm - 1] + pRR1[k + dm - 1]);
        if (__builtin_expect(v2 >= thr, 0)) {
            if (!emit_tree_surv(sv, c0_start + k, c1_0 + 2, c2, c3, v2)) return 0;
        }
        float v3 = sl1 + (pRL[k + dm - 2] + pRR1[k + dm - 2]);
        if (__builtin_expect(v3 >= thr, 0)) {
            if (!emit_tree_surv(sv, c0_start + k, c1_0 + 3, c2, c3, v3)) return 0;
        }
    }
    return 1;
}

static __attribute__((noinline)) int record_oct8_tree_scalar(
    const float *p0, const float *p1, const float *p2, const float *p3,
    const float *pRLa, const float *pRRa0, const float *pRLb, const float *pRRb0,
    int32_t m, float thr, vn_tree_surv_vec *sv, int32_t c0_base, int32_t c1_0, int32_t c2, int32_t c3) {
    const float *pRRa1 = pRRa0 - 1;
    const float *pRRb1 = pRRb0 - 1;
    for (int32_t j = 0; j < m; j++) {
        float l0 = p0[j] + p1[j];
        float l1 = p0[j] + p1[j - 1];
        float sl0 = l0 + (p2[j] + p3[j]);
        float sl1 = l0 + (p2[j - 1] + p3[j - 1]);
        float sl2 = l1 + (p2[j - 1] + p3[j - 2]);
        float sl3 = l1 + (p2[j - 2] + p3[j - 3]);
        float v[8];
        v[0] = sl0 + (pRLa[j] + pRRa0[j]);
        v[1] = sl0 + (pRLa[j - 1] + pRRa0[j - 1]);
        v[2] = sl1 + (pRLa[j - 1] + pRRa1[j - 1]);
        v[3] = sl1 + (pRLa[j - 2] + pRRa1[j - 2]);
        v[4] = sl2 + (pRLb[j] + pRRb0[j]);
        v[5] = sl2 + (pRLb[j - 1] + pRRb0[j - 1]);
        v[6] = sl3 + (pRLb[j - 1] + pRRb1[j - 1]);
        v[7] = sl3 + (pRLb[j - 2] + pRRb1[j - 2]);
        for (int b = 0; b < 8; b++) {
            if (__builtin_expect(v[b] >= thr, 0)) {
                if (!emit_tree_surv(sv, c0_base + j, c1_0 + b, c2, c3, v[b])) return 0;
            }
        }
    }
    return 1;
}

/* Oct-fused SL top-level Radix-4 + right-half butterfly + root add + threshold scan:
 * Evaluates 8 consecutive root slopes d = 8*qg + 0..7 directly from SL grandchildren (p0..p3)
 * and right-half children (pRLa/pRRa0, pRLb/pRRb0, using pRRa1=pRRa0-1 and pRRb1=pRRb0-1 so all 8 pointers
 * stay in GP registers with zero spills!), zero port-5 shuffles, and 1 vmovmskps per 64 templates. */
static __attribute__((noinline)) int tree_fused_root_oct(
    const float *restrict p0, const float *restrict p1, const float *restrict p2, const float *restrict p3,
    const float *restrict pRLa, const float *restrict pRRa0,
    const float *restrict pRLb, const float *restrict pRRb0,
    int32_t n, float thr, int use_avx2, vn_tree_surv_vec *sv,
    int32_t c0_start, int32_t c1_0, int32_t c2, int32_t c3) {
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2 && n >= 8) {
        const __m256 tv = _mm256_set1_ps(thr);
        for (; k + 8 <= n; k += 8) {
            /* Compute sl0..sl3 up front with minimal live registers, then combine with right halves. */
            __m256 a0 = _mm256_loadu_ps(p0 + k);
            __m256 l0 = _mm256_add_ps(a0, _mm256_loadu_ps(p1 + k));
            __m256 l1 = _mm256_add_ps(a0, _mm256_loadu_ps(p1 + k - 1));
            __m256 a2_1 = _mm256_loadu_ps(p2 + k - 1);
            __m256 sl0 = _mm256_add_ps(l0, _mm256_add_ps(_mm256_loadu_ps(p2 + k), _mm256_loadu_ps(p3 + k)));
            __m256 sl1 = _mm256_add_ps(l0, _mm256_add_ps(a2_1, _mm256_loadu_ps(p3 + k - 1)));
            __m256 sl2 = _mm256_add_ps(l1, _mm256_add_ps(a2_1, _mm256_loadu_ps(p3 + k - 2)));
            __m256 sl3 = _mm256_add_ps(l1, _mm256_add_ps(_mm256_loadu_ps(p2 + k - 2), _mm256_loadu_ps(p3 + k - 3)));

            /* Lower quad (d = c1_0 + 0..3): sl0, sl1 + pRLa / pRRa0 / (pRRa0 - 1) */
            __m256 rla_m1 = _mm256_loadu_ps(pRLa + k - 1);
            __m256 v0 = _mm256_add_ps(sl0, _mm256_add_ps(_mm256_loadu_ps(pRLa + k), _mm256_loadu_ps(pRRa0 + k)));
            __m256 v1 = _mm256_add_ps(sl0, _mm256_add_ps(rla_m1, _mm256_loadu_ps(pRRa0 + k - 1)));
            __m256 v2 = _mm256_add_ps(sl1, _mm256_add_ps(rla_m1, _mm256_loadu_ps(pRRa0 + k - 2)));
            __m256 v3 = _mm256_add_ps(sl1, _mm256_add_ps(_mm256_loadu_ps(pRLa + k - 2), _mm256_loadu_ps(pRRa0 + k - 3)));
            __m256 any_a = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ), _mm256_cmp_ps(v1, tv, _CMP_GE_OQ)),
                                        _mm256_or_ps(_mm256_cmp_ps(v2, tv, _CMP_GE_OQ), _mm256_cmp_ps(v3, tv, _CMP_GE_OQ)));

            /* Upper quad (d = c1_0 + 4..7): sl2, sl3 + pRLb / pRRb0 / (pRRb0 - 1) */
            __m256 rlb_m1 = _mm256_loadu_ps(pRLb + k - 1);
            __m256 v4 = _mm256_add_ps(sl2, _mm256_add_ps(_mm256_loadu_ps(pRLb + k), _mm256_loadu_ps(pRRb0 + k)));
            __m256 v5 = _mm256_add_ps(sl2, _mm256_add_ps(rlb_m1, _mm256_loadu_ps(pRRb0 + k - 1)));
            __m256 v6 = _mm256_add_ps(sl3, _mm256_add_ps(rlb_m1, _mm256_loadu_ps(pRRb0 + k - 2)));
            __m256 v7 = _mm256_add_ps(sl3, _mm256_add_ps(_mm256_loadu_ps(pRLb + k - 2), _mm256_loadu_ps(pRRb0 + k - 3)));
            __m256 any_b = _mm256_or_ps(_mm256_or_ps(_mm256_cmp_ps(v4, tv, _CMP_GE_OQ), _mm256_cmp_ps(v5, tv, _CMP_GE_OQ)),
                                        _mm256_or_ps(_mm256_cmp_ps(v6, tv, _CMP_GE_OQ), _mm256_cmp_ps(v7, tv, _CMP_GE_OQ)));

            if (__builtin_expect(_mm256_movemask_ps(_mm256_or_ps(any_a, any_b)) != 0, 0)) {
                if (!record_oct8_avx2_cold(p0 + k, p1 + k, p2 + k, p3 + k, pRLa + k, pRRa0 + k, pRLb + k, pRRb0 + k,
                                           thr, sv, c0_start + k, c1_0, c2, c3)) {
                    return 0;
                }
            }
        }
    }
#else
    (void)use_avx2;
#endif
    if (k < n) {
        if (!record_oct8_tree_scalar(p0 + k, p1 + k, p2 + k, p3 + k, pRLa + k, pRRa0 + k, pRLb + k, pRRb0 + k,
                                     n - k, thr, sv, c0_start + k, c1_0, c2, c3)) {
            return 0;
        }
    }
    return 1;
}

/* Fused threshold scan on a single buffer (L_tree == 0 leaf-collapse only). */
static int tree_leaf_scan(const float *restrict A, int32_t n, float thr, int use_avx2, vn_tree_surv_vec *sv,
                          int32_t c0_start, int32_t c1, int32_t c2, int32_t c3) {
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        const __m256 tv = _mm256_set1_ps(thr);
        for (; k + 8 <= n; k += 8) {
            __m256 v0 = _mm256_loadu_ps(A + k);
            int m0 = _mm256_movemask_ps(_mm256_cmp_ps(v0, tv, _CMP_GE_OQ));
            if (__builtin_expect(m0 != 0, 0)) {
                if (!record_mask8_tree(m0, v0, sv, c0_start + k, c1, c2, c3)) return 0;
            }
        }
    }
#else
    (void)use_avx2;
#endif
    for (; k < n; k++) {
        if (__builtin_expect(A[k] >= thr, 0)) {
            if (!emit_tree_surv(sv, c0_start + k, c1, c2, c3, A[k])) return 0;
        }
    }
    return 1;
}

/* Compute Brady level ranges [dl, dh] and [j_lo, j_hi] top-down from L_sub to 0. */
static inline void brady_plan_levels(int32_t L_sub, int32_t d_lo, int32_t d_hi, int32_t out_j0, int32_t out_len,
                                     int32_t dl[16], int32_t dh[16], int32_t j_lo[16], int32_t j_hi[16]) {
    dl[L_sub] = d_lo;
    dh[L_sub] = d_hi;
    j_lo[L_sub] = out_j0;
    j_hi[L_sub] = out_j0 + out_len;
    for (int32_t l = L_sub - 1; l >= 0; l--) {
        dl[l] = dl[l + 1] >> 1;
        dh[l] = dh[l + 1] >> 1;
        int32_t max_sh = (dh[l + 1] + 1) >> 1;
        j_lo[l] = j_lo[l + 1] - max_sh;
        if (j_lo[l] < 0) j_lo[l] = 0;
        j_hi[l] = j_hi[l + 1];
    }
}

/* Avoid 1 KB / 4 KB power-of-2 row strides that cause 4K-aliasing and L1D set conflicts. */
static inline int32_t tree_pad_stride(int32_t len) {
    int32_t s = (int32_t)VN_ROUND_UP(len, 16);
    if ((s & 255) == 0) s += 16;
    return s;
}

/* Depth-first post-order Brady subtree recursion: computes level L_cur directly into compact out_buf
 * (row d - dl[L_cur] at out_buf + (d - dl[L_cur]) * out_stride, length j_hi[L_cur] - j_lo[L_cur]).
 * seg_ptrs[s] is indexed in shifted coordinates where j_lo[0] == 0.
 * Scratch requirement: strictly < 2 * (1 << L_cur) * max_len_rounded floats. */
static void run_brady_df(const float *const *seg_ptrs, int32_t L_cur, int32_t G_inc, const int32_t *dl,
                         const int32_t *dh, const int32_t *j_lo, const int32_t *j_hi, int32_t out_stride,
                         float *out_buf, float *scratch, int use_avx2, uint64_t *nodes_count) {
    if (L_cur == 0) {
        int32_t len0 = j_hi[0] - j_lo[0];
        tree_collapse_leaf(seg_ptrs, G_inc, j_lo[0], len0, out_buf, use_avx2);
        if (nodes_count && G_inc > 1) *nodes_count += (uint64_t)(G_inc - 1) * (uint64_t)len0;
        return;
    }

    if (L_cur == 1) {
        int32_t d0 = dl[1], d1 = dh[1];
        int32_t x0 = j_lo[1], len = j_hi[1] - x0;
        const float *pL;
        const float *pR;
        if (G_inc == 1) {
            pL = seg_ptrs[0] + x0;
            pR = seg_ptrs[1] + x0;
        } else {
            int32_t x0_0 = j_lo[0], len0 = j_hi[0] - x0_0;
            int32_t ls = (int32_t)VN_ROUND_UP(len0, 16);
            float *leafL = scratch;
            float *leafR = scratch + ls;
            tree_collapse_leaf(seg_ptrs, G_inc, x0_0, len0, leafL, use_avx2);
            tree_collapse_leaf(seg_ptrs + G_inc, G_inc, x0_0, len0, leafR, use_avx2);
            if (nodes_count) *nodes_count += 2u * (uint64_t)(G_inc - 1) * (uint64_t)len0;
            int32_t off = x0 - x0_0;
            pL = leafL + off;
            pR = leafR + off;
        }
        if (d0 == 0 && d1 == 1) {
            tree_vec_add_pair(pL, pR, pR - 1, out_buf, out_buf + out_stride, len, use_avx2);
            if (nodes_count) *nodes_count += 2u * (uint64_t)len;
        } else {
            for (int32_t d = d0; d <= d1; d++) {
                int32_t sh = (d + 1) >> 1;
                tree_vec_add(pL, pR - sh, out_buf + (size_t)(d - d0) * (size_t)out_stride, len, use_avx2);
            }
            if (nodes_count) *nodes_count += (uint64_t)(d1 - d0 + 1) * (uint64_t)len;
        }
        return;
    }

    if (L_cur == 2 && G_inc == 1) {
        int32_t d0 = dl[2], d1 = dh[2];
        int32_t x0 = j_lo[2], len = j_hi[2] - x0;
        int32_t req_back = (d1 == 0) ? 0 : (d1 == 1 ? 1 : (d1 == 2 ? 2 : 3));
        if (x0 >= j_lo[0] + req_back) {
            const float *p0 = seg_ptrs[0] + x0;
            const float *p1 = seg_ptrs[1] + x0;
            const float *p2 = seg_ptrs[2] + x0;
            const float *p3 = seg_ptrs[3] + x0;
            int handled = 0;
            if (d0 == 0 && d1 == 3) {
                tree_brady_l2_quad(p0, p1, p2, p3, out_buf, out_buf + out_stride, out_buf + 2 * (size_t)out_stride,
                                   out_buf + 3 * (size_t)out_stride, len, use_avx2);
                handled = 1;
            } else if (d0 == 0 && d1 == 1) {
                tree_brady_l2_pair(p0, p1, p2, p3, out_buf, out_buf + out_stride, len, use_avx2);
                handled = 1;
            } else if (d0 == 2 && d1 == 3) {
                tree_brady_l2_pair(p0, p1 - 1, p2 - 1, p3 - 2, out_buf, out_buf + out_stride, len, use_avx2);
                handled = 1;
            } else if (d0 == d1) {
                int32_t s1 = d0 >> 1, s2 = (d0 + 1) >> 1, s3 = d0;
                tree_brady_l2_single(p0, p1 - s1, p2 - s2, p3 - s3, out_buf, len, use_avx2);
                handled = 1;
            }
            if (handled) {
                if (nodes_count) {
                    int32_t len1 = j_hi[1] - j_lo[1];
                    int32_t nd1 = dh[1] - dl[1] + 1;
                    int32_t nd2 = d1 - d0 + 1;
                    *nodes_count += 2u * (uint64_t)nd1 * (uint64_t)len1 + (uint64_t)nd2 * (uint64_t)len;
                }
                return;
            }
        }
    }

    int32_t L_ch = L_cur - 1;
    int32_t M_ch = 1 << L_ch;
    int32_t d0_p = dl[L_ch], nd_p = dh[L_ch] - d0_p + 1;
    int32_t ch_x0 = j_lo[L_ch], ch_len = j_hi[L_ch] - ch_x0;
    int32_t ch_stride = (int32_t)VN_ROUND_UP(ch_len, 16);
    size_t ch_fl = (size_t)nd_p * (size_t)ch_stride;

    float *childL = scratch;
    float *childR = scratch + ch_fl;
    float *sub_scr = childR + ch_fl;

    run_brady_df(seg_ptrs, L_ch, G_inc, dl, dh, j_lo, j_hi, ch_stride, childL, childR, use_avx2, nodes_count);
    run_brady_df(seg_ptrs + (size_t)M_ch * (size_t)G_inc, L_ch, G_inc, dl, dh, j_lo, j_hi, ch_stride, childR, sub_scr,
                 use_avx2, nodes_count);

    int32_t dl_l = dl[L_cur], dh_l = dh[L_cur];
    int32_t xl = j_lo[L_cur], len = j_hi[L_cur] - xl;
    int32_t off_in_ch = xl - ch_x0;
    const float *blkL = childL + off_in_ch;
    const float *blkR = childR + off_in_ch;

    int32_t d = dl_l;
    if ((d & 1) && d <= dh_l) {
        int32_t q = (d >> 1) - d0_p;
        int32_t sh = (d + 1) >> 1;
        tree_vec_add(blkL + (size_t)q * (size_t)ch_stride, blkR + (size_t)q * (size_t)ch_stride - sh,
                     out_buf + (size_t)(d - dl_l) * (size_t)out_stride, len, use_avx2);
        d++;
    }
    for (; d + 1 <= dh_l; d += 2) {
        int32_t q = (d >> 1) - d0_p;
        int32_t sh0 = d >> 1;
        int32_t sh1 = sh0 + 1;
        const float *pA = blkL + (size_t)q * (size_t)ch_stride;
        const float *pB = blkR + (size_t)q * (size_t)ch_stride;
        tree_vec_add_pair(pA, pB - sh0, pB - sh1, out_buf + (size_t)(d - dl_l) * (size_t)out_stride,
                          out_buf + (size_t)(d + 1 - dl_l) * (size_t)out_stride, len, use_avx2);
    }
    if (d <= dh_l) {
        int32_t q = (d >> 1) - d0_p;
        int32_t sh = (d + 1) >> 1;
        tree_vec_add(blkL + (size_t)q * (size_t)ch_stride, blkR + (size_t)q * (size_t)ch_stride - sh,
                     out_buf + (size_t)(d - dl_l) * (size_t)out_stride, len, use_avx2);
    }
    if (nodes_count) *nodes_count += (uint64_t)(dh_l - dl_l + 1) * (uint64_t)len;
}

/* Lazy leaf-row source for tight-window depth-first Brady recursion (L_tree >= 6).
 * Resolves exact per-leaf windows [x_lo, x_hi) at leaves (L_cur <= 3), avoiding eager
 * O(M_seg * stride) edge_buf copies and L3 thrashing when segments sit near tile edges. */
typedef struct {
    const float *const *seg_rows;
    const int64_t *seg_offs;
    int64_t row_len;
    int64_t k0_minus_halo;
    int32_t qH;
    int32_t G_inc;
    int32_t req_lo_ref;
    int32_t s_base_idx;
    int32_t stride;
    float *edge_leaf;
    const float *zero_row;
    const float **tmp_ptrs;
} vn_tight_src;

/* Safe pointer preparation for exact needed slice [req_lo, req_hi) of a tile row.
 * Returned pointer p satisfies p[j] == src_row[base_off + req_lo + j] (0 if out of [0, row_len)).
 * Zero-copy without pointer UB whenever [base_off + req_lo, base_off + req_hi) lies inside [0, row_len]. */
static inline const float *prep_tile_row_range(const float *src_row, int64_t row_len, int64_t base_off, int32_t req_lo,
                                               int32_t req_hi, float *scratch_row, const float *zero_row) {
    int64_t rlen = (int64_t)(req_hi - req_lo);
    if (rlen <= 0 || !src_row) return zero_row;
    int64_t s_base = base_off + (int64_t)req_lo;
    if (s_base >= 0 && s_base + rlen <= row_len) {
        return src_row + s_base;
    }
    if (s_base >= row_len || s_base + rlen <= 0) {
        return zero_row;
    }
    int64_t left_pad = (s_base < 0) ? -s_base : 0;
    int64_t src_lo = (s_base < 0) ? 0 : s_base;
    int64_t copy_len = rlen - left_pad;
    if (src_lo + copy_len > row_len) copy_len = row_len - src_lo;
    int64_t right_pad = rlen - left_pad - copy_len;
    if (left_pad > 0) memset(scratch_row, 0, (size_t)left_pad * sizeof(float));
    if (copy_len > 0) memcpy(scratch_row + left_pad, src_row + src_lo, (size_t)copy_len * sizeof(float));
    if (right_pad > 0) memset(scratch_row + left_pad + copy_len, 0, (size_t)right_pad * sizeof(float));
    return scratch_row;
}

static inline int tight_leaf_needs_copy(const vn_tight_src *src, int32_t seg_off, int32_t x_lo, int32_t x_hi) {
    int32_t s_loc = src->s_base_idx + seg_off;
    const float *row = src->seg_rows[s_loc];
    int64_t rlen = (int64_t)(x_hi - x_lo);
    if (rlen <= 0 || !row) return 0;
    int64_t base_off = src->seg_offs[s_loc] + src->k0_minus_halo;
    if (src->qH != 0) base_off -= (int64_t)src->qH * (int64_t)(seg_off / src->G_inc);
    int64_t s_base = base_off + (int64_t)(src->req_lo_ref + x_lo);
    if (s_base >= 0 && s_base + rlen <= src->row_len) return 0;
    if (s_base >= src->row_len || s_base + rlen <= 0) return 0;
    return 1;
}

static inline const float *tight_leaf_ptr(const vn_tight_src *src, int32_t seg_off, int32_t x_lo, int32_t x_hi,
                                          float *scratch_row) {
    int32_t s_loc = src->s_base_idx + seg_off;
    int64_t base_off = src->seg_offs[s_loc] + src->k0_minus_halo;
    if (src->qH != 0) base_off -= (int64_t)src->qH * (int64_t)(seg_off / src->G_inc);
    return prep_tile_row_range(src->seg_rows[s_loc], src->row_len, base_off, src->req_lo_ref + x_lo,
                               src->req_lo_ref + x_hi, scratch_row, src->zero_row);
}

/* Tight-window depth-first post-order Brady recursion (L_tree >= 6):
 * childL computes ONLY [xl, xh) (zero wasted left halo) and childR computes ONLY [xl - max_sh, xh - min_sh)
 * (zero wasted right halo). Leaf rows are prepared lazily at L_cur <= 3 for their exact needed window. */
static void run_brady_df_tight(const vn_tight_src *src, int32_t seg_off, int32_t L_cur, int32_t G_inc,
                               const int32_t *dl, const int32_t *dh, int32_t xl, int32_t xh, int32_t out_stride,
                               float *out_buf, float *scratch, int use_avx2, uint64_t *nodes_count) {
    int32_t len = xh - xl;
    if (L_cur == 0) {
        if (G_inc == 1) {
            const float *p0 = tight_leaf_ptr(src, seg_off, xl, xh, src->edge_leaf);
            memcpy(out_buf, p0, (size_t)len * sizeof(float));
        } else {
            for (int32_t g = 0; g < G_inc; g++) {
                src->tmp_ptrs[g] = tight_leaf_ptr(src, seg_off + g, xl, xh,
                                                  src->edge_leaf + (size_t)g * (size_t)src->stride);
            }
            tree_collapse_leaf(src->tmp_ptrs, G_inc, 0, len, out_buf, use_avx2);
            if (nodes_count) *nodes_count += (uint64_t)(G_inc - 1) * (uint64_t)len;
        }
        return;
    }

    if (L_cur == 1) {
        int32_t d0 = dl[1], d1 = dh[1];
        int32_t min_sh = (d0 + 1) >> 1;
        int32_t max_sh = (d1 + 1) >> 1;
        int32_t xR_lo = xl - max_sh;
        int32_t xR_hi = xh - min_sh;
        int32_t lenR = xR_hi - xR_lo;
        const float *pL;
        const float *pR;
        if (G_inc == 1) {
            pL = tight_leaf_ptr(src, seg_off, xl, xh, src->edge_leaf);
            pR = tight_leaf_ptr(src, seg_off + 1, xR_lo, xR_hi, src->edge_leaf + (size_t)src->stride) + max_sh;
        } else {
            int32_t strL = (int32_t)VN_ROUND_UP(len, 16);
            float *leafL = scratch;
            float *leafR = scratch + strL;
            for (int32_t g = 0; g < G_inc; g++) {
                src->tmp_ptrs[g] = tight_leaf_ptr(src, seg_off + g, xl, xh,
                                                  src->edge_leaf + (size_t)g * (size_t)src->stride);
            }
            tree_collapse_leaf(src->tmp_ptrs, G_inc, 0, len, leafL, use_avx2);
            for (int32_t g = 0; g < G_inc; g++) {
                src->tmp_ptrs[g] = tight_leaf_ptr(src, seg_off + G_inc + g, xR_lo, xR_hi,
                                                  src->edge_leaf + (size_t)(G_inc + g) * (size_t)src->stride);
            }
            tree_collapse_leaf(src->tmp_ptrs, G_inc, 0, lenR, leafR, use_avx2);
            if (nodes_count) *nodes_count += (uint64_t)(G_inc - 1) * (uint64_t)(len + lenR);
            pL = leafL;
            pR = leafR + max_sh;
        }
        if (d0 == 0 && d1 == 1) {
            tree_vec_add_pair(pL, pR, pR - 1, out_buf, out_buf + out_stride, len, use_avx2);
            if (nodes_count) *nodes_count += 2u * (uint64_t)len;
        } else {
            for (int32_t d = d0; d <= d1; d++) {
                int32_t sh = (d + 1) >> 1;
                tree_vec_add(pL, pR - sh, out_buf + (size_t)(d - d0) * (size_t)out_stride, len, use_avx2);
            }
            if (nodes_count) *nodes_count += (uint64_t)(d1 - d0 + 1) * (uint64_t)len;
        }
        return;
    }

    if (L_cur == 2 && G_inc == 1) {
        int32_t d0 = dl[2], d1 = dh[2];
        int handled = 0;
        if (d0 == 0 && d1 == 3) {
            int need_cp = tight_leaf_needs_copy(src, seg_off, xl, xh) |
                          tight_leaf_needs_copy(src, seg_off + 1, xl - 1, xh) |
                          tight_leaf_needs_copy(src, seg_off + 2, xl - 2, xh) |
                          tight_leaf_needs_copy(src, seg_off + 3, xl - 3, xh);
            if (!need_cp) {
                const float *p0 = tight_leaf_ptr(src, seg_off,     xl,     xh, NULL);
                const float *p1 = tight_leaf_ptr(src, seg_off + 1, xl - 1, xh, NULL) + 1;
                const float *p2 = tight_leaf_ptr(src, seg_off + 2, xl - 2, xh, NULL) + 2;
                const float *p3 = tight_leaf_ptr(src, seg_off + 3, xl - 3, xh, NULL) + 3;
                tree_brady_l2_quad(p0, p1, p2, p3, out_buf, out_buf + out_stride, out_buf + 2 * (size_t)out_stride,
                                   out_buf + 3 * (size_t)out_stride, len, use_avx2);
            } else {
                float leaf_edge[4 * 272] __attribute__((aligned(64)));
                for (int32_t kc = 0; kc < len; kc += 256) {
                    int32_t clen = (len - kc < 256) ? (len - kc) : 256;
                    int32_t x0 = xl + kc, x1 = x0 + clen;
                    const float *p0 = tight_leaf_ptr(src, seg_off,     x0,     x1, leaf_edge);
                    const float *p1 = tight_leaf_ptr(src, seg_off + 1, x0 - 1, x1, leaf_edge + 272) + 1;
                    const float *p2 = tight_leaf_ptr(src, seg_off + 2, x0 - 2, x1, leaf_edge + 544) + 2;
                    const float *p3 = tight_leaf_ptr(src, seg_off + 3, x0 - 3, x1, leaf_edge + 816) + 3;
                    tree_brady_l2_quad(p0, p1, p2, p3, out_buf + kc, out_buf + out_stride + kc,
                                       out_buf + 2 * (size_t)out_stride + kc, out_buf + 3 * (size_t)out_stride + kc,
                                       clen, use_avx2);
                }
            }
            handled = 1;
        } else if (d0 == 0 && d1 == 1) {
            int need_cp = tight_leaf_needs_copy(src, seg_off, xl, xh) |
                          tight_leaf_needs_copy(src, seg_off + 1, xl, xh) |
                          tight_leaf_needs_copy(src, seg_off + 2, xl - 1, xh) |
                          tight_leaf_needs_copy(src, seg_off + 3, xl - 1, xh);
            if (!need_cp) {
                const float *p0 = tight_leaf_ptr(src, seg_off,     xl,     xh, NULL);
                const float *p1 = tight_leaf_ptr(src, seg_off + 1, xl,     xh, NULL);
                const float *p2 = tight_leaf_ptr(src, seg_off + 2, xl - 1, xh, NULL) + 1;
                const float *p3 = tight_leaf_ptr(src, seg_off + 3, xl - 1, xh, NULL) + 1;
                tree_brady_l2_pair(p0, p1, p2, p3, out_buf, out_buf + out_stride, len, use_avx2);
            } else {
                float leaf_edge[4 * 272] __attribute__((aligned(64)));
                for (int32_t kc = 0; kc < len; kc += 256) {
                    int32_t clen = (len - kc < 256) ? (len - kc) : 256;
                    int32_t x0 = xl + kc, x1 = x0 + clen;
                    const float *p0 = tight_leaf_ptr(src, seg_off,     x0,     x1, leaf_edge);
                    const float *p1 = tight_leaf_ptr(src, seg_off + 1, x0,     x1, leaf_edge + 272);
                    const float *p2 = tight_leaf_ptr(src, seg_off + 2, x0 - 1, x1, leaf_edge + 544) + 1;
                    const float *p3 = tight_leaf_ptr(src, seg_off + 3, x0 - 1, x1, leaf_edge + 816) + 1;
                    tree_brady_l2_pair(p0, p1, p2, p3, out_buf + kc, out_buf + out_stride + kc, clen, use_avx2);
                }
            }
            handled = 1;
        } else if (d0 == 2 && d1 == 3) {
            int need_cp = tight_leaf_needs_copy(src, seg_off, xl, xh) |
                          tight_leaf_needs_copy(src, seg_off + 1, xl - 1, xh - 1) |
                          tight_leaf_needs_copy(src, seg_off + 2, xl - 2, xh - 1) |
                          tight_leaf_needs_copy(src, seg_off + 3, xl - 3, xh - 2);
            if (!need_cp) {
                const float *p0 = tight_leaf_ptr(src, seg_off,     xl,     xh,     NULL);
                const float *p1 = tight_leaf_ptr(src, seg_off + 1, xl - 1, xh - 1, NULL);
                const float *p2 = tight_leaf_ptr(src, seg_off + 2, xl - 2, xh - 1, NULL) + 1;
                const float *p3 = tight_leaf_ptr(src, seg_off + 3, xl - 3, xh - 2, NULL) + 1;
                tree_brady_l2_pair(p0, p1, p2, p3, out_buf, out_buf + out_stride, len, use_avx2);
            } else {
                float leaf_edge[4 * 272] __attribute__((aligned(64)));
                for (int32_t kc = 0; kc < len; kc += 256) {
                    int32_t clen = (len - kc < 256) ? (len - kc) : 256;
                    int32_t x0 = xl + kc, x1 = x0 + clen;
                    const float *p0 = tight_leaf_ptr(src, seg_off,     x0,     x1,     leaf_edge);
                    const float *p1 = tight_leaf_ptr(src, seg_off + 1, x0 - 1, x1 - 1, leaf_edge + 272);
                    const float *p2 = tight_leaf_ptr(src, seg_off + 2, x0 - 2, x1 - 1, leaf_edge + 544) + 1;
                    const float *p3 = tight_leaf_ptr(src, seg_off + 3, x0 - 3, x1 - 2, leaf_edge + 816) + 1;
                    tree_brady_l2_pair(p0, p1, p2, p3, out_buf + kc, out_buf + out_stride + kc, clen, use_avx2);
                }
            }
            handled = 1;
        } else if (d0 == d1) {
            int32_t s1 = d0 >> 1, s2 = (d0 + 1) >> 1, s3 = d0;
            int need_cp = tight_leaf_needs_copy(src, seg_off, xl, xh) |
                          tight_leaf_needs_copy(src, seg_off + 1, xl - s1, xh - s1) |
                          tight_leaf_needs_copy(src, seg_off + 2, xl - s2, xh - s2) |
                          tight_leaf_needs_copy(src, seg_off + 3, xl - s3, xh - s3);
            if (!need_cp) {
                const float *p0 = tight_leaf_ptr(src, seg_off,     xl,      xh,      NULL);
                const float *p1 = tight_leaf_ptr(src, seg_off + 1, xl - s1, xh - s1, NULL);
                const float *p2 = tight_leaf_ptr(src, seg_off + 2, xl - s2, xh - s2, NULL);
                const float *p3 = tight_leaf_ptr(src, seg_off + 3, xl - s3, xh - s3, NULL);
                tree_brady_l2_single(p0, p1, p2, p3, out_buf, len, use_avx2);
            } else {
                float leaf_edge[4 * 272] __attribute__((aligned(64)));
                for (int32_t kc = 0; kc < len; kc += 256) {
                    int32_t clen = (len - kc < 256) ? (len - kc) : 256;
                    int32_t x0 = xl + kc, x1 = x0 + clen;
                    const float *p0 = tight_leaf_ptr(src, seg_off,     x0,      x1,      leaf_edge);
                    const float *p1 = tight_leaf_ptr(src, seg_off + 1, x0 - s1, x1 - s1, leaf_edge + 272);
                    const float *p2 = tight_leaf_ptr(src, seg_off + 2, x0 - s2, x1 - s2, leaf_edge + 544);
                    const float *p3 = tight_leaf_ptr(src, seg_off + 3, x0 - s3, x1 - s3, leaf_edge + 816);
                    tree_brady_l2_single(p0, p1, p2, p3, out_buf + kc, clen, use_avx2);
                }
            }
            handled = 1;
        }
        if (handled) {
            if (nodes_count) {
                int32_t nd1 = dh[1] - dl[1] + 1;
                int32_t nd2 = d1 - d0 + 1;
                *nodes_count += (2u * (uint64_t)nd1 + (uint64_t)nd2) * (uint64_t)len;
            }
            return;
        }
    }

    if (L_cur == 3 && G_inc == 1 && len > 256) {
        if (dl[3] == 0 && dh[3] == 7) {
            /* L1D-resident k-tiled L=3 base case (8 leaves -> 8 rows, tmpL+tmpR in L1D, 17-line stride avoids 1KB alias). */
            float tmpL[4 * 272] __attribute__((aligned(64)));
            float tmpR[4 * 272] __attribute__((aligned(64)));
            int need_cp = tight_leaf_needs_copy(src, seg_off,     xl,     xh) |
                          tight_leaf_needs_copy(src, seg_off + 1, xl - 1, xh) |
                          tight_leaf_needs_copy(src, seg_off + 2, xl - 2, xh) |
                          tight_leaf_needs_copy(src, seg_off + 3, xl - 3, xh) |
                          tight_leaf_needs_copy(src, seg_off + 4, xl - 4, xh) |
                          tight_leaf_needs_copy(src, seg_off + 5, xl - 5, xh) |
                          tight_leaf_needs_copy(src, seg_off + 6, xl - 6, xh) |
                          tight_leaf_needs_copy(src, seg_off + 7, xl - 7, xh);
            if (!need_cp) {
                const float *b0 = tight_leaf_ptr(src, seg_off,     xl,     xh, NULL);
                const float *b1 = tight_leaf_ptr(src, seg_off + 1, xl - 1, xh, NULL) + 1;
                const float *b2 = tight_leaf_ptr(src, seg_off + 2, xl - 2, xh, NULL) + 2;
                const float *b3 = tight_leaf_ptr(src, seg_off + 3, xl - 3, xh, NULL) + 3;
                const float *b4 = tight_leaf_ptr(src, seg_off + 4, xl - 4, xh, NULL);
                const float *b5 = tight_leaf_ptr(src, seg_off + 5, xl - 5, xh, NULL) + 1;
                const float *b6 = tight_leaf_ptr(src, seg_off + 6, xl - 6, xh, NULL) + 2;
                const float *b7 = tight_leaf_ptr(src, seg_off + 7, xl - 7, xh, NULL) + 3;
                for (int32_t kc = 0; kc < len; kc += 256) {
                    int32_t clen = (len - kc < 256) ? (len - kc) : 256;
                    tree_brady_l2_quad(b0 + kc, b1 + kc, b2 + kc, b3 + kc,
                                       tmpL, tmpL + 272, tmpL + 544, tmpL + 816, clen, use_avx2);
                    tree_brady_l2_quad(b4 + kc, b5 + kc, b6 + kc, b7 + kc,
                                       tmpR, tmpR + 272, tmpR + 544, tmpR + 816, clen + 4, use_avx2);
                    for (int32_t q = 0; q < 4; q++) {
                        const float *pA = tmpL + (size_t)q * 272u;
                        const float *pB = tmpR + (size_t)q * 272u + 4;
                        tree_vec_add_pair(pA, pB - q, pB - (q + 1),
                                          out_buf + (size_t)(2 * q) * (size_t)out_stride + kc,
                                          out_buf + (size_t)(2 * q + 1) * (size_t)out_stride + kc, clen, use_avx2);
                    }
                }
            } else {
                float leaf_edge[8 * 272] __attribute__((aligned(64)));
                for (int32_t kc = 0; kc < len; kc += 256) {
                    int32_t clen = (len - kc < 256) ? (len - kc) : 256;
                    int32_t xL = xl + kc, xL1 = xL + clen;
                    int32_t xR = xL - 4, xR1 = xL1;
                    const float *p0 = tight_leaf_ptr(src, seg_off,     xL,     xL1, leaf_edge);
                    const float *p1 = tight_leaf_ptr(src, seg_off + 1, xL - 1, xL1, leaf_edge + 272) + 1;
                    const float *p2 = tight_leaf_ptr(src, seg_off + 2, xL - 2, xL1, leaf_edge + 544) + 2;
                    const float *p3 = tight_leaf_ptr(src, seg_off + 3, xL - 3, xL1, leaf_edge + 816) + 3;
                    tree_brady_l2_quad(p0, p1, p2, p3, tmpL, tmpL + 272, tmpL + 544, tmpL + 816, clen, use_avx2);
                    const float *p4 = tight_leaf_ptr(src, seg_off + 4, xR,     xR1, leaf_edge + 1088);
                    const float *p5 = tight_leaf_ptr(src, seg_off + 5, xR - 1, xR1, leaf_edge + 1360) + 1;
                    const float *p6 = tight_leaf_ptr(src, seg_off + 6, xR - 2, xR1, leaf_edge + 1632) + 2;
                    const float *p7 = tight_leaf_ptr(src, seg_off + 7, xR - 3, xR1, leaf_edge + 1904) + 3;
                    tree_brady_l2_quad(p4, p5, p6, p7, tmpR, tmpR + 272, tmpR + 544, tmpR + 816, clen + 4, use_avx2);
                    for (int32_t q = 0; q < 4; q++) {
                        const float *pA = tmpL + (size_t)q * 272u;
                        const float *pB = tmpR + (size_t)q * 272u + 4;
                        tree_vec_add_pair(pA, pB - q, pB - (q + 1),
                                          out_buf + (size_t)(2 * q) * (size_t)out_stride + kc,
                                          out_buf + (size_t)(2 * q + 1) * (size_t)out_stride + kc, clen, use_avx2);
                    }
                }
            }
            if (nodes_count) *nodes_count += 24u * (uint64_t)len;
            return;
        }
        if (dl[3] == 0 && dh[3] == 3) {
            /* L1D-resident k-tiled L=3 lower half-strip (b1e14 L=11 / L=9 split_b=1 sub-strip 0). */
            float tmpL[2 * 272] __attribute__((aligned(64)));
            float tmpR[2 * 272] __attribute__((aligned(64)));
            int need_cp = tight_leaf_needs_copy(src, seg_off,     xl,     xh) |
                          tight_leaf_needs_copy(src, seg_off + 1, xl,     xh) |
                          tight_leaf_needs_copy(src, seg_off + 2, xl - 1, xh) |
                          tight_leaf_needs_copy(src, seg_off + 3, xl - 1, xh) |
                          tight_leaf_needs_copy(src, seg_off + 4, xl - 2, xh) |
                          tight_leaf_needs_copy(src, seg_off + 5, xl - 2, xh) |
                          tight_leaf_needs_copy(src, seg_off + 6, xl - 3, xh) |
                          tight_leaf_needs_copy(src, seg_off + 7, xl - 3, xh);
            if (!need_cp) {
                const float *b0 = tight_leaf_ptr(src, seg_off,     xl,     xh, NULL);
                const float *b1 = tight_leaf_ptr(src, seg_off + 1, xl,     xh, NULL);
                const float *b2 = tight_leaf_ptr(src, seg_off + 2, xl - 1, xh, NULL) + 1;
                const float *b3 = tight_leaf_ptr(src, seg_off + 3, xl - 1, xh, NULL) + 1;
                const float *b4 = tight_leaf_ptr(src, seg_off + 4, xl - 2, xh, NULL);
                const float *b5 = tight_leaf_ptr(src, seg_off + 5, xl - 2, xh, NULL);
                const float *b6 = tight_leaf_ptr(src, seg_off + 6, xl - 3, xh, NULL) + 1;
                const float *b7 = tight_leaf_ptr(src, seg_off + 7, xl - 3, xh, NULL) + 1;
                for (int32_t kc = 0; kc < len; kc += 256) {
                    int32_t clen = (len - kc < 256) ? (len - kc) : 256;
                    tree_brady_l2_pair(b0 + kc, b1 + kc, b2 + kc, b3 + kc, tmpL, tmpL + 272, clen, use_avx2);
                    tree_brady_l2_pair(b4 + kc, b5 + kc, b6 + kc, b7 + kc, tmpR, tmpR + 272, clen + 2, use_avx2);
                    tree_vec_add_pair(tmpL, tmpR + 2, tmpR + 1, out_buf + kc, out_buf + out_stride + kc, clen, use_avx2);
                    tree_vec_add_pair(tmpL + 272, tmpR + 273, tmpR + 272, out_buf + 2 * (size_t)out_stride + kc,
                                      out_buf + 3 * (size_t)out_stride + kc, clen, use_avx2);
                }
            } else {
                float leaf_edge[8 * 272] __attribute__((aligned(64)));
                for (int32_t kc = 0; kc < len; kc += 256) {
                    int32_t clen = (len - kc < 256) ? (len - kc) : 256;
                    int32_t xL = xl + kc, xL1 = xL + clen;
                    int32_t xR = xL - 2, xR1 = xL1;
                    const float *p0 = tight_leaf_ptr(src, seg_off,     xL,     xL1, leaf_edge);
                    const float *p1 = tight_leaf_ptr(src, seg_off + 1, xL,     xL1, leaf_edge + 272);
                    const float *p2 = tight_leaf_ptr(src, seg_off + 2, xL - 1, xL1, leaf_edge + 544) + 1;
                    const float *p3 = tight_leaf_ptr(src, seg_off + 3, xL - 1, xL1, leaf_edge + 816) + 1;
                    tree_brady_l2_pair(p0, p1, p2, p3, tmpL, tmpL + 272, clen, use_avx2);
                    const float *p4 = tight_leaf_ptr(src, seg_off + 4, xR,     xR1, leaf_edge + 1088);
                    const float *p5 = tight_leaf_ptr(src, seg_off + 5, xR,     xR1, leaf_edge + 1360);
                    const float *p6 = tight_leaf_ptr(src, seg_off + 6, xR - 1, xR1, leaf_edge + 1632) + 1;
                    const float *p7 = tight_leaf_ptr(src, seg_off + 7, xR - 1, xR1, leaf_edge + 1904) + 1;
                    tree_brady_l2_pair(p4, p5, p6, p7, tmpR, tmpR + 272, clen + 2, use_avx2);
                    tree_vec_add_pair(tmpL, tmpR + 2, tmpR + 1, out_buf + kc, out_buf + out_stride + kc, clen, use_avx2);
                    tree_vec_add_pair(tmpL + 272, tmpR + 273, tmpR + 272, out_buf + 2 * (size_t)out_stride + kc,
                                      out_buf + 3 * (size_t)out_stride + kc, clen, use_avx2);
                }
            }
            if (nodes_count) *nodes_count += 12u * (uint64_t)len;
            return;
        }
        if (dl[3] == 4 && dh[3] == 7) {
            /* L1D-resident k-tiled L=3 upper half-strip (b1e14 L=11 / L=9 split_b=1 sub-strip 1). */
            float tmpL[2 * 272] __attribute__((aligned(64)));
            float tmpR[2 * 272] __attribute__((aligned(64)));
            int need_cp = tight_leaf_needs_copy(src, seg_off,     xl,     xh) |
                          tight_leaf_needs_copy(src, seg_off + 1, xl - 1, xh - 1) |
                          tight_leaf_needs_copy(src, seg_off + 2, xl - 2, xh - 1) |
                          tight_leaf_needs_copy(src, seg_off + 3, xl - 3, xh - 2) |
                          tight_leaf_needs_copy(src, seg_off + 4, xl - 4, xh - 2) |
                          tight_leaf_needs_copy(src, seg_off + 5, xl - 5, xh - 3) |
                          tight_leaf_needs_copy(src, seg_off + 6, xl - 6, xh - 3) |
                          tight_leaf_needs_copy(src, seg_off + 7, xl - 7, xh - 4);
            if (!need_cp) {
                const float *b0 = tight_leaf_ptr(src, seg_off,     xl,     xh,     NULL);
                const float *b1 = tight_leaf_ptr(src, seg_off + 1, xl - 1, xh - 1, NULL);
                const float *b2 = tight_leaf_ptr(src, seg_off + 2, xl - 2, xh - 1, NULL) + 1;
                const float *b3 = tight_leaf_ptr(src, seg_off + 3, xl - 3, xh - 2, NULL) + 1;
                const float *b4 = tight_leaf_ptr(src, seg_off + 4, xl - 4, xh - 2, NULL);
                const float *b5 = tight_leaf_ptr(src, seg_off + 5, xl - 5, xh - 3, NULL);
                const float *b6 = tight_leaf_ptr(src, seg_off + 6, xl - 6, xh - 3, NULL) + 1;
                const float *b7 = tight_leaf_ptr(src, seg_off + 7, xl - 7, xh - 4, NULL) + 1;
                for (int32_t kc = 0; kc < len; kc += 256) {
                    int32_t clen = (len - kc < 256) ? (len - kc) : 256;
                    tree_brady_l2_pair(b0 + kc, b1 + kc, b2 + kc, b3 + kc, tmpL, tmpL + 272, clen, use_avx2);
                    tree_brady_l2_pair(b4 + kc, b5 + kc, b6 + kc, b7 + kc, tmpR, tmpR + 272, clen + 2, use_avx2);
                    tree_vec_add_pair(tmpL, tmpR + 2, tmpR + 1, out_buf + kc, out_buf + out_stride + kc, clen, use_avx2);
                    tree_vec_add_pair(tmpL + 272, tmpR + 273, tmpR + 272, out_buf + 2 * (size_t)out_stride + kc,
                                      out_buf + 3 * (size_t)out_stride + kc, clen, use_avx2);
                }
            } else {
                float leaf_edge[8 * 272] __attribute__((aligned(64)));
                for (int32_t kc = 0; kc < len; kc += 256) {
                    int32_t clen = (len - kc < 256) ? (len - kc) : 256;
                    int32_t xL = xl + kc, xL1 = xL + clen;
                    int32_t xR = xL - 4, xR1 = xL1 - 2;
                    const float *p0 = tight_leaf_ptr(src, seg_off,     xL,     xL1,     leaf_edge);
                    const float *p1 = tight_leaf_ptr(src, seg_off + 1, xL - 1, xL1 - 1, leaf_edge + 272);
                    const float *p2 = tight_leaf_ptr(src, seg_off + 2, xL - 2, xL1 - 1, leaf_edge + 544) + 1;
                    const float *p3 = tight_leaf_ptr(src, seg_off + 3, xL - 3, xL1 - 2, leaf_edge + 816) + 1;
                    tree_brady_l2_pair(p0, p1, p2, p3, tmpL, tmpL + 272, clen, use_avx2);
                    const float *p4 = tight_leaf_ptr(src, seg_off + 4, xR,     xR1,     leaf_edge + 1088);
                    const float *p5 = tight_leaf_ptr(src, seg_off + 5, xR - 1, xR1 - 1, leaf_edge + 1360);
                    const float *p6 = tight_leaf_ptr(src, seg_off + 6, xR - 2, xR1 - 1, leaf_edge + 1632) + 1;
                    const float *p7 = tight_leaf_ptr(src, seg_off + 7, xR - 3, xR1 - 2, leaf_edge + 1904) + 1;
                    tree_brady_l2_pair(p4, p5, p6, p7, tmpR, tmpR + 272, clen + 2, use_avx2);
                    tree_vec_add_pair(tmpL, tmpR + 2, tmpR + 1, out_buf + kc, out_buf + out_stride + kc, clen, use_avx2);
                    tree_vec_add_pair(tmpL + 272, tmpR + 273, tmpR + 272, out_buf + 2 * (size_t)out_stride + kc,
                                      out_buf + 3 * (size_t)out_stride + kc, clen, use_avx2);
                }
            }
            if (nodes_count) *nodes_count += 12u * (uint64_t)len;
            return;
        }
    }

    if (L_cur >= 4) {
        /* Radix-4 depth-first Brady step: fuses levels L_cur - 1 and L_cur directly from 4 grandchildren
         * (G0..G3 at level L_cur - 2), cutting intermediate memory writes/reads in half (bit-identical!). */
        int32_t L_ch = L_cur - 1;
        int32_t L_gg = L_cur - 2;
        int32_t M_gg = 1 << L_gg;
        int32_t q0_g = dl[L_gg], q1_g = dh[L_gg];
        int32_t nd_g = q1_g - q0_g + 1;
        int32_t dl_l = dl[L_cur], dh_l = dh[L_cur];
        int32_t min_s1 = (dl[L_ch] + 1) >> 1, max_s1 = (dh[L_ch] + 1) >> 1;
        int32_t min_s2 = (dl_l + 1) >> 1, max_s2 = (dh_l + 1) >> 1;
        int32_t min_s3 = min_s2 + min_s1, max_s3 = max_s2 + max_s1;

        if (xl >= max_s3) {
            int32_t x1_lo = xl - max_s1, x1_hi = xh - min_s1;
            int32_t x2_lo = xl - max_s2, x2_hi = xh - min_s2;
            int32_t x3_lo = xl - max_s3, x3_hi = xh - min_s3;
            int32_t str0 = tree_pad_stride(len);
            int32_t str1 = tree_pad_stride(x1_hi - x1_lo);
            int32_t str2 = tree_pad_stride(x2_hi - x2_lo);
            int32_t str3 = tree_pad_stride(x3_hi - x3_lo);

            float *g0 = scratch;
            float *g1 = g0 + (size_t)nd_g * (size_t)str0;
            float *g2 = g1 + (size_t)nd_g * (size_t)str1;
            float *g3 = g2 + (size_t)nd_g * (size_t)str2;
            float *sub_scr = g3 + (size_t)nd_g * (size_t)str3;

            int32_t step_g = M_gg * G_inc;
            run_brady_df_tight(src, seg_off,              L_gg, G_inc, dl, dh, xl,    xh,    str0, g0, g1,      use_avx2, nodes_count);
            run_brady_df_tight(src, seg_off + step_g,     L_gg, G_inc, dl, dh, x1_lo, x1_hi, str1, g1, g2,      use_avx2, nodes_count);
            run_brady_df_tight(src, seg_off + 2 * step_g, L_gg, G_inc, dl, dh, x2_lo, x2_hi, str2, g2, g3,      use_avx2, nodes_count);
            run_brady_df_tight(src, seg_off + 3 * step_g, L_gg, G_inc, dl, dh, x3_lo, x3_hi, str3, g3, sub_scr, use_avx2, nodes_count);

            int32_t b1 = xl - x1_lo, b2 = xl - x2_lo, b3 = xl - x3_lo;
            for (int32_t q = q0_g; q <= q1_g; q++) {
                int32_t qi = q - q0_g;
                int32_t r_lo = (dl_l > 4 * q) ? (dl_l - 4 * q) : 0;
                int32_t r_hi = (dh_l < 4 * q + 3) ? (dh_l - 4 * q) : 3;
                if (r_lo > r_hi) continue;
                const float *p0 = g0 + (size_t)qi * (size_t)str0;
                const float *p1 = g1 + (size_t)qi * (size_t)str1 + (b1 - q);
                const float *p2 = g2 + (size_t)qi * (size_t)str2 + (b2 - 2 * q);
                const float *p3 = g3 + (size_t)qi * (size_t)str3 + (b3 - 3 * q);
                float *ob = out_buf + (size_t)(4 * q + r_lo - dl_l) * (size_t)out_stride;
                if (r_lo == 0 && r_hi == 3) {
                    tree_brady_l2_quad(p0, p1, p2, p3, ob, ob + out_stride, ob + 2 * (size_t)out_stride,
                                       ob + 3 * (size_t)out_stride, len, use_avx2);
                } else if (r_lo == 0 && r_hi == 1) {
                    tree_brady_l2_pair(p0, p1, p2, p3, ob, ob + out_stride, len, use_avx2);
                } else if (r_lo == 2 && r_hi == 3) {
                    tree_brady_l2_pair(p0, p1 - 1, p2 - 1, p3 - 2, ob, ob + out_stride, len, use_avx2);
                } else {
                    for (int32_t r = r_lo; r <= r_hi; r++) {
                        int32_t s1 = r >> 1, s2 = (r + 1) >> 1, s3 = r;
                        tree_brady_l2_single(p0, p1 - s1, p2 - s2, p3 - s3,
                                             out_buf + (size_t)(4 * q + r - dl_l) * (size_t)out_stride, len, use_avx2);
                    }
                }
            }
            if (nodes_count) {
                int32_t nd1 = dh[L_ch] - dl[L_ch] + 1;
                int32_t nd2 = dh_l - dl_l + 1;
                *nodes_count += (2u * (uint64_t)nd1 + (uint64_t)nd2) * (uint64_t)len;
            }
            return;
        }
    }

    int32_t L_ch = L_cur - 1;
    int32_t M_ch = 1 << L_ch;
    int32_t d0_p = dl[L_ch], nd_p = dh[L_ch] - d0_p + 1;
    int32_t dl_l = dl[L_cur], dh_l = dh[L_cur];
    int32_t min_sh = (dl_l + 1) >> 1;
    int32_t max_sh = (dh_l + 1) >> 1;

    int32_t strL = tree_pad_stride(len);
    int32_t xR_lo = xl - max_sh;
    if (xR_lo < 0) xR_lo = 0;
    int32_t xR_hi = xh - min_sh;
    int32_t lenR = xR_hi - xR_lo;
    int32_t strR = tree_pad_stride(lenR);

    float *childL = scratch;
    float *childR = scratch + (size_t)nd_p * (size_t)strL;
    float *sub_scr = childR + (size_t)nd_p * (size_t)strR;

    run_brady_df_tight(src, seg_off, L_ch, G_inc, dl, dh, xl, xh, strL, childL, childR, use_avx2, nodes_count);
    run_brady_df_tight(src, seg_off + M_ch * G_inc, L_ch, G_inc, dl, dh, xR_lo, xR_hi, strR, childR, sub_scr,
                       use_avx2, nodes_count);

    int32_t r_base = xl - xR_lo;
    int32_t d = dl_l;
    if ((d & 1) && d <= dh_l) {
        int32_t q = (d >> 1) - d0_p;
        int32_t sh = (d + 1) >> 1;
        tree_vec_add(childL + (size_t)q * (size_t)strL, childR + (size_t)q * (size_t)strR + (r_base - sh),
                     out_buf + (size_t)(d - dl_l) * (size_t)out_stride, len, use_avx2);
        d++;
    }
    for (; d + 1 <= dh_l; d += 2) {
        int32_t q = (d >> 1) - d0_p;
        int32_t sh0 = d >> 1;
        int32_t sh1 = sh0 + 1;
        const float *pA = childL + (size_t)q * (size_t)strL;
        const float *pB = childR + (size_t)q * (size_t)strR + r_base;
        tree_vec_add_pair(pA, pB - sh0, pB - sh1, out_buf + (size_t)(d - dl_l) * (size_t)out_stride,
                          out_buf + (size_t)(d + 1 - dl_l) * (size_t)out_stride, len, use_avx2);
    }
    if (d <= dh_l) {
        int32_t q = (d >> 1) - d0_p;
        int32_t sh = (d + 1) >> 1;
        tree_vec_add(childL + (size_t)q * (size_t)strL, childR + (size_t)q * (size_t)strR + (r_base - sh),
                     out_buf + (size_t)(d - dl_l) * (size_t)out_stride, len, use_avx2);
    }
    if (nodes_count) *nodes_count += (uint64_t)(dh_l - dl_l + 1) * (uint64_t)len;
}

typedef struct {
    int32_t q_strip;
    int32_t d_lo;
    int32_t d_hi;
    int32_t c1_base;
} vn_tree_strip;

typedef struct {
    int32_t c2_start;
    int32_t c2_mid;
    int32_t n_sub;
    int32_t m_ints[7]; /* up to R_cs = 2*3 + 1 = 7 */
} vn_tree_layer;

#define VN_TREE_MAX_SGRP 4

typedef struct {
    int32_t c3;
    int32_t layer_idx;
    int32_t strip_lo;
    int32_t strip_hi;
    int32_t kt_lo;   /* frequency tile start index relative to k_min */
    int32_t kt_hi;   /* frequency tile end index (exclusive); < 0 means all tiles */
    int32_t sub_idx; /* power-of-2 sub-strip index; < 0 means all sub-strips */
} vn_tree_task;

typedef struct {
    int32_t M_tree, M_half, M_seg, G_inc, TF, halo_L, halo_R, stride;
    int32_t qh_lo, qh_hi, n_qh;
    float *df_scr;    /* depth-first recursion scratch (sized to split_b) */
    float *tmpR0;     /* stride floats for fused right-half top level */
    float *tmpR1;     /* stride floats for fused right-half top level */
    float *zero_row;  /* stride zeroed floats shared by all inactive/OOB segments */
    float **SL;
    float **SR;
    float *edge_buf;  /* [M_seg][stride] for out-of-bounds safe tile copies */
    const float **tile_ptrs;
    const float **seg_rows;
    int64_t *seg_offs;
    int32_t *col_lo;  /* hoisted vn_comb_column bounds [R_cs * M_tree] */
    int32_t *col_hi;
} vn_tree_ws;

static size_t tree_ws_estimate_bytes(int32_t L_tree, int32_t G_inc, int32_t TF, int32_t max_mint,
                                     int32_t max_fdd_sh, int32_t max_mid_shift, int32_t split_b, int use_col,
                                     int32_t strip_grp) {
    int32_t M_tree = 1 << L_tree;
    int32_t M_half = (L_tree >= 1) ? (M_tree >> 1) : 1;
    int32_t M_seg = M_tree * G_inc;
    int32_t max_m_pad = max_mint + max_fdd_sh;
    int32_t max_rsh = M_half + max_m_pad;
    int32_t halo_L = (int32_t)VN_ROUND_UP(M_half + max_rsh + max_mid_shift + 16, 8);
    int32_t halo_R = (int32_t)VN_ROUND_UP(max_m_pad + max_mid_shift + 16, 8);
    int32_t stride = (int32_t)VN_ROUND_UP(halo_L + TF + halo_R, 16) + 16;

    int32_t qh_lo = 0, qh_hi = 0;
    if (max_mint > 0 && M_half >= 2) {
        int32_t mod_h = M_half - 1, q_tmp, r_tmp;
        vn_floor_divmod(-2 * max_mint, mod_h, &q_tmp, &r_tmp);
        qh_lo = q_tmp;
        vn_floor_divmod((M_half - 1) + 2 * max_mint, mod_h, &q_tmp, &r_tmp);
        qh_hi = q_tmp;
    }
    int32_t n_qh = qh_hi - qh_lo + 1;
    size_t half_rows = (size_t)(M_half > 1 ? M_half : 1);
    size_t df_rows = 2u * half_rows;
    size_t sl0_rows = half_rows;
    size_t sl0_stride = (size_t)stride;
    if (max_mint == 0 && L_tree >= 6) {
        size_t sub_q = (split_b > 0) ? (size_t)((M_half >> split_b) > 0 ? (M_half >> split_b) : 1) : half_rows;
        df_rows = 3u * sub_q + 32u;
        sl0_rows = 4u;
        size_t sl_s = (size_t)VN_ROUND_UP(TF + 2 * max_mid_shift + 16, 16) + 16u;
        if (sl_s < sl0_stride) sl0_stride = sl_s;
    } else if (max_mint == 0 && split_b > 0) {
        size_t sub_q = (size_t)((M_half >> split_b) > 0 ? (M_half >> split_b) : 1);
        size_t compact_df = 2u * sub_q + 4u * (size_t)split_b + 16u;
        if (compact_df < df_rows) df_rows = compact_df;
        sl0_rows = sub_q;
        size_t sl_s = (size_t)VN_ROUND_UP(TF + 2 * max_mid_shift + 16, 16) + 16u;
        if (sl_s < sl0_stride) sl0_stride = sl_s;
    }
    size_t edge_rows =
        (L_tree >= 6) ? (size_t)((2 * G_inc > 8) ? (2 * G_inc) : 8)
                      : ((L_tree >= 2) ? (size_t)(M_half * G_inc) : (size_t)M_seg);
    size_t tot = (df_rows + 3u + edge_rows) * (size_t)stride * sizeof(float);
    tot += (size_t)M_seg * (sizeof(float *) + (size_t)strip_grp * (sizeof(float *) + sizeof(int64_t))) +
           2u * (size_t)n_qh * sizeof(float *);
    if (use_col) tot += 2u * (size_t)(2 * max_mint + 1) * (size_t)M_tree * sizeof(int32_t);
    for (int32_t qi = 0; qi < n_qh; qi++) {
        int32_t qH = qh_lo + qi;
        size_t nrows = (max_mint == 0) ? sl0_rows : half_rows;
        size_t rstr = (max_mint == 0) ? sl0_stride : (size_t)stride;
        if (qH != 0) {
            size_t bnd = (size_t)(2 * max_mint + 2);
            if (bnd < nrows) nrows = bnd;
        }
        tot += nrows * rstr * sizeof(float) * (max_mint > 0 ? 2u : 1u);
    }
    return tot + 4096u;
}

static vn_status tree_ws_init(vn_tree_ws *ws, vn_arena *arena, int32_t L_tree, int32_t G_inc, int32_t TF,
                              int32_t max_mint, int32_t max_fdd_sh, int32_t max_mid_shift, int32_t split_b,
                              int use_col, int32_t strip_grp) {
    memset(ws, 0, sizeof *ws);
    int32_t M_tree = 1 << L_tree;
    int32_t M_half = (L_tree >= 1) ? (M_tree >> 1) : 1;
    int32_t M_seg = M_tree * G_inc;
    int32_t max_m_pad = max_mint + max_fdd_sh;
    int32_t max_rsh = M_half + max_m_pad;
    int32_t halo_L = (int32_t)VN_ROUND_UP(M_half + max_rsh + max_mid_shift + 16, 8);
    int32_t halo_R = (int32_t)VN_ROUND_UP(max_m_pad + max_mid_shift + 16, 8);
    int32_t stride = (int32_t)VN_ROUND_UP(halo_L + TF + halo_R, 16) + 16;

    ws->M_tree = M_tree;
    ws->M_half = M_half;
    ws->M_seg = M_seg;
    ws->G_inc = G_inc;
    ws->TF = TF;
    ws->halo_L = halo_L;
    ws->halo_R = halo_R;
    ws->stride = stride;

    /* Determine dynamic qH range for CS-FDMT: q0 in [0, M_half-1], 2*m in [-2*max_mint, +2*max_mint]. */
    int32_t qh_lo = 0, qh_hi = 0;
    if (max_mint > 0 && M_half >= 2) {
        int32_t mod_h = M_half - 1;
        int32_t q_tmp, r_tmp;
        vn_floor_divmod(-2 * max_mint, mod_h, &q_tmp, &r_tmp);
        qh_lo = q_tmp;
        vn_floor_divmod((M_half - 1) + 2 * max_mint, mod_h, &q_tmp, &r_tmp);
        qh_hi = q_tmp;
    }
    ws->qh_lo = qh_lo;
    ws->qh_hi = qh_hi;
    ws->n_qh = qh_hi - qh_lo + 1;
    if (ws->n_qh > 32) return VN_EINVAL;

    size_t half_rows = (size_t)(M_half > 1 ? M_half : 1);
    size_t df_rows = 2u * half_rows;
    size_t sl0_rows = half_rows;
    size_t sl0_stride = (size_t)stride;
    if (max_mint == 0 && L_tree >= 6) {
        size_t sub_q = (split_b > 0) ? (size_t)((M_half >> split_b) > 0 ? (M_half >> split_b) : 1) : half_rows;
        df_rows = 3u * sub_q + 32u;
        sl0_rows = 4u;
        size_t sl_s = (size_t)VN_ROUND_UP(TF + 2 * max_mid_shift + 16, 16) + 16u;
        if (sl_s < sl0_stride) sl0_stride = sl_s;
    } else if (max_mint == 0 && split_b > 0) {
        size_t sub_q = (size_t)((M_half >> split_b) > 0 ? (M_half >> split_b) : 1);
        size_t compact_df = 2u * sub_q + 4u * (size_t)split_b + 16u;
        if (compact_df < df_rows) df_rows = compact_df;
        sl0_rows = sub_q;
        size_t sl_s = (size_t)VN_ROUND_UP(TF + 2 * max_mid_shift + 16, 16) + 16u;
        if (sl_s < sl0_stride) sl0_stride = sl_s;
    }
    ws->df_scr = (float *)vn_arena_alloc(arena, df_rows * (size_t)stride * sizeof(float), VN_ALIGN);
    ws->tmpR0 = (float *)vn_arena_alloc(arena, (size_t)stride * sizeof(float), VN_ALIGN);
    ws->tmpR1 = (float *)vn_arena_alloc(arena, (size_t)stride * sizeof(float), VN_ALIGN);
    ws->zero_row = (float *)vn_arena_alloc(arena, (size_t)stride * sizeof(float), VN_ALIGN);
    ws->SL = (float **)vn_arena_alloc(arena, (size_t)ws->n_qh * sizeof(float *), VN_ALIGN);
    ws->SR = (float **)vn_arena_alloc(arena, (size_t)ws->n_qh * sizeof(float *), VN_ALIGN);
    size_t edge_rows =
        (L_tree >= 6) ? (size_t)((2 * G_inc > 8) ? (2 * G_inc) : 8)
                      : ((L_tree >= 2) ? (size_t)(M_half * G_inc) : (size_t)M_seg);
    ws->edge_buf = (float *)vn_arena_alloc(arena, edge_rows * (size_t)stride * sizeof(float), VN_ALIGN);
    ws->tile_ptrs = (const float **)vn_arena_alloc(arena, (size_t)M_seg * sizeof(float *), VN_ALIGN);
    ws->seg_rows = (const float **)vn_arena_alloc(arena, (size_t)strip_grp * (size_t)M_seg * sizeof(float *), VN_ALIGN);
    ws->seg_offs = (int64_t *)vn_arena_alloc(arena, (size_t)strip_grp * (size_t)M_seg * sizeof(int64_t), VN_ALIGN);
    if (!ws->df_scr || !ws->tmpR0 || !ws->tmpR1 || !ws->zero_row || !ws->SL || !ws->SR || !ws->edge_buf ||
        !ws->tile_ptrs || !ws->seg_rows || !ws->seg_offs) {
        return VN_ENOMEM;
    }
    memset(ws->zero_row, 0, (size_t)stride * sizeof(float));

    if (use_col) {
        size_t n_col_b = (size_t)(2 * max_mint + 1) * (size_t)M_tree;
        ws->col_lo = (int32_t *)vn_arena_alloc(arena, n_col_b * sizeof(int32_t), VN_ALIGN);
        ws->col_hi = (int32_t *)vn_arena_alloc(arena, n_col_b * sizeof(int32_t), VN_ALIGN);
        if (!ws->col_lo || !ws->col_hi) return VN_ENOMEM;
    }

    for (int32_t qi = 0; qi < ws->n_qh; qi++) {
        int32_t qH = qh_lo + qi;
        size_t nrows = (max_mint == 0) ? sl0_rows : half_rows;
        size_t rstr = (max_mint == 0) ? sl0_stride : (size_t)stride;
        if (qH != 0) {
            size_t bnd = (size_t)(2 * max_mint + 2);
            if (bnd < nrows) nrows = bnd;
        }
        size_t bytes = nrows * rstr * sizeof(float);
        ws->SL[qi] = (float *)vn_arena_alloc(arena, bytes, VN_ALIGN);
        if (!ws->SL[qi]) return VN_ENOMEM;
        if (max_mint > 0) {
            ws->SR[qi] = (float *)vn_arena_alloc(arena, bytes, VN_ALIGN);
            if (!ws->SR[qi]) return VN_ENOMEM;
        }
    }
    return VN_OK;
}

/* The executed-centre context of one INCOH_TREE call (same derivation as vn_incoh_tree_full: tree depth,
 * CS width, bank bounds, rev_seg anchor and mid_slope, fdd_sh_scale; <t^2> over the call's N central segments). */
vn_status vn_incoh_tree_fexec_init(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                                   vn_tree_fexec *out) {
    if (!spec || !sp || !bank || !out) return VN_EINVAL;
    memset(out, 0, sizeof *out);
    const int32_t N = spec->N;
    const int32_t G_inc = (spec->tree_G_inc > 0) ? spec->tree_G_inc : 1;
    int32_t L_tree = spec->tree_L;
    if (L_tree < 0 || L_tree > 15) return VN_EINVAL;
    if (L_tree == 0) {
        int32_t leaves = (N + G_inc - 1) / G_inc;
        while ((1 << L_tree) < leaves && L_tree < 15) L_tree++;
    }
    const int32_t M_tree = 1 << L_tree;
    int32_t M_s = 0;
    if (spec->variant == VN_VAR_CS_FDMT) M_s = spec->tree_Ms;
    else if (spec->variant != VN_VAR_FDMT && spec->variant != VN_VAR_MC_FDMT)
        M_s = (L_tree >= 2 && spec->tree_Ms > 0 && spec->tree_Ms <= 3) ? spec->tree_Ms : 0;
    if (M_s < 0 || M_s > 3) return VN_EINVAL;
    vn_bank_bounds bb;
    if (!vn_bank_bounds_init(bank, &bb)) return VN_OK;   /* empty bank: no survivors */
    const int32_t s_start = (sp->n_seg - N) / 2;
    const double df = 1.0 / ((double)sp->P * sp->T_seg);
    const double inv_df = 1.0 / df;
    const int rev_seg = (bank->gen[1][1] > 0.0) ? 1 : 0;
    double t_leaf0 = 0.0;
    {
        int32_t c_cnt = 0;
        for (int32_t g = 0; g < G_inc && g < N; g++) {
            t_leaf0 += sp->t_mid[s_start + g];
            c_cnt++;
        }
        if (c_cnt > 0) t_leaf0 /= (double)c_cnt;
    }
    double t_anchor = t_leaf0;
    if (rev_seg && M_tree > 1) {
        if (N == M_tree * G_inc) {
            double t_last = 0.0;
            int32_t c_cnt = 0;
            for (int32_t g = 0; g < G_inc; g++) {
                t_last += sp->t_mid[s_start + (M_tree - 1) * G_inc + g];
                c_cnt++;
            }
            if (c_cnt > 0) t_anchor = t_last / (double)c_cnt;
        } else {
            double dt_seg = (N >= 2) ? (sp->t_mid[s_start + N - 1] - sp->t_mid[s_start]) / (double)(N - 1) : sp->T_seg;
            t_anchor = t_leaf0 + (double)(M_tree - 1) * (double)G_inc * dt_seg;
        }
    }
    out->active = 1;
    out->mod_t = (M_tree > 1) ? (M_tree - 1) : 0;
    out->L_tree = L_tree;
    out->lo1 = bb.lo[1];
    out->hi1 = bb.hi[1];
    out->lo2 = bb.lo[2];
    out->hi2 = bb.hi[2];
    out->R_cs = 2 * M_s + 1;
    out->mid_slope = (bank->gen[0][1] + bank->gen[1][1] * t_anchor) * inv_df;
    out->fdd_sh_scale = (bank->gen[2][2] != 0.0) ? (2.0 / 3.0 + bank->gen[0][2] * inv_df) : 0.0;
    out->df = df;
    double t2 = 0.0;
    for (int32_t s_loc = 0; s_loc < N; s_loc++) {
        double t = sp->t_mid[s_start + s_loc];
        t2 += t * t;
    }
    out->par_m_hz = 0.5 * bank->gen[2][2] * ((N > 0) ? t2 / (double)N : 0.0) + bank->gen[0][2];
    return VN_OK;
}

vn_status vn_incoh_tree_full(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                             const vn_box *box, const vn_tile_geom *tile, const vn_select_spec *sel,
                             vn_arena *arena, vn_survivors *out, vn_counters *cnt) {
    vn_status vs = vn_comb_validate_spectra(sp, VN_EMIT_POWER, spec->N);
    if (vs != VN_OK) return vs;
    if (bank->kind == VN_BANK_A3STAR || bank->kind == VN_BANK_A2STAR) return VN_EINVAL;

    const int32_t N = spec->N;
    const int32_t G_inc = (spec->tree_G_inc > 0) ? spec->tree_G_inc : 1;
    int32_t L_tree = spec->tree_L;
    if (L_tree < 0 || L_tree > 15) return VN_EINVAL;
    if (L_tree == 0) {
        int32_t leaves = (N + G_inc - 1) / G_inc;
        while ((1 << L_tree) < leaves && L_tree < 15) L_tree++;
    }
    const int32_t M_tree = 1 << L_tree;
    const int32_t M_seg = M_tree * G_inc;
    if (M_seg < N) return VN_EINVAL;

    int32_t M_s = 0;
    if (spec->variant == VN_VAR_FDMT || spec->variant == VN_VAR_MC_FDMT) {
        M_s = 0;
    } else if (spec->variant == VN_VAR_CS_FDMT) {
        M_s = spec->tree_Ms;
        if (M_s < 0 || M_s > 3) return VN_EINVAL;
        if (M_s > 0 && L_tree < 2) return VN_EINVAL;
    } else {
        /* VN_VAR_AUTO */
        M_s = (L_tree >= 2 && spec->tree_Ms > 0 && spec->tree_Ms <= 3) ? spec->tree_Ms : 0;
    }
    const int32_t TF_req = (spec->tree_TF >= 64) ? spec->tree_TF : 512;

    /* Post-Radix-4 adaptive internal frequency tile size + slope sub-strip split for L2/L3 residency.
     * Keep L_tree <= 5 identical to TF_req (zero split) so IncohTreeTwin node-count tests match exactly. */
    int32_t TF = TF_req;
    int32_t split_b = 0;
    if (L_tree == 6) {
        if (TF > 1024) TF = 1024;
    } else if (L_tree == 7) {
        int32_t cap = (M_s == 0) ? 1536 : 1024;
        if (TF > cap) TF = cap;
    } else if (L_tree == 8) {
        if (TF > 1024) TF = 1024;
    } else if (L_tree == 9) {
        if (TF > 1024) TF = 1024;
        if (M_s == 0) split_b = 1;
    } else if (L_tree >= 10) {
        int32_t cap = (M_s == 0) ? 2048 : 1024;
        if (TF > cap) TF = cap;
        if (M_s == 0) split_b = 1;
    }

    vn_bank_bounds bb;
    if (!vn_bank_bounds_init(bank, &bb)) {
        return vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
    }

    const int32_t s_start = (sp->n_seg - N) / 2;
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t seg_stride = (size_t)sp->n_col * (size_t)sp->stride;
    const double df = 1.0 / ((double)sp->P * sp->T_seg);
    const double inv_df = 1.0 / df;
    const float thr = vn_comb_thresh(sel);
    const int use_avx2 = vn_comb_use_avx2(spec->backend);

    vn_col_lookup col_lk;
    vn_col_lookup_init(&col_lk, sp);

    /* Brady butterflies subtract p_full[b_tree] >= 0 as tree leaf index b_tree grows, producing a negative bin drift.
     * Realised Vernier banks have gen[1][1] >= 0 (positive fd step), so reverse leaf order when gen[1][1] > 0 and
     * anchor mid_slope at tree leaf 0 (physical leaf M_tree - 1). Keep forward order for legacy gen[1][1] <= 0. */
    const int rev_seg = (bank->gen[1][1] > 0.0) ? 1 : 0;
    double t_leaf0 = 0.0;
    {
        int32_t c_cnt = 0;
        for (int32_t g = 0; g < G_inc && g < N; g++) {
            t_leaf0 += sp->t_mid[s_start + g];
            c_cnt++;
        }
        if (c_cnt > 0) t_leaf0 /= (double)c_cnt;
    }
    double t_anchor = t_leaf0;
    if (rev_seg && M_tree > 1) {
        if (N == M_seg) {
            double t_last = 0.0;
            int32_t c_cnt = 0;
            for (int32_t g = 0; g < G_inc; g++) {
                t_last += sp->t_mid[s_start + (M_tree - 1) * G_inc + g];
                c_cnt++;
            }
            if (c_cnt > 0) t_anchor = t_last / (double)c_cnt;
        } else {
            double dt_seg = (N >= 2) ? (sp->t_mid[s_start + N - 1] - sp->t_mid[s_start]) / (double)(N - 1) : sp->T_seg;
            t_anchor = t_leaf0 + (double)(M_tree - 1) * (double)G_inc * dt_seg;
        }
    }
    double mid_slope = (bank->gen[0][1] + bank->gen[1][1] * t_anchor) * inv_df;

    /* Build strip partition of c1 in [bb.lo[1], bb.hi[1]). */
    size_t mark = vn_arena_mark(arena);
    int64_t n1 = bb.n[1];
    int64_t max_strips = (M_tree > 1) ? (n1 / (M_tree - 1) + 3) : n1;
    vn_tree_strip *strips = (vn_tree_strip *)vn_arena_alloc(arena, (size_t)max_strips * sizeof *strips, VN_ALIGN);
    if (!strips) return VN_ENOMEM;
    int64_t n_strips = 0;

    if (M_tree == 1) {
        for (int32_t c1 = bb.lo[1]; c1 < bb.hi[1]; c1++) {
            strips[n_strips].q_strip = 0;
            strips[n_strips].d_lo = 0;
            strips[n_strips].d_hi = 0;
            strips[n_strips].c1_base = c1;
            n_strips++;
        }
    } else {
        int32_t mod_t = M_tree - 1;
        int32_t c1 = bb.lo[1];
        while (c1 < bb.hi[1]) {
            int32_t q_s, d_lo;
            vn_floor_divmod(c1, mod_t, &q_s, &d_lo);
            int32_t c1_base = q_s * mod_t;
            int32_t c1_end = c1_base + mod_t; /* covers d = d_lo .. M_tree - 2 */
            if (c1_end > bb.hi[1]) c1_end = bb.hi[1];
            int32_t d_hi = (c1_end - 1) - c1_base;
            /* Merge single trailing endpoint c1 == c1_base + mod_t into this strip as d_hi = M_tree - 1. */
            if (c1_end == bb.hi[1] - 1 && (c1_end - c1_base) == mod_t) {
                d_hi = mod_t;
                c1_end = bb.hi[1];
            }
            strips[n_strips].q_strip = q_s;
            strips[n_strips].d_lo = d_lo;
            strips[n_strips].d_hi = d_hi;
            strips[n_strips].c1_base = c1_base;
            n_strips++;
            c1 = c1_end;
        }
    }

    /* Build coarse fdd layer partition of c2 in [bb.lo[2], bb.hi[2]). */
    int32_t R_cs = 2 * M_s + 1;
    int64_t n2 = bb.n[2];
    int64_t max_layers = (n2 + R_cs - 1) / R_cs;
    if (max_layers < 1) max_layers = 1;
    vn_tree_layer *layers = (vn_tree_layer *)vn_arena_alloc(arena, (size_t)max_layers * sizeof *layers, VN_ALIGN);
    if (!layers) {
        vn_arena_release(arena, mark);
        return VN_ENOMEM;
    }
    /* CS-FDMT V-shape (2*m*|u| - m) has zero mean on u in [-1,1], matching rect_fmean (gen[0][2] = -2/3 df);
     * for fftgrid (gen[0][2] = 0) or general banks with gen[2][2] != 0, shift by mean parabola offset (2/3 + g02/df)*m. */
    const double fdd_sh_scale = (bank->gen[2][2] != 0.0) ? (2.0 / 3.0 + bank->gen[0][2] * inv_df) : 0.0;
    int64_t n_layers = 0;
    int32_t max_mint = 0;
    int32_t max_fdd_sh = 0;
    for (int32_t c2 = bb.lo[2]; c2 < bb.hi[2]; ) {
        int32_t rem = bb.hi[2] - c2;
        int32_t nsub = (rem < R_cs) ? rem : R_cs;
        int32_t mid = c2 + nsub / 2;
        layers[n_layers].c2_start = c2;
        layers[n_layers].c2_mid = mid;
        layers[n_layers].n_sub = nsub;
        for (int32_t im = 0; im < nsub; im++) {
            int32_t m = (c2 + im) - mid;
            layers[n_layers].m_ints[im] = m;
            if (abs(m) > max_mint) max_mint = abs(m);
            int32_t fsh = (int32_t)floor((double)m * fdd_sh_scale + 0.5);
            if (abs(fsh) > max_fdd_sh) max_fdd_sh = abs(fsh);
        }
        n_layers++;
        c2 += nsub;
    }

    /* Survivor frequency = executed track centre (vn_tree_fexec_shift; one context derivation for CPU,
     * GPU and tests) */
    vn_tree_fexec fexec;
    if (vn_incoh_tree_fexec_init(spec, sp, bank, &fexec) != VN_OK) memset(&fexec, 0, sizeof fexec);

    /* Compute maximum midpoint shift across strips for halo sizing. */
    int32_t max_mid_shift = 0;
    for (int64_t st = 0; st < n_strips; st++) {
        int32_t s_lo = (int32_t)floor((double)strips[st].d_lo * mid_slope + 0.5);
        int32_t s_hi = (int32_t)floor((double)strips[st].d_hi * mid_slope + 0.5);
        if (abs(s_lo) > max_mid_shift) max_mid_shift = abs(s_lo);
        if (abs(s_hi) > max_mid_shift) max_mid_shift = abs(s_hi);
    }

    const int32_t Nf = (int32_t)bb.n[0];
    const int use_col = (box != NULL && tile != NULL);

    int max_threads = 1;
#ifdef _OPENMP
    max_threads = omp_get_max_threads();
    if (max_threads < 1) max_threads = 1;
#endif

    int32_t n_kt_est = (Nf + TF - 1) / TF;
    if (n_kt_est < 1) n_kt_est = 1;

    /* k0-outer strip grouping for L_tree >= 6, M_s == 0, !use_col:
     * Processes up to VN_TREE_MAX_SGRP consecutive strips per k0 tile so S.sp stays hot in L2/L3 across strips. */
    int32_t strip_grp = 1;
    if (L_tree >= 6 && max_mint == 0 && !use_col && n_strips > 1) {
        int sub_would_split = (max_threads > 1 && L_tree >= 10 && split_b > 0 &&
                               bb.n[3] * n_layers * n_strips * (int64_t)n_kt_est < (int64_t)2 * max_threads);
        if (!sub_would_split) {
            strip_grp = (n_strips < VN_TREE_MAX_SGRP) ? (int32_t)n_strips : VN_TREE_MAX_SGRP;
            if (max_threads > 1) {
                int64_t min_tasks = (int64_t)2 * max_threads;
                while (strip_grp > 1 &&
                       bb.n[3] * n_layers * ((n_strips + strip_grp - 1) / strip_grp) * (int64_t)n_kt_est < min_tasks) {
                    strip_grp--;
                }
            }
        }
    }

    /* Arena-aware thread clamp so multi-thread workspaces never exhaust a bounded arena. */
    if (max_threads > 1 && vn_arena_limit(arena) > 0) {
        size_t ws_est =
            tree_ws_estimate_bytes(L_tree, G_inc, TF, max_mint, max_fdd_sh, max_mid_shift, split_b, use_col, strip_grp);
        size_t lim = vn_arena_limit(arena);
        size_t used = vn_arena_used(arena);
        size_t avail = (lim > used) ? ((lim - used) * 7u / 8u) : 0;
        int fit = (ws_est > 0) ? (int)(avail / ws_est) : max_threads;
        if (fit < 1) fit = 1;
        if (fit < max_threads) max_threads = fit;
    }

    /* Flatten (c3, layer, strip_group[, k_tile_block[, sub_strip]]) tasks for OpenMP parallelism.
     * When base tasks < 4*max_threads, split across frequency tile blocks (and sub-strips at L>=10)
     * so all cores stay busy even on 1-2 strip banks (b1e10, b1e14, b1e16, b1e18, t1_i10_wls). */
    int64_t n_sgroups = (n_strips + strip_grp - 1) / strip_grp;
    int64_t base_tasks = bb.n[3] * n_layers * n_sgroups;
    int32_t k_splits = 1;
    int sub_split = 0;
    if (max_threads > 1 && base_tasks < (int64_t)4 * max_threads) {
        int32_t target = 4 * max_threads;
        int64_t need = ((int64_t)target + base_tasks - 1) / base_tasks;
        k_splits = (need < n_kt_est) ? (int32_t)need : n_kt_est;
        if (k_splits < 1) k_splits = 1;
        if (strip_grp == 1 && L_tree >= 10 && max_mint == 0 && split_b > 0 &&
            base_tasks * (int64_t)k_splits < (int64_t)2 * max_threads) {
            sub_split = 1;
        }
    }

    int32_t n_sub_max = sub_split ? (1 << split_b) : 1;
    int64_t max_tasks_alloc = base_tasks * (int64_t)k_splits * (int64_t)n_sub_max;
    vn_tree_task *tasks = (vn_tree_task *)vn_arena_alloc(arena, (size_t)max_tasks_alloc * sizeof *tasks, VN_ALIGN);
    if (!tasks) {
        vn_arena_release(arena, mark);
        return VN_ENOMEM;
    }
    int64_t n_tasks = 0;
    int32_t chunk_split = (split_b > 0) ? (M_tree >> split_b) : M_tree;
    for (int32_t c3 = bb.lo[3]; c3 < bb.hi[3]; c3++) {
        for (int64_t li = 0; li < n_layers; li++) {
            for (int64_t si = 0; si < n_strips; si += strip_grp) {
                int64_t si_hi = (si + strip_grp < n_strips) ? (si + strip_grp) : n_strips;
                int32_t sd_lo = strips[si].d_lo, sd_hi = strips[si].d_hi;
                for (int32_t ks = 0; ks < k_splits; ks++) {
                    int32_t kt_lo = (k_splits == 1) ? 0 : (int32_t)((int64_t)ks * n_kt_est / k_splits);
                    int32_t kt_hi = (k_splits == 1) ? -1 : (int32_t)((int64_t)(ks + 1) * n_kt_est / k_splits);
                    if (k_splits > 1 && kt_lo >= kt_hi) continue;
                    if (!sub_split) {
                        tasks[n_tasks].c3 = c3;
                        tasks[n_tasks].layer_idx = (int32_t)li;
                        tasks[n_tasks].strip_lo = (int32_t)si;
                        tasks[n_tasks].strip_hi = (int32_t)si_hi;
                        tasks[n_tasks].kt_lo = kt_lo;
                        tasks[n_tasks].kt_hi = kt_hi;
                        tasks[n_tasks].sub_idx = -1;
                        n_tasks++;
                    } else {
                        for (int32_t sidx = sd_lo / chunk_split; sidx * chunk_split <= sd_hi; sidx++) {
                            tasks[n_tasks].c3 = c3;
                            tasks[n_tasks].layer_idx = (int32_t)li;
                            tasks[n_tasks].strip_lo = (int32_t)si;
                            tasks[n_tasks].strip_hi = (int32_t)si_hi;
                            tasks[n_tasks].kt_lo = kt_lo;
                            tasks[n_tasks].kt_hi = kt_hi;
                            tasks[n_tasks].sub_idx = sidx;
                            n_tasks++;
                        }
                    }
                }
            }
        }
    }
    if (n_tasks < max_threads) max_threads = (int)n_tasks;
    if (max_threads < 1) max_threads = 1;

    /* Allocate one cache-tiled workspace per thread serially from arena. */
    vn_tree_ws *workspaces = (vn_tree_ws *)vn_arena_alloc(arena, (size_t)max_threads * sizeof *workspaces, VN_ALIGN);
    if (!workspaces) {
        vn_arena_release(arena, mark);
        return VN_ENOMEM;
    }
    for (int t = 0; t < max_threads; t++) {
        vn_status wst = tree_ws_init(&workspaces[t], arena, L_tree, G_inc, TF, max_mint, max_fdd_sh, max_mid_shift,
                                     split_b, use_col, strip_grp);
        if (wst != VN_OK) {
            vn_arena_release(arena, mark);
            return wst;
        }
    }

    vn_tree_surv_vec *t_survs = (vn_tree_surv_vec *)calloc((size_t)max_threads, sizeof *t_survs);
    uint64_t *t_nodes = (uint64_t *)calloc((size_t)max_threads, sizeof(uint64_t));
    uint64_t *t_tpls = (uint64_t *)calloc((size_t)max_threads, sizeof(uint64_t));
    if (!t_survs || !t_nodes || !t_tpls) {
        free(t_survs);
        free(t_nodes);
        free(t_tpls);
        vn_arena_release(arena, mark);
        return VN_ENOMEM;
    }

    const int32_t L_half = (L_tree >= 1) ? (L_tree - 1) : 0;
    const int32_t M_half = (L_tree >= 1) ? (M_tree >> 1) : 1;
    const int32_t M_hseg = G_inc * M_half;
    int oom_flag = 0;
    int col_err_flag = 0;

    #pragma omp parallel num_threads(max_threads)
    {
        vn_prec_thread_init();
        int tid = 0;
#ifdef _OPENMP
        tid = omp_get_thread_num();
#endif
        vn_tree_ws *ws = &workspaces[tid];
        vn_tree_surv_vec *sv = &t_survs[tid];
        uint64_t local_nodes = 0;
        uint64_t local_tpls = 0;
        int local_oom = 0;
        int local_col_err = 0;

        #pragma omp for schedule(dynamic, 1)
        for (int64_t idx = 0; idx < n_tasks; idx++) {
            if (local_oom || local_col_err) continue;
            const int32_t c3 = tasks[idx].c3;
            const vn_tree_layer *lay = &layers[tasks[idx].layer_idx];
            const int32_t s_lo_idx = tasks[idx].strip_lo;
            const int32_t s_hi_idx = tasks[idx].strip_hi;
            const int32_t n_gs = s_hi_idx - s_lo_idx;
            const vn_tree_strip *stp = &strips[s_lo_idx];

            const int32_t d_lo = stp->d_lo;
            const int32_t d_hi = stp->d_hi;
            const int32_t nd_strip = d_hi - d_lo + 1;
            const int32_t c1_base = stp->c1_base;

            /* Union frequency range [k_min, k_max] and hoisted per-(im, d) column bounds. */
            int32_t k_min = 0, k_max = Nf - 1;
            if (use_col) {
                k_min = Nf;
                k_max = -1;
                for (int32_t im = 0; im < lay->n_sub && !local_col_err; im++) {
                    int32_t c2_fine = lay->c2_start + im;
                    int32_t row_off = im * nd_strip;
                    for (int32_t d = d_lo; d <= d_hi; d++) {
                        int32_t c_rest[3] = {c1_base + d, c2_fine, c3};
                        int32_t col_lo = 1, col_hi = 0, col_step = 1;
                        if (vn_comb_column(bank, box, tile, c_rest, &col_lo, &col_hi, &col_step) != VN_OK ||
                            col_step != 1) {
                            local_col_err = 1;
                            break;
                        }
                        ws->col_lo[row_off + (d - d_lo)] = col_lo;
                        ws->col_hi[row_off + (d - d_lo)] = col_hi;
                        if (col_lo <= col_hi) {
                            int32_t kl = col_lo - bb.lo[0];
                            int32_t kh = col_hi - bb.lo[0];
                            if (kl < 0) kl = 0;
                            if (kh >= Nf) kh = Nf - 1;
                            if (kl <= kh) {
                                if (kl < k_min) k_min = kl;
                                if (kh > k_max) k_max = kh;
                            }
                        }
                    }
                }
                if (local_col_err || k_min > k_max) continue;
            }

            /* Precompute segment base pointers & offsets for each strip in this group [0..n_gs-1]. */
            for (int32_t g = 0; g < n_gs; g++) {
                const vn_tree_strip *sg = &strips[s_lo_idx + g];
                int32_t g_c1_base = sg->c1_base;
                int32_t g_c1_mid = g_c1_base + (sg->d_lo + sg->d_hi) / 2;
                double lam_base[VN_NPHYS], lam_mid[VN_NPHYS];
                vn_bank_eval_lam(bank, bb.lo[0], g_c1_base, lay->c2_mid, lam_base);
                vn_bank_eval_lam(bank, bb.lo[0], g_c1_mid, lay->c2_mid, lam_mid);
                double f0_b = lam_base[0], fd_b = lam_base[1], fdd_c = lam_base[2];
                double fd_col_ref = lam_mid[1];
                const float **g_rows = ws->seg_rows + (size_t)g * (size_t)M_seg;
                int64_t *g_offs = ws->seg_offs + (size_t)g * (size_t)M_seg;
                for (int32_t s_loc = 0; s_loc < M_seg; s_loc++) {
                    int32_t dst = rev_seg ? (((M_tree - 1) - (s_loc / G_inc)) * G_inc + (s_loc % G_inc)) : s_loc;
                    if (s_loc >= N) {
                        g_rows[dst] = NULL;
                        g_offs[dst] = 0;
                        continue;
                    }
                    int32_t s = s_start + s_loc;
                    if (sp->seg_active && !sp->seg_active[s]) {
                        g_rows[dst] = NULL;
                        g_offs[dst] = 0;
                        continue;
                    }
                    double t = sp->t_mid[s];
                    int32_t ci = vn_col_lookup_find(&col_lk, fd_col_ref + fdd_c * t, fdd_c);
                    double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                    int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                    double nu = f0_b + fd_b * t + 0.5 * fdd_c * t * t;
                    int64_t off = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                    g_rows[dst] = sp->data + (size_t)s * seg_stride + (size_t)ci * (size_t)sp->stride;
                    g_offs[dst] = off;
                }
            }

            const int32_t halo_L = ws->halo_L;
            const int32_t stride = ws->stride;
            const int32_t k_t_start = k_min + tasks[idx].kt_lo * TF;
            const int32_t k_t_end =
                (tasks[idx].kt_hi < 0) ? k_max : ((k_min + tasks[idx].kt_hi * TF - 1 < k_max)
                                                      ? (k_min + tasks[idx].kt_hi * TF - 1)
                                                      : k_max);
            if (k_t_start > k_t_end) continue;

            if (L_tree == 0) {
                /* Leaf collapse only (M_tree = 1, N <= G_inc). */
                for (int32_t k0 = k_t_start; k0 <= k_t_end; k0 += TF) {
                    int32_t len = (k_t_end + 1 - k0 < TF) ? (k_t_end + 1 - k0) : TF;
                    int32_t a0 = bb.lo[0] + k0, b0 = a0 + len - 1;
                    if (use_col) {
                        if (ws->col_lo[0] > a0) a0 = ws->col_lo[0];
                        if (ws->col_hi[0] < b0) b0 = ws->col_hi[0];
                    }
                    for (int32_t s_loc = 0; s_loc < M_seg; s_loc++) {
                        int64_t base_off = ws->seg_offs[s_loc] + k0 - halo_L;
                        ws->tile_ptrs[s_loc] = prep_tile_row_range(ws->seg_rows[s_loc], row_len, base_off, halo_L,
                                                                   halo_L + len,
                                                                   ws->edge_buf + (size_t)s_loc * (size_t)stride,
                                                                   ws->zero_row);
                    }
                    const float *scan_ptr = ws->tile_ptrs[0];
                    if (G_inc > 1) {
                        tree_collapse_leaf(ws->tile_ptrs, G_inc, 0, len, ws->df_scr, use_avx2);
                        local_nodes += (uint64_t)(G_inc - 1) * (uint64_t)len;
                        scan_ptr = ws->df_scr;
                    }
                    if (a0 <= b0) {
                        int32_t off_k = a0 - (bb.lo[0] + k0);
                        int32_t scan_len = b0 - a0 + 1;
                        if (!tree_leaf_scan(scan_ptr + off_k, scan_len, thr, use_avx2, sv, a0, c1_base,
                                            lay->c2_mid, c3)) {
                            local_oom = 1;
                            break;
                        }
                        local_tpls += (uint64_t)scan_len;
                    }
                }
            } else if (lay->n_sub == 1 && lay->m_ints[0] == 0) {
                /* MC-FDMT / plain FDMT (M_s = 0). */
                const int32_t qi0 = -ws->qh_lo;

                if (L_tree == 1) {
                    /* L_half == 0, M_half == 1: leaf pair -> direct root scan. */
                    int32_t s_lo = (int32_t)floor((double)d_lo * mid_slope + 0.5);
                    int32_t s_hi = (int32_t)floor((double)d_hi * mid_slope + 0.5);
                    int32_t sh_min = (s_lo <= s_hi) ? s_lo : s_hi;
                    int32_t sh_max = (s_lo <= s_hi) ? s_hi : s_lo;
                    int32_t sh_span = sh_max - sh_min;
                    int32_t max_rsh = (d_hi + 1) >> 1;

                    for (int32_t k0 = k_t_start; k0 <= k_t_end; k0 += TF) {
                        int32_t len = (k_t_end + 1 - k0 < TF) ? (k_t_end + 1 - k0) : TF;
                        int32_t tile_l0 = halo_L + sh_min;
                        int32_t tile_len = len + sh_span;
                        int32_t req_loL = tile_l0, req_hiL = tile_l0 + tile_len;
                        int32_t req_loR = tile_l0 - max_rsh, req_hiR = tile_l0 + tile_len;
                        for (int32_t s_loc = 0; s_loc < M_hseg; s_loc++) {
                            int64_t base_off = ws->seg_offs[s_loc] + k0 - halo_L;
                            ws->tile_ptrs[s_loc] = prep_tile_row_range(
                                ws->seg_rows[s_loc], row_len, base_off, req_loL, req_hiL,
                                ws->edge_buf + (size_t)s_loc * (size_t)stride, ws->zero_row);
                        }
                        for (int32_t s_loc = M_hseg; s_loc < M_seg; s_loc++) {
                            int64_t base_off = ws->seg_offs[s_loc] + k0 - halo_L;
                            ws->tile_ptrs[s_loc] = prep_tile_row_range(
                                ws->seg_rows[s_loc], row_len, base_off, req_loR, req_hiR,
                                ws->edge_buf + (size_t)s_loc * (size_t)stride, ws->zero_row);
                        }
                        const float *pL_base = ws->tile_ptrs[0];
                        const float *pR_base = ws->tile_ptrs[M_hseg];
                        if (G_inc > 1) {
                            tree_collapse_leaf(ws->tile_ptrs, G_inc, 0, tile_len, ws->SL[qi0], use_avx2);
                            local_nodes += (uint64_t)(G_inc - 1) * (uint64_t)tile_len;
                            pL_base = ws->SL[qi0];
                            tree_collapse_leaf(ws->tile_ptrs + M_hseg, G_inc, 0, tile_len + max_rsh, ws->tmpR0,
                                               use_avx2);
                            local_nodes += (uint64_t)(G_inc - 1) * (uint64_t)(tile_len + max_rsh);
                            pR_base = ws->tmpR0;
                        }
                        for (int32_t d = d_lo; d <= d_hi; d++) {
                            int32_t a0 = bb.lo[0] + k0, b0 = a0 + len - 1;
                            if (use_col) {
                                int32_t cl = ws->col_lo[d - d_lo], ch = ws->col_hi[d - d_lo];
                                if (cl > a0) a0 = cl;
                                if (ch < b0) b0 = ch;
                                if (a0 > b0) continue;
                            }
                            int32_t off_k = a0 - (bb.lo[0] + k0);
                            int32_t scan_len = b0 - a0 + 1;
                            int32_t sh = (d + 1) >> 1;
                            int32_t msh = (int32_t)floor((double)d * mid_slope + 0.5);
                            const float *pA = pL_base + (halo_L + msh - req_loL) + off_k;
                            const float *pB = pR_base + (halo_L + msh - sh - req_loR) + off_k;
                            if (!tree_root_scan(pA, pB, scan_len, thr, use_avx2, sv, a0, c1_base + d,
                                                lay->c2_mid, c3)) {
                                local_oom = 1;
                                break;
                            }
                            local_nodes += (uint64_t)scan_len;
                            local_tpls += (uint64_t)scan_len;
                        }
                        if (local_oom) break;
                    }
                } else {
                    /* L_tree >= 2 (L_half >= 1): depth-first Brady + fused resR top level + quad/paired root scan.
                     * k0 is outer across the strip group [0..n_gs-1] so S.sp slices stay hot in L2/L3 across strips! */
                    const int32_t chunk = (split_b > 0) ? (M_tree >> split_b) : M_tree;
                    int32_t g_d_lo[VN_TREE_MAX_SGRP], g_d_hi[VN_TREE_MAX_SGRP], g_c1_base[VN_TREE_MAX_SGRP];
                    int32_t g_c_lo_first[VN_TREE_MAX_SGRP], g_c_lo_last[VN_TREE_MAX_SGRP];
                    int32_t g_st_sh_min[VN_TREE_MAX_SGRP], g_st_sh_span[VN_TREE_MAX_SGRP];
                    int32_t g_st_q_lo[VN_TREE_MAX_SGRP], g_st_q_hi[VN_TREE_MAX_SGRP], g_st_max_rsh[VN_TREE_MAX_SGRP];
                    int32_t g_active[VN_TREE_MAX_SGRP];
                    int any_active = 0;
                    for (int32_t g = 0; g < n_gs; g++) {
                        const vn_tree_strip *sg = &strips[s_lo_idx + g];
                        int32_t sd_lo = sg->d_lo, sd_hi = sg->d_hi;
                        int32_t clf = (tasks[idx].sub_idx >= 0) ? (tasks[idx].sub_idx * chunk) : ((sd_lo / chunk) * chunk);
                        int32_t cll = (tasks[idx].sub_idx >= 0) ? clf : sd_hi;
                        int32_t ed_lo = (clf > sd_lo) ? clf : sd_lo;
                        int32_t ed_hi =
                            (tasks[idx].sub_idx >= 0 && clf + chunk - 1 < sd_hi) ? (clf + chunk - 1) : sd_hi;
                        if (ed_lo > ed_hi) {
                            g_active[g] = 0;
                            continue;
                        }
                        g_active[g] = 1;
                        any_active = 1;
                        g_d_lo[g] = sd_lo;
                        g_d_hi[g] = sd_hi;
                        g_c1_base[g] = sg->c1_base;
                        g_c_lo_first[g] = clf;
                        g_c_lo_last[g] = cll;
                        int32_t st_s_lo = (int32_t)floor((double)ed_lo * mid_slope + 0.5);
                        int32_t st_s_hi = (int32_t)floor((double)ed_hi * mid_slope + 0.5);
                        int32_t sh_min = (st_s_lo <= st_s_hi) ? st_s_lo : st_s_hi;
                        int32_t sh_max = (st_s_lo <= st_s_hi) ? st_s_hi : st_s_lo;
                        g_st_sh_min[g] = sh_min;
                        g_st_sh_span[g] = sh_max - sh_min;
                        g_st_q_lo[g] = ed_lo >> 1;
                        g_st_q_hi[g] = ed_hi >> 1;
                        g_st_max_rsh[g] = (ed_hi + 1) >> 1;
                    }
                    if (!any_active) continue;

                    for (int32_t k0 = k_t_start; k0 <= k_t_end; k0 += TF) {
                        int32_t len = (k_t_end + 1 - k0 < TF) ? (k_t_end + 1 - k0) : TF;

                        for (int32_t g = 0; g < n_gs; g++) {
                            if (!g_active[g]) continue;
                            const int32_t cur_d_lo = g_d_lo[g];
                            const int32_t cur_d_hi = g_d_hi[g];
                            const int32_t cur_c1_base = g_c1_base[g];
                            const float *const *cur_seg_rows = ws->seg_rows + (size_t)g * (size_t)M_seg;
                            const int64_t *cur_seg_offs = ws->seg_offs + (size_t)g * (size_t)M_seg;

                            int32_t st_dl[16], st_dh[16], st_jlo[16], st_jhi[16];
                            int32_t st_tile_l0 = halo_L + g_st_sh_min[g];
                            int32_t st_tile_len = len + g_st_sh_span[g];
                            brady_plan_levels(L_half, g_st_q_lo[g], g_st_q_hi[g], st_tile_l0, st_tile_len, st_dl, st_dh,
                                              st_jlo, st_jhi);
                            int32_t req_loL = st_jlo[0], req_hiL = st_jhi[0];
                            brady_plan_levels(L_half, g_st_q_lo[g], g_st_q_hi[g], st_tile_l0 - g_st_max_rsh[g],
                                              st_tile_len + g_st_max_rsh[g], st_dl, st_dh, st_jlo, st_jhi);
                            int32_t req_loR = st_jlo[0], req_hiR = st_jhi[0];

                            for (int32_t c_lo = g_c_lo_first[g]; c_lo <= g_c_lo_last[g]; c_lo += chunk) {
                                int32_t sub_lo = (c_lo > cur_d_lo) ? c_lo : cur_d_lo;
                                int32_t sub_hi = (c_lo + chunk - 1 < cur_d_hi) ? (c_lo + chunk - 1) : cur_d_hi;
                                if (sub_lo > sub_hi) continue;

                                int32_t s_lo = (int32_t)floor((double)sub_lo * mid_slope + 0.5);
                                int32_t s_hi = (int32_t)floor((double)sub_hi * mid_slope + 0.5);
                                int32_t sub_sh_min = (s_lo <= s_hi) ? s_lo : s_hi;
                                int32_t sub_sh_max = (s_lo <= s_hi) ? s_hi : s_lo;
                                int32_t sub_sh_span = sub_sh_max - sub_sh_min;

                                int32_t q_lo = sub_lo >> 1;
                                int32_t q_hi = sub_hi >> 1;
                                int32_t nq = q_hi - q_lo + 1;
                                int32_t max_rsh = (sub_hi + 1) >> 1;
                                int32_t tile_l0 = halo_L + sub_sh_min;
                                int32_t tile_len = len + sub_sh_span;
                                int32_t sl_stride = tree_pad_stride(tile_len);

                                /* Left/Right half-trees + root scan:
                                 * For L_tree >= 6 (use_tight, L_half >= 5), fuse SL's top Radix-4 level directly
                                 * with the quad-fused root scan via an L1D-resident 4-row tile (zero SL L2/L3 writes/reads!). */
                                int32_t dlL[16], dhL[16], jloL[16], jhiL[16];
                                brady_plan_levels(L_half, q_lo, q_hi, tile_l0, tile_len, dlL, dhL, jloL, jhiL);
                                for (int32_t l = 0; l <= L_half; l++) {
                                    jloL[l] -= req_loL;
                                    jhiL[l] -= req_loL;
                                }
                                const int use_tight = (L_tree >= 6);
                                int32_t min_rsh = (sub_lo + 1) >> 1;
                                int32_t dlR[16], dhR[16], jloR[16], jhiR[16];
                                brady_plan_levels(L_half, q_lo, q_hi, tile_l0 - max_rsh,
                                                  use_tight ? (tile_len + max_rsh - min_rsh) : (tile_len + max_rsh),
                                                  dlR, dhR, jloR, jhiR);
                                for (int32_t l = 0; l <= L_half; l++) {
                                    jloR[l] -= req_loR;
                                    jhiR[l] -= req_loR;
                                }

                                if (use_tight) {
                                    int32_t L_ch = L_half - 1;
                                    int32_t M_ch = 1 << L_ch;
                                    int32_t d0_p = dlR[L_ch];
                                    int32_t nd_p = dhR[L_ch] - d0_p + 1;
                                    int32_t xRL_lo = jloR[L_half], xRL_hi = jhiR[L_half];
                                    int32_t min_sh_h = (q_lo + 1) >> 1;
                                    int32_t max_sh_h = (q_hi + 1) >> 1;
                                    int32_t xRR_lo = xRL_lo - max_sh_h;
                                    if (xRR_lo < 0) xRR_lo = 0;
                                    int32_t xRR_hi = xRL_hi - min_sh_h;
                                    int32_t rl_stride = tree_pad_stride(xRL_hi - xRL_lo);
                                    int32_t rr_stride = tree_pad_stride(xRR_hi - xRR_lo);
                                    float *rl_buf = ws->df_scr;
                                    float *rr_buf = rl_buf + (size_t)nd_p * (size_t)rl_stride;
                                    float *sub_scr_R = rr_buf + (size_t)nd_p * (size_t)rr_stride;
                                    vn_tight_src srcR = {cur_seg_rows, cur_seg_offs, row_len,
                                                         (int64_t)k0 - (int64_t)halo_L, 0, G_inc, req_loR, M_hseg,
                                                         stride, ws->edge_buf, ws->zero_row, ws->tile_ptrs};
                                    run_brady_df_tight(&srcR, 0, L_ch, G_inc, dlR, dhR, xRL_lo, xRL_hi, rl_stride,
                                                       rl_buf, rr_buf, use_avx2, &local_nodes);
                                    run_brady_df_tight(&srcR, M_ch * G_inc, L_ch, G_inc, dlR, dhR, xRR_lo, xRR_hi,
                                                       rr_stride, rr_buf, sub_scr_R, use_avx2, &local_nodes);
                                    const float *RL = rl_buf;
                                    const float *RR = rr_buf;
                                    int32_t rl_x0_orig = req_loR + xRL_lo;
                                    int32_t rr_x0_orig = req_loR + xRR_lo;

                                    /* Build SL grandchildren g0..g3 at L_gg = L_half - 2 in sub_scr_R. */
                                    int32_t L_gg = L_half - 2;
                                    int32_t M_gg = 1 << L_gg;
                                    int32_t q0_g = dlL[L_gg], q1_g = dhL[L_gg];
                                    int32_t nd_g = q1_g - q0_g + 1;
                                    int32_t min_s1 = (dlL[L_ch] + 1) >> 1, max_s1 = (dhL[L_ch] + 1) >> 1;
                                    int32_t min_s2 = (q_lo + 1) >> 1, max_s2 = (q_hi + 1) >> 1;
                                    int32_t min_s3 = min_s2 + min_s1, max_s3 = max_s2 + max_s1;
                                    int32_t xL_lo = jloL[L_half], xL_hi = jhiL[L_half];
                                    int32_t x1_lo = xL_lo - max_s1, x1_hi = xL_hi - min_s1;
                                    int32_t x2_lo = xL_lo - max_s2, x2_hi = xL_hi - min_s2;
                                    int32_t x3_lo = xL_lo - max_s3, x3_hi = xL_hi - min_s3;
                                    int32_t str0 = tree_pad_stride(tile_len);
                                    int32_t str1 = tree_pad_stride(x1_hi - x1_lo);
                                    int32_t str2 = tree_pad_stride(x2_hi - x2_lo);
                                    int32_t str3 = tree_pad_stride(x3_hi - x3_lo);

                                    float *g0 = sub_scr_R;
                                    float *g1 = g0 + (size_t)nd_g * (size_t)str0;
                                    float *g2 = g1 + (size_t)nd_g * (size_t)str1;
                                    float *g3 = g2 + (size_t)nd_g * (size_t)str2;
                                    float *sub_scr_L = g3 + (size_t)nd_g * (size_t)str3;

                                    vn_tight_src srcL = {cur_seg_rows, cur_seg_offs, row_len,
                                                         (int64_t)k0 - (int64_t)halo_L, 0, G_inc, req_loL, 0, stride,
                                                         ws->edge_buf, ws->zero_row, ws->tile_ptrs};
                                    int32_t step_g = M_gg * G_inc;
                                    run_brady_df_tight(&srcL, 0,          L_gg, G_inc, dlL, dhL, xL_lo, xL_hi, str0, g0, g1,        use_avx2, &local_nodes);
                                    run_brady_df_tight(&srcL, step_g,     L_gg, G_inc, dlL, dhL, x1_lo, x1_hi, str1, g1, g2,        use_avx2, &local_nodes);
                                    run_brady_df_tight(&srcL, 2 * step_g, L_gg, G_inc, dlL, dhL, x2_lo, x2_hi, str2, g2, g3,        use_avx2, &local_nodes);
                                    run_brady_df_tight(&srcL, 3 * step_g, L_gg, G_inc, dlL, dhL, x3_lo, x3_hi, str3, g3, sub_scr_L, use_avx2, &local_nodes);

                                    local_nodes += (2u * (uint64_t)(dhL[L_ch] - dlL[L_ch] + 1) + (uint64_t)nq) *
                                                   (uint64_t)tile_len;
                                    local_nodes += (uint64_t)nq * (uint64_t)(tile_len + max_rsh);

                                    int32_t b1 = xL_lo - x1_lo, b2 = xL_lo - x2_lo, b3 = xL_lo - x3_lo;
                                    for (int32_t qg = q0_g; qg <= q1_g; qg++) {
                                        int32_t qi = qg - q0_g;
                                        int32_t r_lo = (q_lo > 4 * qg) ? (q_lo - 4 * qg) : 0;
                                        int32_t r_hi = (q_hi < 4 * qg + 3) ? (q_hi - 4 * qg) : 3;
                                        if (r_lo > r_hi) continue;
                                        const float *p0 = g0 + (size_t)qi * (size_t)str0;
                                        const float *p1 = g1 + (size_t)qi * (size_t)str1 + (b1 - qg);
                                        const float *p2 = g2 + (size_t)qi * (size_t)str2 + (b2 - 2 * qg);
                                        const float *p3 = g3 + (size_t)qi * (size_t)str3 + (b3 - 3 * qg);

                                        if (r_lo == 0 && r_hi == 3 && !use_col && sub_sh_span == 0 &&
                                            8 * qg >= sub_lo && 8 * qg + 7 <= sub_hi) {
                                            /* Oct-fused SL top Radix-4 + right butterfly + root scan (zero SL/tmpR/root stores!). */
                                            int32_t q0 = 4 * qg;
                                            int32_t qp0 = (q0 >> 1) - d0_p;
                                            int32_t sh0a = q0 >> 1;
                                            int32_t x0a = halo_L + sub_sh_min - q0;
                                            const float *pRLa = RL + (size_t)qp0 * (size_t)rl_stride + (x0a - rl_x0_orig);
                                            const float *pRRa = RR + (size_t)qp0 * (size_t)rr_stride + (x0a - rr_x0_orig);

                                            int32_t q2 = q0 + 2;
                                            int32_t qp1 = (q2 >> 1) - d0_p;
                                            int32_t sh0b = q2 >> 1;
                                            int32_t x0b = halo_L + sub_sh_min - q2;
                                            const float *pRLb = RL + (size_t)qp1 * (size_t)rl_stride + (x0b - rl_x0_orig);
                                            const float *pRRb = RR + (size_t)qp1 * (size_t)rr_stride + (x0b - rr_x0_orig);

                                            if (!tree_fused_root_oct(p0, p1, p2, p3, pRLa, pRRa - sh0a,
                                                                     pRLb, pRRb - sh0b, len, thr, use_avx2,
                                                                     sv, bb.lo[0] + k0, cur_c1_base + 2 * q0,
                                                                     lay->c2_mid, c3)) {
                                                local_oom = 1;
                                                break;
                                            }
                                            local_nodes += 8u * (uint64_t)len;
                                            local_tpls += 8u * (uint64_t)len;
                                        } else {
                                            /* General fallback: compute 1..4 SL rows into compact ws->SL[qi0][0..3] and scan. */
                                            float *sl_blk = ws->SL[qi0];
                                            if (r_lo == 0 && r_hi == 3) {
                                                tree_brady_l2_quad(p0, p1, p2, p3, sl_blk, sl_blk + sl_stride,
                                                                   sl_blk + 2 * (size_t)sl_stride,
                                                                   sl_blk + 3 * (size_t)sl_stride, tile_len, use_avx2);
                                            } else if (r_lo == 0 && r_hi == 1) {
                                                tree_brady_l2_pair(p0, p1, p2, p3, sl_blk, sl_blk + sl_stride,
                                                                   tile_len, use_avx2);
                                            } else if (r_lo == 2 && r_hi == 3) {
                                                tree_brady_l2_pair(p0, p1 - 1, p2 - 1, p3 - 2, sl_blk,
                                                                   sl_blk + sl_stride, tile_len, use_avx2);
                                            } else {
                                                for (int32_t r = r_lo; r <= r_hi; r++) {
                                                    int32_t s1 = r >> 1, s2 = (r + 1) >> 1, s3 = r;
                                                    tree_brady_l2_single(p0, p1 - s1, p2 - s2, p3 - s3,
                                                                         sl_blk + (size_t)(r - r_lo) * (size_t)sl_stride,
                                                                         tile_len, use_avx2);
                                                }
                                            }

                                            int32_t q_blk_lo = 4 * qg + r_lo;
                                            int32_t q_blk_hi = 4 * qg + r_hi;
                                            for (int32_t q = q_blk_lo; q <= q_blk_hi; ) {
                                                int is_pair = ((q & 1) == 0 && q + 1 <= q_blk_hi);
                                                int nq_step = is_pair ? 2 : 1;
                                                int32_t d_a0[4], d_b0[4], d_msh[4], d_sh[4], d_act[4];
                                                int32_t x_lo = INT32_MAX, x_hi = INT32_MIN;

                                                for (int idx_d = 0; idx_d < 2 * nq_step; idx_d++) {
                                                    int32_t d = 2 * q + idx_d;
                                                    if (d < sub_lo || d > sub_hi) {
                                                        d_act[idx_d] = 0;
                                                        continue;
                                                    }
                                                    int32_t a0 = bb.lo[0] + k0, b0 = a0 + len - 1;
                                                    if (use_col) {
                                                        int32_t cl = ws->col_lo[d - cur_d_lo],
                                                                ch = ws->col_hi[d - cur_d_lo];
                                                        if (cl > a0) a0 = cl;
                                                        if (ch < b0) b0 = ch;
                                                    }
                                                    if (a0 > b0) {
                                                        d_act[idx_d] = 0;
                                                        continue;
                                                    }
                                                    int32_t msh = (int32_t)floor((double)d * mid_slope + 0.5);
                                                    int32_t sh = (d + 1) >> 1;
                                                    int32_t off_k = a0 - (bb.lo[0] + k0);
                                                    int32_t scan_len = b0 - a0 + 1;
                                                    int32_t rx0 = halo_L + msh - sh + off_k;
                                                    int32_t rx1 = rx0 + scan_len;
                                                    if (rx0 < x_lo) x_lo = rx0;
                                                    if (rx1 > x_hi) x_hi = rx1;
                                                    d_a0[idx_d] = a0;
                                                    d_b0[idx_d] = b0;
                                                    d_msh[idx_d] = msh;
                                                    d_sh[idx_d] = sh;
                                                    d_act[idx_d] = 1;
                                                }

                                                if (x_lo < x_hi) {
                                                    int32_t qp = (q >> 1) - d0_p;
                                                    int32_t dm = is_pair ? (d_msh[2] - d_msh[0]) : 99;
                                                    if (is_pair && d_act[0] && d_act[1] && d_act[2] && d_act[3] &&
                                                        d_msh[0] == d_msh[1] && d_msh[2] == d_msh[3] &&
                                                        (dm == 0 || dm == -1) && d_a0[0] == d_a0[1] &&
                                                        d_a0[0] == d_a0[2] && d_a0[0] == d_a0[3] &&
                                                        d_b0[0] == d_b0[1] && d_b0[0] == d_b0[2] &&
                                                        d_b0[0] == d_b0[3]) {
                                                        int32_t off_k = d_a0[0] - (bb.lo[0] + k0);
                                                        int32_t scan_len = d_b0[0] - d_a0[0] + 1;
                                                        int32_t x0_q = halo_L + d_msh[0] - q + off_k;
                                                        int32_t sh0 = q >> 1;
                                                        int32_t sh1 = sh0 + 1;
                                                        const float *pRL =
                                                            RL + (size_t)qp * (size_t)rl_stride + (x0_q - rl_x0_orig);
                                                        const float *pRR =
                                                            RR + (size_t)qp * (size_t)rr_stride + (x0_q - rr_x0_orig);
                                                        const float *pSL0 = sl_blk +
                                                                            (size_t)(q - q_blk_lo) * (size_t)sl_stride +
                                                                            (halo_L + d_msh[0] - tile_l0) + off_k;
                                                        const float *pSL1 =
                                                            sl_blk + (size_t)(q + 1 - q_blk_lo) * (size_t)sl_stride +
                                                            (halo_L + d_msh[2] - tile_l0) + off_k;
                                                        if (!tree_fused_root_quad(pRL, pRR - sh0, pRR - sh1, pSL0, pSL1,
                                                                                  scan_len, dm, thr, use_avx2, sv,
                                                                                  d_a0[0], cur_c1_base + 2 * q,
                                                                                  lay->c2_mid, c3)) {
                                                            local_oom = 1;
                                                            break;
                                                        }
                                                        local_nodes += 4u * (uint64_t)scan_len;
                                                        local_tpls += 4u * (uint64_t)scan_len;
                                                    } else {
                                                        int32_t rlen = x_hi - x_lo;
                                                        const float *pRL =
                                                            RL + (size_t)qp * (size_t)rl_stride + (x_lo - rl_x0_orig);
                                                        const float *pRR =
                                                            RR + (size_t)qp * (size_t)rr_stride + (x_lo - rr_x0_orig);
                                                        if (is_pair) {
                                                            int32_t sh0 = q >> 1;
                                                            int32_t sh1 = sh0 + 1;
                                                            tree_vec_add_pair(pRL, pRR - sh0, pRR - sh1, ws->tmpR0,
                                                                              ws->tmpR1, rlen, use_avx2);
                                                        } else {
                                                            int32_t shp = (q + 1) >> 1;
                                                            tree_vec_add(pRL, pRR - shp, ws->tmpR0, rlen, use_avx2);
                                                        }
                                                        for (int j = 0; j < nq_step; j++) {
                                                            int32_t qq = q + j;
                                                            const float *tmpR = (j == 0) ? ws->tmpR0 : ws->tmpR1;
                                                            const float *sl_row =
                                                                sl_blk + (size_t)(qq - q_blk_lo) * (size_t)sl_stride;
                                                            int i0 = 2 * j, i1 = 2 * j + 1;
                                                            if (d_act[i0] && d_act[i1] && d_msh[i0] == d_msh[i1] &&
                                                                d_a0[i0] == d_a0[i1] && d_b0[i0] == d_b0[i1]) {
                                                                int32_t off_k = d_a0[i0] - (bb.lo[0] + k0);
                                                                int32_t scan_len = d_b0[i0] - d_a0[i0] + 1;
                                                                const float *pA =
                                                                    sl_row + (halo_L + d_msh[i0] - tile_l0) + off_k;
                                                                const float *pB0 =
                                                                    tmpR + (halo_L + d_msh[i0] - d_sh[i0] - x_lo) +
                                                                    off_k;
                                                                const float *pB1 =
                                                                    tmpR + (halo_L + d_msh[i1] - d_sh[i1] - x_lo) +
                                                                    off_k;
                                                                if (!tree_root_scan_pair(pA, pB0, pB1, scan_len, thr,
                                                                                         use_avx2, sv, d_a0[i0],
                                                                                         cur_c1_base + 2 * qq,
                                                                                         cur_c1_base + 2 * qq + 1,
                                                                                         lay->c2_mid, c3)) {
                                                                    local_oom = 1;
                                                                    break;
                                                                }
                                                                local_nodes += 2u * (uint64_t)scan_len;
                                                                local_tpls += 2u * (uint64_t)scan_len;
                                                            } else {
                                                                for (int b = 0; b < 2; b++) {
                                                                    int ib = 2 * j + b;
                                                                    if (!d_act[ib]) continue;
                                                                    int32_t off_k = d_a0[ib] - (bb.lo[0] + k0);
                                                                    int32_t scan_len = d_b0[ib] - d_a0[ib] + 1;
                                                                    const float *pA =
                                                                        sl_row + (halo_L + d_msh[ib] - tile_l0) + off_k;
                                                                    const float *pB =
                                                                        tmpR + (halo_L + d_msh[ib] - d_sh[ib] - x_lo) +
                                                                        off_k;
                                                                    if (!tree_root_scan(pA, pB, scan_len, thr, use_avx2,
                                                                                        sv, d_a0[ib],
                                                                                        cur_c1_base + 2 * qq + b,
                                                                                        lay->c2_mid, c3)) {
                                                                        local_oom = 1;
                                                                        break;
                                                                    }
                                                                    local_nodes += (uint64_t)scan_len;
                                                                    local_tpls += (uint64_t)scan_len;
                                                                }
                                                                if (local_oom) break;
                                                            }
                                                        }
                                                        if (local_oom) break;
                                                    }
                                                }
                                                q += nq_step;
                                            }
                                            if (local_oom) break;
                                        }
                                    }
                                    if (local_oom) break;
                                    continue;
                                }

                                /* Non-tight path (L_tree <= 5): preserves exact IncohTreeTwin node counts. */
                                for (int32_t s_loc = 0; s_loc < M_hseg; s_loc++) {
                                    int64_t base_off = cur_seg_offs[s_loc] + k0 - halo_L;
                                    ws->tile_ptrs[s_loc] = prep_tile_row_range(
                                        cur_seg_rows[s_loc], row_len, base_off, req_loL, req_hiL,
                                        ws->edge_buf + (size_t)s_loc * (size_t)stride, ws->zero_row);
                                }
                                run_brady_df(ws->tile_ptrs, L_half, G_inc, dlL, dhL, jloL, jhiL, sl_stride,
                                             ws->SL[qi0], ws->df_scr, use_avx2, &local_nodes);

                                for (int32_t s_loc = M_hseg; s_loc < M_seg; s_loc++) {
                                    int64_t base_off = cur_seg_offs[s_loc] + k0 - halo_L;
                                    ws->tile_ptrs[s_loc] = prep_tile_row_range(
                                        cur_seg_rows[s_loc], row_len, base_off, req_loR, req_hiR,
                                        ws->edge_buf + (size_t)(s_loc - M_hseg) * (size_t)stride, ws->zero_row);
                                }

                                const float *RL;
                                const float *RR;
                                int32_t d0_p = 0;
                                int32_t rl_stride = 0, rr_stride = 0;
                                int32_t rl_x0_orig = req_loR + jloR[0];
                                int32_t rr_x0_orig = rl_x0_orig;
                                if (L_half == 1) {
                                    if (G_inc == 1) {
                                        RL = ws->tile_ptrs[M_hseg] + jloR[0];
                                        RR = ws->tile_ptrs[M_hseg + 1] + jloR[0];
                                    } else {
                                        int32_t ch_len = jhiR[0] - jloR[0];
                                        rl_stride = rr_stride = (int32_t)VN_ROUND_UP(ch_len, 16);
                                        float *rl_buf = ws->df_scr;
                                        float *rr_buf = ws->df_scr + rl_stride;
                                        tree_collapse_leaf(ws->tile_ptrs + M_hseg, G_inc, jloR[0], ch_len, rl_buf,
                                                           use_avx2);
                                        tree_collapse_leaf(ws->tile_ptrs + M_hseg + G_inc, G_inc, jloR[0], ch_len,
                                                           rr_buf, use_avx2);
                                        local_nodes += 2u * (uint64_t)(G_inc - 1) * (uint64_t)ch_len;
                                        RL = rl_buf;
                                        RR = rr_buf;
                                    }
                                } else {
                                    int32_t L_ch = L_half - 1;
                                    int32_t M_ch = 1 << L_ch;
                                    d0_p = dlR[L_ch];
                                    int32_t nd_p = dhR[L_ch] - d0_p + 1;
                                    int32_t ch_x0 = jloR[L_ch];
                                    int32_t ch_len = jhiR[L_ch] - ch_x0;
                                    rl_stride = rr_stride = (int32_t)VN_ROUND_UP(ch_len, 16);
                                    size_t ch_fl = (size_t)nd_p * (size_t)rl_stride;
                                    float *rl_buf = ws->df_scr;
                                    float *rr_buf = ws->df_scr + ch_fl;
                                    float *sub_scr = rr_buf + ch_fl;
                                    run_brady_df(ws->tile_ptrs + M_hseg, L_ch, G_inc, dlR, dhR, jloR, jhiR, rl_stride,
                                                 rl_buf, rr_buf, use_avx2, &local_nodes);
                                    run_brady_df(ws->tile_ptrs + M_hseg + (size_t)M_ch * (size_t)G_inc, L_ch, G_inc,
                                                 dlR, dhR, jloR, jhiR, rr_stride, rr_buf, sub_scr, use_avx2,
                                                 &local_nodes);
                                    RL = rl_buf;
                                    RR = rr_buf;
                                    rl_x0_orig = rr_x0_orig = req_loR + ch_x0;
                                }

                                /* Canonical level-L_half node count (matches IncohTreeTwin). */
                                local_nodes += (uint64_t)nq * (uint64_t)(tile_len + max_rsh);

                                for (int32_t q = q_lo; q <= q_hi; ) {
                                    int is_pair = ((q & 1) == 0 && q + 1 <= q_hi);
                                    int nq_step = is_pair ? 2 : 1;
                                    int32_t d_a0[4], d_b0[4], d_msh[4], d_sh[4], d_act[4];
                                    int32_t x_lo = INT32_MAX, x_hi = INT32_MIN;

                                    for (int idx_d = 0; idx_d < 2 * nq_step; idx_d++) {
                                        int32_t d = 2 * q + idx_d;
                                        if (d < sub_lo || d > sub_hi) {
                                            d_act[idx_d] = 0;
                                            continue;
                                        }
                                        int32_t a0 = bb.lo[0] + k0, b0 = a0 + len - 1;
                                        if (use_col) {
                                            int32_t cl = ws->col_lo[d - cur_d_lo], ch = ws->col_hi[d - cur_d_lo];
                                            if (cl > a0) a0 = cl;
                                            if (ch < b0) b0 = ch;
                                        }
                                        if (a0 > b0) {
                                            d_act[idx_d] = 0;
                                            continue;
                                        }
                                        int32_t msh = (int32_t)floor((double)d * mid_slope + 0.5);
                                        int32_t sh = (d + 1) >> 1;
                                        int32_t off_k = a0 - (bb.lo[0] + k0);
                                        int32_t scan_len = b0 - a0 + 1;
                                        int32_t rx0 = halo_L + msh - sh + off_k;
                                        int32_t rx1 = rx0 + scan_len;
                                        if (rx0 < x_lo) x_lo = rx0;
                                        if (rx1 > x_hi) x_hi = rx1;
                                        d_a0[idx_d] = a0;
                                        d_b0[idx_d] = b0;
                                        d_msh[idx_d] = msh;
                                        d_sh[idx_d] = sh;
                                        d_act[idx_d] = 1;
                                    }

                                    if (x_lo < x_hi) {
                                        int32_t qp = (q >> 1) - d0_p;
                                        int32_t dm = is_pair ? (d_msh[2] - d_msh[0]) : 99;
                                        if (is_pair && d_act[0] && d_act[1] && d_act[2] && d_act[3] &&
                                            d_msh[0] == d_msh[1] && d_msh[2] == d_msh[3] && (dm == 0 || dm == -1) &&
                                            d_a0[0] == d_a0[1] && d_a0[0] == d_a0[2] && d_a0[0] == d_a0[3] &&
                                            d_b0[0] == d_b0[1] && d_b0[0] == d_b0[2] && d_b0[0] == d_b0[3]) {
                                            /* Quad-fused fast path: zero tmpR stores/loads! */
                                            int32_t off_k = d_a0[0] - (bb.lo[0] + k0);
                                            int32_t scan_len = d_b0[0] - d_a0[0] + 1;
                                            int32_t x0_q = halo_L + d_msh[0] - q + off_k;
                                            int32_t sh0 = q >> 1;
                                            int32_t sh1 = sh0 + 1;
                                            const float *pRL = RL + (size_t)qp * (size_t)rl_stride + (x0_q - rl_x0_orig);
                                            const float *pRR = RR + (size_t)qp * (size_t)rr_stride + (x0_q - rr_x0_orig);
                                            const float *pSL0 = ws->SL[qi0] + (size_t)(q - q_lo) * (size_t)sl_stride +
                                                                (halo_L + d_msh[0] - tile_l0) + off_k;
                                            const float *pSL1 = ws->SL[qi0] + (size_t)(q + 1 - q_lo) * (size_t)sl_stride +
                                                                (halo_L + d_msh[2] - tile_l0) + off_k;
                                            if (!tree_fused_root_quad(pRL, pRR - sh0, pRR - sh1, pSL0, pSL1, scan_len,
                                                                      dm, thr, use_avx2, sv, d_a0[0],
                                                                      cur_c1_base + 2 * q, lay->c2_mid, c3)) {
                                                local_oom = 1;
                                                break;
                                            }
                                            local_nodes += 4u * (uint64_t)scan_len;
                                            local_tpls += 4u * (uint64_t)scan_len;
                                        } else {
                                            int32_t rlen = x_hi - x_lo;
                                            const float *pRL = RL + (size_t)qp * (size_t)rl_stride + (x_lo - rl_x0_orig);
                                            const float *pRR = RR + (size_t)qp * (size_t)rr_stride + (x_lo - rr_x0_orig);
                                            if (is_pair) {
                                                int32_t sh0 = q >> 1;
                                                int32_t sh1 = sh0 + 1;
                                                tree_vec_add_pair(pRL, pRR - sh0, pRR - sh1, ws->tmpR0, ws->tmpR1, rlen,
                                                                  use_avx2);
                                            } else {
                                                int32_t shp = (q + 1) >> 1;
                                                tree_vec_add(pRL, pRR - shp, ws->tmpR0, rlen, use_avx2);
                                            }

                                            for (int j = 0; j < nq_step; j++) {
                                                int32_t qq = q + j;
                                                const float *tmpR = (j == 0) ? ws->tmpR0 : ws->tmpR1;
                                                const float *sl_row =
                                                    ws->SL[qi0] + (size_t)(qq - q_lo) * (size_t)sl_stride;
                                                int i0 = 2 * j, i1 = 2 * j + 1;
                                                if (d_act[i0] && d_act[i1] && d_msh[i0] == d_msh[i1] &&
                                                    d_a0[i0] == d_a0[i1] && d_b0[i0] == d_b0[i1]) {
                                                    int32_t off_k = d_a0[i0] - (bb.lo[0] + k0);
                                                    int32_t scan_len = d_b0[i0] - d_a0[i0] + 1;
                                                    const float *pA =
                                                        sl_row + (halo_L + d_msh[i0] - tile_l0) + off_k;
                                                    const float *pB0 =
                                                        tmpR + (halo_L + d_msh[i0] - d_sh[i0] - x_lo) + off_k;
                                                    const float *pB1 =
                                                        tmpR + (halo_L + d_msh[i1] - d_sh[i1] - x_lo) + off_k;
                                                    if (!tree_root_scan_pair(pA, pB0, pB1, scan_len, thr, use_avx2, sv,
                                                                             d_a0[i0], cur_c1_base + 2 * qq,
                                                                             cur_c1_base + 2 * qq + 1, lay->c2_mid,
                                                                             c3)) {
                                                        local_oom = 1;
                                                        break;
                                                    }
                                                    local_nodes += 2u * (uint64_t)scan_len;
                                                    local_tpls += 2u * (uint64_t)scan_len;
                                                } else {
                                                    for (int b = 0; b < 2; b++) {
                                                        int ib = 2 * j + b;
                                                        if (!d_act[ib]) continue;
                                                        int32_t off_k = d_a0[ib] - (bb.lo[0] + k0);
                                                        int32_t scan_len = d_b0[ib] - d_a0[ib] + 1;
                                                        const float *pA =
                                                            sl_row + (halo_L + d_msh[ib] - tile_l0) + off_k;
                                                        const float *pB =
                                                            tmpR + (halo_L + d_msh[ib] - d_sh[ib] - x_lo) + off_k;
                                                        if (!tree_root_scan(pA, pB, scan_len, thr, use_avx2, sv,
                                                                            d_a0[ib], cur_c1_base + 2 * qq + b,
                                                                            lay->c2_mid, c3)) {
                                                            local_oom = 1;
                                                            break;
                                                        }
                                                        local_nodes += (uint64_t)scan_len;
                                                        local_tpls += (uint64_t)scan_len;
                                                    }
                                                    if (local_oom) break;
                                                }
                                            }
                                            if (local_oom) break;
                                        }
                                    }
                                    q += nq_step;
                                }
                                if (local_oom) break;
                            }
                            if (local_oom) break;
                        }
                        if (local_oom) break;
                    }
                }
            } else {
                /* CS-FDMT (2-half cubic sharing, N3 Theorem MTF, dynamic boundary wraps qH in [qh_lo, qh_hi]). */
                const int32_t mod_h = M_half - 1;
                const int32_t q_lo = d_lo >> 1;
                const int32_t q_hi = d_hi >> 1;
                int32_t lay_max_m = 0, lay_a_pad = 0, lay_b_pad = 0;
                for (int32_t im = 0; im < lay->n_sub; im++) {
                    int32_t m = lay->m_ints[im];
                    int32_t a = abs(m);
                    if (a > lay_max_m) lay_max_m = a;
                    int32_t fsh = (int32_t)floor((double)m * fdd_sh_scale + 0.5);
                    int32_t ap = abs(m + fsh), bp = abs(-m + fsh);
                    if (ap > lay_a_pad) lay_a_pad = ap;
                    if (bp > lay_b_pad) lay_b_pad = bp;
                }
                int32_t need_lo[32], need_hi[32];
                for (int32_t qi = 0; qi < ws->n_qh; qi++) {
                    need_lo[qi] = 1000000;
                    need_hi[qi] = -1000000;
                }
                for (int32_t q0 = q_lo; q0 <= q_hi; q0++) {
                    for (int32_t im = 0; im < lay->n_sub; im++) {
                        int32_t m = lay->m_ints[im];
                        int32_t vals[2] = {q0 + 2 * m, q0 - 2 * m};
                        for (int v = 0; v < 2; v++) {
                            int32_t qH, dH;
                            vn_floor_divmod(vals[v], mod_h, &qH, &dH);
                            int32_t qi = qH - ws->qh_lo;
                            if (dH < need_lo[qi]) need_lo[qi] = dH;
                            if (dH > need_hi[qi]) need_hi[qi] = dH;
                        }
                    }
                }
                const int32_t max_rsh = ((d_hi + 1) >> 1) + lay_b_pad;
                int32_t s_lo = (int32_t)floor((double)d_lo * mid_slope + 0.5);
                int32_t s_hi = (int32_t)floor((double)d_hi * mid_slope + 0.5);
                int32_t sh_min = (s_lo <= s_hi) ? s_lo : s_hi;
                int32_t sh_max = (s_lo <= s_hi) ? s_hi : s_lo;
                int32_t sh_span = sh_max - sh_min;

                for (int32_t k0 = k_t_start; k0 <= k_t_end; k0 += TF) {
                    int32_t len = (k_t_end + 1 - k0 < TF) ? (k_t_end + 1 - k0) : TF;
                    int32_t tile_l0 = halo_L + sh_min;
                    int32_t tile_len = len + sh_span;
                    int32_t l_j0 = tile_l0 - lay_a_pad;
                    int32_t l_len = tile_len + 2 * lay_a_pad;
                    int32_t sl_stride = tree_pad_stride(l_len);
                    int32_t r_j0 = tile_l0 - max_rsh;
                    int32_t r_len = tile_len + max_rsh + lay_b_pad;
                    int32_t sr_stride = tree_pad_stride(r_len);

                    const int use_tight_cs = (L_tree >= 6);
                    for (int32_t qi = 0; qi < ws->n_qh; qi++) {
                        if (need_lo[qi] > need_hi[qi]) continue;
                        int32_t qH = ws->qh_lo + qi;

                        /* Left half-tree: bh = 0..M_half-1; extra slope -qH * bh; direct into ws->SL[qi]. */
                        int32_t dlL[16], dhL[16], jloL[16], jhiL[16];
                        brady_plan_levels(L_half, need_lo[qi], need_hi[qi], l_j0, l_len, dlL, dhL, jloL, jhiL);
                        int32_t req_loL = jloL[0], req_hiL = jhiL[0];
                        for (int32_t l = 0; l <= L_half; l++) {
                            jloL[l] -= req_loL;
                            jhiL[l] -= req_loL;
                        }
                        if (use_tight_cs) {
                            vn_tight_src srcL = {ws->seg_rows, ws->seg_offs, row_len, (int64_t)k0 - (int64_t)halo_L,
                                                 qH, G_inc, req_loL, 0, stride, ws->edge_buf, ws->zero_row,
                                                 ws->tile_ptrs};
                            run_brady_df_tight(&srcL, 0, L_half, G_inc, dlL, dhL, jloL[L_half], jhiL[L_half],
                                               sl_stride, ws->SL[qi], ws->df_scr, use_avx2, &local_nodes);
                        } else {
                            for (int32_t bh = 0; bh < M_half; bh++) {
                                int64_t extra = -(int64_t)qH * (int64_t)bh;
                                for (int32_t g = 0; g < G_inc; g++) {
                                    int32_t s_loc = bh * G_inc + g;
                                    int64_t base_off = ws->seg_offs[s_loc] + k0 - halo_L + extra;
                                    ws->tile_ptrs[s_loc] = prep_tile_row_range(
                                        ws->seg_rows[s_loc], row_len, base_off, req_loL, req_hiL,
                                        ws->edge_buf + (size_t)s_loc * (size_t)stride, ws->zero_row);
                                }
                            }
                            run_brady_df(ws->tile_ptrs, L_half, G_inc, dlL, dhL, jloL, jhiL, sl_stride, ws->SL[qi],
                                         ws->df_scr, use_avx2, &local_nodes);
                        }

                        /* Right half-tree: b = M_half + bh; extra slope -qH * bh; direct into ws->SR[qi]. */
                        int32_t dlR[16], dhR[16], jloR[16], jhiR[16];
                        brady_plan_levels(L_half, need_lo[qi], need_hi[qi], r_j0, r_len, dlR, dhR, jloR, jhiR);
                        int32_t req_loR = jloR[0], req_hiR = jhiR[0];
                        for (int32_t l = 0; l <= L_half; l++) {
                            jloR[l] -= req_loR;
                            jhiR[l] -= req_loR;
                        }
                        if (use_tight_cs) {
                            vn_tight_src srcR = {ws->seg_rows, ws->seg_offs, row_len, (int64_t)k0 - (int64_t)halo_L,
                                                 qH, G_inc, req_loR, M_hseg, stride, ws->edge_buf, ws->zero_row,
                                                 ws->tile_ptrs};
                            run_brady_df_tight(&srcR, 0, L_half, G_inc, dlR, dhR, jloR[L_half], jhiR[L_half],
                                               sr_stride, ws->SR[qi], ws->df_scr, use_avx2, &local_nodes);
                        } else {
                            for (int32_t bh = 0; bh < M_half; bh++) {
                                int64_t extra = -(int64_t)qH * (int64_t)bh;
                                for (int32_t g = 0; g < G_inc; g++) {
                                    int32_t s_loc = M_hseg + bh * G_inc + g;
                                    int64_t base_off = ws->seg_offs[s_loc] + k0 - halo_L + extra;
                                    ws->tile_ptrs[bh * G_inc + g] = prep_tile_row_range(
                                        ws->seg_rows[s_loc], row_len, base_off, req_loR, req_hiR,
                                        ws->edge_buf + (size_t)(bh * G_inc + g) * (size_t)stride, ws->zero_row);
                                }
                            }
                            run_brady_df(ws->tile_ptrs, L_half, G_inc, dlR, dhR, jloR, jhiR, sr_stride, ws->SR[qi],
                                         ws->df_scr, use_avx2, &local_nodes);
                        }
                    }

                    /* Fused root across all n_sub fine fdd layers: SL-row-outer (u = q0 + 2*m_int) loads each
                     * SL[qiL][dL] row ONCE into L1D and reuses it across all n_sub = 3..5 fine layers! */
                    const int32_t u_lo = q_lo - 2 * lay_max_m;
                    const int32_t u_hi = q_hi + 2 * lay_max_m;
                    for (int32_t u = u_lo; u <= u_hi; u++) {
                        int32_t qL, dL;
                        vn_floor_divmod(u, mod_h, &qL, &dL);
                        int32_t qiL = qL - ws->qh_lo;
                        if (qiL < 0 || qiL >= ws->n_qh || dL < need_lo[qiL] || dL > need_hi[qiL]) continue;
                        const float *sl_row = ws->SL[qiL] + (size_t)(dL - need_lo[qiL]) * (size_t)sl_stride;

                        for (int32_t im = 0; im < lay->n_sub; im++) {
                            int32_t m_int = lay->m_ints[im];
                            int32_t q0 = u - 2 * m_int;
                            if (q0 < q_lo || q0 > q_hi) continue;
                            int32_t d0 = 2 * q0, d1 = 2 * q0 + 1;
                            int act0 = (d0 >= d_lo && d0 <= d_hi);
                            int act1 = (d1 >= d_lo && d1 <= d_hi);
                            if (!act0 && !act1) continue;
                            int32_t msh0 = act0 ? (int32_t)floor((double)d0 * mid_slope + 0.5) : 0;
                            int32_t msh1 = act1 ? (int32_t)floor((double)d1 * mid_slope + 0.5) : 0;
                            int32_t c2_fine = lay->c2_start + im;
                            int32_t row_off = im * nd_strip;
                            int32_t qR, dR;
                            vn_floor_divmod(q0 - 2 * m_int, mod_h, &qR, &dR);
                            int32_t qiR = qR - ws->qh_lo;
                            const float *sr_row = ws->SR[qiR] + (size_t)(dR - need_lo[qiR]) * (size_t)sr_stride;

                            int32_t a0_0 = bb.lo[0] + k0, b0_0 = a0_0 + len - 1;
                            int32_t a0_1 = a0_0, b0_1 = b0_0;
                            if (use_col) {
                                if (act0) {
                                    int32_t cl = ws->col_lo[row_off + (d0 - d_lo)];
                                    int32_t ch = ws->col_hi[row_off + (d0 - d_lo)];
                                    if (cl > a0_0) a0_0 = cl;
                                    if (ch < b0_0) b0_0 = ch;
                                    if (a0_0 > b0_0) act0 = 0;
                                }
                                if (act1) {
                                    int32_t cl = ws->col_lo[row_off + (d1 - d_lo)];
                                    int32_t ch = ws->col_hi[row_off + (d1 - d_lo)];
                                    if (cl > a0_1) a0_1 = cl;
                                    if (ch < b0_1) b0_1 = ch;
                                    if (a0_1 > b0_1) act1 = 0;
                                }
                            }

                            int32_t fdd_sh = (int32_t)floor((double)m_int * fdd_sh_scale + 0.5);
                            if (act0 && act1 && msh0 == msh1 && a0_0 == a0_1 && b0_0 == b0_1) {
                                int32_t off_k = a0_0 - (bb.lo[0] + k0);
                                int32_t scan_len = b0_0 - a0_0 + 1;
                                const float *pA = sl_row + (halo_L + msh0 + m_int + fdd_sh - l_j0) + off_k;
                                const float *pB0 = sr_row + (halo_L + msh0 - q0 - m_int + fdd_sh - r_j0) + off_k;
                                const float *pB1 = sr_row + (halo_L + msh1 - (q0 + 1) - m_int + fdd_sh - r_j0) + off_k;
                                if (!tree_root_scan_pair(pA, pB0, pB1, scan_len, thr, use_avx2, sv, a0_0,
                                                         c1_base + d0, c1_base + d1, c2_fine, c3)) {
                                    local_oom = 1;
                                    break;
                                }
                                local_nodes += 2u * (uint64_t)scan_len;
                                local_tpls += 2u * (uint64_t)scan_len;
                            } else {
                                if (act0) {
                                    int32_t off_k = a0_0 - (bb.lo[0] + k0);
                                    int32_t scan_len = b0_0 - a0_0 + 1;
                                    const float *pA = sl_row + (halo_L + msh0 + m_int + fdd_sh - l_j0) + off_k;
                                    const float *pB = sr_row + (halo_L + msh0 - q0 - m_int + fdd_sh - r_j0) + off_k;
                                    if (!tree_root_scan(pA, pB, scan_len, thr, use_avx2, sv, a0_0, c1_base + d0,
                                                        c2_fine, c3)) {
                                        local_oom = 1;
                                        break;
                                    }
                                    local_nodes += (uint64_t)scan_len;
                                    local_tpls += (uint64_t)scan_len;
                                }
                                if (act1) {
                                    int32_t off_k = a0_1 - (bb.lo[0] + k0);
                                    int32_t scan_len = b0_1 - a0_1 + 1;
                                    const float *pA = sl_row + (halo_L + msh1 + m_int + fdd_sh - l_j0) + off_k;
                                    const float *pB = sr_row + (halo_L + msh1 - (q0 + 1) - m_int + fdd_sh - r_j0) + off_k;
                                    if (!tree_root_scan(pA, pB, scan_len, thr, use_avx2, sv, a0_1, c1_base + d1,
                                                        c2_fine, c3)) {
                                        local_oom = 1;
                                        break;
                                    }
                                    local_nodes += (uint64_t)scan_len;
                                    local_tpls += (uint64_t)scan_len;
                                }
                            }
                        }
                        if (local_oom) break;
                    }
                    if (local_oom) break;
                }
            }
        }

        t_nodes[tid] = local_nodes;
        t_tpls[tid] = local_tpls;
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
    uint64_t total_nodes = 0, total_tpls = 0;
    for (int t = 0; t < max_threads; t++) {
        total_surv += t_survs[t].n;
        total_nodes += t_nodes[t];
        total_tpls += t_tpls[t];
    }

    vn_status st = VN_OK;
    if (col_err_flag) {
        st = VN_EINVAL;
    } else if (oom_flag) {
        st = VN_ENOMEM;
    } else {
        st = tree_finalize_survivors(out, arena, bank, t_survs, max_threads, total_surv, &fexec);
    }

    for (int t = 0; t < max_threads; t++) tree_surv_vec_free(&t_survs[t]);
    free(t_survs);
    free(t_nodes);
    free(t_tpls);

    if (st == VN_OK) {
        vn_count(cnt, VN_U_TEMPLATE, total_tpls);
        vn_count(cnt, VN_U_TREE_NODE, total_nodes);
    }
    return st;
}

/* List evaluation fallback for INCOH_TREE: direct evaluation of arbitrary templates. */
vn_status vn_incoh_tree_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl,
                             float *stat, vn_counters *cnt) {
    vn_combine_spec dspec = *spec;
    dspec.kind = VN_COMB_INCOH_DIRECT;
    dspec.variant = VN_VAR_AUTO;
    vn_counters local;
    vn_counters_zero(&local);
    vn_status st = vn_incoh_direct_list(&dspec, sp, tpl, stat, &local);
    if (st == VN_OK && cnt) {
        vn_count(cnt, VN_U_TEMPLATE, local.u[VN_U_TEMPLATE]);
        vn_count(cnt, VN_U_TREE_NODE, local.u[VN_U_SUM_TERM]);
    }
    return st;
}
