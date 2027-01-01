/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Survivors -- threshold (prec.h R7), out-of-box filter, deterministic sort, union-find clusters,
 * per-cluster and per-tile caps with overflow policies:
 *  - declare:     an overflowing cluster is flagged (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP on every member); nothing is
 *                 dropped, declared members are not parents of the next stage (vn_children skips them), except the
 *                 loudest ones the executor re-flags VN_SF_DECL_KEPT afterwards (exec.c declare_follow). Per-tile
 *                 overflow declares whole clusters, largest first (ties: louder head, then lower id), until the
 *                 undeclared count is <= cap. Certificate: + E0 #surv / cap (Markov), python/vernier/twins_select.py.
 *  - drop_lowest: keep the cap loudest (per cluster, then per tile); uncertified runs only.
 *  - error:       VN_ECAP (statistics are still filled in).
 * Cluster = connected component of "Chebyshev distance <= cluster_radius" in lattice coordinates; radius 0 in every
 * dimension means the default 2 (covers the nearest-neighbour shells of A3*, A2* and rectangular grids). */
#include <limits.h>
#include <string.h>
#include <time.h>

#if !defined(VN_SCALAR) && defined(__AVX2__)
#include <immintrin.h>
#endif

#include "vernier.h"
#include "../gpu/gpu_internal.h"

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

/* ------------------------------------------------------------------------------------------------ sorting */
typedef int (*cmp_fn)(const void *ctx, int64_t a, int64_t b);
typedef int (*cmp32_fn)(const void *ctx, int32_t a, int32_t b);

static void msort(cmp_fn cmp, const void *ctx, int64_t *v, int64_t *t, int64_t n) {
    if (n < 2) return;
    int64_t m = n / 2;
    msort(cmp, ctx, v, t, m);
    msort(cmp, ctx, v + m, t, n - m);
    int64_t i = 0, j = m, o = 0;
    while (i < m && j < n) t[o++] = cmp(ctx, v[i], v[j]) <= 0 ? v[i++] : v[j++];
    while (i < m) t[o++] = v[i++];
    while (j < n) t[o++] = v[j++];
    memcpy(v, t, (size_t)n * sizeof *v);
}

static void isort32(cmp32_fn cmp, const void *ctx, int32_t *v, int32_t n) {
    for (int32_t i = 1; i < n; i++) {
        int32_t x = v[i];
        int32_t j = i - 1;
        while (j >= 0 && cmp(ctx, v[j], x) > 0) {
            v[j + 1] = v[j];
            j--;
        }
        v[j + 1] = x;
    }
}

static void msort32(cmp32_fn cmp, const void *ctx, int32_t *v, int32_t *t, int32_t n) {
    if (n <= 24) {
        isort32(cmp, ctx, v, n);
        return;
    }
    int32_t m = n / 2;
    msort32(cmp, ctx, v, t, m);
    msort32(cmp, ctx, v + m, t, n - m);
    int32_t i = 0, j = m, o = 0;
    while (i < m && j < n) t[o++] = cmp(ctx, v[i], v[j]) <= 0 ? v[i++] : v[j++];
    while (i < m) t[o++] = v[i++];
    while (j < n) t[o++] = v[j++];
    memcpy(v, t, (size_t)n * sizeof *v);
}

static inline uint32_t fbits(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

static int surv_cmp(const void *ctx, int64_t a, int64_t b) {
    const vn_survivors *s = ctx;
    for (int d = 0; d < VN_NDIM; d++)
        if (s->t.c[d][a] != s->t.c[d][b]) return s->t.c[d][a] < s->t.c[d][b] ? -1 : 1;
    if (s->t.shift_id[a] != s->t.shift_id[b]) return s->t.shift_id[a] < s->t.shift_id[b] ? -1 : 1;
    if (s->t.parent[a] != s->t.parent[b]) return s->t.parent[a] < s->t.parent[b] ? -1 : 1;
    uint32_t fa = fbits(s->stat[a]), fb = fbits(s->stat[b]);
    if (fa != fb) return fa < fb ? -1 : 1;
    if (s->aux && s->aux[a] != s->aux[b]) return s->aux[a] < s->aux[b] ? -1 : 1;
    return 0; /* identical keys: indistinguishable entries (merge sort is stable) */
}

static int surv_cmp32(const void *ctx, int32_t a, int32_t b) { return surv_cmp(ctx, (int64_t)a, (int64_t)b); }

/* apply permutation p (new position j <- old p[j]) to every SoA array, using scratch of 8 n bytes */
static void permute(vn_survivors *s, const int64_t *p, int64_t n, void *scratch) {
#define PERM(arr, T)                                                                                                   \
    do {                                                                                                               \
        if (arr) {                                                                                                     \
            T *tmp_ = scratch;                                                                                         \
            for (int64_t j_ = 0; j_ < n; j_++) tmp_[j_] = (arr)[p[j_]];                                                \
            memcpy((arr), tmp_, (size_t)n * sizeof(T));                                                                \
        }                                                                                                              \
    } while (0)
    for (int d = 0; d < VN_NDIM; d++) PERM(s->t.c[d], int32_t);
    for (int d = 0; d < VN_NPHYS; d++) PERM(s->t.lam[d], double);
    PERM(s->t.parent, int64_t);
    PERM(s->t.shift_id, uint32_t);
    PERM(s->stat, float);
    PERM(s->flags, uint32_t);
    PERM(s->cluster, uint32_t);
    PERM(s->aux, int32_t);
#undef PERM
}

static void permute32(vn_survivors *s, const int32_t *p, int32_t n, void *scratch) {
#define PERM32(arr, T)                                                                                                 \
    do {                                                                                                               \
        if (arr) {                                                                                                     \
            T *tmp_ = scratch;                                                                                         \
            for (int32_t j_ = 0; j_ < n; j_++) tmp_[j_] = (arr)[p[j_]];                                                \
            memcpy((arr), tmp_, (size_t)n * sizeof(T));                                                                \
        }                                                                                                              \
    } while (0)
    for (int d = 0; d < VN_NDIM; d++) PERM32(s->t.c[d], int32_t);
    for (int d = 0; d < VN_NPHYS; d++) PERM32(s->t.lam[d], double);
    PERM32(s->t.parent, int64_t);
    PERM32(s->t.shift_id, uint32_t);
    PERM32(s->stat, float);
    PERM32(s->flags, uint32_t);
    PERM32(s->cluster, uint32_t);
    PERM32(s->aux, int32_t);
#undef PERM32
}

static int surv_ok(const vn_survivors *s) {
    if (!s || s->t.n < 0) return 0;
    if (s->t.n == 0) return 1;
    for (int d = 0; d < VN_NDIM; d++)
        if (!s->t.c[d]) return 0;
    for (int d = 0; d < VN_NPHYS; d++)
        if (!s->t.lam[d]) return 0;
    return s->t.parent && s->t.shift_id && s->stat;
}

static inline int surv_pair_le(const vn_survivors *s, const int32_t *c0, const int32_t *c1, const int32_t *c2,
                               const int32_t *c3, int64_t i) {
    int32_t a0 = c0[i - 1], b0 = c0[i];
    if (b0 != a0) return b0 > a0;
    int32_t a1 = c1[i - 1], b1 = c1[i];
    if (b1 != a1) return b1 > a1;
    int32_t a2 = c2[i - 1], b2 = c2[i];
    if (b2 != a2) return b2 > a2;
    int32_t a3 = c3[i - 1], b3 = c3[i];
    if (b3 != a3) return b3 > a3;
    return surv_cmp(s, i - 1, i) <= 0;
}

static int surv_is_sorted(const vn_survivors *s) {
    int64_t n = s->t.n;
    if (n < 2) return 1;
    const int32_t *c0 = s->t.c[0];
    const int32_t *c1 = s->t.c[1];
    const int32_t *c2 = s->t.c[2];
    const int32_t *c3 = s->t.c[3];
    int64_t i = 1;
#if !defined(VN_SCALAR) && defined(__AVX2__)
    for (; i + 8 <= n; i += 8) {
        __m256i a0 = _mm256_loadu_si256((const __m256i *)(c0 + i - 1));
        __m256i b0 = _mm256_loadu_si256((const __m256i *)(c0 + i));
        __m256i gt0 = _mm256_cmpgt_epi32(b0, a0);
        if (_mm256_movemask_epi8(gt0) == -1) continue;
        __m256i eq0 = _mm256_cmpeq_epi32(b0, a0);
        if (_mm256_movemask_epi8(_mm256_or_si256(gt0, eq0)) != -1) return 0;
        __m256i a1 = _mm256_loadu_si256((const __m256i *)(c1 + i - 1));
        __m256i b1 = _mm256_loadu_si256((const __m256i *)(c1 + i));
        __m256i gt1 = _mm256_cmpgt_epi32(b1, a1);
        __m256i ok1 = _mm256_or_si256(gt0, gt1);
        if (_mm256_movemask_epi8(ok1) == -1) continue;
        __m256i eq1 = _mm256_cmpeq_epi32(b1, a1);
        if (_mm256_movemask_epi8(_mm256_or_si256(ok1, eq1)) != -1) return 0;
        __m256i a2 = _mm256_loadu_si256((const __m256i *)(c2 + i - 1));
        __m256i b2 = _mm256_loadu_si256((const __m256i *)(c2 + i));
        __m256i gt2 = _mm256_cmpgt_epi32(b2, a2);
        if (_mm256_movemask_epi8(_mm256_or_si256(ok1, gt2)) == -1) continue;
        for (int64_t j = i; j < i + 8; j++)
            if (!surv_pair_le(s, c0, c1, c2, c3, j)) return 0;
    }
#endif
    for (; i < n; i++)
        if (!surv_pair_le(s, c0, c1, c2, c3, i)) return 0;
    return 1;
}

/* Fused sorted check + min/max of c[1..3] in a single pass when sorted (eliminates 3 extra passes in cluster_i32). */
static int surv_is_sorted_mm(const vn_survivors *s, int32_t mn[3], int32_t mx[3]) {
    int64_t n = s->t.n;
    const int32_t *c0 = s->t.c[0];
    const int32_t *c1 = s->t.c[1];
    const int32_t *c2 = s->t.c[2];
    const int32_t *c3 = s->t.c[3];
    int32_t mn1 = c1[0], mx1 = mn1;
    int32_t mn2 = c2[0], mx2 = mn2;
    int32_t mn3 = c3[0], mx3 = mn3;
    int64_t i = 1;
#if !defined(VN_SCALAR) && defined(__AVX2__)
    if (n >= 9) {
        __m256i vmn1 = _mm256_set1_epi32(mn1), vmx1 = vmn1;
        __m256i vmn2 = _mm256_set1_epi32(mn2), vmx2 = vmn2;
        __m256i vmn3 = _mm256_set1_epi32(mn3), vmx3 = vmn3;
        for (; i + 8 <= n; i += 8) {
            __m256i a0 = _mm256_loadu_si256((const __m256i *)(c0 + i - 1));
            __m256i b0 = _mm256_loadu_si256((const __m256i *)(c0 + i));
            __m256i b1 = _mm256_loadu_si256((const __m256i *)(c1 + i));
            __m256i b2 = _mm256_loadu_si256((const __m256i *)(c2 + i));
            __m256i b3 = _mm256_loadu_si256((const __m256i *)(c3 + i));
            vmn1 = _mm256_min_epi32(vmn1, b1); vmx1 = _mm256_max_epi32(vmx1, b1);
            vmn2 = _mm256_min_epi32(vmn2, b2); vmx2 = _mm256_max_epi32(vmx2, b2);
            vmn3 = _mm256_min_epi32(vmn3, b3); vmx3 = _mm256_max_epi32(vmx3, b3);
            __m256i gt0 = _mm256_cmpgt_epi32(b0, a0);
            if (_mm256_movemask_epi8(gt0) == -1) continue;
            __m256i eq0 = _mm256_cmpeq_epi32(b0, a0);
            if (_mm256_movemask_epi8(_mm256_or_si256(gt0, eq0)) != -1) return 0;
            __m256i a1 = _mm256_loadu_si256((const __m256i *)(c1 + i - 1));
            __m256i gt1 = _mm256_cmpgt_epi32(b1, a1);
            __m256i ok1 = _mm256_or_si256(gt0, gt1);
            if (_mm256_movemask_epi8(ok1) == -1) continue;
            __m256i eq1 = _mm256_cmpeq_epi32(b1, a1);
            if (_mm256_movemask_epi8(_mm256_or_si256(ok1, eq1)) != -1) return 0;
            __m256i a2 = _mm256_loadu_si256((const __m256i *)(c2 + i - 1));
            __m256i gt2 = _mm256_cmpgt_epi32(b2, a2);
            if (_mm256_movemask_epi8(_mm256_or_si256(ok1, gt2)) == -1) continue;
            for (int64_t j = i; j < i + 8; j++)
                if (!surv_pair_le(s, c0, c1, c2, c3, j)) return 0;
        }
        int32_t t[8];
        _mm256_storeu_si256((__m256i *)t, vmn1); for (int k = 0; k < 8; k++) if (t[k] < mn1) mn1 = t[k];
        _mm256_storeu_si256((__m256i *)t, vmx1); for (int k = 0; k < 8; k++) if (t[k] > mx1) mx1 = t[k];
        _mm256_storeu_si256((__m256i *)t, vmn2); for (int k = 0; k < 8; k++) if (t[k] < mn2) mn2 = t[k];
        _mm256_storeu_si256((__m256i *)t, vmx2); for (int k = 0; k < 8; k++) if (t[k] > mx2) mx2 = t[k];
        _mm256_storeu_si256((__m256i *)t, vmn3); for (int k = 0; k < 8; k++) if (t[k] < mn3) mn3 = t[k];
        _mm256_storeu_si256((__m256i *)t, vmx3); for (int k = 0; k < 8; k++) if (t[k] > mx3) mx3 = t[k];
    }
#endif
    for (; i < n; i++) {
        if (!surv_pair_le(s, c0, c1, c2, c3, i)) return 0;
        int32_t v1 = c1[i], v2 = c2[i], v3 = c3[i];
        if (v1 < mn1) mn1 = v1;
        if (v1 > mx1) mx1 = v1;
        if (v2 < mn2) mn2 = v2;
        if (v2 > mx2) mx2 = v2;
        if (v3 < mn3) mn3 = v3;
        if (v3 > mx3) mx3 = v3;
    }
    mn[0] = mn1; mx[0] = mx1;
    mn[1] = mn2; mx[1] = mx2;
    mn[2] = mn3; mx[2] = mx3;
    return 1;
}

static void isort_idx(cmp_fn cmp, const void *ctx, int64_t *v, int64_t n) {
    for (int64_t i = 1; i < n; i++) {
        int64_t x = v[i];
        int64_t j = i - 1;
        while (j >= 0 && cmp(ctx, v[j], x) > 0) {
            v[j + 1] = v[j];
            j--;
        }
        v[j + 1] = x;
    }
}

static void radix_pass_i32(const int32_t *keys, const int64_t *src, int64_t *dst, int64_t n, uint32_t base,
                           unsigned shift, uint32_t nbuck) {
    size_t cnt[2048];
    memset(cnt, 0, (size_t)nbuck * sizeof(size_t));
    for (int64_t i = 0; i < n; i++) {
        uint32_t k = ((uint32_t)keys[src[i]] ^ 0x80000000u) - base;
        cnt[(k >> shift) & 2047u]++;
    }
    size_t sum = 0;
    for (uint32_t b = 0; b < nbuck; b++) {
        size_t c = cnt[b];
        cnt[b] = sum;
        sum += c;
    }
    for (int64_t i = 0; i < n; i++) {
        int64_t id = src[i];
        uint32_t k = ((uint32_t)keys[id] ^ 0x80000000u) - base;
        dst[cnt[(k >> shift) & 2047u]++] = id;
    }
}

static void radix_pass_cl_i32(const int32_t *keys, const int32_t *src, int32_t *dst, int64_t n, uint32_t base,
                              unsigned shift, uint32_t nbuck) {
    size_t cnt[2048];
    memset(cnt, 0, (size_t)nbuck * sizeof(size_t));
    for (int64_t i = 0; i < n; i++) {
        uint32_t k = ((uint32_t)keys[src[i]] ^ 0x80000000u) - base;
        cnt[(k >> shift) & 2047u]++;
    }
    size_t sum = 0;
    for (uint32_t b = 0; b < nbuck; b++) {
        size_t c = cnt[b];
        cnt[b] = sum;
        sum += c;
    }
    for (int64_t i = 0; i < n; i++) {
        int32_t id = src[i];
        uint32_t k = ((uint32_t)keys[id] ^ 0x80000000u) - base;
        dst[cnt[(k >> shift) & 2047u]++] = id;
    }
}

static void minmax_i32(const int32_t *col, int64_t n, int32_t *out_mn, int32_t *out_mx) {
    int32_t mn = col[0], mx = col[0];
    int64_t i = 1;
#if !defined(VN_SCALAR) && defined(__AVX2__)
    if (n >= 16) {
        __m256i vmn = _mm256_loadu_si256((const __m256i *)col);
        __m256i vmx = vmn;
        i = 8;
        for (; i + 8 <= n; i += 8) {
            __m256i v = _mm256_loadu_si256((const __m256i *)(col + i));
            vmn = _mm256_min_epi32(vmn, v);
            vmx = _mm256_max_epi32(vmx, v);
        }
        int32_t tmn[8], tmx[8];
        _mm256_storeu_si256((__m256i *)tmn, vmn);
        _mm256_storeu_si256((__m256i *)tmx, vmx);
        mn = tmn[0];
        mx = tmx[0];
        for (int k = 1; k < 8; k++) {
            if (tmn[k] < mn) mn = tmn[k];
            if (tmx[k] > mx) mx = tmx[k];
        }
    }
#endif
    for (; i < n; i++) {
        int32_t v = col[i];
        if (v < mn) mn = v;
        if (v > mx) mx = v;
    }
    *out_mn = mn;
    *out_mx = mx;
}

static vn_status sort_with32(vn_survivors *s, int32_t *idx, int32_t *tmp, void *scratch) {
    int32_t n = (int32_t)s->t.n;
    if (n < 2 || surv_is_sorted(s)) return VN_OK;
    for (int32_t i = 0; i < n; i++) idx[i] = i;
    int32_t *src = idx, *dst = tmp;
    if (n <= 64) {
        isort32(surv_cmp32, s, src, n);
    } else {
        for (int d = VN_NDIM - 1; d >= 0; d--) {
            const int32_t *col = s->t.c[d];
            int32_t mn, mx;
            minmax_i32(col, n, &mn, &mx);
            uint32_t umin = (uint32_t)mn ^ 0x80000000u;
            uint32_t span = ((uint32_t)mx ^ 0x80000000u) - umin;
            if (span == 0u) continue;
            for (unsigned sh = 0; sh < 32 && (span >> sh) != 0u; sh += 11) {
                uint32_t hi_b = span >> sh;
                uint32_t nbuck = (hi_b < 2047u) ? (hi_b + 1u) : 2048u;
                radix_pass_cl_i32(col, src, dst, n, umin, sh, nbuck);
                int32_t *sw = src;
                src = dst;
                dst = sw;
            }
        }
        const int32_t *c0 = s->t.c[0], *c1 = s->t.c[1], *c2 = s->t.c[2], *c3 = s->t.c[3];
        int32_t i = 0;
        while (i < n) {
            int32_t j = i + 1;
            int32_t a = src[i];
            int32_t a0 = c0[a], a1 = c1[a], a2 = c2[a], a3 = c3[a];
            while (j < n) {
                int32_t b = src[j];
                if (c0[b] != a0 || c1[b] != a1 || c2[b] != a2 || c3[b] != a3) break;
                j++;
            }
            if (j - i > 1) msort32(surv_cmp32, s, src + i, dst + i, j - i);
            i = j;
        }
    }
    permute32(s, src, n, scratch);
    return VN_OK;
}

static vn_status sort_with64(vn_survivors *s, int64_t *idx, int64_t *tmp, void *scratch) {
    int64_t n = s->t.n;
    if (n < 2 || surv_is_sorted(s)) return VN_OK;
    for (int64_t i = 0; i < n; i++) idx[i] = i;
    int64_t *src = idx, *dst = tmp;
    if (n <= 64) {
        isort_idx(surv_cmp, s, src, n);
    } else {
        for (int d = VN_NDIM - 1; d >= 0; d--) {
            const int32_t *col = s->t.c[d];
            int32_t mn, mx;
            minmax_i32(col, n, &mn, &mx);
            uint32_t umin = (uint32_t)mn ^ 0x80000000u;
            uint32_t span = ((uint32_t)mx ^ 0x80000000u) - umin;
            if (span == 0u) continue;
            for (unsigned sh = 0; sh < 32 && (span >> sh) != 0u; sh += 11) {
                uint32_t hi_b = span >> sh;
                uint32_t nbuck = (hi_b < 2047u) ? (hi_b + 1u) : 2048u;
                radix_pass_i32(col, src, dst, n, umin, sh, nbuck);
                int64_t *sw = src;
                src = dst;
                dst = sw;
            }
        }
        int64_t i = 0;
        while (i < n) {
            int64_t j = i + 1;
            int64_t a = src[i];
            while (j < n) {
                int64_t b = src[j];
                if (s->t.c[0][a] != s->t.c[0][b] || s->t.c[1][a] != s->t.c[1][b] ||
                    s->t.c[2][a] != s->t.c[2][b] || s->t.c[3][a] != s->t.c[3][b])
                    break;
                j++;
            }
            if (j - i > 1) {
                if (j - i <= 64) isort_idx(surv_cmp, s, src + i, j - i);
                else msort(surv_cmp, s, src + i, dst + i, j - i);
            }
            i = j;
        }
    }
    permute(s, src, n, scratch);
    return VN_OK;
}

vn_status vn_survivors_sort_arena(vn_survivors *s, vn_arena *scratch) {
    if (!surv_ok(s)) return VN_EINVAL;
    int64_t n = s->t.n;
    if (n < 2 || surv_is_sorted(s)) return VN_OK;
    if (vn_gpu_get_active_backend() == VN_BACKEND_GPU) {
        vn_status gst = vn_gpu_survivors_sort(s, scratch);
        if (gst != VN_ENOTIMPL && gst != VN_EBACKEND) return gst;
    }
    vn_arena *a = scratch;
    if (!a && vn_arena_create(0, &a) != VN_OK) return VN_ENOMEM;
    size_t mark = vn_arena_mark(a);
    vn_status st;
    if (n <= (int64_t)INT32_MAX) {
        /* Reserve the documented 3 x 8 n arena contract (test_integ.c); sort_with32 only touches 4 n + 4 n + 8 n. */
        int32_t *idx = vn_arena_alloc(a, (size_t)n * 8, 0);
        int32_t *tmp = vn_arena_alloc(a, (size_t)n * 8, 0);
        void *sc = vn_arena_alloc(a, (size_t)n * 8, 0);
        st = (idx && tmp && sc) ? sort_with32(s, idx, tmp, sc) : VN_ENOMEM;
    } else {
        int64_t *idx = vn_arena_alloc(a, (size_t)n * 8, 0);
        int64_t *tmp = vn_arena_alloc(a, (size_t)n * 8, 0);
        void *sc = vn_arena_alloc(a, (size_t)n * 8, 0);
        st = (idx && tmp && sc) ? sort_with64(s, idx, tmp, sc) : VN_ENOMEM;
    }
    if (scratch) vn_arena_release(a, mark);
    else vn_arena_destroy(a);
    return st;
}

vn_status vn_survivors_sort(vn_survivors *s) { return vn_survivors_sort_arena(s, NULL); }

/* ------------------------------------------------------------------------------------------------ union-find */
static inline int32_t uf_find32(int32_t *p, int32_t x) {
    while (p[x] != x) {
        p[x] = p[p[x]];
        x = p[x];
    }
    return x;
}

static inline void uf_union32_roots(int32_t *p, int32_t ra, int32_t rb) {
    if (ra < rb) p[rb] = ra;
    else p[ra] = rb; /* root = smallest index: deterministic */
}

static inline void uf_union32(int32_t *p, int32_t a, int32_t b) {
    a = uf_find32(p, a);
    b = uf_find32(p, b);
    if (a == b) return;
    uf_union32_roots(p, a, b);
}

static int64_t uf_find(int64_t *p, int64_t x) {
    while (p[x] != x) {
        p[x] = p[p[x]];
        x = p[x];
    }
    return x;
}

static void uf_union(int64_t *p, int64_t a, int64_t b) {
    a = uf_find(p, a);
    b = uf_find(p, b);
    if (a == b) return;
    if (a < b) p[b] = a;
    else p[a] = b; /* root = smallest index: deterministic */
}

static inline int32_t floordiv3_i32(int32_t a) {
    /* 2147483649 = 3 * 715827883 > -INT32_MIN, so u in [1, 2^32], branchless exact floor(a/3). */
    uint64_t u = (uint64_t)((int64_t)a + 2147483649LL);
    return (int32_t)((u / 3ULL) - 715827883ULL);
}

static inline int32_t floordiv_i32(int32_t a, int64_t b) {
    if (b == 1) return a;
    if (b == 3) return floordiv3_i32(a);
    int64_t aa = (int64_t)a;
    int64_t q = aa / b;
    if ((aa % b != 0) && (aa < 0)) q--;
    return (int32_t)q;
}

static int64_t floordiv(int64_t a, int64_t b) {
    int64_t q = a / b;
    if ((a % b != 0) && ((a < 0) != (b < 0))) q--;
    return q;
}

static inline int32_t upper_bound_i32_ge(const int32_t *arr, int32_t lo, int32_t hi, int64_t lim) {
    int32_t end_lin = lo + 16;
    if (end_lin > hi) end_lin = hi;
    int32_t i = lo;
    while (i < end_lin && (int64_t)arr[i] < lim) i++;
    if (i < end_lin || i == hi) return i;
    int32_t step = 16;
    int32_t prev = i;
    while (i < hi && (int64_t)arr[i] < lim) {
        prev = i;
        if (hi - i <= step) {
            i = hi;
            break;
        }
        i += step;
        step <<= 1;
    }
    int32_t l = prev, r = i;
    while (l < r) {
        int32_t mid = l + ((r - l) >> 1);
        if ((int64_t)arr[mid] < lim) l = mid + 1;
        else r = mid;
    }
    return l;
}

static inline int32_t const_run_end(const int32_t *arr, int32_t lo, int32_t hi) {
    int32_t v = arr[lo];
    if (arr[hi - 1] == v) return hi;
    return upper_bound_i32_ge(arr, lo + 1, hi, (int64_t)v + 1);
}

static void sort_local_by_key(const int32_t *keys, int32_t *ord, int32_t *tmp, int32_t m, int32_t mn, int32_t mx,
                              int32_t **out_ptr) {
    uint32_t umin = (uint32_t)mn ^ 0x80000000u;
    uint32_t span = ((uint32_t)mx ^ 0x80000000u) - umin;
    if (span == 0u) {
        *out_ptr = ord;
        return;
    }
    if (m <= 32) {
        for (int32_t i = 1; i < m; i++) {
            int32_t x = ord[i];
            int32_t kx = keys[x];
            int32_t j = i - 1;
            while (j >= 0 && keys[ord[j]] > kx) {
                ord[j + 1] = ord[j];
                j--;
            }
            ord[j + 1] = x;
        }
        *out_ptr = ord;
        return;
    }
    int32_t *src = ord, *dst = tmp;
    for (unsigned sh = 0; sh < 32 && (span >> sh) != 0u; sh += 11) {
        uint32_t hi_b = span >> sh;
        uint32_t nbuck = (hi_b < 2047u) ? (hi_b + 1u) : 2048u;
        radix_pass_cl_i32(keys, src, dst, m, umin, sh, nbuck);
        int32_t *sw = src;
        src = dst;
        dst = sw;
    }
    *out_ptr = src;
}

/* ------------------------------------------------------------------------------------------------ 2D fast 3x3 bitmask */
/* Exact 9-bit cell mask for rad = (2, 2): bit (dc0 * 3 + dc1) in 0..8.
 * Chebyshev reachability is separable across axes, so every neighbor pair (o0, o1) reduces to 4-8 bitwise ops. */
static inline int reach2d_0p(uint16_t um, uint16_t vm) {
    /* o0 = 0, o1 = +1: dc1' < dc1 */
    uint32_t u1 = ((uint32_t)um | ((uint32_t)um >> 3) | ((uint32_t)um >> 6)) & 7u;
    uint32_t v1 = ((uint32_t)vm | ((uint32_t)vm >> 3) | ((uint32_t)vm >> 6)) & 7u;
    return ((((u1 >> 1) | (u1 >> 2)) & v1) != 0u);
}

static inline uint32_t reach2d_c0_neg(uint16_t cm) {
    /* From cur (k0+1) back to prev (k0): dc0_prev > dc0_cur (0->{1,2}, 1->{2}, 2->none). */
    uint32_t m = cm;
    uint32_t t0 = m & 0x007u;
    uint32_t t1 = m & 0x038u;
    return (t0 << 3) | (t0 << 6) | (t1 << 3);
}

static inline uint32_t reach2d_c1_smear(uint32_t m) {
    uint32_t t = (m & 0x049u) | ((m & 0x092u) >> 1) | ((m & 0x124u) >> 2);
    return t | (t << 1) | (t << 2);
}

static inline uint32_t reach2d_c1_neg(uint32_t m) {
    /* dc1_prev > dc1_cur (k1_prev = k1_cur - 1): 0->{1,2}, 1->{2}, 2->none. */
    uint32_t t0 = m & 0x049u;
    uint32_t t1 = m & 0x092u;
    return (t0 << 1) | (t0 << 2) | (t1 << 1);
}

static inline uint32_t reach2d_c1_pos(uint32_t m) {
    /* dc1_prev < dc1_cur (k1_prev = k1_cur + 1): 2->{0,1}, 1->{0}, 0->none. */
    uint32_t t2 = (m & 0x124u) >> 2;
    uint32_t t1 = (m & 0x092u) >> 1;
    return (t1 | t2) | (t2 << 1);
}

#if defined(__GNUC__) || defined(__clang__)
#define VN_NOINLINE __attribute__((noinline))
#else
#define VN_NOINLINE
#endif

/* Direct-indexed 2D streaming clusterer for rad0=2, rad1=2, span_k1 <= 16384:
 * Branchless build with 32-bit div3, zero sorting, zero pt[], zero hashing, L1-resident working set. */
static VN_NOINLINE vn_status cluster_2d_fast3(const vn_survivors *s, int32_t n, int32_t k1_min, int32_t span_k1,
                                              vn_arena *a, int32_t *root) {
    const int32_t *c0 = s->t.c[0];
    const int32_t *c1 = s->t.c[1];
    size_t mark = vn_arena_mark(a);
    int32_t W = span_k1 + 3; /* 1-cell zero padding on both sides: valid indices 1..span_k1+1 */

    uint16_t *mask_a = vn_arena_alloc(a, (size_t)W * sizeof(uint16_t), 0);
    uint16_t *mask_b = vn_arena_alloc(a, (size_t)W * sizeof(uint16_t), 0);
    int32_t *rep_a = vn_arena_alloc(a, (size_t)W * sizeof(int32_t), 0);
    int32_t *rep_b = vn_arena_alloc(a, (size_t)W * sizeof(int32_t), 0);
    int32_t *act_a = vn_arena_alloc(a, (size_t)(span_k1 + 2) * sizeof(int32_t), 0);
    int32_t *act_b = vn_arena_alloc(a, (size_t)(span_k1 + 2) * sizeof(int32_t), 0);
    if (!mask_a || !mask_b || !rep_a || !rep_b || !act_a || !act_b) {
        vn_arena_release(a, mark);
        return VN_ENOMEM;
    }
    memset(mask_a, 0, (size_t)W * sizeof(uint16_t));
    memset(mask_b, 0, (size_t)W * sizeof(uint16_t));

    uint16_t *pmask = mask_a, *cmask = mask_b;
    int32_t *prep = rep_a, *crep = rep_b;
    int32_t *pact = act_a, *cact = act_b;
    int32_t pnr = 0;
    int32_t prev_k0 = 0;
    int has_prev = 0;
    /* Since span_k1 <= 16384, d1 = c1[i] - 3*k1_min is in [0, 49154] < 65536 => exact (d1 * 43691u) >> 17. */
    const uint32_t c1_base_u = (uint32_t)((int64_t)k1_min * 3);

    int32_t p_lo = 0;
    while (p_lo < n) {
        int32_t k0 = floordiv3_i32(c0[p_lo]);
        int64_t c0_base = (int64_t)k0 * 3;
        uint32_t c0_base_u = (uint32_t)c0_base;
        int64_t lim0 = c0_base + 3;
        int32_t p_hi = upper_bound_i32_ge(c0, p_lo + 1, n, lim0);

        int32_t nr = 0;
        for (int32_t i = p_lo; i < p_hi; i++) {
            uint32_t dc0 = (uint32_t)c0[i] - c0_base_u;
            uint32_t d1 = (uint32_t)c1[i] - c1_base_u;
            uint32_t k1_rel = (d1 * 43691u) >> 17;
            uint32_t dc1 = d1 - k1_rel * 3u;
            int32_t k = (int32_t)k1_rel + 1;
            uint16_t bit = (uint16_t)(1u << (dc0 * 3u + dc1));
            uint16_t old = cmask[k];
            int32_t rep = (old == 0u) ? i : crep[k];
            cmask[k] = (uint16_t)(old | bit);
            crep[k] = rep;
            root[i] = rep;
            cact[nr] = k;
            nr += (old == 0u);
        }

        int adj = has_prev && ((int64_t)k0 == (int64_t)prev_k0 + 1);
        if (adj) {
            for (int32_t j = 0; j < nr; j++) {
                int32_t k = cact[j];
                uint16_t cm = cmask[k];
                int32_t cr = crep[k];
                uint16_t rm = cmask[k + 1];
                if (rm && reach2d_0p(cm, rm)) uf_union32(root, cr, crep[k + 1]);
                uint32_t r0 = reach2d_c0_neg(cm);
                uint16_t pm0 = pmask[k - 1], pm1 = pmask[k], pm2 = pmask[k + 1];
                if (r0 && (pm0 | pm1 | pm2)) {
                    if (reach2d_c1_smear(r0) & pm1) uf_union32(root, prep[k], cr);
                    if (reach2d_c1_neg(r0) & pm0) uf_union32(root, prep[k - 1], cr);
                    if (reach2d_c1_pos(r0) & pm2) uf_union32(root, prep[k + 1], cr);
                }
            }
        } else {
            for (int32_t j = 0; j < nr; j++) {
                int32_t k = cact[j];
                uint16_t rm = cmask[k + 1];
                if (rm && reach2d_0p(cmask[k], rm)) uf_union32(root, crep[k], crep[k + 1]);
            }
        }

        for (int32_t j = 0; j < pnr; j++) pmask[pact[j]] = 0;
        uint16_t *swm = pmask; pmask = cmask; cmask = swm;
        int32_t *swr = prep; prep = crep; crep = swr;
        int32_t *swa = pact; pact = cact; cact = swa;
        pnr = nr;
        prev_k0 = k0;
        has_prev = 1;
        p_lo = p_hi;
    }

    vn_arena_release(a, mark);
    return VN_OK;
}

/* ------------------------------------------------------------------------------------------------ 2D general streaming */
typedef struct {
    int32_t c0, c1;
} cl_pt2;

typedef struct {
    int32_t k1;
    int32_t rep;
    int32_t start, end;
    int32_t mn0, mx0;
    int32_t mn1, mx1;
} cl_run2;

typedef struct {
    cl_pt2 *pt;
    cl_run2 *runs;
    int32_t cap;
    int32_t n_runs;
    int32_t k0;
} cl_slice2;

static int slice2_ensure(vn_arena *a, cl_slice2 *sl, int32_t need, int32_t max_n) {
    if (need <= sl->cap) return 1;
    int64_t nc = sl->cap > 0 ? (int64_t)sl->cap * 2 : 4096;
    if (nc < need) nc = need;
    if (nc > max_n) nc = max_n;
    cl_pt2 *pt = vn_arena_alloc(a, (size_t)nc * sizeof *pt, 0);
    cl_run2 *runs = vn_arena_alloc(a, (size_t)nc * sizeof *runs, 0);
    if (!pt || !runs) return 0;
    sl->pt = pt;
    sl->runs = runs;
    sl->cap = (int32_t)nc;
    return 1;
}

static VN_NOINLINE vn_status cluster_2d_i32(const vn_survivors *s, int32_t n, int64_t r0, int64_t r1, vn_arena *a,
                                            int32_t *root) {
    const int32_t *c0 = s->t.c[0];
    const int32_t *c1 = s->t.c[1];
    const int64_t div0 = r0 + 1;
    const int64_t div1 = r1 + 1;
    size_t mark = vn_arena_mark(a);

    cl_slice2 sl_a = {0}, sl_b = {0};
    int32_t init_cap = n < 4096 ? n : 4096;
    if (!slice2_ensure(a, &sl_a, init_cap, n) || !slice2_ensure(a, &sl_b, init_cap, n)) {
        vn_arena_release(a, mark);
        return VN_ENOMEM;
    }
    int32_t *fb_k1 = NULL, *fb_ord = NULL, *fb_tmp = NULL;
    int32_t fb_cap = 0;

    cl_slice2 *prev = &sl_a, *cur = &sl_b;
    int has_prev = 0;
    int32_t p_lo = 0;

    while (p_lo < n) {
        int32_t k0 = floordiv_i32(c0[p_lo], div0);
        int64_t lim0 = ((int64_t)k0 + 1) * div0;
        int32_t p_hi = upper_bound_i32_ge(c0, p_lo + 1, n, lim0);
        int32_t m = p_hi - p_lo;

        if (!slice2_ensure(a, cur, m, n)) {
            vn_arena_release(a, mark);
            return VN_ENOMEM;
        }
        cur->k0 = k0;
        cl_pt2 *pt = cur->pt;
        cl_run2 *runs = cur->runs;
        int32_t nr = 0;

        if (m == 1) {
            int32_t v0 = c0[p_lo], v1 = c1[p_lo];
            root[p_lo] = p_lo;
            runs[0].k1 = floordiv_i32(v1, div1);
            runs[0].rep = p_lo;
            runs[0].start = 0;
            runs[0].end = 1;
            runs[0].mn0 = runs[0].mx0 = v0;
            runs[0].mn1 = runs[0].mx1 = v1;
            pt[0].c0 = v0;
            pt[0].c1 = v1;
            nr = 1;
        } else if (div0 <= 4) {
            int32_t pos[4], shi[4], sc0[4], sk1[4];
            int64_t slim1[4];
            int n_seg = 0;
            int32_t q = p_lo;
            while (q < p_hi) {
                int32_t qe = const_run_end(c0, q, p_hi);
                pos[n_seg] = q;
                shi[n_seg] = qe;
                sc0[n_seg] = c0[q];
                int32_t k1_0 = floordiv_i32(c1[q], div1);
                sk1[n_seg] = k1_0;
                slim1[n_seg] = ((int64_t)k1_0 + 1) * div1;
                n_seg++;
                q = qe;
            }
            if (n_seg == 1) {
                int32_t v0 = sc0[0];
                int32_t i = p_lo;
                int32_t pt_o = 0;
                while (i < p_hi) {
                    int32_t k1 = floordiv_i32(c1[i], div1);
                    int64_t lim1 = ((int64_t)k1 + 1) * div1;
                    int32_t i_start = i;
                    int32_t rep = i;
                    int32_t pt_start = pt_o;
                    do {
                        root[i] = rep;
                        pt[pt_o].c0 = v0;
                        pt[pt_o].c1 = c1[i];
                        pt_o++;
                        i++;
                    } while (i < p_hi && (int64_t)c1[i] < lim1);
                    runs[nr].k1 = k1;
                    runs[nr].rep = rep;
                    runs[nr].start = pt_start;
                    runs[nr].end = pt_o;
                    runs[nr].mn0 = runs[nr].mx0 = v0;
                    runs[nr].mn1 = c1[i_start];
                    runs[nr].mx1 = c1[i - 1];
                    nr++;
                }
            } else {
                int32_t pt_o = 0;
                int active = n_seg;
                while (active > 0) {
                    int32_t min_k1 = INT32_MAX;
                    for (int s_i = 0; s_i < n_seg; s_i++)
                        if (pos[s_i] < shi[s_i] && sk1[s_i] < min_k1) min_k1 = sk1[s_i];
                    int32_t rep = -1;
                    int32_t pt_start = pt_o;
                    int32_t mn0 = INT32_MAX, mx0 = INT32_MIN;
                    int32_t mn1 = INT32_MAX, mx1 = INT32_MIN;
                    for (int s_i = 0; s_i < n_seg; s_i++) {
                        int32_t i = pos[s_i];
                        int32_t hi = shi[s_i];
                        if (i >= hi || sk1[s_i] != min_k1) continue;
                        if (rep < 0) rep = i;
                        int32_t v0 = sc0[s_i];
                        if (v0 < mn0) mn0 = v0;
                        if (v0 > mx0) mx0 = v0;
                        int32_t first_c1 = c1[i];
                        if (first_c1 < mn1) mn1 = first_c1;
                        int64_t lim1 = slim1[s_i];
                        do {
                            root[i] = rep;
                            pt[pt_o].c0 = v0;
                            pt[pt_o].c1 = c1[i];
                            pt_o++;
                            i++;
                        } while (i < hi && (int64_t)c1[i] < lim1);
                        int32_t last_c1 = c1[i - 1];
                        if (last_c1 > mx1) mx1 = last_c1;
                        pos[s_i] = i;
                        if (i < hi) {
                            int32_t nk1 = floordiv_i32(c1[i], div1);
                            sk1[s_i] = nk1;
                            slim1[s_i] = ((int64_t)nk1 + 1) * div1;
                        } else {
                            active--;
                        }
                    }
                    runs[nr].k1 = min_k1;
                    runs[nr].rep = rep;
                    runs[nr].start = pt_start;
                    runs[nr].end = pt_o;
                    runs[nr].mn0 = mn0;
                    runs[nr].mx0 = mx0;
                    runs[nr].mn1 = mn1;
                    runs[nr].mx1 = mx1;
                    nr++;
                }
            }
        } else {
            if (m > fb_cap) {
                int64_t nc = fb_cap > 0 ? (int64_t)fb_cap * 2 : 4096;
                if (nc < m) nc = m;
                if (nc > n) nc = n;
                fb_k1 = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
                fb_ord = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
                fb_tmp = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
                if (!fb_k1 || !fb_ord || !fb_tmp) {
                    vn_arena_release(a, mark);
                    return VN_ENOMEM;
                }
                fb_cap = (int32_t)nc;
            }
            int32_t mn1 = INT32_MAX, mx1 = INT32_MIN;
            for (int32_t j = 0; j < m; j++) {
                int32_t k1 = floordiv_i32(c1[p_lo + j], div1);
                fb_k1[j] = k1;
                fb_ord[j] = j;
                if (k1 < mn1) mn1 = k1;
                if (k1 > mx1) mx1 = k1;
            }
            int32_t *ord;
            sort_local_by_key(fb_k1, fb_ord, fb_tmp, m, mn1, mx1, &ord);
            int32_t j = 0;
            while (j < m) {
                int32_t k1 = fb_k1[ord[j]];
                int32_t j0 = j;
                int32_t rep = p_lo + ord[j];
                int32_t mn0_r = INT32_MAX, mx0_r = INT32_MIN, mn1_r = INT32_MAX, mx1_r = INT32_MIN;
                do {
                    int32_t id = p_lo + ord[j];
                    root[id] = rep;
                    int32_t v0 = c0[id], v1 = c1[id];
                    pt[j].c0 = v0;
                    pt[j].c1 = v1;
                    if (v0 < mn0_r) mn0_r = v0;
                    if (v0 > mx0_r) mx0_r = v0;
                    if (v1 < mn1_r) mn1_r = v1;
                    if (v1 > mx1_r) mx1_r = v1;
                    j++;
                } while (j < m && fb_k1[ord[j]] == k1);
                runs[nr].k1 = k1;
                runs[nr].rep = rep;
                runs[nr].start = j0;
                runs[nr].end = j;
                runs[nr].mn0 = mn0_r;
                runs[nr].mx0 = mx0_r;
                runs[nr].mn1 = mn1_r;
                runs[nr].mx1 = mx1_r;
                nr++;
            }
        }
        cur->n_runs = nr;

        for (int32_t u = 0; u + 1 < nr; u++) {
            if ((int64_t)runs[u + 1].k1 == (int64_t)runs[u].k1 + 1 &&
                (int64_t)runs[u + 1].mn1 - (int64_t)runs[u].mx1 <= r1) {
                uf_union32(root, runs[u].rep, runs[u + 1].rep);
            }
        }

        if (has_prev && (int64_t)k0 == (int64_t)prev->k0 + 1) {
            const cl_run2 *pr = prev->runs;
            const cl_pt2 *pp = prev->pt;
            int32_t pnr = prev->n_runs;
            int32_t vp = 0;
            for (int32_t u = 0; u < pnr; u++) {
                const cl_run2 *ru = &pr[u];
                int64_t uk1_lo = (int64_t)ru->k1 - 1;
                int64_t uk1_hi = (int64_t)ru->k1 + 1;
                while (vp < nr && (int64_t)runs[vp].k1 < uk1_lo) vp++;
                for (int32_t v = vp; v < nr && (int64_t)runs[v].k1 <= uk1_hi; v++) {
                    const cl_run2 *rv = &runs[v];
                    if ((int64_t)rv->mn0 - (int64_t)ru->mx0 > r0) continue;
                    int32_t ra = uf_find32(root, ru->rep);
                    int32_t rb = uf_find32(root, rv->rep);
                    if (ra == rb) continue;
                    if (rv->k1 == ru->k1) {
                        uf_union32_roots(root, ra, rb);
                        continue;
                    }
                    if (rv->k1 > ru->k1) {
                        if ((int64_t)rv->mn1 - (int64_t)ru->mx1 > r1) continue;
                    } else {
                        if ((int64_t)ru->mn1 - (int64_t)rv->mx1 > r1) continue;
                    }
                    if (ru->end - ru->start == 1 && rv->end - rv->start == 1) {
                        uf_union32_roots(root, ra, rb);
                        continue;
                    }
                    int linked = 0;
                    for (int32_t ja = ru->start; ja < ru->end && !linked; ja++) {
                        int64_t a0 = pp[ja].c0, a1 = pp[ja].c1;
                        for (int32_t jb = rv->start; jb < rv->end; jb++) {
                            if ((int64_t)pt[jb].c0 - a0 > r0) continue;
                            int64_t d1 = (int64_t)pt[jb].c1 - a1;
                            if (d1 < -r1 || d1 > r1) continue;
                            uf_union32_roots(root, ra, rb);
                            linked = 1;
                            break;
                        }
                    }
                }
            }
        }

        cl_slice2 *sw = prev;
        prev = cur;
        cur = sw;
        has_prev = 1;
        p_lo = p_hi;
    }

    vn_arena_release(a, mark);
    return VN_OK;
}

/* ------------------------------------------------------------------------------------------------ 3D fast 3x3x3 bitmask */
/* Exact 27-bit cell mask for rad = (2, 2, 2): bit (dc0 * 9 + dc1 * 3 + dc2) in 0..26. */
#define M3_L0_0 0x00001FFu
#define M3_L0_1 (M3_L0_0 << 9)
#define M3_L0_2 (M3_L0_0 << 18)
#define M3_L1_0 0x01C0E07u
#define M3_L1_1 (M3_L1_0 << 3)
#define M3_L1_2 (M3_L1_0 << 6)
#define M3_L2_0 0x1249249u
#define M3_L2_1 (M3_L2_0 << 1)
#define M3_L2_2 (M3_L2_0 << 2)

static inline uint32_t m3_r0_pos(uint32_t m) {
    uint32_t t2 = (m & M3_L0_2) >> 18;
    uint32_t t1 = (m & M3_L0_1) >> 9;
    return (t1 | t2) | (t2 << 9);
}

static inline uint32_t m3_r0_neg(uint32_t m) {
    uint32_t t0 = m & M3_L0_0;
    uint32_t t1 = m & M3_L0_1;
    return (t0 << 9) | (t0 << 18) | (t1 << 9);
}

static inline uint32_t m3_r0_smear(uint32_t m) {
    uint32_t t = (m & M3_L0_0) | ((m & M3_L0_1) >> 9) | ((m & M3_L0_2) >> 18);
    return t | (t << 9) | (t << 18);
}

static inline uint32_t m3_r1_pos(uint32_t m) {
    uint32_t t2 = (m & M3_L1_2) >> 6;
    uint32_t t1 = (m & M3_L1_1) >> 3;
    return (t1 | t2) | (t2 << 3);
}

static inline uint32_t m3_r1_neg(uint32_t m) {
    uint32_t t0 = m & M3_L1_0;
    uint32_t t1 = m & M3_L1_1;
    return (t0 << 3) | (t0 << 6) | (t1 << 3);
}

static inline uint32_t m3_r1_smear(uint32_t m) {
    uint32_t t = (m & M3_L1_0) | ((m & M3_L1_1) >> 3) | ((m & M3_L1_2) >> 6);
    return t | (t << 3) | (t << 6);
}

static inline uint32_t m3_r2_pos(uint32_t m) {
    uint32_t t2 = (m & M3_L2_2) >> 2;
    uint32_t t1 = (m & M3_L2_1) >> 1;
    return (t1 | t2) | (t2 << 1);
}

static inline uint32_t m3_r2_neg(uint32_t m) {
    uint32_t t0 = m & M3_L2_0;
    uint32_t t1 = m & M3_L2_1;
    return (t0 << 1) | (t0 << 2) | (t1 << 1);
}

static inline uint32_t m3_r2_smear(uint32_t m) {
    uint32_t t = (m & M3_L2_0) | ((m & M3_L2_1) >> 1) | ((m & M3_L2_2) >> 2);
    return t | (t << 1) | (t << 2);
}

static inline int m3_same01_r2_pos(uint32_t um, uint32_t vm) {
    /* o0 = 0, o1 = 0, o2 = +1: collapse both onto 3-bit dc2 mask! */
    uint32_t u = um | (um >> 9) | (um >> 18);
    u = (u | (u >> 3) | (u >> 6)) & 7u;
    uint32_t v = vm | (vm >> 9) | (vm >> 18);
    v = (v | (v >> 3) | (v >> 6)) & 7u;
    return ((((u >> 1) | (u >> 2)) & v) != 0u);
}

typedef struct {
    int32_t k2;
    int32_t rep;
    uint32_t mask;
} cl_run3m;

typedef struct {
    int32_t lo, hi;
} cl_span;

typedef struct {
    cl_run3m *runs;
    cl_span *row;   /* direct-indexed [0 .. W1 - 1], empty has lo == hi == 0 */
    int32_t *act;   /* active k1 indices (1 .. span_k1 + 1) */
    int32_t cap;
    int32_t n_runs;
    int32_t n_act;
    int32_t k0;
} cl_slice3m;

static int slice3m_ensure_runs(vn_arena *a, cl_slice3m *sl, int32_t need, int32_t max_n) {
    if (need <= sl->cap) return 1;
    int64_t nc = sl->cap > 0 ? (int64_t)sl->cap * 2 : 4096;
    if (nc < need) nc = need;
    if (nc > max_n) nc = max_n;
    cl_run3m *runs = vn_arena_alloc(a, (size_t)nc * sizeof *runs, 0);
    if (!runs) return 0;
    sl->runs = runs;
    sl->cap = (int32_t)nc;
    return 1;
}

static inline void link_rows3m_same_k0(const cl_run3m *runs, int32_t u_lo, int32_t u_hi, int32_t v_lo, int32_t v_hi,
                                       int32_t *root) {
    /* o0 = 0, o1 = +1: u has k1, v has k1 + 1. */
    if (u_hi - u_lo == 1 && v_hi - v_lo == 1) {
        int64_t dk2 = (int64_t)runs[v_lo].k2 - (int64_t)runs[u_lo].k2;
        if (dk2 < -1 || dk2 > 1) return;
        uint32_t um = m3_r1_pos(m3_r0_smear(runs[u_lo].mask));
        if (!um) return;
        uint32_t reach = (dk2 == 0) ? m3_r2_smear(um) : (dk2 > 0 ? m3_r2_pos(um) : m3_r2_neg(um));
        if (reach & runs[v_lo].mask) uf_union32(root, runs[u_lo].rep, runs[v_lo].rep);
        return;
    }
    int32_t vp = v_lo;
    for (int32_t u = u_lo; u < u_hi; u++) {
        uint32_t um = m3_r1_pos(m3_r0_smear(runs[u].mask));
        if (!um) continue;
        int32_t urep = runs[u].rep;
        int64_t uk2_lo = (int64_t)runs[u].k2 - 1;
        int64_t uk2_hi = (int64_t)runs[u].k2 + 1;
        while (vp < v_hi && (int64_t)runs[vp].k2 < uk2_lo) vp++;
        for (int32_t v = vp; v < v_hi && (int64_t)runs[v].k2 <= uk2_hi; v++) {
            uint32_t reach;
            if (runs[v].k2 == runs[u].k2) reach = m3_r2_smear(um);
            else if (runs[v].k2 > runs[u].k2) reach = m3_r2_pos(um);
            else reach = m3_r2_neg(um);
            if (reach & runs[v].mask) uf_union32(root, urep, runs[v].rep);
        }
    }
}

static inline void link_rows3m_adj_k0(const cl_run3m *pr, int32_t u_lo, int32_t u_hi, const cl_run3m *cr, int32_t v_lo,
                                      int32_t v_hi, int o1, int32_t *root) {
    /* u in prev (k0), v in cur (k0 + 1), o1 = k1(v) - k1(u) in {-1, 0, +1}. */
    if (u_hi - u_lo == 1 && v_hi - v_lo == 1) {
        int64_t dk2 = (int64_t)cr[v_lo].k2 - (int64_t)pr[u_lo].k2;
        if (dk2 < -1 || dk2 > 1) return;
        uint32_t r0 = m3_r0_pos(pr[u_lo].mask);
        if (!r0) return;
        uint32_t r01 = (o1 == 0) ? m3_r1_smear(r0) : (o1 > 0 ? m3_r1_pos(r0) : m3_r1_neg(r0));
        if (!r01) return;
        uint32_t reach = (dk2 == 0) ? m3_r2_smear(r01) : (dk2 > 0 ? m3_r2_pos(r01) : m3_r2_neg(r01));
        if (reach & cr[v_lo].mask) uf_union32(root, pr[u_lo].rep, cr[v_lo].rep);
        return;
    }
    int32_t vp = v_lo;
    for (int32_t u = u_lo; u < u_hi; u++) {
        uint32_t r0 = m3_r0_pos(pr[u].mask);
        if (!r0) continue;
        uint32_t r01 = (o1 == 0) ? m3_r1_smear(r0) : (o1 > 0 ? m3_r1_pos(r0) : m3_r1_neg(r0));
        if (!r01) continue;
        int32_t urep = pr[u].rep;
        int64_t uk2_lo = (int64_t)pr[u].k2 - 1;
        int64_t uk2_hi = (int64_t)pr[u].k2 + 1;
        while (vp < v_hi && (int64_t)cr[vp].k2 < uk2_lo) vp++;
        for (int32_t v = vp; v < v_hi && (int64_t)cr[v].k2 <= uk2_hi; v++) {
            uint32_t reach;
            if (cr[v].k2 == pr[u].k2) reach = m3_r2_smear(r01);
            else if (cr[v].k2 > pr[u].k2) reach = m3_r2_pos(r01);
            else reach = m3_r2_neg(r01);
            if (reach & cr[v].mask) uf_union32(root, urep, cr[v].rep);
        }
    }
}

typedef struct {
    uint32_t mask;
    int32_t rep;
} cl_cell3;

static inline void link_3d_dense_tri(const cl_cell3 *pcell, int32_t pb, uint32_t r01, int32_t cr, int32_t *root) {
    uint32_t p0 = pcell[pb - 1].mask;
    uint32_t p1 = pcell[pb].mask;
    uint32_t p2 = pcell[pb + 1].mask;
    if (p0 | p1 | p2) {
        if (m3_r2_smear(r01) & p1) uf_union32(root, pcell[pb].rep, cr);
        if (m3_r2_neg(r01) & p0) uf_union32(root, pcell[pb - 1].rep, cr);
        if (m3_r2_pos(r01) & p2) uf_union32(root, pcell[pb + 1].rep, cr);
    }
}

/* Direct-indexed 2D (k1, k2) 27-bit bitmask 3D streaming clusterer for rad=(2,2,2), (span_k1+1)*(span_k2+1) <= 16384.
 * Interleaved 8-byte {mask, rep} cells halve L1/L2 misses and keep registers spill-free. */
static VN_NOINLINE vn_status cluster_3d_dense3(const vn_survivors *s, int32_t n, int32_t k1_min, int32_t span_k1,
                                               int32_t k2_min, int32_t span_k2, vn_arena *a, int32_t *root) {
    const int32_t *c0 = s->t.c[0];
    const int32_t *c1 = s->t.c[1];
    const int32_t *c2 = s->t.c[2];
    size_t mark = vn_arena_mark(a);
    int32_t W1 = span_k1 + 3;
    int32_t W2 = span_k2 + 3;
    int32_t G = W1 * W2;
    int32_t max_act = (span_k1 + 1) * (span_k2 + 1) + 1;

    cl_cell3 *cell_a = vn_arena_alloc(a, (size_t)G * sizeof(cl_cell3), 0);
    cl_cell3 *cell_b = vn_arena_alloc(a, (size_t)G * sizeof(cl_cell3), 0);
    int32_t *act_a = vn_arena_alloc(a, (size_t)max_act * sizeof(int32_t), 0);
    int32_t *act_b = vn_arena_alloc(a, (size_t)max_act * sizeof(int32_t), 0);
    if (!cell_a || !cell_b || !act_a || !act_b) {
        vn_arena_release(a, mark);
        return VN_ENOMEM;
    }
    memset(cell_a, 0, (size_t)G * sizeof(cl_cell3));
    memset(cell_b, 0, (size_t)G * sizeof(cl_cell3));

    cl_cell3 *pcell = cell_a, *ccell = cell_b;
    int32_t *pact = act_a, *cact = act_b;
    int32_t pnr = 0;
    int32_t prev_k0 = 0;
    int has_prev = 0;
    const uint32_t c1_base_u = (uint32_t)((int64_t)k1_min * 3);
    const uint32_t c2_base_u = (uint32_t)((int64_t)k2_min * 3);

    int32_t p_lo = 0;
    while (p_lo < n) {
        int32_t k0 = floordiv3_i32(c0[p_lo]);
        int64_t c0_base = (int64_t)k0 * 3;
        uint32_t c0_base_u = (uint32_t)c0_base;
        int64_t lim0 = c0_base + 3;
        int32_t p_hi = upper_bound_i32_ge(c0, p_lo + 1, n, lim0);

        int32_t nr = 0;
        for (int32_t i = p_lo; i < p_hi; i++) {
            uint32_t dc0 = (uint32_t)c0[i] - c0_base_u;
            uint32_t d1 = (uint32_t)c1[i] - c1_base_u;
            uint32_t k1_rel = (d1 * 43691u) >> 17;
            uint32_t dc1 = d1 - k1_rel * 3u;
            uint32_t d2 = (uint32_t)c2[i] - c2_base_u;
            uint32_t k2_rel = (d2 * 43691u) >> 17;
            uint32_t dc2 = d2 - k2_rel * 3u;
            int32_t idx = (int32_t)((k1_rel + 1u) * (uint32_t)W2 + (k2_rel + 1u));
            uint32_t bit = 1u << (dc0 * 9u + dc1 * 3u + dc2);
            uint32_t old = ccell[idx].mask;
            int32_t rep = (old == 0u) ? i : ccell[idx].rep;
            ccell[idx].mask = old | bit;
            ccell[idx].rep = rep;
            root[i] = rep;
            cact[nr] = idx;
            nr += (old == 0u);
        }

        int adj = has_prev && ((int64_t)k0 == (int64_t)prev_k0 + 1);
        if (adj) {
            for (int32_t j = 0; j < nr; j++) {
                int32_t idx = cact[j];
                uint32_t cm = ccell[idx].mask;
                int32_t cr = ccell[idx].rep;
                uint32_t m_r = ccell[idx + 1].mask;
                if (m_r && m3_same01_r2_pos(cm, m_r)) uf_union32(root, cr, ccell[idx + 1].rep);
                int32_t nxt_row = idx + W2;
                if (ccell[nxt_row - 1].mask | ccell[nxt_row].mask | ccell[nxt_row + 1].mask) {
                    uint32_t r01 = m3_r1_pos(m3_r0_smear(cm));
                    if (r01) link_3d_dense_tri(ccell, nxt_row, r01, cr, root);
                }
                uint32_t r0 = m3_r0_neg(cm);
                if (r0) {
                    link_3d_dense_tri(pcell, idx, m3_r1_smear(r0), cr, root);
                    uint32_t r01n = m3_r1_neg(r0);
                    if (r01n) link_3d_dense_tri(pcell, idx - W2, r01n, cr, root);
                    uint32_t r01p = m3_r1_pos(r0);
                    if (r01p) link_3d_dense_tri(pcell, idx + W2, r01p, cr, root);
                }
            }
        } else {
            for (int32_t j = 0; j < nr; j++) {
                int32_t idx = cact[j];
                uint32_t cm = ccell[idx].mask;
                int32_t cr = ccell[idx].rep;
                uint32_t m_r = ccell[idx + 1].mask;
                if (m_r && m3_same01_r2_pos(cm, m_r)) uf_union32(root, cr, ccell[idx + 1].rep);
                int32_t nxt_row = idx + W2;
                if (ccell[nxt_row - 1].mask | ccell[nxt_row].mask | ccell[nxt_row + 1].mask) {
                    uint32_t r01 = m3_r1_pos(m3_r0_smear(cm));
                    if (r01) link_3d_dense_tri(ccell, nxt_row, r01, cr, root);
                }
            }
        }

        for (int32_t j = 0; j < pnr; j++) pcell[pact[j]].mask = 0u;
        cl_cell3 *swc = pcell; pcell = ccell; ccell = swc;
        int32_t *swa = pact; pact = cact; cact = swa;
        pnr = nr;
        prev_k0 = k0;
        has_prev = 1;
        p_lo = p_hi;
    }

    vn_arena_release(a, mark);
    return VN_OK;
}

/* Direct-indexed k1 + 27-bit bitmask 3D streaming clusterer for rad=(2,2,2), span_k1 <= 32768. */
static VN_NOINLINE vn_status cluster_3d_fast3(const vn_survivors *s, int32_t n, int32_t k1_min, int32_t span_k1,
                                              int32_t k2_min, int64_t span_k2, vn_arena *a, int32_t *root) {
    const int32_t *c0 = s->t.c[0];
    const int32_t *c1 = s->t.c[1];
    const int32_t *c2 = s->t.c[2];
    size_t mark = vn_arena_mark(a);
    int32_t W1 = span_k1 + 3; /* padded: valid k in 1 .. span_k1 + 1 */
    int32_t init_cap = n < 4096 ? n : 4096;

    cl_slice3m sl_a = {0}, sl_b = {0};
    sl_a.row = vn_arena_alloc(a, (size_t)W1 * sizeof(cl_span), 0);
    sl_b.row = vn_arena_alloc(a, (size_t)W1 * sizeof(cl_span), 0);
    sl_a.act = vn_arena_alloc(a, (size_t)(span_k1 + 1) * sizeof(int32_t), 0);
    sl_b.act = vn_arena_alloc(a, (size_t)(span_k1 + 1) * sizeof(int32_t), 0);
    int32_t *k1_head = vn_arena_alloc(a, (size_t)W1 * sizeof(int32_t), 0);
    if (!sl_a.row || !sl_b.row || !sl_a.act || !sl_b.act || !k1_head ||
        !slice3m_ensure_runs(a, &sl_a, init_cap, n) || !slice3m_ensure_runs(a, &sl_b, init_cap, n)) {
        vn_arena_release(a, mark);
        return VN_ENOMEM;
    }
    memset(sl_a.row, 0, (size_t)W1 * sizeof(cl_span));
    memset(sl_b.row, 0, (size_t)W1 * sizeof(cl_span));
    memset(k1_head, -1, (size_t)W1 * sizeof(int32_t));

    int32_t sc_cap = init_cap;
    int32_t *pt_next = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    int32_t *pt_k2 = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    uint32_t *pt_bit = vn_arena_alloc(a, (size_t)sc_cap * sizeof(uint32_t), 0);
    int32_t *r_loc = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    int32_t *r_k2 = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    int32_t *r_ord = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    int32_t *r_tmp = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    if (!pt_next || !pt_k2 || !pt_bit || !r_loc || !r_k2 || !r_ord || !r_tmp) {
        vn_arena_release(a, mark);
        return VN_ENOMEM;
    }

    cl_slice3m *prev = &sl_a, *cur = &sl_b;
    int has_prev = 0;
    int32_t p_lo = 0;

    while (p_lo < n) {
        int32_t k0 = floordiv3_i32(c0[p_lo]);
        int64_t c0_base = (int64_t)k0 * 3;
        int64_t lim0 = c0_base + 3;
        int32_t p_hi = upper_bound_i32_ge(c0, p_lo + 1, n, lim0);
        int32_t m = p_hi - p_lo;

        if (!slice3m_ensure_runs(a, cur, m, n)) {
            vn_arena_release(a, mark);
            return VN_ENOMEM;
        }
        if (m > sc_cap) {
            int64_t nc = (int64_t)sc_cap * 2;
            if (nc < m) nc = m;
            if (nc > n) nc = n;
            pt_next = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            pt_k2 = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            pt_bit = vn_arena_alloc(a, (size_t)nc * sizeof(uint32_t), 0);
            r_loc = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            r_k2 = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            r_ord = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            r_tmp = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            if (!pt_next || !pt_k2 || !pt_bit || !r_loc || !r_k2 || !r_ord || !r_tmp) {
                vn_arena_release(a, mark);
                return VN_ENOMEM;
            }
            sc_cap = (int32_t)nc;
        }

        /* Scatter in reverse index order so each k1 linked list is in strictly ascending index order! */
        int32_t *cact = cur->act;
        int32_t n_act = 0;
        const uint32_t c0_base_u = (uint32_t)c0_base;
        const int fast_d12 = (span_k1 <= 16383 && span_k2 >= 0 && span_k2 <= 16383);
        const uint32_t c1_base_u = (uint32_t)((int64_t)k1_min * 3);
        const uint32_t c2_base_u = (uint32_t)((int64_t)k2_min * 3);
        if (fast_d12) {
            for (int32_t j = m - 1; j >= 0; j--) {
                int32_t id = p_lo + j;
                uint32_t dc0 = (uint32_t)c0[id] - c0_base_u;
                uint32_t d1 = (uint32_t)c1[id] - c1_base_u;
                uint32_t k1_rel = (d1 * 43691u) >> 17;
                uint32_t dc1 = d1 - k1_rel * 3u;
                uint32_t d2 = (uint32_t)c2[id] - c2_base_u;
                uint32_t k2_rel = (d2 * 43691u) >> 17;
                uint32_t dc2 = d2 - k2_rel * 3u;
                int32_t k = (int32_t)k1_rel + 1;
                pt_k2[j] = (int32_t)k2_rel;
                pt_bit[j] = 1u << (dc0 * 9u + dc1 * 3u + dc2);
                int32_t h = k1_head[k];
                if (h < 0) cact[n_act++] = k;
                pt_next[j] = h;
                k1_head[k] = j;
            }
        } else {
            for (int32_t j = m - 1; j >= 0; j--) {
                int32_t id = p_lo + j;
                uint32_t dc0 = (uint32_t)c0[id] - c0_base_u;
                int32_t v1 = c1[id];
                int32_t k1 = floordiv3_i32(v1);
                int32_t dc1 = (int32_t)((int64_t)v1 - (int64_t)k1 * 3);
                int32_t v2 = c2[id];
                int32_t k2 = floordiv3_i32(v2);
                int32_t dc2 = (int32_t)((int64_t)v2 - (int64_t)k2 * 3);
                int32_t k = (k1 - k1_min) + 1;
                pt_k2[j] = k2;
                pt_bit[j] = 1u << (dc0 * 9u + (uint32_t)dc1 * 3u + (uint32_t)dc2);
                int32_t h = k1_head[k];
                if (h < 0) cact[n_act++] = k;
                pt_next[j] = h;
                k1_head[k] = j;
            }
        }

        cl_run3m *runs = cur->runs;
        cl_span *crow = cur->row;
        int32_t nr = 0;
        for (int32_t a_i = 0; a_i < n_act; a_i++) {
            int32_t k = cact[a_i];
            int32_t head = k1_head[k];
            k1_head[k] = -1; /* reset immediately for next slice */
            int32_t r_lo = nr;
            int32_t nxt = pt_next[head];
            if (nxt < 0) {
                /* Singleton k1-row fast path (>70% of rows in sparse 3D). */
                int32_t id = p_lo + head;
                root[id] = id;
                runs[nr].k2 = pt_k2[head];
                runs[nr].rep = id;
                runs[nr].mask = pt_bit[head];
                nr++;
            } else {
                int32_t rm = 0;
                int32_t mn2 = INT32_MAX, mx2 = INT32_MIN;
                int sorted = 1;
                int32_t pk2 = INT32_MIN;
                for (int32_t q = head; q >= 0; q = pt_next[q]) {
                    int32_t k2 = pt_k2[q];
                    r_loc[rm] = q;
                    r_k2[rm] = k2;
                    if (k2 < pk2) sorted = 0;
                    pk2 = k2;
                    if (k2 < mn2) mn2 = k2;
                    if (k2 > mx2) mx2 = k2;
                    rm++;
                }
                if (sorted) {
                    int32_t q = 0;
                    while (q < rm) {
                        int32_t k2 = r_k2[q];
                        int32_t rep = p_lo + r_loc[q];
                        uint32_t mask = 0u;
                        do {
                            int32_t loc = r_loc[q];
                            root[p_lo + loc] = rep;
                            mask |= pt_bit[loc];
                            q++;
                        } while (q < rm && r_k2[q] == k2);
                        runs[nr].k2 = k2;
                        runs[nr].rep = rep;
                        runs[nr].mask = mask;
                        nr++;
                    }
                } else {
                    for (int32_t q = 0; q < rm; q++) r_ord[q] = q;
                    int32_t *ord;
                    sort_local_by_key(r_k2, r_ord, r_tmp, rm, mn2, mx2, &ord);
                    int32_t q = 0;
                    while (q < rm) {
                        int32_t k2 = r_k2[ord[q]];
                        int32_t rep = p_lo + r_loc[ord[q]]; /* stable sort over ascending r_loc => min idx */
                        uint32_t mask = 0u;
                        do {
                            int32_t loc = r_loc[ord[q]];
                            root[p_lo + loc] = rep;
                            mask |= pt_bit[loc];
                            q++;
                        } while (q < rm && r_k2[ord[q]] == k2);
                        runs[nr].k2 = k2;
                        runs[nr].rep = rep;
                        runs[nr].mask = mask;
                        nr++;
                    }
                }
            }
            crow[k].lo = r_lo;
            crow[k].hi = nr;
        }
        cur->k0 = k0;
        cur->n_runs = nr;
        cur->n_act = n_act;

        /* 1. Link within cur slice (same k1: o2=+1; adjacent k1+1: O(1) lookup). */
        for (int32_t a_i = 0; a_i < n_act; a_i++) {
            int32_t k = cact[a_i];
            int32_t rlo = crow[k].lo, rhi = crow[k].hi;
            for (int32_t u = rlo; u + 1 < rhi; u++) {
                if ((int64_t)runs[u + 1].k2 == (int64_t)runs[u].k2 + 1 &&
                    m3_same01_r2_pos(runs[u].mask, runs[u + 1].mask)) {
                    uf_union32(root, runs[u].rep, runs[u + 1].rep);
                }
            }
            cl_span nxt_row = crow[k + 1];
            if (nxt_row.hi > nxt_row.lo) {
                link_rows3m_same_k0(runs, rlo, rhi, nxt_row.lo, nxt_row.hi, root);
            }
        }

        /* 2. Link prev -> cur when k0_cur == k0_prev + 1 (O(1) k1 lookup in cur->row!). */
        if (has_prev && (int64_t)k0 == (int64_t)prev->k0 + 1) {
            const cl_run3m *pruns = prev->runs;
            const cl_span *prow = prev->row;
            const int32_t *pact = prev->act;
            int32_t pn_act = prev->n_act;
            for (int32_t a_i = 0; a_i < pn_act; a_i++) {
                int32_t k = pact[a_i];
                int32_t ulo = prow[k].lo, uhi = prow[k].hi;
                cl_span r0s = crow[k];
                if (r0s.hi > r0s.lo) link_rows3m_adj_k0(pruns, ulo, uhi, runs, r0s.lo, r0s.hi, 0, root);
                cl_span rms = crow[k - 1];
                if (rms.hi > rms.lo) link_rows3m_adj_k0(pruns, ulo, uhi, runs, rms.lo, rms.hi, -1, root);
                cl_span rps = crow[k + 1];
                if (rps.hi > rps.lo) link_rows3m_adj_k0(pruns, ulo, uhi, runs, rps.lo, rps.hi, 1, root);
            }
        }

        /* Clear prev->row in O(prev->n_act) before swapping. */
        if (has_prev) {
            cl_span *prow = prev->row;
            const int32_t *pact = prev->act;
            for (int32_t a_i = 0; a_i < prev->n_act; a_i++) {
                prow[pact[a_i]].lo = 0;
                prow[pact[a_i]].hi = 0;
            }
        }

        cl_slice3m *sw = prev;
        prev = cur;
        cur = sw;
        has_prev = 1;
        p_lo = p_hi;
    }

    vn_arena_release(a, mark);
    return VN_OK;
}

/* ------------------------------------------------------------------------------------------------ 3D general streaming */
typedef struct {
    int32_t c0, c1, c2;
} cl_pt3;

typedef struct {
    int32_t k1, k2;
    int32_t rep;
    int32_t start, end;
    int32_t mn0, mx0;
    int32_t mn1, mx1;
    int32_t mn2, mx2;
} cl_run3;

typedef struct {
    int32_t k1;
    int32_t lo, hi;
} cl_k1row;

typedef struct {
    cl_pt3 *pt;
    cl_run3 *runs;
    cl_k1row *rows;
    int32_t cap;
    int32_t n_runs;
    int32_t n_rows;
    int32_t k0;
} cl_slice3;

static int slice3_ensure(vn_arena *a, cl_slice3 *sl, int32_t need, int32_t max_n) {
    if (need <= sl->cap) return 1;
    int64_t nc = sl->cap > 0 ? (int64_t)sl->cap * 2 : 4096;
    if (nc < need) nc = need;
    if (nc > max_n) nc = max_n;
    cl_pt3 *pt = vn_arena_alloc(a, (size_t)nc * sizeof *pt, 0);
    cl_run3 *runs = vn_arena_alloc(a, (size_t)nc * sizeof *runs, 0);
    cl_k1row *rows = vn_arena_alloc(a, (size_t)nc * sizeof *rows, 0);
    if (!pt || !runs || !rows) return 0;
    sl->pt = pt;
    sl->runs = runs;
    sl->rows = rows;
    sl->cap = (int32_t)nc;
    return 1;
}

static int emit_k1_row3(const int32_t *c0, const int32_t *c1, const int32_t *c2, int64_t div2, int32_t k1,
                        const int32_t *ridx, int32_t rm, int32_t *rk2, int32_t *rord, int32_t *rtmp,
                        int32_t *root, cl_pt3 *pt, cl_run3 *runs, int32_t *io_pt, int32_t *io_nr) {
    int32_t pt_o = *io_pt;
    int32_t nr = *io_nr;
    if (rm == 1) {
        int32_t id = ridx[0];
        int32_t v0 = c0[id], v1 = c1[id], v2 = c2[id];
        root[id] = id;
        pt[pt_o].c0 = v0;
        pt[pt_o].c1 = v1;
        pt[pt_o].c2 = v2;
        runs[nr].k1 = k1;
        runs[nr].k2 = floordiv_i32(v2, div2);
        runs[nr].rep = id;
        runs[nr].start = pt_o;
        runs[nr].end = pt_o + 1;
        runs[nr].mn0 = runs[nr].mx0 = v0;
        runs[nr].mn1 = runs[nr].mx1 = v1;
        runs[nr].mn2 = runs[nr].mx2 = v2;
        *io_pt = pt_o + 1;
        *io_nr = nr + 1;
        return 1;
    }
    int32_t mn2 = INT32_MAX, mx2 = INT32_MIN;
    int sorted = 1;
    int32_t prev_k2 = INT32_MIN;
    for (int32_t j = 0; j < rm; j++) {
        int32_t k2 = floordiv_i32(c2[ridx[j]], div2);
        rk2[j] = k2;
        if (k2 < prev_k2) sorted = 0;
        prev_k2 = k2;
        if (k2 < mn2) mn2 = k2;
        if (k2 > mx2) mx2 = k2;
    }
    if (sorted) {
        int32_t j = 0;
        while (j < rm) {
            int32_t k2 = rk2[j];
            int32_t rep = ridx[j];
            int32_t pt_start = pt_o;
            int32_t mn0_r = INT32_MAX, mx0_r = INT32_MIN;
            int32_t mn1_r = INT32_MAX, mx1_r = INT32_MIN;
            int32_t mn2_r = INT32_MAX, mx2_r = INT32_MIN;
            do {
                int32_t id = ridx[j];
                root[id] = rep;
                int32_t v0 = c0[id], v1 = c1[id], v2 = c2[id];
                pt[pt_o].c0 = v0;
                pt[pt_o].c1 = v1;
                pt[pt_o].c2 = v2;
                pt_o++;
                if (v0 < mn0_r) mn0_r = v0;
                if (v0 > mx0_r) mx0_r = v0;
                if (v1 < mn1_r) mn1_r = v1;
                if (v1 > mx1_r) mx1_r = v1;
                if (v2 < mn2_r) mn2_r = v2;
                if (v2 > mx2_r) mx2_r = v2;
                j++;
            } while (j < rm && rk2[j] == k2);
            runs[nr].k1 = k1;
            runs[nr].k2 = k2;
            runs[nr].rep = rep;
            runs[nr].start = pt_start;
            runs[nr].end = pt_o;
            runs[nr].mn0 = mn0_r;
            runs[nr].mx0 = mx0_r;
            runs[nr].mn1 = mn1_r;
            runs[nr].mx1 = mx1_r;
            runs[nr].mn2 = mn2_r;
            runs[nr].mx2 = mx2_r;
            nr++;
        }
    } else {
        for (int32_t j = 0; j < rm; j++) rord[j] = j;
        int32_t *ord;
        sort_local_by_key(rk2, rord, rtmp, rm, mn2, mx2, &ord);
        int32_t j = 0;
        while (j < rm) {
            int32_t k2 = rk2[ord[j]];
            int32_t rep = ridx[ord[j]];
            int32_t pt_start = pt_o;
            int32_t mn0_r = INT32_MAX, mx0_r = INT32_MIN;
            int32_t mn1_r = INT32_MAX, mx1_r = INT32_MIN;
            int32_t mn2_r = INT32_MAX, mx2_r = INT32_MIN;
            do {
                int32_t id = ridx[ord[j]];
                root[id] = rep;
                int32_t v0 = c0[id], v1 = c1[id], v2 = c2[id];
                pt[pt_o].c0 = v0;
                pt[pt_o].c1 = v1;
                pt[pt_o].c2 = v2;
                pt_o++;
                if (v0 < mn0_r) mn0_r = v0;
                if (v0 > mx0_r) mx0_r = v0;
                if (v1 < mn1_r) mn1_r = v1;
                if (v1 > mx1_r) mx1_r = v1;
                if (v2 < mn2_r) mn2_r = v2;
                if (v2 > mx2_r) mx2_r = v2;
                j++;
            } while (j < rm && rk2[ord[j]] == k2);
            runs[nr].k1 = k1;
            runs[nr].k2 = k2;
            runs[nr].rep = rep;
            runs[nr].start = pt_start;
            runs[nr].end = pt_o;
            runs[nr].mn0 = mn0_r;
            runs[nr].mx0 = mx0_r;
            runs[nr].mn1 = mn1_r;
            runs[nr].mx1 = mx1_r;
            runs[nr].mn2 = mn2_r;
            runs[nr].mx2 = mx2_r;
            nr++;
        }
    }
    *io_pt = pt_o;
    *io_nr = nr;
    return 1;
}

static inline void link_rows3_same_k0(const cl_run3 *runs, const cl_pt3 *pt, int32_t u_lo, int32_t u_hi,
                                      int32_t v_lo, int32_t v_hi, int64_t r1, int64_t r2, int32_t *root) {
    int32_t vp = v_lo;
    for (int32_t u = u_lo; u < u_hi; u++) {
        const cl_run3 *ru = &runs[u];
        int64_t uk2_lo = (int64_t)ru->k2 - 1;
        int64_t uk2_hi = (int64_t)ru->k2 + 1;
        while (vp < v_hi && (int64_t)runs[vp].k2 < uk2_lo) vp++;
        for (int32_t v = vp; v < v_hi && (int64_t)runs[v].k2 <= uk2_hi; v++) {
            const cl_run3 *rv = &runs[v];
            if ((int64_t)rv->mn1 - (int64_t)ru->mx1 > r1) continue;
            int32_t ra = uf_find32(root, ru->rep);
            int32_t rb = uf_find32(root, rv->rep);
            if (ra == rb) continue;
            if (rv->k2 == ru->k2) {
                uf_union32_roots(root, ra, rb);
                continue;
            }
            if (rv->k2 > ru->k2) {
                if ((int64_t)rv->mn2 - (int64_t)ru->mx2 > r2) continue;
            } else {
                if ((int64_t)ru->mn2 - (int64_t)rv->mx2 > r2) continue;
            }
            if (ru->end - ru->start == 1 && rv->end - rv->start == 1) {
                uf_union32_roots(root, ra, rb);
                continue;
            }
            int linked = 0;
            for (int32_t ja = ru->start; ja < ru->end && !linked; ja++) {
                int64_t a1 = pt[ja].c1, a2 = pt[ja].c2;
                for (int32_t jb = rv->start; jb < rv->end; jb++) {
                    if ((int64_t)pt[jb].c1 - a1 > r1) continue;
                    int64_t d2 = (int64_t)pt[jb].c2 - a2;
                    if (d2 < -r2 || d2 > r2) continue;
                    uf_union32_roots(root, ra, rb);
                    linked = 1;
                    break;
                }
            }
        }
    }
}

static inline void link_rows3_adj_k0(const cl_run3 *pr, const cl_pt3 *pp, int32_t u_lo, int32_t u_hi,
                                     const cl_run3 *cr, const cl_pt3 *cp, int32_t v_lo, int32_t v_hi,
                                     int o1, int64_t r0, int64_t r1, int64_t r2, int32_t *root) {
    int32_t vp = v_lo;
    for (int32_t u = u_lo; u < u_hi; u++) {
        const cl_run3 *ru = &pr[u];
        int64_t uk2_lo = (int64_t)ru->k2 - 1;
        int64_t uk2_hi = (int64_t)ru->k2 + 1;
        while (vp < v_hi && (int64_t)cr[vp].k2 < uk2_lo) vp++;
        for (int32_t v = vp; v < v_hi && (int64_t)cr[v].k2 <= uk2_hi; v++) {
            const cl_run3 *rv = &cr[v];
            if ((int64_t)rv->mn0 - (int64_t)ru->mx0 > r0) continue;
            if (o1 > 0 && (int64_t)rv->mn1 - (int64_t)ru->mx1 > r1) continue;
            if (o1 < 0 && (int64_t)ru->mn1 - (int64_t)rv->mx1 > r1) continue;
            int32_t ra = uf_find32(root, ru->rep);
            int32_t rb = uf_find32(root, rv->rep);
            if (ra == rb) continue;
            int o2 = (rv->k2 > ru->k2) ? 1 : ((rv->k2 < ru->k2) ? -1 : 0);
            if (o2 > 0 && (int64_t)rv->mn2 - (int64_t)ru->mx2 > r2) continue;
            if (o2 < 0 && (int64_t)ru->mn2 - (int64_t)rv->mx2 > r2) continue;
            if ((o1 == 0 && o2 == 0) || (ru->end - ru->start == 1 && rv->end - rv->start == 1)) {
                uf_union32_roots(root, ra, rb);
                continue;
            }
            int linked = 0;
            for (int32_t ja = ru->start; ja < ru->end && !linked; ja++) {
                int64_t a0 = pp[ja].c0, a1 = pp[ja].c1, a2 = pp[ja].c2;
                for (int32_t jb = rv->start; jb < rv->end; jb++) {
                    if ((int64_t)cp[jb].c0 - a0 > r0) continue;
                    if (o1 != 0) {
                        int64_t d1 = (int64_t)cp[jb].c1 - a1;
                        if (d1 < -r1 || d1 > r1) continue;
                    }
                    if (o2 != 0) {
                        int64_t d2 = (int64_t)cp[jb].c2 - a2;
                        if (d2 < -r2 || d2 > r2) continue;
                    }
                    uf_union32_roots(root, ra, rb);
                    linked = 1;
                    break;
                }
            }
        }
    }
}

static VN_NOINLINE vn_status cluster_3d_i32(const vn_survivors *s, int32_t n, int64_t r0, int64_t r1, int64_t r2,
                                            vn_arena *a, int32_t *root) {
    const int32_t *c0 = s->t.c[0];
    const int32_t *c1 = s->t.c[1];
    const int32_t *c2 = s->t.c[2];
    const int64_t div0 = r0 + 1;
    const int64_t div1 = r1 + 1;
    const int64_t div2 = r2 + 1;
    size_t mark = vn_arena_mark(a);

    cl_slice3 sl_a = {0}, sl_b = {0};
    int32_t init_cap = n < 4096 ? n : 4096;
    if (!slice3_ensure(a, &sl_a, init_cap, n) || !slice3_ensure(a, &sl_b, init_cap, n)) {
        vn_arena_release(a, mark);
        return VN_ENOMEM;
    }
    int32_t sc_cap = init_cap;
    int32_t *sc_ridx = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    int32_t *sc_k1 = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    int32_t *sc_k2 = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    int32_t *sc_ord = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    int32_t *sc_tmp = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    if (!sc_ridx || !sc_k1 || !sc_k2 || !sc_ord || !sc_tmp) {
        vn_arena_release(a, mark);
        return VN_ENOMEM;
    }

    cl_slice3 *prev = &sl_a, *cur = &sl_b;
    int has_prev = 0;
    int32_t p_lo = 0;

    while (p_lo < n) {
        int32_t k0 = floordiv_i32(c0[p_lo], div0);
        int64_t lim0 = ((int64_t)k0 + 1) * div0;
        int32_t p_hi = upper_bound_i32_ge(c0, p_lo + 1, n, lim0);
        int32_t m = p_hi - p_lo;

        if (!slice3_ensure(a, cur, m, n)) {
            vn_arena_release(a, mark);
            return VN_ENOMEM;
        }
        if (m > sc_cap) {
            int64_t nc = (int64_t)sc_cap * 2;
            if (nc < m) nc = m;
            if (nc > n) nc = n;
            sc_ridx = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            sc_k1 = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            sc_k2 = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            sc_ord = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            sc_tmp = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            if (!sc_ridx || !sc_k1 || !sc_k2 || !sc_ord || !sc_tmp) {
                vn_arena_release(a, mark);
                return VN_ENOMEM;
            }
            sc_cap = (int32_t)nc;
        }
        cur->k0 = k0;
        cl_pt3 *pt = cur->pt;
        cl_run3 *runs = cur->runs;
        cl_k1row *rows = cur->rows;
        int32_t pt_o = 0, nr = 0, nrows = 0;

        if (m == 1) {
            int32_t v0 = c0[p_lo], v1 = c1[p_lo], v2 = c2[p_lo];
            int32_t k1 = floordiv_i32(v1, div1);
            root[p_lo] = p_lo;
            pt[0].c0 = v0;
            pt[0].c1 = v1;
            pt[0].c2 = v2;
            runs[0].k1 = k1;
            runs[0].k2 = floordiv_i32(v2, div2);
            runs[0].rep = p_lo;
            runs[0].start = 0;
            runs[0].end = 1;
            runs[0].mn0 = runs[0].mx0 = v0;
            runs[0].mn1 = runs[0].mx1 = v1;
            runs[0].mn2 = runs[0].mx2 = v2;
            rows[0].k1 = k1;
            rows[0].lo = 0;
            rows[0].hi = 1;
            nr = 1;
            nrows = 1;
        } else if (div0 <= 4) {
            int32_t pos[4], shi[4], sk1[4];
            int64_t slim1[4];
            int n_seg = 0;
            int32_t q = p_lo;
            while (q < p_hi) {
                int32_t qe = const_run_end(c0, q, p_hi);
                pos[n_seg] = q;
                shi[n_seg] = qe;
                int32_t k1_0 = floordiv_i32(c1[q], div1);
                sk1[n_seg] = k1_0;
                slim1[n_seg] = ((int64_t)k1_0 + 1) * div1;
                n_seg++;
                q = qe;
            }
            int active = n_seg;
            while (active > 0) {
                int32_t min_k1 = INT32_MAX;
                for (int s_i = 0; s_i < n_seg; s_i++)
                    if (pos[s_i] < shi[s_i] && sk1[s_i] < min_k1) min_k1 = sk1[s_i];
                int32_t rm = 0;
                for (int s_i = 0; s_i < n_seg; s_i++) {
                    int32_t i = pos[s_i];
                    int32_t hi = shi[s_i];
                    if (i >= hi || sk1[s_i] != min_k1) continue;
                    int64_t lim1 = slim1[s_i];
                    do {
                        sc_ridx[rm++] = i;
                        i++;
                    } while (i < hi && (int64_t)c1[i] < lim1);
                    pos[s_i] = i;
                    if (i < hi) {
                        int32_t nk1 = floordiv_i32(c1[i], div1);
                        sk1[s_i] = nk1;
                        slim1[s_i] = ((int64_t)nk1 + 1) * div1;
                    } else {
                        active--;
                    }
                }
                int32_t r_lo = nr;
                emit_k1_row3(c0, c1, c2, div2, min_k1, sc_ridx, rm, sc_k2, sc_ord, sc_tmp, root, pt, runs, &pt_o, &nr);
                rows[nrows].k1 = min_k1;
                rows[nrows].lo = r_lo;
                rows[nrows].hi = nr;
                nrows++;
            }
        } else {
            int32_t mn1 = INT32_MAX, mx1 = INT32_MIN, mn2 = INT32_MAX, mx2 = INT32_MIN;
            for (int32_t j = 0; j < m; j++) {
                int32_t id = p_lo + j;
                int32_t k1 = floordiv_i32(c1[id], div1);
                int32_t k2 = floordiv_i32(c2[id], div2);
                sc_k1[j] = k1;
                sc_k2[j] = k2;
                sc_ord[j] = j;
                if (k1 < mn1) mn1 = k1;
                if (k1 > mx1) mx1 = k1;
                if (k2 < mn2) mn2 = k2;
                if (k2 > mx2) mx2 = k2;
            }
            int32_t *ord1, *ord2;
            sort_local_by_key(sc_k2, sc_ord, sc_tmp, m, mn2, mx2, &ord1);
            int32_t *tmp2 = (ord1 == sc_ord) ? sc_tmp : sc_ord;
            sort_local_by_key(sc_k1, ord1, tmp2, m, mn1, mx1, &ord2);
            int32_t j = 0;
            while (j < m) {
                int32_t k1 = sc_k1[ord2[j]];
                int32_t r_lo = nr;
                while (j < m && sc_k1[ord2[j]] == k1) {
                    int32_t k2 = sc_k2[ord2[j]];
                    int32_t rep = p_lo + ord2[j];
                    int32_t pt_start = pt_o;
                    int32_t mn0_r = INT32_MAX, mx0_r = INT32_MIN;
                    int32_t mn1_r = INT32_MAX, mx1_r = INT32_MIN;
                    int32_t mn2_r = INT32_MAX, mx2_r = INT32_MIN;
                    do {
                        int32_t id = p_lo + ord2[j];
                        root[id] = rep;
                        int32_t v0 = c0[id], v1 = c1[id], v2 = c2[id];
                        pt[pt_o].c0 = v0;
                        pt[pt_o].c1 = v1;
                        pt[pt_o].c2 = v2;
                        pt_o++;
                        if (v0 < mn0_r) mn0_r = v0;
                        if (v0 > mx0_r) mx0_r = v0;
                        if (v1 < mn1_r) mn1_r = v1;
                        if (v1 > mx1_r) mx1_r = v1;
                        if (v2 < mn2_r) mn2_r = v2;
                        if (v2 > mx2_r) mx2_r = v2;
                        j++;
                    } while (j < m && sc_k1[ord2[j]] == k1 && sc_k2[ord2[j]] == k2);
                    runs[nr].k1 = k1;
                    runs[nr].k2 = k2;
                    runs[nr].rep = rep;
                    runs[nr].start = pt_start;
                    runs[nr].end = pt_o;
                    runs[nr].mn0 = mn0_r;
                    runs[nr].mx0 = mx0_r;
                    runs[nr].mn1 = mn1_r;
                    runs[nr].mx1 = mx1_r;
                    runs[nr].mn2 = mn2_r;
                    runs[nr].mx2 = mx2_r;
                    nr++;
                }
                rows[nrows].k1 = k1;
                rows[nrows].lo = r_lo;
                rows[nrows].hi = nr;
                nrows++;
            }
        }
        cur->n_runs = nr;
        cur->n_rows = nrows;

        for (int32_t a_i = 0; a_i < nrows; a_i++) {
            int32_t rlo = rows[a_i].lo, rhi = rows[a_i].hi;
            for (int32_t u = rlo; u + 1 < rhi; u++) {
                if ((int64_t)runs[u + 1].k2 == (int64_t)runs[u].k2 + 1 &&
                    (int64_t)runs[u + 1].mn2 - (int64_t)runs[u].mx2 <= r2) {
                    uf_union32(root, runs[u].rep, runs[u + 1].rep);
                }
            }
            if (a_i + 1 < nrows && (int64_t)rows[a_i + 1].k1 == (int64_t)rows[a_i].k1 + 1) {
                link_rows3_same_k0(runs, pt, rlo, rhi, rows[a_i + 1].lo, rows[a_i + 1].hi, r1, r2, root);
            }
        }

        if (has_prev && (int64_t)k0 == (int64_t)prev->k0 + 1) {
            const cl_k1row *prows = prev->rows;
            int32_t pnrows = prev->n_rows;
            int32_t bp = 0;
            for (int32_t a_i = 0; a_i < pnrows; a_i++) {
                int64_t uk1_lo = (int64_t)prows[a_i].k1 - 1;
                int64_t uk1_hi = (int64_t)prows[a_i].k1 + 1;
                while (bp < nrows && (int64_t)rows[bp].k1 < uk1_lo) bp++;
                for (int32_t b_i = bp; b_i < nrows && (int64_t)rows[b_i].k1 <= uk1_hi; b_i++) {
                    int o1 = (rows[b_i].k1 > prows[a_i].k1) ? 1 : ((rows[b_i].k1 < prows[a_i].k1) ? -1 : 0);
                    link_rows3_adj_k0(prev->runs, prev->pt, prows[a_i].lo, prows[a_i].hi,
                                      runs, pt, rows[b_i].lo, rows[b_i].hi, o1, r0, r1, r2, root);
                }
            }
        }

        cl_slice3 *sw = prev;
        prev = cur;
        cur = sw;
        has_prev = 1;
        p_lo = p_hi;
    }

    vn_arena_release(a, mark);
    return VN_OK;
}

/* ------------------------------------------------------------------------------------------------ 4D streaming cluster */
typedef struct {
    int32_t c0, c1, c2, c3;
} cl_pt4;

typedef struct {
    int32_t k1, k2, k3;
    int32_t rep;
    int32_t start, end;
} cl_run4;

typedef struct {
    cl_pt4 *pt;
    cl_run4 *runs;
    cl_k1row *rows;
    int32_t cap;
    int32_t n_runs;
    int32_t n_rows;
    int32_t k0;
} cl_slice4;

static int slice4_ensure(vn_arena *a, cl_slice4 *sl, int32_t need, int32_t max_n) {
    if (need <= sl->cap) return 1;
    int64_t nc = sl->cap > 0 ? (int64_t)sl->cap * 2 : 4096;
    if (nc < need) nc = need;
    if (nc > max_n) nc = max_n;
    cl_pt4 *pt = vn_arena_alloc(a, (size_t)nc * sizeof *pt, 0);
    cl_run4 *runs = vn_arena_alloc(a, (size_t)nc * sizeof *runs, 0);
    cl_k1row *rows = vn_arena_alloc(a, (size_t)nc * sizeof *rows, 0);
    if (!pt || !runs || !rows) return 0;
    sl->pt = pt;
    sl->runs = runs;
    sl->rows = rows;
    sl->cap = (int32_t)nc;
    return 1;
}

static inline void link_run4_pair(const cl_run4 *ru, const cl_pt4 *pp, const cl_run4 *rv, const cl_pt4 *cp,
                                  int64_t r0, int64_t r1, int64_t r2, int64_t r3, int32_t *root) {
    int32_t ra = uf_find32(root, ru->rep);
    int32_t rb = uf_find32(root, rv->rep);
    if (ra == rb) return;
    for (int32_t ja = ru->start; ja < ru->end; ja++) {
        int64_t a0 = pp[ja].c0, a1 = pp[ja].c1, a2 = pp[ja].c2, a3 = pp[ja].c3;
        for (int32_t jb = rv->start; jb < rv->end; jb++) {
            int64_t d0 = (int64_t)cp[jb].c0 - a0;
            if (d0 < -r0 || d0 > r0) continue;
            int64_t d1 = (int64_t)cp[jb].c1 - a1;
            if (d1 < -r1 || d1 > r1) continue;
            int64_t d2 = (int64_t)cp[jb].c2 - a2;
            if (d2 < -r2 || d2 > r2) continue;
            int64_t d3 = (int64_t)cp[jb].c3 - a3;
            if (d3 < -r3 || d3 > r3) continue;
            uf_union32_roots(root, ra, rb);
            return;
        }
    }
}

static void link_rows4(const cl_run4 *pr, const cl_pt4 *pp, int32_t u_lo, int32_t u_hi,
                       const cl_run4 *cr, const cl_pt4 *cp, int32_t v_lo, int32_t v_hi, int same_row,
                       int64_t r0, int64_t r1, int64_t r2, int64_t r3, int32_t *root) {
    int32_t u = u_lo;
    int32_t v_scan = v_lo;
    while (u < u_hi) {
        int32_t uk2 = pr[u].k2;
        int32_t u_end = u + 1;
        while (u_end < u_hi && pr[u_end].k2 == uk2) u_end++;
        if (same_row) {
            for (int32_t ui = u; ui + 1 < u_end; ui++) {
                if ((int64_t)pr[ui + 1].k3 == (int64_t)pr[ui].k3 + 1)
                    link_run4_pair(&pr[ui], pp, &pr[ui + 1], pp, r0, r1, r2, r3, root);
            }
            if (u_end < u_hi && (int64_t)pr[u_end].k2 == (int64_t)uk2 + 1) {
                int32_t v_lo2 = u_end, v_hi2 = u_end + 1;
                while (v_hi2 < u_hi && pr[v_hi2].k2 == pr[v_lo2].k2) v_hi2++;
                int32_t vp = v_lo2;
                for (int32_t ui = u; ui < u_end; ui++) {
                    int64_t k3_lo = (int64_t)pr[ui].k3 - 1, k3_hi = (int64_t)pr[ui].k3 + 1;
                    while (vp < v_hi2 && (int64_t)pr[vp].k3 < k3_lo) vp++;
                    for (int32_t vi = vp; vi < v_hi2 && (int64_t)pr[vi].k3 <= k3_hi; vi++)
                        link_run4_pair(&pr[ui], pp, &pr[vi], pp, r0, r1, r2, r3, root);
                }
            }
        } else {
            int64_t k2_lo = (int64_t)uk2 - 1, k2_hi = (int64_t)uk2 + 1;
            while (v_scan < v_hi && (int64_t)cr[v_scan].k2 < k2_lo) v_scan++;
            int32_t v = v_scan;
            while (v < v_hi && (int64_t)cr[v].k2 <= k2_hi) {
                int32_t vk2 = cr[v].k2;
                int32_t v_end = v + 1;
                while (v_end < v_hi && cr[v_end].k2 == vk2) v_end++;
                int32_t vp = v;
                for (int32_t ui = u; ui < u_end; ui++) {
                    int64_t k3_lo = (int64_t)pr[ui].k3 - 1, k3_hi = (int64_t)pr[ui].k3 + 1;
                    while (vp < v_end && (int64_t)cr[vp].k3 < k3_lo) vp++;
                    for (int32_t vi = vp; vi < v_end && (int64_t)cr[vi].k3 <= k3_hi; vi++)
                        link_run4_pair(&pr[ui], pp, &cr[vi], cp, r0, r1, r2, r3, root);
                }
                v = v_end;
            }
        }
        u = u_end;
    }
}

static VN_NOINLINE vn_status cluster_4d_i32(const vn_survivors *s, int32_t n, int64_t r0, int64_t r1, int64_t r2,
                                            int64_t r3, vn_arena *a, int32_t *root) {
    const int32_t *c0 = s->t.c[0], *c1 = s->t.c[1], *c2 = s->t.c[2], *c3 = s->t.c[3];
    const int64_t div0 = r0 + 1, div1 = r1 + 1, div2 = r2 + 1, div3 = r3 + 1;
    size_t mark = vn_arena_mark(a);

    cl_slice4 sl_a = {0}, sl_b = {0};
    int32_t init_cap = n < 4096 ? n : 4096;
    if (!slice4_ensure(a, &sl_a, init_cap, n) || !slice4_ensure(a, &sl_b, init_cap, n)) {
        vn_arena_release(a, mark);
        return VN_ENOMEM;
    }
    int32_t sc_cap = init_cap;
    int32_t *sc_k1 = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    int32_t *sc_k2 = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    int32_t *sc_k3 = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    int32_t *sc_ord = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    int32_t *sc_tmp = vn_arena_alloc(a, (size_t)sc_cap * sizeof(int32_t), 0);
    if (!sc_k1 || !sc_k2 || !sc_k3 || !sc_ord || !sc_tmp) {
        vn_arena_release(a, mark);
        return VN_ENOMEM;
    }

    cl_slice4 *prev = &sl_a, *cur = &sl_b;
    int has_prev = 0;
    int32_t p_lo = 0;
    while (p_lo < n) {
        int32_t k0 = floordiv_i32(c0[p_lo], div0);
        int64_t lim0 = ((int64_t)k0 + 1) * div0;
        int32_t p_hi = upper_bound_i32_ge(c0, p_lo + 1, n, lim0);
        int32_t m = p_hi - p_lo;

        if (!slice4_ensure(a, cur, m, n)) {
            vn_arena_release(a, mark);
            return VN_ENOMEM;
        }
        if (m > sc_cap) {
            int64_t nc = (int64_t)sc_cap * 2;
            if (nc < m) nc = m;
            if (nc > n) nc = n;
            sc_k1 = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            sc_k2 = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            sc_k3 = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            sc_ord = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            sc_tmp = vn_arena_alloc(a, (size_t)nc * sizeof(int32_t), 0);
            if (!sc_k1 || !sc_k2 || !sc_k3 || !sc_ord || !sc_tmp) {
                vn_arena_release(a, mark);
                return VN_ENOMEM;
            }
            sc_cap = (int32_t)nc;
        }
        cur->k0 = k0;
        int32_t mn1 = INT32_MAX, mx1 = INT32_MIN;
        int32_t mn2 = INT32_MAX, mx2 = INT32_MIN;
        int32_t mn3 = INT32_MAX, mx3 = INT32_MIN;
        for (int32_t j = 0; j < m; j++) {
            int32_t id = p_lo + j;
            int32_t k1 = floordiv_i32(c1[id], div1);
            int32_t k2 = floordiv_i32(c2[id], div2);
            int32_t k3 = floordiv_i32(c3[id], div3);
            sc_k1[j] = k1; sc_k2[j] = k2; sc_k3[j] = k3;
            sc_ord[j] = j;
            if (k1 < mn1) mn1 = k1;
            if (k1 > mx1) mx1 = k1;
            if (k2 < mn2) mn2 = k2;
            if (k2 > mx2) mx2 = k2;
            if (k3 < mn3) mn3 = k3;
            if (k3 > mx3) mx3 = k3;
        }
        int32_t *o3, *o2, *o1;
        sort_local_by_key(sc_k3, sc_ord, sc_tmp, m, mn3, mx3, &o3);
        sort_local_by_key(sc_k2, o3, (o3 == sc_ord ? sc_tmp : sc_ord), m, mn2, mx2, &o2);
        sort_local_by_key(sc_k1, o2, (o2 == sc_ord ? sc_tmp : sc_ord), m, mn1, mx1, &o1);

        cl_pt4 *pt = cur->pt;
        cl_run4 *runs = cur->runs;
        cl_k1row *rows = cur->rows;
        int32_t pt_o = 0, nr = 0, nrows = 0;
        int32_t j = 0;
        while (j < m) {
            int32_t k1 = sc_k1[o1[j]];
            int32_t r_lo = nr;
            while (j < m && sc_k1[o1[j]] == k1) {
                int32_t k2 = sc_k2[o1[j]], k3 = sc_k3[o1[j]];
                int32_t rep = p_lo + o1[j];
                int32_t pt_start = pt_o;
                do {
                    int32_t id = p_lo + o1[j];
                    root[id] = rep;
                    pt[pt_o].c0 = c0[id];
                    pt[pt_o].c1 = c1[id];
                    pt[pt_o].c2 = c2[id];
                    pt[pt_o].c3 = c3[id];
                    pt_o++;
                    j++;
                } while (j < m && sc_k1[o1[j]] == k1 && sc_k2[o1[j]] == k2 && sc_k3[o1[j]] == k3);
                runs[nr].k1 = k1;
                runs[nr].k2 = k2;
                runs[nr].k3 = k3;
                runs[nr].rep = rep;
                runs[nr].start = pt_start;
                runs[nr].end = pt_o;
                nr++;
            }
            rows[nrows].k1 = k1;
            rows[nrows].lo = r_lo;
            rows[nrows].hi = nr;
            nrows++;
        }
        cur->n_runs = nr;
        cur->n_rows = nrows;

        for (int32_t a_i = 0; a_i < nrows; a_i++) {
            link_rows4(runs, pt, rows[a_i].lo, rows[a_i].hi, runs, pt, rows[a_i].lo, rows[a_i].hi, 1,
                       r0, r1, r2, r3, root);
            if (a_i + 1 < nrows && (int64_t)rows[a_i + 1].k1 == (int64_t)rows[a_i].k1 + 1) {
                link_rows4(runs, pt, rows[a_i].lo, rows[a_i].hi, runs, pt, rows[a_i + 1].lo, rows[a_i + 1].hi, 0,
                           r0, r1, r2, r3, root);
            }
        }
        if (has_prev && (int64_t)k0 == (int64_t)prev->k0 + 1) {
            const cl_k1row *prows = prev->rows;
            int32_t pnrows = prev->n_rows;
            int32_t bp = 0;
            for (int32_t a_i = 0; a_i < pnrows; a_i++) {
                int64_t uk1_lo = (int64_t)prows[a_i].k1 - 1;
                int64_t uk1_hi = (int64_t)prows[a_i].k1 + 1;
                while (bp < nrows && (int64_t)rows[bp].k1 < uk1_lo) bp++;
                for (int32_t b_i = bp; b_i < nrows && (int64_t)rows[b_i].k1 <= uk1_hi; b_i++) {
                    link_rows4(prev->runs, prev->pt, prows[a_i].lo, prows[a_i].hi,
                               runs, pt, rows[b_i].lo, rows[b_i].hi, 0, r0, r1, r2, r3, root);
                }
            }
        }

        cl_slice4 *sw = prev;
        prev = cur;
        cur = sw;
        has_prev = 1;
        p_lo = p_hi;
    }

    vn_arena_release(a, mark);
    return VN_OK;
}

/* Streaming L1-resident clustering for n <= INT32_MAX (s is sorted by c[0..3]).
 * On return, root[i] <= i for every i in [0, n), ready for single-pass compression. */
static vn_status cluster_i32(const vn_survivors *s, const int32_t rad[VN_NDIM], const int32_t mn[3],
                             const int32_t mx[3], vn_arena *a, int32_t *root) {
    int32_t n = (int32_t)s->t.n;
    const int64_t r0 = rad[0], r1 = rad[1], r2 = rad[2], r3 = rad[3];
    int32_t k1_mn = floordiv_i32(mn[0], r1 + 1), k1_mx = floordiv_i32(mx[0], r1 + 1);
    int32_t k2_mn = floordiv_i32(mn[1], r2 + 1), k2_mx = floordiv_i32(mx[1], r2 + 1);
    int32_t k3_mn = floordiv_i32(mn[2], r3 + 1), k3_mx = floordiv_i32(mx[2], r3 + 1);
    int act1 = (k1_mn != k1_mx);
    int act2 = (k2_mn != k2_mx);
    int act3 = (k3_mn != k3_mx);

    if (!act1 && !act2 && !act3) {
        const int32_t *c0 = s->t.c[0];
        root[0] = 0;
        for (int32_t i = 1; i < n; i++)
            root[i] = ((int64_t)c0[i] - (int64_t)c0[i - 1] <= r0) ? root[i - 1] : i;
        return VN_OK;
    }
    int64_t span_k1 = (int64_t)k1_mx - (int64_t)k1_mn;
    if (!act2 && !act3) {
        if (r0 == 2 && r1 == 2 && span_k1 >= 0 && span_k1 <= 16384)
            return cluster_2d_fast3(s, n, k1_mn, (int32_t)span_k1, a, root);
        return cluster_2d_i32(s, n, r0, r1, a, root);
    }
    if (!act3) {
        int64_t span_k2 = (int64_t)k2_mx - (int64_t)k2_mn;
        if (r0 == 2 && r1 == 2 && r2 == 2 && span_k1 >= 0 && span_k2 >= 0) {
            if (span_k1 <= 16383 && span_k2 <= 16383 && (span_k1 + 1) * (span_k2 + 1) <= 16384)
                return cluster_3d_dense3(s, n, k1_mn, (int32_t)span_k1, k2_mn, (int32_t)span_k2, a, root);
            if (span_k1 <= 32768)
                return cluster_3d_fast3(s, n, k1_mn, (int32_t)span_k1, k2_mn, span_k2, a, root);
        }
        return cluster_3d_i32(s, n, r0, r1, r2, a, root);
    }
    return cluster_4d_i32(s, n, r0, r1, r2, r3, a, root);
}

/* ------------------------------------------------------------------------------------------------ i64 fallback (> INT32_MAX) */
typedef struct {
    const vn_survivors *s;
    const int64_t *cell[VN_NDIM];
} cell_ctx;

static int cell_cmp(const void *ctx, int64_t a, int64_t b) {
    const cell_ctx *c = ctx;
    for (int d = 0; d < VN_NDIM; d++)
        if (c->cell[d][a] != c->cell[d][b]) return c->cell[d][a] < c->cell[d][b] ? -1 : 1;
    return a < b ? -1 : (a > b);
}

static uint64_t hash4(const int64_t k[VN_NDIM]) {
    uint64_t h = 0x9E3779B97F4A7C15ull;
    for (int d = 0; d < VN_NDIM; d++) {
        h ^= (uint64_t)k[d] + 0x9E3779B97F4A7C15ull + (h << 6) + (h >> 2);
        h *= 0xBF58476D1CE4E5B9ull;
    }
    return h ^ (h >> 31);
}

static void radix_pass_i64(const int64_t *keys, const int64_t *src, int64_t *dst, int64_t n, int64_t base,
                           unsigned shift) {
    size_t cnt[2048];
    memset(cnt, 0, sizeof cnt);
    for (int64_t i = 0; i < n; i++) {
        uint32_t k = (uint32_t)(keys[src[i]] - base);
        cnt[(k >> shift) & 2047u]++;
    }
    size_t sum = 0;
    for (int b = 0; b < 2048; b++) {
        size_t c = cnt[b];
        cnt[b] = sum;
        sum += c;
    }
    for (int64_t i = 0; i < n; i++) {
        int64_t id = src[i];
        uint32_t k = (uint32_t)(keys[id] - base);
        dst[cnt[(k >> shift) & 2047u]++] = id;
    }
}

static vn_status cluster_i64(const vn_survivors *s, const int32_t rad[VN_NDIM], vn_arena *a, int64_t *root,
                             int64_t *n_clusters) {
    int64_t n = s->t.n;
    if (n <= 0) {
        if (n_clusters) *n_clusters = 0;
        return VN_OK;
    }
    size_t mark = vn_arena_mark(a);
    int64_t *cell[VN_NDIM];
    for (int d = 0; d < VN_NDIM; d++) cell[d] = vn_arena_alloc(a, (size_t)n * 8, 0);
    int64_t *ord = vn_arena_alloc(a, (size_t)n * 8, 0), *tmp = vn_arena_alloc(a, (size_t)n * 8, 0);
    int64_t hsz = 1;
    while (hsz < 2 * n) hsz <<= 1;
    int64_t *hkey = vn_arena_alloc(a, (size_t)hsz * 8, 0);
    if (!cell[0] || !cell[1] || !cell[2] || !cell[3] || !ord || !tmp || !hkey) {
        vn_arena_release(a, mark);
        return VN_ENOMEM;
    }
    int64_t mn_c[VN_NDIM], mx_c[VN_NDIM];
    for (int64_t i = 0; i < n; i++) {
        root[i] = i;
        ord[i] = i;
        for (int d = 0; d < VN_NDIM; d++) {
            int64_t v = floordiv(s->t.c[d][i], (int64_t)rad[d] + 1);
            cell[d][i] = v;
            if (i == 0) {
                mn_c[d] = mx_c[d] = v;
            } else {
                if (v < mn_c[d]) mn_c[d] = v;
                if (v > mx_c[d]) mx_c[d] = v;
            }
        }
    }
    int use_radix = n > 64;
    for (int d = 0; d < VN_NDIM; d++)
        if ((uint64_t)(mx_c[d] - mn_c[d]) > (uint64_t)UINT32_MAX) use_radix = 0;
    if (use_radix) {
        int64_t *src = ord, *dst = tmp;
        for (int d = VN_NDIM - 1; d >= 0; d--) {
            uint32_t span = (uint32_t)(mx_c[d] - mn_c[d]);
            if (span == 0u) continue;
            for (unsigned sh = 0; sh < 32 && (span >> sh) != 0u; sh += 11) {
                radix_pass_i64(cell[d], src, dst, n, mn_c[d], sh);
                int64_t *sw = src;
                src = dst;
                dst = sw;
            }
        }
        if (src != ord) memcpy(ord, src, (size_t)n * sizeof *ord);
    } else {
        cell_ctx cc = {s, {cell[0], cell[1], cell[2], cell[3]}};
        msort(cell_cmp, &cc, ord, tmp, n);
    }
    for (int64_t h = 0; h < hsz; h++) hkey[h] = -1;
    for (int64_t j = 0; j < n; j++) {
        int64_t i = ord[j];
        if (j > 0) {
            int64_t q = ord[j - 1], same = 1;
            for (int d = 0; d < VN_NDIM; d++) same &= cell[d][q] == cell[d][i];
            if (same) continue;
        }
        int64_t k[VN_NDIM] = {cell[0][i], cell[1][i], cell[2][i], cell[3][i]};
        uint64_t h = hash4(k) & (uint64_t)(hsz - 1);
        while (hkey[h] >= 0) h = (h + 1) & (uint64_t)(hsz - 1);
        hkey[h] = j;
    }
    int lo_o[VN_NDIM], hi_o[VN_NDIM];
    for (int d = 0; d < VN_NDIM; d++) {
        lo_o[d] = (mn_c[d] == mx_c[d]) ? 0 : -1;
        hi_o[d] = (mn_c[d] == mx_c[d]) ? 0 : 1;
    }
    uint64_t hmask = (uint64_t)(hsz - 1);
    for (int64_t i = 0; i < n; i++) {
        int64_t ci0 = cell[0][i], ci1 = cell[1][i], ci2 = cell[2][i], ci3 = cell[3][i];
        int64_t k[VN_NDIM];
        for (int o3 = lo_o[3]; o3 <= hi_o[3]; o3++) {
            k[3] = ci3 + o3;
            for (int o2 = lo_o[2]; o2 <= hi_o[2]; o2++) {
                k[2] = ci2 + o2;
                for (int o1 = lo_o[1]; o1 <= hi_o[1]; o1++) {
                    k[1] = ci1 + o1;
                    for (int o0 = lo_o[0]; o0 <= hi_o[0]; o0++) {
                        k[0] = ci0 + o0;
                        uint64_t h = hash4(k) & hmask;
                        int64_t start = -1;
                        while (hkey[h] >= 0) {
                            int64_t q = ord[hkey[h]];
                            if (cell[0][q] == k[0] && cell[1][q] == k[1] && cell[2][q] == k[2] &&
                                cell[3][q] == k[3]) {
                                start = hkey[h];
                                break;
                            }
                            h = (h + 1) & hmask;
                        }
                        if (start < 0) continue;
                        for (int64_t j = start; j < n; j++) {
                            int64_t q = ord[j];
                            if (cell[0][q] != k[0] || cell[1][q] != k[1] || cell[2][q] != k[2] ||
                                cell[3][q] != k[3])
                                break;
                            if (q <= i) continue;
                            int near = 1;
                            for (int d = 0; d < VN_NDIM; d++) {
                                int64_t df = (int64_t)s->t.c[d][q] - (int64_t)s->t.c[d][i];
                                if (df < -rad[d] || df > rad[d]) {
                                    near = 0;
                                    break;
                                }
                            }
                            if (near) uf_union(root, i, q);
                        }
                    }
                }
            }
        }
    }
    int64_t nc = 0;
    for (int64_t i = 0; i < n; i++) root[i] = uf_find(root, i);
    for (int64_t i = 0; i < n; i++)
        if (root[i] == i) nc++;
    *n_clusters = nc;
    vn_arena_release(a, mark);
    return VN_OK;
}

/* ------------------------------------------------------------------------------------------------ select */
typedef struct {
    int32_t head;
    float hstat;
} cl_head_only;

typedef struct {
    int32_t root;
    int32_t head;
    int32_t size;
    float hstat;
} cl_info;

typedef struct {
    const vn_survivors *s;
    const int64_t *size;
    const int64_t *head;
} ovf_ctx;

static int loud_cmp(const void *ctx, int64_t a, int64_t b) {
    const vn_survivors *s = ctx;
    if (s->stat[a] != s->stat[b]) return s->stat[a] > s->stat[b] ? -1 : 1;
    return a < b ? -1 : (a > b);
}

static int loud_cmp32(const void *ctx, int32_t a, int32_t b) {
    const vn_survivors *s = ctx;
    if (s->stat[a] != s->stat[b]) return s->stat[a] > s->stat[b] ? -1 : 1;
    return a < b ? -1 : (a > b);
}

static int ovf_cl_cmp32(const void *ctx, int32_t a, int32_t b) {
    const cl_info *cl = ctx;
    if (cl[a].size != cl[b].size) return cl[a].size > cl[b].size ? -1 : 1;
    if (cl[a].hstat != cl[b].hstat) return cl[a].hstat > cl[b].hstat ? -1 : 1;
    return a < b ? -1 : (a > b);
}

static int ovf_cmp(const void *ctx, int64_t a, int64_t b) {
    const ovf_ctx *c = ctx;
    if (c->size[a] != c->size[b]) return c->size[a] > c->size[b] ? -1 : 1;
    float sa = c->s->stat[a], sb = c->s->stat[b];
    if (sa != sb) return sa > sb ? -1 : 1;
    return a < b ? -1 : (a > b);
}

static void compact_from(vn_survivors *s, const uint8_t *keep, int64_t start) {
    int64_t m = start, n = s->t.n;
    for (int64_t i = start; i < n; i++) {
        if (!keep[i]) continue;
        if (m != i) {
            for (int d = 0; d < VN_NDIM; d++) s->t.c[d][m] = s->t.c[d][i];
            for (int d = 0; d < VN_NPHYS; d++) s->t.lam[d][m] = s->t.lam[d][i];
            s->t.parent[m] = s->t.parent[i];
            s->t.shift_id[m] = s->t.shift_id[i];
            s->stat[m] = s->stat[i];
            if (s->flags) s->flags[m] = s->flags[i];
            if (s->cluster) s->cluster[m] = s->cluster[i];
            if (s->aux) s->aux[m] = s->aux[i];
        }
        m++;
    }
    s->t.n = m;
}

static vn_status select_apply_i64(const vn_select_spec *spec, const int32_t rad[VN_NDIM], vn_survivors *s,
                                  vn_arena *arena, vn_select_stats *loc, vn_counters *cnt) {
    vn_status ret = VN_OK;
    int64_t n = s->t.n;
    size_t nb = (size_t)(n > 0 ? n : 1);
    uint8_t *keep = vn_arena_alloc(arena, nb, 0);
    int64_t *idx = vn_arena_alloc(arena, nb * 8, 0), *tmp = vn_arena_alloc(arena, nb * 8, 0);
    void *sc = vn_arena_alloc(arena, nb * 8, 0);
    if (!keep || !idx || !tmp || !sc) return VN_ENOMEM;
    sort_with64(s, idx, tmp, sc);
    int64_t *root = idx;
    int64_t nc = 0;
    if (n > 0) {
        size_t m2 = vn_arena_mark(arena);
        vn_status cs = cluster_i64(s, rad, arena, root, &nc);
        vn_arena_release(arena, m2);
        if (cs != VN_OK) return cs;
    }
    loc->n_clusters = nc;
    int64_t *size = vn_arena_alloc(arena, nb * 8, 0), *head = vn_arena_alloc(arena, nb * 8, 0);
    int64_t *cid = vn_arena_alloc(arena, nb * 8, 0);
    if (!size || !head || !cid) return VN_ENOMEM;
    for (int64_t i = 0; i < n; i++) size[i] = 0;
    uint32_t next = 1;
    for (int64_t i = 0; i < n; i++) {
        int64_t r = root[i];
        if (r == i) {
            cid[i] = next++;
            head[i] = i;
        }
        size[r]++;
        if (s->stat[i] > s->stat[head[r]]) head[r] = i;
    }
    for (int64_t i = 0; i < n; i++) s->cluster[i] = (uint32_t)cid[root[i]];
    for (int64_t i = 0; i < n; i++)
        if (root[i] == i) s->flags[head[i]] |= VN_SF_CLUSTER_HEAD;
    for (int64_t i = 0; i < n; i++) keep[i] = 1;
    if (spec->cap_per_cluster > 0) {
        if (spec->overflow == VN_OVF_DECLARE) {
            int any_decl = 0;
            for (int64_t r = 0; r < n; r++) {
                if (root[r] != r || size[r] <= spec->cap_per_cluster) continue;
                loc->n_overflows++;
                s->flags[r] |= VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP;
                loc->n_declared += size[r];
                vn_count(cnt, VN_U_CAP_OVERFLOW, 1);
                any_decl = 1;
            }
            if (any_decl) {
                for (int64_t i = 0; i < n; i++)
                    if (s->flags[root[i]] & VN_SF_CAP_DECLARED)
                        s->flags[i] |= VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP;
            }
        } else if (spec->overflow == VN_OVF_DROP_LOWEST) {
            int any_ovf = 0;
            for (int64_t r = 0; r < n; r++)
                if (root[r] == r && size[r] > spec->cap_per_cluster) { any_ovf = 1; break; }
            if (any_ovf) {
                size_t ml = vn_arena_mark(arena);
                int64_t *cl_head = vn_arena_alloc(arena, nb * 8, 0);
                int64_t *cl_next = vn_arena_alloc(arena, nb * 8, 0);
                if (!cl_head || !cl_next) return VN_ENOMEM;
                for (int64_t i = 0; i < n; i++) cl_head[i] = -1;
                for (int64_t i = n - 1; i >= 0; i--) {
                    int64_t r = root[i];
                    cl_next[i] = cl_head[r];
                    cl_head[r] = i;
                }
                for (int64_t r = 0; r < n; r++) {
                    if (root[r] != r || size[r] <= spec->cap_per_cluster) continue;
                    loc->n_overflows++;
                    int64_t m = 0;
                    for (int64_t i = cl_head[r]; i >= 0; i = cl_next[i]) tmp[m++] = i;
                    msort(loud_cmp, s, tmp, sc, m);
                    for (int64_t j = spec->cap_per_cluster; j < m; j++) keep[tmp[j]] = 0;
                }
                vn_arena_release(arena, ml);
            }
        } else {
            for (int64_t r = 0; r < n; r++) {
                if (root[r] != r || size[r] <= spec->cap_per_cluster) continue;
                loc->n_overflows++;
                ret = VN_ECAP;
            }
        }
    }
    if (spec->cap_per_tile > 0 && ret == VN_OK) {
        int64_t live = 0;
        for (int64_t i = 0; i < n; i++) live += keep[i] && !(s->flags[i] & VN_SF_CAP_DECLARED);
        if (live > spec->cap_per_tile) {
            if (spec->overflow == VN_OVF_DECLARE) {
                int64_t m = 0;
                for (int64_t r = 0; r < n; r++)
                    if (root[r] == r && !(s->flags[r] & VN_SF_CAP_DECLARED)) tmp[m++] = r;
                size_t m5 = vn_arena_mark(arena);
                float *hstat = vn_arena_alloc(arena, nb * sizeof(float), 0);
                if (!hstat) return VN_ENOMEM;
                for (int64_t j = 0; j < m; j++) {
                    int64_t r = tmp[j];
                    hstat[r] = s->stat[head[r]];
                }
                vn_survivors heads = *s;
                heads.stat = hstat;
                ovf_ctx oc = {&heads, size, head};
                msort(ovf_cmp, &oc, tmp, sc, m);
                int any_decl = 0;
                for (int64_t j = 0; j < m && live > spec->cap_per_tile; j++) {
                    int64_t r = tmp[j];
                    s->flags[r] |= VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP;
                    live -= size[r];
                    loc->n_declared += size[r];
                    loc->n_overflows++;
                    vn_count(cnt, VN_U_CAP_OVERFLOW, 1);
                    any_decl = 1;
                }
                if (any_decl) {
                    for (int64_t i = 0; i < n; i++)
                        if (s->flags[root[i]] & VN_SF_CAP_DECLARED)
                            s->flags[i] |= VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP;
                }
                vn_arena_release(arena, m5);
            } else if (spec->overflow == VN_OVF_DROP_LOWEST) {
                int64_t m = 0;
                for (int64_t i = 0; i < n; i++)
                    if (keep[i]) tmp[m++] = i;
                msort(loud_cmp, s, tmp, sc, m);
                for (int64_t j = spec->cap_per_tile; j < m; j++) keep[tmp[j]] = 0;
                loc->n_overflows++;
            } else {
                loc->n_overflows++;
                ret = VN_ECAP;
            }
        }
    }
    if (spec->overflow == VN_OVF_DROP_LOWEST) {
        compact_from(s, keep, 0);
        n = s->t.n;
        for (int64_t i = 0; i < n; i++) s->flags[i] &= ~(uint32_t)VN_SF_CLUSTER_HEAD;
        int64_t *best = vn_arena_alloc(arena, (size_t)(nc + 1) * 8, 0);
        if (!best) return VN_ENOMEM;
        for (int64_t i = 0; i <= nc; i++) best[i] = -1;
        for (int64_t i = 0; i < n; i++) {
            int64_t c = s->cluster[i];
            if (best[c] < 0 || s->stat[i] > s->stat[best[c]]) best[c] = i;
        }
        for (int64_t c = 1; c <= nc; c++)
            if (best[c] >= 0) s->flags[best[c]] |= VN_SF_CLUSTER_HEAD;
    }
    return ret;
}

vn_status vn_select_apply(const vn_select_spec *spec, vn_survivors *s, vn_arena *arena, vn_select_stats *st,
                          vn_counters *cnt) {
    if (!spec || !arena || !surv_ok(s) || !s->flags || !s->cluster) return VN_EINVAL;
    if (spec->overflow < VN_OVF_DECLARE || spec->overflow > VN_OVF_ERROR) return VN_EINVAL;
    if (spec->cap_per_tile < 0 || spec->cap_per_cluster < 0) return VN_EINVAL;
    int32_t rad[VN_NDIM];
    int allzero = 1;
    for (int d = 0; d < VN_NDIM; d++) {
        if (spec->cluster_radius[d] < 0) return VN_EINVAL;
        allzero &= spec->cluster_radius[d] == 0;
    }
    for (int d = 0; d < VN_NDIM; d++) rad[d] = allzero ? 2 : spec->cluster_radius[d];
    if (vn_gpu_get_active_backend() == VN_BACKEND_GPU) {
        vn_status gst = vn_gpu_select_apply(spec, s, arena, st, cnt);
        if (gst != VN_ENOTIMPL && gst != VN_EBACKEND) return gst;
    }
    double t0 = now_ns();
    vn_select_stats loc;
    memset(&loc, 0, sizeof loc);
    loc.n_in = s->t.n;
    vn_status ret = VN_OK;
    size_t mark = vn_arena_mark(arena);
    int64_t n = s->t.n;

    /* 1. threshold (R7) and out-of-box filter; clear earlier selection flags in the same pass. */
    int64_t n_pass = 0;
    int64_t first_drop = -1;
    const float x_thr = spec->x;
    const float *stat_arr = s->stat;
    uint32_t *flags_arr = s->flags;
    const uint32_t clr_mask = ~(uint32_t)(VN_SF_CLUSTER_HEAD | VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP | VN_SF_DECL_KEPT);
    for (int64_t i = 0; i < n; i++) {
        int pass = VN_PASSES(stat_arr[i], x_thr);
        n_pass += pass;
        uint32_t fl = flags_arr[i];
        flags_arr[i] = fl & clr_mask;
        if (!pass || (fl & VN_SF_OUT_OF_BOX)) {
            if (first_drop < 0) first_drop = i;
        }
    }
    if (first_drop >= 0) {
        uint8_t *keep = vn_arena_alloc(arena, (size_t)n, 0);
        if (!keep) {
            vn_arena_release(arena, mark);
            return VN_ENOMEM;
        }
        for (int64_t i = first_drop; i < n; i++) {
            int pass = VN_PASSES(stat_arr[i], x_thr);
            keep[i] = (uint8_t)(pass && !(flags_arr[i] & VN_SF_OUT_OF_BOX));
        }
        compact_from(s, keep, first_drop);
        n = s->t.n;
        vn_arena_release(arena, mark);
    }
    vn_count(cnt, VN_U_SURVIVOR, (uint64_t)n_pass);

    if (n == 0) {
        loc.n_out = 0;
        vn_arena_release(arena, mark);
        if (st) *st = loc;
        if (cnt) cnt->ns[VN_P_SELECT] += now_ns() - t0;
        return VN_OK;
    }

    if (n > (int64_t)INT32_MAX) {
        ret = select_apply_i64(spec, rad, s, arena, &loc, cnt);
        if (ret != VN_OK && ret != VN_ECAP) {
            vn_arena_release(arena, mark);
            return ret;
        }
        loc.n_out = s->t.n;
        vn_arena_release(arena, mark);
        if (st) *st = loc;
        if (cnt) cnt->ns[VN_P_SELECT] += now_ns() - t0;
        return ret;
    }

    int32_t n32 = (int32_t)n;
    int32_t mn_c[3], mx_c[3];
    /* 2. deterministic order (fused with c[1..3] min/max scan when already sorted) */
    if (!surv_is_sorted_mm(s, mn_c, mx_c)) {
        size_t ms = vn_arena_mark(arena);
        int32_t *idx = vn_arena_alloc(arena, (size_t)n32 * sizeof(int32_t), 0);
        int32_t *tmp = vn_arena_alloc(arena, (size_t)n32 * sizeof(int32_t), 0);
        void *sc = vn_arena_alloc(arena, (size_t)n32 * 8, 0);
        if (!idx || !tmp || !sc) {
            vn_arena_release(arena, mark);
            return VN_ENOMEM;
        }
        sort_with32(s, idx, tmp, sc);
        vn_arena_release(arena, ms);
        minmax_i32(s->t.c[1], n32, &mn_c[0], &mx_c[0]);
        minmax_i32(s->t.c[2], n32, &mn_c[1], &mx_c[1]);
        minmax_i32(s->t.c[3], n32, &mn_c[2], &mx_c[2]);
    }

    /* 3. streaming L1-resident clustering */
    int32_t *root = vn_arena_alloc(arena, (size_t)n32 * sizeof(int32_t), 0);
    if (!root) {
        vn_arena_release(arena, mark);
        return VN_ENOMEM;
    }
    {
        size_t m2 = vn_arena_mark(arena);
        vn_status cs = cluster_i32(s, rad, mn_c, mx_c, arena, root);
        vn_arena_release(arena, m2);
        if (cs != VN_OK) {
            vn_arena_release(arena, mark);
            return cs;
        }
    }

    uint32_t *cluster_arr = s->cluster;
    stat_arr = s->stat;
    flags_arr = s->flags;

    /* Fast path when no cap can possibly trigger: 8-byte cl_head_only + write-only cluster_arr + direct root->cid! */
    int need_caps = (spec->cap_per_cluster > 0 && n > spec->cap_per_cluster) ||
                    (spec->cap_per_tile > 0 && n > spec->cap_per_tile);
    if (!need_caps) {
        cl_head_only *ch = vn_arena_alloc(arena, (size_t)n32 * sizeof(cl_head_only), 0);
        if (!ch) {
            vn_arena_release(arena, mark);
            return VN_ENOMEM;
        }
        int32_t nc = 0;
        for (int32_t i = 0; i < n32; i++) {
            int32_t p = root[i];
            float st_i = stat_arr[i];
            if (p == i) {
                int32_t c = nc++;
                root[i] = c;
                cluster_arr[i] = (uint32_t)(c + 1);
                ch[c].head = i;
                ch[c].hstat = st_i;
            } else {
                int32_t c = root[p];
                root[i] = c;
                cluster_arr[i] = (uint32_t)(c + 1);
                float cur_h = ch[c].hstat;
                int better = (st_i > cur_h);
                ch[c].hstat = better ? st_i : cur_h;
                ch[c].head = better ? i : ch[c].head;
            }
        }
        loc.n_clusters = (int64_t)nc;
        for (int32_t c = 0; c < nc; c++) {
            if (c + 16 < nc) __builtin_prefetch(&flags_arr[ch[c + 16].head], 1, 0);
            flags_arr[ch[c].head] |= VN_SF_CLUSTER_HEAD;
        }
        loc.n_out = s->t.n;
        vn_arena_release(arena, mark);
        if (st) *st = loc;
        if (cnt) cnt->ns[VN_P_SELECT] += now_ns() - t0;
        return VN_OK;
    }

    /* Cap-active path: single-pass root->cid compression + full cl_info. */
    cl_info *cl = vn_arena_alloc(arena, (size_t)n32 * sizeof(cl_info), 0);
    if (!cl) {
        vn_arena_release(arena, mark);
        return VN_ENOMEM;
    }
    int32_t nc = 0;
    for (int32_t i = 0; i < n32; i++) {
        int32_t p = root[i];
        float st_i = stat_arr[i];
        if (p == i) {
            int32_t c = nc++;
            root[i] = c;
            cluster_arr[i] = (uint32_t)(c + 1);
            cl[c].root = i;
            cl[c].head = i;
            cl[c].size = 1;
            cl[c].hstat = st_i;
        } else {
            int32_t c = root[p];
            root[i] = c;
            cluster_arr[i] = (uint32_t)(c + 1);
            cl_info *ci = &cl[c];
            ci->size++;
            if (st_i > ci->hstat) {
                ci->hstat = st_i;
                ci->head = i;
            }
        }
    }
    loc.n_clusters = (int64_t)nc;
    for (int32_t c = 0; c < nc; c++) flags_arr[cl[c].head] |= VN_SF_CLUSTER_HEAD;

    uint8_t *keep = NULL;
    uint8_t *cl_decl = NULL;
    /* 4. per-cluster cap */
    if (spec->cap_per_cluster > 0) {
        if (spec->overflow == VN_OVF_DECLARE) {
            int any_decl = 0;
            for (int32_t c = 0; c < nc; c++) {
                if ((int64_t)cl[c].size <= spec->cap_per_cluster) continue;
                if (!cl_decl) {
                    cl_decl = vn_arena_alloc(arena, (size_t)nc, 0);
                    if (!cl_decl) {
                        vn_arena_release(arena, mark);
                        return VN_ENOMEM;
                    }
                    memset(cl_decl, 0, (size_t)nc);
                }
                cl_decl[c] = 1;
                loc.n_overflows++;
                loc.n_declared += cl[c].size;
                vn_count(cnt, VN_U_CAP_OVERFLOW, 1);
                any_decl = 1;
            }
            if (any_decl) {
                for (int32_t i = 0; i < n32; i++)
                    if (cl_decl[root[i]]) flags_arr[i] |= VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP;
            }
        } else if (spec->overflow == VN_OVF_DROP_LOWEST) {
            int any_ovf = 0;
            int32_t max_cl = 0;
            for (int32_t c = 0; c < nc; c++) {
                if ((int64_t)cl[c].size > spec->cap_per_cluster) {
                    any_ovf = 1;
                    if (cl[c].size > max_cl) max_cl = cl[c].size;
                }
            }
            if (any_ovf) {
                keep = vn_arena_alloc(arena, (size_t)n32, 0);
                if (!keep) {
                    vn_arena_release(arena, mark);
                    return VN_ENOMEM;
                }
                memset(keep, 1, (size_t)n32);
                size_t ml = vn_arena_mark(arena);
                int32_t *cl_head = vn_arena_alloc(arena, (size_t)nc * sizeof(int32_t), 0);
                int32_t *cl_next = vn_arena_alloc(arena, (size_t)n32 * sizeof(int32_t), 0);
                int32_t *tmp32 = vn_arena_alloc(arena, (size_t)max_cl * sizeof(int32_t), 0);
                int32_t *sc32 = vn_arena_alloc(arena, (size_t)max_cl * sizeof(int32_t), 0);
                if (!cl_head || !cl_next || !tmp32 || !sc32) {
                    vn_arena_release(arena, mark);
                    return VN_ENOMEM;
                }
                memset(cl_head, -1, (size_t)nc * sizeof(int32_t));
                for (int32_t i = n32 - 1; i >= 0; i--) {
                    int32_t c = root[i];
                    if ((int64_t)cl[c].size > spec->cap_per_cluster) {
                        cl_next[i] = cl_head[c];
                        cl_head[c] = i;
                    }
                }
                for (int32_t c = 0; c < nc; c++) {
                    if ((int64_t)cl[c].size <= spec->cap_per_cluster) continue;
                    loc.n_overflows++;
                    int32_t m = 0;
                    for (int32_t i = cl_head[c]; i >= 0; i = cl_next[i]) tmp32[m++] = i;
                    msort32(loud_cmp32, s, tmp32, sc32, m);
                    for (int32_t j = (int32_t)spec->cap_per_cluster; j < m; j++) keep[tmp32[j]] = 0;
                }
                vn_arena_release(arena, ml);
            }
        } else {
            for (int32_t c = 0; c < nc; c++) {
                if ((int64_t)cl[c].size <= spec->cap_per_cluster) continue;
                loc.n_overflows++;
                ret = VN_ECAP;
            }
        }
    }

    /* 5. per-tile cap on the undeclared survivors */
    if (spec->cap_per_tile > 0 && ret == VN_OK && n > spec->cap_per_tile) {
        int64_t live;
        if (spec->overflow == VN_OVF_DECLARE) {
            live = n - loc.n_declared;
        } else if (keep) {
            live = 0;
            for (int32_t i = 0; i < n32; i++) live += keep[i];
        } else {
            live = n;
        }
        if (live > spec->cap_per_tile) {
            if (spec->overflow == VN_OVF_DECLARE) {
                if (!cl_decl) {
                    cl_decl = vn_arena_alloc(arena, (size_t)nc, 0);
                    if (!cl_decl) {
                        vn_arena_release(arena, mark);
                        return VN_ENOMEM;
                    }
                    memset(cl_decl, 0, (size_t)nc);
                }
                size_t m5 = vn_arena_mark(arena);
                int32_t *tmp32 = vn_arena_alloc(arena, (size_t)nc * sizeof(int32_t), 0);
                int32_t *sc32 = vn_arena_alloc(arena, (size_t)nc * sizeof(int32_t), 0);
                if (!tmp32 || !sc32) {
                    vn_arena_release(arena, mark);
                    return VN_ENOMEM;
                }
                int32_t m = 0;
                for (int32_t c = 0; c < nc; c++)
                    if (!cl_decl[c]) tmp32[m++] = c;
                msort32(ovf_cl_cmp32, cl, tmp32, sc32, m);
                int any_decl = 0;
                for (int32_t j = 0; j < m && live > spec->cap_per_tile; j++) {
                    int32_t c = tmp32[j];
                    cl_decl[c] = 1;
                    live -= cl[c].size;
                    loc.n_declared += cl[c].size;
                    loc.n_overflows++;
                    vn_count(cnt, VN_U_CAP_OVERFLOW, 1);
                    any_decl = 1;
                }
                if (any_decl) {
                    for (int32_t i = 0; i < n32; i++)
                        if (cl_decl[root[i]]) flags_arr[i] |= VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP;
                }
                vn_arena_release(arena, m5);
            } else if (spec->overflow == VN_OVF_DROP_LOWEST) {
                if (!keep) {
                    keep = vn_arena_alloc(arena, (size_t)n32, 0);
                    if (!keep) {
                        vn_arena_release(arena, mark);
                        return VN_ENOMEM;
                    }
                    memset(keep, 1, (size_t)n32);
                }
                size_t m5 = vn_arena_mark(arena);
                int32_t *tmp32 = vn_arena_alloc(arena, (size_t)live * sizeof(int32_t), 0);
                int32_t *sc32 = vn_arena_alloc(arena, (size_t)live * sizeof(int32_t), 0);
                if (!tmp32 || !sc32) {
                    vn_arena_release(arena, mark);
                    return VN_ENOMEM;
                }
                int32_t m = 0;
                for (int32_t i = 0; i < n32; i++)
                    if (keep[i]) tmp32[m++] = i;
                msort32(loud_cmp32, s, tmp32, sc32, m);
                for (int32_t j = (int32_t)spec->cap_per_tile; j < m; j++) keep[tmp32[j]] = 0;
                loc.n_overflows++;
                vn_arena_release(arena, m5);
            } else {
                loc.n_overflows++;
                ret = VN_ECAP;
            }
        }
    }

    /* 6. drop (drop_lowest only, and only if anything was actually dropped); the order stays sorted */
    if (spec->overflow == VN_OVF_DROP_LOWEST && keep) {
        compact_from(s, keep, 0);
        int32_t nn = (int32_t)s->t.n;
        for (int32_t i = 0; i < nn; i++) s->flags[i] &= ~(uint32_t)VN_SF_CLUSTER_HEAD;
        int32_t *best = vn_arena_alloc(arena, (size_t)(nc + 1) * sizeof(int32_t), 0);
        if (!best) {
            vn_arena_release(arena, mark);
            return VN_ENOMEM;
        }
        memset(best, -1, (size_t)(nc + 1) * sizeof(int32_t));
        for (int32_t i = 0; i < nn; i++) {
            int32_t c = (int32_t)s->cluster[i];
            if (best[c] < 0 || s->stat[i] > s->stat[best[c]]) best[c] = i;
        }
        for (int32_t c = 1; c <= nc; c++)
            if (best[c] >= 0) s->flags[best[c]] |= VN_SF_CLUSTER_HEAD;
    }

    loc.n_out = s->t.n;
    vn_arena_release(arena, mark);
    if (st) *st = loc;
    if (cnt) cnt->ns[VN_P_SELECT] += now_ns() - t0;
    return ret;
}
