/* SPDX-License-Identifier: GPL-3.0-or-later */
/* MAXPLUS_TRACK combiner: max-plus (Viterbi) tracking with asymmetric step tolerance (delta_minus, delta_plus)
 * and optional single glitch jump (J = 1, J_cells).
 * Variants:
 *   - vanherk : van Herk / Gil-Werman running max (~3 compares/cell independent of window width) + AVX2
 *   - naive   : reference O(W) predecessor loop
 * Also implements vn_maxplus_traceback (recomputes exact optimal path[0..N-1] for survivor i). */
#include <pthread.h>

#include "combine_internal.h"

/* Naive reference running max: dst[k] = max_{j in [max(0, k - a), min(Nf - 1, k + b)]} src[j]. */
static void runmax_naive(const float *restrict src, float *restrict dst, int32_t Nf, int32_t a, int32_t b) {
    for (int32_t k = 0; k < Nf; k++) {
        int32_t j0 = k - a;
        if (j0 < 0) j0 = 0;
        int32_t j1 = k + b;
        if (j1 >= Nf) j1 = Nf - 1;
        float m = src[j0];
        for (int32_t j = j0 + 1; j <= j1; j++) {
            if (src[j] > m) m = src[j];
        }
        dst[k] = m;
    }
}

/* van Herk / Gil-Werman O(1)-per-cell running max (~3 compares/cell, independent of window width W = a + b + 1).
 * Scratch Y, P, S must each hold at least VN_ROUND_UP(Nf + a_c + b_c, W_c) floats (<= 3 * Nf + 16). */
static void runmax_vanherk(const float *restrict src, float *restrict dst, int32_t Nf, int32_t a, int32_t b,
                           float *restrict Y, float *restrict P, float *restrict S, int use_avx2) {
    if (Nf <= 0) return;
    if (a == 0 && b == 0) {
        memcpy(dst, src, (size_t)Nf * sizeof(float));
        return;
    }
    if (a > Nf - 1) a = Nf - 1;
    if (b > Nf - 1) b = Nf - 1;
    if (a == Nf - 1 && b == Nf - 1) {
        /* Whole array max. */
        float m = src[0];
        for (int32_t k = 1; k < Nf; k++) if (src[k] > m) m = src[k];
        for (int32_t k = 0; k < Nf; k++) dst[k] = m;
        return;
    }
    /* Fast path for symmetric delta = 1 (SHV: 2 compares/cell, AVX2 vectorized). */
    if (a == 1 && b == 1 && Nf >= 3) {
        dst[0] = (src[0] > src[1]) ? src[0] : src[1];
        int32_t k = 1;
#if VN_COMB_AVX2
        if (use_avx2) {
            for (; k + 8 <= Nf - 1; k += 8) {
                __m256 vl = _mm256_loadu_ps(src + k - 1);
                __m256 vc = _mm256_loadu_ps(src + k);
                __m256 vr = _mm256_loadu_ps(src + k + 1);
                _mm256_storeu_ps(dst + k, _mm256_max_ps(_mm256_max_ps(vl, vc), vr));
            }
        }
#else
        (void)use_avx2;
#endif
        for (; k < Nf - 1; k++) {
            float m = (src[k - 1] > src[k]) ? src[k - 1] : src[k];
            if (src[k + 1] > m) m = src[k + 1];
            dst[k] = m;
        }
        dst[Nf - 1] = (src[Nf - 2] > src[Nf - 1]) ? src[Nf - 2] : src[Nf - 1];
        return;
    }

    const int32_t W = a + b + 1;
    const int32_t M = (int32_t)VN_ROUND_UP(Nf + a + b, W);
    for (int32_t i = 0; i < a; i++) Y[i] = -FLT_MAX;
    memcpy(Y + a, src, (size_t)Nf * sizeof(float));
    for (int32_t i = a + Nf; i < M; i++) Y[i] = -FLT_MAX;

    for (int32_t p = 0; p < M; p += W) {
        float mp = Y[p];
        P[p] = mp;
        for (int32_t r = 1; r < W; r++) {
            float v = Y[p + r];
            if (v > mp) mp = v;
            P[p + r] = mp;
        }
        float ms = Y[p + W - 1];
        S[p + W - 1] = ms;
        for (int32_t r = W - 2; r >= 0; r--) {
            float v = Y[p + r];
            if (v > ms) ms = v;
            S[p + r] = ms;
        }
    }

    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        for (; k + 8 <= Nf; k += 8) {
            __m256 vs = _mm256_loadu_ps(S + k);
            __m256 vp = _mm256_loadu_ps(P + k + W - 1);
            _mm256_storeu_ps(dst + k, _mm256_max_ps(vs, vp));
        }
    }
#endif
    for (; k < Nf; k++) {
        float vs = S[k], vp = P[k + W - 1];
        dst[k] = (vs > vp) ? vs : vp;
    }
}

static inline void vec_add_inplace(float *restrict dst, const float *restrict a, const float *restrict b, int32_t n,
                                   int use_avx2) {
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        for (; k + 8 <= n; k += 8) {
            _mm256_storeu_ps(dst + k, _mm256_add_ps(_mm256_loadu_ps(a + k), _mm256_loadu_ps(b + k)));
        }
    }
#else
    (void)use_avx2;
#endif
    for (; k < n; k++) dst[k] = a[k] + b[k];
}

static inline void vec_add_max2(float *restrict dst, const float *restrict s, const float *restrict m1,
                                const float *restrict mj, int32_t n, int use_avx2) {
    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        for (; k + 8 <= n; k += 8) {
            __m256 mx = _mm256_max_ps(_mm256_loadu_ps(m1 + k), _mm256_loadu_ps(mj + k));
            _mm256_storeu_ps(dst + k, _mm256_add_ps(_mm256_loadu_ps(s + k), mx));
        }
    }
#else
    (void)use_avx2;
#endif
    for (; k < n; k++) {
        float mx = (m1[k] > mj[k]) ? m1[k] : mj[k];
        dst[k] = s[k] + mx;
    }
}

/* Single-block contiguous survivor allocation from arena: keeps all 13 SoA arrays in one VN_ALIGN-aligned
 * arena allocation (eliminates chunk-tail fragmentation and repeated 1 MiB chunk mmap/page-fault churn). */
static vn_status mp_survivors_alloc_contig(vn_arena *a, int64_t cap, int32_t stage, vn_survivors *out) {
    if (!a || !out || cap < 0) return VN_EINVAL;
    if (cap > 0x3FFFFFFFLL) return vn_survivors_alloc(a, cap, stage, out);
    _Static_assert(sizeof(int32_t) == 4 && sizeof(uint32_t) == 4 && sizeof(float) == 4, "4-byte SoA lane");
    _Static_assert(sizeof(double) == 8 && sizeof(int64_t) == 8, "8-byte SoA lane");
    memset(out, 0, sizeof *out);
    size_t n = (size_t)(cap > 0 ? cap : 1);
    size_t sz4 = VN_ROUND_UP(n * sizeof(int32_t), VN_ALIGN);
    size_t sz8 = VN_ROUND_UP(n * sizeof(double), VN_ALIGN);
    size_t total = (size_t)(VN_NDIM + 5) * sz4 + (size_t)(VN_NPHYS + 1) * sz8;
    unsigned char *blk = (unsigned char *)vn_arena_alloc(a, total, VN_ALIGN);
    if (!blk) return VN_ENOMEM;
    size_t off = 0;
    for (int d = 0; d < VN_NDIM; d++) { out->t.c[d] = (int32_t *)(blk + off); off += sz4; }
    for (int d = 0; d < VN_NPHYS; d++) { out->t.lam[d] = (double *)(blk + off); off += sz8; }
    out->t.parent   = (int64_t *)(blk + off);  off += sz8;
    out->t.shift_id = (uint32_t *)(blk + off); off += sz4;
    out->stat       = (float *)(blk + off);    off += sz4;
    out->flags      = (uint32_t *)(blk + off); off += sz4;
    out->cluster    = (uint32_t *)(blk + off); off += sz4;
    out->aux        = (int32_t *)(blk + off);
    out->t.n = 0;
    out->t.cap = cap;
    out->stage = stage;
    return VN_OK;
}

#if VN_COMB_AVX2
/* 256-entry 8-lane AVX2 compress-store index LUT (2 KB, L1D-resident). */
static const uint8_t mp_comp_lut[256][8] = {
    {0,0,0,0,0,0,0,0}, {0,0,0,0,0,0,0,0}, {1,0,0,0,0,0,0,0}, {0,1,0,0,0,0,0,0},
    {2,0,0,0,0,0,0,0}, {0,2,0,0,0,0,0,0}, {1,2,0,0,0,0,0,0}, {0,1,2,0,0,0,0,0},
    {3,0,0,0,0,0,0,0}, {0,3,0,0,0,0,0,0}, {1,3,0,0,0,0,0,0}, {0,1,3,0,0,0,0,0},
    {2,3,0,0,0,0,0,0}, {0,2,3,0,0,0,0,0}, {1,2,3,0,0,0,0,0}, {0,1,2,3,0,0,0,0},
    {4,0,0,0,0,0,0,0}, {0,4,0,0,0,0,0,0}, {1,4,0,0,0,0,0,0}, {0,1,4,0,0,0,0,0},
    {2,4,0,0,0,0,0,0}, {0,2,4,0,0,0,0,0}, {1,2,4,0,0,0,0,0}, {0,1,2,4,0,0,0,0},
    {3,4,0,0,0,0,0,0}, {0,3,4,0,0,0,0,0}, {1,3,4,0,0,0,0,0}, {0,1,3,4,0,0,0,0},
    {2,3,4,0,0,0,0,0}, {0,2,3,4,0,0,0,0}, {1,2,3,4,0,0,0,0}, {0,1,2,3,4,0,0,0},
    {5,0,0,0,0,0,0,0}, {0,5,0,0,0,0,0,0}, {1,5,0,0,0,0,0,0}, {0,1,5,0,0,0,0,0},
    {2,5,0,0,0,0,0,0}, {0,2,5,0,0,0,0,0}, {1,2,5,0,0,0,0,0}, {0,1,2,5,0,0,0,0},
    {3,5,0,0,0,0,0,0}, {0,3,5,0,0,0,0,0}, {1,3,5,0,0,0,0,0}, {0,1,3,5,0,0,0,0},
    {2,3,5,0,0,0,0,0}, {0,2,3,5,0,0,0,0}, {1,2,3,5,0,0,0,0}, {0,1,2,3,5,0,0,0},
    {4,5,0,0,0,0,0,0}, {0,4,5,0,0,0,0,0}, {1,4,5,0,0,0,0,0}, {0,1,4,5,0,0,0,0},
    {2,4,5,0,0,0,0,0}, {0,2,4,5,0,0,0,0}, {1,2,4,5,0,0,0,0}, {0,1,2,4,5,0,0,0},
    {3,4,5,0,0,0,0,0}, {0,3,4,5,0,0,0,0}, {1,3,4,5,0,0,0,0}, {0,1,3,4,5,0,0,0},
    {2,3,4,5,0,0,0,0}, {0,2,3,4,5,0,0,0}, {1,2,3,4,5,0,0,0}, {0,1,2,3,4,5,0,0},
    {6,0,0,0,0,0,0,0}, {0,6,0,0,0,0,0,0}, {1,6,0,0,0,0,0,0}, {0,1,6,0,0,0,0,0},
    {2,6,0,0,0,0,0,0}, {0,2,6,0,0,0,0,0}, {1,2,6,0,0,0,0,0}, {0,1,2,6,0,0,0,0},
    {3,6,0,0,0,0,0,0}, {0,3,6,0,0,0,0,0}, {1,3,6,0,0,0,0,0}, {0,1,3,6,0,0,0,0},
    {2,3,6,0,0,0,0,0}, {0,2,3,6,0,0,0,0}, {1,2,3,6,0,0,0,0}, {0,1,2,3,6,0,0,0},
    {4,6,0,0,0,0,0,0}, {0,4,6,0,0,0,0,0}, {1,4,6,0,0,0,0,0}, {0,1,4,6,0,0,0,0},
    {2,4,6,0,0,0,0,0}, {0,2,4,6,0,0,0,0}, {1,2,4,6,0,0,0,0}, {0,1,2,4,6,0,0,0},
    {3,4,6,0,0,0,0,0}, {0,3,4,6,0,0,0,0}, {1,3,4,6,0,0,0,0}, {0,1,3,4,6,0,0,0},
    {2,3,4,6,0,0,0,0}, {0,2,3,4,6,0,0,0}, {1,2,3,4,6,0,0,0}, {0,1,2,3,4,6,0,0},
    {5,6,0,0,0,0,0,0}, {0,5,6,0,0,0,0,0}, {1,5,6,0,0,0,0,0}, {0,1,5,6,0,0,0,0},
    {2,5,6,0,0,0,0,0}, {0,2,5,6,0,0,0,0}, {1,2,5,6,0,0,0,0}, {0,1,2,5,6,0,0,0},
    {3,5,6,0,0,0,0,0}, {0,3,5,6,0,0,0,0}, {1,3,5,6,0,0,0,0}, {0,1,3,5,6,0,0,0},
    {2,3,5,6,0,0,0,0}, {0,2,3,5,6,0,0,0}, {1,2,3,5,6,0,0,0}, {0,1,2,3,5,6,0,0},
    {4,5,6,0,0,0,0,0}, {0,4,5,6,0,0,0,0}, {1,4,5,6,0,0,0,0}, {0,1,4,5,6,0,0,0},
    {2,4,5,6,0,0,0,0}, {0,2,4,5,6,0,0,0}, {1,2,4,5,6,0,0,0}, {0,1,2,4,5,6,0,0},
    {3,4,5,6,0,0,0,0}, {0,3,4,5,6,0,0,0}, {1,3,4,5,6,0,0,0}, {0,1,3,4,5,6,0,0},
    {2,3,4,5,6,0,0,0}, {0,2,3,4,5,6,0,0}, {1,2,3,4,5,6,0,0}, {0,1,2,3,4,5,6,0},
    {7,0,0,0,0,0,0,0}, {0,7,0,0,0,0,0,0}, {1,7,0,0,0,0,0,0}, {0,1,7,0,0,0,0,0},
    {2,7,0,0,0,0,0,0}, {0,2,7,0,0,0,0,0}, {1,2,7,0,0,0,0,0}, {0,1,2,7,0,0,0,0},
    {3,7,0,0,0,0,0,0}, {0,3,7,0,0,0,0,0}, {1,3,7,0,0,0,0,0}, {0,1,3,7,0,0,0,0},
    {2,3,7,0,0,0,0,0}, {0,2,3,7,0,0,0,0}, {1,2,3,7,0,0,0,0}, {0,1,2,3,7,0,0,0},
    {4,7,0,0,0,0,0,0}, {0,4,7,0,0,0,0,0}, {1,4,7,0,0,0,0,0}, {0,1,4,7,0,0,0,0},
    {2,4,7,0,0,0,0,0}, {0,2,4,7,0,0,0,0}, {1,2,4,7,0,0,0,0}, {0,1,2,4,7,0,0,0},
    {3,4,7,0,0,0,0,0}, {0,3,4,7,0,0,0,0}, {1,3,4,7,0,0,0,0}, {0,1,3,4,7,0,0,0},
    {2,3,4,7,0,0,0,0}, {0,2,3,4,7,0,0,0}, {1,2,3,4,7,0,0,0}, {0,1,2,3,4,7,0,0},
    {5,7,0,0,0,0,0,0}, {0,5,7,0,0,0,0,0}, {1,5,7,0,0,0,0,0}, {0,1,5,7,0,0,0,0},
    {2,5,7,0,0,0,0,0}, {0,2,5,7,0,0,0,0}, {1,2,5,7,0,0,0,0}, {0,1,2,5,7,0,0,0},
    {3,5,7,0,0,0,0,0}, {0,3,5,7,0,0,0,0}, {1,3,5,7,0,0,0,0}, {0,1,3,5,7,0,0,0},
    {2,3,5,7,0,0,0,0}, {0,2,3,5,7,0,0,0}, {1,2,3,5,7,0,0,0}, {0,1,2,3,5,7,0,0},
    {4,5,7,0,0,0,0,0}, {0,4,5,7,0,0,0,0}, {1,4,5,7,0,0,0,0}, {0,1,4,5,7,0,0,0},
    {2,4,5,7,0,0,0,0}, {0,2,4,5,7,0,0,0}, {1,2,4,5,7,0,0,0}, {0,1,2,4,5,7,0,0},
    {3,4,5,7,0,0,0,0}, {0,3,4,5,7,0,0,0}, {1,3,4,5,7,0,0,0}, {0,1,3,4,5,7,0,0},
    {2,3,4,5,7,0,0,0}, {0,2,3,4,5,7,0,0}, {1,2,3,4,5,7,0,0}, {0,1,2,3,4,5,7,0},
    {6,7,0,0,0,0,0,0}, {0,6,7,0,0,0,0,0}, {1,6,7,0,0,0,0,0}, {0,1,6,7,0,0,0,0},
    {2,6,7,0,0,0,0,0}, {0,2,6,7,0,0,0,0}, {1,2,6,7,0,0,0,0}, {0,1,2,6,7,0,0,0},
    {3,6,7,0,0,0,0,0}, {0,3,6,7,0,0,0,0}, {1,3,6,7,0,0,0,0}, {0,1,3,6,7,0,0,0},
    {2,3,6,7,0,0,0,0}, {0,2,3,6,7,0,0,0}, {1,2,3,6,7,0,0,0}, {0,1,2,3,6,7,0,0},
    {4,6,7,0,0,0,0,0}, {0,4,6,7,0,0,0,0}, {1,4,6,7,0,0,0,0}, {0,1,4,6,7,0,0,0},
    {2,4,6,7,0,0,0,0}, {0,2,4,6,7,0,0,0}, {1,2,4,6,7,0,0,0}, {0,1,2,4,6,7,0,0},
    {3,4,6,7,0,0,0,0}, {0,3,4,6,7,0,0,0}, {1,3,4,6,7,0,0,0}, {0,1,3,4,6,7,0,0},
    {2,3,4,6,7,0,0,0}, {0,2,3,4,6,7,0,0}, {1,2,3,4,6,7,0,0}, {0,1,2,3,4,6,7,0},
    {5,6,7,0,0,0,0,0}, {0,5,6,7,0,0,0,0}, {1,5,6,7,0,0,0,0}, {0,1,5,6,7,0,0,0},
    {2,5,6,7,0,0,0,0}, {0,2,5,6,7,0,0,0}, {1,2,5,6,7,0,0,0}, {0,1,2,5,6,7,0,0},
    {3,5,6,7,0,0,0,0}, {0,3,5,6,7,0,0,0}, {1,3,5,6,7,0,0,0}, {0,1,3,5,6,7,0,0},
    {2,3,5,6,7,0,0,0}, {0,2,3,5,6,7,0,0}, {1,2,3,5,6,7,0,0}, {0,1,2,3,5,6,7,0},
    {4,5,6,7,0,0,0,0}, {0,4,5,6,7,0,0,0}, {1,4,5,6,7,0,0,0}, {0,1,4,5,6,7,0,0},
    {2,4,5,6,7,0,0,0}, {0,2,4,5,6,7,0,0}, {1,2,4,5,6,7,0,0}, {0,1,2,4,5,6,7,0},
    {3,4,5,6,7,0,0,0}, {0,3,4,5,6,7,0,0}, {1,3,4,5,6,7,0,0}, {0,1,3,4,5,6,7,0},
    {2,3,4,5,6,7,0,0}, {0,2,3,4,5,6,7,0}, {1,2,3,4,5,6,7,0}, {0,1,2,3,4,5,6,7}
};

/* Chunked SoA (k, stat) staging vector (64 KB chunks < 128 KB glibc mmap threshold:
 * zero mmap/munmap syscalls, zero kernel page faults, zero realloc copies, AVX2 compress-store ready). */
#define MP_KS_CHUNK_CAP 8192

typedef struct mp_ks_chunk {
    struct mp_ks_chunk *next;
    int32_t n;
    int32_t k[MP_KS_CHUNK_CAP + 8];
    float stat[MP_KS_CHUNK_CAP + 8];
} mp_ks_chunk;

typedef struct {
    mp_ks_chunk *head;
    mp_ks_chunk *tail;
    int64_t n;
} mp_ks_vec;

/* Thread-local warm chunk pool (up to 16 x 64 KB = 1 MB/thread): avoids glibc brk()-trim
 * syscalls and repeated kernel minor page faults when high-survivor tiles free >128 KB. */
static _Thread_local mp_ks_chunk *mp_ks_tls_pool = NULL;
static _Thread_local int mp_ks_tls_count = 0;

/* Thread-exit release of the per-thread caches (prevents ASan reporting warm F2 slabs of OpenMP worker threads
 * as leaks, ~340 KB per process, which made every ASan run of test_combine exit 1). The first use of a cache on a
 * thread registers a pthread key whose destructor frees both caches when the thread exits; the main thread (whose
 * key destructors do not run at exit()) frees its own caches from an atexit handler. Scratch memory only: results are
 * unchanged. */
static void mp_tls_release(void);
static pthread_key_t mp_tls_key;
static pthread_once_t mp_tls_once = PTHREAD_ONCE_INIT;
static _Thread_local int mp_tls_registered = 0;
static void mp_tls_key_dtor(void *unused) {
    (void)unused;
    mp_tls_release();
}
static void mp_tls_atexit(void) { mp_tls_release(); }
static void mp_tls_key_init(void) {
    (void)pthread_key_create(&mp_tls_key, mp_tls_key_dtor);
    (void)atexit(mp_tls_atexit);
}
static inline void mp_tls_register(void) {
    if (__builtin_expect(mp_tls_registered, 1)) return;
    (void)pthread_once(&mp_tls_once, mp_tls_key_init);
    (void)pthread_setspecific(mp_tls_key, (void *)1);   /* non-NULL: the destructor runs at thread exit */
    mp_tls_registered = 1;
}

static inline void mp_ks_vec_free(mp_ks_vec *v) {
    mp_ks_chunk *c = v->head;
    while (c) {
        mp_ks_chunk *nx = c->next;
        if (mp_ks_tls_count < 16) {
            c->next = mp_ks_tls_pool;
            mp_ks_tls_pool = c;
            mp_ks_tls_count++;
        } else {
            free(c);
        }
        c = nx;
    }
    v->head = v->tail = NULL;
    v->n = 0;
}

static inline mp_ks_chunk *mp_ks_ensure(mp_ks_vec *v, int32_t need) {
    mp_ks_chunk *c = v->tail;
    if (__builtin_expect(c != NULL && c->n + need <= MP_KS_CHUNK_CAP, 1)) return c;
    mp_ks_chunk *nc;
    if (mp_ks_tls_pool) {
        nc = mp_ks_tls_pool;
        mp_ks_tls_pool = nc->next;
        mp_ks_tls_count--;
    } else {
        mp_tls_register();
        nc = (mp_ks_chunk *)malloc(sizeof *nc);
        if (!nc) return NULL;
    }
    nc->next = NULL;
    nc->n = 0;
    if (c) c->next = nc;
    else v->head = nc;
    v->tail = nc;
    return nc;
}

static inline int mp_ks_push(mp_ks_vec *v, int32_t k, float stat) {
    mp_ks_chunk *c = mp_ks_ensure(v, 1);
    if (__builtin_expect(!c, 0)) return 0;
    c->k[c->n] = k;
    c->stat[c->n] = stat;
    c->n++;
    v->n++;
    return 1;
}

static inline void mp_ks_compress8_at(int32_t *restrict kp_k, float *restrict kp_s,
                                      int32_t base_k, __m256 v, int mask) {
    __m256i idx = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)mp_comp_lut[mask]));
    __m256i vk = _mm256_add_epi32(_mm256_set1_epi32(base_k), idx);
    __m256 vs = _mm256_permutevar8x32_ps(v, idx);
    _mm256_storeu_si256((__m256i *)kp_k, vk);
    _mm256_storeu_ps(kp_s, vs);
}

static inline int32_t mp_ks_compress8(int32_t *restrict kp_k, float *restrict kp_s, int32_t kcnt,
                                      int32_t base_k, __m256 v, int mask) {
    mp_ks_compress8_at(kp_k + kcnt, kp_s + kcnt, base_k, v, mask);
    return kcnt + (int32_t)__builtin_popcount((unsigned)mask);
}

static inline void mp_fill_u32_nt(uint32_t *restrict dst, uint32_t val, int64_t n) {
    __m256i v = _mm256_set1_epi32((int32_t)val);
    int64_t i = 0;
    for (; i + 16 <= n; i += 16) {
        _mm256_stream_si256((__m256i *)(dst + i + 0), v);
        _mm256_stream_si256((__m256i *)(dst + i + 8), v);
    }
    for (; i + 8 <= n; i += 8) _mm256_stream_si256((__m256i *)(dst + i), v);
    for (; i < n; i++) dst[i] = val;
}

static inline void mp_fill_u64_nt(uint64_t *restrict dst, uint64_t val, int64_t n) {
    __m256i v = _mm256_set1_epi64x((long long)val);
    int64_t i = 0;
    for (; i + 8 <= n; i += 8) {
        _mm256_stream_si256((__m256i *)(dst + i + 0), v);
        _mm256_stream_si256((__m256i *)(dst + i + 4), v);
    }
    for (; i + 4 <= n; i += 4) _mm256_stream_si256((__m256i *)(dst + i), v);
    for (; i < n; i++) dst[i] = val;
}

static vn_status finalize_ks_survivors(vn_survivors *out, vn_arena *arena, const mp_ks_vec *t_ks, int n_threads,
                                       int64_t total_surv, const vn_bank_tile *bank, int32_t c0_lo, int32_t c0_step,
                                       int32_t c1, int32_t c2, int32_t c3) {
    if (!out || !arena) return VN_EINVAL;
    if (!out->stat || out->t.cap < total_surv) {
        int32_t stage = out->stage;
        int64_t need = total_surv > 0 ? total_surv : (out->t.cap > 0 ? out->t.cap : 1);
        vn_status st = mp_survivors_alloc_contig(arena, need, stage, out);
        if (st != VN_OK) return st;
    }
    out->t.n = total_surv;
    if (total_surv <= 0) return VN_OK;

    const double x1 = (double)c1 + bank->shift[1];
    const double x2 = (double)c2 + bank->shift[2];
    const double base0 = bank->origin[0] + bank->gen[0][1] * x1 + bank->gen[0][2] * x2;
    const double base1 = bank->origin[1] + bank->gen[1][1] * x1 + bank->gen[1][2] * x2;
    const double base2 = bank->origin[2] + bank->gen[2][1] * x1 + bank->gen[2][2] * x2;
    const double g00 = bank->gen[0][0], g10 = bank->gen[1][0], g20 = bank->gen[2][0];
    const double s0 = bank->shift[0];
    const uint32_t sid = bank->shift_id;
    int32_t *oc0 = out->t.c[0], *oc1 = out->t.c[1], *oc2 = out->t.c[2], *oc3 = out->t.c[3];
    double *ol0 = out->t.lam[0], *ol1 = out->t.lam[1], *ol2 = out->t.lam[2];
    int64_t *opar = out->t.parent;
    uint32_t *osid = out->t.shift_id;
    float *ostat = out->stat;
    uint32_t *oflg = out->flags;
    uint32_t *ocl = out->cluster;
    int32_t *oaux = out->aux;

    const double base0_c0 = base0 + g00 * ((double)c0_lo + s0);
    const double step0 = g00 * (double)c0_step;
    const int const_l12 = (g10 == 0.0 && g20 == 0.0);
    const int use_nt = (total_surv >= 8192 &&
        ((((uintptr_t)oc0 | (uintptr_t)oc1 | (uintptr_t)oc2 | (uintptr_t)oc3 |
           (uintptr_t)ol0 | (uintptr_t)ol1 | (uintptr_t)ol2 | (uintptr_t)opar |
           (uintptr_t)osid | (uintptr_t)ostat | (uintptr_t)oflg | (uintptr_t)ocl |
           (uintptr_t)oaux) & 31u) == 0));

    /* Separate constant/zero array fills from varying fields; use non-temporal streaming stores
     * for large survivor batches (>= 8192 -> >= 576 KB) to eliminate RFO DRAM reads and L3 eviction. */
    if (use_nt) {
        mp_fill_u32_nt(oflg, 0u, total_surv);
        mp_fill_u32_nt(ocl, 0u, total_surv);
        mp_fill_u32_nt((uint32_t *)oc1, (uint32_t)c1, total_surv);
        mp_fill_u32_nt((uint32_t *)oc2, (uint32_t)c2, total_surv);
        mp_fill_u32_nt((uint32_t *)oc3, (uint32_t)c3, total_surv);
        mp_fill_u64_nt((uint64_t *)opar, ~0ULL, total_surv);
        mp_fill_u32_nt(osid, sid, total_surv);
        if (const_l12) {
            uint64_t b1u, b2u;
            memcpy(&b1u, &base1, sizeof b1u);
            memcpy(&b2u, &base2, sizeof b2u);
            mp_fill_u64_nt((uint64_t *)ol1, b1u, total_surv);
            mp_fill_u64_nt((uint64_t *)ol2, b2u, total_surv);
        }
    } else {
        memset(oflg, 0, (size_t)total_surv * sizeof(uint32_t));
        memset(ocl, 0, (size_t)total_surv * sizeof(uint32_t));
        if (c1 == 0) memset(oc1, 0, (size_t)total_surv * sizeof(int32_t));
        else for (int64_t i = 0; i < total_surv; i++) oc1[i] = c1;
        if (c2 == 0) memset(oc2, 0, (size_t)total_surv * sizeof(int32_t));
        else for (int64_t i = 0; i < total_surv; i++) oc2[i] = c2;
        if (c3 == 0) memset(oc3, 0, (size_t)total_surv * sizeof(int32_t));
        else for (int64_t i = 0; i < total_surv; i++) oc3[i] = c3;
        memset(opar, 0xFF, (size_t)total_surv * sizeof(int64_t));
        if (sid == 0) memset(osid, 0, (size_t)total_surv * sizeof(uint32_t));
        else for (int64_t i = 0; i < total_surv; i++) osid[i] = sid;
        if (const_l12) {
            if (base1 == 0.0) memset(ol1, 0, (size_t)total_surv * sizeof(double));
            else for (int64_t i = 0; i < total_surv; i++) ol1[i] = base1;
            if (base2 == 0.0) memset(ol2, 0, (size_t)total_surv * sizeof(double));
            else for (int64_t i = 0; i < total_surv; i++) ol2[i] = base2;
        }
    }

    const __m256d vbase0 = _mm256_set1_pd(base0_c0);
    const __m256d vstep0 = _mm256_set1_pd(step0);
    const __m256i vc0_lo = _mm256_set1_epi32(c0_lo);
    const __m256i vc0_step = _mm256_set1_epi32(c0_step);

    int64_t pos = 0;
    for (int t = 0; t < n_threads; t++) {
        for (const mp_ks_chunk *ch = t_ks[t].head; ch != NULL; ch = ch->next) {
            const int32_t *sk = ch->k;
            const float *ss = ch->stat;
            int64_t n = ch->n;
            if (n <= 0) continue;
            if (c0_lo == 0 && c0_step == 1 && const_l12) {
                /* Single-pass AVX2 write of ostat, oc0, oaux, and ol0 (NT streaming stores for large batches). */
                int64_t i = 0;
                if (use_nt) {
                    int64_t pre = (8 - (pos & 7)) & 7;
                    if (pre > n) pre = n;
                    for (; i < pre; i++) {
                        int32_t ki = sk[i];
                        ostat[pos + i] = ss[i];
                        oc0[pos + i] = ki;
                        if (oaux) oaux[pos + i] = ki;
                        ol0[pos + i] = base0_c0 + step0 * (double)ki;
                    }
                    for (; i + 8 <= n; i += 8) {
                        __m256 vs = _mm256_loadu_ps(ss + i);
                        __m256i vk = _mm256_loadu_si256((const __m256i *)(sk + i));
                        _mm256_stream_ps(ostat + pos + i, vs);
                        _mm256_stream_si256((__m256i *)(oc0 + pos + i), vk);
                        if (oaux) _mm256_stream_si256((__m256i *)(oaux + pos + i), vk);
                        __m256d dk0 = _mm256_cvtepi32_pd(_mm256_castsi256_si128(vk));
                        __m256d dk1 = _mm256_cvtepi32_pd(_mm256_extracti128_si256(vk, 1));
                        _mm256_stream_pd(ol0 + pos + i + 0, _mm256_fmadd_pd(vstep0, dk0, vbase0));
                        _mm256_stream_pd(ol0 + pos + i + 4, _mm256_fmadd_pd(vstep0, dk1, vbase0));
                    }
                } else {
                    memcpy(ostat + pos, ss, (size_t)n * sizeof(float));
                    for (; i + 8 <= n; i += 8) {
                        __m256i vk = _mm256_loadu_si256((const __m256i *)(sk + i));
                        _mm256_storeu_si256((__m256i *)(oc0 + pos + i), vk);
                        if (oaux) _mm256_storeu_si256((__m256i *)(oaux + pos + i), vk);
                        __m256d dk0 = _mm256_cvtepi32_pd(_mm256_castsi256_si128(vk));
                        __m256d dk1 = _mm256_cvtepi32_pd(_mm256_extracti128_si256(vk, 1));
                        _mm256_storeu_pd(ol0 + pos + i + 0, _mm256_fmadd_pd(vstep0, dk0, vbase0));
                        _mm256_storeu_pd(ol0 + pos + i + 4, _mm256_fmadd_pd(vstep0, dk1, vbase0));
                    }
                }
                for (; i < n; i++) {
                    int32_t ki = sk[i];
                    if (use_nt) ostat[pos + i] = ss[i];
                    oc0[pos + i] = ki;
                    if (oaux) oaux[pos + i] = ki;
                    ol0[pos + i] = base0_c0 + step0 * (double)ki;
                }
                pos += n;
                continue;
            }
            memcpy(ostat + pos, ss, (size_t)n * sizeof(float));
            if (oaux) memcpy(oaux + pos, sk, (size_t)n * sizeof(int32_t));
            if (c0_lo == 0 && c0_step == 1) {
                memcpy(oc0 + pos, sk, (size_t)n * sizeof(int32_t));
            } else {
                int64_t i = 0;
                for (; i + 8 <= n; i += 8) {
                    __m256i vk = _mm256_loadu_si256((const __m256i *)(sk + i));
                    _mm256_storeu_si256((__m256i *)(oc0 + pos + i),
                                        _mm256_add_epi32(vc0_lo, _mm256_mullo_epi32(vk, vc0_step)));
                }
                for (; i < n; i++) oc0[pos + i] = c0_lo + sk[i] * c0_step;
            }
            if (const_l12) {
                int64_t i = 0;
                for (; i + 4 <= n; i += 4) {
                    __m256d dk = _mm256_cvtepi32_pd(_mm_loadu_si128((const __m128i *)(sk + i)));
                    _mm256_storeu_pd(ol0 + pos + i, _mm256_fmadd_pd(vstep0, dk, vbase0));
                }
                for (; i < n; i++) ol0[pos + i] = base0_c0 + step0 * (double)sk[i];
            } else {
                for (int64_t i = 0; i < n; i++) {
                    double x0 = (double)(c0_lo + sk[i] * c0_step) + s0;
                    ol0[pos + i] = base0 + g00 * x0;
                    ol1[pos + i] = base1 + g10 * x0;
                    ol2[pos + i] = base2 + g20 * x0;
                }
            }
            pos += n;
        }
    }
    if (use_nt) _mm_sfence();
    return VN_OK;
}
#endif

static inline int emit_maxplus_surv(vn_surv_vec *sv, const vn_bank_tile *bank, int32_t c0_lo, int32_t c0_step,
                                    int32_t c1, int32_t c2, int32_t c3, int32_t k, float val) {
    if (__builtin_expect(sv->n == sv->cap, 0)) {
        int64_t ncap = sv->cap ? sv->cap * 2 : 1024;
        vn_surv_rec *nd = (vn_surv_rec *)realloc(sv->data, (size_t)ncap * sizeof *nd);
        if (!nd) return 0;
        sv->data = nd;
        sv->cap = ncap;
    }
    vn_surv_rec *r = &sv->data[sv->n++];
    int32_t c0 = c0_lo + k * c0_step;
    r->c[0] = c0;
    r->c[1] = c1;
    r->c[2] = c2;
    r->c[3] = c3;
    double x0 = (double)c0 + bank->shift[0];
    double x1 = (double)c1 + bank->shift[1];
    double x2 = (double)c2 + bank->shift[2];
    r->lam[0] = bank->origin[0] + bank->gen[0][0] * x0 + bank->gen[0][1] * x1 + bank->gen[0][2] * x2;
    r->lam[1] = bank->origin[1] + bank->gen[1][0] * x0 + bank->gen[1][1] * x1 + bank->gen[1][2] * x2;
    r->lam[2] = bank->origin[2] + bank->gen[2][0] * x0 + bank->gen[2][1] * x1 + bank->gen[2][2] * x2;
    r->stat = val;
    r->aux = k;
    return 1;
}

/* Write already-sorted per-thread survivor vectors directly into `out` without extra malloc or qsort. */
static vn_status finalize_presorted_survivors(vn_survivors *out, vn_arena *arena, const vn_surv_vec *t_survs,
                                              int n_threads, int64_t total_surv, uint32_t shift_id) {
    if (!out || !arena) return VN_EINVAL;
    if (!out->stat || out->t.cap < total_surv) {
        int32_t stage = out->stage;
        int64_t need = total_surv > 0 ? total_surv : (out->t.cap > 0 ? out->t.cap : 1);
        vn_status st = mp_survivors_alloc_contig(arena, need, stage, out);
        if (st != VN_OK) return st;
    }
    out->t.n = total_surv;
    int64_t pos = 0;
    for (int t = 0; t < n_threads; t++) {
        const vn_surv_rec *src = t_survs[t].data;
        int64_t n = t_survs[t].n;
        for (int64_t i = 0; i < n; i++, pos++) {
            out->t.c[0][pos] = src[i].c[0];
            out->t.c[1][pos] = src[i].c[1];
            out->t.c[2][pos] = src[i].c[2];
            out->t.c[3][pos] = src[i].c[3];
            out->t.lam[0][pos] = src[i].lam[0];
            out->t.lam[1][pos] = src[i].lam[1];
            out->t.lam[2][pos] = src[i].lam[2];
            out->t.parent[pos] = -1;
            out->t.shift_id[pos] = shift_id;
            out->stat[pos] = src[i].stat;
            out->flags[pos] = 0;
            out->cluster[pos] = 0;
            if (out->aux) out->aux[pos] = src[i].aux;
        }
    }
    return VN_OK;
}

/* Vectorized threshold scan on Vf[0..Nf-1], emitting survivors with global index k_off + i. */
static inline int scan_thresh_slice(const float *restrict Vf, int32_t len, int32_t k_off, float thr, int use_avx2,
                                    vn_surv_vec *sv, const vn_bank_tile *bank, int32_t c0_lo, int32_t c0_step,
                                    int32_t c1, int32_t c2, int32_t c3) {
    int32_t i = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        const __m256 tv = _mm256_set1_ps(thr);
        for (; i + 8 <= len; i += 8) {
            __m256 v = _mm256_loadu_ps(Vf + i);
            int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, tv, _CMP_GE_OQ));
            if (__builtin_expect(mask != 0, 0)) {
                float fv[8];
                _mm256_storeu_ps(fv, v);
                while (mask) {
                    int bit = __builtin_ctz(mask);
                    if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, k_off + i + bit, fv[bit])) return 0;
                    mask &= mask - 1;
                }
            }
        }
    }
#else
    (void)use_avx2;
#endif
    for (; i < len; i++) {
        float val = Vf[i];
        if (__builtin_expect(val >= thr, 0)) {
            if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, k_off + i, val)) return 0;
        }
    }
    return 1;
}

#if VN_COMB_AVX2
/* Bit-exact binary-lifting AVX2 sliding-window max over a contiguous L1-resident slice:
 * Given p_base[0 .. W_g + W - 2], computes m[i] = max_{r=0..W-1} p_base[i + r] for i = 0..W_g-1
 * in ceil(log2(W)) pure AVX2 passes using scratch tmp[0 .. W_g + W - 2].
 * If dst != NULL: writes dst[i] = (s_row ? s_row[i] + m[i] : m[i]).
 * Returns the offset `off` such that max(tmp[i], tmp[i + off]) == m[i] for i = 0..W_g-1 (W >= 2). */
static inline int32_t binlift_prep_avx2(const float *p_base, int32_t len_in, int32_t W, float *restrict tmp) {
    int32_t span = 1;
    while (span * 2 < W) span *= 2;
    /* Pass s = 1: p_base -> tmp. */
    int32_t m_len = len_in - 1;
    int32_t j = 0;
    for (; j + 32 <= m_len; j += 32) {
        _mm256_storeu_ps(tmp + j +  0, _mm256_max_ps(_mm256_loadu_ps(p_base + j +  0), _mm256_loadu_ps(p_base + j +  1)));
        _mm256_storeu_ps(tmp + j +  8, _mm256_max_ps(_mm256_loadu_ps(p_base + j +  8), _mm256_loadu_ps(p_base + j +  9)));
        _mm256_storeu_ps(tmp + j + 16, _mm256_max_ps(_mm256_loadu_ps(p_base + j + 16), _mm256_loadu_ps(p_base + j + 17)));
        _mm256_storeu_ps(tmp + j + 24, _mm256_max_ps(_mm256_loadu_ps(p_base + j + 24), _mm256_loadu_ps(p_base + j + 25)));
    }
    for (; j + 8 <= m_len; j += 8) {
        _mm256_storeu_ps(tmp + j, _mm256_max_ps(_mm256_loadu_ps(p_base + j), _mm256_loadu_ps(p_base + j + 1)));
    }
    for (; j < m_len; j++) {
        float x = p_base[j], y = p_base[j + 1];
        tmp[j] = (x > y) ? x : y;
    }
    /* In-place doubling passes s = 2, 4, ..., span/2 (forward j guarantees tmp[j+s] is unread). */
    for (int32_t s = 2; s < span; s *= 2) {
        m_len = len_in - 2 * s + 1;
        j = 0;
        for (; j + 32 <= m_len; j += 32) {
            _mm256_storeu_ps(tmp + j +  0, _mm256_max_ps(_mm256_loadu_ps(tmp + j +  0), _mm256_loadu_ps(tmp + j +  0 + s)));
            _mm256_storeu_ps(tmp + j +  8, _mm256_max_ps(_mm256_loadu_ps(tmp + j +  8), _mm256_loadu_ps(tmp + j +  8 + s)));
            _mm256_storeu_ps(tmp + j + 16, _mm256_max_ps(_mm256_loadu_ps(tmp + j + 16), _mm256_loadu_ps(tmp + j + 16 + s)));
            _mm256_storeu_ps(tmp + j + 24, _mm256_max_ps(_mm256_loadu_ps(tmp + j + 24), _mm256_loadu_ps(tmp + j + 24 + s)));
        }
        for (; j + 8 <= m_len; j += 8) {
            _mm256_storeu_ps(tmp + j, _mm256_max_ps(_mm256_loadu_ps(tmp + j), _mm256_loadu_ps(tmp + j + s)));
        }
        for (; j < m_len; j++) {
            float x = tmp[j], y = tmp[j + s];
            tmp[j] = (x > y) ? x : y;
        }
    }
    return W - span;
}
#endif

/* Fused van Herk running max + emission add: dst[k] = sg[k] + max_{j in [k-a, k+b]} src[j] (eliminates M0). */
static void runmax_vanherk_add(const float *src, const float *sg, float *dst, int32_t Nf,
                               int32_t a, int32_t b, float *restrict Y, float *restrict P, float *restrict S,
                               int use_avx2) {
    if (Nf <= 0) return;
    if (a == 0 && b == 0) {
        if (sg) vec_add_inplace(dst, sg, src, Nf, use_avx2);
        else if (dst != src) memcpy(dst, src, (size_t)Nf * sizeof(float));
        return;
    }
    if (a > Nf - 1) a = Nf - 1;
    if (b > Nf - 1) b = Nf - 1;
    if (a == Nf - 1 && b == Nf - 1) {
        float m = src[0];
        for (int32_t k = 1; k < Nf; k++) if (src[k] > m) m = src[k];
        if (sg) {
            for (int32_t k = 0; k < Nf; k++) dst[k] = sg[k] + m;
        } else {
            for (int32_t k = 0; k < Nf; k++) dst[k] = m;
        }
        return;
    }
    /* Fast path for symmetric delta = 1 (4x unrolled AVX2, writes into Y first only when dst aliases src). */
    if (a == 1 && b == 1 && Nf >= 3) {
        const float *in = src;
        if (dst == src) {
            memcpy(Y, src, (size_t)Nf * sizeof(float));
            in = Y;
        }
        float m0 = (in[0] > in[1]) ? in[0] : in[1];
        dst[0] = sg ? (sg[0] + m0) : m0;
        int32_t k = 1;
#if VN_COMB_AVX2
        if (use_avx2) {
            if (sg) {
                for (; k + 32 <= Nf - 1; k += 32) {
                    __m256 v0 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(in + k - 1), _mm256_loadu_ps(in + k)), _mm256_loadu_ps(in + k + 1));
                    __m256 v1 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(in + k + 7), _mm256_loadu_ps(in + k + 8)), _mm256_loadu_ps(in + k + 9));
                    __m256 v2 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(in + k + 15), _mm256_loadu_ps(in + k + 16)), _mm256_loadu_ps(in + k + 17));
                    __m256 v3 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(in + k + 23), _mm256_loadu_ps(in + k + 24)), _mm256_loadu_ps(in + k + 25));
                    _mm256_storeu_ps(dst + k +  0, _mm256_add_ps(_mm256_loadu_ps(sg + k +  0), v0));
                    _mm256_storeu_ps(dst + k +  8, _mm256_add_ps(_mm256_loadu_ps(sg + k +  8), v1));
                    _mm256_storeu_ps(dst + k + 16, _mm256_add_ps(_mm256_loadu_ps(sg + k + 16), v2));
                    _mm256_storeu_ps(dst + k + 24, _mm256_add_ps(_mm256_loadu_ps(sg + k + 24), v3));
                }
                for (; k + 8 <= Nf - 1; k += 8) {
                    __m256 m = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(in + k - 1), _mm256_loadu_ps(in + k)),
                                             _mm256_loadu_ps(in + k + 1));
                    _mm256_storeu_ps(dst + k, _mm256_add_ps(_mm256_loadu_ps(sg + k), m));
                }
            } else {
                for (; k + 32 <= Nf - 1; k += 32) {
                    __m256 v0 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(in + k - 1), _mm256_loadu_ps(in + k)), _mm256_loadu_ps(in + k + 1));
                    __m256 v1 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(in + k + 7), _mm256_loadu_ps(in + k + 8)), _mm256_loadu_ps(in + k + 9));
                    __m256 v2 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(in + k + 15), _mm256_loadu_ps(in + k + 16)), _mm256_loadu_ps(in + k + 17));
                    __m256 v3 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(in + k + 23), _mm256_loadu_ps(in + k + 24)), _mm256_loadu_ps(in + k + 25));
                    _mm256_storeu_ps(dst + k +  0, v0);
                    _mm256_storeu_ps(dst + k +  8, v1);
                    _mm256_storeu_ps(dst + k + 16, v2);
                    _mm256_storeu_ps(dst + k + 24, v3);
                }
                for (; k + 8 <= Nf - 1; k += 8) {
                    __m256 m = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(in + k - 1), _mm256_loadu_ps(in + k)),
                                             _mm256_loadu_ps(in + k + 1));
                    _mm256_storeu_ps(dst + k, m);
                }
            }
        }
#endif
        for (; k < Nf - 1; k++) {
            float m = (in[k - 1] > in[k]) ? in[k - 1] : in[k];
            if (in[k + 1] > m) m = in[k + 1];
            dst[k] = sg ? (sg[k] + m) : m;
        }
        float me = (in[Nf - 2] > in[Nf - 1]) ? in[Nf - 2] : in[Nf - 1];
        dst[Nf - 1] = sg ? (sg[Nf - 1] + me) : me;
        return;
    }
    const int32_t W = a + b + 1;
#if VN_COMB_AVX2
    /* L1-chunked AVX2 binary-lifting sliding max for medium windows (W <= 65): replaces scalar prefix/suffix van Herk. */
    if (use_avx2 && W >= 2 && W <= 65 && dst != src) {
        enum { BL_CHUNK = 2048 };
        _Alignas(64) float tmp_bl[BL_CHUNK + 80];
        _Alignas(64) float pad_in[BL_CHUNK + 80];
        for (int32_t c = 0; c < Nf; c += BL_CHUNK) {
            int32_t clen = Nf - c;
            if (clen > BL_CHUNK) clen = BL_CHUNK;
            int32_t len_in = clen + a + b;
            const float *p_base;
            if (c >= a && c + clen + b <= Nf) {
                p_base = src + c - a;
            } else {
                int32_t pre = (a > c) ? (a - c) : 0;
                int32_t s_lo = c - a + pre;
                int32_t s_hi = c + clen + b;
                if (s_hi > Nf) s_hi = Nf;
                int32_t copy_n = s_hi - s_lo;
                for (int32_t j = 0; j < pre; j++) pad_in[j] = -FLT_MAX;
                if (copy_n > 0) memcpy(pad_in + pre, src + s_lo, (size_t)copy_n * sizeof(float));
                for (int32_t j = pre + copy_n; j < len_in; j++) pad_in[j] = -FLT_MAX;
                p_base = pad_in;
            }
            int32_t off = binlift_prep_avx2(p_base, len_in, W, tmp_bl);
            int32_t i = 0;
            if (sg) {
                const float *sc = sg + c;
                float *dc = dst + c;
                for (; i + 32 <= clen; i += 32) {
                    __m256 m0 = _mm256_max_ps(_mm256_loadu_ps(tmp_bl + i +  0), _mm256_loadu_ps(tmp_bl + i +  0 + off));
                    __m256 m1 = _mm256_max_ps(_mm256_loadu_ps(tmp_bl + i +  8), _mm256_loadu_ps(tmp_bl + i +  8 + off));
                    __m256 m2 = _mm256_max_ps(_mm256_loadu_ps(tmp_bl + i + 16), _mm256_loadu_ps(tmp_bl + i + 16 + off));
                    __m256 m3 = _mm256_max_ps(_mm256_loadu_ps(tmp_bl + i + 24), _mm256_loadu_ps(tmp_bl + i + 24 + off));
                    _mm256_storeu_ps(dc + i +  0, _mm256_add_ps(_mm256_loadu_ps(sc + i +  0), m0));
                    _mm256_storeu_ps(dc + i +  8, _mm256_add_ps(_mm256_loadu_ps(sc + i +  8), m1));
                    _mm256_storeu_ps(dc + i + 16, _mm256_add_ps(_mm256_loadu_ps(sc + i + 16), m2));
                    _mm256_storeu_ps(dc + i + 24, _mm256_add_ps(_mm256_loadu_ps(sc + i + 24), m3));
                }
                for (; i + 8 <= clen; i += 8) {
                    __m256 mx = _mm256_max_ps(_mm256_loadu_ps(tmp_bl + i), _mm256_loadu_ps(tmp_bl + i + off));
                    _mm256_storeu_ps(dc + i, _mm256_add_ps(_mm256_loadu_ps(sc + i), mx));
                }
                for (; i < clen; i++) {
                    float x = tmp_bl[i], y = tmp_bl[i + off];
                    dc[i] = sc[i] + ((x > y) ? x : y);
                }
            } else {
                float *dc = dst + c;
                for (; i + 32 <= clen; i += 32) {
                    _mm256_storeu_ps(dc + i +  0, _mm256_max_ps(_mm256_loadu_ps(tmp_bl + i +  0), _mm256_loadu_ps(tmp_bl + i +  0 + off)));
                    _mm256_storeu_ps(dc + i +  8, _mm256_max_ps(_mm256_loadu_ps(tmp_bl + i +  8), _mm256_loadu_ps(tmp_bl + i +  8 + off)));
                    _mm256_storeu_ps(dc + i + 16, _mm256_max_ps(_mm256_loadu_ps(tmp_bl + i + 16), _mm256_loadu_ps(tmp_bl + i + 16 + off)));
                    _mm256_storeu_ps(dc + i + 24, _mm256_max_ps(_mm256_loadu_ps(tmp_bl + i + 24), _mm256_loadu_ps(tmp_bl + i + 24 + off)));
                }
                for (; i + 8 <= clen; i += 8) {
                    _mm256_storeu_ps(dc + i, _mm256_max_ps(_mm256_loadu_ps(tmp_bl + i), _mm256_loadu_ps(tmp_bl + i + off)));
                }
                for (; i < clen; i++) {
                    float x = tmp_bl[i], y = tmp_bl[i + off];
                    dc[i] = (x > y) ? x : y;
                }
            }
        }
        return;
    }
#endif
    const int32_t M = (int32_t)VN_ROUND_UP(Nf + a + b, W);
    for (int32_t i = 0; i < a; i++) Y[i] = -FLT_MAX;
    memcpy(Y + a, src, (size_t)Nf * sizeof(float));
    for (int32_t i = a + Nf; i < M; i++) Y[i] = -FLT_MAX;

    for (int32_t p = 0; p < M; p += W) {
        float mp = Y[p];
        P[p] = mp;
        for (int32_t r = 1; r < W; r++) {
            float v = Y[p + r];
            if (v > mp) mp = v;
            P[p + r] = mp;
        }
        float ms = Y[p + W - 1];
        S[p + W - 1] = ms;
        for (int32_t r = W - 2; r >= 0; r--) {
            float v = Y[p + r];
            if (v > ms) ms = v;
            S[p + r] = ms;
        }
    }

    int32_t k = 0;
#if VN_COMB_AVX2
    if (use_avx2) {
        if (sg) {
            for (; k + 8 <= Nf; k += 8) {
                __m256 mx = _mm256_max_ps(_mm256_loadu_ps(S + k), _mm256_loadu_ps(P + k + W - 1));
                _mm256_storeu_ps(dst + k, _mm256_add_ps(_mm256_loadu_ps(sg + k), mx));
            }
        } else {
            for (; k + 8 <= Nf; k += 8) {
                __m256 mx = _mm256_max_ps(_mm256_loadu_ps(S + k), _mm256_loadu_ps(P + k + W - 1));
                _mm256_storeu_ps(dst + k, mx);
            }
        }
    }
#endif
    if (sg) {
        for (; k < Nf; k++) {
            float vs = S[k], vp = P[k + W - 1];
            dst[k] = sg[k] + ((vs > vp) ? vs : vp);
        }
    } else {
        for (; k < Nf; k++) {
            float vs = S[k], vp = P[k + W - 1];
            dst[k] = (vs > vp) ? vs : vp;
        }
    }
}

#if VN_COMB_AVX2
/* L1-tiled trapezoidal fused AVX2 Viterbi for one slab of transitions [g_start, g_end) on frequency tile [k_start, k_end).
 * Bit-identical to runmax_naive / runmax_vanherk + vec_add_inplace across all finite inputs.
 * - init_row: state array before g_start (sg_ptr[0] for first slab, or V_slab from previous slab; NULL means 0.0f).
 * - out_row: if non-NULL (intermediate slab), writes final slab values to out_row[k_start..k_end-1].
 *            if NULL (final slab), fuses final step directly with AVX2 threshold scan (zero writes to dst).
 * - Supports any window with a + b <= 64 via direct 4x-unrolled AVX2 (a=b=1), direct AVX2 (a+b<=4),
 *   or L1-resident binary-lifting AVX2 (a+b>=5). */
#define MP_TILE_K 2048
#define MP_TILE_K_F2 16384
#define MP_J1_TILE_K 2048
#define MP_MAX_HALO 256
#define MP_PAD_L 64
#define MP_BUF_LEN (MP_PAD_L + MP_TILE_K + MP_MAX_HALO + 80)
#define MP_J1_BUF_LEN (MP_PAD_L + MP_J1_TILE_K + MP_MAX_HALO + 80)
#define MP_TLS_F2_CAP (2u * (size_t)(MP_PAD_L + MP_TILE_K_F2 + MP_MAX_HALO + 96))

/* Bounded per-thread warm F2/F3/F4 ping-pong slab (<= ~270 KB/thread, 64B-aligned)
 * eliminating per-call malloc/free/mmap churn when tile_k > MP_TILE_K. */
static _Thread_local float *mp_tls_f2_raw = NULL;
static _Thread_local size_t mp_tls_f2_floats = 0;

static void mp_tls_release(void) {
    free(mp_tls_f2_raw);
    mp_tls_f2_raw = NULL;
    mp_tls_f2_floats = 0;
    while (mp_ks_tls_pool) {
        mp_ks_chunk *nx = mp_ks_tls_pool->next;
        free(mp_ks_tls_pool);
        mp_ks_tls_pool = nx;
    }
    mp_ks_tls_count = 0;
}

static inline int mp_acquire_f2_bufs(size_t buf_len, float **outA, float **outB, float **heap_raw) {
    *heap_raw = NULL;
    size_t stride = (buf_len + 15u) & ~15u;
    size_t need = 2u * stride + 16u;
    float *raw = NULL;
    if (need <= MP_TLS_F2_CAP) {
        if (mp_tls_f2_floats < need) {
            mp_tls_register();
            float *nb = (float *)malloc(need * sizeof(float));
            if (!nb) return 0;
            free(mp_tls_f2_raw);
            mp_tls_f2_raw = nb;
            mp_tls_f2_floats = need;
        }
        raw = mp_tls_f2_raw;
    } else {
        raw = (float *)malloc(need * sizeof(float));
        if (!raw) return 0;
        *heap_raw = raw;
    }
    float *aligned = (float *)(((uintptr_t)raw + 63u) & ~(uintptr_t)63u);
    *outA = aligned;
    *outB = aligned + stride;
    return 1;
}

static inline __m256 mp_max3_pair(__m256 a, __m256 b) {
    __m256 t = _mm256_permute2f128_ps(a, b, 0x21);
    __m256 p1 = _mm256_castsi256_ps(_mm256_alignr_epi8(_mm256_castps_si256(t), _mm256_castps_si256(a), 4));
    __m256 p2 = _mm256_castsi256_ps(_mm256_alignr_epi8(_mm256_castps_si256(t), _mm256_castps_si256(a), 8));
    return _mm256_max_ps(_mm256_max_ps(a, p1), p2);
}

static inline int mp_emit_either(mp_ks_vec *ks_v, vn_surv_vec *sv, const vn_bank_tile *bank, int32_t c0_lo,
                                 int32_t c0_step, int32_t c1, int32_t c2, int32_t c3, int32_t k, float val) {
    if (ks_v) return mp_ks_push(ks_v, k, val);
    return emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, k, val);
}

static int maxplus_slab_tile_j0_avx2(const float *init_row, const float *const *sg_ptr, int32_t g_start, int32_t g_end,
                                     int32_t Nf, int32_t a, int32_t b, int32_t k_start, int32_t k_end, float thr,
                                     float *bufA, float *bufB, float *bufT, float *out_row, mp_ks_vec *ks_v,
                                     vn_surv_vec *sv, const vn_bank_tile *bank, int32_t c0_lo, int32_t c0_step,
                                     int32_t c1, int32_t c2, int32_t c3) {
    const int32_t pad_L = MP_PAD_L;
    const int32_t n_steps = g_end - g_start;

    if (n_steps <= 0) {
        if (out_row) {
            if (init_row) memcpy(out_row + k_start, init_row + k_start, (size_t)(k_end - k_start) * sizeof(float));
            else memset(out_row + k_start, 0, (size_t)(k_end - k_start) * sizeof(float));
            return 1;
        }
        int32_t len = k_end - k_start;
        if (init_row) {
            const float *s0 = init_row + k_start;
            int32_t i = 0;
            const __m256 tv = _mm256_set1_ps(thr);
            for (; i + 8 <= len; i += 8) {
                __m256 v = _mm256_loadu_ps(s0 + i);
                int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, tv, _CMP_GE_OQ));
                if (__builtin_expect(mask != 0, 0)) {
                    float fv[8];
                    _mm256_storeu_ps(fv, v);
                    while (mask) {
                        int bit = __builtin_ctz(mask);
                        if (!mp_emit_either(ks_v, sv, bank, c0_lo, c0_step, c1, c2, c3, k_start + i + bit, fv[bit])) return 0;
                        mask &= mask - 1;
                    }
                }
            }
            for (; i < len; i++) {
                if (__builtin_expect(s0[i] >= thr, 0)) {
                    if (!mp_emit_either(ks_v, sv, bank, c0_lo, c0_step, c1, c2, c3, k_start + i, s0[i])) return 0;
                }
            }
            return 1;
        }
        if (thr <= 0.0f) {
            for (int32_t k = k_start; k < k_end; k++) {
                if (!mp_emit_either(ks_v, sv, bank, c0_lo, c0_step, c1, c2, c3, k, 0.0f)) return 0;
            }
        }
        return 1;
    }

    const int32_t H_L0 = n_steps * a;
    const int32_t H_R0 = n_steps * b;
    int32_t lo_prev = k_start - H_L0;
    if (lo_prev < 0) lo_prev = 0;
    int32_t hi_prev = k_end + H_R0;
    if (hi_prev > Nf) hi_prev = Nf;
    int32_t W_prev = hi_prev - lo_prev;

    float *cur = bufA;
    float *nxt = bufB;

    /* On interior tiles with non-NULL init_row, read init_row directly at step 0 (zero memcpy!). */
    int direct_g0 = (init_row != NULL && lo_prev > 0 && hi_prev < Nf);
    if (!direct_g0) {
        if (init_row) {
            memcpy(cur + pad_L, init_row + lo_prev, (size_t)W_prev * sizeof(float));
        } else {
            memset(cur + pad_L, 0, (size_t)W_prev * sizeof(float));
        }
        if (lo_prev == 0) {
            for (int32_t i = 0; i < pad_L; i++) cur[i] = -FLT_MAX;
        }
        if (hi_prev == Nf) {
            for (int32_t i = 0; i < b + 8; i++) cur[pad_L + W_prev + i] = -FLT_MAX;
        }
    }

    const __m256 vthr = _mm256_set1_ps(thr);

    for (int32_t step = 0; step < n_steps; step++) {
        int32_t g = g_start + step;

        /* 3-step vertical wavefront fusion (F3) for a == 1 && b == 1 non-scan interior passes:
         * cuts bufA/bufB L2 traffic by another 33% (e.g. N=15: 4x3 + 1x2 = 5 passes vs 7; N=160: 53 vs 80). */
        if (a == 1 && b == 1 && step + 2 < n_steps && !(step + 3 == n_steps && out_row == NULL) &&
            sg_ptr[g] != NULL && sg_ptr[g + 1] != NULL && sg_ptr[g + 2] != NULL) {
            int32_t rem3 = n_steps - 3 - step;
            int32_t lo3 = k_start - rem3;
            int32_t hi3 = k_end + rem3;
            if (hi3 - lo3 >= 4096 && lo3 >= 3 && hi3 + 3 <= Nf && lo_prev <= lo3 - 3 && hi_prev >= hi3 + 3) {
                int32_t W3 = hi3 - lo3;
                const float *p_in3 = (step == 0 && direct_g0) ? (init_row + lo3) : (cur + pad_L + (lo3 - lo_prev));
                const float *s0 = sg_ptr[g] + lo3;
                const float *s1 = sg_ptr[g + 1] + lo3;
                const float *s2 = sg_ptr[g + 2] + lo3;
                int is_last_triple = (step + 3 == n_steps);
                float *dst3 = (is_last_triple && out_row != NULL) ? (out_row + lo3) : (nxt + pad_L);
                int32_t i = 0;
                if (W3 >= 34) {
                    __m256 p0 = _mm256_loadu_ps(p_in3 - 3);
                    __m256 p1 = _mm256_loadu_ps(p_in3 + 5);
                    __m256 p2 = _mm256_loadu_ps(p_in3 + 13);
                    __m256 d0 = _mm256_add_ps(_mm256_loadu_ps(s0 - 2), mp_max3_pair(p0, p1));
                    __m256 d1 = _mm256_add_ps(_mm256_loadu_ps(s0 + 6), mp_max3_pair(p1, p2));
                    __m256 e0 = _mm256_add_ps(_mm256_loadu_ps(s1 - 1), mp_max3_pair(d0, d1));
                    for (; i + 34 <= W3; i += 16) {
                        __m256 p3 = _mm256_loadu_ps(p_in3 + i + 21);
                        __m256 p4 = _mm256_loadu_ps(p_in3 + i + 29);
                        __m256 d2 = _mm256_add_ps(_mm256_loadu_ps(s0 + i + 14), mp_max3_pair(p2, p3));
                        __m256 d3 = _mm256_add_ps(_mm256_loadu_ps(s0 + i + 22), mp_max3_pair(p3, p4));
                        __m256 e1 = _mm256_add_ps(_mm256_loadu_ps(s1 + i +  7), mp_max3_pair(d1, d2));
                        __m256 e2 = _mm256_add_ps(_mm256_loadu_ps(s1 + i + 15), mp_max3_pair(d2, d3));
                        _mm256_storeu_ps(dst3 + i + 0, _mm256_add_ps(_mm256_loadu_ps(s2 + i + 0), mp_max3_pair(e0, e1)));
                        _mm256_storeu_ps(dst3 + i + 8, _mm256_add_ps(_mm256_loadu_ps(s2 + i + 8), mp_max3_pair(e1, e2)));
                        p2 = p4;
                        d1 = d3;
                        e0 = e2;
                    }
                }
                for (; i < W3; i++) {
                    float d[5];
                    for (int t = -2; t <= 2; t++) {
                        float m = (p_in3[i + t - 1] > p_in3[i + t]) ? p_in3[i + t - 1] : p_in3[i + t];
                        if (p_in3[i + t + 1] > m) m = p_in3[i + t + 1];
                        d[t + 2] = s0[i + t] + m;
                    }
                    float e[3];
                    for (int t = -1; t <= 1; t++) {
                        float m = (d[t + 1] > d[t + 2]) ? d[t + 1] : d[t + 2];
                        if (d[t + 3] > m) m = d[t + 3];
                        e[t + 1] = s1[i + t] + m;
                    }
                    float m = (e[0] > e[1]) ? e[0] : e[1];
                    if (e[2] > m) m = e[2];
                    dst3[i] = s2[i] + m;
                }
                if (is_last_triple) return 1;
                float *tmp_p = cur; cur = nxt; nxt = tmp_p;
                lo_prev = lo3;
                hi_prev = hi3;
                W_prev = W3;
                step += 2;
                continue;
            }
        }

        /* 2-step vertical wavefront fusion for a == 1 && b == 1 on interior tiles:
         * halves bufA/bufB L1/L2 traffic while streaming 2 DRAM segments simultaneously (98% DRAM-read roofline). */
        if (a == 1 && b == 1 && step + 1 < n_steps && sg_ptr[g] != NULL && sg_ptr[g + 1] != NULL) {
            int32_t rem2 = n_steps - 2 - step;
            int32_t lo2 = k_start - rem2;
            int32_t hi2 = k_end + rem2;
            if (hi2 - lo2 >= 4096 && lo2 >= 2 && hi2 + 2 <= Nf && lo_prev <= lo2 - 2 && hi_prev >= hi2 + 2) {
                int32_t W2 = hi2 - lo2;
                const float *p_in2 = (step == 0 && direct_g0) ? (init_row + lo2) : (cur + pad_L + (lo2 - lo_prev));
                const float *s0 = sg_ptr[g] + lo2;
                const float *s1 = sg_ptr[g + 1] + lo2;
                int is_last_pair = (step + 2 == n_steps);
                int fuse_scan2 = (is_last_pair && out_row == NULL);
                float *dst2 = (is_last_pair && out_row != NULL) ? (out_row + lo2) : (nxt + pad_L);
                int32_t i = 0;
                if (!fuse_scan2) {
                    if (W2 >= 30) {
                        __m256 p0 = _mm256_loadu_ps(p_in2 - 2);
                        __m256 p1 = _mm256_loadu_ps(p_in2 + 6);
                        __m256 d0 = _mm256_add_ps(_mm256_loadu_ps(s0 - 1), mp_max3_pair(p0, p1));
                        for (; i + 30 <= W2; i += 16) {
                            __m256 p2 = _mm256_loadu_ps(p_in2 + i + 14);
                            __m256 p3 = _mm256_loadu_ps(p_in2 + i + 22);
                            __m256 d1 = _mm256_add_ps(_mm256_loadu_ps(s0 + i +  7), mp_max3_pair(p1, p2));
                            __m256 d2 = _mm256_add_ps(_mm256_loadu_ps(s0 + i + 15), mp_max3_pair(p2, p3));
                            _mm256_storeu_ps(dst2 + i + 0, _mm256_add_ps(_mm256_loadu_ps(s1 + i + 0), mp_max3_pair(d0, d1)));
                            _mm256_storeu_ps(dst2 + i + 8, _mm256_add_ps(_mm256_loadu_ps(s1 + i + 8), mp_max3_pair(d1, d2)));
                            p1 = p3;
                            d0 = d2;
                        }
                    }
                    for (; i < W2; i++) {
                        float a0 = (p_in2[i - 2] > p_in2[i - 1]) ? p_in2[i - 2] : p_in2[i - 1];
                        if (p_in2[i] > a0) a0 = p_in2[i];
                        float dm1 = s0[i - 1] + a0;
                        float a1 = (p_in2[i - 1] > p_in2[i]) ? p_in2[i - 1] : p_in2[i];
                        if (p_in2[i + 1] > a1) a1 = p_in2[i + 1];
                        float d0s = s0[i] + a1;
                        float a2 = (p_in2[i] > p_in2[i + 1]) ? p_in2[i] : p_in2[i + 1];
                        if (p_in2[i + 2] > a2) a2 = p_in2[i + 2];
                        float dp1 = s0[i + 1] + a2;
                        float m = (dm1 > d0s) ? dm1 : d0s;
                        if (dp1 > m) m = dp1;
                        dst2[i] = s1[i] + m;
                    }
                    if (is_last_pair) return 1;
                    float *tmp_p = cur; cur = nxt; nxt = tmp_p;
                    lo_prev = lo2;
                    hi_prev = hi2;
                    W_prev = W2;
                    step++;
                    continue;
                } else if (ks_v) {
                    if (W2 >= 30) {
                        __m256 p0 = _mm256_loadu_ps(p_in2 - 2);
                        __m256 p1 = _mm256_loadu_ps(p_in2 + 6);
                        __m256 d0 = _mm256_add_ps(_mm256_loadu_ps(s0 - 1), mp_max3_pair(p0, p1));
                        mp_ks_chunk *ch = ks_v->tail;
                        int32_t kcnt = ch ? ch->n : MP_KS_CHUNK_CAP;
                        int64_t k_added = 0;
                        if (ks_v->n <= 64) {
                            /* Sparse-survivor regime: skip stores when (m0 | m1) == 0; switch mid-tile
                             * to branch-free dense loop once > 64 survivors accumulate on Tile 0. */
                            for (; i + 30 <= W2; i += 16) {
                                __m256 p2 = _mm256_loadu_ps(p_in2 + i + 14);
                                __m256 p3 = _mm256_loadu_ps(p_in2 + i + 22);
                                __m256 d1 = _mm256_add_ps(_mm256_loadu_ps(s0 + i +  7), mp_max3_pair(p1, p2));
                                __m256 d2 = _mm256_add_ps(_mm256_loadu_ps(s0 + i + 15), mp_max3_pair(p2, p3));
                                __m256 v0 = _mm256_add_ps(_mm256_loadu_ps(s1 + i + 0), mp_max3_pair(d0, d1));
                                __m256 v1 = _mm256_add_ps(_mm256_loadu_ps(s1 + i + 8), mp_max3_pair(d1, d2));
                                int m0 = _mm256_movemask_ps(_mm256_cmp_ps(v0, vthr, _CMP_GE_OQ));
                                int m1 = _mm256_movemask_ps(_mm256_cmp_ps(v1, vthr, _CMP_GE_OQ));
                                p1 = p3;
                                d0 = d2;
                                if (__builtin_expect((m0 | m1) != 0, 0)) {
                                    if (__builtin_expect(!ch || kcnt + 16 > MP_KS_CHUNK_CAP, 0)) {
                                        if (ch) { k_added += (int64_t)(kcnt - ch->n); ch->n = kcnt; }
                                        ch = mp_ks_ensure(ks_v, 16);
                                        if (__builtin_expect(!ch, 0)) { ks_v->n += k_added; return 0; }
                                        kcnt = ch->n;
                                    }
                                    kcnt = mp_ks_compress8(ch->k, ch->stat, kcnt, lo2 + i + 0, v0, m0);
                                    kcnt = mp_ks_compress8(ch->k, ch->stat, kcnt, lo2 + i + 8, v1, m1);
                                    if (ks_v->n + k_added + (int64_t)(kcnt - ch->n) > 64) {
                                        i += 16;
                                        break;
                                    }
                                }
                            }
                        }
                        if (i + 30 <= W2) {
                            /* High-survivor regime: 100% branch-free LUT compress-store (zero mask mispredicts). */
                            for (; i + 30 <= W2; i += 16) {
                                __m256 p2 = _mm256_loadu_ps(p_in2 + i + 14);
                                __m256 p3 = _mm256_loadu_ps(p_in2 + i + 22);
                                __m256 d1 = _mm256_add_ps(_mm256_loadu_ps(s0 + i +  7), mp_max3_pair(p1, p2));
                                __m256 d2 = _mm256_add_ps(_mm256_loadu_ps(s0 + i + 15), mp_max3_pair(p2, p3));
                                __m256 v0 = _mm256_add_ps(_mm256_loadu_ps(s1 + i + 0), mp_max3_pair(d0, d1));
                                __m256 v1 = _mm256_add_ps(_mm256_loadu_ps(s1 + i + 8), mp_max3_pair(d1, d2));
                                int m0 = _mm256_movemask_ps(_mm256_cmp_ps(v0, vthr, _CMP_GE_OQ));
                                int m1 = _mm256_movemask_ps(_mm256_cmp_ps(v1, vthr, _CMP_GE_OQ));
                                if (__builtin_expect(!ch || kcnt + 16 > MP_KS_CHUNK_CAP, 0)) {
                                    if (ch) { k_added += (int64_t)(kcnt - ch->n); ch->n = kcnt; }
                                    ch = mp_ks_ensure(ks_v, 16);
                                    if (__builtin_expect(!ch, 0)) { ks_v->n += k_added; return 0; }
                                    kcnt = ch->n;
                                }
                                int32_t c0 = (int32_t)__builtin_popcount((unsigned)m0);
                                int32_t c1 = (int32_t)__builtin_popcount((unsigned)m1);
                                mp_ks_compress8_at(ch->k + kcnt,      ch->stat + kcnt,      lo2 + i + 0, v0, m0);
                                mp_ks_compress8_at(ch->k + kcnt + c0, ch->stat + kcnt + c0, lo2 + i + 8, v1, m1);
                                kcnt += c0 + c1;
                                p1 = p3;
                                d0 = d2;
                            }
                        }
                        if (ch) { k_added += (int64_t)(kcnt - ch->n); ch->n = kcnt; }
                        ks_v->n += k_added;
                    }
                    for (; i < W2; i++) {
                        float a0 = (p_in2[i - 2] > p_in2[i - 1]) ? p_in2[i - 2] : p_in2[i - 1];
                        if (p_in2[i] > a0) a0 = p_in2[i];
                        float dm1 = s0[i - 1] + a0;
                        float a1 = (p_in2[i - 1] > p_in2[i]) ? p_in2[i - 1] : p_in2[i];
                        if (p_in2[i + 1] > a1) a1 = p_in2[i + 1];
                        float d0s = s0[i] + a1;
                        float a2 = (p_in2[i] > p_in2[i + 1]) ? p_in2[i] : p_in2[i + 1];
                        if (p_in2[i + 2] > a2) a2 = p_in2[i + 2];
                        float dp1 = s0[i + 1] + a2;
                        float m = (dm1 > d0s) ? dm1 : d0s;
                        if (dp1 > m) m = dp1;
                        float val = s1[i] + m;
                        if (val >= thr) {
                            if (!mp_ks_push(ks_v, lo2 + i, val)) return 0;
                        }
                    }
                    return 1;
                } else {
                    if (W2 >= 30) {
                        __m256 p0 = _mm256_loadu_ps(p_in2 - 2);
                        __m256 p1 = _mm256_loadu_ps(p_in2 + 6);
                        __m256 d0 = _mm256_add_ps(_mm256_loadu_ps(s0 - 1), mp_max3_pair(p0, p1));
                        for (; i + 30 <= W2; i += 16) {
                            __m256 p2 = _mm256_loadu_ps(p_in2 + i + 14);
                            __m256 p3 = _mm256_loadu_ps(p_in2 + i + 22);
                            __m256 d1 = _mm256_add_ps(_mm256_loadu_ps(s0 + i +  7), mp_max3_pair(p1, p2));
                            __m256 d2 = _mm256_add_ps(_mm256_loadu_ps(s0 + i + 15), mp_max3_pair(p2, p3));
                            __m256 v0 = _mm256_add_ps(_mm256_loadu_ps(s1 + i + 0), mp_max3_pair(d0, d1));
                            __m256 v1 = _mm256_add_ps(_mm256_loadu_ps(s1 + i + 8), mp_max3_pair(d1, d2));
                            int m0 = _mm256_movemask_ps(_mm256_cmp_ps(v0, vthr, _CMP_GE_OQ));
                            int m1 = _mm256_movemask_ps(_mm256_cmp_ps(v1, vthr, _CMP_GE_OQ));
                            if (__builtin_expect(m0 != 0, 0)) {
                                float fv[8];
                                _mm256_storeu_ps(fv, v0);
                                while (m0) {
                                    int bit = __builtin_ctz(m0);
                                    if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, lo2 + i + bit, fv[bit])) return 0;
                                    m0 &= m0 - 1;
                                }
                            }
                            if (__builtin_expect(m1 != 0, 0)) {
                                float fv[8];
                                _mm256_storeu_ps(fv, v1);
                                while (m1) {
                                    int bit = __builtin_ctz(m1);
                                    if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, lo2 + i + 8 + bit, fv[bit])) return 0;
                                    m1 &= m1 - 1;
                                }
                            }
                            p1 = p3;
                            d0 = d2;
                        }
                    }
                    for (; i < W2; i++) {
                        float a0 = (p_in2[i - 2] > p_in2[i - 1]) ? p_in2[i - 2] : p_in2[i - 1];
                        if (p_in2[i] > a0) a0 = p_in2[i];
                        float dm1 = s0[i - 1] + a0;
                        float a1 = (p_in2[i - 1] > p_in2[i]) ? p_in2[i - 1] : p_in2[i];
                        if (p_in2[i + 1] > a1) a1 = p_in2[i + 1];
                        float d0s = s0[i] + a1;
                        float a2 = (p_in2[i] > p_in2[i + 1]) ? p_in2[i] : p_in2[i + 1];
                        if (p_in2[i + 2] > a2) a2 = p_in2[i + 2];
                        float dp1 = s0[i + 1] + a2;
                        float m = (dm1 > d0s) ? dm1 : d0s;
                        if (dp1 > m) m = dp1;
                        float val = s1[i] + m;
                        if (__builtin_expect(val >= thr, 0)) {
                            if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, lo2 + i, val)) return 0;
                        }
                    }
                    return 1;
                }
            }
        }

        int32_t rem = n_steps - 1 - step;
        int32_t lo_g = k_start - rem * a;
        if (lo_g < 0) lo_g = 0;
        int32_t hi_g = k_end + rem * b;
        if (hi_g > Nf) hi_g = Nf;
        int32_t W_g = hi_g - lo_g;
        int32_t shift = lo_g - lo_prev;
        const float *p_in = (step == 0 && direct_g0) ? (init_row + lo_g) : (cur + pad_L + shift);
        const float *s_row = sg_ptr[g] ? (sg_ptr[g] + lo_g) : NULL;
        int is_last_step = (step == n_steps - 1);
        int fuse_scan = (is_last_step && out_row == NULL);
        float *dst = (is_last_step && out_row != NULL) ? (out_row + lo_g) : (nxt + pad_L);

        /* Software double-buffering: stream next segment sg_ptr[g+1] into L2 while computing step g in L1/L2. */
        const float *sn_next = NULL;
        int32_t sn_len = 0;
        if (!is_last_step && sg_ptr[g + 1]) {
            int32_t lo_n = k_start - (rem - 1) * a;
            if (lo_n < 0) lo_n = 0;
            int32_t hi_n = k_end + (rem - 1) * b;
            if (hi_n > Nf) hi_n = Nf;
            sn_next = sg_ptr[g + 1] + lo_n;
            sn_len = hi_n - lo_n;
        }

        /* Note: ks_v is reserved lazily on first surviving 32-element group (zero malloc when 0 survivors). */

        if (a == 1 && b == 1) {
            int32_t i = 0;
            if (!fuse_scan) {
                if (s_row) {
                    if (sn_next) {
                        int32_t n_pf = (W_g < sn_len) ? W_g : sn_len;
                        for (; i + 32 <= n_pf; i += 32) {
                            _mm_prefetch((const char *)(sn_next + i +  0), _MM_HINT_T1);
                            _mm_prefetch((const char *)(sn_next + i + 16), _MM_HINT_T1);
                            __m256 m0 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i - 1), _mm256_loadu_ps(p_in + i)), _mm256_loadu_ps(p_in + i + 1));
                            __m256 m1 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i + 7), _mm256_loadu_ps(p_in + i + 8)), _mm256_loadu_ps(p_in + i + 9));
                            __m256 m2 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i + 15), _mm256_loadu_ps(p_in + i + 16)), _mm256_loadu_ps(p_in + i + 17));
                            __m256 m3 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i + 23), _mm256_loadu_ps(p_in + i + 24)), _mm256_loadu_ps(p_in + i + 25));
                            _mm256_storeu_ps(dst + i +  0, _mm256_add_ps(_mm256_loadu_ps(s_row + i +  0), m0));
                            _mm256_storeu_ps(dst + i +  8, _mm256_add_ps(_mm256_loadu_ps(s_row + i +  8), m1));
                            _mm256_storeu_ps(dst + i + 16, _mm256_add_ps(_mm256_loadu_ps(s_row + i + 16), m2));
                            _mm256_storeu_ps(dst + i + 24, _mm256_add_ps(_mm256_loadu_ps(s_row + i + 24), m3));
                        }
                    }
                    for (; i + 32 <= W_g; i += 32) {
                        __m256 m0 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i - 1), _mm256_loadu_ps(p_in + i)), _mm256_loadu_ps(p_in + i + 1));
                        __m256 m1 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i + 7), _mm256_loadu_ps(p_in + i + 8)), _mm256_loadu_ps(p_in + i + 9));
                        __m256 m2 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i + 15), _mm256_loadu_ps(p_in + i + 16)), _mm256_loadu_ps(p_in + i + 17));
                        __m256 m3 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i + 23), _mm256_loadu_ps(p_in + i + 24)), _mm256_loadu_ps(p_in + i + 25));
                        _mm256_storeu_ps(dst + i +  0, _mm256_add_ps(_mm256_loadu_ps(s_row + i +  0), m0));
                        _mm256_storeu_ps(dst + i +  8, _mm256_add_ps(_mm256_loadu_ps(s_row + i +  8), m1));
                        _mm256_storeu_ps(dst + i + 16, _mm256_add_ps(_mm256_loadu_ps(s_row + i + 16), m2));
                        _mm256_storeu_ps(dst + i + 24, _mm256_add_ps(_mm256_loadu_ps(s_row + i + 24), m3));
                    }
                    for (; i + 8 <= W_g; i += 8) {
                        __m256 m = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i - 1), _mm256_loadu_ps(p_in + i)), _mm256_loadu_ps(p_in + i + 1));
                        _mm256_storeu_ps(dst + i, _mm256_add_ps(_mm256_loadu_ps(s_row + i), m));
                    }
                    for (; i < W_g; i++) {
                        float m = (p_in[i - 1] > p_in[i]) ? p_in[i - 1] : p_in[i];
                        if (p_in[i + 1] > m) m = p_in[i + 1];
                        dst[i] = s_row[i] + m;
                    }
                } else {
                    for (; i + 8 <= W_g; i += 8) {
                        __m256 m = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i - 1), _mm256_loadu_ps(p_in + i)), _mm256_loadu_ps(p_in + i + 1));
                        _mm256_storeu_ps(dst + i, m);
                    }
                    for (; i < W_g; i++) {
                        float m = (p_in[i - 1] > p_in[i]) ? p_in[i - 1] : p_in[i];
                        if (p_in[i + 1] > m) m = p_in[i + 1];
                        dst[i] = m;
                    }
                }
                if (is_last_step) return 1;
            } else if (ks_v) {
                /* 4x-unrolled AVX2 Viterbi + branchless-inner LUT compress-store for n_base == 1. */
                if (s_row) {
                    for (; i + 32 <= W_g; i += 32) {
                        __m256 m0 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i - 1), _mm256_loadu_ps(p_in + i)), _mm256_loadu_ps(p_in + i + 1));
                        __m256 m1 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i + 7), _mm256_loadu_ps(p_in + i + 8)), _mm256_loadu_ps(p_in + i + 9));
                        __m256 m2 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i + 15), _mm256_loadu_ps(p_in + i + 16)), _mm256_loadu_ps(p_in + i + 17));
                        __m256 m3 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i + 23), _mm256_loadu_ps(p_in + i + 24)), _mm256_loadu_ps(p_in + i + 25));
                        __m256 v0 = _mm256_add_ps(_mm256_loadu_ps(s_row + i +  0), m0);
                        __m256 v1 = _mm256_add_ps(_mm256_loadu_ps(s_row + i +  8), m1);
                        __m256 v2 = _mm256_add_ps(_mm256_loadu_ps(s_row + i + 16), m2);
                        __m256 v3 = _mm256_add_ps(_mm256_loadu_ps(s_row + i + 24), m3);
                        int mk0 = _mm256_movemask_ps(_mm256_cmp_ps(v0, vthr, _CMP_GE_OQ));
                        int mk1 = _mm256_movemask_ps(_mm256_cmp_ps(v1, vthr, _CMP_GE_OQ));
                        int mk2 = _mm256_movemask_ps(_mm256_cmp_ps(v2, vthr, _CMP_GE_OQ));
                        int mk3 = _mm256_movemask_ps(_mm256_cmp_ps(v3, vthr, _CMP_GE_OQ));
                        if ((mk0 | mk1 | mk2 | mk3) != 0) {
                            mp_ks_chunk *ch = mp_ks_ensure(ks_v, 32);
                            if (__builtin_expect(!ch, 0)) return 0;
                            int32_t k0 = ch->n;
                            int32_t kcnt = k0;
                            kcnt = mp_ks_compress8(ch->k, ch->stat, kcnt, lo_g + i +  0, v0, mk0);
                            kcnt = mp_ks_compress8(ch->k, ch->stat, kcnt, lo_g + i +  8, v1, mk1);
                            kcnt = mp_ks_compress8(ch->k, ch->stat, kcnt, lo_g + i + 16, v2, mk2);
                            kcnt = mp_ks_compress8(ch->k, ch->stat, kcnt, lo_g + i + 24, v3, mk3);
                            ch->n = kcnt;
                            ks_v->n += (int64_t)(kcnt - k0);
                        }
                    }
                }
                for (; i + 8 <= W_g; i += 8) {
                    __m256 m = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i - 1), _mm256_loadu_ps(p_in + i)), _mm256_loadu_ps(p_in + i + 1));
                    __m256 v = s_row ? _mm256_add_ps(_mm256_loadu_ps(s_row + i), m) : m;
                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, vthr, _CMP_GE_OQ));
                    if (mask != 0) {
                        mp_ks_chunk *ch = mp_ks_ensure(ks_v, 8);
                        if (__builtin_expect(!ch, 0)) return 0;
                        int32_t k0 = ch->n;
                        int32_t kcnt = mp_ks_compress8(ch->k, ch->stat, k0, lo_g + i, v, mask);
                        ch->n = kcnt;
                        ks_v->n += (int64_t)(kcnt - k0);
                    }
                }
                for (; i < W_g; i++) {
                    float m = (p_in[i - 1] > p_in[i]) ? p_in[i - 1] : p_in[i];
                    if (p_in[i + 1] > m) m = p_in[i + 1];
                    float val = s_row ? (s_row[i] + m) : m;
                    if (val >= thr) {
                        if (!mp_ks_push(ks_v, lo_g + i, val)) return 0;
                    }
                }
                return 1;
            } else {
                for (; i + 8 <= W_g; i += 8) {
                    __m256 m = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i - 1), _mm256_loadu_ps(p_in + i)), _mm256_loadu_ps(p_in + i + 1));
                    __m256 v = s_row ? _mm256_add_ps(_mm256_loadu_ps(s_row + i), m) : m;
                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, vthr, _CMP_GE_OQ));
                    if (__builtin_expect(mask != 0, 0)) {
                        float fv[8];
                        _mm256_storeu_ps(fv, v);
                        while (mask) {
                            int bit = __builtin_ctz(mask);
                            if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, lo_g + i + bit, fv[bit])) return 0;
                            mask &= mask - 1;
                        }
                    }
                }
                for (; i < W_g; i++) {
                    float m = (p_in[i - 1] > p_in[i]) ? p_in[i - 1] : p_in[i];
                    if (p_in[i + 1] > m) m = p_in[i + 1];
                    float val = s_row ? (s_row[i] + m) : m;
                    if (__builtin_expect(val >= thr, 0)) {
                        if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, lo_g + i, val)) return 0;
                    }
                }
                return 1;
            }
        } else if (a == 0 && b == 0) {
            int32_t i = 0;
            if (!fuse_scan) {
                if (s_row) {
                    for (; i + 8 <= W_g; i += 8) {
                        _mm256_storeu_ps(dst + i, _mm256_add_ps(_mm256_loadu_ps(s_row + i), _mm256_loadu_ps(p_in + i)));
                    }
                    for (; i < W_g; i++) dst[i] = s_row[i] + p_in[i];
                } else {
                    memcpy(dst, p_in, (size_t)W_g * sizeof(float));
                }
                if (is_last_step) return 1;
            } else if (ks_v) {
                for (; i + 8 <= W_g; i += 8) {
                    __m256 v = s_row ? _mm256_add_ps(_mm256_loadu_ps(s_row + i), _mm256_loadu_ps(p_in + i))
                                     : _mm256_loadu_ps(p_in + i);
                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, vthr, _CMP_GE_OQ));
                    if (mask != 0) {
                        mp_ks_chunk *ch = mp_ks_ensure(ks_v, 8);
                        if (__builtin_expect(!ch, 0)) return 0;
                        int32_t k0 = ch->n;
                        int32_t kcnt = mp_ks_compress8(ch->k, ch->stat, k0, lo_g + i, v, mask);
                        ch->n = kcnt;
                        ks_v->n += (int64_t)(kcnt - k0);
                    }
                }
                for (; i < W_g; i++) {
                    float val = s_row ? (s_row[i] + p_in[i]) : p_in[i];
                    if (val >= thr) {
                        if (!mp_ks_push(ks_v, lo_g + i, val)) return 0;
                    }
                }
                return 1;
            } else {
                for (; i + 8 <= W_g; i += 8) {
                    __m256 v = s_row ? _mm256_add_ps(_mm256_loadu_ps(s_row + i), _mm256_loadu_ps(p_in + i))
                                     : _mm256_loadu_ps(p_in + i);
                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, vthr, _CMP_GE_OQ));
                    if (__builtin_expect(mask != 0, 0)) {
                        float fv[8];
                        _mm256_storeu_ps(fv, v);
                        while (mask) {
                            int bit = __builtin_ctz(mask);
                            if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, lo_g + i + bit, fv[bit])) return 0;
                            mask &= mask - 1;
                        }
                    }
                }
                for (; i < W_g; i++) {
                    float val = s_row ? (s_row[i] + p_in[i]) : p_in[i];
                    if (__builtin_expect(val >= thr, 0)) {
                        if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, lo_g + i, val)) return 0;
                    }
                }
                return 1;
            }
        } else if (a + b <= 4) {
            /* Small asymmetric/symmetric window (W <= 5): direct 1-pass AVX2 sliding max. */
            int32_t i = 0;
            if (!fuse_scan) {
                for (; i + 8 <= W_g; i += 8) {
                    __m256 m = _mm256_loadu_ps(p_in + i - a);
                    for (int32_t d = -a + 1; d <= b; d++) {
                        m = _mm256_max_ps(m, _mm256_loadu_ps(p_in + i + d));
                    }
                    _mm256_storeu_ps(dst + i, s_row ? _mm256_add_ps(_mm256_loadu_ps(s_row + i), m) : m);
                }
                for (; i < W_g; i++) {
                    float m = p_in[i - a];
                    for (int32_t d = -a + 1; d <= b; d++) {
                        if (p_in[i + d] > m) m = p_in[i + d];
                    }
                    dst[i] = s_row ? (s_row[i] + m) : m;
                }
                if (is_last_step) return 1;
            } else if (ks_v) {
                for (; i + 8 <= W_g; i += 8) {
                    __m256 m = _mm256_loadu_ps(p_in + i - a);
                    for (int32_t d = -a + 1; d <= b; d++) {
                        m = _mm256_max_ps(m, _mm256_loadu_ps(p_in + i + d));
                    }
                    __m256 v = s_row ? _mm256_add_ps(_mm256_loadu_ps(s_row + i), m) : m;
                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, vthr, _CMP_GE_OQ));
                    if (mask != 0) {
                        mp_ks_chunk *ch = mp_ks_ensure(ks_v, 8);
                        if (__builtin_expect(!ch, 0)) return 0;
                        int32_t k0 = ch->n;
                        int32_t kcnt = mp_ks_compress8(ch->k, ch->stat, k0, lo_g + i, v, mask);
                        ch->n = kcnt;
                        ks_v->n += (int64_t)(kcnt - k0);
                    }
                }
                for (; i < W_g; i++) {
                    float m = p_in[i - a];
                    for (int32_t d = -a + 1; d <= b; d++) {
                        if (p_in[i + d] > m) m = p_in[i + d];
                    }
                    float val = s_row ? (s_row[i] + m) : m;
                    if (val >= thr) {
                        if (!mp_ks_push(ks_v, lo_g + i, val)) return 0;
                    }
                }
                return 1;
            } else {
                for (; i + 8 <= W_g; i += 8) {
                    __m256 m = _mm256_loadu_ps(p_in + i - a);
                    for (int32_t d = -a + 1; d <= b; d++) {
                        m = _mm256_max_ps(m, _mm256_loadu_ps(p_in + i + d));
                    }
                    __m256 v = s_row ? _mm256_add_ps(_mm256_loadu_ps(s_row + i), m) : m;
                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, vthr, _CMP_GE_OQ));
                    if (__builtin_expect(mask != 0, 0)) {
                        float fv[8];
                        _mm256_storeu_ps(fv, v);
                        while (mask) {
                            int bit = __builtin_ctz(mask);
                            if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, lo_g + i + bit, fv[bit])) return 0;
                            mask &= mask - 1;
                        }
                    }
                }
                for (; i < W_g; i++) {
                    float m = p_in[i - a];
                    for (int32_t d = -a + 1; d <= b; d++) {
                        if (p_in[i + d] > m) m = p_in[i + d];
                    }
                    float val = s_row ? (s_row[i] + m) : m;
                    if (__builtin_expect(val >= thr, 0)) {
                        if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, lo_g + i, val)) return 0;
                    }
                }
                return 1;
            }
        } else {
            /* Medium window (5 <= a + b <= 64): L1-resident binary-lifting AVX2 sliding max in ceil(log2(W)) passes. */
            int32_t W = a + b + 1;
            int32_t off = binlift_prep_avx2(p_in - a, W_g + a + b, W, bufT);
            int32_t i = 0;
            if (!fuse_scan) {
                if (s_row) {
                    for (; i + 32 <= W_g; i += 32) {
                        __m256 m0 = _mm256_max_ps(_mm256_loadu_ps(bufT + i +  0), _mm256_loadu_ps(bufT + i +  0 + off));
                        __m256 m1 = _mm256_max_ps(_mm256_loadu_ps(bufT + i +  8), _mm256_loadu_ps(bufT + i +  8 + off));
                        __m256 m2 = _mm256_max_ps(_mm256_loadu_ps(bufT + i + 16), _mm256_loadu_ps(bufT + i + 16 + off));
                        __m256 m3 = _mm256_max_ps(_mm256_loadu_ps(bufT + i + 24), _mm256_loadu_ps(bufT + i + 24 + off));
                        _mm256_storeu_ps(dst + i +  0, _mm256_add_ps(_mm256_loadu_ps(s_row + i +  0), m0));
                        _mm256_storeu_ps(dst + i +  8, _mm256_add_ps(_mm256_loadu_ps(s_row + i +  8), m1));
                        _mm256_storeu_ps(dst + i + 16, _mm256_add_ps(_mm256_loadu_ps(s_row + i + 16), m2));
                        _mm256_storeu_ps(dst + i + 24, _mm256_add_ps(_mm256_loadu_ps(s_row + i + 24), m3));
                    }
                    for (; i + 8 <= W_g; i += 8) {
                        __m256 m = _mm256_max_ps(_mm256_loadu_ps(bufT + i), _mm256_loadu_ps(bufT + i + off));
                        _mm256_storeu_ps(dst + i, _mm256_add_ps(_mm256_loadu_ps(s_row + i), m));
                    }
                    for (; i < W_g; i++) {
                        float x = bufT[i], y = bufT[i + off];
                        dst[i] = s_row[i] + ((x > y) ? x : y);
                    }
                } else {
                    for (; i + 8 <= W_g; i += 8) {
                        _mm256_storeu_ps(dst + i, _mm256_max_ps(_mm256_loadu_ps(bufT + i), _mm256_loadu_ps(bufT + i + off)));
                    }
                    for (; i < W_g; i++) {
                        float x = bufT[i], y = bufT[i + off];
                        dst[i] = (x > y) ? x : y;
                    }
                }
                if (is_last_step) return 1;
            } else if (ks_v) {
                for (; i + 8 <= W_g; i += 8) {
                    __m256 m = _mm256_max_ps(_mm256_loadu_ps(bufT + i), _mm256_loadu_ps(bufT + i + off));
                    __m256 v = s_row ? _mm256_add_ps(_mm256_loadu_ps(s_row + i), m) : m;
                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, vthr, _CMP_GE_OQ));
                    if (mask != 0) {
                        mp_ks_chunk *ch = mp_ks_ensure(ks_v, 8);
                        if (__builtin_expect(!ch, 0)) return 0;
                        int32_t k0 = ch->n;
                        int32_t kcnt = mp_ks_compress8(ch->k, ch->stat, k0, lo_g + i, v, mask);
                        ch->n = kcnt;
                        ks_v->n += (int64_t)(kcnt - k0);
                    }
                }
                for (; i < W_g; i++) {
                    float x = bufT[i], y = bufT[i + off];
                    float val = s_row ? (s_row[i] + ((x > y) ? x : y)) : ((x > y) ? x : y);
                    if (val >= thr) {
                        if (!mp_ks_push(ks_v, lo_g + i, val)) return 0;
                    }
                }
                return 1;
            } else {
                for (; i + 8 <= W_g; i += 8) {
                    __m256 m = _mm256_max_ps(_mm256_loadu_ps(bufT + i), _mm256_loadu_ps(bufT + i + off));
                    __m256 v = s_row ? _mm256_add_ps(_mm256_loadu_ps(s_row + i), m) : m;
                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, vthr, _CMP_GE_OQ));
                    if (__builtin_expect(mask != 0, 0)) {
                        float fv[8];
                        _mm256_storeu_ps(fv, v);
                        while (mask) {
                            int bit = __builtin_ctz(mask);
                            if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, lo_g + i + bit, fv[bit])) return 0;
                            mask &= mask - 1;
                        }
                    }
                }
                for (; i < W_g; i++) {
                    float x = bufT[i], y = bufT[i + off];
                    float val = s_row ? (s_row[i] + ((x > y) ? x : y)) : ((x > y) ? x : y);
                    if (__builtin_expect(val >= thr, 0)) {
                        if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, lo_g + i, val)) return 0;
                    }
                }
                return 1;
            }
        }

        if (lo_g == 0) {
            for (int32_t j = 0; j < pad_L; j++) nxt[j] = -FLT_MAX;
        }
        if (hi_g == Nf) {
            for (int32_t j = 0; j < b + 8; j++) nxt[pad_L + W_g + j] = -FLT_MAX;
        }
        float *tmp = cur; cur = nxt; nxt = tmp;
        lo_prev = lo_g;
        hi_prev = hi_g;
        W_prev = W_g;
    }
    return 1;
}

/* L1-resident AVX2 sliding max: dst[i] = max_{d in [-a, b]} p_in[i + d] for i in [0, len).
 * Caller guarantees p_in[-a .. len - 1 + b] is valid (padded with -FLT_MAX outside [0, Nf)). */
static inline void mp_l1_runmax_avx2(const float *restrict p_in, int32_t len, int32_t a, int32_t b,
                                     float *restrict bufT, float *restrict dst) {
    int32_t i = 0;
    if (a == 1 && b == 1) {
        for (; i + 32 <= len; i += 32) {
            _mm256_storeu_ps(dst + i +  0, _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i - 1), _mm256_loadu_ps(p_in + i)), _mm256_loadu_ps(p_in + i + 1)));
            _mm256_storeu_ps(dst + i +  8, _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i + 7), _mm256_loadu_ps(p_in + i + 8)), _mm256_loadu_ps(p_in + i + 9)));
            _mm256_storeu_ps(dst + i + 16, _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i + 15), _mm256_loadu_ps(p_in + i + 16)), _mm256_loadu_ps(p_in + i + 17)));
            _mm256_storeu_ps(dst + i + 24, _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i + 23), _mm256_loadu_ps(p_in + i + 24)), _mm256_loadu_ps(p_in + i + 25)));
        }
        for (; i + 8 <= len; i += 8) {
            _mm256_storeu_ps(dst + i, _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p_in + i - 1), _mm256_loadu_ps(p_in + i)), _mm256_loadu_ps(p_in + i + 1)));
        }
        for (; i < len; i++) {
            float m = (p_in[i - 1] > p_in[i]) ? p_in[i - 1] : p_in[i];
            if (p_in[i + 1] > m) m = p_in[i + 1];
            dst[i] = m;
        }
    } else if (a == 0 && b == 0) {
        memcpy(dst, p_in, (size_t)len * sizeof(float));
    } else if (a + b <= 4) {
        for (; i + 8 <= len; i += 8) {
            __m256 m = _mm256_loadu_ps(p_in + i - a);
            for (int32_t d = -a + 1; d <= b; d++) m = _mm256_max_ps(m, _mm256_loadu_ps(p_in + i + d));
            _mm256_storeu_ps(dst + i, m);
        }
        for (; i < len; i++) {
            float m = p_in[i - a];
            for (int32_t d = -a + 1; d <= b; d++) if (p_in[i + d] > m) m = p_in[i + d];
            dst[i] = m;
        }
    } else {
        int32_t W = a + b + 1;
        int32_t off = binlift_prep_avx2(p_in - a, len + a + b, W, bufT);
        for (; i + 32 <= len; i += 32) {
            _mm256_storeu_ps(dst + i +  0, _mm256_max_ps(_mm256_loadu_ps(bufT + i +  0), _mm256_loadu_ps(bufT + i +  0 + off)));
            _mm256_storeu_ps(dst + i +  8, _mm256_max_ps(_mm256_loadu_ps(bufT + i +  8), _mm256_loadu_ps(bufT + i +  8 + off)));
            _mm256_storeu_ps(dst + i + 16, _mm256_max_ps(_mm256_loadu_ps(bufT + i + 16), _mm256_loadu_ps(bufT + i + 16 + off)));
            _mm256_storeu_ps(dst + i + 24, _mm256_max_ps(_mm256_loadu_ps(bufT + i + 24), _mm256_loadu_ps(bufT + i + 24 + off)));
        }
        for (; i + 8 <= len; i += 8) {
            _mm256_storeu_ps(dst + i, _mm256_max_ps(_mm256_loadu_ps(bufT + i), _mm256_loadu_ps(bufT + i + off)));
        }
        for (; i < len; i++) {
            float x = bufT[i], y = bufT[i + off];
            dst[i] = (x > y) ? x : y;
        }
    }
}

/* L1-tiled trapezoidal fused AVX2 Viterbi for J == 1 (1 allowed glitch jump of +/- Jc bins).
 * Exact (0.0f bit-identical to naive / vanherk). Because at most 1 jump occurs across the entire track,
 * V0's halo grows only by (da, db) once plus (a, b) per step, keeping multi-step slabs in L1D. */
static int maxplus_slab_tile_j1_avx2(const float *init_v0, const float *init_v1, const float *const *sg_ptr,
                                     int32_t g_start, int32_t g_end, int32_t Nf, int32_t a, int32_t b, int32_t Jc,
                                     int32_t k_start, int32_t k_end, float thr,
                                     float *buf0A, float *buf0B, float *buf1A, float *buf1B, float *bufMJ, float *bufT,
                                     float *out_v0, float *out_v1, mp_ks_vec *ks_v, vn_surv_vec *sv,
                                     const vn_bank_tile *bank, int32_t c0_lo, int32_t c0_step,
                                     int32_t c1, int32_t c2, int32_t c3) {
    const int32_t pad_L = MP_PAD_L;
    const int32_t n_steps = g_end - g_start;
    if (n_steps <= 0) {
        if (out_v0) {
            if (init_v0) memcpy(out_v0 + k_start, init_v0 + k_start, (size_t)(k_end - k_start) * sizeof(float));
            else memset(out_v0 + k_start, 0, (size_t)(k_end - k_start) * sizeof(float));
        }
        return maxplus_slab_tile_j0_avx2(init_v1, sg_ptr, g_start, g_end, Nf, a, b, k_start, k_end, thr,
                                         buf1A, buf1B, bufT, out_v1, ks_v, sv, bank, c0_lo, c0_step, c1, c2, c3);
    }

    const int32_t a_j = (Jc > a) ? Jc : a;
    const int32_t b_j = (Jc > b) ? Jc : b;
    const int32_t da = a_j - a;
    const int32_t db = b_j - b;

    int32_t lo1_prev = k_start - n_steps * a;
    if (lo1_prev < 0) lo1_prev = 0;
    int32_t hi1_prev = k_end + n_steps * b;
    if (hi1_prev > Nf) hi1_prev = Nf;
    int32_t W1_prev = hi1_prev - lo1_prev;

    int32_t lo0_prev = k_start - (n_steps * a + da);
    if (lo0_prev < 0) lo0_prev = 0;
    int32_t hi0_prev = k_end + (n_steps * b + db);
    if (hi0_prev > Nf) hi0_prev = Nf;
    int32_t W0_prev = hi0_prev - lo0_prev;

    float *cur0 = buf0A, *nxt0 = buf0B;
    float *cur1 = buf1A, *nxt1 = buf1B;

    if (init_v0) memcpy(cur0 + pad_L, init_v0 + lo0_prev, (size_t)W0_prev * sizeof(float));
    else memset(cur0 + pad_L, 0, (size_t)W0_prev * sizeof(float));
    if (lo0_prev == 0) for (int32_t i = 0; i < pad_L; i++) cur0[i] = -FLT_MAX;
    if (hi0_prev == Nf) for (int32_t i = 0; i < b_j + 8; i++) cur0[pad_L + W0_prev + i] = -FLT_MAX;

    if (init_v1) memcpy(cur1 + pad_L, init_v1 + lo1_prev, (size_t)W1_prev * sizeof(float));
    else memset(cur1 + pad_L, 0, (size_t)W1_prev * sizeof(float));
    if (lo1_prev == 0) for (int32_t i = 0; i < pad_L; i++) cur1[i] = -FLT_MAX;
    if (hi1_prev == Nf) for (int32_t i = 0; i < b + 8; i++) cur1[pad_L + W1_prev + i] = -FLT_MAX;

    const __m256 vthr = _mm256_set1_ps(thr);

    for (int32_t step = 0; step < n_steps; step++) {
        int32_t g = g_start + step;
        int32_t rem = n_steps - 1 - step;
        int is_last = (rem == 0);
        int fuse_scan = (is_last && out_v1 == NULL);

        int32_t lo1 = k_start - rem * a;
        if (lo1 < 0) lo1 = 0;
        int32_t hi1 = k_end + rem * b;
        if (hi1 > Nf) hi1 = Nf;
        int32_t W1 = hi1 - lo1;

        int32_t lo0 = k_start - (rem > 0 ? (rem * a + da) : 0);
        if (lo0 < 0) lo0 = 0;
        int32_t hi0 = k_end + (rem > 0 ? (rem * b + db) : 0);
        if (hi0 > Nf) hi0 = Nf;
        int32_t W0 = hi0 - lo0;

        /* 1. Compute jump candidate MJ[0..W1-1] = max_{[-Jc, +Jc]} cur0 over [lo1, hi1). */
        const float *p0_for_v1 = cur0 + pad_L + (lo1 - lo0_prev);
        mp_l1_runmax_avx2(p0_for_v1, W1, Jc, Jc, bufT, bufMJ);

        /* 2. Update V0 over [lo0, hi0) if needed by future steps or intermediate slab output. */
        if (!fuse_scan) {
            const float *p0_for_v0 = cur0 + pad_L + (lo0 - lo0_prev);
            const float *s0 = sg_ptr[g] ? (sg_ptr[g] + lo0) : NULL;
            float *dst0 = (is_last && out_v0) ? (out_v0 + lo0) : (nxt0 + pad_L);
            if (a == 1 && b == 1) {
                int32_t i = 0;
                if (s0) {
                    for (; i + 32 <= W0; i += 32) {
                        __m256 m0 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p0_for_v0 + i - 1), _mm256_loadu_ps(p0_for_v0 + i)), _mm256_loadu_ps(p0_for_v0 + i + 1));
                        __m256 m1 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p0_for_v0 + i + 7), _mm256_loadu_ps(p0_for_v0 + i + 8)), _mm256_loadu_ps(p0_for_v0 + i + 9));
                        __m256 m2 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p0_for_v0 + i + 15), _mm256_loadu_ps(p0_for_v0 + i + 16)), _mm256_loadu_ps(p0_for_v0 + i + 17));
                        __m256 m3 = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p0_for_v0 + i + 23), _mm256_loadu_ps(p0_for_v0 + i + 24)), _mm256_loadu_ps(p0_for_v0 + i + 25));
                        _mm256_storeu_ps(dst0 + i +  0, _mm256_add_ps(_mm256_loadu_ps(s0 + i +  0), m0));
                        _mm256_storeu_ps(dst0 + i +  8, _mm256_add_ps(_mm256_loadu_ps(s0 + i +  8), m1));
                        _mm256_storeu_ps(dst0 + i + 16, _mm256_add_ps(_mm256_loadu_ps(s0 + i + 16), m2));
                        _mm256_storeu_ps(dst0 + i + 24, _mm256_add_ps(_mm256_loadu_ps(s0 + i + 24), m3));
                    }
                    for (; i + 8 <= W0; i += 8) {
                        __m256 m = _mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p0_for_v0 + i - 1), _mm256_loadu_ps(p0_for_v0 + i)), _mm256_loadu_ps(p0_for_v0 + i + 1));
                        _mm256_storeu_ps(dst0 + i, _mm256_add_ps(_mm256_loadu_ps(s0 + i), m));
                    }
                    for (; i < W0; i++) {
                        float m = (p0_for_v0[i - 1] > p0_for_v0[i]) ? p0_for_v0[i - 1] : p0_for_v0[i];
                        if (p0_for_v0[i + 1] > m) m = p0_for_v0[i + 1];
                        dst0[i] = s0[i] + m;
                    }
                } else {
                    mp_l1_runmax_avx2(p0_for_v0, W0, 1, 1, bufT, dst0);
                }
            } else {
                mp_l1_runmax_avx2(p0_for_v0, W0, a, b, bufT, dst0);
                if (s0) {
                    int32_t i = 0;
                    for (; i + 8 <= W0; i += 8) {
                        _mm256_storeu_ps(dst0 + i, _mm256_add_ps(_mm256_loadu_ps(s0 + i), _mm256_loadu_ps(dst0 + i)));
                    }
                    for (; i < W0; i++) dst0[i] = s0[i] + dst0[i];
                }
            }
            if (!is_last) {
                if (lo0 == 0) for (int32_t j = 0; j < pad_L; j++) nxt0[j] = -FLT_MAX;
                if (hi0 == Nf) for (int32_t j = 0; j < b_j + 8; j++) nxt0[pad_L + W0 + j] = -FLT_MAX;
            }
        }

        /* 3. Update V1 over [lo1, hi1): V1' = s1 + max(runmax(V1, a, b), MJ). */
        const float *p1_for_v1 = cur1 + pad_L + (lo1 - lo1_prev);
        const float *s1 = sg_ptr[g] ? (sg_ptr[g] + lo1) : NULL;
        float *dst1 = (is_last && out_v1) ? (out_v1 + lo1) : (nxt1 + pad_L);

        if (a == 1 && b == 1) {
            int32_t i = 0;
            if (!fuse_scan) {
                if (s1) {
                    for (; i + 32 <= W1; i += 32) {
                        __m256 m0 = _mm256_max_ps(_mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p1_for_v1 + i - 1), _mm256_loadu_ps(p1_for_v1 + i)), _mm256_loadu_ps(p1_for_v1 + i + 1)), _mm256_loadu_ps(bufMJ + i + 0));
                        __m256 m1 = _mm256_max_ps(_mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p1_for_v1 + i + 7), _mm256_loadu_ps(p1_for_v1 + i + 8)), _mm256_loadu_ps(p1_for_v1 + i + 9)), _mm256_loadu_ps(bufMJ + i + 8));
                        __m256 m2 = _mm256_max_ps(_mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p1_for_v1 + i + 15), _mm256_loadu_ps(p1_for_v1 + i + 16)), _mm256_loadu_ps(p1_for_v1 + i + 17)), _mm256_loadu_ps(bufMJ + i + 16));
                        __m256 m3 = _mm256_max_ps(_mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p1_for_v1 + i + 23), _mm256_loadu_ps(p1_for_v1 + i + 24)), _mm256_loadu_ps(p1_for_v1 + i + 25)), _mm256_loadu_ps(bufMJ + i + 24));
                        _mm256_storeu_ps(dst1 + i +  0, _mm256_add_ps(_mm256_loadu_ps(s1 + i +  0), m0));
                        _mm256_storeu_ps(dst1 + i +  8, _mm256_add_ps(_mm256_loadu_ps(s1 + i +  8), m1));
                        _mm256_storeu_ps(dst1 + i + 16, _mm256_add_ps(_mm256_loadu_ps(s1 + i + 16), m2));
                        _mm256_storeu_ps(dst1 + i + 24, _mm256_add_ps(_mm256_loadu_ps(s1 + i + 24), m3));
                    }
                    for (; i + 8 <= W1; i += 8) {
                        __m256 m = _mm256_max_ps(_mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p1_for_v1 + i - 1), _mm256_loadu_ps(p1_for_v1 + i)), _mm256_loadu_ps(p1_for_v1 + i + 1)), _mm256_loadu_ps(bufMJ + i));
                        _mm256_storeu_ps(dst1 + i, _mm256_add_ps(_mm256_loadu_ps(s1 + i), m));
                    }
                    for (; i < W1; i++) {
                        float m = (p1_for_v1[i - 1] > p1_for_v1[i]) ? p1_for_v1[i - 1] : p1_for_v1[i];
                        if (p1_for_v1[i + 1] > m) m = p1_for_v1[i + 1];
                        if (bufMJ[i] > m) m = bufMJ[i];
                        dst1[i] = s1[i] + m;
                    }
                } else {
                    for (; i + 8 <= W1; i += 8) {
                        __m256 m = _mm256_max_ps(_mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p1_for_v1 + i - 1), _mm256_loadu_ps(p1_for_v1 + i)), _mm256_loadu_ps(p1_for_v1 + i + 1)), _mm256_loadu_ps(bufMJ + i));
                        _mm256_storeu_ps(dst1 + i, m);
                    }
                    for (; i < W1; i++) {
                        float m = (p1_for_v1[i - 1] > p1_for_v1[i]) ? p1_for_v1[i - 1] : p1_for_v1[i];
                        if (p1_for_v1[i + 1] > m) m = p1_for_v1[i + 1];
                        if (bufMJ[i] > m) m = bufMJ[i];
                        dst1[i] = m;
                    }
                }
                if (is_last) return 1;
            } else {
                for (; i + 32 <= W1; i += 32) {
                    __m256 m0 = _mm256_max_ps(_mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p1_for_v1 + i - 1), _mm256_loadu_ps(p1_for_v1 + i)), _mm256_loadu_ps(p1_for_v1 + i + 1)), _mm256_loadu_ps(bufMJ + i + 0));
                    __m256 m1 = _mm256_max_ps(_mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p1_for_v1 + i + 7), _mm256_loadu_ps(p1_for_v1 + i + 8)), _mm256_loadu_ps(p1_for_v1 + i + 9)), _mm256_loadu_ps(bufMJ + i + 8));
                    __m256 m2 = _mm256_max_ps(_mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p1_for_v1 + i + 15), _mm256_loadu_ps(p1_for_v1 + i + 16)), _mm256_loadu_ps(p1_for_v1 + i + 17)), _mm256_loadu_ps(bufMJ + i + 16));
                    __m256 m3 = _mm256_max_ps(_mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p1_for_v1 + i + 23), _mm256_loadu_ps(p1_for_v1 + i + 24)), _mm256_loadu_ps(p1_for_v1 + i + 25)), _mm256_loadu_ps(bufMJ + i + 24));
                    __m256 v0 = s1 ? _mm256_add_ps(_mm256_loadu_ps(s1 + i +  0), m0) : m0;
                    __m256 v1 = s1 ? _mm256_add_ps(_mm256_loadu_ps(s1 + i +  8), m1) : m1;
                    __m256 v2 = s1 ? _mm256_add_ps(_mm256_loadu_ps(s1 + i + 16), m2) : m2;
                    __m256 v3 = s1 ? _mm256_add_ps(_mm256_loadu_ps(s1 + i + 24), m3) : m3;
                    int mk0 = _mm256_movemask_ps(_mm256_cmp_ps(v0, vthr, _CMP_GE_OQ));
                    int mk1 = _mm256_movemask_ps(_mm256_cmp_ps(v1, vthr, _CMP_GE_OQ));
                    int mk2 = _mm256_movemask_ps(_mm256_cmp_ps(v2, vthr, _CMP_GE_OQ));
                    int mk3 = _mm256_movemask_ps(_mm256_cmp_ps(v3, vthr, _CMP_GE_OQ));
                    if ((mk0 | mk1 | mk2 | mk3) != 0) {
                        if (ks_v) {
                            mp_ks_chunk *ch = mp_ks_ensure(ks_v, 32);
                            if (__builtin_expect(!ch, 0)) return 0;
                            int32_t k0 = ch->n;
                            int32_t kcnt = k0;
                            kcnt = mp_ks_compress8(ch->k, ch->stat, kcnt, lo1 + i +  0, v0, mk0);
                            kcnt = mp_ks_compress8(ch->k, ch->stat, kcnt, lo1 + i +  8, v1, mk1);
                            kcnt = mp_ks_compress8(ch->k, ch->stat, kcnt, lo1 + i + 16, v2, mk2);
                            kcnt = mp_ks_compress8(ch->k, ch->stat, kcnt, lo1 + i + 24, v3, mk3);
                            ch->n = kcnt;
                            ks_v->n += (int64_t)(kcnt - k0);
                        } else {
                            __m256 vs[4] = {v0, v1, v2, v3};
                            int mks[4] = {mk0, mk1, mk2, mk3};
                            for (int u = 0; u < 4; u++) {
                                int m = mks[u];
                                if (m) {
                                    float fv[8];
                                    _mm256_storeu_ps(fv, vs[u]);
                                    while (m) {
                                        int bit = __builtin_ctz(m);
                                        if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, lo1 + i + u * 8 + bit, fv[bit])) return 0;
                                        m &= m - 1;
                                    }
                                }
                            }
                        }
                    }
                }
                for (; i + 8 <= W1; i += 8) {
                    __m256 m = _mm256_max_ps(_mm256_max_ps(_mm256_max_ps(_mm256_loadu_ps(p1_for_v1 + i - 1), _mm256_loadu_ps(p1_for_v1 + i)), _mm256_loadu_ps(p1_for_v1 + i + 1)), _mm256_loadu_ps(bufMJ + i));
                    __m256 v = s1 ? _mm256_add_ps(_mm256_loadu_ps(s1 + i), m) : m;
                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, vthr, _CMP_GE_OQ));
                    if (mask != 0) {
                        if (ks_v) {
                            mp_ks_chunk *ch = mp_ks_ensure(ks_v, 8);
                            if (__builtin_expect(!ch, 0)) return 0;
                            int32_t k0 = ch->n;
                            int32_t kcnt = mp_ks_compress8(ch->k, ch->stat, k0, lo1 + i, v, mask);
                            ch->n = kcnt;
                            ks_v->n += (int64_t)(kcnt - k0);
                        } else {
                            float fv[8];
                            _mm256_storeu_ps(fv, v);
                            while (mask) {
                                int bit = __builtin_ctz(mask);
                                if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, lo1 + i + bit, fv[bit])) return 0;
                                mask &= mask - 1;
                            }
                        }
                    }
                }
                for (; i < W1; i++) {
                    float m = (p1_for_v1[i - 1] > p1_for_v1[i]) ? p1_for_v1[i - 1] : p1_for_v1[i];
                    if (p1_for_v1[i + 1] > m) m = p1_for_v1[i + 1];
                    if (bufMJ[i] > m) m = bufMJ[i];
                    float val = s1 ? (s1[i] + m) : m;
                    if (val >= thr) {
                        if (!mp_emit_either(ks_v, sv, bank, c0_lo, c0_step, c1, c2, c3, lo1 + i, val)) return 0;
                    }
                }
                return 1;
            }
        } else {
            mp_l1_runmax_avx2(p1_for_v1, W1, a, b, bufT, dst1);
            int32_t i = 0;
            if (!fuse_scan) {
                if (s1) {
                    for (; i + 8 <= W1; i += 8) {
                        __m256 mx = _mm256_max_ps(_mm256_loadu_ps(dst1 + i), _mm256_loadu_ps(bufMJ + i));
                        _mm256_storeu_ps(dst1 + i, _mm256_add_ps(_mm256_loadu_ps(s1 + i), mx));
                    }
                    for (; i < W1; i++) {
                        float mx = (dst1[i] > bufMJ[i]) ? dst1[i] : bufMJ[i];
                        dst1[i] = s1[i] + mx;
                    }
                } else {
                    for (; i + 8 <= W1; i += 8) {
                        _mm256_storeu_ps(dst1 + i, _mm256_max_ps(_mm256_loadu_ps(dst1 + i), _mm256_loadu_ps(bufMJ + i)));
                    }
                    for (; i < W1; i++) if (bufMJ[i] > dst1[i]) dst1[i] = bufMJ[i];
                }
                if (is_last) return 1;
            } else {
                for (; i + 8 <= W1; i += 8) {
                    __m256 mx = _mm256_max_ps(_mm256_loadu_ps(dst1 + i), _mm256_loadu_ps(bufMJ + i));
                    __m256 v = s1 ? _mm256_add_ps(_mm256_loadu_ps(s1 + i), mx) : mx;
                    int mask = _mm256_movemask_ps(_mm256_cmp_ps(v, vthr, _CMP_GE_OQ));
                    if (mask != 0) {
                        if (ks_v) {
                            mp_ks_chunk *ch = mp_ks_ensure(ks_v, 8);
                            if (__builtin_expect(!ch, 0)) return 0;
                            int32_t k0 = ch->n;
                            int32_t kcnt = mp_ks_compress8(ch->k, ch->stat, k0, lo1 + i, v, mask);
                            ch->n = kcnt;
                            ks_v->n += (int64_t)(kcnt - k0);
                        } else {
                            float fv[8];
                            _mm256_storeu_ps(fv, v);
                            while (mask) {
                                int bit = __builtin_ctz(mask);
                                if (!emit_maxplus_surv(sv, bank, c0_lo, c0_step, c1, c2, c3, lo1 + i + bit, fv[bit])) return 0;
                                mask &= mask - 1;
                            }
                        }
                    }
                }
                for (; i < W1; i++) {
                    float mx = (dst1[i] > bufMJ[i]) ? dst1[i] : bufMJ[i];
                    float val = s1 ? (s1[i] + mx) : mx;
                    if (val >= thr) {
                        if (!mp_emit_either(ks_v, sv, bank, c0_lo, c0_step, c1, c2, c3, lo1 + i, val)) return 0;
                    }
                }
                return 1;
            }
        }

        if (lo1 == 0) for (int32_t j = 0; j < pad_L; j++) nxt1[j] = -FLT_MAX;
        if (hi1 == Nf) for (int32_t j = 0; j < b + 8; j++) nxt1[pad_L + W1 + j] = -FLT_MAX;
        float *t0 = cur0; cur0 = nxt0; nxt0 = t0;
        float *t1 = cur1; cur1 = nxt1; nxt1 = t1;
        lo0_prev = lo0; hi0_prev = hi0; W0_prev = W0;
        lo1_prev = lo1; hi1_prev = hi1; W1_prev = W1;
    }
    return 1;
}
#endif

/* Fill emission row S_g[0..Nf-1] for segment s along baseline (f0, fd, fdd), returning zero-copy ptr or buf. */
static const float *fetch_emission_row(const vn_segspectra *sp, const vn_col_lookup *col_lk, int32_t s, double f0,
                                       double fd, double fdd, double f_step, double inv_df, int32_t Nf, float *buf) {
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    if (sp->seg_active && !sp->seg_active[s]) {
        memset(buf, 0, (size_t)Nf * sizeof(float));
        return buf;
    }
    double t = sp->t_mid[s];
    int32_t ci = vn_col_lookup_find(col_lk, fd + fdd * t, fdd);
    double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
    int64_t k0s = sp->k0 ? sp->k0[s] : 0;
    const float *row = sp->data + ((size_t)s * (size_t)sp->n_col + (size_t)ci) * (size_t)sp->stride;
    double nu0 = f0 + fd * t + 0.5 * fdd * t * t;
    double step_bins = f_step * inv_df;

    if (fabs(step_bins - 1.0) <= 1.0e-7) {
        int64_t b0 = (int64_t)floor(nu0 * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
        if (b0 >= 0 && b0 + (int64_t)Nf <= row_len) {
            return row + b0;
        }
        memset(buf, 0, (size_t)Nf * sizeof(float));
        int64_t dst_lo = 0, src_lo = b0;
        if (src_lo < 0) {
            dst_lo = -src_lo;
            src_lo = 0;
        }
        int64_t copy_len = (int64_t)Nf - dst_lo;
        if (src_lo + copy_len > row_len) copy_len = row_len - src_lo;
        if (copy_len > 0 && dst_lo < (int64_t)Nf) {
            memcpy(buf + dst_lo, row + src_lo, (size_t)copy_len * sizeof(float));
        }
        return buf;
    }

    for (int32_t k = 0; k < Nf; k++) {
        double nu = nu0 + (double)k * f_step;
        int64_t idx = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
        buf[k] = (idx >= 0 && idx < row_len) ? row[idx] : 0.0f;
    }
    return buf;
}

static vn_status validate_maxplus_spec(const vn_combine_spec *spec) {
    if (spec->delta_minus < 0 || spec->delta_plus < 0) return VN_EINVAL;
    if (spec->J < 0 || spec->J > 1) return VN_EINVAL;
    if (spec->J == 1 && spec->J_cells < 1) return VN_EINVAL;
    if (spec->G < 0) return VN_EINVAL;
    return VN_OK;
}

static vn_status init_maxplus_emission(const vn_combine_spec *spec, const vn_segspectra *sp, int *is_coh_out,
                                       int32_t *G_out, vn_coh_block_ctx *coh_ctx, vn_col_lookup *col_lk) {
    *is_coh_out = 0;
    *G_out = 1;
    memset(coh_ctx, 0, sizeof *coh_ctx);
    memset(col_lk, 0, sizeof *col_lk);
    if (!sp) return VN_EINVAL;
    if (sp->emit == VN_EMIT_POWER) {
        if (spec->G > 1) return VN_EINVAL;
        vn_status vs = vn_comb_validate_spectra(sp, VN_EMIT_POWER, spec->N);
        if (vs != VN_OK) return vs;
        vn_col_lookup_init(col_lk, sp);
        return VN_OK;
    }
    if (sp->emit == VN_EMIT_COMPLEX) {
        int32_t G = (spec->G > 0) ? spec->G : 1;
        vn_status vs = vn_coh_block_ctx_init(coh_ctx, sp, spec->N, G);
        if (vs != VN_OK) return vs;
        *is_coh_out = 1;
        *G_out = G;
        return VN_OK;
    }
    return VN_EINVAL;
}

static inline const float *fetch_block_emission(const vn_segspectra *sp, const vn_col_lookup *col_lk,
                                                const vn_coh_block_ctx *coh_ctx, int32_t s_start, int32_t g,
                                                double f0, double fd, double fdd, double f_step, double inv_df_seg,
                                                int32_t Nf, int use_avx2, float *buf) {
    if (coh_ctx) {
        vn_coh_block_row_eval(coh_ctx, g, f0, fd, fdd, f_step, Nf, use_avx2, buf);
        return buf;
    }
    return fetch_emission_row(sp, col_lk, s_start + g, f0, fd, fdd, f_step, inv_df_seg, Nf, buf);
}

vn_status vn_maxplus_full(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                          const vn_box *box, const vn_tile_geom *tile, const vn_select_spec *sel,
                          vn_arena *arena, vn_survivors *out, vn_counters *cnt) {
    vn_status vs = validate_maxplus_spec(spec);
    if (vs != VN_OK) return vs;
    int is_coh = 0;
    int32_t G = 1;
    vn_coh_block_ctx coh_ctx;
    vn_col_lookup col_lk;
    vs = init_maxplus_emission(spec, sp, &is_coh, &G, &coh_ctx, &col_lk);
    if (vs != VN_OK) return vs;

    vn_bank_bounds bb;
    if (!vn_bank_bounds_init(bank, &bb)) {
        if (is_coh) vn_coh_block_ctx_free(&coh_ctx);
        return vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
    }

    const int32_t N = spec->N;
    const int32_t s_start = is_coh ? coh_ctx.s_start : (sp->n_seg - N) / 2;
    const int32_t d_minus = spec->delta_minus;
    const int32_t d_plus = spec->delta_plus;
    const int32_t J = spec->J;
    const int32_t J_cells = spec->J_cells;
    const int32_t Nf_max = (int32_t)bb.n[0];
    const double df_seg = 1.0 / ((double)sp->P * sp->T_seg);
    const double inv_df_seg = 1.0 / df_seg;
    const double df_cell = df_seg / (double)G;
    const float thr = vn_comb_thresh(sel);
    const int use_avx2 = vn_comb_use_avx2(spec->backend);
    const int use_naive = (spec->variant == VN_VAR_MAXPLUS_NAIVE);
    const vn_coh_block_ctx *coh_ptr = is_coh ? &coh_ctx : NULL;

    const int64_t n1 = bb.n[1], n2 = bb.n[2], n3 = bb.n[3];
    const int64_t n_base = n1 * n2 * n3;

#if VN_COMB_AVX2
    /* Fast L1-tiled (single- or multi-slab) fused AVX2 path for J == 0 power spectra with a + b <= 64.
     * impl == 1 keeps legacy untiled path callable for A/B and reference verification. */
    const int32_t a_eff = (d_plus > Nf_max - 1) ? (Nf_max - 1) : d_plus;
    const int32_t b_eff = (d_minus > Nf_max - 1) ? (Nf_max - 1) : d_minus;
    if (J == 0 && !is_coh && !use_naive && use_avx2 && spec->impl != 1 && (a_eff + b_eff) <= 64) {
        const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
        int can_tile_all = 1;
        /* Check if bank's f_step matches 1 bin (unit-stride zero-copy emission rows). */
        int32_t c0_step_est = (bank->kind == VN_BANK_A3STAR || bank->kind == VN_BANK_A2STAR) ? 2 : 1;
        double f_step_est = (bank->gen[0][0] > 0.0) ? ((double)c0_step_est * bank->gen[0][0]) : df_cell;
        if (fabs(f_step_est * inv_df_seg - 1.0) > 1.0e-7) can_tile_all = 0;

        if (can_tile_all) {
            int max_threads = 1;
#ifdef _OPENMP
            max_threads = omp_get_max_threads();
            if (max_threads < 1) max_threads = 1;
#endif
            vn_surv_vec *t_survs = (vn_surv_vec *)calloc((size_t)max_threads, sizeof *t_survs);
            uint64_t *t_tpls = (uint64_t *)calloc((size_t)max_threads, sizeof(uint64_t));
            if (!t_survs || !t_tpls) {
                free(t_survs);
                free(t_tpls);
                return VN_ENOMEM;
            }
            int oom_flag = 0, col_err_flag = 0, fallback_needed = 0;

            if (n_base == 1) {
                /* Single baseline (e.g. delta_1e13, SHV, wide): parallelize across independent L1 frequency tiles
                 * per slab, using compact 8-byte (k, stat) survivor staging (eliminates 64-byte vn_surv_rec + qsort). */
                mp_ks_vec *t_ks = (mp_ks_vec *)calloc((size_t)max_threads, sizeof *t_ks);
                if (!t_ks) {
                    free(t_survs);
                    free(t_tpls);
                    return VN_ENOMEM;
                }
                int32_t c1 = bb.lo[1], c2 = bb.lo[2], c3 = bb.lo[3];
                int32_t c_rest[3] = {c1, c2, c3};
                int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
                if (vn_comb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step) != VN_OK) {
                    col_err_flag = 1;
                } else if (c0_lo <= c0_hi) {
                    int32_t Nf = (c0_hi - c0_lo) / c0_step + 1;
                    double f_step = (bank->gen[0][0] > 0.0) ? ((double)c0_step * bank->gen[0][0]) : df_cell;
                    if (Nf > Nf_max) {
                        col_err_flag = 1;
                    } else if (fabs(f_step * inv_df_seg - 1.0) > 1.0e-7) {
                        fallback_needed = 1;
                    } else {
                        const float **sg_ptr = (const float **)malloc((size_t)N * sizeof(const float *));
                        if (!sg_ptr) {
                            oom_flag = 1;
                        } else {
                            double lam0[VN_NPHYS];
                            vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
                            double f0 = lam0[0], fd = lam0[1], fdd = lam0[2];
                            int zcopy_ok = 1;
                            for (int32_t g = 0; g < N; g++) {
                                int32_t s = s_start + g;
                                if (sp->seg_active && !sp->seg_active[s]) {
                                    sg_ptr[g] = NULL;
                                    continue;
                                }
                                double t = sp->t_mid[s];
                                int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                                double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                                int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                                double nu0 = f0 + fd * t + 0.5 * fdd * t * t;
                                int64_t b0 = (int64_t)floor(nu0 * inv_df_seg - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                                if (b0 < 0 || b0 + (int64_t)Nf > row_len) {
                                    zcopy_ok = 0;
                                    break;
                                }
                                sg_ptr[g] = sp->data + ((size_t)s * (size_t)sp->n_col + (size_t)ci) * (size_t)sp->stride + b0;
                            }
                            if (!zcopy_ok) {
                                fallback_needed = 1;
                            } else {
                                int32_t a_use = (d_plus > Nf - 1) ? (Nf - 1) : d_plus;
                                int32_t b_use = (d_minus > Nf - 1) ? (Nf - 1) : d_minus;
                                int32_t ab = a_use + b_use;
                                int32_t g_slab = (ab > 0) ? (MP_MAX_HALO / ab) : (N > 1 ? N - 1 : 1);
                                if (g_slab < 1) g_slab = 1;
                                int need_multi = (N > 1 && (N - 1) > g_slab);
                                size_t slab_mark = vn_arena_mark(arena);
                                float *slabA = NULL, *slabB = NULL;
                                if (need_multi) {
                                    size_t rpad = (size_t)VN_ROUND_UP(Nf, VN_ROW_PAD_FLOATS);
                                    slabA = (float *)vn_arena_alloc(arena, 2u * rpad * sizeof(float), VN_ALIGN);
                                    if (!slabA) oom_flag = 1;
                                    else slabB = slabA + rpad;
                                }
                                if (!oom_flag) {
                                    /* For a=b=1, use L2-optimal 16384-bin tiles with narrow edge tiles so >99.5% of Nf
                                     * takes the 2-step vertical wavefront fusion path (shrunk if needed for OMP threads). */
                                    int32_t tile_k = MP_TILE_K;
                                    int32_t edge_w = 0;
                                    if (a_use == 1 && b_use == 1 && N >= 3) {
                                        tile_k = MP_TILE_K_F2;
                                        while (tile_k > MP_TILE_K && (Nf + tile_k - 1) / tile_k < max_threads) tile_k /= 2;
                                        if (Nf > 512) edge_w = 256;
                                    }
                                    int32_t n_mid = (edge_w > 0) ? ((Nf - 2 * edge_w + tile_k - 1) / tile_k) : ((Nf + tile_k - 1) / tile_k);
                                    int32_t n_tiles = (edge_w > 0) ? (n_mid + 2) : n_mid;
                                    int use_thr = (n_tiles < max_threads) ? n_tiles : max_threads;
                                    if (use_thr < 1) use_thr = 1;
                                    size_t buf_len = (size_t)(MP_PAD_L + tile_k + MP_MAX_HALO + 80);
                                    t_tpls[0] = (uint64_t)Nf;

                                    if (!need_multi) {
                                        #pragma omp parallel num_threads(use_thr)
                                        {
                                            vn_prec_thread_init();
                                            int tid = 0;
#ifdef _OPENMP
                                            tid = omp_get_thread_num();
#endif
                                            _Alignas(64) float sbufA[MP_BUF_LEN];
                                            _Alignas(64) float sbufB[MP_BUF_LEN];
                                            _Alignas(64) float bufT[MP_BUF_LEN];
                                            float *hbuf_raw = NULL;
                                            float *bufA = sbufA, *bufB = sbufB;
                                            int local_oom = 0;
                                            if (buf_len > MP_BUF_LEN) {
                                                if (!mp_acquire_f2_bufs(buf_len, &bufA, &bufB, &hbuf_raw)) {
                                                    local_oom = 1;
                                                }
                                            }
                                            mp_ks_vec *kv = &t_ks[tid];
                                            #pragma omp for schedule(static)
                                            for (int32_t ti = 0; ti < n_tiles; ti++) {
                                                if (local_oom) continue;
                                                int32_t ks, ke;
                                                if (edge_w > 0) {
                                                    if (ti == 0) { ks = 0; ke = edge_w; }
                                                    else if (ti == n_tiles - 1) { ks = Nf - edge_w; ke = Nf; }
                                                    else { ks = edge_w + (ti - 1) * tile_k; ke = ks + tile_k; if (ke > Nf - edge_w) ke = Nf - edge_w; }
                                                } else {
                                                    ks = ti * tile_k;
                                                    ke = ks + tile_k;
                                                    if (ke > Nf) ke = Nf;
                                                }
                                                if (!maxplus_slab_tile_j0_avx2(sg_ptr[0], sg_ptr, 1, N, Nf, a_use, b_use,
                                                                               ks, ke, thr, bufA, bufB, bufT, NULL, kv,
                                                                               NULL, bank, c0_lo, c0_step, c1, c2, c3)) {
                                                    local_oom = 1;
                                                }
                                            }
                                            free(hbuf_raw);
                                            if (local_oom) {
                                                #pragma omp atomic write
                                                oom_flag = 1;
                                            }
                                        }
                                    } else {
                                        /* Multi-slab tiled Viterbi: single OpenMP team across all g_slab passes
                                         * (eliminates per-slab thread-pool fork/join and buffer re-acquisition). */
                                        #pragma omp parallel num_threads(use_thr)
                                        {
                                            vn_prec_thread_init();
                                            int tid = 0;
#ifdef _OPENMP
                                            tid = omp_get_thread_num();
#endif
                                            _Alignas(64) float sbufA[MP_BUF_LEN];
                                            _Alignas(64) float sbufB[MP_BUF_LEN];
                                            _Alignas(64) float bufT[MP_BUF_LEN];
                                            float *hbuf_raw = NULL;
                                            float *bufA = sbufA, *bufB = sbufB;
                                            int local_oom = 0;
                                            if (buf_len > MP_BUF_LEN) {
                                                if (!mp_acquire_f2_bufs(buf_len, &bufA, &bufB, &hbuf_raw)) {
                                                    local_oom = 1;
                                                }
                                            }
                                            mp_ks_vec *kv = &t_ks[tid];
                                            const float *cur_slab = sg_ptr[0];
                                            float *nxt_slab = slabA;
                                            float *alt_slab = slabB;
                                            for (int32_t gs = 1; gs < N; gs += g_slab) {
                                                int32_t ge = gs + g_slab;
                                                if (ge > N) ge = N;
                                                float *out_row = (ge < N) ? nxt_slab : NULL;
                                                #pragma omp for schedule(static)
                                                for (int32_t ti = 0; ti < n_tiles; ti++) {
                                                    if (local_oom) continue;
                                                    int32_t ks, ke;
                                                    if (edge_w > 0) {
                                                        if (ti == 0) { ks = 0; ke = edge_w; }
                                                        else if (ti == n_tiles - 1) { ks = Nf - edge_w; ke = Nf; }
                                                        else { ks = edge_w + (ti - 1) * tile_k; ke = ks + tile_k; if (ke > Nf - edge_w) ke = Nf - edge_w; }
                                                    } else {
                                                        ks = ti * tile_k;
                                                        ke = ks + tile_k;
                                                        if (ke > Nf) ke = Nf;
                                                    }
                                                    if (!maxplus_slab_tile_j0_avx2(cur_slab, sg_ptr, gs, ge, Nf, a_use,
                                                                                   b_use, ks, ke, thr, bufA, bufB, bufT,
                                                                                   out_row, kv, NULL, bank, c0_lo,
                                                                                   c0_step, c1, c2, c3)) {
                                                        local_oom = 1;
                                                    }
                                                }
                                                cur_slab = nxt_slab;
                                                float *tmp_s = nxt_slab; nxt_slab = alt_slab; alt_slab = tmp_s;
                                            }
                                            free(hbuf_raw);
                                            if (local_oom) {
                                                #pragma omp atomic write
                                                oom_flag = 1;
                                            }
                                        }
                                    }
                                }
                                if (need_multi) vn_arena_release(arena, slab_mark);
                            }
                            free(sg_ptr);
                        }
                    }
                }
                if (!fallback_needed) {
                    int64_t total_surv = 0;
                    for (int t = 0; t < max_threads; t++) total_surv += t_ks[t].n;
                    vn_status st = VN_OK;
                    if (col_err_flag) st = VN_EINVAL;
                    else if (oom_flag) st = VN_ENOMEM;
                    else if (total_surv == 0) st = vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
                    else st = finalize_ks_survivors(out, arena, t_ks, max_threads, total_surv, bank, c0_lo, c0_step, c1, c2, c3);
                    uint64_t total_tpl = t_tpls[0];
                    for (int t = 0; t < max_threads; t++) mp_ks_vec_free(&t_ks[t]);
                    free(t_ks);
                    free(t_survs);
                    free(t_tpls);
                    if (st == VN_OK) {
                        uint64_t n_bnd = (N > 1) ? (uint64_t)(N - 1) : 0u;
                        vn_count(cnt, VN_U_TEMPLATE, total_tpl);
                        vn_count(cnt, VN_U_MAXPLUS_CELL, total_tpl * n_bnd);
                    }
                    return st;
                }
                for (int t = 0; t < max_threads; t++) mp_ks_vec_free(&t_ks[t]);
                free(t_ks);
            } else {
                /* Multi-baseline: parallelize across baselines, L1-tiling each baseline (single- or multi-slab). */
                int use_thr = (n_base < max_threads) ? (int)n_base : max_threads;
                if (use_thr < 1) use_thr = 1;
                int32_t ab_est = a_eff + b_eff;
                int32_t g_slab_est = (ab_est > 0) ? (MP_MAX_HALO / ab_est) : (N > 1 ? N - 1 : 1);
                if (g_slab_est < 1) g_slab_est = 1;
                int need_slab_buf = (N > 1 && (N - 1) > g_slab_est);
                size_t rpad = (size_t)VN_ROUND_UP(Nf_max, VN_ROW_PAD_FLOATS);
                size_t slab_mark = vn_arena_mark(arena);
                float *slab_ws = NULL;
                if (need_slab_buf) {
                    slab_ws = (float *)vn_arena_alloc(arena, (size_t)use_thr * 2u * rpad * sizeof(float), VN_ALIGN);
                    if (!slab_ws) {
                        free(t_survs);
                        free(t_tpls);
                        return VN_ENOMEM;
                    }
                }
                #pragma omp parallel num_threads(use_thr)
                {
                    vn_prec_thread_init();
                    int tid = 0;
#ifdef _OPENMP
                    tid = omp_get_thread_num();
#endif
                    const float **sg_ptr = (const float **)malloc((size_t)N * sizeof(const float *));
                    _Alignas(64) float sbufA[MP_BUF_LEN];
                    _Alignas(64) float sbufB[MP_BUF_LEN];
                    _Alignas(64) float bufT[MP_BUF_LEN];
                    const int want_f2_mb = (a_eff == 1 && b_eff == 1 && N >= 3 && Nf_max >= 8192);
                    const size_t f2_len_mb = (size_t)(MP_PAD_L + MP_TILE_K_F2 + MP_MAX_HALO + 80);
                    float *hbuf_raw = NULL;
                    float *bufA_f2 = sbufA, *bufB_f2 = sbufB;
                    int local_oom = (!sg_ptr);
                    if (want_f2_mb && !local_oom) {
                        if (!mp_acquire_f2_bufs(f2_len_mb, &bufA_f2, &bufB_f2, &hbuf_raw)) {
                            local_oom = 1;
                        }
                    }
                    float *slabA = slab_ws ? (slab_ws + (size_t)tid * 2u * rpad) : NULL;
                    float *slabB = slabA ? (slabA + rpad) : NULL;
                    vn_surv_vec *sv = &t_survs[tid];
                    uint64_t local_tpl = 0;
                    int local_col_err = 0;
                    int local_fb = 0;

                    #pragma omp for schedule(dynamic, 4)
                    for (int64_t base = 0; base < n_base; base++) {
                        if (local_oom || local_col_err || local_fb) continue;
                        int32_t c1 = bb.lo[1] + (int32_t)(base % n1);
                        int64_t tmp = base / n1;
                        int32_t c2 = bb.lo[2] + (int32_t)(tmp % n2);
                        int32_t c3 = bb.lo[3] + (int32_t)(tmp / n2);
                        int32_t c_rest[3] = {c1, c2, c3};
                        int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
                        if (vn_comb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step) != VN_OK) {
                            local_col_err = 1;
                            continue;
                        }
                        if (c0_lo > c0_hi) continue;
                        int32_t Nf = (c0_hi - c0_lo) / c0_step + 1;
                        if (Nf > Nf_max) { local_col_err = 1; continue; }
                        double f_step = (bank->gen[0][0] > 0.0) ? ((double)c0_step * bank->gen[0][0]) : df_cell;
                        if (fabs(f_step * inv_df_seg - 1.0) > 1.0e-7) { local_fb = 1; continue; }
                        double lam0[VN_NPHYS];
                        vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
                        double f0 = lam0[0], fd = lam0[1], fdd = lam0[2];
                        int zcopy_ok = 1;
                        for (int32_t g = 0; g < N; g++) {
                            int32_t s = s_start + g;
                            if (sp->seg_active && !sp->seg_active[s]) { sg_ptr[g] = NULL; continue; }
                            double t = sp->t_mid[s];
                            int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                            double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                            int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                            double nu0 = f0 + fd * t + 0.5 * fdd * t * t;
                            int64_t b0 = (int64_t)floor(nu0 * inv_df_seg - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                            if (b0 < 0 || b0 + (int64_t)Nf > row_len) { zcopy_ok = 0; break; }
                            sg_ptr[g] = sp->data + ((size_t)s * (size_t)sp->n_col + (size_t)ci) * (size_t)sp->stride + b0;
                        }
                        if (!zcopy_ok) { local_fb = 1; continue; }
                        local_tpl += (uint64_t)Nf;
                        int32_t a_use = (d_plus > Nf - 1) ? (Nf - 1) : d_plus;
                        int32_t b_use = (d_minus > Nf - 1) ? (Nf - 1) : d_minus;
                        int32_t ab = a_use + b_use;
                        int32_t g_slab = (ab > 0) ? (MP_MAX_HALO / ab) : (N > 1 ? N - 1 : 1);
                        if (g_slab < 1) g_slab = 1;
                        int use_f2 = (want_f2_mb && a_use == 1 && b_use == 1 && Nf >= 8192);
                        int32_t tile_k = use_f2 ? MP_TILE_K_F2 : MP_TILE_K;
                        int32_t edge_w = use_f2 ? 256 : 0;
                        int32_t n_mid = (edge_w > 0) ? ((Nf - 2 * edge_w + tile_k - 1) / tile_k) : ((Nf + tile_k - 1) / tile_k);
                        int32_t n_tiles_b = (edge_w > 0) ? (n_mid + 2) : n_mid;
                        float *bufA = use_f2 ? bufA_f2 : sbufA;
                        float *bufB = use_f2 ? bufB_f2 : sbufB;
                        if (N <= 1 || (N - 1) <= g_slab) {
                            for (int32_t ti = 0; ti < n_tiles_b && !local_oom; ti++) {
                                int32_t ks, ke;
                                if (edge_w > 0) {
                                    if (ti == 0) { ks = 0; ke = edge_w; }
                                    else if (ti == n_tiles_b - 1) { ks = Nf - edge_w; ke = Nf; }
                                    else { ks = edge_w + (ti - 1) * tile_k; ke = ks + tile_k; if (ke > Nf - edge_w) ke = Nf - edge_w; }
                                } else {
                                    ks = ti * tile_k;
                                    ke = ks + tile_k;
                                    if (ke > Nf) ke = Nf;
                                }
                                if (!maxplus_slab_tile_j0_avx2(sg_ptr[0], sg_ptr, 1, N, Nf, a_use, b_use, ks, ke, thr,
                                                               bufA, bufB, bufT, NULL, NULL, sv, bank, c0_lo, c0_step,
                                                               c1, c2, c3)) {
                                    local_oom = 1;
                                }
                            }
                        } else {
                            const float *cur_slab = sg_ptr[0];
                            float *nxt_slab = slabA;
                            float *alt_slab = slabB;
                            for (int32_t gs = 1; gs < N && !local_oom; gs += g_slab) {
                                int32_t ge = gs + g_slab;
                                if (ge > N) ge = N;
                                float *out_row = (ge < N) ? nxt_slab : NULL;
                                for (int32_t ti = 0; ti < n_tiles_b && !local_oom; ti++) {
                                    int32_t ks, ke;
                                    if (edge_w > 0) {
                                        if (ti == 0) { ks = 0; ke = edge_w; }
                                        else if (ti == n_tiles_b - 1) { ks = Nf - edge_w; ke = Nf; }
                                        else { ks = edge_w + (ti - 1) * tile_k; ke = ks + tile_k; if (ke > Nf - edge_w) ke = Nf - edge_w; }
                                    } else {
                                        ks = ti * tile_k;
                                        ke = ks + tile_k;
                                        if (ke > Nf) ke = Nf;
                                    }
                                    if (!maxplus_slab_tile_j0_avx2(cur_slab, sg_ptr, gs, ge, Nf, a_use, b_use, ks, ke,
                                                                   thr, bufA, bufB, bufT, out_row, NULL, sv, bank,
                                                                   c0_lo, c0_step, c1, c2, c3)) {
                                        local_oom = 1;
                                    }
                                }
                                cur_slab = nxt_slab;
                                float *tmp_s = nxt_slab; nxt_slab = alt_slab; alt_slab = tmp_s;
                            }
                        }
                    }
                    free(hbuf_raw);
                    free(sg_ptr);
                    t_tpls[tid] = local_tpl;
                    if (local_oom) {
                        #pragma omp atomic write
                        oom_flag = 1;
                    }
                    if (local_col_err) {
                        #pragma omp atomic write
                        col_err_flag = 1;
                    }
                    if (local_fb) {
                        #pragma omp atomic write
                        fallback_needed = 1;
                    }
                }
                if (need_slab_buf) vn_arena_release(arena, slab_mark);
            }

            if (!fallback_needed) {
                int64_t total_surv = 0;
                uint64_t total_tpl = 0;
                for (int t = 0; t < max_threads; t++) {
                    total_surv += t_survs[t].n;
                    total_tpl += t_tpls[t];
                }
                vn_status st = VN_OK;
                if (col_err_flag) st = VN_EINVAL;
                else if (oom_flag) st = VN_ENOMEM;
                else if (total_surv == 0) st = vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
                else if (n_base == 1) {
                    /* With n_base == 1 and schedule(static), t_survs[0..max_threads-1] is already strictly sorted! */
                    st = finalize_presorted_survivors(out, arena, t_survs, max_threads, total_surv, bank->shift_id);
                } else {
                    vn_surv_rec *merged = (vn_surv_rec *)malloc((size_t)total_surv * sizeof *merged);
                    if (!merged) st = VN_ENOMEM;
                    else {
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
                for (int t = 0; t < max_threads; t++) vn_surv_vec_free(&t_survs[t]);
                free(t_survs);
                free(t_tpls);
                if (st == VN_OK) {
                    uint64_t n_bnd = (N > 1) ? (uint64_t)(N - 1) : 0u;
                    vn_count(cnt, VN_U_TEMPLATE, total_tpl);
                    vn_count(cnt, VN_U_MAXPLUS_CELL, total_tpl * n_bnd);
                }
                return st;
            }
            for (int t = 0; t < max_threads; t++) vn_surv_vec_free(&t_survs[t]);
            free(t_survs);
            free(t_tpls);
        }
    }

    /* Fast L1-tiled multi-slab AVX2 path for J == 1 (glitch) power spectra with a + b <= 64 and J_cells <= 64. */
    if (J == 1 && !is_coh && !use_naive && use_avx2 && spec->impl != 1 && (a_eff + b_eff) <= 64 && J_cells <= 64) {
        const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
        int32_t c0_step_est = (bank->kind == VN_BANK_A3STAR || bank->kind == VN_BANK_A2STAR) ? 2 : 1;
        double f_step_est = (bank->gen[0][0] > 0.0) ? ((double)c0_step_est * bank->gen[0][0]) : df_cell;
        if (fabs(f_step_est * inv_df_seg - 1.0) <= 1.0e-7 && n_base == 1) {
            int max_threads = 1;
#ifdef _OPENMP
            max_threads = omp_get_max_threads();
            if (max_threads < 1) max_threads = 1;
#endif
            mp_ks_vec *t_ks = (mp_ks_vec *)calloc((size_t)max_threads, sizeof *t_ks);
            if (!t_ks) return VN_ENOMEM;
            int oom_flag = 0, col_err_flag = 0, fallback_needed = 0;
            uint64_t total_tpl = 0;
            int32_t c1 = bb.lo[1], c2 = bb.lo[2], c3 = bb.lo[3];
            int32_t c_rest[3] = {c1, c2, c3};
            int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
            if (vn_comb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step) != VN_OK) {
                col_err_flag = 1;
            } else if (c0_lo <= c0_hi) {
                int32_t Nf = (c0_hi - c0_lo) / c0_step + 1;
                double f_step = (bank->gen[0][0] > 0.0) ? ((double)c0_step * bank->gen[0][0]) : df_cell;
                if (Nf > Nf_max) col_err_flag = 1;
                else if (fabs(f_step * inv_df_seg - 1.0) > 1.0e-7) fallback_needed = 1;
                else {
                    const float **sg_ptr = (const float **)malloc((size_t)N * sizeof(const float *));
                    if (!sg_ptr) oom_flag = 1;
                    else {
                        double lam0[VN_NPHYS];
                        vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
                        double f0 = lam0[0], fd = lam0[1], fdd = lam0[2];
                        int zcopy_ok = 1;
                        for (int32_t g = 0; g < N; g++) {
                            int32_t s = s_start + g;
                            if (sp->seg_active && !sp->seg_active[s]) { sg_ptr[g] = NULL; continue; }
                            double t = sp->t_mid[s];
                            int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                            double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                            int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                            double nu0 = f0 + fd * t + 0.5 * fdd * t * t;
                            int64_t b0 = (int64_t)floor(nu0 * inv_df_seg - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                            if (b0 < 0 || b0 + (int64_t)Nf > row_len) { zcopy_ok = 0; break; }
                            sg_ptr[g] = sp->data + ((size_t)s * (size_t)sp->n_col + (size_t)ci) * (size_t)sp->stride + b0;
                        }
                        if (!zcopy_ok) {
                            fallback_needed = 1;
                        } else {
                            int32_t a_use = (d_plus > Nf - 1) ? (Nf - 1) : d_plus;
                            int32_t b_use = (d_minus > Nf - 1) ? (Nf - 1) : d_minus;
                            int32_t Jc_use = (J_cells > Nf - 1) ? (Nf - 1) : J_cells;
                            int32_t da = (Jc_use > a_use) ? (Jc_use - a_use) : 0;
                            int32_t db = (Jc_use > b_use) ? (Jc_use - b_use) : 0;
                            int32_t avail_h = MP_MAX_HALO - (da + db);
                            if (avail_h < 1) avail_h = 1;
                            int32_t ab = a_use + b_use;
                            int32_t g_slab = (ab > 0) ? (avail_h / ab) : (N > 1 ? N - 1 : 1);
                            if (g_slab < 1) g_slab = 1;
                            int need_multi = (N > 1 && (N - 1) > g_slab);
                            size_t slab_mark = vn_arena_mark(arena);
                            float *s0A = NULL, *s0B = NULL, *s1A = NULL, *s1B = NULL;
                            if (need_multi) {
                                size_t rpad = (size_t)VN_ROUND_UP(Nf, VN_ROW_PAD_FLOATS);
                                s0A = (float *)vn_arena_alloc(arena, 4u * rpad * sizeof(float), VN_ALIGN);
                                if (!s0A) oom_flag = 1;
                                else { s0B = s0A + rpad; s1A = s0B + rpad; s1B = s1A + rpad; }
                            }
                            if (!oom_flag) {
                                int32_t n_tiles = (Nf + MP_J1_TILE_K - 1) / MP_J1_TILE_K;
                                int use_thr = (n_tiles < max_threads) ? n_tiles : max_threads;
                                if (use_thr < 1) use_thr = 1;
                                total_tpl = (uint64_t)Nf;

                                if (!need_multi) {
                                    #pragma omp parallel num_threads(use_thr)
                                    {
                                        vn_prec_thread_init();
                                        int tid = 0;
#ifdef _OPENMP
                                        tid = omp_get_thread_num();
#endif
                                        _Alignas(64) float buf0A[MP_J1_BUF_LEN], buf0B[MP_J1_BUF_LEN];
                                        _Alignas(64) float buf1A[MP_J1_BUF_LEN], buf1B[MP_J1_BUF_LEN];
                                        _Alignas(64) float bufMJ[MP_J1_BUF_LEN], bufT[MP_J1_BUF_LEN];
                                        mp_ks_vec *kv = &t_ks[tid];
                                        int local_oom = 0;
                                        #pragma omp for schedule(static)
                                        for (int32_t ti = 0; ti < n_tiles; ti++) {
                                            if (local_oom) continue;
                                            int32_t ks = ti * MP_J1_TILE_K;
                                            int32_t ke = ks + MP_J1_TILE_K;
                                            if (ke > Nf) ke = Nf;
                                            if (!maxplus_slab_tile_j1_avx2(sg_ptr[0], sg_ptr[0], sg_ptr, 1, N, Nf,
                                                                           a_use, b_use, Jc_use, ks, ke, thr,
                                                                           buf0A, buf0B, buf1A, buf1B, bufMJ, bufT,
                                                                           NULL, NULL, kv, NULL, bank, c0_lo, c0_step,
                                                                           c1, c2, c3)) {
                                                local_oom = 1;
                                            }
                                        }
                                        if (local_oom) {
                                            #pragma omp atomic write
                                            oom_flag = 1;
                                        }
                                    }
                                } else {
                                    #pragma omp parallel num_threads(use_thr)
                                    {
                                        vn_prec_thread_init();
                                        int tid = 0;
#ifdef _OPENMP
                                        tid = omp_get_thread_num();
#endif
                                        _Alignas(64) float buf0A[MP_J1_BUF_LEN], buf0B[MP_J1_BUF_LEN];
                                        _Alignas(64) float buf1A[MP_J1_BUF_LEN], buf1B[MP_J1_BUF_LEN];
                                        _Alignas(64) float bufMJ[MP_J1_BUF_LEN], bufT[MP_J1_BUF_LEN];
                                        mp_ks_vec *kv = &t_ks[tid];
                                        int local_oom = 0;
                                        const float *cur0 = sg_ptr[0], *cur1 = sg_ptr[0];
                                        float *n0 = s0A, *a0 = s0B, *n1 = s1A, *a1 = s1B;
                                        for (int32_t gs = 1; gs < N; gs += g_slab) {
                                            int32_t ge = gs + g_slab;
                                            if (ge > N) ge = N;
                                            float *ov0 = (ge < N) ? n0 : NULL;
                                            float *ov1 = (ge < N) ? n1 : NULL;
                                            #pragma omp for schedule(static)
                                            for (int32_t ti = 0; ti < n_tiles; ti++) {
                                                if (local_oom) continue;
                                                int32_t ks = ti * MP_J1_TILE_K;
                                                int32_t ke = ks + MP_J1_TILE_K;
                                                if (ke > Nf) ke = Nf;
                                                if (!maxplus_slab_tile_j1_avx2(cur0, cur1, sg_ptr, gs, ge, Nf,
                                                                               a_use, b_use, Jc_use, ks, ke, thr,
                                                                               buf0A, buf0B, buf1A, buf1B, bufMJ, bufT,
                                                                               ov0, ov1, kv, NULL, bank, c0_lo, c0_step,
                                                                               c1, c2, c3)) {
                                                    local_oom = 1;
                                                }
                                            }
                                            cur0 = n0; cur1 = n1;
                                            float *t0 = n0; n0 = a0; a0 = t0;
                                            float *t1 = n1; n1 = a1; a1 = t1;
                                        }
                                        if (local_oom) {
                                            #pragma omp atomic write
                                            oom_flag = 1;
                                        }
                                    }
                                }
                            }
                            if (need_multi) vn_arena_release(arena, slab_mark);
                        }
                        free(sg_ptr);
                    }
                }
            }
            if (!fallback_needed) {
                int64_t total_surv = 0;
                for (int t = 0; t < max_threads; t++) total_surv += t_ks[t].n;
                vn_status st = VN_OK;
                if (col_err_flag) st = VN_EINVAL;
                else if (oom_flag) st = VN_ENOMEM;
                else if (total_surv == 0) st = vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
                else st = finalize_ks_survivors(out, arena, t_ks, max_threads, total_surv, bank, c0_lo, c0_step, c1, c2, c3);
                for (int t = 0; t < max_threads; t++) mp_ks_vec_free(&t_ks[t]);
                free(t_ks);
                if (st == VN_OK) {
                    uint64_t n_bnd = (N > 1) ? (uint64_t)(N - 1) : 0u;
                    vn_count(cnt, VN_U_TEMPLATE, total_tpl);
                    vn_count(cnt, VN_U_MAXPLUS_CELL, 2u * total_tpl * n_bnd);
                }
                return st;
            }
            for (int t = 0; t < max_threads; t++) mp_ks_vec_free(&t_ks[t]);
            free(t_ks);
        } else if (fabs(f_step_est * inv_df_seg - 1.0) <= 1.0e-7 && n_base > 1) {
            /* Multi-baseline L1-tiled J == 1 glitch Viterbi: parallel across baselines. */
            int max_threads = 1;
#ifdef _OPENMP
            max_threads = omp_get_max_threads();
            if (max_threads < 1) max_threads = 1;
#endif
            int use_thr = (n_base < max_threads) ? (int)n_base : max_threads;
            if (use_thr < 1) use_thr = 1;
            vn_surv_vec *t_survs = (vn_surv_vec *)calloc((size_t)use_thr, sizeof *t_survs);
            uint64_t *t_tpls = (uint64_t *)calloc((size_t)use_thr, sizeof(uint64_t));
            if (!t_survs || !t_tpls) { free(t_survs); free(t_tpls); return VN_ENOMEM; }
            int32_t da_est = (J_cells > a_eff) ? (J_cells - a_eff) : 0;
            int32_t db_est = (J_cells > b_eff) ? (J_cells - b_eff) : 0;
            int32_t av_est = MP_MAX_HALO - (da_est + db_est);
            if (av_est < 1) av_est = 1;
            int32_t ab_est = a_eff + b_eff;
            int32_t g_slab_est = (ab_est > 0) ? (av_est / ab_est) : (N > 1 ? N - 1 : 1);
            if (g_slab_est < 1) g_slab_est = 1;
            int need_slab_buf = (N > 1 && (N - 1) > g_slab_est);
            size_t rpad = (size_t)VN_ROUND_UP(Nf_max, VN_ROW_PAD_FLOATS);
            size_t slab_mark = vn_arena_mark(arena);
            float *slab_ws = NULL;
            if (need_slab_buf) {
                slab_ws = (float *)vn_arena_alloc(arena, (size_t)use_thr * 4u * rpad * sizeof(float), VN_ALIGN);
                if (!slab_ws) { free(t_survs); free(t_tpls); return VN_ENOMEM; }
            }
            int oom_flag = 0, col_err_flag = 0, fallback_needed = 0;
            #pragma omp parallel num_threads(use_thr)
            {
                vn_prec_thread_init();
                int tid = 0;
#ifdef _OPENMP
                tid = omp_get_thread_num();
#endif
                const float **sg_ptr = (const float **)malloc((size_t)N * sizeof(const float *));
                _Alignas(64) float buf0A[MP_J1_BUF_LEN], buf0B[MP_J1_BUF_LEN];
                _Alignas(64) float buf1A[MP_J1_BUF_LEN], buf1B[MP_J1_BUF_LEN];
                _Alignas(64) float bufMJ[MP_J1_BUF_LEN], bufT[MP_J1_BUF_LEN];
                float *s0A = slab_ws ? (slab_ws + (size_t)tid * 4u * rpad) : NULL;
                float *s0B = s0A ? (s0A + rpad) : NULL;
                float *s1A = s0B ? (s0B + rpad) : NULL;
                float *s1B = s1A ? (s1A + rpad) : NULL;
                vn_surv_vec *sv = &t_survs[tid];
                uint64_t local_tpl = 0;
                int local_oom = (!sg_ptr), local_col_err = 0, local_fb = 0;

                #pragma omp for schedule(dynamic, 4)
                for (int64_t base = 0; base < n_base; base++) {
                    if (local_oom || local_col_err || local_fb) continue;
                    int32_t c1 = bb.lo[1] + (int32_t)(base % n1);
                    int64_t tmp = base / n1;
                    int32_t c2 = bb.lo[2] + (int32_t)(tmp % n2);
                    int32_t c3 = bb.lo[3] + (int32_t)(tmp / n2);
                    int32_t c_rest[3] = {c1, c2, c3};
                    int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
                    if (vn_comb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step) != VN_OK) { local_col_err = 1; continue; }
                    if (c0_lo > c0_hi) continue;
                    int32_t Nf = (c0_hi - c0_lo) / c0_step + 1;
                    if (Nf > Nf_max) { local_col_err = 1; continue; }
                    double f_step = (bank->gen[0][0] > 0.0) ? ((double)c0_step * bank->gen[0][0]) : df_cell;
                    if (fabs(f_step * inv_df_seg - 1.0) > 1.0e-7) { local_fb = 1; continue; }
                    double lam0[VN_NPHYS];
                    vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
                    double f0 = lam0[0], fd = lam0[1], fdd = lam0[2];
                    int zcopy_ok = 1;
                    for (int32_t g = 0; g < N; g++) {
                        int32_t s = s_start + g;
                        if (sp->seg_active && !sp->seg_active[s]) { sg_ptr[g] = NULL; continue; }
                        double t = sp->t_mid[s];
                        int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                        int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                        int64_t b0 = (int64_t)floor((f0 + fd * t + 0.5 * fdd * t * t) * inv_df_seg - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                        if (b0 < 0 || b0 + (int64_t)Nf > row_len) { zcopy_ok = 0; break; }
                        sg_ptr[g] = sp->data + ((size_t)s * (size_t)sp->n_col + (size_t)ci) * (size_t)sp->stride + b0;
                    }
                    if (!zcopy_ok) { local_fb = 1; continue; }
                    local_tpl += (uint64_t)Nf;
                    int32_t a_use = (d_plus > Nf - 1) ? (Nf - 1) : d_plus;
                    int32_t b_use = (d_minus > Nf - 1) ? (Nf - 1) : d_minus;
                    int32_t Jc_use = (J_cells > Nf - 1) ? (Nf - 1) : J_cells;
                    int32_t da = (Jc_use > a_use) ? (Jc_use - a_use) : 0;
                    int32_t db = (Jc_use > b_use) ? (Jc_use - b_use) : 0;
                    int32_t av = MP_MAX_HALO - (da + db); if (av < 1) av = 1;
                    int32_t ab = a_use + b_use;
                    int32_t g_slab = (ab > 0) ? (av / ab) : (N > 1 ? N - 1 : 1);
                    if (g_slab < 1) g_slab = 1;
                    if (N <= 1 || (N - 1) <= g_slab) {
                        for (int32_t ks = 0; ks < Nf && !local_oom; ks += MP_J1_TILE_K) {
                            int32_t ke = ks + MP_J1_TILE_K; if (ke > Nf) ke = Nf;
                            if (!maxplus_slab_tile_j1_avx2(sg_ptr[0], sg_ptr[0], sg_ptr, 1, N, Nf, a_use, b_use, Jc_use,
                                                           ks, ke, thr, buf0A, buf0B, buf1A, buf1B, bufMJ, bufT,
                                                           NULL, NULL, NULL, sv, bank, c0_lo, c0_step, c1, c2, c3))
                                local_oom = 1;
                        }
                    } else {
                        const float *cur0 = sg_ptr[0], *cur1 = sg_ptr[0];
                        float *n0 = s0A, *a0 = s0B, *n1 = s1A, *a1 = s1B;
                        for (int32_t gs = 1; gs < N && !local_oom; gs += g_slab) {
                            int32_t ge = gs + g_slab; if (ge > N) ge = N;
                            float *ov0 = (ge < N) ? n0 : NULL, *ov1 = (ge < N) ? n1 : NULL;
                            for (int32_t ks = 0; ks < Nf && !local_oom; ks += MP_J1_TILE_K) {
                                int32_t ke = ks + MP_J1_TILE_K; if (ke > Nf) ke = Nf;
                                if (!maxplus_slab_tile_j1_avx2(cur0, cur1, sg_ptr, gs, ge, Nf, a_use, b_use, Jc_use,
                                                               ks, ke, thr, buf0A, buf0B, buf1A, buf1B, bufMJ, bufT,
                                                               ov0, ov1, NULL, sv, bank, c0_lo, c0_step, c1, c2, c3))
                                    local_oom = 1;
                            }
                            cur0 = n0; cur1 = n1;
                            float *t0 = n0; n0 = a0; a0 = t0;
                            float *t1 = n1; n1 = a1; a1 = t1;
                        }
                    }
                }
                free(sg_ptr);
                t_tpls[tid] = local_tpl;
                if (local_oom) {
                    #pragma omp atomic write
                    oom_flag = 1;
                }
                if (local_col_err) {
                    #pragma omp atomic write
                    col_err_flag = 1;
                }
                if (local_fb) {
                    #pragma omp atomic write
                    fallback_needed = 1;
                }
            }
            if (need_slab_buf) vn_arena_release(arena, slab_mark);
            if (!fallback_needed) {
                int64_t total_surv = 0; uint64_t total_tpl = 0;
                for (int t = 0; t < use_thr; t++) { total_surv += t_survs[t].n; total_tpl += t_tpls[t]; }
                vn_status st = VN_OK;
                if (col_err_flag) st = VN_EINVAL;
                else if (oom_flag) st = VN_ENOMEM;
                else if (total_surv == 0) st = vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
                else {
                    vn_surv_rec *merged = (vn_surv_rec *)malloc((size_t)total_surv * sizeof *merged);
                    if (!merged) st = VN_ENOMEM;
                    else {
                        int64_t pos = 0;
                        for (int t = 0; t < use_thr; t++) {
                            if (t_survs[t].n > 0) {
                                memcpy(merged + pos, t_survs[t].data, (size_t)t_survs[t].n * sizeof *merged);
                                pos += t_survs[t].n;
                            }
                        }
                        st = vn_comb_finalize_survivors(out, arena, merged, total_surv, bank->shift_id);
                        free(merged);
                    }
                }
                for (int t = 0; t < use_thr; t++) vn_surv_vec_free(&t_survs[t]);
                free(t_survs); free(t_tpls);
                if (st == VN_OK) {
                    uint64_t n_bnd = (N > 1) ? (uint64_t)(N - 1) : 0u;
                    vn_count(cnt, VN_U_TEMPLATE, total_tpl);
                    vn_count(cnt, VN_U_MAXPLUS_CELL, 2u * total_tpl * n_bnd);
                }
                return st;
            }
            for (int t = 0; t < use_thr; t++) vn_surv_vec_free(&t_survs[t]);
            free(t_survs); free(t_tpls);
        }
    }
#endif

    int max_threads = 1;
#ifdef _OPENMP
    max_threads = omp_get_max_threads();
    if (max_threads < 1) max_threads = 1;
#endif
    if (n_base < max_threads) max_threads = (int)n_base;

    /* Workspace sizing per thread: V0, V1 (if J=1), M0, M1, MJ, Sbuf, plus van Herk Y, P, S. */
    int32_t a_max = d_plus;
    int32_t b_max = d_minus;
    if (J == 1 && J_cells > a_max) a_max = J_cells;
    if (J == 1 && J_cells > b_max) b_max = J_cells;
    if (a_max > Nf_max - 1) a_max = Nf_max - 1;
    if (b_max > Nf_max - 1) b_max = Nf_max - 1;
    int32_t W_max = a_max + b_max + 1;
    size_t vh_len = (size_t)VN_ROUND_UP(Nf_max + a_max + b_max + 16, W_max > 16 ? W_max : 16);
    size_t row_len_pad = (size_t)VN_ROUND_UP(Nf_max, VN_ROW_PAD_FLOATS);
    size_t per_thread_floats = (J ? 6u : 3u) * row_len_pad + (use_naive ? 0u : 3u * vh_len);

    size_t mark = vn_arena_mark(arena);
    float *ws_all = (float *)vn_arena_alloc(arena, (size_t)max_threads * per_thread_floats * sizeof(float), VN_ALIGN);
    if (!ws_all) {
        if (is_coh) vn_coh_block_ctx_free(&coh_ctx);
        return VN_ENOMEM;
    }

    vn_surv_vec *t_survs = (vn_surv_vec *)calloc((size_t)max_threads, sizeof *t_survs);
    uint64_t *t_tpls = (uint64_t *)calloc((size_t)max_threads, sizeof(uint64_t));
    if (!t_survs || !t_tpls) {
        free(t_survs);
        free(t_tpls);
        vn_arena_release(arena, mark);
        if (is_coh) vn_coh_block_ctx_free(&coh_ctx);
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
        float *wp = ws_all + (size_t)tid * per_thread_floats;
        float *V0 = wp;              wp += row_len_pad;
        float *M0 = wp;              wp += row_len_pad;
        float *Sbuf = wp;            wp += row_len_pad;
        float *V1 = NULL, *M1 = NULL, *MJ = NULL;
        if (J == 1) {
            V1 = wp; wp += row_len_pad;
            M1 = wp; wp += row_len_pad;
            MJ = wp; wp += row_len_pad;
        }
        float *Y = NULL, *P = NULL, *S = NULL;
        if (!use_naive) {
            Y = wp; wp += vh_len;
            P = wp; wp += vh_len;
            S = wp; wp += vh_len;
        }

        vn_surv_vec *sv = &t_survs[tid];
        uint64_t local_tpl = 0;
        int local_oom = 0;
        int local_col_err = 0;

        #pragma omp for schedule(dynamic, 4)
        for (int64_t base = 0; base < n_base; base++) {
            if (local_oom || local_col_err) continue;
            int32_t c1 = bb.lo[1] + (int32_t)(base % n1);
            int64_t tmp = base / n1;
            int32_t c2 = bb.lo[2] + (int32_t)(tmp % n2);
            int32_t c3 = bb.lo[3] + (int32_t)(tmp / n2);

            int32_t c_rest[3] = {c1, c2, c3};
            int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
            if (vn_comb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step) != VN_OK) {
                local_col_err = 1;
                continue;
            }
            if (c0_lo > c0_hi) continue;
            int32_t Nf = (c0_hi - c0_lo) / c0_step + 1;
            if (Nf > Nf_max) {
                local_col_err = 1;
                continue;
            }
            local_tpl += (uint64_t)Nf;

            double f_step = (bank->gen[0][0] > 0.0) ? ((double)c0_step * bank->gen[0][0]) : df_cell;
            double lam0[VN_NPHYS];
            vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
            double f0 = lam0[0], fd = lam0[1], fdd = lam0[2];

            /* Block g = 0. */
            const float *sg = fetch_block_emission(sp, &col_lk, coh_ptr, s_start, 0, f0, fd, fdd, f_step, inv_df_seg,
                                                   Nf, use_avx2, Sbuf);
            memcpy(V0, sg, (size_t)Nf * sizeof(float));
            if (J == 1) memcpy(V1, sg, (size_t)Nf * sizeof(float));

            /* Blocks g = 1 .. N - 1. */
            const int use_fused = (!use_naive && spec->impl != 1);
            for (int32_t g = 1; g < N; g++) {
                sg = fetch_block_emission(sp, &col_lk, coh_ptr, s_start, g, f0, fd, fdd, f_step, inv_df_seg, Nf,
                                          use_avx2, Sbuf);
                if (J == 0) {
                    if (use_naive) {
                        runmax_naive(V0, M0, Nf, d_plus, d_minus);
                        vec_add_inplace(V0, sg, M0, Nf, use_avx2);
                    } else if (use_fused) {
                        runmax_vanherk_add(V0, sg, M0, Nf, d_plus, d_minus, Y, P, S, use_avx2);
                        float *tmp_v = V0; V0 = M0; M0 = tmp_v;
                    } else {
                        runmax_vanherk(V0, M0, Nf, d_plus, d_minus, Y, P, S, use_avx2);
                        vec_add_inplace(V0, sg, M0, Nf, use_avx2);
                    }
                } else {
                    if (use_naive) {
                        runmax_naive(V0, M0, Nf, d_plus, d_minus);
                        runmax_naive(V0, MJ, Nf, J_cells, J_cells);
                        runmax_naive(V1, M1, Nf, d_plus, d_minus);
                        vec_add_inplace(V0, sg, M0, Nf, use_avx2);
                        vec_add_max2(V1, sg, M1, MJ, Nf, use_avx2);
                    } else if (use_fused) {
                        /* Keep V0 hot in L2 across MJ and M0 before touching V1; use binary-lifting / fast AVX2. */
                        runmax_vanherk_add(V0, NULL, MJ, Nf, J_cells, J_cells, Y, P, S, use_avx2);
                        runmax_vanherk_add(V0, sg, M0, Nf, d_plus, d_minus, Y, P, S, use_avx2);
                        float *tmp_v = V0; V0 = M0; M0 = tmp_v;
                        runmax_vanherk_add(V1, NULL, M1, Nf, d_plus, d_minus, Y, P, S, use_avx2);
                        vec_add_max2(V1, sg, M1, MJ, Nf, use_avx2);
                    } else {
                        runmax_vanherk(V0, M0, Nf, d_plus, d_minus, Y, P, S, use_avx2);
                        runmax_vanherk(V0, MJ, Nf, J_cells, J_cells, Y, P, S, use_avx2);
                        runmax_vanherk(V1, M1, Nf, d_plus, d_minus, Y, P, S, use_avx2);
                        vec_add_inplace(V0, sg, M0, Nf, use_avx2);
                        vec_add_max2(V1, sg, M1, MJ, Nf, use_avx2);
                    }
                }
            }

            /* Fused threshold scan on final state array (V1 if J=1, else V0). */
            const float *Vf = (J == 1) ? V1 : V0;
            if (!scan_thresh_slice(Vf, Nf, 0, thr, use_avx2, sv, bank, c0_lo, c0_step, c1, c2, c3)) {
                local_oom = 1;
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
    } else if (n_base == 1) {
        st = finalize_presorted_survivors(out, arena, t_survs, max_threads, total_surv, bank->shift_id);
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

    for (int t = 0; t < max_threads; t++) vn_surv_vec_free(&t_survs[t]);
    free(t_survs);
    free(t_tpls);

    if (st == VN_OK) {
        uint64_t n_bnd = (N > 1) ? (uint64_t)(N - 1) : 0u;
        vn_count(cnt, VN_U_TEMPLATE, total_tpl);
        vn_count(cnt, VN_U_MAXPLUS_CELL, (uint64_t)(1 + J) * total_tpl * n_bnd);
        if (is_coh) {
            vn_count(cnt, VN_U_CHILD_TERM, total_tpl * (uint64_t)coh_ctx.M_act);
            vn_count(cnt, VN_U_SEGCOMB_FLOP, total_tpl * (52u * (uint64_t)coh_ctx.M_act + 300u));
        }
    }
    if (is_coh) vn_coh_block_ctx_free(&coh_ctx);
    return st;
}

/* List evaluation for MAXPLUS_TRACK: evaluates the best admissible path ending at each template's (f, fd, fdd). */
vn_status vn_maxplus_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl, float *stat,
                          vn_counters *cnt) {
    vn_status vs = validate_maxplus_spec(spec);
    if (vs != VN_OK) return vs;
    int is_coh = 0;
    int32_t G = 1;
    vn_coh_block_ctx coh_ctx;
    vn_col_lookup col_lk;
    vs = init_maxplus_emission(spec, sp, &is_coh, &G, &coh_ctx, &col_lk);
    if (vs != VN_OK) return vs;
    if (tpl->n == 0) {
        if (is_coh) vn_coh_block_ctx_free(&coh_ctx);
        return VN_OK;
    }

    const int32_t N = spec->N;
    const int32_t s_start = is_coh ? coh_ctx.s_start : (sp->n_seg - N) / 2;
    const int32_t d_minus = spec->delta_minus;
    const int32_t d_plus = spec->delta_plus;
    const int32_t J = spec->J;
    const int32_t J_cells = spec->J_cells;
    const double df_seg = 1.0 / ((double)sp->P * sp->T_seg);
    const double inv_df_seg = 1.0 / df_seg;
    const double df_cell = df_seg / (double)G;
    const int use_avx2 = vn_comb_use_avx2(spec->backend);
    const int use_naive = (spec->variant == VN_VAR_MAXPLUS_NAIVE);
    const vn_coh_block_ctx *coh_ptr = is_coh ? &coh_ctx : NULL;

    /* Backward reachable cone around end cell k_end: [-reach_lo, +reach_hi]. */
    int64_t reach_lo = 0, reach_hi = 0;
    if (N > 1) {
        if (J == 0) {
            reach_lo = (int64_t)(N - 1) * (int64_t)d_plus;
            reach_hi = (int64_t)(N - 1) * (int64_t)d_minus;
        } else {
            int32_t max_lo = (J_cells > d_plus) ? J_cells : d_plus;
            int32_t max_hi = (J_cells > d_minus) ? J_cells : d_minus;
            reach_lo = (int64_t)(N - 2) * (int64_t)d_plus + (int64_t)max_lo;
            reach_hi = (int64_t)(N - 2) * (int64_t)d_minus + (int64_t)max_hi;
        }
    }
    int64_t max_cone = ((int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins) * (int64_t)G;
    if (reach_lo > max_cone) reach_lo = max_cone;
    if (reach_hi > max_cone) reach_hi = max_cone;
    const int32_t W_cone = (int32_t)(reach_lo + reach_hi + 1);
    const int32_t k_end_local = (int32_t)reach_lo;

    int32_t a_max = d_plus, b_max = d_minus;
    if (J == 1 && J_cells > a_max) a_max = J_cells;
    if (J == 1 && J_cells > b_max) b_max = J_cells;
    if (a_max > W_cone - 1) a_max = W_cone - 1;
    if (b_max > W_cone - 1) b_max = W_cone - 1;
    int32_t W_max = a_max + b_max + 1;
    size_t vh_len = (size_t)VN_ROUND_UP(W_cone + a_max + b_max + 16, W_max > 16 ? W_max : 16);

    int oom_flag = 0;
    int list_thr = 1;
#ifdef _OPENMP
    {
        list_thr = omp_get_max_threads();
        if (list_thr < 1) list_thr = 1;
        if ((int64_t)list_thr > tpl->n) list_thr = (int)tpl->n;
        int64_t work_est = tpl->n * (int64_t)(N > 1 ? N - 1 : 1) * (int64_t)W_cone * (is_coh ? (int64_t)G * 4LL : 1LL);
        int64_t max_useful = work_est / 65536LL;
        if (max_useful < 1) max_useful = 1;
        if ((int64_t)list_thr > max_useful) list_thr = (int)max_useful;
    }
#endif
    #pragma omp parallel num_threads(list_thr) if(list_thr > 1)
    {
        vn_prec_thread_init();
        float *V0 = (float *)malloc((size_t)W_cone * sizeof(float));
        float *M0 = (float *)malloc((size_t)W_cone * sizeof(float));
        float *Sbuf = (float *)malloc((size_t)W_cone * sizeof(float));
        float *V1 = J ? (float *)malloc((size_t)W_cone * sizeof(float)) : NULL;
        float *M1 = J ? (float *)malloc((size_t)W_cone * sizeof(float)) : NULL;
        float *MJ = J ? (float *)malloc((size_t)W_cone * sizeof(float)) : NULL;
        float *Y = use_naive ? NULL : (float *)malloc(vh_len * sizeof(float));
        float *P = use_naive ? NULL : (float *)malloc(vh_len * sizeof(float));
        float *S = use_naive ? NULL : (float *)malloc(vh_len * sizeof(float));
        int ok = (V0 && M0 && Sbuf && (!J || (V1 && M1 && MJ)) && (use_naive || (Y && P && S)));
        if (!ok) {
            #pragma omp atomic write
            oom_flag = 1;
        } else {
            #pragma omp for schedule(static)
            for (int64_t i = 0; i < tpl->n; i++) {
                double f_end = tpl->lam[0][i], fd = tpl->lam[1][i], fdd = tpl->lam[2][i];
                double f0 = f_end - (double)k_end_local * df_cell;

                const float *sg = fetch_block_emission(sp, &col_lk, coh_ptr, s_start, 0, f0, fd, fdd, df_cell,
                                                       inv_df_seg, W_cone, use_avx2, Sbuf);
                memcpy(V0, sg, (size_t)W_cone * sizeof(float));
                if (J == 1) memcpy(V1, sg, (size_t)W_cone * sizeof(float));

                const int use_fused = (!use_naive && spec->impl != 1);
                if (J == 0 && use_fused && N > 1 && !is_coh) {
                    /* Exact shrinking-cone backward reachability: at step g, only [lo_g, hi_g] can reach k_end_local
                     * at step N-1, cutting sliding-max work by >2x while preserving 0.0f bit-exact parity. */
                    int32_t lo_prev = 0, hi_prev = W_cone - 1;
                    for (int32_t g = 1; g < N; g++) {
                        int64_t rem = (int64_t)(N - 1 - g);
                        int64_t lo64 = (int64_t)k_end_local - rem * (int64_t)d_plus;
                        int64_t hi64 = (int64_t)k_end_local + rem * (int64_t)d_minus;
                        int32_t lo_g = (lo64 < 0) ? 0 : (int32_t)lo64;
                        int32_t hi_g = (hi64 > (int64_t)(W_cone - 1)) ? (W_cone - 1) : (int32_t)hi64;
                        int32_t len_g = hi_g - lo_g + 1;
                        const float *sg_full = fetch_block_emission(sp, &col_lk, NULL, s_start, g, f0, fd, fdd, df_cell,
                                                                    inv_df_seg, W_cone, use_avx2, Sbuf);
                        if (g == N - 1 && len_g == 1) {
                            int32_t j_lo = k_end_local - d_plus;
                            int32_t j_hi = k_end_local + d_minus;
                            if (j_lo < lo_prev) j_lo = lo_prev;
                            if (j_hi > hi_prev) j_hi = hi_prev;
                            float best = V0[j_lo];
                            for (int32_t j = j_lo + 1; j <= j_hi; j++) {
                                if (V0[j] > best) best = V0[j];
                            }
                            V0[k_end_local] = best + sg_full[k_end_local];
                            break;
                        }
                        int32_t len_prev = hi_prev - lo_prev + 1;
                        int32_t off = lo_g - lo_prev;
                        runmax_vanherk_add(V0 + lo_prev, NULL, M0, len_prev, d_plus, d_minus, Y, P, S, use_avx2);
                        vec_add_inplace(V0 + lo_g, sg_full + lo_g, M0 + off, len_g, use_avx2);
                        lo_prev = lo_g;
                        hi_prev = hi_g;
                    }
                    stat[i] = V0[k_end_local];
                    continue;
                }
                for (int32_t g = 1; g < N; g++) {
                    sg = fetch_block_emission(sp, &col_lk, coh_ptr, s_start, g, f0, fd, fdd, df_cell, inv_df_seg,
                                              W_cone, use_avx2, Sbuf);
                    if (J == 0) {
                        if (use_naive) {
                            runmax_naive(V0, M0, W_cone, d_plus, d_minus);
                            vec_add_inplace(V0, sg, M0, W_cone, use_avx2);
                        } else if (use_fused) {
                            runmax_vanherk_add(V0, sg, M0, W_cone, d_plus, d_minus, Y, P, S, use_avx2);
                            float *tmp_v = V0; V0 = M0; M0 = tmp_v;
                        } else {
                            runmax_vanherk(V0, M0, W_cone, d_plus, d_minus, Y, P, S, use_avx2);
                            vec_add_inplace(V0, sg, M0, W_cone, use_avx2);
                        }
                    } else {
                        if (use_naive) {
                            runmax_naive(V0, M0, W_cone, d_plus, d_minus);
                            runmax_naive(V0, MJ, W_cone, J_cells, J_cells);
                            runmax_naive(V1, M1, W_cone, d_plus, d_minus);
                            vec_add_inplace(V0, sg, M0, W_cone, use_avx2);
                            vec_add_max2(V1, sg, M1, MJ, W_cone, use_avx2);
                        } else if (use_fused) {
                            runmax_vanherk_add(V0, NULL, MJ, W_cone, J_cells, J_cells, Y, P, S, use_avx2);
                            runmax_vanherk_add(V0, sg, M0, W_cone, d_plus, d_minus, Y, P, S, use_avx2);
                            float *tmp_v = V0; V0 = M0; M0 = tmp_v;
                            runmax_vanherk_add(V1, NULL, M1, W_cone, d_plus, d_minus, Y, P, S, use_avx2);
                            vec_add_max2(V1, sg, M1, MJ, W_cone, use_avx2);
                        } else {
                            runmax_vanherk(V0, M0, W_cone, d_plus, d_minus, Y, P, S, use_avx2);
                            runmax_vanherk(V0, MJ, W_cone, J_cells, J_cells, Y, P, S, use_avx2);
                            runmax_vanherk(V1, M1, W_cone, d_plus, d_minus, Y, P, S, use_avx2);
                            vec_add_inplace(V0, sg, M0, W_cone, use_avx2);
                            vec_add_max2(V1, sg, M1, MJ, W_cone, use_avx2);
                        }
                    }
                }
                stat[i] = (J == 1) ? V1[k_end_local] : V0[k_end_local];
            }
        }
        free(V0);
        free(M0);
        free(Sbuf);
        free(V1);
        free(M1);
        free(MJ);
        free(Y);
        free(P);
        free(S);
    }

    if (oom_flag) {
        if (is_coh) vn_coh_block_ctx_free(&coh_ctx);
        return VN_ENOMEM;
    }
    uint64_t n_bnd = (N > 1) ? (uint64_t)(N - 1) : 0u;
    vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
    vn_count(cnt, VN_U_MAXPLUS_CELL, (uint64_t)(1 + J) * (uint64_t)tpl->n * (uint64_t)W_cone * n_bnd);
    if (is_coh) {
        vn_count(cnt, VN_U_CHILD_TERM, (uint64_t)tpl->n * (uint64_t)W_cone * (uint64_t)coh_ctx.M_act);
        vn_count(cnt, VN_U_SEGCOMB_FLOP,
                 (uint64_t)tpl->n * (uint64_t)W_cone * (52u * (uint64_t)coh_ctx.M_act + 300u));
        vn_coh_block_ctx_free(&coh_ctx);
    }
    return VN_OK;
}

/* Recompute exact optimal track path[0..N-1] ending at cell k_end = s->aux[i] (works for J=0 and J=1, power or complex). */
vn_status vn_maxplus_trace_impl(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_survivors *s, int64_t i,
                                int32_t *path, vn_counters *cnt) {
    vn_status vs = validate_maxplus_spec(spec);
    if (vs != VN_OK) return vs;
    int is_coh = 0;
    int32_t G = 1;
    vn_coh_block_ctx coh_ctx;
    vn_col_lookup col_lk;
    vs = init_maxplus_emission(spec, sp, &is_coh, &G, &coh_ctx, &col_lk);
    if (vs != VN_OK) return vs;

    const int32_t N = spec->N;
    const int32_t s_start = is_coh ? coh_ctx.s_start : (sp->n_seg - N) / 2;
    const int32_t d_minus = spec->delta_minus;
    const int32_t d_plus = spec->delta_plus;
    const int32_t J = spec->J;
    const int32_t J_cells = spec->J_cells;
    const int32_t k_end = s->aux[i];
    if (k_end < 0) {
        if (is_coh) vn_coh_block_ctx_free(&coh_ctx);
        return VN_EINVAL;
    }

    if (N == 1) {
        path[0] = k_end;
        if (is_coh) vn_coh_block_ctx_free(&coh_ctx);
        return VN_OK;
    }

    const double df_seg = 1.0 / ((double)sp->P * sp->T_seg);
    const double inv_df_seg = 1.0 / df_seg;
    const double df_cell = df_seg / (double)G;
    const int use_avx2 = vn_comb_use_avx2(spec->backend);
    const vn_coh_block_ctx *coh_ptr = is_coh ? &coh_ctx : NULL;
    const double f_end = s->t.lam[0][i];
    const double fd = s->t.lam[1][i];
    const double fdd = s->t.lam[2][i];
    const double f_base = f_end - (double)k_end * df_cell;

    /* Cell domain [0, Nf_tb) covering the tile; restrict DP to backward reachable cone [k_lo, k_hi). */
    int32_t Nf_tb = sp->n_bins * G;
    if (k_end >= Nf_tb) Nf_tb = k_end + 1;

    int64_t reach_lo, reach_hi;
    if (J == 0) {
        reach_lo = (int64_t)(N - 1) * (int64_t)d_plus;
        reach_hi = (int64_t)(N - 1) * (int64_t)d_minus;
    } else {
        int32_t max_lo = (J_cells > d_plus) ? J_cells : d_plus;
        int32_t max_hi = (J_cells > d_minus) ? J_cells : d_minus;
        reach_lo = (int64_t)(N - 2) * (int64_t)d_plus + (int64_t)max_lo;
        reach_hi = (int64_t)(N - 2) * (int64_t)d_minus + (int64_t)max_hi;
    }
    int32_t k_lo = ((int64_t)k_end - reach_lo > 0) ? (int32_t)((int64_t)k_end - reach_lo) : 0;
    int32_t k_hi = ((int64_t)k_end + reach_hi + 1 < (int64_t)Nf_tb) ? (int32_t)((int64_t)k_end + reach_hi + 1) : Nf_tb;
    const int32_t W_cone = k_hi - k_lo;
    const double f0_cone = f_base + (double)k_lo * df_cell;

    float *V0 = (float *)malloc((size_t)W_cone * sizeof(float));
    float *V0_next = (float *)malloc((size_t)W_cone * sizeof(float));
    float *Sbuf = (float *)malloc((size_t)W_cone * sizeof(float));
    int32_t *bp0 = (int32_t *)malloc((size_t)N * (size_t)W_cone * sizeof(int32_t));
    float *V1 = J ? (float *)malloc((size_t)W_cone * sizeof(float)) : NULL;
    float *V1_next = J ? (float *)malloc((size_t)W_cone * sizeof(float)) : NULL;
    int32_t *bp1 = J ? (int32_t *)malloc((size_t)N * (size_t)W_cone * sizeof(int32_t)) : NULL;

    if (!V0 || !V0_next || !Sbuf || !bp0 || (J && (!V1 || !V1_next || !bp1))) {
        free(V0); free(V0_next); free(Sbuf); free(bp0);
        free(V1); free(V1_next); free(bp1);
        if (is_coh) vn_coh_block_ctx_free(&coh_ctx);
        return VN_ENOMEM;
    }

    const float *sg = fetch_block_emission(sp, &col_lk, coh_ptr, s_start, 0, f0_cone, fd, fdd, df_cell, inv_df_seg,
                                           W_cone, use_avx2, Sbuf);
    memcpy(V0, sg, (size_t)W_cone * sizeof(float));
    if (J == 1) memcpy(V1, sg, (size_t)W_cone * sizeof(float));

    for (int32_t g = 1; g < N; g++) {
        sg = fetch_block_emission(sp, &col_lk, coh_ptr, s_start, g, f0_cone, fd, fdd, df_cell, inv_df_seg, W_cone,
                                  use_avx2, Sbuf);
        int32_t *bp0_g = bp0 + (size_t)g * (size_t)W_cone;
        int32_t *bp1_g = J ? (bp1 + (size_t)g * (size_t)W_cone) : NULL;

        for (int32_t k = 0; k < W_cone; k++) {
            /* Normal predecessor range in cone coordinates: [k - d_plus, k + d_minus]. */
            int32_t j0 = k - d_plus;
            if (j0 < 0) j0 = 0;
            int32_t j1 = k + d_minus;
            if (j1 >= W_cone) j1 = W_cone - 1;

            float best0 = V0[j0];
            int32_t arg0 = j0;
            for (int32_t j = j0 + 1; j <= j1; j++) {
                if (V0[j] > best0) {
                    best0 = V0[j];
                    arg0 = j;
                }
            }
            V0_next[k] = sg[k] + best0;
            bp0_g[k] = arg0;

            if (J == 1) {
                /* Layer-1 normal step from V1. */
                float best1 = V1[j0];
                int32_t arg1 = j0;
                for (int32_t j = j0 + 1; j <= j1; j++) {
                    if (V1[j] > best1) {
                        best1 = V1[j];
                        arg1 = j;
                    }
                }
                /* Jump transition from V0 within [k - J_cells, k + J_cells]. */
                int32_t jj0 = k - J_cells;
                if (jj0 < 0) jj0 = 0;
                int32_t jj1 = k + J_cells;
                if (jj1 >= W_cone) jj1 = W_cone - 1;
                float bestJ = V0[jj0];
                int32_t argJ = jj0;
                for (int32_t j = jj0 + 1; j <= jj1; j++) {
                    if (V0[j] > bestJ) {
                        bestJ = V0[j];
                        argJ = j;
                    }
                }
                if (bestJ > best1) {
                    V1_next[k] = sg[k] + bestJ;
                    bp1_g[k] = (argJ << 1) | 0; /* jumped from layer 0 */
                } else {
                    V1_next[k] = sg[k] + best1;
                    bp1_g[k] = (arg1 << 1) | 1; /* stayed in layer 1 */
                }
            }
        }
        float *tmp = V0; V0 = V0_next; V0_next = tmp;
        if (J == 1) { tmp = V1; V1 = V1_next; V1_next = tmp; }
    }

    int32_t cur = k_end - k_lo;
    int32_t layer = (J == 1 && V1[cur] > V0[cur]) ? 1 : 0;
    for (int32_t g = N - 1; g >= 1; g--) {
        path[g] = k_lo + cur;
        if (layer == 0) {
            cur = bp0[(size_t)g * (size_t)W_cone + (size_t)cur];
        } else {
            int32_t code = bp1[(size_t)g * (size_t)W_cone + (size_t)cur];
            layer = code & 1;
            cur = code >> 1;
        }
    }
    path[0] = k_lo + cur;

    free(V0); free(V0_next); free(Sbuf); free(bp0);
    free(V1); free(V1_next); free(bp1);

    vn_count(cnt, VN_U_MAXPLUS_CELL, (uint64_t)(1 + J) * (uint64_t)W_cone * (uint64_t)(N - 1));
    if (is_coh) {
        vn_count(cnt, VN_U_CHILD_TERM, (uint64_t)W_cone * (uint64_t)coh_ctx.M_act);
        vn_count(cnt, VN_U_SEGCOMB_FLOP, (uint64_t)W_cone * (52u * (uint64_t)coh_ctx.M_act + 300u));
        vn_coh_block_ctx_free(&coh_ctx);
    }
    return VN_OK;
}
