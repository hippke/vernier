/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * fft_cache.c -- smooth FFT size selection, thread-safe FFTW3f plan cache with wisdom,
 * and fused 2-pass cache-tiled 4-step Bailey FFT for large M >= 262144.
 */
#include <limits.h>
#include <math.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#include "spectra_internal.h"
#include "../core/vn_fftw_lock.h"
#include "../core/vn_fftw_wisdom.h"

int64_t vn_fft_next_size(int64_t target) {
    if (target <= 1) return 1;
    /* Preserve exact valid FFT class sizes (e.g. 4608 = 9*2^9, 9216 = 9*2^10, 5*2^k, 3*2^k, 2^k). */
    if (vn_fft_class(target) >= 0) return target;
    /* Otherwise prefer pure 5-smooth lengths r * 2^m with r in {1, 3, 5} (radices 0..2),
     * falling back to r = 9 only if target exceeds 5 * 2^(VN_FFT_MAXLOG2-1). */
    int64_t best5 = INT64_MAX;
    int64_t best9 = INT64_MAX;
    for (int32_t cls = 0; cls < VN_FFT_NCLASS; cls++) {
        int64_t sz = vn_fft_class_size(cls);
        if (sz >= target) {
            if (cls < 3 * VN_FFT_MAXLOG2) {
                if (sz < best5) best5 = sz;
            } else {
                if (sz < best9) best9 = sz;
            }
        }
    }
    if (best5 != INT64_MAX) return best5;
    return (best9 == INT64_MAX) ? -1 : best9;
}

#ifdef VN_HAVE_FFTW

#define VN_FFT_CACHE_MAX 384
#define VN_FFT_HSIZE 2048 /* plan pointer -> entry map; holds up to 2 plans per entry (ESTIMATE + MEASURE) */

/* Planning policy.
 *   adaptive (default; VERNIER_FFTW_MODE unset, "auto" or "adaptive"): a size is planned with FFTW_ESTIMATE first;
 *     executions of cached plans are counted (vn_fft_exec_note, called by every fftwf_execute_dft in src/spectra
 *     through the redirect in spectra_internal.h), and the first plan request after the size has run its break-even
 *     count B(n) of executions replans it with FFTW_MEASURE (n <= 131072, as before). Ski-rental rule: the time
 *     lost before the switch is at most about one MEASURE planning time, and a run that never reaches B(n) never
 *     pays the 30 ms - 1.3 s per size MEASURE costs (which dominated small-budget runs end to end).
 *   eager (VERNIER_FFTW_MODE=eager, or a wisdom file in VERNIER_FFTW_WISDOM): the previous default, FFTW_MEASURE at
 *     the first request for n <= 131072, FFTW_ESTIMATE above.
 *   measure / patient / estimate: that flag for every size (unchanged).
 *   wisdom loaded (mode unset/auto/adaptive): a size the wisdom covers gets its PATIENT plan from the
 *     first ESTIMATE request and is final; any other size runs the adaptive policy above.
 *     VERNIER_FFTW_MODE=wisdom: strict, every size ESTIMATE-or-wisdom, final (fully deterministic).
 * Old plans are retired, never destroyed (a caller may still hold one); outputs agree to fp rounding (EXACT). */
typedef struct {
    int64_t n;
    int dir;
    int mode;
    fftwf_plan plan;
    int measured;   /* plan is final (MEASURE/explicit flag/eager/ESTIMATE above the MEASURE limit) */
    int64_t up_at;  /* executions after which the adaptive policy replans with FFTW_MEASURE */
    int64_t execs;  /* executions counted so far (atomic adds) */
} vn_fft_entry;

/* the plan cache and the planner are guarded by the library-wide FFTW planner lock (decision I6, src/core) */
static int g_fft_inited = 0;
static int g_fft_mode_explicit = 0;
static int g_fft_adaptive = 1;
static int g_fft_wisdom_hybrid = 0; /* wisdom policy: covered sizes final at their wisdom plan */
static double g_fft_up_scale = 1.0;
static unsigned g_fft_flags = FFTW_ESTIMATE;
static const char *g_wisdom_path = NULL;
static int g_wisdom_write = 0;
static int g_n_entries = 0;
static vn_fft_entry g_entries[VN_FFT_CACHE_MAX];
static fftwf_plan g_hkey[VN_FFT_HSIZE]; /* written under the lock (release), read lock-free (acquire) */
static int g_hval[VN_FFT_HSIZE];
static int g_hgen = 0;                  /* bumped on every insert (invalidates thread-local memos) */

static void fft_cache_init_locked(void) {
    if (g_fft_inited) return;
    const char *mode = getenv("VERNIER_FFTW_MODE");
    g_fft_adaptive = 0;
    if (mode && strcmp(mode, "measure") == 0) {
        g_fft_flags = FFTW_MEASURE;
        g_fft_mode_explicit = 1;
    } else if (mode && strcmp(mode, "patient") == 0) {
        g_fft_flags = FFTW_PATIENT;
        g_fft_mode_explicit = 1;
    } else if (mode && strcmp(mode, "estimate") == 0) {
        g_fft_flags = FFTW_ESTIMATE;
        g_fft_mode_explicit = 1;
    } else {
        /* auto: MEASURE for n <= 131072 (+15-45 % FFT speed), ESTIMATE above so planning never stalls;
         * adaptive (default) defers the MEASURE plan to the break-even execution count, eager plans it at once. */
        g_fft_flags = FFTW_ESTIMATE;
        g_fft_mode_explicit = 0;
        g_fft_adaptive = !(mode && strcmp(mode, "eager") == 0);
    }
    g_wisdom_path = getenv("VERNIER_FFTW_WISDOM");
    if (vn_x_fftw_wisdom_init_locked()) {
        if (vn_x_fftw_wisdom_policy()) {
            /* Wisdom policy: every size is first planned with FFTW_ESTIMATE, which returns the PATIENT
             * wisdom plan where the file covers the problem (final: never replanned, deterministic);
             * a size the file does NOT cover keeps the adaptive policy (ESTIMATE, MEASURE replan
             * after its break-even count; timing-dependent like main), unless VERNIER_FFTW_MODE=wisdom asks for
             * the strict policy (uncovered sizes stay at their deterministic ESTIMATE plan). */
            g_fft_flags = FFTW_ESTIMATE;
            const int strict = vn_x_fftw_wisdom_strict();
            g_fft_mode_explicit = strict; /* strict: ESTIMATE-or-wisdom for every size, final */
            g_fft_adaptive = !strict;
            g_fft_wisdom_hybrid = 1;
        } else {
            g_fft_adaptive = 0; /* explicit wisdom file with an explicit mode: keep the eager behaviour */
        }
    }
    const char *sc = getenv("VERNIER_FFTW_UPGRADE_SCALE");
    if (sc && sc[0]) {
        double v = atof(sc);
        if (v >= 0.0) g_fft_up_scale = v;
    }
    const char *ww = getenv("VERNIER_FFTW_WISDOM_WRITE");
    g_wisdom_write = (ww && ww[0] && strcmp(ww, "0") != 0) ? 1 : 0;
    g_fft_inited = 1;
}

/* Break-even execution count of FFTW_MEASURE over FFTW_ESTIMATE: MEASURE planning time / (ESTIMATE - MEASURE
 * execution time), fitted on a desktop x86-64 core (FFTW 3.3.10 fp32, n = 64 ... 131072; both times scale with
 * the machine, so the ratio carries over): 4.4e3 ... 2.7e6 executions; model (1e9 / (n log2 n) + 2e4), x 2.4 for
 * non-powers of two (more codelet candidates). */
static int64_t fft_break_even(int64_t n) {
    double w = (double)n * log2((double)(n > 1 ? n : 2));
    double b = 1.5e9 / w + 2500.0;
    if (n & (n - 1)) b *= 1.8;
    b *= g_fft_up_scale;
    return (int64_t)b;
}

static inline size_t fft_hslot(fftwf_plan p) {
    uintptr_t x = (uintptr_t)p;
    x ^= x >> 17;
    x *= (uintptr_t)0x9E3779B97F4A7C15ull;
    return (size_t)(x >> 7) & (VN_FFT_HSIZE - 1);
}

static void fft_hinsert_locked(fftwf_plan p, int idx) {
    size_t h = fft_hslot(p);
    for (size_t k = 0; k < VN_FFT_HSIZE; k++, h = (h + 1) & (VN_FFT_HSIZE - 1)) {
        fftwf_plan cur = __atomic_load_n(&g_hkey[h], __ATOMIC_RELAXED);
        if (cur == p) {
            g_hval[h] = idx;
            break;
        }
        if (cur == NULL) {
            g_hval[h] = idx;
            __atomic_store_n(&g_hkey[h], p, __ATOMIC_RELEASE);
            break;
        }
    }
    __atomic_add_fetch(&g_hgen, 1, __ATOMIC_RELEASE);
}

static int fft_hlookup(fftwf_plan p) {
    size_t h = fft_hslot(p);
    for (size_t k = 0; k < VN_FFT_HSIZE; k++, h = (h + 1) & (VN_FFT_HSIZE - 1)) {
        fftwf_plan cur = __atomic_load_n(&g_hkey[h], __ATOMIC_ACQUIRE);
        if (cur == p) return g_hval[h];
        if (cur == NULL) return -1;
    }
    return -1;
}

/* Thread-local memo of the last executed plan: one compare per execution, an atomic add every 64. */
static _Thread_local fftwf_plan t_fft_plan = NULL;
static _Thread_local int t_fft_idx = -1;
static _Thread_local int t_fft_gen = -1;
static _Thread_local int64_t t_fft_cnt = 0;

void vn_fft_exec_note(fftwf_plan p) {
    int gen = __atomic_load_n(&g_hgen, __ATOMIC_ACQUIRE);
    if (p != t_fft_plan || gen != t_fft_gen) {
        if (t_fft_idx >= 0 && t_fft_cnt > 0) __atomic_add_fetch(&g_entries[t_fft_idx].execs, t_fft_cnt, __ATOMIC_RELAXED);
        t_fft_plan = p;
        t_fft_gen = gen;
        t_fft_idx = fft_hlookup(p);
        t_fft_cnt = 0;
    }
    if (t_fft_idx >= 0 && ++t_fft_cnt >= 64) {
        __atomic_add_fetch(&g_entries[t_fft_idx].execs, t_fft_cnt, __ATOMIC_RELAXED);
        t_fft_cnt = 0;
    }
}

void vn_fft_execute_dft_counted(fftwf_plan p, fftwf_complex *in, fftwf_complex *out) {
    (fftwf_execute_dft)(p, in, out);
    vn_fft_exec_note(p);
}

/* covered (optional out): 1 if the loaded wisdom holds the problem (probed, counted and recorded only when
 * covered != NULL, i.e. at the first plan of a size, not at its MEASURE replan). */
static fftwf_plan fft_make_plan_locked(int64_t n, int dir, int mode, unsigned flags, int *covered) {
    int inplace = (mode == 1);
    fftwf_complex *tmp_in = fftwf_alloc_complex((size_t)n);
    fftwf_complex *tmp_out = inplace ? tmp_in : fftwf_alloc_complex((size_t)n);
    if (!tmp_in || !tmp_out) {
        if (tmp_in) fftwf_free(tmp_in);
        if (!inplace && tmp_out) fftwf_free(tmp_out);
        return NULL;
    }
    if (mode == 2) flags |= FFTW_PRESERVE_INPUT;
    if (covered) *covered = vn_x_fftw_wisdom_has_locked((int)n, dir, inplace, flags); /* + VERNIER_FFTW_RECORD */
    fftwf_plan plan = fftwf_plan_dft_1d((int)n, tmp_in, tmp_out, dir, flags);
    fftwf_free(tmp_in);
    if (!inplace) fftwf_free(tmp_out);
    if (plan && g_wisdom_write && g_wisdom_path && g_wisdom_path[0]) {
        (void)fftwf_export_wisdom_to_filename(g_wisdom_path);
    }
    return plan;
}

static vn_status fft_plan_get_mode(int64_t n, int dir, int mode, fftwf_plan *out) {
    if (!out || n < 1 || n > (int64_t)INT_MAX) return VN_EINVAL;
    if (vn_fft_class(n) < 0) return VN_EINVAL;
    if (dir != FFTW_FORWARD && dir != FFTW_BACKWARD) return VN_EINVAL;

    vn_x_fftw_lock();
    fft_cache_init_locked();

    for (int i = 0; i < g_n_entries; i++) {
        vn_fft_entry *e = &g_entries[i];
        if (e->n == n && e->dir == dir && e->mode == mode) {
            if (!e->measured && __atomic_load_n(&e->execs, __ATOMIC_RELAXED) >= e->up_at) {
                fftwf_plan pm = fft_make_plan_locked(n, dir, mode, FFTW_MEASURE, NULL);
                if (pm) {
                    fft_hinsert_locked(pm, i);
                    e->plan = pm; /* the ESTIMATE plan is retired, not destroyed (callers may hold it) */
                }
                e->measured = 1;
            }
            *out = e->plan;
            vn_x_fftw_unlock();
            return VN_OK;
        }
    }

    int can_measure = (n <= 131072);
    unsigned flags = g_fft_mode_explicit ? g_fft_flags
                     : ((can_measure && !g_fft_adaptive) ? FFTW_MEASURE : FFTW_ESTIMATE);
    int covered = 0;
    fftwf_plan plan = fft_make_plan_locked(n, dir, mode, flags, &covered);
    if (!plan) {
        vn_x_fftw_unlock();
        return VN_EINTERNAL;
    }

    if (g_n_entries < VN_FFT_CACHE_MAX) {
        vn_fft_entry *e = &g_entries[g_n_entries];
        e->n = n;
        e->dir = dir;
        e->mode = mode;
        e->plan = plan;
        e->measured = g_fft_mode_explicit || !g_fft_adaptive || !can_measure || (g_fft_wisdom_hybrid && covered);
        e->up_at = fft_break_even(n);
        e->execs = 0;
        fft_hinsert_locked(plan, g_n_entries);
        g_n_entries++;
    }
    *out = plan;
    vn_x_fftw_unlock();
    return VN_OK;
}

vn_status vn_fft_plan_get(int64_t n, int dir, fftwf_plan *out) {
    return fft_plan_get_mode(n, dir, 0, out);
}

vn_status vn_fft_plan_get_inplace(int64_t n, int dir, fftwf_plan *out) {
    return fft_plan_get_mode(n, dir, 1, out);
}

vn_status vn_fft_plan_get_preserve(int64_t n, int dir, fftwf_plan *out) {
    return fft_plan_get_mode(n, dir, 2, out);
}

/* ==================== Fused 2-pass cache-tiled 4-step Bailey FFT (M >= 262144) ==================== */

#if VN_USE_AVX2
static inline void transpose_c4x4_avx2(const float *src, int64_t s_ld, float *dst, int64_t d_ld) {
    __m256d r0 = _mm256_castps_pd(_mm256_loadu_ps(src + 2 * (0 * s_ld)));
    __m256d r1 = _mm256_castps_pd(_mm256_loadu_ps(src + 2 * (1 * s_ld)));
    __m256d r2 = _mm256_castps_pd(_mm256_loadu_ps(src + 2 * (2 * s_ld)));
    __m256d r3 = _mm256_castps_pd(_mm256_loadu_ps(src + 2 * (3 * s_ld)));
    __m256d t0 = _mm256_unpacklo_pd(r0, r1);
    __m256d t1 = _mm256_unpackhi_pd(r0, r1);
    __m256d t2 = _mm256_unpacklo_pd(r2, r3);
    __m256d t3 = _mm256_unpackhi_pd(r2, r3);
    _mm256_storeu_ps(dst + 2 * (0 * d_ld), _mm256_castpd_ps(_mm256_permute2f128_pd(t0, t2, 0x20)));
    _mm256_storeu_ps(dst + 2 * (1 * d_ld), _mm256_castpd_ps(_mm256_permute2f128_pd(t1, t3, 0x20)));
    _mm256_storeu_ps(dst + 2 * (2 * d_ld), _mm256_castpd_ps(_mm256_permute2f128_pd(t0, t2, 0x31)));
    _mm256_storeu_ps(dst + 2 * (3 * d_ld), _mm256_castpd_ps(_mm256_permute2f128_pd(t1, t3, 0x31)));
}

static inline void transpose_c4x4_nt_avx2(const float *src, int64_t s_ld, float *dst, int64_t d_ld) {
    __m256d r0 = _mm256_castps_pd(_mm256_loadu_ps(src + 2 * (0 * s_ld)));
    __m256d r1 = _mm256_castps_pd(_mm256_loadu_ps(src + 2 * (1 * s_ld)));
    __m256d r2 = _mm256_castps_pd(_mm256_loadu_ps(src + 2 * (2 * s_ld)));
    __m256d r3 = _mm256_castps_pd(_mm256_loadu_ps(src + 2 * (3 * s_ld)));
    __m256d t0 = _mm256_unpacklo_pd(r0, r1);
    __m256d t1 = _mm256_unpackhi_pd(r0, r1);
    __m256d t2 = _mm256_unpacklo_pd(r2, r3);
    __m256d t3 = _mm256_unpackhi_pd(r2, r3);
    _mm256_stream_ps(dst + 2 * (0 * d_ld), _mm256_castpd_ps(_mm256_permute2f128_pd(t0, t2, 0x20)));
    _mm256_stream_ps(dst + 2 * (1 * d_ld), _mm256_castpd_ps(_mm256_permute2f128_pd(t1, t3, 0x20)));
    _mm256_stream_ps(dst + 2 * (2 * d_ld), _mm256_castpd_ps(_mm256_permute2f128_pd(t0, t2, 0x31)));
    _mm256_stream_ps(dst + 2 * (3 * d_ld), _mm256_castpd_ps(_mm256_permute2f128_pd(t1, t3, 0x31)));
}
#endif

static inline __attribute__((unused)) void transpose_c4x4_scalar(const float *src, int64_t s_ld, float *dst, int64_t d_ld) {
    for (int64_t r = 0; r < 4; r++) {
        for (int64_t c = 0; c < 4; c++) {
            dst[2 * (c * d_ld + r) + 0] = src[2 * (r * s_ld + c) + 0];
            dst[2 * (c * d_ld + r) + 1] = src[2 * (r * s_ld + c) + 1];
        }
    }
}

vn_status vn_fft_4step_init_min(int64_t M, int dir, int64_t min_M, vn_fft_4step *out) {
    memset(out, 0, sizeof *out);
    if (dir != FFTW_FORWARD || M < min_M) return VN_OK;
    int64_t rad = M;
    int m = 0;
    while ((rad & 1) == 0) { rad >>= 1; m++; }
    if (m < 10) return VN_OK;

    int best_mc = -1;
    int64_t best_max = M;
    for (int mc = 8; mc <= 12 && mc <= m; mc++) {
        int64_t C = 1LL << mc;
        int64_t R = rad << (m - mc);
        if (R <= 4096 && C <= 4096 && R >= 64 && C >= 64 &&
            (R & 15) == 0 && (C & 15) == 0 &&
            vn_fft_class(R) >= 0 && vn_fft_class(C) >= 0) {
            int64_t mx = (R > C) ? R : C;
            if (mx <= best_max) {
                best_max = mx;
                best_mc = mc;
            }
        }
    }
    if (best_mc < 0) return VN_OK;

    int64_t C = 1LL << best_mc;
    int64_t R = M / C;
    const int plan_R_oop = (R <= 512);
    fftwf_plan plan_R = NULL, plan_C = NULL;
    /* Out-of-place FFTW_PRESERVE_INPUT R-pt plan for R <= 512 (L1D-hot, 28-50% faster than in-place);
     * in-place for R >= 1024 to avoid spilling 48 KB L1D on 1.5M-4M multi-phase Pass 1. */
    vn_status st = plan_R_oop
                       ? vn_fft_plan_get_preserve(R, FFTW_FORWARD, &plan_R)
                       : vn_fft_plan_get_inplace(R, FFTW_FORWARD, &plan_R);
    if (st != VN_OK) return st;
    /* Out-of-place C-pt plan for fused Pass 2+3: reads ws->work once into L2-resident strip! */
    st = vn_fft_plan_get(C, FFTW_FORWARD, &plan_C);
    if (st != VN_OK) return st;

    out->enabled = 1;
    out->plan_R_oop = plan_R_oop;
    out->R = R;
    out->C = C;
    out->C_pad = C + 8; /* +64 bytes per row: preserves 64B alignment, eliminates 4K cache set aliasing */
    out->R_pad = R + 8;
    out->plan_R = plan_R;
    out->plan_C = plan_C;
    return VN_OK;
}

vn_status vn_fft_4step_init(int64_t M, int dir, vn_fft_4step *out) {
    static int64_t s_min_M = -1;
    if (s_min_M < 0) {
        int64_t v = 65536;
        const char *env = getenv("VERNIER_FFT_4STEP_MIN");
        if (env && env[0]) {
            long long e = atoll(env);
            if (e >= 4096) v = (int64_t)e;
        }
        __atomic_store_n(&s_min_M, v, __ATOMIC_RELAXED);
    }
    return vn_fft_4step_init_min(M, dir, __atomic_load_n(&s_min_M, __ATOMIC_RELAXED), out);
}

size_t vn_fft_4step_ws_bytes(const vn_fft_4step *p) {
    if (!p || !p->enabled) return 0;
    int64_t max_pad = (p->R_pad > p->C_pad) ? p->R_pad : p->C_pad;
    size_t b_work = ((sizeof(fftwf_complex) * (size_t)(p->R * p->C_pad) + 63u) & ~63u);
    size_t b_strip = ((sizeof(fftwf_complex) * (size_t)(16 * max_pad) + 63u) & ~63u);
    return b_work + b_strip;
}

int vn_fft_4step_ws_bind(const vn_fft_4step *p, vn_spec_scratch *sc, vn_fft_4step_ws *ws) {
    ws->work = NULL;
    ws->strip = NULL;
    if (!p->enabled) return 1;
    int64_t max_pad = (p->R_pad > p->C_pad) ? p->R_pad : p->C_pad;
    ws->work = (fftwf_complex *)vn_spec_scratch_alloc(sc, sizeof(fftwf_complex) * (size_t)(p->R * p->C_pad));
    ws->strip = (fftwf_complex *)vn_spec_scratch_alloc(sc, sizeof(fftwf_complex) * (size_t)(16 * max_pad));
    return (ws->work && ws->strip) ? 1 : 0;
}

int vn_fft_4step_ws_alloc(const vn_fft_4step *p, vn_fft_4step_ws *ws) {
    ws->work = NULL;
    ws->strip = NULL;
    if (!p->enabled) return 1;
    int64_t max_pad = (p->R_pad > p->C_pad) ? p->R_pad : p->C_pad;
    ws->work = fftwf_alloc_complex((size_t)(p->R * p->C_pad));
    ws->strip = fftwf_alloc_complex((size_t)(16 * max_pad));
    if (!ws->work || !ws->strip) {
        vn_fft_4step_ws_free(ws);
        return 0;
    }
    return 1;
}

void vn_fft_4step_ws_free(vn_fft_4step_ws *ws) {
    if (ws->work) { fftwf_free(ws->work); ws->work = NULL; }
    if (ws->strip) { fftwf_free(ws->strip); ws->strip = NULL; }
}

/* ==================== Thread-local pre-faulted scratch slab (<= 448 MB 1T / 192 MB MT) ==================== */

#define VN_SPEC_SCRATCH_POOL_MAX_1T (448u << 20)
#define VN_SPEC_SCRATCH_POOL_MAX_MT (192u << 20)

typedef struct {
    uint8_t *buf;
    size_t cap;
    int in_use;
} vn_tl_scratch;

static pthread_once_t g_tl_key_once = PTHREAD_ONCE_INIT;
static pthread_key_t g_tl_key;

static void tl_scratch_dtor(void *ptr) {
    vn_tl_scratch *tl = (vn_tl_scratch *)ptr;
    if (tl) {
        if (tl->buf) fftwf_free(tl->buf);
        free(tl);
    }
}

static void tl_key_init(void) {
    (void)pthread_key_create(&g_tl_key, tl_scratch_dtor);
}

static size_t align64(size_t n) {
    return (n + 63u) & ~63u;
}

int vn_spec_scratch_begin(vn_spec_scratch *sc, size_t total_bytes) {
    memset(sc, 0, sizeof *sc);
    if (total_bytes == 0) return 1;
    /* Add headroom for +320B per-allocation cache-coloring stagger (prevents 4K/64K L1/L2 set aliasing). */
    size_t need = align64(total_bytes + 8192u);
    size_t pool_max = VN_SPEC_SCRATCH_POOL_MAX_1T;
#ifdef _OPENMP
    if (omp_get_max_threads() > 1) pool_max = VN_SPEC_SCRATCH_POOL_MAX_MT;
#endif

    if (need <= pool_max) {
        (void)pthread_once(&g_tl_key_once, tl_key_init);
        vn_tl_scratch *tl = (vn_tl_scratch *)pthread_getspecific(g_tl_key);
        if (!tl) {
            tl = (vn_tl_scratch *)calloc(1, sizeof *tl);
            if (tl && pthread_setspecific(g_tl_key, tl) != 0) {
                free(tl);
                tl = NULL;
            }
        }
        if (tl && !tl->in_use) {
            if (tl->cap < need) {
                uint8_t *nb = (uint8_t *)fftwf_malloc(need);
                if (!nb) return 0;
                if (tl->buf) fftwf_free(tl->buf);
                tl->buf = nb;
                tl->cap = need;
            }
            tl->in_use = 1;
            sc->base = tl->buf;
            sc->cap = tl->cap;
            sc->off = 0;
            sc->from_pool = 1;
            return 1;
        }
    }

    uint8_t *nb = (uint8_t *)fftwf_malloc(need);
    if (!nb) return 0;
    sc->base = nb;
    sc->cap = need;
    sc->off = 0;
    sc->from_pool = 0;
    return 1;
}

void *vn_spec_scratch_alloc(vn_spec_scratch *sc, size_t bytes) {
    if (!sc || !sc->base) return NULL;
    size_t sz = align64(bytes);
    if (sz == 0) sz = 64u;
    size_t step = (sz >= 4096u) ? (sz + 320u) : sz; /* +5 cache lines breaks 4K/64K power-of-2 set aliasing */
    if (sc->off + sz > sc->cap) return NULL;
    void *p = sc->base + sc->off;
    sc->off += (sc->off + step <= sc->cap) ? step : sz;
    return p;
}

void vn_spec_scratch_end(vn_spec_scratch *sc) {
    if (!sc || !sc->base) return;
    if (sc->from_pool) {
        vn_tl_scratch *tl = (vn_tl_scratch *)pthread_getspecific(g_tl_key);
        if (tl) tl->in_use = 0;
    } else {
        fftwf_free(sc->base);
    }
    memset(sc, 0, sizeof *sc);
}

void vn_fft_4step_pass1_w1(const vn_fft_4step *p, const fftwf_complex *in, fftwf_complex *work_out,
                           fftwf_complex *strip_buf, int64_t r_step, int64_t P_step, int use_nt_work) {
    enum { BLK = 16 };
    const int64_t R = p->R, C = p->C, C_pad = p->C_pad, R_pad = p->R_pad;
    const int64_t M = R * C;
    const double invM = 1.0 / (double)M;
    const float *in_f = (const float *)in;
    float *wf = (float *)work_out;
    float *sf = (float *)strip_buf;

    /* Factored L1-resident W1_R table: exp(-2*pi*i * r_step * j1 / (P_step * R)), R <= 4096. */
    const int has_w1 = (r_step > 0 && P_step > 1 && R <= 4096);
    float w1_tab[2 * 4096];
    double j2_step_r = 1.0, j2_step_i = 0.0;
    double w1_j2_slope = 0.0;
    if (has_w1) {
        double r_slope = -(double)r_step / ((double)P_step * (double)R);
        double rd1 = r_slope - floor(r_slope);
        double rd1r = cos(VN_TWO_PI * rd1), rd1i = sin(VN_TWO_PI * rd1);
        double cr = 1.0, ci = 0.0;
        for (int64_t j1 = 0; j1 < R; j1++) {
            if ((j1 & 255) == 0) {
                double ct = r_slope * (double)j1; ct -= floor(ct);
                cr = cos(VN_TWO_PI * ct); ci = sin(VN_TWO_PI * ct);
            }
            w1_tab[2 * j1 + 0] = (float)cr;
            w1_tab[2 * j1 + 1] = (float)ci;
            double tr = cr * rd1r - ci * rd1i; ci = cr * rd1i + ci * rd1r; cr = tr;
        }
        w1_j2_slope = -(double)r_step / ((double)P_step * (double)M);
        double j2_c = w1_j2_slope - floor(w1_j2_slope);
        j2_step_r = cos(VN_TWO_PI * j2_c);
        j2_step_i = sin(VN_TWO_PI * j2_c);
    }

    /* Step for d1(j2) = exp(-2*pi*i * j2 / M): re-anchored every 64 columns to eliminate 98% of trig calls. */
    double invM_cyc = -invM - floor(-invM);
    const double dm1r = cos(VN_TWO_PI * invM_cyc), dm1i = sin(VN_TWO_PI * invM_cyc);
    double d1r_col = 1.0, d1i_col = 0.0;
    double cj2_r = 1.0, cj2_i = 0.0;

    /* Pass 1: 4-row-major column gather -> optional L1 W1_R -> R-pt FFT -> 2-stream AVX2 twiddle -> work_out */
    _Alignas(32) fftwf_complex tmp_col[4096];
    float *tmp_f = (float *)tmp_col;

    for (int64_t j2_0 = 0; j2_0 < C; j2_0 += BLK) {
        int64_t nb = (j2_0 + BLK <= C) ? BLK : (C - j2_0);
        for (int64_t j1_0 = 0; j1_0 < R; j1_0 += 4) {
            for (int64_t c = 0; c < nb; c += 4) {
#if VN_USE_AVX2
                transpose_c4x4_avx2(in_f + 2 * (j1_0 * C + j2_0 + c), C, sf + 2 * (c * R_pad + j1_0), R_pad);
#else
                transpose_c4x4_scalar(in_f + 2 * (j1_0 * C + j2_0 + c), C, sf + 2 * (c * R_pad + j1_0), R_pad);
#endif
            }
        }

        for (int64_t b = 0; b < nb; b++) {
            int64_t j2 = j2_0 + b;
            fftwf_complex *col = strip_buf + b * R_pad;
            float *cf = (float *)col;
            const float *src_tw = cf;

            if (has_w1) {
                float *w_dst = p->plan_R_oop ? tmp_f : cf;
                int64_t j1 = 0;
#if VN_USE_AVX2
                for (; j1 + 8 <= R; j1 += 8) {
                    __m256 v0 = _mm256_loadu_ps(cf + 2 * j1);
                    __m256 v0s = _mm256_shuffle_ps(v0, v0, 0xB1);
                    __m256 w0 = _mm256_loadu_ps(w1_tab + 2 * j1);
                    _mm256_storeu_ps(w_dst + 2 * j1, _mm256_fmaddsub_ps(v0, _mm256_moveldup_ps(w0),
                                     _mm256_mul_ps(v0s, _mm256_movehdup_ps(w0))));

                    __m256 v1 = _mm256_loadu_ps(cf + 2 * j1 + 8);
                    __m256 v1s = _mm256_shuffle_ps(v1, v1, 0xB1);
                    __m256 w1 = _mm256_loadu_ps(w1_tab + 2 * j1 + 8);
                    _mm256_storeu_ps(w_dst + 2 * j1 + 8, _mm256_fmaddsub_ps(v1, _mm256_moveldup_ps(w1),
                                     _mm256_mul_ps(v1s, _mm256_movehdup_ps(w1))));
                }
#endif
                for (; j1 < R; j1++) {
                    float wr = w1_tab[2 * j1], wi = w1_tab[2 * j1 + 1];
                    float xr = cf[2 * j1], xi = cf[2 * j1 + 1];
                    w_dst[2 * j1 + 0] = xr * wr - xi * wi;
                    w_dst[2 * j1 + 1] = xr * wi + xi * wr;
                }
                fftwf_execute_dft(p->plan_R, p->plan_R_oop ? tmp_col : col, col);
            } else if (p->plan_R_oop) {
                fftwf_execute_dft(p->plan_R, col, tmp_col);
                if (j2 == 0) {
                    memcpy(cf, tmp_f, sizeof(float) * 2u * (size_t)R);
                } else {
                    src_tw = tmp_f;
                }
            } else {
                fftwf_execute_dft(p->plan_R, col, col);
            }

            if ((j2 & 63) == 0) {
                double sc = -(double)j2 * invM; sc -= floor(sc);
                d1r_col = cos(VN_TWO_PI * sc);
                d1i_col = sin(VN_TWO_PI * sc);
                if (has_w1) {
                    double wc = w1_j2_slope * (double)j2; wc -= floor(wc);
                    cj2_r = cos(VN_TWO_PI * wc);
                    cj2_i = sin(VN_TWO_PI * wc);
                }
            }

            if (j2 != 0) {
                const double d1r = d1r_col, d1i = d1i_col;
                double cur_r = has_w1 ? cj2_r : 1.0;
                double cur_i = has_w1 ? cj2_i : 0.0;
#if VN_USE_AVX2
                double d2r = d1r * d1r - d1i * d1i, d2i = 2.0 * d1r * d1i;
                double d4r = d2r * d2r - d2i * d2i, d4i = 2.0 * d2r * d2i;
                double d8r = d4r * d4r - d4i * d4i, d8i = 2.0 * d4r * d4i;
                double d16r = d8r * d8r - d8i * d8i, d16i = 2.0 * d8r * d8i;
                double d32r = d16r * d16r - d16i * d16i, d32i = 2.0 * d16r * d16i;
                double d64r = d32r * d32r - d32i * d32i, d64i = 2.0 * d32r * d32i;
                __m256 vs8r = _mm256_set1_ps((float)d8r);
                __m256 vs8i = _mm256_set1_ps((float)d8i);
                __m256 vo4r = _mm256_set1_ps((float)d4r);
                __m256 vo4i = _mm256_set1_ps((float)d4i);
                float lr[8], li[8];
                {
                    double cr = 1.0, ci = 0.0;
                    for (int l = 0; l < 4; l++) {
                        lr[2 * l] = (float)cr; lr[2 * l + 1] = (float)cr;
                        li[2 * l] = (float)ci; li[2 * l + 1] = (float)ci;
                        double tr = cr * d1r - ci * d1i;
                        ci = cr * d1i + ci * d1r;
                        cr = tr;
                    }
                }
                __m256 vlr = _mm256_loadu_ps(lr), vli = _mm256_loadu_ps(li);
                for (int64_t k0 = 0; k0 < R; k0 += 64) {
                    int64_t k1_end = (k0 + 64 < R) ? (k0 + 64) : R;
                    __m256 b0r = _mm256_set1_ps((float)cur_r);
                    __m256 b0i = _mm256_set1_ps((float)cur_i);
                    __m256 wr0 = _mm256_fnmadd_ps(b0i, vli, _mm256_mul_ps(b0r, vlr));
                    __m256 wi0 = _mm256_fmadd_ps(b0i, vlr, _mm256_mul_ps(b0r, vli));
                    __m256 wr1 = _mm256_fnmadd_ps(wi0, vo4i, _mm256_mul_ps(wr0, vo4r));
                    __m256 wi1 = _mm256_fmadd_ps(wi0, vo4r, _mm256_mul_ps(wr0, vo4i));
                    int64_t k1 = k0;
                    for (; k1 + 8 <= k1_end; k1 += 8) {
                        __m256 v0 = _mm256_loadu_ps(src_tw + 2 * k1);
                        __m256 v0s = _mm256_shuffle_ps(v0, v0, 0xB1);
                        _mm256_storeu_ps(cf + 2 * k1, _mm256_fmaddsub_ps(v0, wr0, _mm256_mul_ps(v0s, wi0)));

                        __m256 v1 = _mm256_loadu_ps(src_tw + 2 * k1 + 8);
                        __m256 v1s = _mm256_shuffle_ps(v1, v1, 0xB1);
                        _mm256_storeu_ps(cf + 2 * k1 + 8, _mm256_fmaddsub_ps(v1, wr1, _mm256_mul_ps(v1s, wi1)));

                        __m256 nwr0 = _mm256_fnmadd_ps(wi0, vs8i, _mm256_mul_ps(wr0, vs8r));
                        __m256 nwi0 = _mm256_fmadd_ps(wi0, vs8r, _mm256_mul_ps(wr0, vs8i));
                        __m256 nwr1 = _mm256_fnmadd_ps(wi1, vs8i, _mm256_mul_ps(wr1, vs8r));
                        __m256 nwi1 = _mm256_fmadd_ps(wi1, vs8r, _mm256_mul_ps(wr1, vs8i));
                        wr0 = nwr0; wi0 = nwi0; wr1 = nwr1; wi1 = nwi1;
                    }
                    if (k1 < k1_end) {
                        double c_off = has_w1 ? (w1_j2_slope * (double)j2) : 0.0;
                        double ct = c_off - (double)j2 * invM * (double)k1; ct -= floor(ct);
                        double sr = cos(VN_TWO_PI * ct), si = sin(VN_TWO_PI * ct);
                        for (; k1 < k1_end; k1++) {
                            float tr = (float)sr, ti = (float)si;
                            float xr = src_tw[2 * k1], xi = src_tw[2 * k1 + 1];
                            cf[2 * k1]     = xr * tr - xi * ti;
                            cf[2 * k1 + 1] = xr * ti + xi * tr;
                            double nsr = sr * d1r - si * d1i; si = sr * d1i + si * d1r; sr = nsr;
                        }
                    }
                    double tr = cur_r * d64r - cur_i * d64i;
                    cur_i = cur_r * d64i + cur_i * d64r;
                    cur_r = tr;
                }
#else
                double slope = -(double)j2 * invM;
                double c_off = has_w1 ? (w1_j2_slope * (double)j2) : 0.0;
                double cr = cur_r, ci = cur_i;
                for (int64_t k1 = 0; k1 < R; k1++) {
                    if ((k1 & 255) == 0 && k1 > 0) {
                        double ct = c_off + slope * (double)k1; ct -= floor(ct);
                        cr = cos(VN_TWO_PI * ct); ci = sin(VN_TWO_PI * ct);
                    }
                    float tr = (float)cr, ti = (float)ci;
                    float xr = src_tw[2 * k1], xi = src_tw[2 * k1 + 1];
                    cf[2 * k1]     = xr * tr - xi * ti;
                    cf[2 * k1 + 1] = xr * ti + xi * tr;
                    double ncr = cr * d1r - ci * d1i;
                    ci = cr * d1i + ci * d1r;
                    cr = ncr;
                }
#endif
            }

            {
                double nr = d1r_col * dm1r - d1i_col * dm1i;
                d1i_col = d1r_col * dm1i + d1i_col * dm1r;
                d1r_col = nr;
            }
            if (has_w1) {
                double nr = cj2_r * j2_step_r - cj2_i * j2_step_i;
                cj2_i = cj2_r * j2_step_i + cj2_i * j2_step_r;
                cj2_r = nr;
            }
        }

#if VN_USE_AVX2
        const int do_nt_work = (use_nt_work && ((((uintptr_t)wf) & 31u) == 0) && ((C_pad & 3) == 0));
        if (do_nt_work) {
            for (int64_t k1_0 = 0; k1_0 < R; k1_0 += 4) {
                for (int64_t r = 0; r < nb; r += 4) {
                    transpose_c4x4_nt_avx2(sf + 2 * (r * R_pad + k1_0), R_pad, wf + 2 * (k1_0 * C_pad + j2_0 + r), C_pad);
                }
            }
        } else {
            for (int64_t k1_0 = 0; k1_0 < R; k1_0 += 4) {
                for (int64_t r = 0; r < nb; r += 4) {
                    transpose_c4x4_avx2(sf + 2 * (r * R_pad + k1_0), R_pad, wf + 2 * (k1_0 * C_pad + j2_0 + r), C_pad);
                }
            }
        }
#else
        (void)use_nt_work;
        for (int64_t k1_0 = 0; k1_0 < R; k1_0 += 4) {
            for (int64_t r = 0; r < nb; r += 4) {
                transpose_c4x4_scalar(sf + 2 * (r * R_pad + k1_0), R_pad, wf + 2 * (k1_0 * C_pad + j2_0 + r), C_pad);
            }
        }
#endif
    }
#if VN_USE_AVX2
    if (use_nt_work && ((((uintptr_t)wf) & 31u) == 0) && ((C_pad & 3) == 0)) _mm_sfence();
#endif
}

/* Fused multi-phase Pass 1 (P_step in 2..4): reads `in` ONCE and transposes ONCE into L2-resident col_raw,
 * then produces all P_step W1-shifted work matrices in a single pass (cuts strided DRAM reads by P_step x!).
 * strip2_buf must hold at least 2 * 32 * R_pad complexes. */
void vn_fft_4step_pass1_w1_multi(const vn_fft_4step *p, const fftwf_complex *in, fftwf_complex *work_all,
                                 size_t work_ld, fftwf_complex *strip2_buf, int64_t P_step, int use_nt_work) {
    enum { BLK_MAX = 32 };
    const int64_t R = p->R, C = p->C, C_pad = p->C_pad, R_pad = p->R_pad;
    if (P_step < 2 || P_step > 4 || R > 4096) {
        for (int64_t r_step = 0; r_step < P_step; r_step++) {
            vn_fft_4step_pass1_w1(p, in, work_all + (size_t)r_step * work_ld, strip2_buf, r_step, P_step, use_nt_work);
        }
        return;
    }

    /* Use blk=32 when R<=1024 (2*32*R_pad <= 528 KB < 1.25 MB L2 -> 2x fewer TLB misses),
     * and blk=16 when R>1024 (2*16*2056*8 = 526 KB -> avoids spilling L2 on 1.5M-4M!). */
    const int64_t blk = (R <= 1024) ? 32 : 16;
    const int64_t M = R * C;
    const double invM = 1.0 / (double)M;
    const float *in_f = (const float *)in;
    fftwf_complex *col_raw = strip2_buf;
    fftwf_complex *col_wrk = strip2_buf + (size_t)(blk * R_pad);
    float *raw_f = (float *)col_raw;
    float *wrk_f = (float *)col_wrk;

    /* Precompute W1_R tables for r_step = 1..P_step-1 (at most 3 * 32 KB = 96 KB, L2-resident). */
    float w1_tab[4][2 * 4096];
    double w1_j2_slope[4] = {0.0, 0.0, 0.0, 0.0};
    double j2_step_r[4] = {1.0, 1.0, 1.0, 1.0};
    double j2_step_i[4] = {0.0, 0.0, 0.0, 0.0};
    for (int64_t rs = 1; rs < P_step; rs++) {
        double r_slope = -(double)rs / ((double)P_step * (double)R);
        double rd1 = r_slope - floor(r_slope);
        double rd1r = cos(VN_TWO_PI * rd1), rd1i = sin(VN_TWO_PI * rd1);
        double cr = 1.0, ci = 0.0;
        for (int64_t j1 = 0; j1 < R; j1++) {
            if ((j1 & 255) == 0) {
                double ct = r_slope * (double)j1; ct -= floor(ct);
                cr = cos(VN_TWO_PI * ct); ci = sin(VN_TWO_PI * ct);
            }
            w1_tab[rs][2 * j1 + 0] = (float)cr;
            w1_tab[rs][2 * j1 + 1] = (float)ci;
            double tr = cr * rd1r - ci * rd1i; ci = cr * rd1i + ci * rd1r; cr = tr;
        }
        w1_j2_slope[rs] = -(double)rs / ((double)P_step * (double)M);
        double j2_c = w1_j2_slope[rs] - floor(w1_j2_slope[rs]);
        j2_step_r[rs] = cos(VN_TWO_PI * j2_c);
        j2_step_i[rs] = sin(VN_TWO_PI * j2_c);
    }

    double invM_cyc = -invM - floor(-invM);
    const double dm1r = cos(VN_TWO_PI * invM_cyc), dm1i = sin(VN_TWO_PI * invM_cyc);
    double d1r_blk[BLK_MAX], d1i_blk[BLK_MAX];
#if VN_USE_AVX2
    double d64r_blk[BLK_MAX], d64i_blk[BLK_MAX];
    float d4r_blk[BLK_MAX], d4i_blk[BLK_MAX], d8r_blk[BLK_MAX], d8i_blk[BLK_MAX];
    float lr_blk[BLK_MAX][8], li_blk[BLK_MAX][8];
#endif
    double cj2_r[4][BLK_MAX], cj2_i[4][BLK_MAX];
    double d1r_col = 1.0, d1i_col = 0.0;
    double cj2_cur_r[4] = {1.0, 1.0, 1.0, 1.0};
    double cj2_cur_i[4] = {0.0, 0.0, 0.0, 0.0};
    _Alignas(32) fftwf_complex tmp_col[4096];
    float *tmp_f = (float *)tmp_col;

    int any_nt = 0;
    for (int64_t j2_0 = 0; j2_0 < C; j2_0 += blk) {
        int64_t nb = (j2_0 + blk <= C) ? blk : (C - j2_0);
        /* 1) Read & transpose `in` ONCE into L2-resident col_raw! */
        for (int64_t j1_0 = 0; j1_0 < R; j1_0 += 4) {
            for (int64_t c = 0; c < nb; c += 4) {
#if VN_USE_AVX2
                transpose_c4x4_avx2(in_f + 2 * (j1_0 * C + j2_0 + c), C, raw_f + 2 * (c * R_pad + j1_0), R_pad);
#else
                transpose_c4x4_scalar(in_f + 2 * (j1_0 * C + j2_0 + c), C, raw_f + 2 * (c * R_pad + j1_0), R_pad);
#endif
            }
        }

        /* Precompute per-column twiddle steps for this BLK slab once across all P_step phases. */
        for (int64_t b = 0; b < nb; b++) {
            int64_t j2 = j2_0 + b;
            if ((j2 & 63) == 0) {
                double sc = -(double)j2 * invM; sc -= floor(sc);
                d1r_col = cos(VN_TWO_PI * sc);
                d1i_col = sin(VN_TWO_PI * sc);
                for (int64_t rs = 1; rs < P_step; rs++) {
                    double wc = w1_j2_slope[rs] * (double)j2; wc -= floor(wc);
                    cj2_cur_r[rs] = cos(VN_TWO_PI * wc);
                    cj2_cur_i[rs] = sin(VN_TWO_PI * wc);
                }
            }
            d1r_blk[b] = d1r_col;
            d1i_blk[b] = d1i_col;
#if VN_USE_AVX2
            if (j2 != 0) {
                double d1r = d1r_col, d1i = d1i_col;
                double d2r = d1r * d1r - d1i * d1i, d2i = 2.0 * d1r * d1i;
                double d4r = d2r * d2r - d2i * d2i, d4i = 2.0 * d2r * d2i;
                double d8r = d4r * d4r - d4i * d4i, d8i = 2.0 * d4r * d4i;
                double d16r = d8r * d8r - d8i * d8i, d16i = 2.0 * d8r * d8i;
                double d32r = d16r * d16r - d16i * d16i, d32i = 2.0 * d16r * d16i;
                d64r_blk[b] = d32r * d32r - d32i * d32i;
                d64i_blk[b] = 2.0 * d32r * d32i;
                d4r_blk[b] = (float)d4r; d4i_blk[b] = (float)d4i;
                d8r_blk[b] = (float)d8r; d8i_blk[b] = (float)d8i;
                double cr = 1.0, ci = 0.0;
                for (int l = 0; l < 4; l++) {
                    lr_blk[b][2 * l] = lr_blk[b][2 * l + 1] = (float)cr;
                    li_blk[b][2 * l] = li_blk[b][2 * l + 1] = (float)ci;
                    double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
                }
            }
#endif
            cj2_r[0][b] = 1.0; cj2_i[0][b] = 0.0;
            for (int64_t rs = 1; rs < P_step; rs++) {
                cj2_r[rs][b] = cj2_cur_r[rs];
                cj2_i[rs][b] = cj2_cur_i[rs];
                double nr = cj2_cur_r[rs] * j2_step_r[rs] - cj2_cur_i[rs] * j2_step_i[rs];
                cj2_cur_i[rs] = cj2_cur_r[rs] * j2_step_i[rs] + cj2_cur_i[rs] * j2_step_r[rs];
                cj2_cur_r[rs] = nr;
            }
            double nr = d1r_col * dm1r - d1i_col * dm1i;
            d1i_col = d1r_col * dm1i + d1i_col * dm1r;
            d1r_col = nr;
        }

        /* 2) Process all P_step phases from L2-hot col_raw -> L1-hot col_wrk -> work_all[rs]! */
        for (int64_t rs = 0; rs < P_step; rs++) {
            float *wf = (float *)(work_all + (size_t)rs * work_ld);
            const float *wtab = (rs > 0) ? w1_tab[rs] : NULL;
            for (int64_t b = 0; b < nb; b++) {
                int64_t j2 = j2_0 + b;
                const float *src_c = raw_f + 2 * (b * R_pad);
                fftwf_complex *col = col_wrk + b * R_pad;
                float *cf = (float *)col;

                if (rs == 0) {
                    if (p->plan_R_oop) {
                        /* Out-of-place FFTW_PRESERVE_INPUT directly from col_raw -> col_wrk (zero memcpy!). */
                        fftwf_execute_dft(p->plan_R, col_raw + b * R_pad, col);
                    } else {
                        memcpy(cf, src_c, sizeof(float) * 2u * (size_t)R);
                        fftwf_execute_dft(p->plan_R, col, col);
                    }
                } else {
                    float *w_dst = p->plan_R_oop ? tmp_f : cf;
                    int64_t j1 = 0;
#if VN_USE_AVX2
                    for (; j1 + 8 <= R; j1 += 8) {
                        __m256 v0 = _mm256_loadu_ps(src_c + 2 * j1);
                        __m256 v0s = _mm256_shuffle_ps(v0, v0, 0xB1);
                        __m256 w0 = _mm256_loadu_ps(wtab + 2 * j1);
                        _mm256_storeu_ps(w_dst + 2 * j1, _mm256_fmaddsub_ps(v0, _mm256_moveldup_ps(w0),
                                         _mm256_mul_ps(v0s, _mm256_movehdup_ps(w0))));

                        __m256 v1 = _mm256_loadu_ps(src_c + 2 * j1 + 8);
                        __m256 v1s = _mm256_shuffle_ps(v1, v1, 0xB1);
                        __m256 w1 = _mm256_loadu_ps(wtab + 2 * j1 + 8);
                        _mm256_storeu_ps(w_dst + 2 * j1 + 8, _mm256_fmaddsub_ps(v1, _mm256_moveldup_ps(w1),
                                         _mm256_mul_ps(v1s, _mm256_movehdup_ps(w1))));
                    }
#endif
                    for (; j1 < R; j1++) {
                        float wr = wtab[2 * j1], wi = wtab[2 * j1 + 1];
                        float xr = src_c[2 * j1], xi = src_c[2 * j1 + 1];
                        w_dst[2 * j1 + 0] = xr * wr - xi * wi;
                        w_dst[2 * j1 + 1] = xr * wi + xi * wr;
                    }
                    fftwf_execute_dft(p->plan_R, p->plan_R_oop ? tmp_col : col, col);
                }

                if (j2 != 0) {
                    const double d1r = d1r_blk[b], d1i = d1i_blk[b];
                    double cur_r = cj2_r[rs][b], cur_i = cj2_i[rs][b];
#if VN_USE_AVX2
                    const double d64r = d64r_blk[b], d64i = d64i_blk[b];
                    __m256 vs8r = _mm256_set1_ps(d8r_blk[b]), vs8i = _mm256_set1_ps(d8i_blk[b]);
                    __m256 vo4r = _mm256_set1_ps(d4r_blk[b]), vo4i = _mm256_set1_ps(d4i_blk[b]);
                    __m256 vlr = _mm256_loadu_ps(lr_blk[b]), vli = _mm256_loadu_ps(li_blk[b]);
                    for (int64_t k0 = 0; k0 < R; k0 += 64) {
                        int64_t k1_end = (k0 + 64 < R) ? (k0 + 64) : R;
                        __m256 b0r = _mm256_set1_ps((float)cur_r), b0i = _mm256_set1_ps((float)cur_i);
                        __m256 wr0 = _mm256_fnmadd_ps(b0i, vli, _mm256_mul_ps(b0r, vlr));
                        __m256 wi0 = _mm256_fmadd_ps(b0i, vlr, _mm256_mul_ps(b0r, vli));
                        __m256 wr1 = _mm256_fnmadd_ps(wi0, vo4i, _mm256_mul_ps(wr0, vo4r));
                        __m256 wi1 = _mm256_fmadd_ps(wi0, vo4r, _mm256_mul_ps(wr0, vo4i));
                        int64_t k1 = k0;
                        for (; k1 + 8 <= k1_end; k1 += 8) {
                            __m256 v0 = _mm256_loadu_ps(cf + 2 * k1);
                            __m256 v0s = _mm256_shuffle_ps(v0, v0, 0xB1);
                            _mm256_storeu_ps(cf + 2 * k1, _mm256_fmaddsub_ps(v0, wr0, _mm256_mul_ps(v0s, wi0)));

                            __m256 v1 = _mm256_loadu_ps(cf + 2 * k1 + 8);
                            __m256 v1s = _mm256_shuffle_ps(v1, v1, 0xB1);
                            _mm256_storeu_ps(cf + 2 * k1 + 8, _mm256_fmaddsub_ps(v1, wr1, _mm256_mul_ps(v1s, wi1)));

                            __m256 nwr0 = _mm256_fnmadd_ps(wi0, vs8i, _mm256_mul_ps(wr0, vs8r));
                            __m256 nwi0 = _mm256_fmadd_ps(wi0, vs8r, _mm256_mul_ps(wr0, vs8i));
                            __m256 nwr1 = _mm256_fnmadd_ps(wi1, vs8i, _mm256_mul_ps(wr1, vs8r));
                            __m256 nwi1 = _mm256_fmadd_ps(wi1, vs8r, _mm256_mul_ps(wr1, vs8i));
                            wr0 = nwr0; wi0 = nwi0; wr1 = nwr1; wi1 = nwi1;
                        }
                        if (k1 < k1_end) {
                            double c_off = (rs > 0) ? (w1_j2_slope[rs] * (double)j2) : 0.0;
                            double ct = c_off - (double)j2 * invM * (double)k1; ct -= floor(ct);
                            double sr = cos(VN_TWO_PI * ct), si = sin(VN_TWO_PI * ct);
                            for (; k1 < k1_end; k1++) {
                                float tr = (float)sr, ti = (float)si;
                                float xr = cf[2 * k1], xi = cf[2 * k1 + 1];
                                cf[2 * k1] = xr * tr - xi * ti; cf[2 * k1 + 1] = xr * ti + xi * tr;
                                double nsr = sr * d1r - si * d1i; si = sr * d1i + si * d1r; sr = nsr;
                            }
                        }
                        double tr = cur_r * d64r - cur_i * d64i;
                        cur_i = cur_r * d64i + cur_i * d64r;
                        cur_r = tr;
                    }
#else
                    double slope = -(double)j2 * invM;
                    double c_off = (rs > 0) ? (w1_j2_slope[rs] * (double)j2) : 0.0;
                    double cr = cur_r, ci = cur_i;
                    for (int64_t k1 = 0; k1 < R; k1++) {
                        if ((k1 & 255) == 0 && k1 > 0) {
                            double ct = c_off + slope * (double)k1; ct -= floor(ct);
                            cr = cos(VN_TWO_PI * ct); ci = sin(VN_TWO_PI * ct);
                        }
                        float tr = (float)cr, ti = (float)ci;
                        float xr = cf[2 * k1], xi = cf[2 * k1 + 1];
                        cf[2 * k1] = xr * tr - xi * ti; cf[2 * k1 + 1] = xr * ti + xi * tr;
                        double ncr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = ncr;
                    }
#endif
                }
            }

#if VN_USE_AVX2
            const int do_nt_w = (use_nt_work && ((((uintptr_t)wf) & 31u) == 0) && ((C_pad & 3) == 0));
            if (do_nt_w) {
                any_nt = 1;
                for (int64_t k1_0 = 0; k1_0 < R; k1_0 += 4) {
                    for (int64_t r = 0; r < nb; r += 4) {
                        transpose_c4x4_nt_avx2(wrk_f + 2 * (r * R_pad + k1_0), R_pad, wf + 2 * (k1_0 * C_pad + j2_0 + r), C_pad);
                    }
                }
            } else {
                for (int64_t k1_0 = 0; k1_0 < R; k1_0 += 4) {
                    for (int64_t r = 0; r < nb; r += 4) {
                        transpose_c4x4_avx2(wrk_f + 2 * (r * R_pad + k1_0), R_pad, wf + 2 * (k1_0 * C_pad + j2_0 + r), C_pad);
                    }
                }
            }
#else
            (void)use_nt_work;
            for (int64_t k1_0 = 0; k1_0 < R; k1_0 += 4) {
                for (int64_t r = 0; r < nb; r += 4) {
                    transpose_c4x4_scalar(wrk_f + 2 * (r * R_pad + k1_0), R_pad, wf + 2 * (k1_0 * C_pad + j2_0 + r), C_pad);
                }
            }
#endif
        }
    }
#if VN_USE_AVX2
    if (any_nt) _mm_sfence();
#else
    (void)any_nt;
#endif
}

/* Fused split-(xr,xi) + zero-pad + optional exact quadratic chirp (fd) & linear subbin ramp (u_fft) +
 * multi-phase Pass 1 (P_step in 2..4). Eliminates the entire M-complex interleaved input buffer write/read! */
void vn_fft_4step_pass1_w1_multi_split(const vn_fft_4step *p, const float *xr, const float *xi, int64_t len,
                                       double u0, double dt, double fd, double u_fft,
                                       fftwf_complex *work_all, size_t work_ld,
                                       fftwf_complex *strip2_buf, int64_t P_step, int use_nt_work) {
    enum { BLK_MAX = 32 };
    const int64_t R = p->R, C = p->C, C_pad = p->C_pad, R_pad = p->R_pad;
    const int64_t blk = (R <= 1024) ? 32 : 16;
    const int64_t M = R * C;
    const double invM = 1.0 / (double)M;
    const int has_fd = (fd != 0.0);
    /* When has_fd, u_fft is folded into the exact (A(j2) + B(j1)) in-L1 demod pass on col_raw. */
    const int has_u = (!has_fd && u_fft != 0.0);
    fftwf_complex *col_raw = strip2_buf;
    fftwf_complex *col_wrk = strip2_buf + (size_t)(blk * R_pad);
    float *raw_f = (float *)col_raw;
    float *wrk_f = (float *)col_wrk;

    /* Precompute j1-only chirp table B(j1) = exp(2*pi*i*(-0.5*fd*(j1*C*dt)^2 - fd*u0*(j1*C*dt) - u_fft*j1/(P*R))). */
    _Alignas(32) float phi_j1[2 * 4096];
    const double Cdt = (double)C * dt;
    const double invPR = 1.0 / ((double)P_step * (double)R);
    const double invPM = 1.0 / ((double)P_step * (double)M);
    if (has_fd) {
        for (int64_t j1 = 0; j1 < R; j1++) {
            double t1 = (double)j1 * Cdt;
            double cyc = -0.5 * fd * t1 * t1 - fd * u0 * t1 - u_fft * (double)j1 * invPR;
            cyc -= floor(cyc);
            phi_j1[2 * j1 + 0] = (float)cos(VN_TWO_PI * cyc);
            phi_j1[2 * j1 + 1] = (float)sin(VN_TWO_PI * cyc);
        }
    }

    float w1_tab[4][2 * 4096];
    double w1_j2_slope[4] = {0.0, 0.0, 0.0, 0.0};
    double j2_step_r[4] = {1.0, 1.0, 1.0, 1.0};
    double j2_step_i[4] = {0.0, 0.0, 0.0, 0.0};
    for (int64_t rs = 0; rs < P_step; rs++) {
        if (rs == 0 && !has_u) continue;
        double shift = (double)rs + (has_u ? u_fft : 0.0);
        double r_slope = -shift / ((double)P_step * (double)R);
        double rd1 = r_slope - floor(r_slope);
        double rd1r = cos(VN_TWO_PI * rd1), rd1i = sin(VN_TWO_PI * rd1);
        double cr = 1.0, ci = 0.0;
        for (int64_t j1 = 0; j1 < R; j1++) {
            if ((j1 & 255) == 0) {
                double ct = r_slope * (double)j1; ct -= floor(ct);
                cr = cos(VN_TWO_PI * ct); ci = sin(VN_TWO_PI * ct);
            }
            w1_tab[rs][2 * j1 + 0] = (float)cr;
            w1_tab[rs][2 * j1 + 1] = (float)ci;
            double tr = cr * rd1r - ci * rd1i; ci = cr * rd1i + ci * rd1r; cr = tr;
        }
        w1_j2_slope[rs] = -shift / ((double)P_step * (double)M);
        double j2_c = w1_j2_slope[rs] - floor(w1_j2_slope[rs]);
        j2_step_r[rs] = cos(VN_TWO_PI * j2_c);
        j2_step_i[rs] = sin(VN_TWO_PI * j2_c);
    }

    double invM_cyc = -invM - floor(-invM);
    const double dm1r = cos(VN_TWO_PI * invM_cyc), dm1i = sin(VN_TWO_PI * invM_cyc);
    double d1r_blk[BLK_MAX], d1i_blk[BLK_MAX];
#if VN_USE_AVX2
    double d64r_blk[BLK_MAX], d64i_blk[BLK_MAX];
    float d4r_blk[BLK_MAX], d4i_blk[BLK_MAX], d8r_blk[BLK_MAX], d8i_blk[BLK_MAX];
    float lr_blk[BLK_MAX][8], li_blk[BLK_MAX][8];
    const __m256 vzero = _mm256_setzero_ps();
#endif
    double cj2_r[4][BLK_MAX], cj2_i[4][BLK_MAX];
    double d1r_col = 1.0, d1i_col = 0.0;
    double cj2_cur_r[4] = {1.0, 1.0, 1.0, 1.0};
    double cj2_cur_i[4] = {0.0, 0.0, 0.0, 0.0};
    _Alignas(32) fftwf_complex tmp_col[4096];
    float *tmp_f = (float *)tmp_col;

    int any_nt = 0;
    for (int64_t j2_0 = 0; j2_0 < C; j2_0 += blk) {
        int64_t nb = (j2_0 + blk <= C) ? blk : (C - j2_0);
        /* 1) Read split (xr, xi), interleave + zero-pad [len, M), and transpose 4x4 ONCE into L2-hot col_raw! */
        for (int64_t j1_0 = 0; j1_0 < R; j1_0 += 4) {
            int64_t base0 = j1_0 * C + j2_0;
            int64_t last_idx = (j1_0 + 3) * C + j2_0 + nb;
            if (last_idx <= len) {
                for (int64_t c = 0; c < nb; c += 4) {
                    int64_t off0 = base0 + c;
                    float *dst = raw_f + 2 * (c * R_pad + j1_0);
#if VN_USE_AVX2
                    __m128 r0 = _mm_loadu_ps(xr + off0 + 0 * C), i0 = _mm_loadu_ps(xi + off0 + 0 * C);
                    __m128 r1 = _mm_loadu_ps(xr + off0 + 1 * C), i1 = _mm_loadu_ps(xi + off0 + 1 * C);
                    __m128 r2 = _mm_loadu_ps(xr + off0 + 2 * C), i2 = _mm_loadu_ps(xi + off0 + 2 * C);
                    __m128 r3 = _mm_loadu_ps(xr + off0 + 3 * C), i3 = _mm_loadu_ps(xi + off0 + 3 * C);
                    __m128d lo0 = _mm_castps_pd(_mm_unpacklo_ps(r0, i0));
                    __m128d lo1 = _mm_castps_pd(_mm_unpacklo_ps(r1, i1));
                    __m128d lo2 = _mm_castps_pd(_mm_unpacklo_ps(r2, i2));
                    __m128d lo3 = _mm_castps_pd(_mm_unpacklo_ps(r3, i3));
                    __m128d hi0 = _mm_castps_pd(_mm_unpackhi_ps(r0, i0));
                    __m128d hi1 = _mm_castps_pd(_mm_unpackhi_ps(r1, i1));
                    __m128d hi2 = _mm_castps_pd(_mm_unpackhi_ps(r2, i2));
                    __m128d hi3 = _mm_castps_pd(_mm_unpackhi_ps(r3, i3));
                    _mm256_storeu_ps(dst + 2 * (0 * R_pad), _mm256_castpd_ps(_mm256_insertf128_pd(
                        _mm256_castpd128_pd256(_mm_unpacklo_pd(lo0, lo1)), _mm_unpacklo_pd(lo2, lo3), 1)));
                    _mm256_storeu_ps(dst + 2 * (1 * R_pad), _mm256_castpd_ps(_mm256_insertf128_pd(
                        _mm256_castpd128_pd256(_mm_unpackhi_pd(lo0, lo1)), _mm_unpackhi_pd(lo2, lo3), 1)));
                    _mm256_storeu_ps(dst + 2 * (2 * R_pad), _mm256_castpd_ps(_mm256_insertf128_pd(
                        _mm256_castpd128_pd256(_mm_unpacklo_pd(hi0, hi1)), _mm_unpacklo_pd(hi2, hi3), 1)));
                    _mm256_storeu_ps(dst + 2 * (3 * R_pad), _mm256_castpd_ps(_mm256_insertf128_pd(
                        _mm256_castpd128_pd256(_mm_unpackhi_pd(hi0, hi1)), _mm_unpackhi_pd(hi2, hi3), 1)));
#else
                    for (int64_t r = 0; r < 4; r++) {
                        for (int64_t k = 0; k < 4; k++) {
                            int64_t idx = off0 + r * C + k;
                            dst[2 * (k * R_pad + r) + 0] = xr[idx];
                            dst[2 * (k * R_pad + r) + 1] = xi[idx];
                        }
                    }
#endif
                }
            } else if (base0 >= len) {
                for (int64_t c = 0; c < nb; c++) {
                    float *dst = raw_f + 2 * (c * R_pad + j1_0);
#if VN_USE_AVX2
                    _mm256_storeu_ps(dst, vzero);
#else
                    memset(dst, 0, sizeof(float) * 8u);
#endif
                }
            } else {
                for (int64_t c = 0; c < nb; c++) {
                    float *dst = raw_f + 2 * (c * R_pad + j1_0);
                    for (int64_t r = 0; r < 4; r++) {
                        int64_t idx = (j1_0 + r) * C + j2_0 + c;
                        if (idx < len) {
                            dst[2 * r + 0] = xr[idx];
                            dst[2 * r + 1] = xi[idx];
                        } else {
                            dst[2 * r + 0] = 0.0f;
                            dst[2 * r + 1] = 0.0f;
                        }
                    }
                }
            }
        }

        /* 1b) If fd != 0, apply exact separable quadratic chirp + u_fft in-place on L1D-hot col_raw ONCE across all P phases! */
        if (has_fd) {
            for (int64_t b = 0; b < nb; b++) {
                int64_t j2 = j2_0 + b;
                float *dst_c = raw_f + 2 * (b * R_pad);
                double u2 = u0 + (double)j2 * dt;
                double c_a = -0.5 * fd * u2 * u2 - u_fft * (double)j2 * invPM;
                c_a -= floor(c_a);
                double cur_r = cos(VN_TWO_PI * c_a), cur_i = sin(VN_TWO_PI * c_a);
                double sl = -fd * Cdt * dt * (double)j2;
                double s1_c = sl - floor(sl);
                double s1r = cos(VN_TWO_PI * s1_c), s1i = sin(VN_TWO_PI * s1_c);
#if VN_USE_AVX2
                double s2r = s1r * s1r - s1i * s1i, s2i = 2.0 * s1r * s1i;
                double s4r = s2r * s2r - s2i * s2i, s4i = 2.0 * s2r * s2i;
                double s8r = s4r * s4r - s4i * s4i, s8i = 2.0 * s4r * s4i;
                double s16r = s8r * s8r - s8i * s8i, s16i = 2.0 * s8r * s8i;
                double s32r = s16r * s16r - s16i * s16i, s32i = 2.0 * s16r * s16i;
                double s64r = s32r * s32r - s32i * s32i, s64i = 2.0 * s32r * s32i;
                __m256 vs8r = _mm256_set1_ps((float)s8r), vs8i = _mm256_set1_ps((float)s8i);
                __m256 vo4r = _mm256_set1_ps((float)s4r), vo4i = _mm256_set1_ps((float)s4i);
                float dlr[8], dli[8];
                {
                    double cr = 1.0, ci = 0.0;
                    for (int l = 0; l < 4; l++) {
                        dlr[2 * l] = dlr[2 * l + 1] = (float)cr;
                        dli[2 * l] = dli[2 * l + 1] = (float)ci;
                        double tr = cr * s1r - ci * s1i; ci = cr * s1i + ci * s1r; cr = tr;
                    }
                }
                __m256 vdlr = _mm256_loadu_ps(dlr), vdli = _mm256_loadu_ps(dli);
                for (int64_t k0 = 0; k0 < R; k0 += 64) {
                    int64_t k1_end = (k0 + 64 < R) ? (k0 + 64) : R;
                    __m256 b0r = _mm256_set1_ps((float)cur_r), b0i = _mm256_set1_ps((float)cur_i);
                    __m256 wr0 = _mm256_fnmadd_ps(b0i, vdli, _mm256_mul_ps(b0r, vdlr));
                    __m256 wi0 = _mm256_fmadd_ps(b0i, vdlr, _mm256_mul_ps(b0r, vdli));
                    __m256 wr1 = _mm256_fnmadd_ps(wi0, vo4i, _mm256_mul_ps(wr0, vo4r));
                    __m256 wi1 = _mm256_fmadd_ps(wi0, vo4r, _mm256_mul_ps(wr0, vo4i));
                    int64_t j1 = k0;
                    for (; j1 + 8 <= k1_end; j1 += 8) {
                        __m256 v0 = _mm256_loadu_ps(dst_c + 2 * j1);
                        __m256 p0 = _mm256_load_ps(phi_j1 + 2 * j1);
                        __m256 t0 = _mm256_fmaddsub_ps(v0, _mm256_moveldup_ps(p0),
                                    _mm256_mul_ps(_mm256_shuffle_ps(v0, v0, 0xB1), _mm256_movehdup_ps(p0)));
                        _mm256_storeu_ps(dst_c + 2 * j1, _mm256_fmaddsub_ps(t0, wr0,
                                         _mm256_mul_ps(_mm256_shuffle_ps(t0, t0, 0xB1), wi0)));

                        __m256 v1 = _mm256_loadu_ps(dst_c + 2 * j1 + 8);
                        __m256 p1 = _mm256_load_ps(phi_j1 + 2 * j1 + 8);
                        __m256 t1 = _mm256_fmaddsub_ps(v1, _mm256_moveldup_ps(p1),
                                    _mm256_mul_ps(_mm256_shuffle_ps(v1, v1, 0xB1), _mm256_movehdup_ps(p1)));
                        _mm256_storeu_ps(dst_c + 2 * j1 + 8, _mm256_fmaddsub_ps(t1, wr1,
                                         _mm256_mul_ps(_mm256_shuffle_ps(t1, t1, 0xB1), wi1)));

                        __m256 nwr0 = _mm256_fnmadd_ps(wi0, vs8i, _mm256_mul_ps(wr0, vs8r));
                        __m256 nwi0 = _mm256_fmadd_ps(wi0, vs8r, _mm256_mul_ps(wr0, vs8i));
                        __m256 nwr1 = _mm256_fnmadd_ps(wi1, vs8i, _mm256_mul_ps(wr1, vs8r));
                        __m256 nwi1 = _mm256_fmadd_ps(wi1, vs8r, _mm256_mul_ps(wr1, vs8i));
                        wr0 = nwr0; wi0 = nwi0; wr1 = nwr1; wi1 = nwi1;
                    }
                    if (j1 < k1_end) {
                        double ct = c_a + sl * (double)j1; ct -= floor(ct);
                        double sr = cos(VN_TWO_PI * ct), si = sin(VN_TWO_PI * ct);
                        for (; j1 < k1_end; j1++) {
                            float pr = phi_j1[2 * j1], pi_v = phi_j1[2 * j1 + 1];
                            float xr0 = dst_c[2 * j1], xi0 = dst_c[2 * j1 + 1];
                            float tr0 = xr0 * pr - xi0 * pi_v, ti0 = xr0 * pi_v + xi0 * pr;
                            float er = (float)sr, ei = (float)si;
                            dst_c[2 * j1 + 0] = tr0 * er - ti0 * ei;
                            dst_c[2 * j1 + 1] = tr0 * ei + ti0 * er;
                            double nsr = sr * s1r - si * s1i; si = sr * s1i + si * s1r; sr = nsr;
                        }
                    }
                    double tr = cur_r * s64r - cur_i * s64i;
                    cur_i = cur_r * s64i + cur_i * s64r;
                    cur_r = tr;
                }
#else
                double sr = cur_r, si = cur_i;
                for (int64_t j1 = 0; j1 < R; j1++) {
                    if ((j1 & 255) == 0 && j1 > 0) {
                        double ct = c_a + sl * (double)j1; ct -= floor(ct);
                        sr = cos(VN_TWO_PI * ct); si = sin(VN_TWO_PI * ct);
                    }
                    float pr = phi_j1[2 * j1], pi_v = phi_j1[2 * j1 + 1];
                    float xr0 = dst_c[2 * j1], xi0 = dst_c[2 * j1 + 1];
                    float tr0 = xr0 * pr - xi0 * pi_v, ti0 = xr0 * pi_v + xi0 * pr;
                    float er = (float)sr, ei = (float)si;
                    dst_c[2 * j1 + 0] = tr0 * er - ti0 * ei;
                    dst_c[2 * j1 + 1] = tr0 * ei + ti0 * er;
                    double nsr = sr * s1r - si * s1i; si = sr * s1i + si * s1r; sr = nsr;
                }
#endif
            }
        }

        for (int64_t b = 0; b < nb; b++) {
            int64_t j2 = j2_0 + b;
            if ((j2 & 63) == 0) {
                double sc = -(double)j2 * invM; sc -= floor(sc);
                d1r_col = cos(VN_TWO_PI * sc);
                d1i_col = sin(VN_TWO_PI * sc);
                for (int64_t rs = 0; rs < P_step; rs++) {
                    if (rs == 0 && !has_u) continue;
                    double wc = w1_j2_slope[rs] * (double)j2; wc -= floor(wc);
                    cj2_cur_r[rs] = cos(VN_TWO_PI * wc);
                    cj2_cur_i[rs] = sin(VN_TWO_PI * wc);
                }
            }
            d1r_blk[b] = d1r_col;
            d1i_blk[b] = d1i_col;
#if VN_USE_AVX2
            if (j2 != 0) {
                double d1r = d1r_col, d1i = d1i_col;
                double d2r = d1r * d1r - d1i * d1i, d2i = 2.0 * d1r * d1i;
                double d4r = d2r * d2r - d2i * d2i, d4i = 2.0 * d2r * d2i;
                double d8r = d4r * d4r - d4i * d4i, d8i = 2.0 * d4r * d4i;
                double d16r = d8r * d8r - d8i * d8i, d16i = 2.0 * d8r * d8i;
                double d32r = d16r * d16r - d16i * d16i, d32i = 2.0 * d16r * d16i;
                d64r_blk[b] = d32r * d32r - d32i * d32i;
                d64i_blk[b] = 2.0 * d32r * d32i;
                d4r_blk[b] = (float)d4r; d4i_blk[b] = (float)d4i;
                d8r_blk[b] = (float)d8r; d8i_blk[b] = (float)d8i;
                double cr = 1.0, ci = 0.0;
                for (int l = 0; l < 4; l++) {
                    lr_blk[b][2 * l] = lr_blk[b][2 * l + 1] = (float)cr;
                    li_blk[b][2 * l] = li_blk[b][2 * l + 1] = (float)ci;
                    double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
                }
            }
#endif
            for (int64_t rs = 0; rs < P_step; rs++) {
                if (rs == 0 && !has_u) {
                    cj2_r[0][b] = 1.0; cj2_i[0][b] = 0.0;
                    continue;
                }
                cj2_r[rs][b] = cj2_cur_r[rs];
                cj2_i[rs][b] = cj2_cur_i[rs];
                double nr = cj2_cur_r[rs] * j2_step_r[rs] - cj2_cur_i[rs] * j2_step_i[rs];
                cj2_cur_i[rs] = cj2_cur_r[rs] * j2_step_i[rs] + cj2_cur_i[rs] * j2_step_r[rs];
                cj2_cur_r[rs] = nr;
            }
            double nr = d1r_col * dm1r - d1i_col * dm1i;
            d1i_col = d1r_col * dm1i + d1i_col * dm1r;
            d1r_col = nr;
        }

        for (int64_t rs = 0; rs < P_step; rs++) {
            float *wf = (float *)(work_all + (size_t)rs * work_ld);
            const int need_w1 = (rs > 0 || has_u);
            const float *wtab = need_w1 ? w1_tab[rs] : NULL;
            for (int64_t b = 0; b < nb; b++) {
                int64_t j2 = j2_0 + b;
                const float *src_c = raw_f + 2 * (b * R_pad);
                fftwf_complex *col = col_wrk + b * R_pad;
                float *cf = (float *)col;

                if (!need_w1) {
                    if (p->plan_R_oop) {
                        fftwf_execute_dft(p->plan_R, col_raw + b * R_pad, col);
                    } else {
                        memcpy(cf, src_c, sizeof(float) * 2u * (size_t)R);
                        fftwf_execute_dft(p->plan_R, col, col);
                    }
                } else {
                    float *w_dst = p->plan_R_oop ? tmp_f : cf;
                    int64_t j1 = 0;
#if VN_USE_AVX2
                    for (; j1 + 8 <= R; j1 += 8) {
                        __m256 v0 = _mm256_loadu_ps(src_c + 2 * j1);
                        __m256 v0s = _mm256_shuffle_ps(v0, v0, 0xB1);
                        __m256 w0 = _mm256_loadu_ps(wtab + 2 * j1);
                        _mm256_storeu_ps(w_dst + 2 * j1, _mm256_fmaddsub_ps(v0, _mm256_moveldup_ps(w0),
                                         _mm256_mul_ps(v0s, _mm256_movehdup_ps(w0))));

                        __m256 v1 = _mm256_loadu_ps(src_c + 2 * j1 + 8);
                        __m256 v1s = _mm256_shuffle_ps(v1, v1, 0xB1);
                        __m256 w1 = _mm256_loadu_ps(wtab + 2 * j1 + 8);
                        _mm256_storeu_ps(w_dst + 2 * j1 + 8, _mm256_fmaddsub_ps(v1, _mm256_moveldup_ps(w1),
                                         _mm256_mul_ps(v1s, _mm256_movehdup_ps(w1))));
                    }
#endif
                    for (; j1 < R; j1++) {
                        float wr = wtab[2 * j1], wi = wtab[2 * j1 + 1];
                        float xr0 = src_c[2 * j1], xi0 = src_c[2 * j1 + 1];
                        w_dst[2 * j1 + 0] = xr0 * wr - xi0 * wi;
                        w_dst[2 * j1 + 1] = xr0 * wi + xi0 * wr;
                    }
                    fftwf_execute_dft(p->plan_R, p->plan_R_oop ? tmp_col : col, col);
                }

                if (j2 != 0) {
                    const double d1r = d1r_blk[b], d1i = d1i_blk[b];
                    double cur_r = cj2_r[rs][b], cur_i = cj2_i[rs][b];
#if VN_USE_AVX2
                    const double d64r = d64r_blk[b], d64i = d64i_blk[b];
                    __m256 vs8r = _mm256_set1_ps(d8r_blk[b]), vs8i = _mm256_set1_ps(d8i_blk[b]);
                    __m256 vo4r = _mm256_set1_ps(d4r_blk[b]), vo4i = _mm256_set1_ps(d4i_blk[b]);
                    __m256 vlr = _mm256_loadu_ps(lr_blk[b]), vli = _mm256_loadu_ps(li_blk[b]);
                    for (int64_t k0 = 0; k0 < R; k0 += 64) {
                        int64_t k1_end = (k0 + 64 < R) ? (k0 + 64) : R;
                        __m256 b0r = _mm256_set1_ps((float)cur_r), b0i = _mm256_set1_ps((float)cur_i);
                        __m256 wr0 = _mm256_fnmadd_ps(b0i, vli, _mm256_mul_ps(b0r, vlr));
                        __m256 wi0 = _mm256_fmadd_ps(b0i, vlr, _mm256_mul_ps(b0r, vli));
                        __m256 wr1 = _mm256_fnmadd_ps(wi0, vo4i, _mm256_mul_ps(wr0, vo4r));
                        __m256 wi1 = _mm256_fmadd_ps(wi0, vo4r, _mm256_mul_ps(wr0, vo4i));
                        int64_t k1 = k0;
                        for (; k1 + 8 <= k1_end; k1 += 8) {
                            __m256 v0 = _mm256_loadu_ps(cf + 2 * k1);
                            __m256 v0s = _mm256_shuffle_ps(v0, v0, 0xB1);
                            _mm256_storeu_ps(cf + 2 * k1, _mm256_fmaddsub_ps(v0, wr0, _mm256_mul_ps(v0s, wi0)));

                            __m256 v1 = _mm256_loadu_ps(cf + 2 * k1 + 8);
                            __m256 v1s = _mm256_shuffle_ps(v1, v1, 0xB1);
                            _mm256_storeu_ps(cf + 2 * k1 + 8, _mm256_fmaddsub_ps(v1, wr1, _mm256_mul_ps(v1s, wi1)));

                            __m256 nwr0 = _mm256_fnmadd_ps(wi0, vs8i, _mm256_mul_ps(wr0, vs8r));
                            __m256 nwi0 = _mm256_fmadd_ps(wi0, vs8r, _mm256_mul_ps(wr0, vs8i));
                            __m256 nwr1 = _mm256_fnmadd_ps(wi1, vs8i, _mm256_mul_ps(wr1, vs8r));
                            __m256 nwi1 = _mm256_fmadd_ps(wi1, vs8r, _mm256_mul_ps(wr1, vs8i));
                            wr0 = nwr0; wi0 = nwi0; wr1 = nwr1; wi1 = nwi1;
                        }
                        if (k1 < k1_end) {
                            double c_off = need_w1 ? (w1_j2_slope[rs] * (double)j2) : 0.0;
                            double ct = c_off - (double)j2 * invM * (double)k1; ct -= floor(ct);
                            double sr = cos(VN_TWO_PI * ct), si = sin(VN_TWO_PI * ct);
                            for (; k1 < k1_end; k1++) {
                                float tr = (float)sr, ti = (float)si;
                                float xr0 = cf[2 * k1], xi0 = cf[2 * k1 + 1];
                                cf[2 * k1] = xr0 * tr - xi0 * ti; cf[2 * k1 + 1] = xr0 * ti + xi0 * tr;
                                double nsr = sr * d1r - si * d1i; si = sr * d1i + si * d1r; sr = nsr;
                            }
                        }
                        double tr = cur_r * d64r - cur_i * d64i;
                        cur_i = cur_r * d64i + cur_i * d64r;
                        cur_r = tr;
                    }
#else
                    double slope = -(double)j2 * invM;
                    double c_off = need_w1 ? (w1_j2_slope[rs] * (double)j2) : 0.0;
                    double cr = cur_r, ci = cur_i;
                    for (int64_t k1 = 0; k1 < R; k1++) {
                        if ((k1 & 255) == 0 && k1 > 0) {
                            double ct = c_off + slope * (double)k1; ct -= floor(ct);
                            cr = cos(VN_TWO_PI * ct); ci = sin(VN_TWO_PI * ct);
                        }
                        float tr = (float)cr, ti = (float)ci;
                        float xr0 = cf[2 * k1], xi0 = cf[2 * k1 + 1];
                        cf[2 * k1] = xr0 * tr - xi0 * ti; cf[2 * k1 + 1] = xr0 * ti + xi0 * tr;
                        double ncr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = ncr;
                    }
#endif
                }
            }

#if VN_USE_AVX2
            const int do_nt_w = (use_nt_work && ((((uintptr_t)wf) & 31u) == 0) && ((C_pad & 3) == 0));
            if (do_nt_w) {
                any_nt = 1;
                for (int64_t k1_0 = 0; k1_0 < R; k1_0 += 4) {
                    for (int64_t r = 0; r < nb; r += 4) {
                        transpose_c4x4_nt_avx2(wrk_f + 2 * (r * R_pad + k1_0), R_pad, wf + 2 * (k1_0 * C_pad + j2_0 + r), C_pad);
                    }
                }
            } else {
                for (int64_t k1_0 = 0; k1_0 < R; k1_0 += 4) {
                    for (int64_t r = 0; r < nb; r += 4) {
                        transpose_c4x4_avx2(wrk_f + 2 * (r * R_pad + k1_0), R_pad, wf + 2 * (k1_0 * C_pad + j2_0 + r), C_pad);
                    }
                }
            }
#else
            (void)use_nt_work;
            for (int64_t k1_0 = 0; k1_0 < R; k1_0 += 4) {
                for (int64_t r = 0; r < nb; r += 4) {
                    transpose_c4x4_scalar(wrk_f + 2 * (r * R_pad + k1_0), R_pad, wf + 2 * (k1_0 * C_pad + j2_0 + r), C_pad);
                }
            }
#endif
        }
    }
#if VN_USE_AVX2
    if (any_nt) _mm_sfence();
#else
    (void)any_nt;
#endif
}

void vn_fft_4step_exec_oop_w1(const vn_fft_4step *p, const fftwf_complex *in, fftwf_complex *out,
                              vn_fft_4step_ws *ws, int64_t r_step, int64_t P_step,
                              int64_t q_lo, int64_t q_count, int use_nt) {
    enum { BLK = 16 };
    const int64_t R = p->R, C = p->C, C_pad = p->C_pad;
    const int64_t M = R * C;
    float *out_f = (float *)out;
    float *sf = (float *)ws->strip;

    vn_fft_4step_pass1_w1(p, in, ws->work, ws->strip, r_step, P_step, (M >= 4194304));

    /* Active k2 range(s) from [q_lo, q_lo + q_count) mod M to skip dead Pass-3 transpose writes. */
    const int all_k2 = (q_count <= 0 || q_count >= M);
    int64_t act_s = 0, act_e1 = M, act_e2 = 0;
    if (!all_k2) {
        act_s = q_lo % M;
        if (act_s < 0) act_s += M;
        int64_t e = act_s + q_count;
        if (e <= M) { act_e1 = e; act_e2 = 0; }
        else        { act_e1 = M; act_e2 = e - M; }
    }

#if VN_USE_AVX2
    const int do_nt = (use_nt && ((((uintptr_t)out_f) & 31u) == 0) && ((R & 3) == 0));
#else
    (void)use_nt;
#endif

    /* Pass 2+3 FUSED: OOP C-pt row FFT from ws->work -> L2-resident ws->strip -> 4-row-major transpose to out */
    for (int64_t k1_0 = 0; k1_0 < R; k1_0 += BLK) {
        int64_t nr = (k1_0 + BLK <= R) ? BLK : (R - k1_0);
        for (int64_t b = 0; b < nr; b++) {
            fftwf_execute_dft(p->plan_C, ws->work + (k1_0 + b) * C_pad, ws->strip + b * C_pad);
        }
        for (int64_t k2_0 = 0; k2_0 < C; k2_0 += 4) {
            if (!all_k2) {
                int64_t blo = k2_0 * R;
                int64_t bhi = (k2_0 + 4) * R;
                if (!((bhi > act_s && blo < act_e1) || (blo < act_e2))) continue;
            }
#if VN_USE_AVX2
            if (do_nt) {
                for (int64_t r = 0; r < nr; r += 4) {
                    transpose_c4x4_nt_avx2(sf + 2 * (r * C_pad + k2_0), C_pad, out_f + 2 * (k2_0 * R + k1_0 + r), R);
                }
            } else {
                for (int64_t r = 0; r < nr; r += 4) {
                    transpose_c4x4_avx2(sf + 2 * (r * C_pad + k2_0), C_pad, out_f + 2 * (k2_0 * R + k1_0 + r), R);
                }
            }
#else
            for (int64_t r = 0; r < nr; r += 4) {
                transpose_c4x4_scalar(sf + 2 * (r * C_pad + k2_0), C_pad, out_f + 2 * (k2_0 * R + k1_0 + r), R);
            }
#endif
        }
    }
#if VN_USE_AVX2
    if (do_nt) _mm_sfence();
#endif
}

void vn_fft_4step_exec_oop(const vn_fft_4step *p, const fftwf_complex *in, fftwf_complex *out, vn_fft_4step_ws *ws) {
    int64_t M = p->R * p->C;
    vn_fft_4step_exec_oop_w1(p, in, out, ws, 0, 1, 0, M, (M >= 1048576));
}

void vn_fft_4step_exec(const vn_fft_4step *p, fftwf_complex *buf, vn_fft_4step_ws *ws) {
    vn_fft_4step_exec_oop(p, buf, buf, ws);
}

/* ==================== Zero-transpose Radix-4 DIT FFT (65536 <= M < 196608) ==================== */

vn_status vn_fft_r4_init_min(int64_t M, int dir, int64_t min_M, vn_fft_r4 *out) {
    memset(out, 0, sizeof *out);
    if (dir != FFTW_FORWARD || M < min_M || M >= 196608 || (M & 255) != 0) return VN_OK;
    int64_t Q = M / 4;
    if (vn_fft_class(Q) < 0) return VN_OK;
    fftwf_plan plan_Q = NULL;
    vn_status st = vn_fft_plan_get_preserve(Q, FFTW_FORWARD, &plan_Q);
    if (st != VN_OK) return st;
    out->enabled = 1;
    out->M = M;
    out->Q = Q;
    out->Q_ld = Q + 40; /* +320B = 5 cache lines: eliminates L1/L2 power-of-2 set aliasing */
    out->plan_Q = plan_Q;
    return VN_OK;
}

vn_status vn_fft_r4_init(int64_t M, int dir, vn_fft_r4 *out) {
    return vn_fft_r4_init_min(M, dir, 65536, out);
}

void vn_fft_r4_split(const float *in, int64_t len, int64_t Q, int64_t Q_ld, float *sub) {
    float *s0 = sub + 2 * (0 * Q_ld);
    float *s1 = sub + 2 * (1 * Q_ld);
    float *s2 = sub + 2 * (2 * Q_ld);
    float *s3 = sub + 2 * (3 * Q_ld);
    int64_t n4 = len / 4;
    if (n4 > Q) n4 = Q;
    int64_t k = 0;
#if VN_USE_AVX2
    for (; k + 4 <= n4; k += 4) {
        /* 16 complex floats -> 4 vectors of 4 complex floats (each complex float is 64 bits = 1 double lane). */
        __m256d a0 = _mm256_castps_pd(_mm256_loadu_ps(in + 8 * k + 0));  /* [c0,  c1,  c2,  c3]  */
        __m256d a1 = _mm256_castps_pd(_mm256_loadu_ps(in + 8 * k + 8));  /* [c4,  c5,  c6,  c7]  */
        __m256d a2 = _mm256_castps_pd(_mm256_loadu_ps(in + 8 * k + 16)); /* [c8,  c9,  c10, c11] */
        __m256d a3 = _mm256_castps_pd(_mm256_loadu_ps(in + 8 * k + 24)); /* [c12, c13, c14, c15] */
        __m256d t0 = _mm256_unpacklo_pd(a0, a1); /* [c0, c4 | c2, c6] */
        __m256d t1 = _mm256_unpackhi_pd(a0, a1); /* [c1, c5 | c3, c7] */
        __m256d t2 = _mm256_unpacklo_pd(a2, a3); /* [c8, c12 | c10, c14] */
        __m256d t3 = _mm256_unpackhi_pd(a2, a3); /* [c9, c13 | c11, c15] */
        _mm256_storeu_ps(s0 + 2 * k, _mm256_castpd_ps(_mm256_permute2f128_pd(t0, t2, 0x20)));
        _mm256_storeu_ps(s1 + 2 * k, _mm256_castpd_ps(_mm256_permute2f128_pd(t1, t3, 0x20)));
        _mm256_storeu_ps(s2 + 2 * k, _mm256_castpd_ps(_mm256_permute2f128_pd(t0, t2, 0x31)));
        _mm256_storeu_ps(s3 + 2 * k, _mm256_castpd_ps(_mm256_permute2f128_pd(t1, t3, 0x31)));
    }
#endif
    for (; k < n4; k++) {
        s0[2 * k + 0] = in[8 * k + 0]; s0[2 * k + 1] = in[8 * k + 1];
        s1[2 * k + 0] = in[8 * k + 2]; s1[2 * k + 1] = in[8 * k + 3];
        s2[2 * k + 0] = in[8 * k + 4]; s2[2 * k + 1] = in[8 * k + 5];
        s3[2 * k + 0] = in[8 * k + 6]; s3[2 * k + 1] = in[8 * k + 7];
    }
    int64_t rem = len - 4 * n4;
    int64_t p_len[4] = { n4, n4, n4, n4 };
    if (n4 < Q) {
        for (int p = 0; p < rem && p < 4; p++) {
            float *sp = sub + 2 * ((int64_t)p * Q_ld + n4);
            sp[0] = in[8 * n4 + 2 * p + 0];
            sp[1] = in[8 * n4 + 2 * p + 1];
            p_len[p] = n4 + 1;
        }
    }
    for (int p = 0; p < 4; p++) {
        if (p_len[p] < Q) {
            memset(sub + 2 * ((int64_t)p * Q_ld + p_len[p]), 0, sizeof(float) * 2u * (size_t)(Q - p_len[p]));
        }
    }
}

static void r4_step_w1_one_phase(float *sp, int64_t plen, int phase, int64_t Nf) {
    const double slope = -4.0 / (double)Nf;
    const double p_off = -(double)phase / (double)Nf;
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
    for (int64_t k0 = 0; k0 < plen; k0 += W1_BLK) {
        int64_t k1 = (k0 + W1_BLK < plen) ? (k0 + W1_BLK) : plen;
        if ((k0 & 4095) == 0) {
            double c0 = p_off + slope * (double)k0; c0 -= floor(c0);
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

        int64_t k = k0;
        for (; k + 8 <= k1; k += 8) {
            __m256 v0 = _mm256_loadu_ps(sp + 2 * k);
            __m256 v0s = _mm256_shuffle_ps(v0, v0, 0xB1);
            _mm256_storeu_ps(sp + 2 * k, _mm256_fmaddsub_ps(v0, wr0, _mm256_mul_ps(v0s, wi0)));

            __m256 v1 = _mm256_loadu_ps(sp + 2 * k + 8);
            __m256 v1s = _mm256_shuffle_ps(v1, v1, 0xB1);
            _mm256_storeu_ps(sp + 2 * k + 8, _mm256_fmaddsub_ps(v1, wr1, _mm256_mul_ps(v1s, wi1)));

            __m256 nwr0 = _mm256_fnmadd_ps(wi0, vs8i, _mm256_mul_ps(wr0, vs8r));
            __m256 nwi0 = _mm256_fmadd_ps(wi0, vs8r, _mm256_mul_ps(wr0, vs8i));
            __m256 nwr1 = _mm256_fnmadd_ps(wi1, vs8i, _mm256_mul_ps(wr1, vs8r));
            __m256 nwi1 = _mm256_fmadd_ps(wi1, vs8r, _mm256_mul_ps(wr1, vs8i));
            wr0 = nwr0; wi0 = nwi0; wr1 = nwr1; wi1 = nwi1;
        }
        if (k < k1) {
            double ct = p_off + slope * (double)k; ct -= floor(ct);
            double cr = cos(VN_TWO_PI * ct), ci = sin(VN_TWO_PI * ct);
            for (; k < k1; k++) {
                float wr = (float)cr, wi = (float)ci;
                float xr = sp[2 * k + 0], xi = sp[2 * k + 1];
                sp[2 * k + 0] = xr * wr - xi * wi;
                sp[2 * k + 1] = xr * wi + xi * wr;
                double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
            }
        }
    }
#else
    double cr = 1.0, ci = 0.0;
    for (int64_t k = 0; k < plen; k++) {
        if ((k & 1023) == 0) {
            double ct = p_off + slope * (double)k; ct -= floor(ct);
            cr = cos(VN_TWO_PI * ct); ci = sin(VN_TWO_PI * ct);
        }
        float wr = (float)cr, wi = (float)ci;
        float xr = sp[2 * k + 0], xi = sp[2 * k + 1];
        sp[2 * k + 0] = xr * wr - xi * wi;
        sp[2 * k + 1] = xr * wi + xi * wr;
        double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
    }
#endif
}

void vn_fft_r4_step_w1(float *sub, int64_t len, int64_t Q, int64_t Q_ld, int64_t Nf) {
    for (int p = 0; p < 4; p++) {
        int64_t plen = (len > p) ? ((len - 1 - p) / 4 + 1) : 0;
        if (plen > Q) plen = Q;
        r4_step_w1_one_phase(sub + 2 * ((int64_t)p * Q_ld), plen, p, Nf);
    }
}

static void r4_combine_only_shift(const vn_fft_r4 *p, const fftwf_complex *sub_out, fftwf_complex *out,
                                  int64_t r_step, int64_t P_step) {
    const int64_t Q = p->Q, Q_ld = p->Q_ld;

    const float *X0 = (const float *)(sub_out + 0 * Q_ld);
    const float *X1 = (const float *)(sub_out + 1 * Q_ld);
    const float *X2 = (const float *)(sub_out + 2 * Q_ld);
    const float *X3 = (const float *)(sub_out + 3 * Q_ld);
    float *o0 = (float *)out;
    float *o1 = o0 + 2 * Q;
    float *o2 = o0 + 4 * Q;
    float *o3 = o0 + 6 * Q;

    const double d1 = -VN_TWO_PI / (double)(4 * Q);
    const double q_off = (r_step > 0 && P_step > 1) ? ((double)r_step / (double)P_step) : 0.0;
#if VN_USE_AVX2
    const double d4 = 4.0 * d1;
    const __m256 vs4r = _mm256_set1_ps((float)cos(d4)), vs4i = _mm256_set1_ps((float)sin(d4));
    const __m256 vsign_m = _mm256_setr_ps(1.0f, -1.0f, 1.0f, -1.0f, 1.0f, -1.0f, 1.0f, -1.0f);
    const double dblk = 64.0 * d1;
    const double dbr = cos(dblk), dbi = sin(dblk);

    float lr[8], li[8];
    for (int l = 0; l < 4; l++) {
        lr[2 * l] = lr[2 * l + 1] = (float)cos(d1 * (double)l);
        li[2 * l] = li[2 * l + 1] = (float)sin(d1 * (double)l);
    }
    const __m256 vlr = _mm256_loadu_ps(lr), vli = _mm256_loadu_ps(li);

    double br = 1.0, bi = 0.0;
    for (int64_t q0 = 0; q0 < Q; q0 += 64) {
        if ((q0 & 4095) == 0) { br = cos(d1 * ((double)q0 + q_off)); bi = sin(d1 * ((double)q0 + q_off)); }
        __m256 vb0r = _mm256_set1_ps((float)br), vb0i = _mm256_set1_ps((float)bi);
        {
            double tr = br * dbr - bi * dbi; bi = br * dbi + bi * dbr; br = tr;
        }
        __m256 w1r = _mm256_fnmadd_ps(vb0i, vli, _mm256_mul_ps(vb0r, vlr));
        __m256 w1i = _mm256_fmadd_ps(vb0i, vlr, _mm256_mul_ps(vb0r, vli));

        for (int64_t q = q0; q < q0 + 64; q += 4) {
            __m256 w2r = _mm256_fnmadd_ps(w1i, w1i, _mm256_mul_ps(w1r, w1r));
            __m256 w2i = _mm256_mul_ps(_mm256_add_ps(w1r, w1r), w1i);
            __m256 w3r = _mm256_fnmadd_ps(w1i, w2i, _mm256_mul_ps(w1r, w2r));
            __m256 w3i = _mm256_fmadd_ps(w1i, w2r, _mm256_mul_ps(w1r, w2i));

            __m256 a0 = _mm256_loadu_ps(X0 + 2 * q);
            __m256 a1 = _mm256_loadu_ps(X1 + 2 * q);
            __m256 a2 = _mm256_loadu_ps(X2 + 2 * q);
            __m256 a3 = _mm256_loadu_ps(X3 + 2 * q);

            __m256 t1 = _mm256_fmaddsub_ps(a1, w1r, _mm256_mul_ps(_mm256_shuffle_ps(a1, a1, 0xB1), w1i));
            __m256 t2 = _mm256_fmaddsub_ps(a2, w2r, _mm256_mul_ps(_mm256_shuffle_ps(a2, a2, 0xB1), w2i));
            __m256 t3 = _mm256_fmaddsub_ps(a3, w3r, _mm256_mul_ps(_mm256_shuffle_ps(a3, a3, 0xB1), w3i));

            __m256 s02 = _mm256_add_ps(a0, t2);
            __m256 d02 = _mm256_sub_ps(a0, t2);
            __m256 s13 = _mm256_add_ps(t1, t3);
            __m256 d13 = _mm256_sub_ps(t1, t3);
            /* Forward DFT W_4^1 = -i -> -i * (re, im) = (im, -re) */
            __m256 md13 = _mm256_mul_ps(_mm256_shuffle_ps(d13, d13, 0xB1), vsign_m);

            _mm256_storeu_ps(o0 + 2 * q, _mm256_add_ps(s02, s13));
            _mm256_storeu_ps(o2 + 2 * q, _mm256_sub_ps(s02, s13));
            _mm256_storeu_ps(o1 + 2 * q, _mm256_add_ps(d02, md13));
            _mm256_storeu_ps(o3 + 2 * q, _mm256_sub_ps(d02, md13));

            __m256 nw1r = _mm256_fnmadd_ps(w1i, vs4i, _mm256_mul_ps(w1r, vs4r));
            __m256 nw1i = _mm256_fmadd_ps(w1i, vs4r, _mm256_mul_ps(w1r, vs4i));
            w1r = nw1r; w1i = nw1i;
        }
    }
#else
    const double s1r = cos(d1), s1i = sin(d1);
    double w1r = 1.0, w1i = 0.0;
    for (int64_t q = 0; q < Q; q++) {
        if ((q & 1023) == 0) { w1r = cos(d1 * ((double)q + q_off)); w1i = sin(d1 * ((double)q + q_off)); }
        double w2r = w1r * w1r - w1i * w1i, w2i = 2.0 * w1r * w1i;
        double w3r = w1r * w2r - w1i * w2i, w3i = w1r * w2i + w1i * w2r;
        float a0r = X0[2 * q], a0i = X0[2 * q + 1];
        float a1r = X1[2 * q], a1i = X1[2 * q + 1];
        float a2r = X2[2 * q], a2i = X2[2 * q + 1];
        float a3r = X3[2 * q], a3i = X3[2 * q + 1];
        float t1r = a1r * (float)w1r - a1i * (float)w1i, t1i = a1r * (float)w1i + a1i * (float)w1r;
        float t2r = a2r * (float)w2r - a2i * (float)w2i, t2i = a2r * (float)w2i + a2i * (float)w2r;
        float t3r = a3r * (float)w3r - a3i * (float)w3i, t3i = a3r * (float)w3i + a3i * (float)w3r;
        float s02r = a0r + t2r, s02i = a0i + t2i;
        float d02r = a0r - t2r, d02i = a0i - t2i;
        float s13r = t1r + t3r, s13i = t1i + t3i;
        float d13r = t1r - t3r, d13i = t1i - t3i;
        o0[2 * q] = s02r + s13r; o0[2 * q + 1] = s02i + s13i;
        o2[2 * q] = s02r - s13r; o2[2 * q + 1] = s02i - s13i;
        o1[2 * q] = d02r + d13i; o1[2 * q + 1] = d02i - d13r;
        o3[2 * q] = d02r - d13i; o3[2 * q + 1] = d02i + d13r;
        double tr = w1r * s1r - w1i * s1i; w1i = w1r * s1i + w1i * s1r; w1r = tr;
    }
#endif
}

void vn_fft_r4_exec_sub_only(const vn_fft_r4 *p, const fftwf_complex *sub_in, fftwf_complex *sub_out) {
    const int64_t Q_ld = p->Q_ld;
    for (int phase = 0; phase < 4; phase++) {
        fftwf_execute_dft(p->plan_Q, (fftwf_complex *)(sub_in + (int64_t)phase * Q_ld),
                          sub_out + (int64_t)phase * Q_ld);
    }
}

void vn_fft_r4_step_exec_sub_only(const vn_fft_r4 *p, fftwf_complex *sub_in, fftwf_complex *sub_out,
                                  int64_t len, int64_t Nf) {
    const int64_t Q = p->Q, Q_ld = p->Q_ld;
    /* Fused per-phase W1 step + L2-hot Q-pt FFT: sub_in[phase] stays 100% L2-resident across step -> FFT! */
    for (int phase = 0; phase < 4; phase++) {
        int64_t plen = (len > phase) ? ((len - 1 - phase) / 4 + 1) : 0;
        if (plen > Q) plen = Q;
        fftwf_complex *sp = sub_in + (int64_t)phase * Q_ld;
        r4_step_w1_one_phase((float *)sp, plen, phase, Nf);
        fftwf_execute_dft(p->plan_Q, sp, sub_out + (int64_t)phase * Q_ld);
    }
}

/* Phase-outer P=2 Radix-4 sub-FFT: keeps sub_in[phase] hot in L2 across r=0 FFT -> W1 step -> r=1 FFT! */
void vn_fft_r4_exec_p2_sub_only(const vn_fft_r4 *p, fftwf_complex *sub_in,
                                fftwf_complex *sub_out0, fftwf_complex *sub_out1,
                                int64_t len, int64_t Nf) {
    const int64_t Q = p->Q, Q_ld = p->Q_ld;
    for (int phase = 0; phase < 4; phase++) {
        int64_t plen = (len > phase) ? ((len - 1 - phase) / 4 + 1) : 0;
        if (plen > Q) plen = Q;
        fftwf_complex *sp = sub_in + (int64_t)phase * Q_ld;
        fftwf_execute_dft(p->plan_Q, sp, sub_out0 + (int64_t)phase * Q_ld);
        r4_step_w1_one_phase((float *)sp, plen, phase, Nf);
        fftwf_execute_dft(p->plan_Q, sp, sub_out1 + (int64_t)phase * Q_ld);
    }
}

void vn_fft_r4_step_lut_exec_sub_only(const vn_fft_r4 *p, fftwf_complex *sub_in, fftwf_complex *sub_out,
                                      const float *w1_q_lut, int64_t len) {
    const int64_t Q = p->Q, Q_ld = p->Q_ld;
    /* Shared Q-entry W1 LUT (exp(-2*pi*i * 4*q / Nf)): constant phase factor exp(-2*pi*i*r*p/Nf)
     * is folded for free into the radix-4 combine twiddle! */
    for (int phase = 0; phase < 4; phase++) {
        int64_t plen = (len > phase) ? ((len - 1 - phase) / 4 + 1) : 0;
        if (plen > Q) plen = Q;
        fftwf_complex *sp = sub_in + (int64_t)phase * Q_ld;
        float *sf = (float *)sp;
        int64_t q = 0;
#if VN_USE_AVX2
        for (; q + 8 <= plen; q += 8) {
            __m256 v0 = _mm256_loadu_ps(sf + 2 * q);
            __m256 v0s = _mm256_shuffle_ps(v0, v0, 0xB1);
            __m256 w0 = _mm256_loadu_ps(w1_q_lut + 2 * q);
            _mm256_storeu_ps(sf + 2 * q, _mm256_fmaddsub_ps(v0, _mm256_moveldup_ps(w0),
                             _mm256_mul_ps(v0s, _mm256_movehdup_ps(w0))));
            __m256 v1 = _mm256_loadu_ps(sf + 2 * q + 8);
            __m256 v1s = _mm256_shuffle_ps(v1, v1, 0xB1);
            __m256 w1 = _mm256_loadu_ps(w1_q_lut + 2 * q + 8);
            _mm256_storeu_ps(sf + 2 * q + 8, _mm256_fmaddsub_ps(v1, _mm256_moveldup_ps(w1),
                             _mm256_mul_ps(v1s, _mm256_movehdup_ps(w1))));
        }
#endif
        for (; q < plen; q++) {
            float wr = w1_q_lut[2 * q], wi = w1_q_lut[2 * q + 1];
            float xr = sf[2 * q], xi = sf[2 * q + 1];
            sf[2 * q + 0] = xr * wr - xi * wi;
            sf[2 * q + 1] = xr * wi + xi * wr;
        }
        fftwf_execute_dft(p->plan_Q, sp, sub_out + (int64_t)phase * Q_ld);
    }
}

/* Phase-outer multi-r Radix-4 sub-FFT: keeps sub_in[phase] (64-256 KB) + w1_q_lut hot in L2 across all r = 0..P-1! */
void vn_fft_r4_exec_multi_lut_sub_only(const vn_fft_r4 *p, fftwf_complex *sub_in, fftwf_complex *sub_out_all,
                                       size_t sub_ld, int64_t P_step, const float *w1_q_lut, int64_t len) {
    const int64_t Q = p->Q, Q_ld = p->Q_ld;
    for (int phase = 0; phase < 4; phase++) {
        int64_t plen = (len > phase) ? ((len - 1 - phase) / 4 + 1) : 0;
        if (plen > Q) plen = Q;
        fftwf_complex *sp = sub_in + (int64_t)phase * Q_ld;
        float *sf = (float *)sp;
        for (int64_t r = 0; r < P_step; r++) {
            if (r > 0) {
                int64_t q = 0;
#if VN_USE_AVX2
                for (; q + 8 <= plen; q += 8) {
                    __m256 v0 = _mm256_loadu_ps(sf + 2 * q);
                    __m256 v0s = _mm256_shuffle_ps(v0, v0, 0xB1);
                    __m256 w0 = _mm256_loadu_ps(w1_q_lut + 2 * q);
                    _mm256_storeu_ps(sf + 2 * q, _mm256_fmaddsub_ps(v0, _mm256_moveldup_ps(w0),
                                     _mm256_mul_ps(v0s, _mm256_movehdup_ps(w0))));
                    __m256 v1 = _mm256_loadu_ps(sf + 2 * q + 8);
                    __m256 v1s = _mm256_shuffle_ps(v1, v1, 0xB1);
                    __m256 w1 = _mm256_loadu_ps(w1_q_lut + 2 * q + 8);
                    _mm256_storeu_ps(sf + 2 * q + 8, _mm256_fmaddsub_ps(v1, _mm256_moveldup_ps(w1),
                                     _mm256_mul_ps(v1s, _mm256_movehdup_ps(w1))));
                }
#endif
                for (; q < plen; q++) {
                    float wr = w1_q_lut[2 * q], wi = w1_q_lut[2 * q + 1];
                    float xr = sf[2 * q], xi = sf[2 * q + 1];
                    sf[2 * q + 0] = xr * wr - xi * wi;
                    sf[2 * q + 1] = xr * wi + xi * wr;
                }
            }
            fftwf_execute_dft(p->plan_Q, sp, sub_out_all + (size_t)r * sub_ld + (int64_t)phase * Q_ld);
        }
    }
}

void vn_fft_r4_exec_sub(const vn_fft_r4 *p, const fftwf_complex *sub_in, fftwf_complex *sub_out, fftwf_complex *out) {
    vn_fft_r4_exec_sub_only(p, sub_in, sub_out);
    r4_combine_only_shift(p, sub_out, out, 0, 1);
}

void vn_fft_r4_step_exec_sub(const vn_fft_r4 *p, fftwf_complex *sub_in, fftwf_complex *sub_out,
                             fftwf_complex *out, int64_t len, int64_t Nf) {
    vn_fft_r4_step_exec_sub_only(p, sub_in, sub_out, len, Nf);
    r4_combine_only_shift(p, sub_out, out, 0, 1);
}

void vn_fft_r4_step_lut_exec_sub(const vn_fft_r4 *p, fftwf_complex *sub_in, fftwf_complex *sub_out,
                                 fftwf_complex *out, const float *w1_q_lut, int64_t len,
                                 int64_t r_step, int64_t P_step) {
    vn_fft_r4_step_lut_exec_sub_only(p, sub_in, sub_out, w1_q_lut, len);
    r4_combine_only_shift(p, sub_out, out, r_step, P_step);
}

int vn_fft_wisdom_import(const char *path) {
    if (!path || !path[0]) return 0;
    vn_x_fftw_lock();
    int ok = fftwf_import_wisdom_from_filename(path);
    vn_x_fftw_unlock();
    return ok;
}

int vn_fft_wisdom_export(const char *path) {
    if (!path || !path[0]) return 0;
    vn_x_fftw_lock();
    int ok = fftwf_export_wisdom_to_filename(path);
    vn_x_fftw_unlock();
    return ok;
}

#else

int vn_fft_wisdom_import(const char *path) { (void)path; return 0; }
int vn_fft_wisdom_export(const char *path) { (void)path; return 0; }

#endif /* VN_HAVE_FFTW */
