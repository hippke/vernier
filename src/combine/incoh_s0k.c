/* SPDX-License-Identifier: GPL-3.0-or-later */
/* s0k (default on the sc_bcc stage 0; impl "ref" / VERNIER_S0K=0: previous kernels): exact stage-0 kernel for the L2-tiled integer-stride line tasks of
 * vn_incoh_direct_full (q0 = 1 rows; A3* / sc_bcc stage 0).  Class EXACT: the survivors (templates and fp32
 * statistics) are the ones the main kernels emit, by construction.
 *
 * Method.  Every template of a task line is the sum over the M active segments of one power per segment,
 * S = x_0 + x_1 + ... + x_{M-1}, which main evaluates in fp32 left to right and keeps iff S >= thr.
 *  1. Screen.  Each power is coded q(x) = floor(A x) in uint16 (A = 2^e, e = floor(log2(60000 / thr))), with
 *     q = 65535 ("saturated") when A x >= 65535, x = NaN or x = +inf, and q = 0 for x <= 0 (incl. -0, -inf).  The
 *     codes of a template are added with saturating uint16 addition (sat(a + b) = min(a + b, 65535)), and only
 *     templates whose code sum reaches C = floor(A thr / (1 + g)) - M (g = gamma_{M-1} = (M-1) u / (1 - (M-1) u),
 *     u = 2^-24, C clamped to <= 65535) are candidates.
 *  2. Replay.  Each candidate is summed again from the fp32 rows in main's exact order (x_0 + x_1, then + x_2, ...)
 *     and kept iff that sum >= thr.  So a kept template has main's statistic bit for bit, and a template main keeps
 *     is kept here as long as it is a candidate:
 *  Guard (proof).  Let main's fp32 sum S_f >= thr.  If some code is saturated, the saturating sum is 65535 >= C.
 *     Otherwise every x_m < 65535 / A is finite and x_m < (q_m + 1) / A for x_m > 0 (A x_m is exact in fp32 for a
 *     power of two A, except when it underflows, where it is < 1 and q_m = 0 = floor(A x_m); the conversion
 *     truncates a non-negative value, i.e. floors it).  Recursive fp32 summation obeys |S_f - S| <= g sum |x_m|
 *     (Higham, Accuracy and Stability, eq. 4.4; additions of subnormals are exact, and an overflow of a partial
 *     sum needs an element >= FLT_MAX / (M (1 + g)), which is saturated).  With P = sum of the positive x_m and
 *     Q = sum of |negative x_m|: thr <= S_f <= P - Q + g (P + Q), so P >= thr / (1 + g).  Then
 *     sum q_m > A P - M >= A thr / (1 + g) - M >= C, i.e. the exact code sum is >= C + 1, and the saturating sum
 *     min(sum q_m, 65535) >= C.  Hence no template main keeps is screened out.  C is computed in double with a
 *     relative margin 1e-12 below A thr / (1 + g); thr <= 0, non-finite thr or C < 1 turn the kernel off.
 *  3. Sharing.  Saturating addition of non-negative codes is associative and commutative (every grouping gives
 *     min(sum, 65535)), so the code sum may be regrouped freely.  The 16 lines of a task read the same few rows
 *     (1.1-1.3 distinct rows per segment) along tracks that differ by small offsets, so the sum of a pair of
 *     adjacent segments (rows r_a, r_b, offset difference d) is the same array for many lines: per pair position
 *     the distinct keys (r_a, r_b, d) are built once (2.2-3.1 keys for 16 lines on the production sc_bcc designs), and
 *     quads (K = 4) are built from two pair arrays the same way (5-9 keys for 16 lines).  Each line then adds one
 *     array per quad: about M / 4 saturating adds per template instead of M fp32 adds, at 32 (AVX-512BW) or 16
 *     (AVX2) templates per instruction.  The screen sum is the same for every grouping (associativity), so the
 *     candidates, and with the replay the survivors, do not depend on K or on the ISA.
 * Layout.  The codes of the stage's rows (active segments x fd columns) live in a zero-padded uint16 copy
 * (vn_s0k_qcopy: half the size of the fp32 rows of the active segments), filled lazily in blocks of 2048 codes on
 * first use, so a call pays for (and keeps resident) only the rows and frequency ranges it reads.
 * A task is done in chunks of S0K_F templates per line: per group (quad, pair, single segment) the arrays of its
 * distinct keys are built over the chunk range from the code rows, then every line sums its G group arrays in
 * registers (32 / 16 lanes per vector) and compares with C; candidates are replayed.  Nothing changes in the plan,
 * bank, thresholds or certificate; only the speed of the stage changes. */
#include "combine_internal.h"
#include "../bank/bank_internal.h"
#include "incoh_s0k.h"

#include <float.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef S0K_F
#define S0K_F 256                     /* templates per line chunk (multiple of 128) */
#endif
#define S0K_NB VN_S0K_NB_MAX          /* max lines per task */
#define S0K_SPAN_MAX 1024             /* max spread of the offsets of one segment over the task lines */
#define S0K_W (S0K_F + S0K_SPAN_MAX + 64)   /* node buffer length (codes): >= every node width + 32 */
#define S0K_PAD (2 * S0K_F + S0K_SPAN_MAX + 128) /* zero codes on each side of a code row (+ S0K_F: prefetch) */

/* ---------------------------------------------------------------------------------------------------------------
 * Screen parameters and options
 * ------------------------------------------------------------------------------------------------------------- */
int vn_s0k_screen_make(float thr, int32_t M, vn_s0k_screen *sc) {
    sc->A = 0.0f;
    sc->C = 0;
    sc->ok = 0;
    if (!(thr > 0.0f) || !(thr <= FLT_MAX) || M < 1 || M > 65535) return 0;
    double u = ldexp(1.0, -24), g = (double)(M - 1) * u;
    g = g / (1.0 - g);
    int e = 0;
    (void)frexp(60000.0 / (double)thr, &e);   /* 2^(e-1) <= 60000 / thr < 2^e */
    e -= 1;
    if (e > 40) e = 40;
    if (e < -120) return 0;
    double A = ldexp(1.0, e);
    double T = (A * (double)thr / (1.0 + g)) * (1.0 - 1.0e-12);
    double Cd = floor(T) - (double)M;
    if (Cd > 65535.0) Cd = 65535.0;
    if (Cd < 1.0) return 0;
    sc->A = (float)A;
    sc->C = (int32_t)Cd;
    sc->ok = 1;
    return 1;
}

void vn_s0k_opts_resolve(int32_t impl, int32_t variant, int use_avx2, int use_avx512, vn_s0k_opts *o) {
    o->on = 0;
    o->by_default = 0;
    o->isa = VN_S0K_ISA_SCALAR;
    o->K = 0;   /* 0: per stride (vn_s0k_task) */
    const char *e = getenv("VERNIER_S0K");
    /* default ON for the sc_bcc stage 0 (variant bcc, impl "default"); impl "s0k" asks for it on any variant;
       impl "ref" (VN_S0K_REF_IMPL_ID) keeps the previous kernels; VERNIER_S0K=0 / =1 overrides everything */
    int on = (impl == VN_S0K_IMPL_ID) || (impl == 0 && variant == VN_VAR_BCC);
    o->by_default = (impl != VN_S0K_IMPL_ID);
    if (e && e[0] == '0') on = 0;
    if (e && e[0] == '1') { on = 1; o->by_default = 0; }
    if (!on) return;
    o->on = 1;
#if VN_COMB_AVX2
    if (use_avx2) o->isa = VN_S0K_ISA_AVX2;
#if defined(__GNUC__) && !defined(VN_NO_AVX512)
    if (use_avx2 && use_avx512) {
        __builtin_cpu_init();
        if (__builtin_cpu_supports("avx512bw")) o->isa = VN_S0K_ISA_AVX512BW;
    }
#else
    (void)use_avx512;
#endif
#else
    (void)use_avx2;
    (void)use_avx512;
#endif
    const char *ei = getenv("VERNIER_S0K_ISA");
    if (ei && ei[0] == 's') o->isa = VN_S0K_ISA_SCALAR;
    if (ei && ei[0] == 'a' && o->isa > VN_S0K_ISA_AVX2) o->isa = VN_S0K_ISA_AVX2;
    const char *ek = getenv("VERNIER_S0K_K");
    if (ek && (ek[0] == '1' || ek[0] == '2' || ek[0] == '4')) o->K = ek[0] - '0';
}

/* ---------------------------------------------------------------------------------------------------------------
 * Primitives (scalar reference, AVX2, AVX-512BW).  All three give the same codes; only the speed differs.
 * quant: dst[i] = q(row[lo + i]) for i in [0, w), 0 where lo + i is outside [0, row_len).
 * add:   dst[i] = sat(a[i] + b[i]) for i in [0, w), w multiple of 32.
 * lines: for each of n lines and each 32-lane block of the chunk, mask bit l set iff
 *        sat(src[0][l] + src[1][l] + ... + src[G-1][l]) >= C.
 * ------------------------------------------------------------------------------------------------------------- */
static inline uint16_t s0k_q1(float x, float A) {
    float y = x * A;
    if (!(y < 65535.0f)) return 65535;   /* saturated: A x >= 65535, NaN, +inf */
    return (y > 0.0f) ? (uint16_t)y : (uint16_t)0;
}

static inline uint16_t s0k_sat(uint32_t s) { return (uint16_t)(s > 65535u ? 65535u : s); }

static inline void s0k_valid(int64_t lo, int64_t w, int64_t row_len, int64_t *a, int64_t *b) {
    int64_t ia = (lo < 0) ? -lo : 0, ib = row_len - lo;
    if (ia > w) ia = w;
    if (ib > w) ib = w;
    if (ib < ia) ib = ia;
    *a = ia;
    *b = ib;
}

static void s0k_quant_sc(const float *row, int64_t lo, int64_t w, int64_t row_len, float A, uint16_t *dst) {
    int64_t a, b;
    s0k_valid(lo, w, row_len, &a, &b);
    for (int64_t i = 0; i < a; i++) dst[i] = 0;
    for (int64_t i = a; i < b; i++) dst[i] = s0k_q1(row[lo + i], A);
    for (int64_t i = b; i < w; i++) dst[i] = 0;
}

static void s0k_add_sc(const uint16_t *a, const uint16_t *b, uint16_t *d, int32_t w) {
    for (int32_t i = 0; i < w; i++) d[i] = s0k_sat((uint32_t)a[i] + b[i]);
}

static void s0k_leaf_sc(const uint16_t *a, const uint16_t *b, uint16_t *d, int32_t w) {
    if (b) s0k_add_sc(a, b, d, w);
    else memcpy(d, a, (size_t)w * sizeof(uint16_t));
}

static void s0k_lines_sc(int n, int G, const uint16_t *const *src, const uint8_t *gleaf, int64_t kt, int32_t C,
                         uint32_t *masks) {
    for (int t = 0; t < n; t++) {
        const uint16_t *const *s = src + (size_t)t * G;
        for (int lb = 0; lb < S0K_F; lb += 32) {
            uint32_t m = 0;
            for (int l = 0; l < 32; l++) {
                uint32_t acc = s[0][(gleaf[0] ? kt : 0) + lb + l];
                for (int g = 1; g < G; g++) acc = s0k_sat(acc + s[g][(gleaf[g] ? kt : 0) + lb + l]);
                m |= (uint32_t)(acc >= (uint32_t)C) << l;
            }
            masks[(size_t)t * (S0K_F / 32) + lb / 32] = m;
        }
    }
}

#if VN_COMB_AVX2
static void s0k_quant_avx2(const float *row, int64_t lo, int64_t w, int64_t row_len, float A, uint16_t *dst) {
    int64_t a, b;
    s0k_valid(lo, w, row_len, &a, &b);
    int64_t i = 0;
    for (; i < a; i++) dst[i] = 0;
    const __m256 vA = _mm256_set1_ps(A), vM = _mm256_set1_ps(65535.0f), vz = _mm256_setzero_ps();
    if (b > a) {
        const float *p = row + (lo + a);   /* p[i - a] = row[lo + i] for i in [a, b) */
        for (; i + 16 <= b; i += 16) {
            /* min(y, 65535) returns 65535 for y = NaN (second operand), max(., 0) maps -inf / negatives to 0 */
            __m256 x0 = _mm256_max_ps(_mm256_min_ps(_mm256_mul_ps(_mm256_loadu_ps(p + (i - a)), vA), vM), vz);
            __m256 x1 = _mm256_max_ps(_mm256_min_ps(_mm256_mul_ps(_mm256_loadu_ps(p + (i - a) + 8), vA), vM), vz);
            __m256i k = _mm256_packus_epi32(_mm256_cvttps_epi32(x0), _mm256_cvttps_epi32(x1));
            _mm256_storeu_si256((__m256i *)(dst + i), _mm256_permute4x64_epi64(k, 0xD8));
        }
        for (; i < b; i++) dst[i] = s0k_q1(p[i - a], A);
    }
    for (; i < w; i++) dst[i] = 0;
}

static void s0k_add_avx2(const uint16_t *a, const uint16_t *b, uint16_t *d, int32_t w) {
    for (int32_t i = 0; i < w; i += 32) {
        __m256i x0 = _mm256_adds_epu16(_mm256_loadu_si256((const __m256i *)(a + i)),
                                       _mm256_loadu_si256((const __m256i *)(b + i)));
        __m256i x1 = _mm256_adds_epu16(_mm256_loadu_si256((const __m256i *)(a + i + 16)),
                                       _mm256_loadu_si256((const __m256i *)(b + i + 16)));
        _mm256_storeu_si256((__m256i *)(d + i), x0);
        _mm256_storeu_si256((__m256i *)(d + i + 16), x1);
    }
}

/* leaf ops read code rows: prefetch the same range of the next chunk (S0K_F codes on) into L1 */
static void s0k_leaf_avx2(const uint16_t *a, const uint16_t *b, uint16_t *d, int32_t w) {
    for (int32_t i = 0; i < w; i += 32) {
        _mm_prefetch((const char *)(a + i + S0K_F), _MM_HINT_T1);
        __m256i x0 = _mm256_loadu_si256((const __m256i *)(a + i)), x1 = _mm256_loadu_si256((const __m256i *)(a + i + 16));
        if (b) {
            _mm_prefetch((const char *)(b + i + S0K_F), _MM_HINT_T1);
            x0 = _mm256_adds_epu16(x0, _mm256_loadu_si256((const __m256i *)(b + i)));
            x1 = _mm256_adds_epu16(x1, _mm256_loadu_si256((const __m256i *)(b + i + 16)));
        }
        _mm256_storeu_si256((__m256i *)(d + i), x0);
        _mm256_storeu_si256((__m256i *)(d + i + 16), x1);
    }
}

static inline uint32_t s0k_ge16_avx2(__m256i a, __m256i vC) {
    uint32_t b = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi16(_mm256_max_epu16(a, vC), a));
    uint32_t m = 0;
    if (b)
        for (int l = 0; l < 16; l++) m |= ((b >> (2 * l)) & 1u) << l;
    return m;
}

static void s0k_lines_avx2(int n, int G, const uint16_t *const *src, const uint8_t *gleaf, int64_t kt, int32_t C,
                           uint32_t *masks) {
    const __m256i vC = _mm256_set1_epi16((short)(uint16_t)C);
    for (int t = 0; t < n; t++) {
        const uint16_t *const *s = src + (size_t)t * G;
        for (int lb = 0; lb < S0K_F; lb += 64) {
            const uint16_t *p0 = s[0] + (gleaf[0] ? kt : 0) + lb;
            __m256i a0 = _mm256_loadu_si256((const __m256i *)p0), a1 = _mm256_loadu_si256((const __m256i *)(p0 + 16));
            __m256i a2 = _mm256_loadu_si256((const __m256i *)(p0 + 32)), a3 = _mm256_loadu_si256((const __m256i *)(p0 + 48));
            for (int g = 1; g < G; g++) {
                const uint16_t *p = s[g] + (gleaf[g] ? kt : 0) + lb;
                a0 = _mm256_adds_epu16(a0, _mm256_loadu_si256((const __m256i *)p));
                a1 = _mm256_adds_epu16(a1, _mm256_loadu_si256((const __m256i *)(p + 16)));
                a2 = _mm256_adds_epu16(a2, _mm256_loadu_si256((const __m256i *)(p + 32)));
                a3 = _mm256_adds_epu16(a3, _mm256_loadu_si256((const __m256i *)(p + 48)));
            }
            uint32_t *mk = masks + (size_t)t * (S0K_F / 32) + lb / 32;
            mk[0] = s0k_ge16_avx2(a0, vC) | (s0k_ge16_avx2(a1, vC) << 16);
            mk[1] = s0k_ge16_avx2(a2, vC) | (s0k_ge16_avx2(a3, vC) << 16);
        }
    }
}

#if defined(__GNUC__) && !defined(VN_NO_AVX512)
#define S0K_HAVE_512 1
#define S0K_T512 __attribute__((target("avx512f,avx512bw")))
S0K_T512 static void s0k_quant_512(const float *row, int64_t lo, int64_t w, int64_t row_len, float A, uint16_t *dst) {
    int64_t a, b;
    s0k_valid(lo, w, row_len, &a, &b);
    int64_t i = 0;
    for (; i < a; i++) dst[i] = 0;
    const __m512 vA = _mm512_set1_ps(A), vM = _mm512_set1_ps(65535.0f), vz = _mm512_setzero_ps();
    if (b > a) {
        const float *p = row + (lo + a);
        for (; i + 32 <= b; i += 32) {
            __m512 x0 = _mm512_max_ps(_mm512_min_ps(_mm512_mul_ps(_mm512_loadu_ps(p + (i - a)), vA), vM), vz);
            __m512 x1 = _mm512_max_ps(_mm512_min_ps(_mm512_mul_ps(_mm512_loadu_ps(p + (i - a) + 16), vA), vM), vz);
            __m256i h0 = _mm512_cvtepi32_epi16(_mm512_cvttps_epi32(x0));
            __m256i h1 = _mm512_cvtepi32_epi16(_mm512_cvttps_epi32(x1));
            _mm512_storeu_si512((void *)(dst + i), _mm512_inserti64x4(_mm512_castsi256_si512(h0), h1, 1));
        }
        for (; i < b; i++) dst[i] = s0k_q1(p[i - a], A);
    }
    for (; i < w; i++) dst[i] = 0;
}

S0K_T512 static void s0k_add_512(const uint16_t *a, const uint16_t *b, uint16_t *d, int32_t w) {
    for (int32_t i = 0; i < w; i += 32)
        _mm512_storeu_si512((void *)(d + i), _mm512_adds_epu16(_mm512_loadu_si512((const void *)(a + i)),
                                                                _mm512_loadu_si512((const void *)(b + i))));
}

S0K_T512 static void s0k_leaf_512(const uint16_t *a, const uint16_t *b, uint16_t *d, int32_t w) {
    if (b) {
        for (int32_t i = 0; i < w; i += 32) {
            _mm_prefetch((const char *)(a + i + S0K_F), _MM_HINT_T1);
            _mm_prefetch((const char *)(b + i + S0K_F), _MM_HINT_T1);
            _mm512_storeu_si512((void *)(d + i), _mm512_adds_epu16(_mm512_loadu_si512((const void *)(a + i)),
                                                                    _mm512_loadu_si512((const void *)(b + i))));
        }
    } else {
        for (int32_t i = 0; i < w; i += 32) {
            _mm_prefetch((const char *)(a + i + S0K_F), _MM_HINT_T1);
            _mm512_storeu_si512((void *)(d + i), _mm512_loadu_si512((const void *)(a + i)));
        }
    }
}

S0K_T512 static void s0k_lines_512(int n, int G, const uint16_t *const *src, const uint8_t *gleaf, int64_t kt,
                                   int32_t C, uint32_t *masks) {
    const __m512i vC = _mm512_set1_epi16((short)(uint16_t)C);
    for (int t = 0; t < n; t++) {
        const uint16_t *const *s = src + (size_t)t * G;
        for (int lb = 0; lb < S0K_F; lb += 128) {
            const uint16_t *p0 = s[0] + (gleaf[0] ? kt : 0) + lb;
            __m512i a0 = _mm512_loadu_si512((const void *)p0), a1 = _mm512_loadu_si512((const void *)(p0 + 32));
            __m512i a2 = _mm512_loadu_si512((const void *)(p0 + 64)), a3 = _mm512_loadu_si512((const void *)(p0 + 96));
            for (int g = 1; g < G; g++) {
                const uint16_t *p = s[g] + (gleaf[g] ? kt : 0) + lb;
                a0 = _mm512_adds_epu16(a0, _mm512_loadu_si512((const void *)p));
                a1 = _mm512_adds_epu16(a1, _mm512_loadu_si512((const void *)(p + 32)));
                a2 = _mm512_adds_epu16(a2, _mm512_loadu_si512((const void *)(p + 64)));
                a3 = _mm512_adds_epu16(a3, _mm512_loadu_si512((const void *)(p + 96)));
            }
            uint32_t *mk = masks + (size_t)t * (S0K_F / 32) + lb / 32;
            mk[0] = (uint32_t)_mm512_cmpge_epu16_mask(a0, vC);
            mk[1] = (uint32_t)_mm512_cmpge_epu16_mask(a1, vC);
            mk[2] = (uint32_t)_mm512_cmpge_epu16_mask(a2, vC);
            mk[3] = (uint32_t)_mm512_cmpge_epu16_mask(a3, vC);
        }
    }
}
#else
#define S0K_HAVE_512 0
#endif
#endif

typedef struct {
    const uint16_t *a, *b;   /* inputs (b = NULL: copy a); code-row inputs (leaf) move with the chunk offset */
    uint16_t *d;
    int32_t w, leaf;
} s0k_op;

typedef void (*s0k_quant_fn)(const float *, int64_t, int64_t, int64_t, float, uint16_t *);
typedef void (*s0k_leaf_fn)(const uint16_t *, const uint16_t *, uint16_t *, int32_t);
typedef void (*s0k_add_fn)(const uint16_t *, const uint16_t *, uint16_t *, int32_t);
typedef void (*s0k_lines_fn)(int, int, const uint16_t *const *, const uint8_t *, int64_t, int32_t, uint32_t *);

/* Build-program runners: leaf ops read code rows at chunk offset kt (and prefetch the next chunk's range), the
 * others combine pair arrays; the loops are inlined (one call per chunk instead of one per key). */
static void s0k_run_sc(const s0k_op *ops, int nop, int64_t kt) {
    for (int t = 0; t < nop; t++) {
        const s0k_op *op = &ops[t];
        if (op->leaf) s0k_leaf_sc(op->a + kt, op->b ? op->b + kt : NULL, op->d, op->w);
        else s0k_add_sc(op->a, op->b, op->d, op->w);
    }
}

#if VN_COMB_AVX2
static void s0k_run_avx2(const s0k_op *ops, int nop, int64_t kt) {
    for (int t = 0; t < nop; t++) {
        const s0k_op *op = &ops[t];
        const int64_t sh = op->leaf ? kt : 0;
        const uint16_t *a = op->a + sh;
        uint16_t *d = op->d;
        const int32_t w = op->w;
        if (op->b) {
            const uint16_t *b = op->b + sh;
            if (op->leaf)
                for (int32_t i = 0; i < w; i += 32) {
                    _mm_prefetch((const char *)(a + i + S0K_F), _MM_HINT_T1);
                    _mm_prefetch((const char *)(b + i + S0K_F), _MM_HINT_T1);
                }
            for (int32_t i = 0; i < w; i += 32) {
                __m256i x0 = _mm256_adds_epu16(_mm256_loadu_si256((const __m256i *)(a + i)), _mm256_loadu_si256((const __m256i *)(b + i)));
                __m256i x1 = _mm256_adds_epu16(_mm256_loadu_si256((const __m256i *)(a + i + 16)), _mm256_loadu_si256((const __m256i *)(b + i + 16)));
                _mm256_storeu_si256((__m256i *)(d + i), x0);
                _mm256_storeu_si256((__m256i *)(d + i + 16), x1);
            }
        } else {
            for (int32_t i = 0; i < w; i += 32) {
                _mm_prefetch((const char *)(a + i + S0K_F), _MM_HINT_T1);
                _mm256_storeu_si256((__m256i *)(d + i), _mm256_loadu_si256((const __m256i *)(a + i)));
                _mm256_storeu_si256((__m256i *)(d + i + 16), _mm256_loadu_si256((const __m256i *)(a + i + 16)));
            }
        }
    }
}

#if S0K_HAVE_512
S0K_T512 static void s0k_run_512(const s0k_op *ops, int nop, int64_t kt) {
    for (int t = 0; t < nop; t++) {
        const s0k_op *op = &ops[t];
        const int64_t sh = op->leaf ? kt : 0;
        const uint16_t *a = op->a + sh;
        uint16_t *d = op->d;
        const int32_t w = op->w;
        if (op->b) {
            const uint16_t *b = op->b + sh;
            if (op->leaf)
                for (int32_t i = 0; i < w; i += 32) {
                    _mm_prefetch((const char *)(a + i + S0K_F), _MM_HINT_T1);
                    _mm_prefetch((const char *)(b + i + S0K_F), _MM_HINT_T1);
                }
            for (int32_t i = 0; i < w; i += 32)
                _mm512_storeu_si512((void *)(d + i), _mm512_adds_epu16(_mm512_loadu_si512((const void *)(a + i)),
                                                                        _mm512_loadu_si512((const void *)(b + i))));
        } else {
            for (int32_t i = 0; i < w; i += 32) {
                _mm_prefetch((const char *)(a + i + S0K_F), _MM_HINT_T1);
                _mm512_storeu_si512((void *)(d + i), _mm512_loadu_si512((const void *)(a + i)));
            }
        }
    }
}
#endif
#endif

typedef void (*s0k_run_fn)(const s0k_op *, int, int64_t);

static void s0k_fns(int isa, s0k_quant_fn *fq, s0k_add_fn *fa, s0k_leaf_fn *fe, s0k_lines_fn *fl, s0k_run_fn *fr) {
    *fr = s0k_run_sc;
    *fq = s0k_quant_sc;
    *fa = s0k_add_sc;
    *fe = s0k_leaf_sc;
    *fl = s0k_lines_sc;
#if VN_COMB_AVX2
    if (isa == VN_S0K_ISA_AVX2) { *fq = s0k_quant_avx2; *fa = s0k_add_avx2; *fe = s0k_leaf_avx2; *fl = s0k_lines_avx2; *fr = s0k_run_avx2; }
#if S0K_HAVE_512
    if (isa == VN_S0K_ISA_AVX512BW) { *fq = s0k_quant_512; *fa = s0k_add_512; *fe = s0k_leaf_512; *fl = s0k_lines_512; *fr = s0k_run_512; }
#endif
#else
    (void)isa;
#endif
}

/* ---------------------------------------------------------------------------------------------------------------
 * Code copy of the stage rows
 * ------------------------------------------------------------------------------------------------------------- */
/* Sub-row length (codes, pads included) of a row of row_len elements split into q0 residue classes. */
static int64_t s0k_rstride(int64_t row_len, int32_t q0) {
    int64_t v = (row_len + q0 - 1) / q0;
    return ((v + 2 * (int64_t)S0K_PAD) + 31) & ~(int64_t)31;
}

int64_t vn_s0k_qcopy_bytes(int32_t M, int32_t n_col, int64_t row_len, int32_t q0) {
    if (q0 < 1) return -1;
    return (int64_t)M * (int64_t)n_col * (int64_t)q0 * s0k_rstride(row_len, q0) * (int64_t)sizeof(uint16_t);
}

#define S0K_QBLK 2048   /* codes per lazily filled block (per residue sub-row) */

/* Zeroed (lazily mapped) code buffer + one state byte per (row, block): 0 empty, 1 being filled, 2 ready. Blocks are
 * filled on first use by vn_s0k_task (s0k_qensure), so the cost and the resident memory scale with the rows and
 * frequency ranges a call actually reads (cell slices keep all provider columns but read few). The codes do not
 * depend on who fills a block or when. */
int vn_s0k_qcopy_alloc(vn_s0k_qcopy *qc, const float *const *seg_base, int32_t M, int32_t n_col, size_t sp_stride,
                       int64_t row_len, int32_t q0, float A, int32_t isa) {
    memset(qc, 0, sizeof *qc);
    if (M < 1 || n_col < 1 || row_len < 1 || q0 < 1 || q0 > 3) return 0;
    int64_t bytes = vn_s0k_qcopy_bytes(M, n_col, row_len, q0);
    const char *e = getenv("VERNIER_S0K_MAXMB");
    int64_t cap = (e && e[0]) ? (int64_t)atol(e) << 20 : ((int64_t)8 << 30);
    if (bytes > cap) return 0;
    const int64_t vlen = (row_len + q0 - 1) / q0;
    qc->nblk = (vlen + S0K_QBLK - 1) / S0K_QBLK;
    qc->data = (uint16_t *)calloc((size_t)(bytes / (int64_t)sizeof(uint16_t)) + 32u, sizeof(uint16_t));
    qc->state = (uint8_t *)calloc((size_t)M * (size_t)n_col * (size_t)qc->nblk, 1);
    if (!qc->data || !qc->state) {
        free(qc->data);
        free(qc->state);
        memset(qc, 0, sizeof *qc);
        return 0;
    }
    qc->rstride = s0k_rstride(row_len, q0);
    qc->pad = S0K_PAD;
    qc->row_len = row_len;
    qc->q0 = q0;
    qc->M = M;
    qc->n_col = n_col;
    qc->sp_stride = sp_stride;
    qc->seg_base = seg_base;
    qc->A = A;
    qc->isa = isa;
    return 1;
}

/* Fill block b of row r = m n_col + c: sub-row rho (rho = 0 .. q0-1) holds the codes of elements x q0 + rho at code
 * index x, for x in [b S0K_QBLK, (b + 1) S0K_QBLK) (codes of elements past row_len are 0). */
static void s0k_qfill_block(const vn_s0k_qcopy *qc, size_t r, int64_t b) {
    s0k_quant_fn fq;
    s0k_add_fn fa;
    s0k_leaf_fn fe;
    s0k_lines_fn fl;
    s0k_run_fn fr;
    s0k_fns(qc->isa, &fq, &fa, &fe, &fl, &fr);
    const int32_t q0 = qc->q0;
    const int64_t vlen = (qc->row_len + q0 - 1) / q0;
    const int64_t x0 = b * S0K_QBLK, x1 = (x0 + S0K_QBLK < vlen) ? x0 + S0K_QBLK : vlen;
    const int32_t m = (int32_t)(r / (size_t)qc->n_col), c = (int32_t)(r % (size_t)qc->n_col);
    const float *row = qc->seg_base[m] + (size_t)c * qc->sp_stride;
    uint16_t *sub0 = qc->data + r * (size_t)q0 * (size_t)qc->rstride + (size_t)qc->pad;
    if (q0 == 1) {
        fq(row, x0, x1 - x0, qc->row_len, qc->A, sub0 + x0);
        return;
    }
    uint16_t tmp[3 * S0K_QBLK];
    fq(row, x0 * q0, (x1 - x0) * q0, qc->row_len, qc->A, tmp);
    for (int32_t rho = 0; rho < q0; rho++) {
        uint16_t *sub = sub0 + (size_t)rho * (size_t)qc->rstride;
        for (int64_t x = x0; x < x1; x++) sub[x] = tmp[(x - x0) * q0 + rho];
    }
}

/* Make the codes of row r ready for code indices [x_lo, x_hi) (clipped to the row): fill the empty blocks (one thread
 * per block; others wait for it). */
static void s0k_qensure(const vn_s0k_qcopy *qc, size_t r, int64_t x_lo, int64_t x_hi) {
    const int64_t vlen = (qc->row_len + qc->q0 - 1) / qc->q0;
    if (x_lo < 0) x_lo = 0;
    if (x_hi > vlen) x_hi = vlen;
    if (x_lo >= x_hi) return;
    uint8_t *st = qc->state + r * (size_t)qc->nblk;
    for (int64_t b = x_lo / S0K_QBLK; b <= (x_hi - 1) / S0K_QBLK; b++) {
        uint8_t s = __atomic_load_n(&st[b], __ATOMIC_ACQUIRE);
        if (s == 2) continue;
        uint8_t expect = 0;
        if (s == 0 && __atomic_compare_exchange_n(&st[b], &expect, (uint8_t)1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
            s0k_qfill_block(qc, r, b);
            __atomic_store_n(&st[b], (uint8_t)2, __ATOMIC_RELEASE);
        } else {
            while (__atomic_load_n(&st[b], __ATOMIC_ACQUIRE) != 2) {
#if defined(__x86_64__) || defined(__i386__)
                __builtin_ia32_pause();
#endif
            }
        }
    }
}

void vn_s0k_qcopy_free(vn_s0k_qcopy *qc) {
    free(qc->data);
    free(qc->state);
    qc->data = NULL;
    qc->state = NULL;
}

/* Code sub-row rho of fp32 row `row` of active segment m, addressed by code index (valid for [-pad, len + pad)),
 * NULL if `row` is not one of the stage's rows; *r_out = the row index m n_col + c. */
static inline const uint16_t *s0k_qrow(const vn_s0k_qcopy *qc, int32_t m, const float *row, int32_t rho, size_t *r_out) {
    ptrdiff_t off = row - qc->seg_base[m];
    if (off < 0 || (size_t)off % qc->sp_stride != 0) return NULL;
    size_t c = (size_t)off / qc->sp_stride;
    if (c >= (size_t)qc->n_col) return NULL;
    *r_out = (size_t)m * (size_t)qc->n_col + c;
    return qc->data + (((size_t)m * (size_t)qc->n_col + c) * (size_t)qc->q0 + (size_t)rho) * (size_t)qc->rstride +
           (size_t)qc->pad;
}

/* VERNIER_S0K_DIGEST=1: print "S0KDIGEST <s0k> <n> <fnv1a-64>" of the stage's sorted survivors (indices + stat
 * bits) to stderr, for bit-identity checks of whole runs (s0k on vs off). */
void vn_s0k_digest(const vn_survivors *out, int on) {
    const char *e = getenv("VERNIER_S0K_DIGEST");
    if (!e || (e[0] != '1' && e[0] != '2') || !out) return;
    uint64_t h = 1469598103934665603ull;
    for (int64_t i = 0; i < out->t.n; i++) {
        uint32_t w[VN_NDIM + 1];
        for (int d = 0; d < VN_NDIM; d++) w[d] = (uint32_t)out->t.c[d][i];
        memcpy(&w[VN_NDIM], &out->stat[i], sizeof(uint32_t));
        if (e[0] == '2')
            fprintf(stderr, "S0KSURV %d %d %d %d %d %.9g %08x\n", on, (int)w[0], (int)w[1], (int)w[2], (int)w[3],
                    (double)out->stat[i], w[VN_NDIM]);
        const unsigned char *p = (const unsigned char *)w;
        for (size_t k = 0; k < sizeof w; k++) { h ^= p[k]; h *= 1099511628211ull; }
    }
    fprintf(stderr, "S0KDIGEST %d %lld %016llx\n", on, (long long)out->t.n, (unsigned long long)h);
}

/* ---------------------------------------------------------------------------------------------------------------
 * Workspace
 * ------------------------------------------------------------------------------------------------------------- */
struct vn_s0k_ws {
    int32_t M;
    int64_t *base;            /* [S0K_NB][M]: element of line i, segment m, at relative position 0 */
    uint8_t *ub;              /* [S0K_NB][M]: distinct-row index of line i in segment m */
    uint8_t *rho;             /* [S0K_NB][M]: residue boffs mod q0 */
    const uint16_t **urow;    /* [M][S0K_NB]: code rows of the distinct rows of segment m */
    uint8_t *nu;              /* [M] */
    uint8_t *pk;              /* [S0K_NB][M/2]: pair key of line i at pair position j */
    uint8_t *np;              /* [M/2] */
    uint8_t *p_a, *p_b;       /* [M/2][S0K_NB]: distinct-row indices of the key's two segments */
    int64_t *p_d, *p_min, *p_max;
    uint8_t *qk;              /* [S0K_NB][M/4]: quad key */
    uint8_t *nq;              /* [M/4] */
    uint8_t *q_a, *q_b;       /* [M/4][S0K_NB]: pair keys of the quad's two pairs */
    int64_t *q_d, *q_min, *q_max;
    int32_t *gm, *gs;         /* [G]: group first segment, size */
    uint8_t *gleaf;           /* [G]: 1 = the group's arrays are code rows (single segment, read at + kt) */
    const uint16_t **pfp;     /* [M S0K_NB]: next-chunk prefetch ranges of the single-segment code rows */
    int32_t *pfw;
    const uint16_t **src;     /* [S0K_NB][G]: per line, its group arrays at lane 0 of the chunk */
    s0k_op *ops;              /* build program of the task: [(M/2 + M/4 + 1) S0K_NB] */
    uint16_t *tmp;            /* [2 S0K_NB][S0K_W]: pair arrays of a quad (transient) */
    uint16_t *nodes;          /* [cap] codes: packed group arrays of the chunk */
    int64_t cap;
    uint32_t *masks;          /* [S0K_NB][S0K_F / 32] */
    int32_t *cb;              /* candidates of the task: line, template, replay sum */
    int64_t *ck;
    float *cv;
    int64_t ncand, ccap;
};

vn_s0k_ws *vn_s0k_ws_new(int32_t M) {
    if (M < 2) return NULL;
    vn_s0k_ws *w = (vn_s0k_ws *)calloc(1, sizeof *w);
    if (!w) return NULL;
    size_t m = (size_t)M, h = (size_t)(M / 2), q = (size_t)(M / 4 > 0 ? M / 4 : 1), nb = S0K_NB, G = m;
    w->M = M;
    w->base = (int64_t *)malloc(nb * m * sizeof(int64_t));
    w->ub = (uint8_t *)malloc(nb * m);
    w->rho = (uint8_t *)malloc(nb * m);
    w->urow = (const uint16_t **)malloc(m * nb * sizeof(uint16_t *));
    w->nu = (uint8_t *)malloc(m);
    w->pk = (uint8_t *)malloc(nb * h);
    w->np = (uint8_t *)malloc(h);
    w->p_a = (uint8_t *)malloc(h * nb);
    w->p_b = (uint8_t *)malloc(h * nb);
    w->p_d = (int64_t *)malloc(h * nb * sizeof(int64_t));
    w->p_min = (int64_t *)malloc(h * nb * sizeof(int64_t));
    w->p_max = (int64_t *)malloc(h * nb * sizeof(int64_t));
    w->qk = (uint8_t *)malloc(nb * q);
    w->nq = (uint8_t *)malloc(q);
    w->q_a = (uint8_t *)malloc(q * nb);
    w->q_b = (uint8_t *)malloc(q * nb);
    w->q_d = (int64_t *)malloc(q * nb * sizeof(int64_t));
    w->q_min = (int64_t *)malloc(q * nb * sizeof(int64_t));
    w->q_max = (int64_t *)malloc(q * nb * sizeof(int64_t));
    w->gm = (int32_t *)malloc(G * sizeof(int32_t));
    w->gs = (int32_t *)malloc(G * sizeof(int32_t));
    w->src = (const uint16_t **)malloc(nb * G * sizeof(uint16_t *));
    w->gleaf = (uint8_t *)malloc(G);
    w->pfp = (const uint16_t **)malloc(m * nb * sizeof(uint16_t *));
    w->pfw = (int32_t *)malloc(m * nb * sizeof(int32_t));
    w->ops = (s0k_op *)malloc((h + q + 1) * nb * sizeof(s0k_op));
    /* zeroed buffers: every code a vector step reads is initialised (see the coverage note in vn_s0k_task) */
    w->tmp = (uint16_t *)calloc(2 * nb * S0K_W, sizeof(uint16_t));
    w->masks = (uint32_t *)malloc(nb * (S0K_F / 32) * sizeof(uint32_t));
    if (!w->base || !w->ub || !w->rho || !w->urow || !w->nu || !w->pk || !w->np || !w->p_a || !w->p_b || !w->p_d ||
        !w->p_min || !w->p_max || !w->qk || !w->nq || !w->q_a || !w->q_b || !w->q_d || !w->q_min || !w->q_max ||
        !w->gm || !w->gs || !w->gleaf || !w->pfp || !w->pfw || !w->src || !w->ops || !w->tmp || !w->masks) {
        vn_s0k_ws_free(w);
        return NULL;
    }
    return w;
}

void vn_s0k_ws_free(vn_s0k_ws *w) {
    if (!w) return;
    free(w->base); free(w->ub); free(w->rho); free(w->urow); free(w->nu);
    free(w->pk); free(w->np); free(w->p_a); free(w->p_b); free(w->p_d); free(w->p_min); free(w->p_max);
    free(w->qk); free(w->nq); free(w->q_a); free(w->q_b); free(w->q_d); free(w->q_min); free(w->q_max);
    free(w->gm); free(w->gs); free(w->gleaf); free(w->pfp); free(w->pfw); free(w->src); free(w->ops); free(w->tmp); free(w->nodes);
    free(w->masks);
    free(w->cb); free(w->ck); free(w->cv);
    free(w);
}

static int s0k_reserve(vn_s0k_ws *w, int64_t codes) {
    if (codes <= w->cap) return 1;
    int64_t nc = codes + codes / 2 + 4096;
    uint16_t *p = (uint16_t *)calloc((size_t)nc, sizeof(uint16_t));
    if (!p) return 0;
    free(w->nodes);
    w->nodes = p;
    w->cap = nc;
    return 1;
}

static inline int s0k_emit(vn_surv_vec *sv, const vn_bank_tile *bank, int32_t c0, int32_t c1, int32_t c2, int32_t c3,
                           float val) {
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

/* Find (or add) key (a, b, d) among the n keys of one position (key `hint` tried first); returns its index. */
static inline int s0k_key(uint8_t *ka, uint8_t *kb, int64_t *kd, int64_t *kmin, int64_t *kmax, uint8_t *n,
                          int a, int b, int64_t d, int64_t off, int hint) {
    if (hint >= 0 && ka[hint] == a && kb[hint] == b && kd[hint] == d) {
        if (off < kmin[hint]) kmin[hint] = off;
        if (off > kmax[hint]) kmax[hint] = off;
        return hint;
    }
    for (int t = 0; t < *n; t++) {
        if (ka[t] == a && kb[t] == b && kd[t] == d) {
            if (off < kmin[t]) kmin[t] = off;
            if (off > kmax[t]) kmax[t] = off;
            return t;
        }
    }
    int t = (*n)++;
    ka[t] = (uint8_t)a;
    kb[t] = (uint8_t)b;
    kd[t] = d;
    kmin[t] = off;
    kmax[t] = off;
    return t;
}

static inline int32_t s0k_round32(int64_t w) { return (int32_t)((w + 31) & ~(int64_t)31); }

#ifdef S0K_PROF
#include <stdio.h>
#include <x86intrin.h>
static double s0k_pf[16];   /* 0 tasks 1 lines 2 chunks 3 pair keys 4 quad keys 5 build elems 6 cand 7 tpl
                               8 cyc plan 9 cyc build 10 cyc lines 11 cyc replay 12 groups 13 line-chunks */
#define S0K_T0() uint64_t _t = __rdtsc()
#define S0K_TS(i) do { uint64_t _n = __rdtsc(); _Pragma("omp atomic") s0k_pf[i] += (double)(_n - _t); _t = _n; } while (0)
#define S0K_ADD(i, v) do { _Pragma("omp atomic") s0k_pf[i] += (double)(v); } while (0)
void vn_s0k_prof_dump(void) {
    if (s0k_pf[0] == 0 && s0k_pf[13] == 0 && s0k_pf[14] == 0) return;
    double t = s0k_pf[7];
    fprintf(stderr, "S0KPROF tasks %.0f lines/task %.2f chunks %.0f pairkeys/linechunk-pos %.4f quadkeys %.4f buildel/tpl %.2f cand/tpl %.2e "
            "cyc/tpl plan %.3f build %.3f lines %.3f replay %.3f groups/chunk %.1f declined: row %.0f span %.0f\n",
            s0k_pf[0], s0k_pf[1] / s0k_pf[0], s0k_pf[2], s0k_pf[3], s0k_pf[4], s0k_pf[5] / t, s0k_pf[6] / t,
            s0k_pf[8] / t, s0k_pf[9] / t, s0k_pf[10] / t, s0k_pf[11] / t, s0k_pf[12] / s0k_pf[2], s0k_pf[13], s0k_pf[14]);
    memset(s0k_pf, 0, sizeof s0k_pf);
}
#else
#define S0K_T0() do { } while (0)
#define S0K_TS(i) do { } while (0)
#define S0K_ADD(i, v) do { } while (0)
void vn_s0k_prof_dump(void) { }
#endif

static int s0k_cand_grow(vn_s0k_ws *w) {
    int64_t nc = w->ccap ? 2 * w->ccap : 4096;
    int32_t *cb = (int32_t *)realloc(w->cb, (size_t)nc * sizeof(int32_t));
    if (cb) w->cb = cb;
    int64_t *ck = (int64_t *)realloc(w->ck, (size_t)nc * sizeof(int64_t));
    if (ck) w->ck = ck;
    float *cv = (float *)realloc(w->cv, (size_t)nc * sizeof(float));
    if (cv) w->cv = cv;
    if (!cb || !ck || !cv) return 0;
    w->ccap = nc;
    return 1;
}

/* Exact replay of the collected candidates: v = x_0, then v += x_m for m = 1 .. M-1 per candidate (main's fp32
 * order), segment-major over the candidates (one row at a time: few TLB / cache misses); keep iff v >= thr. */
static int s0k_replay(vn_s0k_ws *w, const float *const *rows_blk, const int64_t *boffs_blk, int32_t M, int32_t q0,
                      const int32_t *c0_lo_v, const int32_t *c0_step_v, int32_t c1_start, int32_t c1_inc, int32_t c2,
                      int32_t c3, float thr, vn_surv_vec *sv, const vn_bank_tile *bank) {
    const int64_t n = w->ncand;
    w->ncand = 0;
    if (n == 0) return 1;
    float *v = w->cv;
    const int32_t *cb = w->cb;
    const int64_t *ck = w->ck;
    for (int32_t m = 1; m < 5 && m < M; m++)
        for (int64_t c = 0; c < n; c++) {
            const size_t o = (size_t)cb[c] * (size_t)M + (size_t)m;
            __builtin_prefetch(rows_blk[o] + boffs_blk[o] + ck[c] * q0, 0, 3);
        }
    for (int64_t c = 0; c < n; c++) {
        const size_t o = (size_t)cb[c] * (size_t)M;
        v[c] = rows_blk[o][boffs_blk[o] + ck[c] * q0];
    }
    for (int32_t m = 1; m < M; m++) {
        if (m + 4 < M)   /* the powers of segment m + 4 are fetched while segment m is added */
            for (int64_t c = 0; c < n; c++) {
                const size_t o = (size_t)cb[c] * (size_t)M + (size_t)(m + 4);
                __builtin_prefetch(rows_blk[o] + boffs_blk[o] + ck[c] * q0, 0, 3);
            }
        for (int64_t c = 0; c < n; c++) {
            const size_t o = (size_t)cb[c] * (size_t)M + (size_t)m;
            v[c] += rows_blk[o][boffs_blk[o] + ck[c] * q0];
        }
    }
    for (int64_t c = 0; c < n; c++)
        if (v[c] >= thr) {
            const int b = cb[c];
            if (!s0k_emit(sv, bank, c0_lo_v[b] + (int32_t)ck[c] * c0_step_v[b], c1_start + b * c1_inc, c2, c3, v[c])) return 0;
        }
    return 1;
}

int vn_s0k_task(vn_s0k_ws *w, const vn_s0k_opts *o, const vn_s0k_screen *sc, const vn_s0k_qcopy *qc,
                const float *const *rows_blk, const int64_t *boffs_blk, int32_t M_act, int32_t nb,
                const int64_t *klo_v, const int64_t *khi_v, const int64_t *koff_v, int64_t k_end_max,
                int64_t row_len, int32_t q0, const int32_t *c0_lo_v, const int32_t *c0_step_v, int32_t c1_start,
                int32_t c1_inc, int32_t c2, int32_t c3, float thr, vn_surv_vec *sv, const vn_bank_tile *bank) {
    const int32_t M = M_act;
    if (!w || !qc || !qc->data || !sc->ok || q0 < 1 || q0 != qc->q0 || nb > S0K_NB || M != w->M || M != qc->M ||
        row_len != qc->row_len)
        return -1;
    w->ncand = 0;
    S0K_T0();
    s0k_quant_fn f_quant;
    s0k_add_fn f_add;
    s0k_leaf_fn f_leaf;
    s0k_lines_fn f_lines;
    s0k_run_fn f_run;
    s0k_fns(o->isa, &f_quant, &f_add, &f_leaf, &f_lines, &f_run);
    (void)f_quant;
    (void)f_add;
    (void)f_leaf;
    /* K: 4 (quads) on q0 = 1; on q0 = 2, 3 the residues split the keys (little sharing): screen only (K = 1) */
    int K = o->K > 0 ? o->K : (q0 == 1 ? 4 : 1);
    if (K == 4 && M < 4) K = 2;

    /* --- task plan (independent of the chunk) --- */
    int li[S0K_NB], nl = 0;
    for (int b = 0; b < nb; b++)
        if (khi_v[b] > klo_v[b]) li[nl++] = b;
    if (nl == 0) return 1;
    int64_t *base = w->base;
    /* line b, segment m, relative position r reads template k = klo_b + r - koff_b, element boffs + k q0, i.e. code
     * index base + r of the residue sub-row rho = boffs mod q0, base = floor(boffs / q0) + klo_b - koff_b */
    for (int i = 0; i < nl; i++) {
        int b = li[i];
        const int64_t sh = klo_v[b] - koff_v[b];
        for (int32_t m = 0; m < M; m++) {
            int64_t bo = boffs_blk[(size_t)b * M + m], fl = bo / q0;
            if (bo - fl * q0 < 0) fl--;
            base[(size_t)i * M + m] = fl + sh;
            w->rho[(size_t)i * M + m] = (uint8_t)(bo - fl * q0);
        }
    }
    for (int32_t m = 0; m < M; m++) {
        const uint16_t **ur = w->urow + (size_t)m * S0K_NB;
        const float *rr[S0K_NB];
        int n = 0;
        int64_t mn = INT64_MAX, mx = INT64_MIN;
        int rh[S0K_NB];
        size_t rix[S0K_NB];
        int64_t rmin[S0K_NB], rmax[S0K_NB];
        for (int i = 0; i < nl; i++) {
            const float *r = rows_blk[(size_t)li[i] * M + m];
            const int rho = w->rho[(size_t)i * M + m];
            int64_t off = base[(size_t)i * M + m];
            if (off < mn) mn = off;
            if (off > mx) mx = off;
            int t = i ? w->ub[(size_t)(i - 1) * M + m] : 0;
            if (t >= n || rr[t] != r || rh[t] != rho) {
                t = 0;
                while (t < n && (rr[t] != r || rh[t] != rho)) t++;
            }
            if (t == n) {
                const uint16_t *qr = s0k_qrow(qc, m, r, rho, &rix[n]);
                if (!qr) { S0K_ADD(13, 1); return -1; }
                rr[n] = r;
                rh[n] = rho;
                ur[n] = qr;
                rmin[n] = off;
                rmax[n] = off;
                n++;
            }
            if (off < rmin[t]) rmin[t] = off;
            if (off > rmax[t]) rmax[t] = off;
            w->ub[(size_t)i * M + m] = (uint8_t)t;
        }
        if (mx - mn > S0K_SPAN_MAX) { S0K_ADD(14, 1); return -1; }   /* tracks too far apart for the node buffers */
        w->nu[m] = (uint8_t)n;
        /* codes this task reads from each distinct row: [min base, max base + k_end_max + S0K_F + 32) (see coverage) */
        for (int t = 0; t < n; t++) s0k_qensure(qc, rix[t], rmin[t], rmax[t] + k_end_max + S0K_F + 32);
    }
    const int32_t nh = M / 2, nqd = M / 4;
    if (K >= 2) {
        for (int32_t j = 0; j < nh; j++) {
            uint8_t *ka = w->p_a + (size_t)j * S0K_NB, *kb = w->p_b + (size_t)j * S0K_NB;
            int64_t *kd = w->p_d + (size_t)j * S0K_NB, *kmin = w->p_min + (size_t)j * S0K_NB, *kmax = w->p_max + (size_t)j * S0K_NB;
            uint8_t n = 0;
            for (int i = 0; i < nl; i++) {
                const int64_t *bi = base + (size_t)i * M;
                int t = s0k_key(ka, kb, kd, kmin, kmax, &n, w->ub[(size_t)i * M + 2 * j], w->ub[(size_t)i * M + 2 * j + 1],
                                bi[2 * j + 1] - bi[2 * j], bi[2 * j], i ? w->pk[(size_t)(i - 1) * nh + j] : -1);
                w->pk[(size_t)i * nh + j] = (uint8_t)t;
            }
            w->np[j] = n;
        }
    }
    if (K == 4) {
        for (int32_t q = 0; q < nqd; q++) {
            uint8_t *ka = w->q_a + (size_t)q * S0K_NB, *kb = w->q_b + (size_t)q * S0K_NB;
            int64_t *kd = w->q_d + (size_t)q * S0K_NB, *kmin = w->q_min + (size_t)q * S0K_NB, *kmax = w->q_max + (size_t)q * S0K_NB;
            uint8_t n = 0;
            for (int i = 0; i < nl; i++) {
                const int64_t *bi = base + (size_t)i * M;
                int t = s0k_key(ka, kb, kd, kmin, kmax, &n, w->pk[(size_t)i * nh + 2 * q], w->pk[(size_t)i * nh + 2 * q + 1],
                                bi[4 * q + 2] - bi[4 * q], bi[4 * q], i ? w->qk[(size_t)(i - 1) * nqd + q] : -1);
                w->qk[(size_t)i * nqd + q] = (uint8_t)t;
            }
            w->nq[q] = n;
        }
    }
    /* --- build program of the task (pointers at chunk offset kt = 0; code-row reads move with kt) ---
     * Groups: quads (K = 4), then pairs (K >= 2), then a single segment.  Every group key gets a node slot (packed,
     * width round32(key span + S0K_F) + 32 slack codes); the pairs of a quad live in the transient slots tmp.
     * Coverage: a key's node spans [min_t + kt, max_t + kt + S0K_F) (min / max over the key's lines of the group's
     * first-segment offset), rounded up to 32 codes.  The child read at x + d for the second half is inside the
     * child's live range for every x a line reads (the key's lines are among the child's lines and x + d is their
     * offset there); entries past a node's live range (up to 31 codes, inside the slot's slack) only feed parent
     * entries past the parent's live range, which no line reads.  Code rows are addressed by element index; a chunk
     * reads elements within S0K_F + S0K_SPAN_MAX + 31 of an element of a valid lane, i.e. inside the S0K_PAD zero
     * codes around the row.  Prefetches of the next chunk may touch up to S0K_F codes further, still inside the pad. */
    int32_t G = 0;
    int64_t pool = 0;
    for (int32_t m = 0; m < M;) {
        int32_t s = (K == 4 && m + 4 <= 4 * nqd) ? 4 : ((K >= 2 && m + 2 <= 2 * nh) ? 2 : 1);
        w->gm[G] = m;
        w->gs[G] = s;
        int nkeys = (s == 4) ? w->nq[m / 4] : ((s == 2) ? w->np[m / 2] : 0);
        for (int t = 0; t < nkeys; t++) {
            int64_t span;
            if (s == 4) span = w->q_max[(size_t)(m / 4) * S0K_NB + t] - w->q_min[(size_t)(m / 4) * S0K_NB + t];
            else if (s == 2) span = w->p_max[(size_t)(m / 2) * S0K_NB + t] - w->p_min[(size_t)(m / 2) * S0K_NB + t];
            else span = S0K_SPAN_MAX;
            pool += s0k_round32(span + S0K_F) + 32;
        }
        G++;
        m += s;
    }
    if (!s0k_reserve(w, pool)) return 0;
    uint16_t *const NP = w->nodes, *const TB = w->tmp;
    int nop = 0, npf = 0;
    int64_t off = 0;
    for (int32_t g = 0; g < G; g++) {
        const int32_t m = w->gm[g], s = w->gs[g];
        if (s == 1) {
            /* single segment: the lines read the code rows directly (kt added in the line pass); the next chunk's
               range of each distinct row is prefetched */
            const uint16_t *const *ur = w->urow + (size_t)m * S0K_NB;
            int64_t umin[S0K_NB], umax[S0K_NB];
            for (int t = 0; t < w->nu[m]; t++) { umin[t] = INT64_MAX; umax[t] = INT64_MIN; }
            for (int i = 0; i < nl; i++) {
                int t = w->ub[(size_t)i * M + m];
                int64_t o2 = base[(size_t)i * M + m];
                if (o2 < umin[t]) umin[t] = o2;
                if (o2 > umax[t]) umax[t] = o2;
            }
            for (int t = 0; t < w->nu[m]; t++) {
                w->pfp[npf] = ur[t] + umin[t] + S0K_F;
                w->pfw[npf++] = s0k_round32(umax[t] - umin[t] + S0K_F);
            }
            w->gleaf[g] = 1;
            for (int i = 0; i < nl; i++)
                w->src[(size_t)i * G + g] = ur[w->ub[(size_t)i * M + m]] + base[(size_t)i * M + m];
            continue;
        }
        w->gleaf[g] = 0;
        int64_t psl[S0K_NB];
        for (int pp = 0; pp < s / 2; pp++) {
            const int32_t j = m / 2 + pp;
            const size_t o2 = (size_t)j * S0K_NB;
            const uint16_t *const *ura = w->urow + (size_t)(2 * j) * S0K_NB, *const *urb = w->urow + (size_t)(2 * j + 1) * S0K_NB;
            for (int t = 0; t < w->np[j]; t++) {
                const int64_t lo = w->p_min[o2 + t], d = w->p_d[o2 + t];
                const int32_t wd = s0k_round32(w->p_max[o2 + t] - lo + S0K_F);
                uint16_t *dst;
                if (s == 2) { psl[t] = off; dst = NP + off; off += wd + 32; }
                else dst = TB + (size_t)(pp * S0K_NB + t) * S0K_W;
                w->ops[nop++] = (s0k_op){ura[w->p_a[o2 + t]] + lo, urb[w->p_b[o2 + t]] + (lo + d), dst, wd, 1};
            }
        }
        if (s == 2) {
            const int32_t j = m / 2;
            for (int i = 0; i < nl; i++) {
                int t = w->pk[(size_t)i * nh + j];
                w->src[(size_t)i * G + g] = NP + psl[t] + (base[(size_t)i * M + m] - w->p_min[(size_t)j * S0K_NB + t]);
            }
        } else {
            const int32_t q = m / 4;
            const size_t o4 = (size_t)q * S0K_NB, oa = (size_t)(2 * q) * S0K_NB, ob = (size_t)(2 * q + 1) * S0K_NB;
            int64_t qsl[S0K_NB];
            for (int t = 0; t < w->nq[q]; t++) {
                const int64_t lo = w->q_min[o4 + t], d = w->q_d[o4 + t];
                const int32_t wd = s0k_round32(w->q_max[o4 + t] - lo + S0K_F);
                const int ia = w->q_a[o4 + t], ib = w->q_b[o4 + t];
                qsl[t] = off;
                w->ops[nop++] = (s0k_op){TB + (size_t)ia * S0K_W + (lo - w->p_min[oa + ia]),
                                         TB + (size_t)(S0K_NB + ib) * S0K_W + (lo + d - w->p_min[ob + ib]), NP + off, wd, 0};
                off += wd + 32;
            }
            for (int i = 0; i < nl; i++) {
                int t = w->qk[(size_t)i * nqd + q];
                w->src[(size_t)i * G + g] = NP + qsl[t] + (base[(size_t)i * M + m] - w->q_min[o4 + t]);
            }
        }
    }
    S0K_ADD(0, 1);
    S0K_ADD(1, nl);
    {
        int64_t tp = 0;
        for (int i = 0; i < nl; i++) tp += khi_v[li[i]] - klo_v[li[i]];
        S0K_ADD(7, tp);
    }
    S0K_TS(8);

    const int32_t C = sc->C;
    for (int64_t kt = 0; kt < k_end_max; kt += S0K_F) {
        int any = 0;   /* a chunk is built only if some line has a valid lane in it (coverage above) */
        for (int i = 0; i < nl && !any; i++) {
            int b = li[i];
            any = (koff_v[b] < kt + S0K_F && koff_v[b] + (khi_v[b] - klo_v[b]) > kt);
        }
        if (!any) continue;
        S0K_ADD(2, 1);
        S0K_ADD(12, nop);
        f_run(w->ops, nop, kt);
        S0K_TS(9);
        for (int t = 0; t < npf; t++)
            for (int32_t x = 0; x < w->pfw[t]; x += 32) __builtin_prefetch(w->pfp[t] + kt + x, 0, 2);
        f_lines(nl, G, w->src, w->gleaf, kt, C, w->masks);
        S0K_TS(10);
        /* exact replay of the candidates, in main's fp32 order */
        for (int i = 0; i < nl; i++) {
            const int b = li[i];
            const int64_t ilen = khi_v[b] - klo_v[b];
            int64_t l0 = koff_v[b] - kt, l1 = koff_v[b] + ilen - kt;
            if (l0 < 0) l0 = 0;
            if (l1 > S0K_F) l1 = S0K_F;
            const uint32_t *mk = w->masks + (size_t)i * (S0K_F / 32);
            for (int64_t lb = l0 & ~(int64_t)31; lb < l1; lb += 32) {
                uint32_t msk = mk[lb / 32];
                if (__builtin_expect(msk == 0, 1)) continue;
                if (lb < l0) msk &= ~0u << (l0 - lb);
                if (l1 - lb < 32) msk &= (1u << (l1 - lb)) - 1u;
                while (msk) {
                    const int64_t l = lb + __builtin_ctz(msk);
                    msk &= msk - 1u;
                    S0K_ADD(6, 1);
                    if (w->ncand == w->ccap && !s0k_cand_grow(w)) return 0;
                    w->cb[w->ncand] = b;
                    w->ck[w->ncand] = klo_v[b] + (kt + l - koff_v[b]);
                    w->ncand++;
                }
            }
        }
        S0K_TS(11);
        if (w->ncand >= 4096 && !s0k_replay(w, rows_blk, boffs_blk, M, q0, c0_lo_v, c0_step_v, c1_start, c1_inc, c2, c3, thr, sv, bank))
            return 0;
    }
    if (!s0k_replay(w, rows_blk, boffs_blk, M, q0, c0_lo_v, c0_step_v, c1_start, c1_inc, c2, c3, thr, sv, bank)) return 0;
    S0K_TS(11);
    return 1;
}

/* ===============================================================================================================
 * 8-bit screen tier on the L2-resident slab cache (q0 = 2, 3; EXACT / bit-identical).
 *
 * Guard proof (general positive fp32 scale A):
 *   q8(x) = 255 if !(fl(A x) < 255.0f) [covers A x >= 255, NaN, +inf]; else floor(fl(A x)) if fl(A x) > 0; else 0.
 *   Suppose main's left-to-right fp32 sum S_f >= thr > 0, and A in [1e-20, 1e20].
 *   - If some x_m has q8(x_m) = 255:
 *       * u8_acc = 1: saturating uint8 sum is 255 >= C -> candidate.
 *       * u8_acc = 0: the slab's has_sat flag is 1 -> task falls back to exact fp32 kernel -> miss-free.
 *   - Otherwise every x_m is finite with fl(A x_m) < 255.0f (so x_m < 256/A, no partial-sum overflow).
 *     For x_m > 0: if A x_m >= 2^-126 then fl(A x_m) >= (1 - u) A x_m and q8(x_m) + 1 > fl(A x_m), so
 *     (1 - u) A x_m < q8(x_m) + 1; if A x_m < 2^-126 then (1 - u) A x_m < 1 <= q8(x_m) + 1.
 *     For x_m <= 0: 0 < q8(x_m) + 1. Summing over m = 0..M-1: (1 - u) A P < sum q8(x_m) + M.
 *     By Higham eq. 4.4: P >= thr / (1 + g), g = (M - 1) u / (1 - (M - 1) u), u = 2^-24.
 *     Thus sum q8(x_m) > (1 - u) A thr / (1 + g) - M >= C -> candidate.
 *   Every candidate is replayed in main's exact fp32 left-to-right order and kept iff v >= thr.
 * ============================================================================================================= */
static inline uint8_t q8_one(float x, float A, int *sat) {
    float y = x * A;
    if (!(y < 255.0f)) { *sat = 1; return 255; }
    return (y > 0.0f) ? (uint8_t)y : (uint8_t)0;
}

int vn_q8_screen_make(float thr, int32_t M, int32_t impl, int32_t variant, int use_avx2, int use_avx512,
                      vn_q8_screen *sc) {
    memset(sc, 0, sizeof *sc);
    (void)variant;
    if (impl == VN_S0K_REF_IMPL_ID) return 0;
    const char *es = getenv("VERNIER_S0K");
    if (es && es[0] == '0') return 0;
    const char *eq = getenv("VERNIER_S0K_Q8");
    if (eq && eq[0] == '0') return 0;
    if (!(thr > 0.0f) || !(thr <= FLT_MAX) || M < 2 || M > 2048) return 0;

    int want_u8 = 0;
    if (eq && (eq[0] == '8' || (eq[0] == 'u' && eq[1] == '8' && eq[2] != '1'))) want_u8 = 1;
    else if (eq && (eq[0] == '1' || (eq[0] == 'u' && eq[1] == '1') || (eq[0] == 'u' && eq[1] == '8' && eq[2] == '1')))
        want_u8 = 0;

    double u = ldexp(1.0, -24), g = (double)(M - 1) * u;
    g = g / (1.0 - g);

    double A_d;
    int32_t Cmax;
    if (want_u8) {
        A_d = ((254.0 + (double)M) * (1.0 + g) / ((1.0 - u) * (double)thr)) * (1.0 + 1.0e-6);
        Cmax = 255;
    } else {
        /* Target saturation at ~10 * (thr / M) (e.g. 2F >= 50-65 -> P(sat) ~ 1e-10..1e-13 on chi2_4 noise) */
        A_d = 25.5 * (double)M / (double)thr;
        if (A_d * (double)thr > 60000.0) A_d = 60000.0 / (double)thr;
        Cmax = 65535;
    }
    if (!(A_d >= 1.0e-20 && A_d <= 1.0e20)) return 0;
    float A = (float)A_d;
    if (!(A > 0.0f) || !(A <= 1.0e20f)) return 0;

    double T = ((1.0 - u) * (double)A * (double)thr / (1.0 + g)) * (1.0 - 1.0e-12);
    double Cd = floor(T) - (double)M;
    if (Cd > (double)Cmax) Cd = (double)Cmax;
    if (Cd < 1.0) return 0;

    int32_t isa = VN_S0K_ISA_SCALAR;
#if VN_COMB_AVX2
    if (use_avx2) isa = VN_S0K_ISA_AVX2;
#if S0K_HAVE_512
    if (use_avx2 && use_avx512) {
        __builtin_cpu_init();
        if (__builtin_cpu_supports("avx512bw")) isa = VN_S0K_ISA_AVX512BW;
    }
#else
    (void)use_avx512;
#endif
#else
    (void)use_avx2;
    (void)use_avx512;
#endif
    const char *ei = getenv("VERNIER_S0K_ISA");
    if (ei && ei[0] == 's') isa = VN_S0K_ISA_SCALAR;
    if (ei && ei[0] == 'a' && isa > VN_S0K_ISA_AVX2) isa = VN_S0K_ISA_AVX2;

    sc->A = A;
    sc->C = (int32_t)Cd;
    sc->u8_acc = want_u8;
    sc->isa = isa;
    sc->ok = 1;
    return 1;
}

static int q8_deint_sc(const float *src, uint8_t *d0, uint8_t *d1, uint8_t *d2, int64_t n_full, int32_t rem,
                       int32_t q0, float A) {
    int sat = 0;
    int64_t j = 0;
    if (q0 == 3) {
        for (; j < n_full; j++) {
            d0[j] = q8_one(src[3 * j], A, &sat);
            d1[j] = q8_one(src[3 * j + 1], A, &sat);
            d2[j] = q8_one(src[3 * j + 2], A, &sat);
        }
        if (rem) {
            d0[j] = q8_one(src[3 * j], A, &sat);
            d1[j] = (rem > 1) ? q8_one(src[3 * j + 1], A, &sat) : 0;
            d2[j] = 0;
            j++;
        }
    } else {
        for (; j < n_full; j++) {
            d0[j] = q8_one(src[2 * j], A, &sat);
            d1[j] = q8_one(src[2 * j + 1], A, &sat);
        }
        if (rem) {
            d0[j] = q8_one(src[2 * j], A, &sat);
            d1[j] = 0;
            j++;
        }
    }
    memset(d0 + j, 0, 64);
    memset(d1 + j, 0, 64);
    if (d2) memset(d2 + j, 0, 64);
    return sat;
}

#if VN_COMB_AVX2
static inline __m128i q8_pack8_avx2(__m256 vf, __m256 vA, __m256 v255, __m256 vz, __m256i v255i, __m256i *sat_acc) {
    /* min(y, 255) maps y >= 255, +inf AND NaN -> 255; max(., 0) maps negatives / -inf -> 0 */
    __m256 c = _mm256_max_ps(_mm256_min_ps(_mm256_mul_ps(vf, vA), v255), vz);
    __m256i qi = _mm256_cvttps_epi32(c);
    *sat_acc = _mm256_or_si256(*sat_acc, _mm256_cmpeq_epi32(qi, v255i));
    __m128i lo = _mm256_castsi256_si128(qi);
    __m128i hi = _mm256_extracti128_si256(qi, 1);
    __m128i p16 = _mm_packus_epi32(lo, hi);
    return _mm_packus_epi16(p16, p16);
}

static int q8_deint_avx2(const float *src, uint8_t *d0, uint8_t *d1, uint8_t *d2, int64_t n_full, int32_t rem,
                         int32_t q0, float A) {
    const __m256 vA = _mm256_set1_ps(A), v255 = _mm256_set1_ps(255.0f), vz = _mm256_setzero_ps();
    const __m256i v255i = _mm256_set1_epi32(255);
    __m256i sat_acc = _mm256_setzero_si256();
    int sat = 0;
    int64_t j = 0;
    if (q0 == 3) {
        const __m256i p0 = _mm256_setr_epi32(0, 3, 6, 1, 4, 7, 2, 5);
        const __m256i p1 = _mm256_setr_epi32(1, 4, 7, 2, 5, 0, 3, 6);
        const __m256i p2 = _mm256_setr_epi32(2, 5, 0, 3, 6, 1, 4, 7);
        for (; j + 8 <= n_full; j += 8) {
            __m256 v0 = _mm256_loadu_ps(src + 3 * j);
            __m256 v1 = _mm256_loadu_ps(src + 3 * j + 8);
            __m256 v2 = _mm256_loadu_ps(src + 3 * j + 16);
            __m256 r0 = _mm256_permutevar8x32_ps(_mm256_blend_ps(_mm256_blend_ps(v0, v1, 0x92), v2, 0x24), p0);
            __m256 r1 = _mm256_permutevar8x32_ps(_mm256_blend_ps(_mm256_blend_ps(v0, v1, 0x24), v2, 0x49), p1);
            __m256 r2 = _mm256_permutevar8x32_ps(_mm256_blend_ps(_mm256_blend_ps(v0, v1, 0x49), v2, 0x92), p2);
            _mm_storel_epi64((__m128i *)(d0 + j), q8_pack8_avx2(r0, vA, v255, vz, v255i, &sat_acc));
            _mm_storel_epi64((__m128i *)(d1 + j), q8_pack8_avx2(r1, vA, v255, vz, v255i, &sat_acc));
            _mm_storel_epi64((__m128i *)(d2 + j), q8_pack8_avx2(r2, vA, v255, vz, v255i, &sat_acc));
        }
        for (; j < n_full; j++) {
            d0[j] = q8_one(src[3 * j], A, &sat);
            d1[j] = q8_one(src[3 * j + 1], A, &sat);
            d2[j] = q8_one(src[3 * j + 2], A, &sat);
        }
        if (rem) {
            d0[j] = q8_one(src[3 * j], A, &sat);
            d1[j] = (rem > 1) ? q8_one(src[3 * j + 1], A, &sat) : 0;
            d2[j] = 0;
            j++;
        }
    } else {
        const __m256i pe = _mm256_setr_epi32(0, 1, 4, 5, 2, 3, 6, 7);
        for (; j + 8 <= n_full; j += 8) {
            __m256 v0 = _mm256_loadu_ps(src + 2 * j);
            __m256 v1 = _mm256_loadu_ps(src + 2 * j + 8);
            __m256 r0 = _mm256_permutevar8x32_ps(_mm256_shuffle_ps(v0, v1, 0x88), pe);
            __m256 r1 = _mm256_permutevar8x32_ps(_mm256_shuffle_ps(v0, v1, 0xDD), pe);
            _mm_storel_epi64((__m128i *)(d0 + j), q8_pack8_avx2(r0, vA, v255, vz, v255i, &sat_acc));
            _mm_storel_epi64((__m128i *)(d1 + j), q8_pack8_avx2(r1, vA, v255, vz, v255i, &sat_acc));
        }
        for (; j < n_full; j++) {
            d0[j] = q8_one(src[2 * j], A, &sat);
            d1[j] = q8_one(src[2 * j + 1], A, &sat);
        }
        if (rem) {
            d0[j] = q8_one(src[2 * j], A, &sat);
            d1[j] = 0;
            j++;
        }
    }
    if (!_mm256_testz_si256(sat_acc, sat_acc)) sat = 1;
    memset(d0 + j, 0, 64);
    memset(d1 + j, 0, 64);
    if (d2) memset(d2 + j, 0, 64);
    return sat;
}

#if S0K_HAVE_512
S0K_T512 static int q8_deint_512(const float *src, uint8_t *d0, uint8_t *d1, uint8_t *d2, int64_t n_full, int32_t rem,
                                 int32_t q0, float A) {
    const __m512 vA = _mm512_set1_ps(A), v255 = _mm512_set1_ps(255.0f), vz = _mm512_setzero_ps();
    uint32_t sat_mask = 0;
    int sat = 0;
    int64_t j = 0;
    if (q0 == 3) {
        const __m128i m0a = _mm_setr_epi8(0, 3, 6, 9, 12, 15, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1);
        const __m128i m0b = _mm_setr_epi8(-1, -1, -1, -1, -1, -1, 2, 5, 8, 11, 14, -1, -1, -1, -1, -1);
        const __m128i m0c = _mm_setr_epi8(-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 4, 7, 10, 13);
        const __m128i m1a = _mm_setr_epi8(1, 4, 7, 10, 13, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1);
        const __m128i m1b = _mm_setr_epi8(-1, -1, -1, -1, -1, 0, 3, 6, 9, 12, 15, -1, -1, -1, -1, -1);
        const __m128i m1c = _mm_setr_epi8(-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 2, 5, 8, 11, 14);
        const __m128i m2a = _mm_setr_epi8(2, 5, 8, 11, 14, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1);
        const __m128i m2b = _mm_setr_epi8(-1, -1, -1, -1, -1, 1, 4, 7, 10, 13, -1, -1, -1, -1, -1, -1);
        const __m128i m2c = _mm_setr_epi8(-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 3, 6, 9, 12, 15);
        for (; j + 16 <= n_full; j += 16) {
            __m512 y0 = _mm512_mul_ps(_mm512_loadu_ps(src + 3 * j), vA);
            __m512 y1 = _mm512_mul_ps(_mm512_loadu_ps(src + 3 * j + 16), vA);
            __m512 y2 = _mm512_mul_ps(_mm512_loadu_ps(src + 3 * j + 32), vA);
            sat_mask |= (uint32_t)_mm512_cmp_ps_mask(y0, v255, _CMP_NLT_UQ);
            sat_mask |= (uint32_t)_mm512_cmp_ps_mask(y1, v255, _CMP_NLT_UQ);
            sat_mask |= (uint32_t)_mm512_cmp_ps_mask(y2, v255, _CMP_NLT_UQ);
            __m128i b0 = _mm512_cvtepi32_epi8(_mm512_cvttps_epi32(_mm512_max_ps(_mm512_min_ps(y0, v255), vz)));
            __m128i b1 = _mm512_cvtepi32_epi8(_mm512_cvttps_epi32(_mm512_max_ps(_mm512_min_ps(y1, v255), vz)));
            __m128i b2 = _mm512_cvtepi32_epi8(_mm512_cvttps_epi32(_mm512_max_ps(_mm512_min_ps(y2, v255), vz)));
            __m128i r0 = _mm_or_si128(_mm_or_si128(_mm_shuffle_epi8(b0, m0a), _mm_shuffle_epi8(b1, m0b)), _mm_shuffle_epi8(b2, m0c));
            __m128i r1 = _mm_or_si128(_mm_or_si128(_mm_shuffle_epi8(b0, m1a), _mm_shuffle_epi8(b1, m1b)), _mm_shuffle_epi8(b2, m1c));
            __m128i r2 = _mm_or_si128(_mm_or_si128(_mm_shuffle_epi8(b0, m2a), _mm_shuffle_epi8(b1, m2b)), _mm_shuffle_epi8(b2, m2c));
            _mm_storeu_si128((__m128i *)(d0 + j), r0);
            _mm_storeu_si128((__m128i *)(d1 + j), r1);
            _mm_storeu_si128((__m128i *)(d2 + j), r2);
        }
        for (; j < n_full; j++) {
            d0[j] = q8_one(src[3 * j], A, &sat);
            d1[j] = q8_one(src[3 * j + 1], A, &sat);
            d2[j] = q8_one(src[3 * j + 2], A, &sat);
        }
        if (rem) {
            d0[j] = q8_one(src[3 * j], A, &sat);
            d1[j] = (rem > 1) ? q8_one(src[3 * j + 1], A, &sat) : 0;
            d2[j] = 0;
            j++;
        }
    } else {
        const __m128i pe = _mm_setr_epi8(0, 2, 4, 6, 8, 10, 12, 14, -1, -1, -1, -1, -1, -1, -1, -1);
        const __m128i po = _mm_setr_epi8(1, 3, 5, 7, 9, 11, 13, 15, -1, -1, -1, -1, -1, -1, -1, -1);
        for (; j + 16 <= n_full; j += 16) {
            __m512 y0 = _mm512_mul_ps(_mm512_loadu_ps(src + 2 * j), vA);
            __m512 y1 = _mm512_mul_ps(_mm512_loadu_ps(src + 2 * j + 16), vA);
            sat_mask |= (uint32_t)_mm512_cmp_ps_mask(y0, v255, _CMP_NLT_UQ);
            sat_mask |= (uint32_t)_mm512_cmp_ps_mask(y1, v255, _CMP_NLT_UQ);
            __m128i b0 = _mm512_cvtepi32_epi8(_mm512_cvttps_epi32(_mm512_max_ps(_mm512_min_ps(y0, v255), vz)));
            __m128i b1 = _mm512_cvtepi32_epi8(_mm512_cvttps_epi32(_mm512_max_ps(_mm512_min_ps(y1, v255), vz)));
            _mm_storeu_si128((__m128i *)(d0 + j), _mm_unpacklo_epi64(_mm_shuffle_epi8(b0, pe), _mm_shuffle_epi8(b1, pe)));
            _mm_storeu_si128((__m128i *)(d1 + j), _mm_unpacklo_epi64(_mm_shuffle_epi8(b0, po), _mm_shuffle_epi8(b1, po)));
        }
        for (; j < n_full; j++) {
            d0[j] = q8_one(src[2 * j], A, &sat);
            d1[j] = q8_one(src[2 * j + 1], A, &sat);
        }
        if (rem) {
            d0[j] = q8_one(src[2 * j], A, &sat);
            d1[j] = 0;
            j++;
        }
    }
    if (sat_mask) sat = 1;
    memset(d0 + j, 0, 64);
    memset(d1 + j, 0, 64);
    if (d2) memset(d2 + j, 0, 64);
    return sat;
}
#endif
#endif

int vn_q8_deint_q23(const float *src, uint8_t *d0, uint8_t *d1, uint8_t *d2, int64_t n_full, int32_t rem,
                    int32_t q0, float A, int32_t isa) {
#if VN_COMB_AVX2
#if S0K_HAVE_512
    if (isa == VN_S0K_ISA_AVX512BW) return q8_deint_512(src, d0, d1, d2, n_full, rem, q0, A);
#endif
    if (isa >= VN_S0K_ISA_AVX2) return q8_deint_avx2(src, d0, d1, d2, n_full, rem, q0, A);
#else
    (void)isa;
#endif
    return q8_deint_sc(src, d0, d1, d2, n_full, rem, q0, A);
}

void vn_q8_cand_free(vn_q8_cand *c) {
    if (!c) return;
    free(c->cb); free(c->ck); free(c->cv);
    memset(c, 0, sizeof *c);
}

static int q8_cand_grow(vn_q8_cand *c) {
    int64_t nc = c->cap ? 2 * c->cap : 4096;
    int32_t *cb = (int32_t *)realloc(c->cb, (size_t)nc * sizeof(int32_t));
    if (cb) c->cb = cb;
    int64_t *ck = (int64_t *)realloc(c->ck, (size_t)nc * sizeof(int64_t));
    if (ck) c->ck = ck;
    float *cv = (float *)realloc(c->cv, (size_t)nc * sizeof(float));
    if (cv) c->cv = cv;
    if (!cb || !ck || !cv) return 0;
    c->cap = nc;
    return 1;
}

static inline int q8_push_mask32(vn_q8_cand *cand, int b, int64_t k_base, uint32_t msk) {
    while (msk) {
        int l = __builtin_ctz(msk);
        msk &= msk - 1u;
        if (cand->n == cand->cap && !q8_cand_grow(cand)) return 0;
        cand->cb[cand->n] = b;
        cand->ck[cand->n] = k_base + l;
        cand->n++;
    }
    return 1;
}

static inline int q8_push_mask64(vn_q8_cand *cand, int b, int64_t k_base, uint64_t msk) {
    while (msk) {
        int l = __builtin_ctzll(msk);
        msk &= msk - 1ull;
        if (cand->n == cand->cap && !q8_cand_grow(cand)) return 0;
        cand->cb[cand->n] = b;
        cand->ck[cand->n] = k_base + l;
        cand->n++;
    }
    return 1;
}

int vn_q8_replay(vn_q8_cand *cand, const float *const *rows_blk, const int64_t *boffs_blk, int32_t M, int32_t q0,
                 const int32_t *c0_lo_v, const int32_t *c0_step_v, int32_t c1_start, int32_t c1_inc, int32_t c2,
                 int32_t c3, float thr, vn_surv_vec *sv, const vn_bank_tile *bank) {
    const int64_t n = cand->n;
    cand->n = 0;
    if (n == 0) return 1;
    float *v = cand->cv;
    const int32_t *cb = cand->cb;
    const int64_t *ck = cand->ck;
    for (int32_t m = 1; m < 5 && m < M; m++)
        for (int64_t c = 0; c < n; c++) {
            const size_t o = (size_t)cb[c] * (size_t)M + (size_t)m;
            __builtin_prefetch(rows_blk[o] + boffs_blk[o] + ck[c] * (int64_t)q0, 0, 3);
        }
    for (int64_t c = 0; c < n; c++) {
        const size_t o = (size_t)cb[c] * (size_t)M;
        v[c] = rows_blk[o][boffs_blk[o] + ck[c] * (int64_t)q0];
    }
    for (int32_t m = 1; m < M; m++) {
        if (m + 4 < M)
            for (int64_t c = 0; c < n; c++) {
                const size_t o = (size_t)cb[c] * (size_t)M + (size_t)(m + 4);
                __builtin_prefetch(rows_blk[o] + boffs_blk[o] + ck[c] * (int64_t)q0, 0, 3);
            }
        for (int64_t c = 0; c < n; c++) {
            const size_t o = (size_t)cb[c] * (size_t)M + (size_t)m;
            v[c] += rows_blk[o][boffs_blk[o] + ck[c] * (int64_t)q0];
        }
    }
    for (int64_t c = 0; c < n; c++)
        if (v[c] >= thr) {
            const int b = cb[c];
            if (!s0k_emit(sv, bank, c0_lo_v[b] + (int32_t)ck[c] * c0_step_v[b], c1_start + b * c1_inc, c2, c3, v[c]))
                return 0;
        }
    return 1;
}

static int q8_line_sc(vn_q8_cand *cand, const uint8_t *const *rp, int32_t M, int b, int64_t ka, int64_t off,
                      int32_t tl, int32_t C, int32_t u8_acc) {
    const uint32_t sat_lim = u8_acc ? 255u : 65535u;
    for (int32_t j = 0; j < tl; j++) {
        uint32_t acc = rp[0][off + j];
        for (int32_t m = 1; m < M; m++) {
            acc += rp[m][off + j];
            if (acc > sat_lim) acc = sat_lim;
        }
        if (acc >= (uint32_t)C) {
            if (cand->n == cand->cap && !q8_cand_grow(cand)) return 0;
            cand->cb[cand->n] = b;
            cand->ck[cand->n] = ka + j;
            cand->n++;
        }
    }
    return 1;
}

#if VN_COMB_AVX2
static int q8_line_u816_avx2(vn_q8_cand *cand, const uint8_t *const *rp, int32_t M, int b, int64_t ka, int64_t off,
                             int32_t tl, int32_t C) {
    const __m256i vC = _mm256_set1_epi16((short)(uint16_t)C);
    int32_t j = 0;
    for (; j + 64 <= tl; j += 64) {
        const uint8_t *p0 = rp[0] + off + j;
        __m256i a0 = _mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i *)p0));
        __m256i a1 = _mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i *)(p0 + 16)));
        __m256i a2 = _mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i *)(p0 + 32)));
        __m256i a3 = _mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i *)(p0 + 48)));
        for (int32_t m = 1; m < M; m++) {
            const uint8_t *p = rp[m] + off + j;
            a0 = _mm256_adds_epu16(a0, _mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i *)p)));
            a1 = _mm256_adds_epu16(a1, _mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i *)(p + 16))));
            a2 = _mm256_adds_epu16(a2, _mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i *)(p + 32))));
            a3 = _mm256_adds_epu16(a3, _mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i *)(p + 48))));
        }
        uint32_t m0 = s0k_ge16_avx2(a0, vC) | (s0k_ge16_avx2(a1, vC) << 16);
        uint32_t m1 = s0k_ge16_avx2(a2, vC) | (s0k_ge16_avx2(a3, vC) << 16);
        if (__builtin_expect(m0 != 0, 0) && !q8_push_mask32(cand, b, ka + j, m0)) return 0;
        if (__builtin_expect(m1 != 0, 0) && !q8_push_mask32(cand, b, ka + j + 32, m1)) return 0;
    }
    for (; j < tl; j += 16) {
        __m256i a0 = _mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i *)(rp[0] + off + j)));
        for (int32_t m = 1; m < M; m++)
            a0 = _mm256_adds_epu16(a0, _mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i *)(rp[m] + off + j))));
        uint32_t m0 = s0k_ge16_avx2(a0, vC);
        int32_t rem = tl - j;
        if (rem < 16) m0 &= (1u << rem) - 1u;
        if (__builtin_expect(m0 != 0, 0) && !q8_push_mask32(cand, b, ka + j, m0)) return 0;
    }
    return 1;
}

static int q8_line_u88_avx2(vn_q8_cand *cand, const uint8_t *const *rp, int32_t M, int b, int64_t ka, int64_t off,
                            int32_t tl, int32_t C) {
    const __m256i vC = _mm256_set1_epi8((char)(uint8_t)C);
    int32_t j = 0;
    for (; j + 128 <= tl; j += 128) {
        const uint8_t *p0 = rp[0] + off + j;
        __m256i a0 = _mm256_loadu_si256((const __m256i *)p0);
        __m256i a1 = _mm256_loadu_si256((const __m256i *)(p0 + 32));
        __m256i a2 = _mm256_loadu_si256((const __m256i *)(p0 + 64));
        __m256i a3 = _mm256_loadu_si256((const __m256i *)(p0 + 96));
        for (int32_t m = 1; m < M; m++) {
            const uint8_t *p = rp[m] + off + j;
            a0 = _mm256_adds_epu8(a0, _mm256_loadu_si256((const __m256i *)p));
            a1 = _mm256_adds_epu8(a1, _mm256_loadu_si256((const __m256i *)(p + 32)));
            a2 = _mm256_adds_epu8(a2, _mm256_loadu_si256((const __m256i *)(p + 64)));
            a3 = _mm256_adds_epu8(a3, _mm256_loadu_si256((const __m256i *)(p + 96)));
        }
        uint32_t m0 = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_max_epu8(a0, vC), a0));
        uint32_t m1 = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_max_epu8(a1, vC), a1));
        uint32_t m2 = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_max_epu8(a2, vC), a2));
        uint32_t m3 = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_max_epu8(a3, vC), a3));
        if (__builtin_expect((m0 | m1 | m2 | m3) != 0, 0)) {
            if (m0 && !q8_push_mask32(cand, b, ka + j, m0)) return 0;
            if (m1 && !q8_push_mask32(cand, b, ka + j + 32, m1)) return 0;
            if (m2 && !q8_push_mask32(cand, b, ka + j + 64, m2)) return 0;
            if (m3 && !q8_push_mask32(cand, b, ka + j + 96, m3)) return 0;
        }
    }
    for (; j < tl; j += 32) {
        __m256i a0 = _mm256_loadu_si256((const __m256i *)(rp[0] + off + j));
        for (int32_t m = 1; m < M; m++)
            a0 = _mm256_adds_epu8(a0, _mm256_loadu_si256((const __m256i *)(rp[m] + off + j)));
        uint32_t m0 = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_max_epu8(a0, vC), a0));
        int32_t rem = tl - j;
        if (rem < 32) m0 &= (1u << rem) - 1u;
        if (__builtin_expect(m0 != 0, 0) && !q8_push_mask32(cand, b, ka + j, m0)) return 0;
    }
    return 1;
}

#if S0K_HAVE_512
S0K_T512 static int q8_line_u816_512(vn_q8_cand *cand, const uint8_t *const *rp, int32_t M, int b, int64_t ka,
                                     int64_t off, int32_t tl, int32_t C) {
    const __m512i vC = _mm512_set1_epi16((short)(uint16_t)C);
    int32_t j = 0;
    for (; j + 128 <= tl; j += 128) {
        const uint8_t *p0 = rp[0] + off + j;
        __m512i a0 = _mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i *)p0));
        __m512i a1 = _mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i *)(p0 + 32)));
        __m512i a2 = _mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i *)(p0 + 64)));
        __m512i a3 = _mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i *)(p0 + 96)));
        for (int32_t m = 1; m < M; m++) {
            const uint8_t *p = rp[m] + off + j;
            a0 = _mm512_adds_epu16(a0, _mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i *)p)));
            a1 = _mm512_adds_epu16(a1, _mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i *)(p + 32))));
            a2 = _mm512_adds_epu16(a2, _mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i *)(p + 64))));
            a3 = _mm512_adds_epu16(a3, _mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i *)(p + 96))));
        }
        uint32_t m0 = (uint32_t)_mm512_cmpge_epu16_mask(a0, vC);
        uint32_t m1 = (uint32_t)_mm512_cmpge_epu16_mask(a1, vC);
        uint32_t m2 = (uint32_t)_mm512_cmpge_epu16_mask(a2, vC);
        uint32_t m3 = (uint32_t)_mm512_cmpge_epu16_mask(a3, vC);
        if (__builtin_expect((m0 | m1 | m2 | m3) != 0, 0)) {
            if (m0 && !q8_push_mask32(cand, b, ka + j, m0)) return 0;
            if (m1 && !q8_push_mask32(cand, b, ka + j + 32, m1)) return 0;
            if (m2 && !q8_push_mask32(cand, b, ka + j + 64, m2)) return 0;
            if (m3 && !q8_push_mask32(cand, b, ka + j + 96, m3)) return 0;
        }
    }
    for (; j < tl; j += 32) {
        __m512i a0 = _mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i *)(rp[0] + off + j)));
        for (int32_t m = 1; m < M; m++)
            a0 = _mm512_adds_epu16(a0, _mm512_cvtepu8_epi16(_mm256_loadu_si256((const __m256i *)(rp[m] + off + j))));
        uint32_t m0 = (uint32_t)_mm512_cmpge_epu16_mask(a0, vC);
        int32_t rem = tl - j;
        if (rem < 32) m0 &= (1u << rem) - 1u;
        if (__builtin_expect(m0 != 0, 0) && !q8_push_mask32(cand, b, ka + j, m0)) return 0;
    }
    return 1;
}

S0K_T512 static int q8_line_u88_512(vn_q8_cand *cand, const uint8_t *const *rp, int32_t M, int b, int64_t ka,
                                    int64_t off, int32_t tl, int32_t C) {
    const __m512i vC = _mm512_set1_epi8((char)(uint8_t)C);
    int32_t j = 0;
    for (; j + 256 <= tl; j += 256) {
        const uint8_t *p0 = rp[0] + off + j;
        __m512i a0 = _mm512_loadu_si512((const void *)p0);
        __m512i a1 = _mm512_loadu_si512((const void *)(p0 + 64));
        __m512i a2 = _mm512_loadu_si512((const void *)(p0 + 128));
        __m512i a3 = _mm512_loadu_si512((const void *)(p0 + 192));
        for (int32_t m = 1; m < M; m++) {
            const uint8_t *p = rp[m] + off + j;
            a0 = _mm512_adds_epu8(a0, _mm512_loadu_si512((const void *)p));
            a1 = _mm512_adds_epu8(a1, _mm512_loadu_si512((const void *)(p + 64)));
            a2 = _mm512_adds_epu8(a2, _mm512_loadu_si512((const void *)(p + 128)));
            a3 = _mm512_adds_epu8(a3, _mm512_loadu_si512((const void *)(p + 192)));
        }
        uint64_t m0 = (uint64_t)_mm512_cmpge_epu8_mask(a0, vC);
        uint64_t m1 = (uint64_t)_mm512_cmpge_epu8_mask(a1, vC);
        uint64_t m2 = (uint64_t)_mm512_cmpge_epu8_mask(a2, vC);
        uint64_t m3 = (uint64_t)_mm512_cmpge_epu8_mask(a3, vC);
        if (__builtin_expect((m0 | m1 | m2 | m3) != 0, 0)) {
            if (m0 && !q8_push_mask64(cand, b, ka + j, m0)) return 0;
            if (m1 && !q8_push_mask64(cand, b, ka + j + 64, m1)) return 0;
            if (m2 && !q8_push_mask64(cand, b, ka + j + 128, m2)) return 0;
            if (m3 && !q8_push_mask64(cand, b, ka + j + 192, m3)) return 0;
        }
    }
    for (; j < tl; j += 64) {
        __m512i a0 = _mm512_loadu_si512((const void *)(rp[0] + off + j));
        for (int32_t m = 1; m < M; m++)
            a0 = _mm512_adds_epu8(a0, _mm512_loadu_si512((const void *)(rp[m] + off + j)));
        uint64_t m0 = (uint64_t)_mm512_cmpge_epu8_mask(a0, vC);
        int32_t rem = tl - j;
        if (rem < 64) m0 &= (1ull << rem) - 1ull;
        if (__builtin_expect(m0 != 0, 0) && !q8_push_mask64(cand, b, ka + j, m0)) return 0;
    }
    return 1;
}
#endif
#endif

int vn_q8_tile_screen(vn_q8_cand *cand, const vn_q8_screen *sc, const uint8_t *const *q8_ptrs, int32_t M_act,
                      int32_t n_act, const int *b_idx, const int64_t *ka_v, const int64_t *off_v,
                      const int32_t *tlen_v, const float *const *rows_blk, const int64_t *boffs_blk, int32_t q0,
                      const int32_t *c0_lo_v, const int32_t *c0_step_v, int32_t c1_start, int32_t c1_inc,
                      int32_t c2, int32_t c3, float thr, vn_surv_vec *sv, const vn_bank_tile *bank) {
    for (int32_t i = 0; i < n_act; i++) {
        const int b = b_idx[i];
        const uint8_t *const *rp = q8_ptrs + (size_t)b * (size_t)M_act;
        int ok = 1;
#if VN_COMB_AVX2
#if S0K_HAVE_512
        if (sc->isa == VN_S0K_ISA_AVX512BW)
            ok = sc->u8_acc ? q8_line_u88_512(cand, rp, M_act, b, ka_v[i], off_v[i], tlen_v[i], sc->C)
                            : q8_line_u816_512(cand, rp, M_act, b, ka_v[i], off_v[i], tlen_v[i], sc->C);
        else
#endif
        if (sc->isa == VN_S0K_ISA_AVX2)
            ok = sc->u8_acc ? q8_line_u88_avx2(cand, rp, M_act, b, ka_v[i], off_v[i], tlen_v[i], sc->C)
                            : q8_line_u816_avx2(cand, rp, M_act, b, ka_v[i], off_v[i], tlen_v[i], sc->C);
        else
#endif
            ok = q8_line_sc(cand, rp, M_act, b, ka_v[i], off_v[i], tlen_v[i], sc->C, sc->u8_acc);
        if (!ok) return 0;
        if (cand->n >= 4096 &&
            !vn_q8_replay(cand, rows_blk, boffs_blk, M_act, q0, c0_lo_v, c0_step_v, c1_start, c1_inc, c2, c3, thr, sv, bank))
            return 0;
    }
    return 1;
}
