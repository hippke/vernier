/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * vernier/prec.h -- precision rules of the Vernier engine.
 *
 * Every rule below is enforced by a test (tests/unit, tests/t0).
 *
 *  R1  GPS times, reference times, timing tables (SSB delay, its derivative, a(t), b(t)) and every phase referenced
 *      to the span or to refTime are fp64 (vn_gps_t, vn_phase64_t). fp32 has an ULP of 128 s at 1.4e9 s.
 *  R2  Segment-centred times t - t_mid and phases inside one segment may be fp32 (vn_tseg_t) only while the phase
 *      stays below VN_FP32_PHASE_MAX_CYCLES cycles; the plan decoder checks this per stage and otherwise switches the
 *      provider to fp64 phases (or returns VN_ERANGE when the provider has no fp64 path).
 *  R3  SFT bins are rescaled to unit noise in fp64 on ingress, before any fp32 squaring, median or FFT
 *      (|X|^2 ~ 1e-44 underflows to denormals). Worker threads run with FTZ/DAZ on (vn_prec_thread_init).
 *  R4  Band series and spectra are complex64 / fp32. bf16 FFTs are forbidden; fp16 storage is reserved for a future
 *      GPU backend and then only centred (2F - 4).
 *  R5  Semicoherent and tree accumulators are fp32 (vn_acc_t). Any accumulator below fp32 requires centred sums in
 *      pairwise or tree order.
 *  R6  Phase recurrences (COH_SEGCOMB cubic midpoint recurrence) keep fp64 state with fp32 increments and are
 *      re-anchored at every segment.
 *  R7  Statistics are compared with thresholds as  stat >= x * (1 - VN_THRESH_GUARD)  (VN_PASSES); the twin adds the
 *      same guard to q_k, so rounding can only add survivors, never lose them.
 *  R8  No -ffast-math (no reassociation, no flush of the certified side): compiling with it is an error.
 *  R9  Buffers are 64-byte aligned (VN_ALIGN); fp32 spectrum rows are padded to multiples of VN_ROW_PAD_FLOATS.
 */
#ifndef VERNIER_PREC_H
#define VERNIER_PREC_H

#include <stdint.h>

#if defined(__FAST_MATH__)
#error "Vernier must not be compiled with -ffast-math (prec.h rule R8)"
#endif

/* R1: fp64 quantities. */
typedef double vn_gps_t;      /* absolute GPS time [s] */
typedef double vn_phase64_t;  /* span- or refTime-referenced phase [cycles] */
/* R2: fp32 only for segment-centred quantities. */
typedef float vn_tseg_t;      /* t - t_mid of the segment [s] */
/* R5: accumulators. */
typedef float vn_acc_t;
/* R4: complex64 sample (interleaved re, im; layout-compatible with fftwf_complex and float _Complex). */
typedef struct { float re, im; } vn_cf32;

/* R2: fp32 keeps 0.01-cycle accuracy up to ~6e4 cycles; 4e4 leaves margin. */
#define VN_FP32_PHASE_MAX_CYCLES 4.0e4
/* R7: relative guard on threshold compares. */
#define VN_THRESH_GUARD 1.0e-6f
#define VN_PASSES(stat, x) ((stat) >= (x) * (1.0f - VN_THRESH_GUARD))
/* R9 */
#define VN_ALIGN 64
#define VN_ROW_PAD_FLOATS 16
#define VN_ROUND_UP(n, m) ((((n) + (m) - 1) / (m)) * (m))

/* R3: FTZ/DAZ on for the calling thread. Call once at the start of every worker thread (the executor does this
 * inside each OpenMP region). Only the speed of denormal handling changes: inputs are rescaled (R3), so no value
 * that matters is denormal. Public C entry points must save/restore the caller's MXCSR with vn_prec_save /
 * vn_prec_restore so FTZ/DAZ never leaks back into Python or caller code. */
#if defined(__SSE__) || defined(__x86_64__)
#include <xmmintrin.h>
static inline unsigned int vn_prec_save(void) {
    return _mm_getcsr();
}
static inline void vn_prec_restore(unsigned int csr) {
    _mm_setcsr(csr);
}
static inline void vn_prec_thread_init(void) {
    _mm_setcsr(_mm_getcsr() | 0x8040u); /* FTZ (bit 15) | DAZ (bit 6) */
}
#else
static inline unsigned int vn_prec_save(void) { return 0u; }
static inline void vn_prec_restore(unsigned int csr) { (void)csr; }
static inline void vn_prec_thread_init(void) {}
#endif

#endif /* VERNIER_PREC_H */
