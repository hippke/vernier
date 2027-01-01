/* SPDX-License-Identifier: GPL-3.0-or-later */
/* s0k: exact uint16 screen + shared K = 2 / 4 partial sums for INCOH_DIRECT integer-stride line tasks
 * (internal header; see incoh_s0k.c for the method and the soundness proof). */
#ifndef VN_INCOH_S0K_H
#define VN_INCOH_S0K_H

#include "combine_internal.h"

/* Implementation ids (src/core/impl.c, python/vernier/impls.py): s0k is the DEFAULT kernel of the sc_bcc stage 0 at
 * frequency stride q0 = 1 (INCOH_DIRECT variant bcc, impl "default"); impl "s0k" names it explicitly (also q0 = 2, 3,
 * where the screen-only path loses to the fp32 slab cache under full-machine memory load), impl "ref" keeps the
 * previous kernels. VERNIER_S0K=0 / =1 overrides (any variant and stride). */
#define VN_S0K_IMPL_ID 2
#define VN_S0K_REF_IMPL_ID 1

/* Max lines per task (c1 block cap of vn_incoh_direct_full when s0k is on). */
#define VN_S0K_NB_MAX 64

#define VN_S0K_ISA_SCALAR 0
#define VN_S0K_ISA_AVX2 1
#define VN_S0K_ISA_AVX512BW 2

/* Screen parameters of one stage call: codes q(x) = floor(A x) saturated to 65535 (A = 2^e), pass iff the
 * saturating code sum >= C. ok = 0: the screen has no power (thr <= 0, not finite, or C < 1): use the main path. */
typedef struct {
    float A;
    int32_t C;
    int32_t ok;
} vn_s0k_screen;

int vn_s0k_screen_make(float thr, int32_t M, vn_s0k_screen *sc);

/* Per call options: on (default on bcc, impl or VERNIER_S0K), ISA, K (1 = screen only, 2 = pairs, 4 = quads, 0 = per stride:
 * 4 on q0 = 1, 1 on q0 = 2, 3; VERNIER_S0K_K overrides). */
typedef struct {
    int32_t on, isa, K;
    int32_t by_default;   /* on only through the default rule: q0 = 1 strides only (vn_incoh_direct_full) */
} vn_s0k_opts;

void vn_s0k_opts_resolve(int32_t impl, int32_t variant, int use_avx2, int use_avx512, vn_s0k_opts *o);

/* uint16 code copy of the stage rows (active segment m, fd column c; q0 residue sub-rows each) with S0K_PAD zero
 * codes on both sides; blocks are filled lazily (thread-safe) by vn_s0k_task. */
typedef struct {
    uint16_t *data;
    uint8_t *state;          /* per (row, block): 0 empty, 1 filling, 2 ready */
    int64_t rstride, pad, row_len, nblk;
    int32_t q0, M, n_col, isa;
    float A;
    size_t sp_stride;
    const float *const *seg_base;
} vn_s0k_qcopy;

int64_t vn_s0k_qcopy_bytes(int32_t M, int32_t n_col, int64_t row_len, int32_t q0);
int vn_s0k_qcopy_alloc(vn_s0k_qcopy *qc, const float *const *seg_base, int32_t M, int32_t n_col, size_t sp_stride,
                       int64_t row_len, int32_t q0, float A, int32_t isa);
void vn_s0k_qcopy_free(vn_s0k_qcopy *qc);

typedef struct vn_s0k_ws vn_s0k_ws;
vn_s0k_ws *vn_s0k_ws_new(int32_t M);
void vn_s0k_ws_free(vn_s0k_ws *ws);

/* One task of the L2-tiled integer-stride path of vn_incoh_direct_full (nb <= 16 lines of one (c1 block, c2, c3),
 * interior template ranges [klo_v[b], khi_v[b]) aligned at relative positions koff_v[b]; fringes are done by the
 * caller). Emits exactly the survivors the main kernels emit (same templates, same fp32 statistics).
 * Returns 1 (done), 0 (out of memory) or -1 (task shape not handled: the caller runs the main kernels). */
int vn_s0k_task(vn_s0k_ws *ws, const vn_s0k_opts *o, const vn_s0k_screen *sc, const vn_s0k_qcopy *qc,
                const float *const *rows_blk, const int64_t *boffs_blk, int32_t M_act, int32_t nb, const int64_t *klo_v, const int64_t *khi_v,
                const int64_t *koff_v, int64_t k_end_max, int64_t row_len, int32_t q0, const int32_t *c0_lo_v,
                const int32_t *c0_step_v, int32_t c1_start, int32_t c1_inc, int32_t c2, int32_t c3, float thr,
                vn_surv_vec *sv, const vn_bank_tile *bank);

/* VERNIER_S0K_DIGEST=1: stderr digest of a stage call's survivors (bit-identity checks). */
void vn_s0k_digest(const vn_survivors *out, int on);

/* Per-phase counters of a -DS0K_PROF build (stderr; no-op otherwise). */
void vn_s0k_prof_dump(void);

/* ---------------------------------------------------------------------------------------------------------------
 * 8-bit screen tier on the L2-resident slab cache (q0 = 2, 3; EXACT / bit-identical with fp32 replay).
 * Codes q8(x) = floor(A x) saturated to 255 in a private-L2 uint8 slab (<= 768 KiB/thread, 4x smaller than the
 * fp32 slab, zero global code-copy RAM). Modes: u8_acc = 0 (uint16 saturating accumulators, 32 lanes AVX-512BW,
 * per-slab saturation flag falls back to exact fp32 if any bin >= 255/A or NaN/+inf) and u8_acc = 1 (uint8
 * saturating accumulators, 64 lanes AVX-512BW, inherently saturation-safe).
 * ------------------------------------------------------------------------------------------------------------- */
typedef struct {
    float A;
    int32_t C;
    int32_t u8_acc;   /* 0: u8 codes + u16 sat accum; 1: u8 codes + u8 sat accum */
    int32_t isa;      /* VN_S0K_ISA_SCALAR / AVX2 / AVX512BW */
    int32_t ok;
} vn_q8_screen;

int vn_q8_screen_make(float thr, int32_t M, int32_t impl, int32_t variant, int use_avx2, int use_avx512,
                      vn_q8_screen *sc);

/* De-interleave + quantize fp32 strided row [0, n_full * q0 + rem) into uint8 sub-rows d0, d1 [, d2],
 * zero-padding 64 bytes past the end of each sub-row. Returns 1 if any element saturated (>= 255 / NaN / +inf). */
int vn_q8_deint_q23(const float *src, uint8_t *d0, uint8_t *d1, uint8_t *d2, int64_t n_full, int32_t rem,
                    int32_t q0, float A, int32_t isa);

typedef struct {
    int32_t *cb;
    int64_t *ck;
    float *cv;
    int64_t n, cap;
} vn_q8_cand;

void vn_q8_cand_free(vn_q8_cand *c);

/* Screen one chunk across n_act lines using uint8 slab pointers (q8_ptrs[b*M + m] points to line b's klo_v[b]
 * element in the slab; off_v[i] = ka_v[i] - klo_v[b] >= 0) and collect/replay candidates. Returns 1 on success,
 * 0 on OOM. */
int vn_q8_tile_screen(vn_q8_cand *cand, const vn_q8_screen *sc, const uint8_t *const *q8_ptrs, int32_t M_act,
                      int32_t n_act, const int *b_idx, const int64_t *ka_v, const int64_t *off_v,
                      const int32_t *tlen_v, const float *const *rows_blk, const int64_t *boffs_blk, int32_t q0,
                      const int32_t *c0_lo_v, const int32_t *c0_step_v, int32_t c1_start, int32_t c1_inc,
                      int32_t c2, int32_t c3, float thr, vn_surv_vec *sv, const vn_bank_tile *bank);

int vn_q8_replay(vn_q8_cand *cand, const float *const *rows_blk, const int64_t *boffs_blk, int32_t M_act, int32_t q0,
                 const int32_t *c0_lo_v, const int32_t *c0_step_v, int32_t c1_start, int32_t c1_inc, int32_t c2,
                 int32_t c3, float thr, vn_surv_vec *sv, const vn_bank_tile *bank);

#endif
