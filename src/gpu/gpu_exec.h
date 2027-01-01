/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_exec.h -- Whole-tile and multi-tile GPU executor module.
 *
 * Provides a device-resident execution path for whole tiles:
 *  - Plan eligibility check: selected automatically when every stage (spectra + combiner) has a CUDA impl;
 *  - Band series uploaded once per tile (or generated on GPU via pipelined WLS);
 *  - Spectra -> combine -> select stay on the device across stages (no host round-trips except survivors),
 *    with immediate stage-local VRAM eviction after each spectrum's last_stage;
 *  - Pinned staging buffers + 2 CUDA streams overlapping next tile's upload with current tile's compute;
 *  - Multi-tile batching for small tiles;
 *  - 4 GB VRAM budget enforcement & tile sizing estimator;
 *  - Exact transfer-time vs compute-time telemetry (CUDA events + wall-clock).
 */
#ifndef VN_GPU_EXEC_H
#define VN_GPU_EXEC_H

#include <stddef.h>
#include <stdint.h>

#include "vernier.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Execution modes (env VERNIER_GPU_EXEC=0|1|2 or vn_gpu_exec_set_mode):
 *  0 = kernel-by-kernel GPU (resident_mode=0: host<->device per kernel, baseline "before")
 *  1 = legacy single-tile resident exec.c path
 *  2 = whole-tile GPU executor (default: device-resident stages, 2-stream overlap, batching)
 */
enum {
    VN_GPU_EXEC_KERNEL_BY_KERNEL = 0,
    VN_GPU_EXEC_SINGLE_RESIDENT  = 1,
    VN_GPU_EXEC_WHOLE_TILE       = 2
};

/* Device VRAM tile sizing estimate & batch recommendation for one tile of a plan. */
typedef struct vn_gpu_vram_est {
    size_t sft_bytes;          /* raw SFT input slice per tile (all detectors) */
    size_t bs_bytes;           /* device-resident bandseries (re + im + weight + valid) */
    size_t peak_spectra_bytes; /* peak simultaneous live spectra across stages */
    size_t scratch_bytes;      /* cuFFT workspace + kernel scratch allowance */
    size_t total_peak_bytes;   /* estimated peak VRAM for one tile */
    size_t budget_bytes;       /* active VRAM budget (live free - 256 MiB headroom, optional VERNIER_GPU_BUDGET_MB) */
    int32_t fits_budget;       /* 1 if total_peak_bytes <= budget_bytes */
    int32_t can_double_buffer; /* 1 if 2-stream double-buffered SFT/bs slots fit */
    int32_t recommended_batch; /* multi-tile batch size B in [1..8] for small tiles */
    int32_t _pad;
    double recommended_df_hz;  /* tile_df_hz recommended to fit under budget (0 if already fits) */
    double recommended_dfd;    /* tile_dfd recommended if fd-tiling is needed (0 if not needed) */
} vn_gpu_vram_est;

/* Execution & transfer-time telemetry recorded per vn_gpu_execute_tile / vn_gpu_execute_tiles call. */
typedef struct vn_gpu_exec_stats {
    int64_t n_tiles;
    int32_t mode;
    int32_t batch_size;
    int32_t double_buffered;
    int32_t n_stage_evictions;
    double wall_ms;          /* total end-to-end wall time */
    double prep_ms;          /* prep (WLS or host upload) wall time */
    double spectra_ms;       /* spectra GPU stage wall time */
    double combine_ms;       /* combine (full + list) stage wall time */
    double select_ms;        /* select + sort stage wall time */
    double children_ms;      /* children enumeration + clipping wall time */
    double h2d_ms;           /* raw CUDA-event H2D DMA time */
    double d2h_ms;           /* raw CUDA-event D2H DMA time */
    double exposed_xfer_ms;  /* non-overlapped (exposed) transfer time on critical path */
    double compute_ms;       /* GPU compute time (excluding exposed H2D/D2H) */
    uint64_t h2d_bytes;      /* total host -> device bytes transferred */
    uint64_t d2h_bytes;      /* total device -> host bytes transferred */
    size_t vram_peak_bytes;  /* peak tracked VRAM during run */
    size_t vram_budget_bytes;/* active VRAM budget (<= 4 GB) */
} vn_gpu_exec_stats;

/* Runtime mode selection (default: VN_GPU_EXEC_WHOLE_TILE = 2, overridable via VERNIER_GPU_EXEC). */
void vn_gpu_exec_set_mode(int mode);
int vn_gpu_exec_get_mode(void);

/* Internal: returns 1 while the GPU executor is computing a strictly device-only spectrum (no host backing needed). */
int vn_gpu_exec_device_only_alloc(void);
void vn_gpu_exec_set_device_only_alloc(int on);

/* Returns 1 iff CUDA is available and EVERY used spectra provider and EVERY stage combiner has a CUDA impl. */
int vn_gpu_plan_eligible(const vn_plan *p);

/* Estimate per-tile VRAM usage, 4 GB budget compliance, batch size, and tile sizing recommendation. */
vn_status vn_gpu_plan_tile_vram_est(const vn_plan *p, const vn_data *d, int64_t tile, vn_gpu_vram_est *out);

/* Copy telemetry from the most recent vn_gpu_execute_tile / vn_gpu_execute_tiles / kernel-by-kernel run. */
void vn_gpu_exec_last_stats(vn_gpu_exec_stats *out);
void vn_gpu_exec_record_stats(const vn_gpu_exec_stats *st);

/* Execute a single tile through the whole-tile GPU executor (called from exec.c dispatch hook). */
vn_status vn_gpu_execute_tile(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                              vn_tile_result **out);

/* Execute a single tile through the whole-tile GPU executor with optional W2 injections. */
vn_status vn_gpu_execute_tile_w2(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                                 const void *w2_ptr, vn_tile_result **out);

/* Execute a single tile in kernel-by-kernel GPU mode (mode=0) with exact byte-for-byte unpinned PCIe
 * D2H/H2D round-trips at every kernel boundary and hardware CUDA-event timing (fits under 16 GB RLIMIT_AS). */
vn_status vn_gpu_execute_tile_kbk(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                                  vn_tile_result **out);
vn_status vn_gpu_execute_tile_kbk_w2(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                                     const void *w2_ptr, vn_tile_result **out);

/* Mixed / fallback GPU session helpers for exec.c (ineligible plans or W2 prep_cache_dir with backend=GPU). */
struct vn_x_dev_ops;
vn_status vn_gpu_mixed_begin(int kbk_mode, const struct vn_x_dev_ops **ops_out, void **ctx_out);
void vn_gpu_mixed_end(void *ctx);
int vn_gpu_is_active_backend(void);
/* Sorts and de-duplicates merged children survivors on the device (exec.c merge_stashes; src/gpu/gpu_select.cu).
 * VN_ENOTIMPL (unchanged) if the device cannot (key spans > 64 bits), VN_EBACKEND without CUDA. */
vn_status vn_gpu_survivors_sort_dedup(vn_survivors *s, vn_arena *scratch);

/* Execute multiple tiles through the pipelined 2-stream + batched GPU executor.
 * `outs` must hold `n_tiles` pointers; on error any already-allocated results are freed and outs zeroed. */
vn_status vn_gpu_execute_tiles(const vn_plan *p, const vn_data *d, const int64_t *tiles, int64_t n_tiles,
                               const vn_exec_opts *opts, vn_tile_result **outs, vn_gpu_exec_stats *stats_out);

/* Release the GPU executor's persistent multi-tile caches (pinned staging, timing cache, events). */
void vn_gpu_exec_cleanup(void);

#ifdef __cplusplus
}
#endif

#endif /* VN_GPU_EXEC_H */
