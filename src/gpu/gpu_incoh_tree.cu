/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_incoh_tree.cu -- CUDA implementation of INCOH_TREE (`cuda_fdmt`: FDMT, MC-FDMT, CS-FDMT, Lever 6 + 8a).
 *
 * Exact fp32-tolerance twin of src/combine/incoh_tree.c:
 *  - L2-cache-sized frequency tiling (bufA + bufB + SL <= 12 MiB -> L2-resident butterflies on modern GPUs)
 *  - Zero per-chunk H2D metadata copies: d_segs uploaded once per strip with scalar k0_off; closed-form
 *    paired root scan kernel when !use_col && n_sub == 1 (zero h_rrows H2D!)
 *  - Radix-4 (2-level fused) butterflies (`k_tree_lvl12_direct` + `k_tree_butterfly2`): bit-identical to
 *    two radix-2 levels `(B0+B1)+(B2+B3)`, halving kernel launches and intermediate L2/DRAM traffic
 *  - Single-pass register-fused `L_tree == 2` leaf-to-survivor fast path (`k_tree_L2_fused_scan`)
 *  - Warp-aggregated survivor compaction (`__ballot_sync` + single warp `atomicAdd`), automatic overflow retry
 *  - Full support for L_tree = 0..15, G_inc >= 1, M_s = 0..3 (CS-FDMT with dynamic qH wraps), gaps,
 *    multi-column sp, and vn_bank_column box/tile clamping.
 */
#include <cuda_runtime.h>
#include <cuda_fp16.h>
#include <cub/device/device_radix_sort.cuh>

#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "gpu_internal.h"

extern "C" {
#include "../combine/combine_internal.h"
}

/* ---- compact GPU descriptors ------------------------------------------------------------------------------------ */
typedef struct {
    int64_t row_base; /* offset into sp->data (in floats), or -1 if inactive/padded */
    int64_t base_off; /* bin offset at k0 == 0, local x == halo_L (actual index = base_off + k0_off + x) */
} vn_gtree_seg_t;

typedef struct {
    int32_t c0_start;
    int32_t c1;
    int32_t c2;
    int32_t scan_len;
    int64_t a_off; /* float offset into SL slab */
    int64_t b_off; /* float offset into SR slab */
} vn_gtree_root_row_t;

typedef struct {
    int32_t c0;
    int32_t c1;
    int32_t c2;
    int32_t c3;
    float stat;
} vn_gtree_surv_t;


__global__ void k_tree_pack_sort_keys32(const vn_gtree_surv_t *__restrict__ surv, int32_t n,
                                        int32_t lo0, int32_t lo1, int32_t lo2, int32_t lo3,
                                        int32_t sh0, int32_t sh1, int32_t sh2,
                                        uint32_t *__restrict__ keys_out, float *__restrict__ vals_out) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= n) return;
    vn_gtree_surv_t s = surv[i];
    uint32_t k = ((uint32_t)(s.c0 - lo0) << sh0) |
                 ((uint32_t)(s.c1 - lo1) << sh1) |
                 ((uint32_t)(s.c2 - lo2) << sh2) |
                 (uint32_t)(s.c3 - lo3);
    keys_out[i] = k;
    vals_out[i] = s.stat;
}

__global__ void k_tree_pack_sort_keys(const vn_gtree_surv_t *__restrict__ surv, int32_t n,
                                      int32_t lo0, int32_t lo1, int32_t lo2, int32_t lo3,
                                      int32_t sh0, int32_t sh1, int32_t sh2,
                                      uint64_t *__restrict__ keys_out, float *__restrict__ vals_out) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= n) return;
    vn_gtree_surv_t s = surv[i];
    uint64_t k = ((uint64_t)(uint32_t)(s.c0 - lo0) << sh0) |
                 ((uint64_t)(uint32_t)(s.c1 - lo1) << sh1) |
                 ((uint64_t)(uint32_t)(s.c2 - lo2) << sh2) |
                 (uint64_t)(uint32_t)(s.c3 - lo3);
    keys_out[i] = k;
    vals_out[i] = s.stat;
}

static int32_t ceil_log2_i64(int64_t n) {
    if (n <= 1) return 0;
    int32_t b = 0;
    int64_t v = n - 1;
    while (v > 0) { v >>= 1; b++; }
    return b;
}

/* ---- host helper: launch one Brady subtree of depth L_sub stopping at stop_level using radix-8/4/2 stages ------- */

typedef struct {
    int32_t q_strip, d_lo, d_hi, c1_base;
} gtree_strip_t;

typedef struct {
    int32_t c2_start, c2_mid, n_sub;
    int32_t m_ints[7];
} gtree_layer_t;


/* ---- fp32 EXACT instantiation ----------------------------------------------------------------------------------- */
namespace gtree_f32 {
using gtree_t = float;
static constexpr int GTREE_FP16 = 0;
static constexpr float GTREE_OOB_VAL = 0.0f;
__device__ __forceinline__ float gtree_ldg(const float *p) { return __ldg(p); }
__device__ __forceinline__ float gtree_from_f32(float v) { return v; }
#include "gpu_incoh_tree_impl.cuh"
} /* namespace gtree_f32 */

/* ---- centred fp16 storage + fp32 accumulator APPROXIMATE instantiation (prec.h R4/R5) --------------------------- */
namespace gtree_f16 {
using gtree_t = __half;
static constexpr int GTREE_FP16 = 1;
static constexpr float GTREE_OOB_VAL = -VN_GPU_FP16_CENTRE;
__device__ __forceinline__ float gtree_ldg(const __half *p) { return __half2float(__ldg(p)); }
__device__ __forceinline__ __half gtree_from_f32(float v) {
    if (v > VN_GPU_FP16_MAX) v = VN_GPU_FP16_MAX;
    else if (v < VN_GPU_FP16_MIN) v = VN_GPU_FP16_MIN;
    return __float2half_rn(v);
}
#include "gpu_incoh_tree_impl.cuh"
} /* namespace gtree_f16 */

/* ---- public internal entry point: vn_gpu_incoh_tree_full -------------------------------------------------------- */
extern "C" vn_status vn_gpu_incoh_tree_full(const vn_combine_spec *spec, const vn_segspectra *sp,
                                            const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                                            const vn_select_spec *sel, vn_arena *arena, vn_survivors *out,
                                            vn_counters *cnt) {
    if (vn_gpu_should_use_fp16_combine(spec, sp)) {
        return gtree_f16::run(spec, sp, bank, box, tile, sel, arena, out, cnt);
    }
    return gtree_f32::run(spec, sp, bank, box, tile, sel, arena, out, cnt);
}
