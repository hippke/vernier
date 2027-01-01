/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_select.cu -- CUDA implementation of select/caps primitives:
 *   1. Warp-aggregated threshold compaction (`vn_gpu_compact_threshold`): __ballot_sync + single
 *      warp atomicAdd saturating GDDR7 read bandwidth.
 *   2. 4096-bin Radix Histogram Top-K selection (`vn_gpu_topk_hist`): 2-pass O(N) bandwidth-bound
 *      top-K selection (exact tie-breaking by lowest index matching CPU `loud_cmp`), avoiding full
 *      O(N log N) sorting for `VN_OVF_DROP_LOWEST` per-tile caps and top-K queries.
 *   3. Full GPU `vn_gpu_select_apply` and `vn_gpu_survivors_sort`: deterministic CUB radix sort,
 *      GPU spatial-hash lock-free union-find clustering, packed 64-bit atomicMax cluster heads,
 *      per-cluster and per-tile cap policies (`declare`, `drop_lowest`, `error`) matching CPU
 *      `src/select/select.c` bit-for-bit.
 */
#include <cuda_runtime.h>
#include <cub/cub.cuh>

#include <float.h>
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "gpu_internal.h"

static double sel_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

/* ---- Order-preserving IEEE-754 float -> uint32 (ascending) and descending (~asc) -------------------------------- */
__device__ __host__ __forceinline__ uint32_t sel_float_asc(float x) {
    uint32_t u;
#ifdef __CUDA_ARCH__
    u = __float_as_uint(x);
#else
    memcpy(&u, &x, sizeof u);
#endif
    return (u & 0x80000000u) ? ~u : (u ^ 0x80000000u);
}

__device__ __forceinline__ uint32_t sel_float_desc(float x) {
    return ~sel_float_asc(x);
}

/* =================================================================================================================
 * 1. Warp-aggregated threshold compaction
 * ================================================================================================================= */
__global__ void k_sel_compact_thresh(const float *__restrict__ stat, const uint32_t *__restrict__ flags,
                                     int32_t n, float thr_guard,
                                     int32_t *__restrict__ d_npass, int32_t *__restrict__ d_nkeep,
                                     int32_t *__restrict__ idx_out) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    bool valid = (i < n);
    bool pass = false;
    bool keep = false;
    if (valid) {
        float v = __ldg(stat + i);
        pass = (v >= thr_guard);
        uint32_t fl = flags ? __ldg(flags + i) : 0u;
        keep = pass && ((fl & VN_SF_OUT_OF_BOX) == 0u);
    }

    int lane = threadIdx.x & 31;
    unsigned m_pass = __ballot_sync(__activemask(), pass);
    if (m_pass) {
        int leader = __ffs(m_pass) - 1;
        if (lane == leader) atomicAdd(d_npass, __popc(m_pass));
    }

    unsigned m_keep = __ballot_sync(__activemask(), keep);
    if (m_keep) {
        int leader = __ffs(m_keep) - 1;
        int base = 0;
        if (lane == leader) base = atomicAdd(d_nkeep, __popc(m_keep));
        base = __shfl_sync(__activemask(), base, leader);
        if (keep) {
            int pos = base + __popc(m_keep & ((1u << lane) - 1u));
            idx_out[pos] = i;
        }
    }
}

static vn_status sel_compact_threshold_impl(const float *stat, const uint32_t *flags, int64_t n, float x,
                                            int32_t *idx_out, int64_t *n_pass_out, int64_t *n_keep_out,
                                            int skip_d2h_if_full) {
    if (n < 0 || (n > 0 && !stat)) return VN_EINVAL;
    if (n == 0) {
        if (n_pass_out) *n_pass_out = 0;
        if (n_keep_out) *n_keep_out = 0;
        return VN_OK;
    }
    if (n > (int64_t)INT32_MAX) return VN_EINVAL;

    vn_status vs = vn_gpu_ensure_init();
    if (vs != VN_OK) return vs;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    float *d_stat = NULL;
    vs = vn_gpu_res_get_ro(stat, (size_t)n * sizeof(float), (void **)&d_stat);
    if (vs != VN_OK) return vs;

    uint32_t *d_flags = NULL;
    if (flags) {
        vs = vn_gpu_res_get_ro(flags, (size_t)n * sizeof(uint32_t), (void **)&d_flags);
        if (vs != VN_OK) return vs;
    }

    size_t out_bytes = 64u + (size_t)n * sizeof(int32_t);
    uint8_t *d_buf = NULL;
    vs = vn_gpu_scratch_get(0, out_bytes, (void **)&d_buf);
    if (vs != VN_OK) return vs;

    int32_t *d_cnt = (int32_t *)d_buf;
    int32_t *d_idx = (int32_t *)(d_buf + 64);
    cudaMemsetAsync(d_cnt, 0, 2u * sizeof(int32_t), stream);

    float thr_guard = x * (1.0f - VN_THRESH_GUARD);
    int blk = 256;
    int grd = (int)((n + blk - 1) / blk);
    k_sel_compact_thresh<<<grd, blk, 0, stream>>>(d_stat, d_flags, (int32_t)n, thr_guard, d_cnt, d_cnt + 1, d_idx);

    int32_t h_cnt[2] = {0, 0};
    cudaMemcpyAsync(h_cnt, d_cnt, sizeof h_cnt, cudaMemcpyDeviceToHost, stream);
    cudaError_t ce = cudaStreamSynchronize(stream);
    if (ce != cudaSuccess) { cudaGetLastError(); return VN_EBACKEND; }

    if (n_pass_out) *n_pass_out = (int64_t)h_cnt[0];
    if (n_keep_out) *n_keep_out = (int64_t)h_cnt[1];
    if (idx_out && h_cnt[1] > 0 && !(skip_d2h_if_full && h_cnt[1] == (int32_t)n)) {
        cudaMemcpyAsync(idx_out, d_idx, (size_t)h_cnt[1] * sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
        cudaStreamSynchronize(stream);
    }
    return VN_OK;
}

extern "C" vn_status vn_gpu_compact_threshold(const float *stat, const uint32_t *flags, int64_t n, float x,
                                              int32_t *idx_out, int64_t *n_pass_out, int64_t *n_keep_out) {
    return sel_compact_threshold_impl(stat, flags, n, x, idx_out, n_pass_out, n_keep_out, 0);
}

/* =================================================================================================================
 * 2. 4096-bin Radix Histogram Top-K Selection (exact tie-break by lowest index)
 * ================================================================================================================= */
__global__ void k_sel_hist4096(const float *__restrict__ stat, const uint8_t *__restrict__ keep,
                               int32_t n, uint32_t *__restrict__ g_hist) {
    __shared__ uint32_t sh[4096];
    for (int32_t b = (int32_t)threadIdx.x; b < 4096; b += (int32_t)blockDim.x) sh[b] = 0u;
    __syncthreads();

    int32_t stride = (int32_t)gridDim.x * (int32_t)blockDim.x;
    for (int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x; i < n; i += stride) {
        if (!keep || __ldg(keep + i)) {
            uint32_t kd = sel_float_desc(__ldg(stat + i));
            atomicAdd(&sh[kd >> 20], 1u);
        }
    }
    __syncthreads();

    for (int32_t b = (int32_t)threadIdx.x; b < 4096; b += (int32_t)blockDim.x) {
        uint32_t v = sh[b];
        if (v) atomicAdd(g_hist + b, v);
    }
}

__global__ void k_sel_find_pivot4096(const uint32_t *__restrict__ g_hist, int32_t K, int32_t *__restrict__ d_piv_info) {
    /* Single-thread scan of 4096 bins (<2 us on GPU, avoids D2H sync!). */
    if (threadIdx.x != 0 || blockIdx.x != 0) return;
    int32_t cum = 0;
    int32_t p1 = 4095;
    for (int32_t b = 0; b < 4096; b++) {
        int32_t c = (int32_t)g_hist[b];
        if (cum + c >= K) {
            p1 = b;
            break;
        }
        cum += c;
    }
    d_piv_info[0] = p1;                  /* pivot bin */
    d_piv_info[1] = cum;                 /* strict_lt count */
    d_piv_info[2] = (int32_t)g_hist[p1]; /* pivot bin count */
}

__global__ void k_sel_partition_topk(const float *__restrict__ stat, const uint8_t *__restrict__ keep,
                                     int32_t n, const int32_t *__restrict__ d_piv_info,
                                     int32_t *__restrict__ d_nlt, int32_t *__restrict__ idx_out,
                                     int32_t *__restrict__ d_neq, uint64_t *__restrict__ eq_keys,
                                     int32_t max_eq) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    int32_t p1 = d_piv_info[0];
    bool is_lt = false;
    bool is_eq = false;
    uint32_t kd = 0u;
    if (i < n && (!keep || __ldg(keep + i))) {
        kd = sel_float_desc(__ldg(stat + i));
        int32_t bin = (int32_t)(kd >> 20);
        is_lt = (bin < p1);
        is_eq = (bin == p1);
    }

    int lane = threadIdx.x & 31;
    unsigned m_lt = __ballot_sync(__activemask(), is_lt);
    if (m_lt) {
        int leader = __ffs(m_lt) - 1;
        int base = 0;
        if (lane == leader) base = atomicAdd(d_nlt, __popc(m_lt));
        base = __shfl_sync(__activemask(), base, leader);
        if (is_lt) {
            int pos = base + __popc(m_lt & ((1u << lane) - 1u));
            idx_out[pos] = i;
        }
    }

    unsigned m_eq = __ballot_sync(__activemask(), is_eq);
    if (m_eq) {
        int leader = __ffs(m_eq) - 1;
        int base = 0;
        if (lane == leader) base = atomicAdd(d_neq, __popc(m_eq));
        base = __shfl_sync(__activemask(), base, leader);
        if (is_eq) {
            int pos = base + __popc(m_eq & ((1u << lane) - 1u));
            if (pos < max_eq) {
                /* Pack (low20_desc << 32) | (uint32_t)idx: ascending sort = loudest first, lowest idx on tie! */
                eq_keys[pos] = ((uint64_t)(kd & 0xFFFFFu) << 32) | (uint64_t)(uint32_t)i;
            }
        }
    }
}

__global__ void k_sel_copy_eq_idx(const uint64_t *__restrict__ sorted_eq, int32_t need, int32_t base_out,
                                  int32_t *__restrict__ idx_out) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= need) return;
    idx_out[base_out + i] = (int32_t)(uint32_t)(sorted_eq[i] & 0xFFFFFFFFULL);
}

/* Internal device-to-device top-K selector (writes K indices into d_idx_out). */
static vn_status gpu_topk_hist_dev(cudaStream_t stream, const float *d_stat, const uint8_t *d_keep,
                                   int32_t n, int32_t K, int32_t *d_idx_out, int scratch_slot) {
    if (K <= 0) return VN_OK;
    if (K > n) K = n;

    /* Workspace layout inside scratch_slot: hist[4096] + piv_info[8] + counters[8] + eq_keys[n] + cub_temp. */
    size_t off_hist = 0;
    size_t off_piv  = VN_ROUND_UP(off_hist + 4096u * sizeof(uint32_t), 64);
    size_t off_cnt  = VN_ROUND_UP(off_piv + 16u * sizeof(int32_t), 64);
    size_t off_eq0  = VN_ROUND_UP(off_cnt + 16u * sizeof(int32_t), 64);
    /* Start with eq capacity = min(n, max(65536, n / 16)) and grow only if pivot bin overflows. */
    int32_t eq_cap = (n <= 65536) ? n : ((n / 16 > 65536) ? (n / 16) : 65536);
    if (eq_cap > n) eq_cap = n;

    size_t temp_b = 0;
    cub::DeviceRadixSort::SortKeys((void *)NULL, temp_b, (uint64_t *)NULL, (uint64_t *)NULL, eq_cap, 0, 52, stream);
    size_t off_eq1 = VN_ROUND_UP(off_eq0 + (size_t)eq_cap * sizeof(uint64_t), 64);
    size_t off_tb  = VN_ROUND_UP(off_eq1 + (size_t)eq_cap * sizeof(uint64_t), 64);
    size_t tot_b   = off_tb + temp_b + 64u;

    uint8_t *d_ws = NULL;
    vn_status vs = vn_gpu_scratch_get(scratch_slot, tot_b, (void **)&d_ws);
    if (vs != VN_OK) return vs;

    uint32_t *d_hist = (uint32_t *)(d_ws + off_hist);
    int32_t  *d_piv  = (int32_t *)(d_ws + off_piv);
    int32_t  *d_cnt  = (int32_t *)(d_ws + off_cnt);
    uint64_t *d_eq0  = (uint64_t *)(d_ws + off_eq0);
    uint64_t *d_eq1  = (uint64_t *)(d_ws + off_eq1);
    void     *d_tb   = (void *)(d_ws + off_tb);

    cudaMemsetAsync(d_hist, 0, 4096u * sizeof(uint32_t), stream);
    cudaMemsetAsync(d_cnt, 0, 2u * sizeof(int32_t), stream);

    int blk = 256;
    int grd_h = (n + blk - 1) / blk;
    int max_gh = vn_gpu_sm_count() * 8;
    if (max_gh < 240) max_gh = 240;
    if (grd_h > max_gh) grd_h = max_gh; /* 8 blocks/SM minimizes global atomic contention */
    if (grd_h < 1) grd_h = 1;
    k_sel_hist4096<<<grd_h, blk, 0, stream>>>(d_stat, d_keep, n, d_hist);
    k_sel_find_pivot4096<<<1, 1, 0, stream>>>(d_hist, K, d_piv);

    int32_t h_piv[3] = {0, 0, 0};
    cudaMemcpyAsync(h_piv, d_piv, 3u * sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
    cudaStreamSynchronize(stream);

    int32_t n_lt = h_piv[1];
    int32_t n_eq = h_piv[2];
    int32_t need_eq = K - n_lt;

    if (n_eq > eq_cap) {
        /* Grow eq buffer to exact n_eq (handles adversarial degenerate/all-ties distributions!). */
        eq_cap = n_eq;
        cub::DeviceRadixSort::SortKeys((void *)NULL, temp_b, (uint64_t *)NULL, (uint64_t *)NULL, eq_cap, 0, 52, stream);
        off_eq1 = VN_ROUND_UP(off_eq0 + (size_t)eq_cap * sizeof(uint64_t), 64);
        off_tb  = VN_ROUND_UP(off_eq1 + (size_t)eq_cap * sizeof(uint64_t), 64);
        tot_b   = off_tb + temp_b + 64u;
        vs = vn_gpu_scratch_get(scratch_slot, tot_b, (void **)&d_ws);
        if (vs != VN_OK) return vs;
        d_piv = (int32_t *)(d_ws + off_piv);
        d_cnt = (int32_t *)(d_ws + off_cnt);
        d_eq0 = (uint64_t *)(d_ws + off_eq0);
        d_eq1 = (uint64_t *)(d_ws + off_eq1);
        d_tb  = (void *)(d_ws + off_tb);
        cudaMemcpyAsync(d_piv, h_piv, 3u * sizeof(int32_t), cudaMemcpyHostToDevice, stream);
        cudaMemsetAsync(d_cnt, 0, 2u * sizeof(int32_t), stream);
    }

    int grd_p = (n + blk - 1) / blk;
    k_sel_partition_topk<<<grd_p, blk, 0, stream>>>(d_stat, d_keep, n, d_piv, d_cnt, d_idx_out, d_cnt + 1, d_eq0, eq_cap);

    if (need_eq > 0 && n_eq > 0) {
        uint64_t *d_sorted = d_eq0;
        if (n_eq > 1) {
            cub::DeviceRadixSort::SortKeys(d_tb, temp_b, d_eq0, d_eq1, n_eq, 0, 52, stream);
            d_sorted = d_eq1;
        }
        int take = (need_eq < n_eq) ? need_eq : n_eq;
        k_sel_copy_eq_idx<<<(take + blk - 1) / blk, blk, 0, stream>>>(d_sorted, take, n_lt, d_idx_out);
    }
    return VN_OK;
}

extern "C" vn_status vn_gpu_topk_hist(const float *stat, int64_t n, int64_t K, int32_t *idx_out) {
    if (n < 0 || K < 0 || (n > 0 && !stat) || (K > 0 && !idx_out)) return VN_EINVAL;
    if (n == 0 || K == 0) return VN_OK;
    if (n > (int64_t)INT32_MAX) return VN_EINVAL;
    if (K > n) K = n;

    vn_status vs = vn_gpu_ensure_init();
    if (vs != VN_OK) return vs;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    float *d_stat = NULL;
    vs = vn_gpu_res_get_ro(stat, (size_t)n * sizeof(float), (void **)&d_stat);
    if (vs != VN_OK) return vs;

    int32_t *d_idx = NULL;
    vs = vn_gpu_scratch_get(0, (size_t)K * sizeof(int32_t), (void **)&d_idx);
    if (vs != VN_OK) return vs;

    vs = gpu_topk_hist_dev(stream, d_stat, NULL, (int32_t)n, (int32_t)K, d_idx, 1);
    if (vs != VN_OK) return vs;

    cudaMemcpyAsync(idx_out, d_idx, (size_t)K * sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
    cudaError_t ce = cudaStreamSynchronize(stream);
    if (ce != cudaSuccess) { cudaGetLastError(); return VN_EBACKEND; }
    return VN_OK;
}

/* =================================================================================================================
 * 3. Full GPU vn_select_apply (compaction -> CUB sort -> spatial-hash union-find clustering -> caps/top-K)
 * ================================================================================================================= */
__device__ __forceinline__ int64_t dev_floordiv64(int64_t a, int64_t b) {
    int64_t q = a / b;
    if ((a % b != 0) && ((a < 0) != (b < 0))) q--;
    return q;
}

__device__ __forceinline__ uint64_t dev_hash4(int64_t k0, int64_t k1, int64_t k2, int64_t k3) {
    uint64_t h = 0x9E3779B97F4A7C15ULL;
    uint64_t ks[4] = {(uint64_t)k0, (uint64_t)k1, (uint64_t)k2, (uint64_t)k3};
    #pragma unroll
    for (int d = 0; d < 4; d++) {
        h ^= ks[d] + 0x9E3779B97F4A7C15ULL + (h << 6) + (h >> 2);
        h *= 0xBF58476D1CE4E5B9ULL;
    }
    return h ^ (h >> 31);
}

/* Compute spatial cells (int32_t: halves VRAM/bandwidth vs int64_t!) and sort key for clustering. */
__global__ void k_sel_build_cells(const int32_t *__restrict__ c0, const int32_t *__restrict__ c1,
                                  const int32_t *__restrict__ c2, const int32_t *__restrict__ c3,
                                  int32_t n, int32_t r0, int32_t r1, int32_t r2, int32_t r3,
                                  int32_t *__restrict__ cell0, int32_t *__restrict__ cell1,
                                  int32_t *__restrict__ cell2, int32_t *__restrict__ cell3,
                                  uint64_t *__restrict__ ckey, int32_t *__restrict__ ord,
                                  int32_t *__restrict__ root) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= n) return;
    int64_t k0 = dev_floordiv64((int64_t)c0[i], (int64_t)r0 + 1);
    int64_t k1 = dev_floordiv64((int64_t)c1[i], (int64_t)r1 + 1);
    int64_t k2 = dev_floordiv64((int64_t)c2[i], (int64_t)r2 + 1);
    int64_t k3 = dev_floordiv64((int64_t)c3[i], (int64_t)r3 + 1);
    cell0[i] = (int32_t)k0; cell1[i] = (int32_t)k1; cell2[i] = (int32_t)k2; cell3[i] = (int32_t)k3;
    ckey[i] = dev_hash4(k0, k1, k2, k3);
    ord[i] = i;
    root[i] = i;
}

/* Populate open-addressing hash table from sorted (ckey, ord): maps hash -> first index in ord[] of each cell. */
__global__ void k_sel_build_htable(const uint64_t *__restrict__ ckey, const int32_t *__restrict__ ord,
                                   const int32_t *__restrict__ cell0, const int32_t *__restrict__ cell1,
                                   const int32_t *__restrict__ cell2, const int32_t *__restrict__ cell3,
                                   int32_t n, uint32_t hmask, int32_t *__restrict__ hkey) {
    int32_t j = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (j >= n) return;
    int32_t i = ord[j];
    if (j > 0) {
        int32_t q = ord[j - 1];
        if (cell0[q] == cell0[i] && cell1[q] == cell1[i] && cell2[q] == cell2[i] && cell3[q] == cell3[i]) return;
    }
    uint32_t h = (uint32_t)(ckey[j] & (uint64_t)hmask);
    while (atomicCAS(&hkey[h], -1, j) != -1) {
        h = (h + 1u) & hmask;
    }
}

/* Lock-free GPU union-find: always links larger root -> smaller root (identical smallest-index root to CPU!). */
__device__ __forceinline__ int32_t dev_uf_find(int32_t *root, int32_t x) {
    while (true) {
        int32_t p = root[x];
        if (p == x) return x;
        int32_t gp = root[p];
        if (gp != p) atomicCAS(&root[x], p, gp);
        x = gp;
    }
}

__device__ __forceinline__ void dev_uf_union(int32_t *root, int32_t a, int32_t b) {
    while (true) {
        a = dev_uf_find(root, a);
        b = dev_uf_find(root, b);
        if (a == b) return;
        int32_t lo = (a < b) ? a : b;
        int32_t hi = (a < b) ? b : a;
        int32_t prev = atomicCAS(&root[hi], hi, lo);
        if (prev == hi) return;
    }
}

template <int HAS_D2, int HAS_D3>
__global__ void k_sel_uf_neighbors(const int32_t *__restrict__ c0, const int32_t *__restrict__ c1,
                                   const int32_t *__restrict__ c2, const int32_t *__restrict__ c3,
                                   const int32_t *__restrict__ cell0, const int32_t *__restrict__ cell1,
                                   const int32_t *__restrict__ cell2, const int32_t *__restrict__ cell3,
                                   const int32_t *__restrict__ ord, const int32_t *__restrict__ hkey,
                                   int32_t n, uint32_t hmask, int32_t r0, int32_t r1, int32_t r2, int32_t r3,
                                   int32_t *__restrict__ root) {
    /* Iterate in cell-sorted ord[tid] order so warp lanes share the SAME/adjacent cells -> massive hkey L2 reuse! */
    int32_t tid_s = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (tid_s >= n) return;
    int32_t i = __ldg(ord + tid_s);
    int64_t ci0 = (int64_t)__ldg(cell0 + i), ci1 = (int64_t)__ldg(cell1 + i);
    int64_t ci2 = HAS_D2 ? (int64_t)__ldg(cell2 + i) : (int64_t)__ldg(cell2 + i);
    int64_t ci3 = HAS_D3 ? (int64_t)__ldg(cell3 + i) : (int64_t)__ldg(cell3 + i);
    int32_t p0 = __ldg(c0 + i), p1 = __ldg(c1 + i), p2 = __ldg(c2 + i), p3 = __ldg(c3 + i);

    /* Same-cell union in O(1): floor(a/(r+1)) == floor(b/(r+1)) guarantees |a-b| <= r for ALL pairs in the cell! */
    if (tid_s > 0) {
        int32_t prev = __ldg(ord + (tid_s - 1));
        if ((int64_t)__ldg(cell0 + prev) == ci0 && (int64_t)__ldg(cell1 + prev) == ci1 &&
            (int64_t)__ldg(cell2 + prev) == ci2 && (int64_t)__ldg(cell3 + prev) == ci3) {
            dev_uf_union(root, i, prev);
        }
    }

    const int n_d2 = HAS_D2 ? 3 : 1;
    const int n_d3 = HAS_D3 ? 3 : 1;
    const int n_off = 9 * n_d2 * n_d3;
    /* Half-space neighbor probing for strictly higher neighboring cells (o = mid + 1 .. n_off - 1). */
    const int mid = n_off / 2;
    for (int o = mid + 1; o < n_off; o++) {
        int oo = o;
        int64_t k0 = ci0 + (oo % 3) - 1; oo /= 3;
        int64_t k1 = ci1 + (oo % 3) - 1; oo /= 3;
        int64_t k2 = HAS_D2 ? (ci2 + (oo % 3) - 1) : ci2; if (HAS_D2) oo /= 3;
        int64_t k3 = HAS_D3 ? (ci3 + (oo % 3) - 1) : ci3;
        uint32_t h = (uint32_t)(dev_hash4(k0, k1, k2, k3) & (uint64_t)hmask);
        int32_t start = -1;
        while (true) {
            int32_t slot = __ldg(hkey + h);
            if (slot < 0) break;
            int32_t q = __ldg(ord + slot);
            if ((int64_t)__ldg(cell0 + q) == k0 && (int64_t)__ldg(cell1 + q) == k1 &&
                (int64_t)__ldg(cell2 + q) == k2 && (int64_t)__ldg(cell3 + q) == k3) {
                start = slot;
                break;
            }
            h = (h + 1u) & hmask;
        }
        if (start < 0) continue;
        for (int32_t j = start; j < n; j++) {
            int32_t q = __ldg(ord + j);
            if ((int64_t)__ldg(cell0 + q) != k0 || (int64_t)__ldg(cell1 + q) != k1 ||
                (int64_t)__ldg(cell2 + q) != k2 || (int64_t)__ldg(cell3 + q) != k3) break;
            int64_t d0 = (int64_t)__ldg(c0 + q) - (int64_t)p0;
            int64_t d1 = (int64_t)__ldg(c1 + q) - (int64_t)p1;
            int64_t d2 = HAS_D2 ? ((int64_t)__ldg(c2 + q) - (int64_t)p2) : 0;
            int64_t d3 = HAS_D3 ? ((int64_t)__ldg(c3 + q) - (int64_t)p3) : 0;
            if (d0 >= -r0 && d0 <= r0 && d1 >= -r1 && d1 <= r1 && d2 >= -r2 && d2 <= r2 && d3 >= -r3 && d3 <= r3) {
                dev_uf_union(root, i, q);
                break; /* All points in neighbor cell k are already unioned together! */
            }
        }
    }
}

__global__ void k_sel_uf_flatten(int32_t *__restrict__ root, int32_t n, uint32_t *__restrict__ is_root) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= n) return;
    int32_t x = i;
    while (root[x] != x) x = root[x];
    root[i] = x;
    is_root[i] = (x == i) ? 1u : 0u;
}

__global__ void k_sel_cluster_stats(const int32_t *__restrict__ root, const float *__restrict__ stat,
                                    const uint32_t *__restrict__ cid_scan, int32_t n,
                                    int32_t *__restrict__ size_arr, unsigned long long *__restrict__ head_pack,
                                    uint32_t *__restrict__ cluster_out) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= n) return;
    int32_t r = root[i];
    cluster_out[i] = cid_scan[r];
    atomicAdd(&size_arr[r], 1);
    unsigned long long pk = ((unsigned long long)sel_float_asc(__ldg(stat + i)) << 32) |
                            (unsigned long long)(0xFFFFFFFFu - (uint32_t)i);
    atomicMax(&head_pack[r], pk);
}

__global__ void k_sel_mark_heads(const int32_t *__restrict__ root, const unsigned long long *__restrict__ head_pack,
                                 const int32_t *__restrict__ size_arr, int32_t n, int32_t cap_per_cluster,
                                 uint32_t *__restrict__ flags, int32_t *__restrict__ d_any_ovf) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= n) return;
    if (root[i] == i) {
        uint32_t h = 0xFFFFFFFFu - (uint32_t)(head_pack[i] & 0xFFFFFFFFULL);
        flags[h] |= VN_SF_CLUSTER_HEAD;
        if (d_any_ovf && cap_per_cluster > 0 && size_arr[i] > cap_per_cluster) {
            *d_any_ovf = 1;
        }
    }
}

static void sel_h2d_fast(void *dst_dev, const void *src_host, size_t bytes, cudaStream_t stream, int use_pin) {
    if (use_pin && bytes >= (1ULL << 20)) {
        size_t half = (bytes < (32ULL << 20)) ? bytes : (16ULL << 20);
        size_t need = (bytes <= half) ? half : (2u * half);
        uint8_t *pin = (uint8_t *)vn_gpu_staging_get(need);
        if (pin) {
            if (bytes <= half) {
                memcpy(pin, src_host, bytes);
                cudaMemcpyAsync(dst_dev, pin, bytes, cudaMemcpyHostToDevice, stream);
                cudaStreamSynchronize(stream);
                return;
            }
            cudaEvent_t ev[2];
            cudaEventCreateWithFlags(&ev[0], cudaEventDisableTiming);
            cudaEventCreateWithFlags(&ev[1], cudaEventDisableTiming);
            int busy[2] = {0, 0};
            int cur = 0;
            for (size_t off = 0; off < bytes; off += half) {
                size_t nb = (off + half <= bytes) ? half : (bytes - off);
                if (busy[cur]) cudaEventSynchronize(ev[cur]);
                uint8_t *buf = pin + (size_t)cur * half;
                memcpy(buf, (const uint8_t *)src_host + off, nb);
                cudaMemcpyAsync((uint8_t *)dst_dev + off, buf, nb, cudaMemcpyHostToDevice, stream);
                cudaEventRecord(ev[cur], stream);
                busy[cur] = 1;
                cur ^= 1;
            }
            if (busy[0]) cudaEventSynchronize(ev[0]);
            if (busy[1]) cudaEventSynchronize(ev[1]);
            cudaEventDestroy(ev[0]);
            cudaEventDestroy(ev[1]);
            return;
        }
    }
    cudaMemcpyAsync(dst_dev, src_host, bytes, cudaMemcpyHostToDevice, stream);
}

static void sel_d2h_fast(void *dst_host, const void *src_dev, size_t bytes, cudaStream_t stream, int use_pin) {
    if (use_pin && bytes >= (1ULL << 20)) {
        size_t half = (bytes < (32ULL << 20)) ? bytes : (16ULL << 20);
        size_t need = (bytes <= half) ? half : (2u * half);
        uint8_t *pin = (uint8_t *)vn_gpu_staging_get(need);
        if (pin) {
            if (bytes <= half) {
                cudaMemcpyAsync(pin, src_dev, bytes, cudaMemcpyDeviceToHost, stream);
                cudaStreamSynchronize(stream);
                memcpy(dst_host, pin, bytes);
                return;
            }
            cudaEvent_t ev[2];
            cudaEventCreateWithFlags(&ev[0], cudaEventDisableTiming);
            cudaEventCreateWithFlags(&ev[1], cudaEventDisableTiming);
            size_t prev_off = 0, prev_nb = 0;
            int prev_slot = -1;
            int cur = 0;
            for (size_t off = 0; off < bytes; off += half) {
                size_t nb = (off + half <= bytes) ? half : (bytes - off);
                uint8_t *buf = pin + (size_t)cur * half;
                cudaMemcpyAsync(buf, (const uint8_t *)src_dev + off, nb, cudaMemcpyDeviceToHost, stream);
                cudaEventRecord(ev[cur], stream);
                if (prev_slot >= 0) {
                    cudaEventSynchronize(ev[prev_slot]);
                    memcpy((uint8_t *)dst_host + prev_off, pin + (size_t)prev_slot * half, prev_nb);
                }
                prev_slot = cur; prev_off = off; prev_nb = nb;
                cur ^= 1;
            }
            if (prev_slot >= 0) {
                cudaEventSynchronize(ev[prev_slot]);
                memcpy((uint8_t *)dst_host + prev_off, pin + (size_t)prev_slot * half, prev_nb);
            }
            cudaEventDestroy(ev[0]);
            cudaEventDestroy(ev[1]);
            return;
        }
    }
    cudaMemcpyAsync(dst_host, src_dev, bytes, cudaMemcpyDeviceToHost, stream);
}

/* Build primary 64-bit sort key from (c0, c1, c2, c3) for deterministic survivor sort. Field d holds c_d - lo_d in
 * b_d = bit_length(hi_d - lo_d) bits (shifts sh1 = b1 + b2 + b3, sh2 = b2 + b3, sh3 = b3; sum b_d <= 64), so the
 * packed key orders exactly as (c0, c1, c2, c3) lexicographically and equal keys mean equal (c0..c3). */
__global__ void k_sel_sort_keys(const int32_t *__restrict__ c0, const int32_t *__restrict__ c1,
                                const int32_t *__restrict__ c2, const int32_t *__restrict__ c3,
                                int32_t n, int64_t lo0, int64_t lo1, int64_t lo2, int64_t lo3,
                                int sh1, int sh2, int sh3,
                                uint64_t *__restrict__ keys, int32_t *__restrict__ idx) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= n) return;
    uint64_t u0 = (uint64_t)((int64_t)c0[i] - lo0);
    uint64_t u1 = (uint64_t)((int64_t)c1[i] - lo1);
    uint64_t u2 = (uint64_t)((int64_t)c2[i] - lo2);
    uint64_t u3 = (uint64_t)((int64_t)c3[i] - lo3);
    keys[i] = (sh1 < 64 ? (u0 << sh1) : 0) | (u1 << sh2) | (u2 << sh3) | u3;
    idx[i] = i;
}

/* Host comparator identical to src/select/select.c surv_cmp for rare primary-key tie-breaks. */
static uint32_t sel_fbits(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

static int sel_surv_cmp_host(const vn_survivors *s, int32_t a, int32_t b) {
    for (int d = 0; d < VN_NDIM; d++)
        if (s->t.c[d][a] != s->t.c[d][b]) return s->t.c[d][a] < s->t.c[d][b] ? -1 : 1;
    if (s->t.shift_id[a] != s->t.shift_id[b]) return s->t.shift_id[a] < s->t.shift_id[b] ? -1 : 1;
    if (s->t.parent[a] != s->t.parent[b]) return s->t.parent[a] < s->t.parent[b] ? -1 : 1;
    uint32_t fa = sel_fbits(s->stat[a]), fb = sel_fbits(s->stat[b]);
    if (fa != fb) return fa < fb ? -1 : 1;
    if (s->aux && s->aux[a] != s->aux[b]) return s->aux[a] < s->aux[b] ? -1 : 1;
    return 0;
}

/* new[j] = old[p[j]] for j < n, in place through scratch (n * sizeof(T) bytes). */
template <typename T> static void sel_gather(T *arr, const int32_t *p, int32_t n, void *scratch) {
    if (!arr) return;
    T *tmp = (T *)scratch;
#pragma omp parallel for schedule(static) if (n >= 65536)
    for (int32_t j = 0; j < n; j++) tmp[j] = arr[p[j]];
    memcpy(arr, tmp, (size_t)n * sizeof(T));
}

static void sel_permute_host(vn_survivors *s, const int32_t *p, int32_t n, void *scratch) {
    for (int d = 0; d < VN_NDIM; d++) sel_gather(s->t.c[d], p, n, scratch);
    for (int d = 0; d < VN_NPHYS; d++) sel_gather(s->t.lam[d], p, n, scratch);
    sel_gather(s->t.parent, p, n, scratch);
    sel_gather(s->t.shift_id, p, n, scratch);
    sel_gather(s->stat, p, n, scratch);
    sel_gather(s->flags, p, n, scratch);
    sel_gather(s->cluster, p, n, scratch);
    sel_gather(s->aux, p, n, scratch);
}

/* Host comparator for per-tile declare overflow (size desc, head stat desc, root asc). */
typedef struct {
    int32_t root;
    int32_t size;
    float hstat;
} sel_ovf_root_t;

static int cmp_ovf_root(const void *pa, const void *pb) {
    const sel_ovf_root_t *a = (const sel_ovf_root_t *)pa;
    const sel_ovf_root_t *b = (const sel_ovf_root_t *)pb;
    if (a->size != b->size) return (a->size > b->size) ? -1 : 1;
    if (a->hstat != b->hstat) return (a->hstat > b->hstat) ? -1 : 1;
    return (a->root < b->root) ? -1 : (a->root > b->root);
}

/* Device part of the survivor sorts: packs (c0..c3) into 64-bit keys (field d: c_d - lo[d] in nbits[d] bits,
 * sum <= 64), stable CUB radix sort of (key, index), returns the sorted keys and the permutation on the host. */
static vn_status sel_sort_keys_dev(const vn_survivors *s, int32_t n, const int64_t lo[4], const int nbits[4],
                                   int32_t *h_perm, uint64_t *h_keys) {
    const int key_bits = nbits[0] + nbits[1] + nbits[2] + nbits[3];
    const int sh3 = nbits[3], sh2 = nbits[3] + nbits[2], sh1 = sh2 + nbits[1];
    const int end_bit = key_bits > 0 ? key_bits : 1;

    vn_status vs = vn_gpu_ensure_init();
    if (vs != VN_OK) return vs;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    size_t temp_b = 0;
    cub::DeviceRadixSort::SortPairs((void *)NULL, temp_b, (uint64_t *)NULL, (uint64_t *)NULL,
                                    (int32_t *)NULL, (int32_t *)NULL, n, 0, end_bit, stream);
    size_t off_c0 = 0;
    size_t off_c1 = VN_ROUND_UP(off_c0 + (size_t)n * sizeof(int32_t), 64);
    size_t off_c2 = VN_ROUND_UP(off_c1 + (size_t)n * sizeof(int32_t), 64);
    size_t off_c3 = VN_ROUND_UP(off_c2 + (size_t)n * sizeof(int32_t), 64);
    size_t off_k0 = VN_ROUND_UP(off_c3 + (size_t)n * sizeof(int32_t), 64);
    size_t off_k1 = VN_ROUND_UP(off_k0 + (size_t)n * sizeof(uint64_t), 64);
    size_t off_v0 = VN_ROUND_UP(off_k1 + (size_t)n * sizeof(uint64_t), 64);
    size_t off_v1 = VN_ROUND_UP(off_v0 + (size_t)n * sizeof(int32_t), 64);
    size_t off_tb = VN_ROUND_UP(off_v1 + (size_t)n * sizeof(int32_t), 64);
    size_t tot_b  = off_tb + temp_b + 64u;

    uint8_t *d_ws = NULL;
    vs = vn_gpu_scratch_get(0, tot_b, (void **)&d_ws);
    if (vs != VN_OK) return vs;

    int32_t  *d_c0 = (int32_t *)(d_ws + off_c0);
    int32_t  *d_c1 = (int32_t *)(d_ws + off_c1);
    int32_t  *d_c2 = (int32_t *)(d_ws + off_c2);
    int32_t  *d_c3 = (int32_t *)(d_ws + off_c3);
    uint64_t *d_k0 = (uint64_t *)(d_ws + off_k0);
    uint64_t *d_k1 = (uint64_t *)(d_ws + off_k1);
    int32_t  *d_v0 = (int32_t *)(d_ws + off_v0);
    int32_t  *d_v1 = (int32_t *)(d_ws + off_v1);
    void     *d_tb = (void *)(d_ws + off_tb);

    cudaMemcpyAsync(d_c0, s->t.c[0], (size_t)n * sizeof(int32_t), cudaMemcpyHostToDevice, stream);
    cudaMemcpyAsync(d_c1, s->t.c[1], (size_t)n * sizeof(int32_t), cudaMemcpyHostToDevice, stream);
    cudaMemcpyAsync(d_c2, s->t.c[2], (size_t)n * sizeof(int32_t), cudaMemcpyHostToDevice, stream);
    cudaMemcpyAsync(d_c3, s->t.c[3], (size_t)n * sizeof(int32_t), cudaMemcpyHostToDevice, stream);

    int blk = 256, grd = (n + blk - 1) / blk;
    k_sel_sort_keys<<<grd, blk, 0, stream>>>(d_c0, d_c1, d_c2, d_c3, n, lo[0], lo[1], lo[2], lo[3], sh1, sh2, sh3,
                                             d_k0, d_v0);
    cub::DeviceRadixSort::SortPairs(d_tb, temp_b, d_k0, d_k1, d_v0, d_v1, n, 0, end_bit, stream);
    cudaMemcpyAsync(h_perm, d_v1, (size_t)n * sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
    cudaMemcpyAsync(h_keys, d_k1, (size_t)n * sizeof(uint64_t), cudaMemcpyDeviceToHost, stream);
    cudaError_t ce = cudaStreamSynchronize(stream);
    if (ce != cudaSuccess) {
        cudaGetLastError();
        return VN_EBACKEND;
    }
    return VN_OK;
}

/* GPU-accelerated deterministic survivor sort (matching vn_survivors_sort_arena bit-for-bit). */
extern "C" vn_status vn_gpu_survivors_sort(vn_survivors *s, vn_arena *scratch) {
    if (!s || s->t.n < 0) return VN_EINVAL;
    int64_t n64 = s->t.n;
    if (n64 < 2) return VN_OK;
    if (n64 > (int64_t)INT32_MAX) return VN_ENOTIMPL;
    int32_t n = (int32_t)n64;

    /* Check if (c0..c3) spans fit 64-bit packed key AND detect already-sorted input in one pass!
     * Stage-0 GPU combiners (incoh_tree, incoh_direct) already emit canonically sorted survivors;
     * skipping redundant H2D + CUB sort + D2H + 10-array host permute saves 100-700 ms/tile. */
    int64_t lo[4], hi[4];
    for (int d = 0; d < 4; d++) lo[d] = hi[d] = s->t.c[d][0];
    int already_sorted = 1;
    for (int32_t i = 1; i < n; i++) {
        for (int d = 0; d < 4; d++) {
            int64_t v = s->t.c[d][i];
            if (v < lo[d]) lo[d] = v;
            if (v > hi[d]) hi[d] = v;
        }
        if (already_sorted) {
            int cmp = 0;
            for (int d = 0; d < 4; d++) {
                int32_t a = s->t.c[d][i - 1], b = s->t.c[d][i];
                if (a != b) { cmp = (a < b) ? -1 : 1; break; }
            }
            if (cmp > 0 || (cmp == 0 && sel_surv_cmp_host(s, i - 1, i) > 0)) {
                already_sorted = 0;
            }
        }
    }
    if (already_sorted) return VN_OK;
    /* Per-tile field widths: the fixed 24/20/12/8 split refused deep tiles whose c1..c3 spans exceed
     * 20/12/8 bits although the four spans fit 64 bits together; those fell back to the single-threaded host sort. */
    int nbits[4], key_bits = 0;
    for (int d = 0; d < 4; d++) {
        uint64_t span = (uint64_t)(hi[d] - lo[d]);
        nbits[d] = 0;
        while (nbits[d] < 64 && (span >> nbits[d]) != 0) nbits[d]++;
        key_bits += nbits[d];
    }
    if (key_bits > 64) return VN_ENOTIMPL;

    vn_arena *a = scratch;
    if (!a && vn_arena_create(0, &a) != VN_OK) return VN_ENOMEM;
    size_t mark = vn_arena_mark(a);
    int32_t  *h_perm = (int32_t *)vn_arena_alloc(a, (size_t)n * sizeof(int32_t), VN_ALIGN);
    uint64_t *h_keys = (uint64_t *)vn_arena_alloc(a, (size_t)n * sizeof(uint64_t), VN_ALIGN);
    void     *h_sc   = vn_arena_alloc(a, (size_t)n * 8u, VN_ALIGN);
    vn_status vs = (h_perm && h_keys && h_sc) ? sel_sort_keys_dev(s, n, lo, nbits, h_perm, h_keys) : VN_ENOMEM;
    if (vs != VN_OK) {
        if (scratch) vn_arena_release(a, mark); else vn_arena_destroy(a);
        return vs;
    }

    /* Resolve any rare equal-(c0..c3) runs stably with exact surv_cmp (insertion sort on tiny tie runs). */
    for (int32_t i = 0; i < n; ) {
        int32_t j = i + 1;
        while (j < n && h_keys[j] == h_keys[i]) j++;
        if (j - i > 1) {
            for (int32_t p = i + 1; p < j; p++) {
                int32_t v = h_perm[p];
                int32_t q = p - 1;
                while (q >= i && sel_surv_cmp_host(s, h_perm[q], v) > 0) {
                    h_perm[q + 1] = h_perm[q];
                    q--;
                }
                h_perm[q + 1] = v;
            }
        }
        i = j;
    }

    int is_ident = 1;
    for (int32_t i = 0; i < n; i++) {
        if (h_perm[i] != i) { is_ident = 0; break; }
    }
    if (!is_ident) sel_permute_host(s, h_perm, n, h_sc);
    if (scratch) vn_arena_release(a, mark); else vn_arena_destroy(a);
    return VN_OK;
}

/* Sort + de-duplicate merged children survivors in one device sort (called by exec.c merge_stashes on
 * the GPU backend instead of its host hash probe). Input: the batch stashes concatenated in batch order, flags,
 * cluster and aux all zero. Output, identical to "hash de-dup keeping the first occurrence of each (c0..c3, shift_id),
 * then vn_survivors_sort": the stable (key, index) radix sort leaves equal (c0..c3) in concatenation order; each such
 * run is ordered stably by shift_id and only its first entry per shift_id is kept, so (c0..c3, shift_id) is unique
 * and the order is the canonical one. c0..c3 are decoded from the sorted keys; the other arrays are gathered.
 * VN_ENOTIMPL (s unchanged) if n > INT32_MAX or the key spans exceed 64 bits. */
extern "C" vn_status vn_gpu_survivors_sort_dedup(vn_survivors *s, vn_arena *scratch) {
    if (!s || s->t.n < 0) return VN_EINVAL;
    int64_t n64 = s->t.n;
    if (n64 < 2) return VN_OK;
    if (n64 > (int64_t)INT32_MAX) return VN_ENOTIMPL;
    int32_t n = (int32_t)n64;
    int64_t lo[4], hi[4];
    for (int d = 0; d < 4; d++) {
        const int32_t *c = s->t.c[d];
        int32_t l = c[0], h = c[0];
        for (int32_t i = 1; i < n; i++) {
            l = c[i] < l ? c[i] : l;
            h = c[i] > h ? c[i] : h;
        }
        lo[d] = l;
        hi[d] = h;
    }
    int nbits[4], key_bits = 0;
    for (int d = 0; d < 4; d++) {
        uint64_t span = (uint64_t)(hi[d] - lo[d]);
        nbits[d] = 0;
        while (nbits[d] < 64 && (span >> nbits[d]) != 0) nbits[d]++;
        key_bits += nbits[d];
    }
    if (key_bits > 64) return VN_ENOTIMPL;

    vn_arena *a = scratch;
    if (!a && vn_arena_create(0, &a) != VN_OK) return VN_ENOMEM;
    size_t mark = vn_arena_mark(a);
    int32_t  *h_perm = (int32_t *)vn_arena_alloc(a, (size_t)n * sizeof(int32_t), VN_ALIGN);
    uint64_t *h_keys = (uint64_t *)vn_arena_alloc(a, (size_t)n * sizeof(uint64_t), VN_ALIGN);
    void     *h_sc   = vn_arena_alloc(a, (size_t)n * 8u, VN_ALIGN);
    vn_status vs = (h_perm && h_keys && h_sc) ? sel_sort_keys_dev(s, n, lo, nbits, h_perm, h_keys) : VN_ENOMEM;
    if (vs != VN_OK) {
        if (scratch) vn_arena_release(a, mark); else vn_arena_destroy(a);
        return vs;
    }

    /* Keep the first entry per (key, shift_id); writes go to w <= the entry being read. */
    const uint32_t *sid = s->t.shift_id;
    int32_t w = 0;
    for (int32_t i = 0; i < n; ) {
        const uint64_t key = h_keys[i];
        int32_t j = i + 1;
        while (j < n && h_keys[j] == key) j++;
        if (j - i == 1) {
            h_perm[w] = h_perm[i];
            h_keys[w++] = key;
        } else {
            for (int32_t p = i + 1; p < j; p++) { /* stable by shift_id: equal ids keep concatenation order */
                int32_t v = h_perm[p];
                int32_t q = p - 1;
                while (q >= i && sid[h_perm[q]] > sid[v]) {
                    h_perm[q + 1] = h_perm[q];
                    q--;
                }
                h_perm[q + 1] = v;
            }
            uint32_t prev = 0;
            for (int32_t p = i; p < j; p++) {
                int32_t v = h_perm[p];
                if (p > i && sid[v] == prev) continue;
                prev = sid[v];
                h_perm[w] = v;
                h_keys[w++] = key;
            }
        }
        i = j;
    }

    const int sh[4] = {nbits[1] + nbits[2] + nbits[3], nbits[2] + nbits[3], nbits[3], 0};
    for (int d = 0; d < 4; d++) {
        int32_t *c = s->t.c[d];
        if (nbits[d] == 0) {
            for (int32_t i = 0; i < w; i++) c[i] = (int32_t)lo[d];
            continue;
        }
        const uint64_t m = nbits[d] == 64 ? ~0ull : ((1ull << nbits[d]) - 1u);
        for (int32_t i = 0; i < w; i++) c[i] = (int32_t)(lo[d] + (int64_t)((h_keys[i] >> sh[d]) & m));
    }
    for (int d = 0; d < VN_NPHYS; d++) sel_gather(s->t.lam[d], h_perm, w, h_sc);
    sel_gather(s->t.parent, h_perm, w, h_sc);
    sel_gather(s->t.shift_id, h_perm, w, h_sc);
    sel_gather(s->stat, h_perm, w, h_sc);
    s->t.n = w;
    if (scratch) vn_arena_release(a, mark); else vn_arena_destroy(a);
    return VN_OK;
}

extern "C" vn_status vn_gpu_select_apply(const vn_select_spec *spec, vn_survivors *s, vn_arena *arena,
                                         vn_select_stats *st, vn_counters *cnt) {
    if (!spec || !arena || !s || s->t.n < 0 || !s->flags || !s->cluster) return VN_EINVAL;
    if (spec->overflow < VN_OVF_DECLARE || spec->overflow > VN_OVF_ERROR) return VN_EINVAL;
    if (spec->cap_per_tile < 0 || spec->cap_per_cluster < 0) return VN_EINVAL;
    if (s->t.n > (int64_t)INT32_MAX) return VN_ENOTIMPL;
    for (int d = 0; d < VN_NDIM; d++) {
        if (spec->cluster_radius[d] < 0) return VN_EINVAL;
    }

    double t0 = sel_now_ns();
    vn_select_stats loc;
    memset(&loc, 0, sizeof loc);
    loc.n_in = s->t.n;
    vn_status ret = VN_OK;

    if (s->t.n == 0) {
        if (st) *st = loc;
        if (cnt) cnt->ns[VN_P_SELECT] += sel_now_ns() - t0;
        return VN_OK;
    }

    vn_status vs = vn_gpu_ensure_init();
    if (vs != VN_OK) return vs;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    size_t mark = vn_arena_mark(arena);
    int32_t n0 = (int32_t)s->t.n;

    /* 1+2. Single-pass order-preserving in-place host compaction + flag clear + sortedness + d2/d3 check!
     * Crucial: k_sel_compact_thresh uses warp-atomic scatter which scrambles sorted order when even 1 OOB
     * survivor is dropped, triggering 2x full-array host permutations + 5.7 GB unpinned PCIe + CUB sort
     * (~9 s on 202.6M-survivor tiles!). In-place sequential compaction avoids ALL H2D/D2H, preserves canonical
     * sorted order 100%, and detects already-sorted + has_d2/d3 in ONE cache-hot streaming pass! */
    int32_t *h_idx = NULL;
    int32_t n = n0;
    int flags_all_zero = 1;
    int fast_pre_sorted = 0;
    int fast_has_d2 = 0, fast_has_d3 = 0, fast_c3_zero = 1;
    int fast_checked = 0;

    if (n0 >= 4096) {
        const float thr_guard = spec->x * (1.0f - VN_THRESH_GUARD);
        float *hs = s->stat;
        uint32_t *hf = s->flags;
        int32_t *hc0 = s->t.c[0], *hc1 = s->t.c[1], *hc2 = s->t.c[2], *hc3 = s->t.c[3];
        double *hl0 = s->t.lam[0], *hl1 = s->t.lam[1], *hl2 = s->t.lam[2];
        int64_t *hpar = s->t.parent;
        uint32_t *hsid = s->t.shift_id;
        int32_t *haux = s->aux;
        int64_t n_pass = 0;
        int32_t w = 0;
        int sorted_ok = 1;
        int32_t c2_0 = 0, c3_0 = 0;
        for (int32_t i = 0; i < n0; i++) {
            float sv = hs[i];
            if (!(sv >= thr_guard)) continue;
            n_pass++;
            uint32_t fv = hf[i];
            if (fv & VN_SF_OUT_OF_BOX) continue;
            fv &= ~(uint32_t)(VN_SF_CLUSTER_HEAD | VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP | VN_SF_DECL_KEPT);
            if (fv) flags_all_zero = 0;
            int32_t v0 = hc0[i], v1 = hc1[i], v2 = hc2[i], v3 = hc3[i];
            if (w != i) {
                hc0[w] = v0; hc1[w] = v1; hc2[w] = v2; hc3[w] = v3;
                if (hl0) hl0[w] = hl0[i];
                if (hl1) hl1[w] = hl1[i];
                if (hl2) hl2[w] = hl2[i];
                if (hpar) hpar[w] = hpar[i];
                if (hsid) hsid[w] = hsid[i];
                hs[w] = sv;
                if (haux) haux[w] = haux[i];
            }
            hf[w] = fv;
            if (w == 0) {
                c2_0 = v2; c3_0 = v3;
                fast_c3_zero = (v3 == 0) ? 1 : 0;
            } else {
                if (v2 != c2_0) fast_has_d2 = 1;
                if (v3 != c3_0) { fast_has_d3 = 1; fast_c3_zero = 0; }
                if (sorted_ok) {
                    int32_t p0 = hc0[w - 1];
                    if (p0 != v0) { if (p0 > v0) sorted_ok = 0; }
                    else {
                        int32_t p1 = hc1[w - 1];
                        if (p1 != v1) { if (p1 > v1) sorted_ok = 0; }
                        else {
                            int32_t p2 = hc2[w - 1];
                            if (p2 != v2) { if (p2 > v2) sorted_ok = 0; }
                            else {
                                int32_t p3 = hc3[w - 1];
                                if (p3 != v3) { if (p3 > v3) sorted_ok = 0; }
                                else if (sel_surv_cmp_host(s, w - 1, w) > 0) sorted_ok = 0;
                            }
                        }
                    }
                }
            }
            w++;
        }
        vn_count(cnt, VN_U_SURVIVOR, (uint64_t)n_pass);
        s->t.n = w;
        n = w;
        fast_pre_sorted = sorted_ok;
        fast_checked = 1;
    }

    if (!fast_checked) {
        h_idx = (int32_t *)vn_arena_alloc(arena, (size_t)n0 * sizeof(int32_t), VN_ALIGN);
        if (!h_idx) { vn_arena_release(arena, mark); return VN_ENOMEM; }

        int64_t n_pass = 0, n_keep = 0;
        vs = sel_compact_threshold_impl(s->stat, s->flags, n0, spec->x, h_idx, &n_pass, &n_keep, 1);
        if (vs != VN_OK) { vn_arena_release(arena, mark); return vs; }
        vn_count(cnt, VN_U_SURVIVOR, (uint64_t)n_pass);

        n = (int32_t)n_keep;
        if (n > 0 && n < n0) {
            void *h_sc = vn_arena_alloc(arena, (size_t)n * 8u, VN_ALIGN);
            if (!h_sc) { vn_arena_release(arena, mark); return VN_ENOMEM; }
            sel_permute_host(s, h_idx, n, h_sc);
        }
        s->t.n = n;
        for (int32_t i = 0; i < n; i++) {
            uint32_t f = s->flags[i] & ~(uint32_t)(VN_SF_CLUSTER_HEAD | VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP | VN_SF_DECL_KEPT);
            s->flags[i] = f;
            if (f) flags_all_zero = 0;
        }
    }

    if (n == 0) {
        loc.n_out = 0;
        vn_arena_release(arena, mark);
        if (st) *st = loc;
        if (cnt) cnt->ns[VN_P_SELECT] += sel_now_ns() - t0;
        return VN_OK;
    }

    /* 2. Deterministic GPU CUB sort (skipped when fast fused pass already confirmed sorted order!). */
    if (!fast_pre_sorted) {
        vs = vn_gpu_survivors_sort(s, arena);
        if (vs == VN_ENOTIMPL) {
            vs = vn_survivors_sort_arena(s, arena);
        }
        if (vs != VN_OK) { vn_arena_release(arena, mark); return vs; }
    }

    /* Release prior combine/sort scratch on tight cards before large spatial-hash clustering workspace! */
    if ((size_t)n > 65536u && vn_gpu_vram_budget() < (12ULL << 30)) vn_gpu_scratch_release_all();

    /* 3. GPU spatial-hash lock-free union-find clustering + packed 64-bit atomicMax cluster heads. */
    int32_t rad[VN_NDIM];
    int allzero = 1;
    for (int d = 0; d < VN_NDIM; d++) allzero &= (spec->cluster_radius[d] == 0);
    for (int d = 0; d < VN_NDIM; d++) rad[d] = allzero ? 2 : spec->cluster_radius[d];

    uint32_t hsz = 1u;
    while (hsz < (uint32_t)(2 * n)) hsz <<= 1;

    size_t sort_tb = 0, scan_tb = 0;
    cub::DeviceRadixSort::SortPairs((void *)NULL, sort_tb, (uint64_t *)NULL, (uint64_t *)NULL,
                                    (int32_t *)NULL, (int32_t *)NULL, n, 0, 64, stream);
    cub::DeviceScan::InclusiveSum((void *)NULL, scan_tb, (uint32_t *)NULL, (uint32_t *)NULL, n, stream);
    size_t cub_tb = (sort_tb > scan_tb) ? sort_tb : scan_tb;

    size_t off_c0    = 0;
    size_t off_c1    = VN_ROUND_UP(off_c0 + (size_t)n * sizeof(int32_t), 64);
    size_t off_c2    = VN_ROUND_UP(off_c1 + (size_t)n * sizeof(int32_t), 64);
    size_t off_c3    = VN_ROUND_UP(off_c2 + (size_t)n * sizeof(int32_t), 64);
    size_t off_stat  = VN_ROUND_UP(off_c3 + (size_t)n * sizeof(int32_t), 64);
    size_t off_flags = VN_ROUND_UP(off_stat + (size_t)n * sizeof(float), 64);
    size_t off_cl    = VN_ROUND_UP(off_flags + (size_t)n * sizeof(uint32_t), 64);
    size_t off_cell0 = VN_ROUND_UP(off_cl + (size_t)n * sizeof(uint32_t), 64);
    size_t off_cell1 = VN_ROUND_UP(off_cell0 + (size_t)n * sizeof(int32_t), 64);
    size_t off_cell2 = VN_ROUND_UP(off_cell1 + (size_t)n * sizeof(int32_t), 64);
    size_t off_cell3 = VN_ROUND_UP(off_cell2 + (size_t)n * sizeof(int32_t), 64);
    size_t off_ck0   = VN_ROUND_UP(off_cell3 + (size_t)n * sizeof(int32_t), 64);
    size_t off_ck1   = VN_ROUND_UP(off_ck0 + (size_t)n * sizeof(uint64_t), 64);
    size_t off_ord0  = VN_ROUND_UP(off_ck1 + (size_t)n * sizeof(uint64_t), 64);
    size_t off_ord1  = VN_ROUND_UP(off_ord0 + (size_t)n * sizeof(int32_t), 64);
    size_t off_root  = VN_ROUND_UP(off_ord1 + (size_t)n * sizeof(int32_t), 64);
    size_t off_isr   = VN_ROUND_UP(off_root + (size_t)n * sizeof(int32_t), 64);
    size_t off_cid   = VN_ROUND_UP(off_isr + (size_t)n * sizeof(uint32_t), 64);
    size_t off_sz    = VN_ROUND_UP(off_cid + (size_t)n * sizeof(uint32_t), 64);
    size_t off_hpk   = VN_ROUND_UP(off_sz + (size_t)n * sizeof(int32_t), 64);
    size_t off_hkey  = VN_ROUND_UP(off_hpk + (size_t)n * sizeof(unsigned long long), 64);
    size_t off_ovf   = VN_ROUND_UP(off_hkey + (size_t)hsz * sizeof(int32_t), 64);
    size_t off_tb    = VN_ROUND_UP(off_ovf + 64u, 64);
    size_t tot_cl    = off_tb + cub_tb + 64u;

    uint8_t *d_cl_ws = NULL;
    vs = vn_gpu_scratch_get(2, tot_cl, (void **)&d_cl_ws);
    if (vs != VN_OK) {
        vn_arena_release(arena, mark);
        return (vs == VN_ENOMEM) ? VN_ENOTIMPL : vs; /* allow CPU select fallback on extreme survivor floods */
    }

    int32_t  *d_c0    = (int32_t *)(d_cl_ws + off_c0);
    int32_t  *d_c1    = (int32_t *)(d_cl_ws + off_c1);
    int32_t  *d_c2    = (int32_t *)(d_cl_ws + off_c2);
    int32_t  *d_c3    = (int32_t *)(d_cl_ws + off_c3);
    float    *d_stat  = (float *)(d_cl_ws + off_stat);
    uint32_t *d_flags = (uint32_t *)(d_cl_ws + off_flags);
    uint32_t *d_cl    = (uint32_t *)(d_cl_ws + off_cl);
    int32_t  *d_cell0 = (int32_t *)(d_cl_ws + off_cell0);
    int32_t  *d_cell1 = (int32_t *)(d_cl_ws + off_cell1);
    int32_t  *d_cell2 = (int32_t *)(d_cl_ws + off_cell2);
    int32_t  *d_cell3 = (int32_t *)(d_cl_ws + off_cell3);
    uint64_t *d_ck0   = (uint64_t *)(d_cl_ws + off_ck0);
    uint64_t *d_ck1   = (uint64_t *)(d_cl_ws + off_ck1);
    int32_t  *d_ord0  = (int32_t *)(d_cl_ws + off_ord0);
    int32_t  *d_ord1  = (int32_t *)(d_cl_ws + off_ord1);
    int32_t  *d_root  = (int32_t *)(d_cl_ws + off_root);
    uint32_t *d_isr   = (uint32_t *)(d_cl_ws + off_isr);
    uint32_t *d_cid   = (uint32_t *)(d_cl_ws + off_cid);
    int32_t  *d_sz    = (int32_t *)(d_cl_ws + off_sz);
    unsigned long long *d_hpk = (unsigned long long *)(d_cl_ws + off_hpk);
    int32_t  *d_hkey  = (int32_t *)(d_cl_ws + off_hkey);
    int32_t  *d_any_ovf = (int32_t *)(d_cl_ws + off_ovf);
    void     *d_tb    = (void *)(d_cl_ws + off_tb);

    int has_d2 = fast_has_d2, has_d3 = fast_has_d3;
    int c3_all_zero = fast_c3_zero;
    if (!fast_checked) {
        has_d2 = 0; has_d3 = 0;
        c3_all_zero = (s->t.c[3][0] == 0) ? 1 : 0;
        int32_t c2_0 = s->t.c[2][0], c3_0 = s->t.c[3][0];
        for (int32_t i = 1; i < n; i++) {
            if (s->t.c[2][i] != c2_0) { has_d2 = 1; if (has_d3) break; }
            if (s->t.c[3][i] != c3_0) { has_d3 = 1; c3_all_zero = 0; if (has_d2) break; }
        }
    }

    const int use_pin_sel = (vn_gpu_vram_budget() >= (12ULL << 30) && n >= 262144) ? 1 : 0;
    sel_h2d_fast(d_c0, s->t.c[0], (size_t)n * sizeof(int32_t), stream, use_pin_sel);
    sel_h2d_fast(d_c1, s->t.c[1], (size_t)n * sizeof(int32_t), stream, use_pin_sel);
    sel_h2d_fast(d_c2, s->t.c[2], (size_t)n * sizeof(int32_t), stream, use_pin_sel);
    if (c3_all_zero) cudaMemsetAsync(d_c3, 0, (size_t)n * sizeof(int32_t), stream);
    else sel_h2d_fast(d_c3, s->t.c[3], (size_t)n * sizeof(int32_t), stream, use_pin_sel);
    sel_h2d_fast(d_stat, s->stat, (size_t)n * sizeof(float), stream, use_pin_sel);
    if (flags_all_zero) cudaMemsetAsync(d_flags, 0, (size_t)n * sizeof(uint32_t), stream);
    else sel_h2d_fast(d_flags, s->flags, (size_t)n * sizeof(uint32_t), stream, use_pin_sel);
    cudaMemsetAsync(d_hkey, 0xFF, (size_t)hsz * sizeof(int32_t), stream); /* -1 */
    cudaMemsetAsync(d_sz, 0, (size_t)n * sizeof(int32_t), stream);
    cudaMemsetAsync(d_hpk, 0, (size_t)n * sizeof(unsigned long long), stream);
    cudaMemsetAsync(d_any_ovf, 0, sizeof(int32_t), stream);

    int blk = 256, grd = (n + blk - 1) / blk;
    k_sel_build_cells<<<grd, blk, 0, stream>>>(
        d_c0, d_c1, d_c2, d_c3, n, rad[0], rad[1], rad[2], rad[3],
        d_cell0, d_cell1, d_cell2, d_cell3, d_ck0, d_ord0, d_root);

    uint64_t *d_ck_s = d_ck0;
    int32_t *d_ord_s = d_ord0;
    if (n > 1) {
        cub::DeviceRadixSort::SortPairs(d_tb, sort_tb, d_ck0, d_ck1, d_ord0, d_ord1, n, 0, 64, stream);
        d_ck_s = d_ck1;
        d_ord_s = d_ord1;
    }

    k_sel_build_htable<<<grd, blk, 0, stream>>>(
        d_ck_s, d_ord_s, d_cell0, d_cell1, d_cell2, d_cell3, n, hsz - 1u, d_hkey);
    if (!has_d2 && !has_d3) {
        k_sel_uf_neighbors<0, 0><<<grd, blk, 0, stream>>>(
            d_c0, d_c1, d_c2, d_c3, d_cell0, d_cell1, d_cell2, d_cell3,
            d_ord_s, d_hkey, n, hsz - 1u, rad[0], rad[1], rad[2], rad[3], d_root);
    } else if (has_d2 && !has_d3) {
        k_sel_uf_neighbors<1, 0><<<grd, blk, 0, stream>>>(
            d_c0, d_c1, d_c2, d_c3, d_cell0, d_cell1, d_cell2, d_cell3,
            d_ord_s, d_hkey, n, hsz - 1u, rad[0], rad[1], rad[2], rad[3], d_root);
    } else if (!has_d2 && has_d3) {
        k_sel_uf_neighbors<0, 1><<<grd, blk, 0, stream>>>(
            d_c0, d_c1, d_c2, d_c3, d_cell0, d_cell1, d_cell2, d_cell3,
            d_ord_s, d_hkey, n, hsz - 1u, rad[0], rad[1], rad[2], rad[3], d_root);
    } else {
        k_sel_uf_neighbors<1, 1><<<grd, blk, 0, stream>>>(
            d_c0, d_c1, d_c2, d_c3, d_cell0, d_cell1, d_cell2, d_cell3,
            d_ord_s, d_hkey, n, hsz - 1u, rad[0], rad[1], rad[2], rad[3], d_root);
    }
    k_sel_uf_flatten<<<grd, blk, 0, stream>>>(d_root, n, d_isr);
    cub::DeviceScan::InclusiveSum(d_tb, scan_tb, d_isr, d_cid, n, stream);
    k_sel_cluster_stats<<<grd, blk, 0, stream>>>(d_root, d_stat, d_cid, n, d_sz, d_hpk, d_cl);
    k_sel_mark_heads<<<grd, blk, 0, stream>>>(d_root, d_hpk, d_sz, n, (int32_t)spec->cap_per_cluster, d_flags, d_any_ovf);

    uint32_t h_nc = 0;
    int32_t h_any_cl_ovf = 0;
    cudaMemcpyAsync(&h_nc, d_cid + (n - 1), sizeof(uint32_t), cudaMemcpyDeviceToHost, stream);
    cudaMemcpyAsync(&h_any_cl_ovf, d_any_ovf, sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
    sel_d2h_fast(s->cluster, d_cl, (size_t)n * sizeof(uint32_t), stream, use_pin_sel);
    sel_d2h_fast(s->flags, d_flags, (size_t)n * sizeof(uint32_t), stream, use_pin_sel);
    cudaError_t ce = cudaStreamSynchronize(stream);
    if (ce != cudaSuccess) { cudaGetLastError(); vn_arena_release(arena, mark); return VN_EBACKEND; }

    loc.n_clusters = (int64_t)h_nc;

    /* Fast exit when neither cap_per_cluster nor cap_per_tile can trigger: skips 884 MB D2H of h_root/h_sz/h_hpk! */
    const int need_tile_cap = (spec->cap_per_tile > 0 && (int64_t)n > spec->cap_per_tile);
    const int need_cl_cap   = (spec->cap_per_cluster > 0 && h_any_cl_ovf != 0);
    if (!need_cl_cap && !need_tile_cap) {
        loc.n_out = n;
        vn_arena_release(arena, mark);
        if (st) *st = loc;
        if (cnt) cnt->ns[VN_P_SELECT] += sel_now_ns() - t0;
        return VN_OK;
    }

    if (!h_idx) {
        h_idx = (int32_t *)vn_arena_alloc(arena, (size_t)n * sizeof(int32_t), VN_ALIGN);
        if (!h_idx) { vn_arena_release(arena, mark); return VN_ENOMEM; }
    }
    int32_t *h_root = (int32_t *)vn_arena_alloc(arena, (size_t)n * sizeof(int32_t), VN_ALIGN);
    int32_t *h_sz   = (int32_t *)vn_arena_alloc(arena, (size_t)n * sizeof(int32_t), VN_ALIGN);
    unsigned long long *h_hpk = (unsigned long long *)vn_arena_alloc(arena, (size_t)n * sizeof(unsigned long long), VN_ALIGN);
    uint8_t *h_keep = (uint8_t *)vn_arena_alloc(arena, (size_t)n, VN_ALIGN);
    if (!h_root || !h_sz || !h_hpk || !h_keep) { vn_arena_release(arena, mark); return VN_ENOMEM; }

    sel_d2h_fast(h_root, d_root, (size_t)n * sizeof(int32_t), stream, use_pin_sel);
    sel_d2h_fast(h_sz, d_sz, (size_t)n * sizeof(int32_t), stream, use_pin_sel);
    sel_d2h_fast(h_hpk, d_hpk, (size_t)n * sizeof(unsigned long long), stream, use_pin_sel);
    ce = cudaStreamSynchronize(stream);
    if (ce != cudaSuccess) { cudaGetLastError(); vn_arena_release(arena, mark); return VN_EBACKEND; }

    memset(h_keep, 1, (size_t)n);

    uint8_t *root_decl = (uint8_t *)vn_arena_alloc(arena, (size_t)n, VN_ALIGN);
    if (!root_decl) { vn_arena_release(arena, mark); return VN_ENOMEM; }

    /* 4. Per-cluster cap (O(n) via root_decl bitmask / O(n) root linked-list). */
    if (spec->cap_per_cluster > 0) {
        int any_ovf = 0;
        for (int32_t r = 0; r < n; r++) {
            if (h_root[r] == r && h_sz[r] > spec->cap_per_cluster) { any_ovf = 1; break; }
        }
        if (any_ovf) {
            if (spec->overflow == VN_OVF_DECLARE) {
                memset(root_decl, 0, (size_t)n);
                for (int32_t r = 0; r < n; r++) {
                    if (h_root[r] != r || h_sz[r] <= spec->cap_per_cluster) continue;
                    loc.n_overflows++;
                    root_decl[r] = 1;
                    loc.n_declared += h_sz[r];
                    vn_count(cnt, VN_U_CAP_OVERFLOW, 1);
                }
                for (int32_t i = 0; i < n; i++) {
                    if (root_decl[h_root[i]]) s->flags[i] |= VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP;
                }
            } else if (spec->overflow == VN_OVF_DROP_LOWEST) {
                int32_t *cl_head = (int32_t *)vn_arena_alloc(arena, (size_t)n * sizeof(int32_t), VN_ALIGN);
                int32_t *cl_next = (int32_t *)vn_arena_alloc(arena, (size_t)n * sizeof(int32_t), VN_ALIGN);
                if (!cl_head || !cl_next) { vn_arena_release(arena, mark); return VN_ENOMEM; }
                memset(cl_head, -1, (size_t)n * sizeof(int32_t));
                for (int32_t i = n - 1; i >= 0; i--) {
                    int32_t r = h_root[i];
                    if (h_sz[r] > spec->cap_per_cluster) {
                        cl_next[i] = cl_head[r];
                        cl_head[r] = i;
                    }
                }
                for (int32_t r = 0; r < n; r++) {
                    if (h_root[r] != r || h_sz[r] <= spec->cap_per_cluster) continue;
                    loc.n_overflows++;
                    int32_t m = 0;
                    for (int32_t i = cl_head[r]; i >= 0; i = cl_next[i]) h_idx[m++] = i;
                    if (m <= 64) {
                        for (int32_t a = 1; a < m; a++) {
                            int32_t v = h_idx[a];
                            float sv = s->stat[v];
                            int32_t b = a - 1;
                            while (b >= 0 && (s->stat[h_idx[b]] < sv || (s->stat[h_idx[b]] == sv && h_idx[b] > v))) {
                                h_idx[b + 1] = h_idx[b];
                                b--;
                            }
                            h_idx[b + 1] = v;
                        }
                    } else {
                        /* Heap partial sort or full sort via radix/merge: use iterative heapsort on (stat, -idx) min-heap?
                         * Simpler: sort by stat desc, idx asc using binary heapsort in-place (O(m log m), zero alloc). */
                        for (int32_t k = m / 2 - 1; k >= 0; k--) {
                            int32_t p = k;
                            for (;;) {
                                int32_t c = 2 * p + 1;
                                if (c >= m) break;
                                if (c + 1 < m) {
                                    float sa = s->stat[h_idx[c]], sb = s->stat[h_idx[c + 1]];
                                    if (sb < sa || (sb == sa && h_idx[c + 1] > h_idx[c])) c++;
                                }
                                float sp = s->stat[h_idx[p]], sc = s->stat[h_idx[c]];
                                if (sc < sp || (sc == sp && h_idx[c] > h_idx[p])) {
                                    int32_t tmp = h_idx[p]; h_idx[p] = h_idx[c]; h_idx[c] = tmp;
                                    p = c;
                                } else break;
                            }
                        }
                        for (int32_t end = m - 1; end > 0; end--) {
                            int32_t tmp = h_idx[0]; h_idx[0] = h_idx[end]; h_idx[end] = tmp;
                            int32_t p = 0;
                            for (;;) {
                                int32_t c = 2 * p + 1;
                                if (c >= end) break;
                                if (c + 1 < end) {
                                    float sa = s->stat[h_idx[c]], sb = s->stat[h_idx[c + 1]];
                                    if (sb < sa || (sb == sa && h_idx[c + 1] > h_idx[c])) c++;
                                }
                                float sp = s->stat[h_idx[p]], sc = s->stat[h_idx[c]];
                                if (sc < sp || (sc == sp && h_idx[c] > h_idx[p])) {
                                    int32_t t2 = h_idx[p]; h_idx[p] = h_idx[c]; h_idx[c] = t2;
                                    p = c;
                                } else break;
                            }
                        }
                    }
                    for (int32_t j = (int32_t)spec->cap_per_cluster; j < m; j++) h_keep[h_idx[j]] = 0;
                }
            } else {
                for (int32_t r = 0; r < n; r++) {
                    if (h_root[r] != r || h_sz[r] <= spec->cap_per_cluster) continue;
                    loc.n_overflows++;
                    ret = VN_ECAP;
                }
            }
        }
    }

    /* 5. Per-tile cap on undeclared survivors (O(n) declare + 4096-bin GPU histogram top-K for DROP_LOWEST!). */
    if (spec->cap_per_tile > 0 && ret == VN_OK) {
        int64_t live = 0;
        for (int32_t i = 0; i < n; i++) live += h_keep[i] && !(s->flags[i] & VN_SF_CAP_DECLARED);
        if (live > spec->cap_per_tile) {
            if (spec->overflow == VN_OVF_DECLARE) {
                sel_ovf_root_t *ovf = (sel_ovf_root_t *)vn_arena_alloc(arena, (size_t)n * sizeof *ovf, VN_ALIGN);
                if (!ovf) { vn_arena_release(arena, mark); return VN_ENOMEM; }
                int32_t m = 0;
                for (int32_t r = 0; r < n; r++) {
                    if (h_root[r] == r && !(s->flags[r] & VN_SF_CAP_DECLARED)) {
                        uint32_t hd = 0xFFFFFFFFu - (uint32_t)(h_hpk[r] & 0xFFFFFFFFULL);
                        ovf[m].root = r;
                        ovf[m].size = h_sz[r];
                        ovf[m].hstat = s->stat[hd];
                        m++;
                    }
                }
                qsort(ovf, (size_t)m, sizeof *ovf, cmp_ovf_root);
                memset(root_decl, 0, (size_t)n);
                for (int32_t j = 0; j < m && live > spec->cap_per_tile; j++) {
                    int32_t r = ovf[j].root;
                    root_decl[r] = 1;
                    live -= ovf[j].size;
                    loc.n_declared += ovf[j].size;
                    loc.n_overflows++;
                    vn_count(cnt, VN_U_CAP_OVERFLOW, 1);
                }
                for (int32_t i = 0; i < n; i++) {
                    if (root_decl[h_root[i]]) s->flags[i] |= VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP;
                }
            } else if (spec->overflow == VN_OVF_DROP_LOWEST) {
                /* Use our GPU 4096-bin radix histogram top-K selector! */
                uint8_t *d_keep = NULL;
                int32_t *d_topk = NULL;
                vs = vn_gpu_scratch_get(3, (size_t)n + 64u + (size_t)spec->cap_per_tile * sizeof(int32_t),
                                        (void **)&d_keep);
                if (vs == VN_OK) {
                    d_topk = (int32_t *)(d_keep + VN_ROUND_UP((size_t)n, 64));
                    cudaMemcpyAsync(d_keep, h_keep, (size_t)n, cudaMemcpyHostToDevice, stream);
                    vs = gpu_topk_hist_dev(stream, d_stat, d_keep, n, (int32_t)spec->cap_per_tile, d_topk, 4);
                }
                if (vs != VN_OK) { vn_arena_release(arena, mark); return vs; }
                cudaMemcpyAsync(h_idx, d_topk, (size_t)spec->cap_per_tile * sizeof(int32_t),
                                cudaMemcpyDeviceToHost, stream);
                cudaStreamSynchronize(stream);
                memset(h_keep, 0, (size_t)n);
                for (int64_t j = 0; j < spec->cap_per_tile; j++) h_keep[h_idx[j]] = 1;
                loc.n_overflows++;
            } else {
                loc.n_overflows++;
                ret = VN_ECAP;
            }
        }
    }

    /* 6. Final compaction for DROP_LOWEST + cluster head re-mark. */
    if (spec->overflow == VN_OVF_DROP_LOWEST) {
        int32_t m = 0;
        for (int32_t i = 0; i < n; i++) {
            if (!h_keep[i]) continue;
            if (m != i) {
                for (int d = 0; d < VN_NDIM; d++) s->t.c[d][m] = s->t.c[d][i];
                for (int d = 0; d < VN_NPHYS; d++) s->t.lam[d][m] = s->t.lam[d][i];
                s->t.parent[m] = s->t.parent[i];
                s->t.shift_id[m] = s->t.shift_id[i];
                s->stat[m] = s->stat[i];
                s->flags[m] = s->flags[i];
                s->cluster[m] = s->cluster[i];
                if (s->aux) s->aux[m] = s->aux[i];
            }
            m++;
        }
        s->t.n = m;
        for (int32_t i = 0; i < m; i++) s->flags[i] &= ~(uint32_t)VN_SF_CLUSTER_HEAD;
        int32_t *best = (int32_t *)vn_arena_alloc(arena, (size_t)(loc.n_clusters + 1) * sizeof(int32_t), VN_ALIGN);
        if (!best) { vn_arena_release(arena, mark); return VN_ENOMEM; }
        for (int64_t c = 0; c <= loc.n_clusters; c++) best[c] = -1;
        for (int32_t i = 0; i < m; i++) {
            int64_t c = s->cluster[i];
            if (best[c] < 0 || s->stat[i] > s->stat[best[c]]) best[c] = i;
        }
        for (int64_t c = 1; c <= loc.n_clusters; c++)
            if (best[c] >= 0) s->flags[best[c]] |= VN_SF_CLUSTER_HEAD;
    }

    loc.n_out = s->t.n;
    vn_arena_release(arena, mark);
    if (st) *st = loc;
    if (cnt) cnt->ns[VN_P_SELECT] += sel_now_ns() - t0;
    return ret;
}
