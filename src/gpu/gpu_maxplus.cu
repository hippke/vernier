/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_maxplus.cu -- CUDA implementation of MAXPLUS_TRACK (`cuda_maxplus`, Lever 7a).
 *
 * Exact fp32-tolerance twin of src/combine/maxplus.c (power spectra emission, J=0 and J=1):
 *  - Shared-memory tiled running-max + emission-add kernel for small/medium windows (W = d_plus + d_minus + 1 <= 65),
 *    including SHV delta=[1,1] (3-point stencil in shared memory, 1 coalesced read of V + 1 coalesced read of sp);
 *  - Exact GPU van Herk / Gil-Werman O(1)/cell prefix/suffix max fallback for arbitrarily large W (e.g. J_cells);
 *  - Fused final-step threshold scan + warp-aggregated survivor compaction (`__ballot_sync` + warp `atomicAdd`)
 *    emitting exact `aux = k` end-cell index for vn_maxplus_traceback compatibility.
 */
#include <cuda_runtime.h>
#include <cuda_fp16.h>
#include <cub/cub.cuh>

#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "gpu_internal.h"

extern "C" {
#include "../combine/combine_internal.h"
}

typedef struct {
    int32_t c0;
    int32_t c1;
    int32_t c2;
    int32_t c3;
    int32_t aux;
    float stat;
} vn_gmp_surv_t;

__global__ void k_mp_unpack_keys(const vn_gmp_surv_t *__restrict__ surv, int32_t n,
                                 uint32_t *__restrict__ keys, float *__restrict__ vals) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= n) return;
    keys[i] = (uint32_t)surv[i].aux;
    vals[i] = surv[i].stat;
}

typedef struct {
    int64_t row_base; /* float offset into sp->data, or -1 if inactive */
    int64_t b0;       /* integer bin start when unit_step == 1 */
    double x0;        /* fractional start when unit_step == 0 */
    double fstep_b;   /* step in bins when unit_step == 0 */
    int32_t unit_step;
} vn_gmp_seg_t;

typedef struct {
    double t_mid;
    double u_s;
    int64_t k0;
    float A, B, C;
    int32_t active;
    int32_t ci;
    float col_cr, col_sr;
} vn_gmp_coh_seg_t;

__device__ __forceinline__ float gmp_sinc_f(float x) {
    if (fabsf(x) < 1.0e-6f) return 1.0f;
    float s, c;
    sincospif(x, &s, &c);
    return s / (3.14159265358979323846f * x);
}

__global__ void k_mp_coh_emit(const float4 *__restrict__ sp_data4, size_t det_stride4, size_t seg_stride4,
                              size_t col_stride4, int32_t n_det_out, int64_t row_len, int32_t pad_bins,
                              int32_t P, double inv_df_seg, double m2,
                              const vn_gmp_coh_seg_t *__restrict__ csegs, int32_t s_start, int32_t N, int32_t G,
                              double f0, double fd, double fdd, double f_step, int32_t Nf,
                              float *__restrict__ coh_emit, int32_t coh_stride) {
    int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    int32_t g = (int32_t)blockIdx.y;
    if (k >= Nf || g >= N) return;

    double f = f0 + (double)k * f_step;
    int32_t s0 = g * G;
    int use_d4 = (P == 1);

    float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
    float A = 0.0f, B = 0.0f, C = 0.0f;

    for (int32_t j = 0; j < G; j++) {
        vn_gmp_coh_seg_t M = csegs[s0 + j];
        if (!M.active) continue;
        double t = M.t_mid;
        double nu = fma(0.5 * t * t, fdd, fma(t, fd, f));
        double ph = f * t + 0.5 * fd * t * t + (fdd / 6.0) * t * t * t + 0.5 * (fd + fdd * t) * m2;
        ph -= floor(ph + 0.5);
        float zr, zi;
        sincospif(-2.0f * (float)ph, &zi, &zr);
        float cr = zr * M.col_cr - zi * M.col_sr;
        float sr = zr * M.col_sr + zi * M.col_cr;

        double bx = nu * inv_df_seg - M.u_s;
        int32_t s_abs = s_start + s0 + j;
        if (use_d4) {
            double x = bx - (double)M.k0 + (double)pad_bins;
            int64_t kf = (int64_t)floor(x);
            float frac = (float)(x - (double)kf);
            if (kf - 1 >= 0 && kf + 2 < row_len) {
                float4 zsum = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
                float w_norm2 = 0.0f;
                for (int t4 = 0; t4 < 4; t4++) {
                    float dx = frac - (float)(t4 - 1);
                    float w = gmp_sinc_f(dx);
                    w_norm2 += w * w;
                    int64_t bi = kf + (t4 - 1);
                    size_t base = (size_t)s_abs * seg_stride4 + (size_t)M.ci * col_stride4 + (size_t)bi;
                    float4 zv = __ldg(sp_data4 + base);
                    for (int32_t d = 1; d < n_det_out; d++) {
                        float4 zd = __ldg(sp_data4 + (size_t)d * det_stride4 + base);
                        zv.x += zd.x; zv.y += zd.y; zv.z += zd.z; zv.w += zd.w;
                    }
                    zsum.x = fmaf(zv.x, w, zsum.x);
                    zsum.y = fmaf(zv.y, w, zsum.y);
                    zsum.z = fmaf(zv.z, w, zsum.z);
                    zsum.w = fmaf(zv.w, w, zsum.w);
                }
                float inv_n = (w_norm2 > 1.0e-12f) ? rsqrtf(w_norm2) : 1.0f;
                zsum.x *= inv_n; zsum.y *= inv_n; zsum.z *= inv_n; zsum.w *= inv_n;
                far = fmaf(zsum.x, cr, fmaf(-zsum.y, sr, far));
                fai = fmaf(zsum.x, sr, fmaf( zsum.y, cr, fai));
                fbr = fmaf(zsum.z, cr, fmaf(-zsum.w, sr, fbr));
                fbi = fmaf(zsum.z, sr, fmaf( zsum.w, cr, fbi));
                A += M.A; B += M.B; C += M.C;
            }
        } else {
            int64_t b = (int64_t)floor(bx + 0.5) - M.k0 + (int64_t)pad_bins;
            if ((uint64_t)b < (uint64_t)row_len) {
                size_t base = (size_t)s_abs * seg_stride4 + (size_t)M.ci * col_stride4 + (size_t)b;
                float4 zv = __ldg(sp_data4 + base);
                for (int32_t d = 1; d < n_det_out; d++) {
                    float4 zd = __ldg(sp_data4 + (size_t)d * det_stride4 + base);
                    zv.x += zd.x; zv.y += zd.y; zv.z += zd.z; zv.w += zd.w;
                }
                far = fmaf(zv.x, cr, fmaf(-zv.y, sr, far));
                fai = fmaf(zv.x, sr, fmaf( zv.y, cr, fai));
                fbr = fmaf(zv.z, cr, fmaf(-zv.w, sr, fbr));
                fbi = fmaf(zv.z, sr, fmaf( zv.w, cr, fbi));
                A += M.A; B += M.B; C += M.C;
            }
        }
    }

    double Ad = (double)A, Bd = (double)B, Cd = (double)C;
    double D = Ad * Bd - Cd * Cd;
    float twoF = 0.0f;
    if (D > 1.0e-12 * (Ad * Bd + 1.0e-300)) {
        double far_d = (double)far, fai_d = (double)fai, fbr_d = (double)fbr, fbi_d = (double)fbi;
        twoF = (float)(2.0 * (Bd * (far_d * far_d + fai_d * fai_d) + Ad * (fbr_d * fbr_d + fbi_d * fbi_d) -
                              2.0 * Cd * (far_d * fbr_d + fai_d * fbi_d)) / D);
    }
    coh_emit[(size_t)g * (size_t)coh_stride + (size_t)k] = twoF;
}

template <typename SpT>
__device__ __forceinline__ float gmp_read_sp(const SpT *p);

template <>
__device__ __forceinline__ float gmp_read_sp<float>(const float *p) { return __ldg(p); }

template <>
__device__ __forceinline__ float gmp_read_sp<__half>(const __half *p) { return __half2float(__ldg(p)); }

template <typename SpT>
__device__ __forceinline__ float gmp_load_emit(const SpT *__restrict__ sp_data, int64_t row_len,
                                               const vn_gmp_seg_t S, int32_t k, float fp16_centre) {
    if (S.row_base < 0) return 0.0f;
    int64_t idx = S.unit_step ? (S.b0 + (int64_t)k)
                              : (int64_t)floor(S.x0 + (double)k * S.fstep_b + 0.5);
    if ((uint64_t)idx >= (uint64_t)row_len) return -fp16_centre;
    return gmp_read_sp<SpT>(sp_data + (size_t)S.row_base + (size_t)idx);
}

__device__ __forceinline__ void gmp_emit_warp(bool pass, int32_t c0, int32_t c1, int32_t c2, int32_t c3,
                                              int32_t aux, float val,
                                              int32_t *d_nsurv, vn_gmp_surv_t *d_surv, int32_t max_surv) {
    unsigned mask = __ballot_sync(__activemask(), pass);
    if (!mask) return;
    int lane = threadIdx.x & 31;
    int leader = __ffs(mask) - 1;
    int base = 0;
    if (lane == leader) base = atomicAdd(d_nsurv, __popc(mask));
    base = __shfl_sync(__activemask(), base, leader);
    if (pass) {
        int pos = base + __popc(mask & ((1u << lane) - 1u));
        if (pos < max_surv) {
            d_surv[pos].c0 = c0;
            d_surv[pos].c1 = c1;
            d_surv[pos].c2 = c2;
            d_surv[pos].c3 = c3;
            d_surv[pos].aux = aux;
            d_surv[pos].stat = val;
        }
    }
}

/* ---- init g = 0: load initial emission row into V0 (and V1 if J=1) ---------------------------------------------- */
template <typename SpT>
__global__ void k_mp_init(const SpT *__restrict__ sp_data, int64_t row_len, vn_gmp_seg_t S,
                          int32_t Nf, int32_t J, float fp16_centre, float *__restrict__ V0, float *__restrict__ V1) {
    int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (k >= Nf) return;
    float v = gmp_load_emit<SpT>(sp_data, row_len, S, k, fp16_centre);
    V0[k] = v;
    if (J == 1) V1[k] = v;
}

/* ---- specialized ultra-slim DP for unit_step==1, a==1, b==1, N<=32: tile_out=1024 (4 elems/thread), 256-bin cnts! */
typedef struct {
    int64_t ptr_off[32]; /* row_base + b0, or INT64_MIN if inactive */
    int64_t b0[32];
} vn_gmp_u1_cfg_t;

template <typename SpT>
__global__ __launch_bounds__(256, 4)
void k_mp_fused_j0_unit_d1(const SpT *__restrict__ sp_data, int64_t row_len,
                           vn_gmp_u1_cfg_t cfg, int32_t N, int32_t Nf,
                           int32_t all_in_bounds, float fp16_centre, float thr,
                           float *__restrict__ V_out, int32_t *__restrict__ d_blk_cnt256) {
    __shared__ float sh0[1088];
    __shared__ float sh1[1088];
    __shared__ int32_t sh_wcnt[4][8];

    const int32_t T_steps = N - 1;
    const int32_t H = T_steps;
    const int32_t tile_len = 1024 + 2 * H;
    const int32_t blk0 = (int32_t)blockIdx.x * 1024;
    const int32_t base_k = blk0 - H;
    const int tid = (int)threadIdx.x;
    const int warp = tid >> 5;
    const int lane = tid & 31;

    auto load_g = [&](int32_t g, int32_t gk) -> float {
        int64_t po = cfg.ptr_off[g];
        if (po == INT64_MIN) return 0.0f;
        if (!all_in_bounds) {
            int64_t idx = cfg.b0[g] + (int64_t)gk;
            if ((uint64_t)idx >= (uint64_t)row_len) return -fp16_centre;
        }
        return gmp_read_sp<SpT>(sp_data + (size_t)(po + (int64_t)gk));
    };

    float *src = sh0;
    float *dst = sh1;
    for (int i = tid; i < tile_len; i += 256) {
        int32_t gk = base_k + i;
        src[i] = (gk >= 0 && gk < Nf) ? load_g(0, gk) : -FLT_MAX;
    }
    __syncthreads();

    for (int32_t step = 0; step < T_steps - 1; step++) {
        const int32_t g = 1 + step;
        const int32_t lo_i = step + 1;
        const int32_t hi_i = tile_len - (step + 1);
        const int64_t po = cfg.ptr_off[g];
        const int64_t b0g = cfg.b0[g];
        for (int i = lo_i + tid; i < hi_i; i += 256) {
            int32_t gk = base_k + i;
            if (gk >= 0 && gk < Nf) {
                float m = fmaxf(fmaxf(src[i - 1], src[i]), src[i + 1]);
                float e = 0.0f;
                if (po != INT64_MIN) {
                    if (all_in_bounds || (uint64_t)(b0g + (int64_t)gk) < (uint64_t)row_len) {
                        e = gmp_read_sp<SpT>(sp_data + (size_t)(po + (int64_t)gk));
                    } else {
                        e = -fp16_centre;
                    }
                }
                dst[i] = m + e;
            } else {
                dst[i] = -FLT_MAX;
            }
        }
        float *sw = src; src = dst; dst = sw;
        __syncthreads();
    }

    const int32_t g_last = N - 1;
    const int32_t n_blk256 = (Nf + 255) >> 8;
    const int32_t b256_base = (int32_t)blockIdx.x * 4;
    #pragma unroll
    for (int q = 0; q < 4; q++) {
        int32_t k = blk0 + q * 256 + tid;
        bool pass = false;
        if (k < Nf) {
            int32_t c = H + q * 256 + tid;
            float val = fmaxf(fmaxf(src[c - 1], src[c]), src[c + 1]) + load_g(g_last, k);
            V_out[k] = val;
            pass = (val >= thr);
        }
        unsigned mask = __ballot_sync(0xFFFFFFFFu, pass);
        if (lane == 0) sh_wcnt[q][warp] = __popc(mask);
    }
    __syncthreads();
    if (tid < 4 && (b256_base + tid) < n_blk256) {
        d_blk_cnt256[b256_base + tid] =
            sh_wcnt[tid][0] + sh_wcnt[tid][1] + sh_wcnt[tid][2] + sh_wcnt[tid][3] +
            sh_wcnt[tid][4] + sh_wcnt[tid][5] + sh_wcnt[tid][6] + sh_wcnt[tid][7];
    }
}

/* ---- 1-block exclusive prefix sum for <= 4096 256-bin blocks (Nf <= 1M): replaces cub::DeviceScan! -------------- */
__global__ void k_mp_scan_1blk(const int32_t *__restrict__ d_cnt, int32_t n_blk,
                               int32_t *__restrict__ d_off) {
    typedef cub::BlockScan<int32_t, 512> BlockScan;
    __shared__ typename BlockScan::TempStorage temp_storage;
    int32_t vals[8];
    const int tid = (int)threadIdx.x;
    #pragma unroll
    for (int i = 0; i < 8; i++) {
        int32_t idx = tid * 8 + i;
        vals[i] = (idx < n_blk) ? d_cnt[idx] : 0;
    }
    int32_t total = 0;
    BlockScan(temp_storage).ExclusiveSum(vals, vals, total);
    #pragma unroll
    for (int i = 0; i < 8; i++) {
        int32_t idx = tid * 8 + i;
        if (idx < n_blk) d_off[idx] = vals[i];
    }
    if (tid == 0) d_off[n_blk] = total;
}

/* ---- 256-bin order-preserving uint8_t scatter: cuts survivor k D2H traffic 4x (1 B/surv vs 4 B/surv)! ----------- */
__global__ void k_mp_scatter_u8(const float *__restrict__ V_final, int32_t Nf, float thr, float fp16_bias,
                                const int32_t *__restrict__ d_blk_cnt,
                                const int32_t *__restrict__ d_blk_off,
                                uint8_t *__restrict__ d_k8, float *__restrict__ d_vout) {
    const int32_t b = (int32_t)blockIdx.x;
    if (d_blk_cnt[b] == 0) return;
    __shared__ int32_t sh_wcnt[8];
    const int tid = (int)threadIdx.x;
    const int warp = tid >> 5;
    const int lane = tid & 31;
    const int32_t k = (b << 8) + tid;

    float v = (k < Nf) ? __ldg(V_final + k) : -FLT_MAX;
    bool pass = (k < Nf && v >= thr);
    unsigned mask = __ballot_sync(0xFFFFFFFFu, pass);
    if (lane == 0) sh_wcnt[warp] = __popc(mask);
    __syncthreads();
    if (tid == 0) {
        int32_t acc = d_blk_off[b];
        #pragma unroll
        for (int w = 0; w < 8; w++) {
            int32_t c = sh_wcnt[w];
            sh_wcnt[w] = acc;
            acc += c;
        }
    }
    __syncthreads();
    if (pass) {
        int32_t pos = sh_wcnt[warp] + __popc(mask & ((1u << lane) - 1u));
        d_k8[pos] = (uint8_t)tid;
        d_vout[pos] = v + fp16_bias;
    }
}

/* ---- multi-step fused shared-memory DP (ILP=2, tile_out=512, order-preserving block count for n_base==1!) ------- */
template <typename SpT>
__global__ void k_mp_fused_j0_ordered(const float *__restrict__ V_in, const SpT *__restrict__ sp_data,
                                      int64_t row_len, const vn_gmp_seg_t *__restrict__ segs,
                                      int32_t g_first_trans, int32_t T_steps, int32_t Nf, int32_t a, int32_t b,
                                      int32_t is_first, int32_t is_last, float fp16_centre, float thr,
                                      float *__restrict__ V_out, int32_t *__restrict__ d_blk_cnt) {
    __shared__ float sh0[768];
    __shared__ float sh1[768];
    __shared__ int32_t sh_wcnt[8];
    const int32_t H_L = T_steps * a;
    const int32_t H_R = T_steps * b;
    const int32_t tile_len = 512 + H_L + H_R;
    const int32_t blk0 = (int32_t)blockIdx.x * 512;
    const int32_t base_k = blk0 - H_L;
    const int tid = (int)threadIdx.x;

    float *src = sh0;
    float *dst = sh1;
    const vn_gmp_seg_t s_init = segs[0];
    for (int i = tid; i < tile_len; i += 256) {
        int32_t gk = base_k + i;
        if (gk >= 0 && gk < Nf) {
            src[i] = is_first ? gmp_load_emit<SpT>(sp_data, row_len, s_init, gk, fp16_centre) : __ldg(V_in + gk);
        } else {
            src[i] = -FLT_MAX;
        }
    }
    __syncthreads();

    for (int32_t step = 0; step < T_steps - 1; step++) {
        const vn_gmp_seg_t sg = segs[g_first_trans + step];
        const int32_t lo_i = (step + 1) * a;
        const int32_t hi_i = tile_len - (step + 1) * b;
        for (int i = lo_i + tid; i < hi_i; i += 256) {
            int32_t gk = base_k + i;
            if (gk >= 0 && gk < Nf) {
                float m = src[i - a];
                if (a == 1 && b == 1) {
                    m = fmaxf(fmaxf(m, src[i]), src[i + 1]);
                } else {
                    for (int d = -a + 1; d <= b; d++) m = fmaxf(m, src[i + d]);
                }
                dst[i] = m + gmp_load_emit<SpT>(sp_data, row_len, sg, gk, fp16_centre);
            } else {
                dst[i] = -FLT_MAX;
            }
        }
        float *sw = src; src = dst; dst = sw;
        __syncthreads();
    }

    const vn_gmp_seg_t sg_last = segs[g_first_trans + T_steps - 1];
    int32_t k0 = blk0 + tid;
    int32_t k1 = blk0 + tid + 256;
    bool p0 = false, p1 = false;
    if (k0 < Nf) {
        int32_t c0 = H_L + tid;
        float m = src[c0 - a];
        if (a == 1 && b == 1) m = fmaxf(fmaxf(m, src[c0]), src[c0 + 1]);
        else for (int d = -a + 1; d <= b; d++) m = fmaxf(m, src[c0 + d]);
        float val = m + gmp_load_emit<SpT>(sp_data, row_len, sg_last, k0, fp16_centre);
        V_out[k0] = val;
        p0 = is_last && (val >= thr);
    }
    if (k1 < Nf) {
        int32_t c1 = H_L + tid + 256;
        float m = src[c1 - a];
        if (a == 1 && b == 1) m = fmaxf(fmaxf(m, src[c1]), src[c1 + 1]);
        else for (int d = -a + 1; d <= b; d++) m = fmaxf(m, src[c1 + d]);
        float val = m + gmp_load_emit<SpT>(sp_data, row_len, sg_last, k1, fp16_centre);
        V_out[k1] = val;
        p1 = is_last && (val >= thr);
    }
    if (is_last) {
        unsigned m0 = __ballot_sync(0xFFFFFFFFu, p0);
        unsigned m1 = __ballot_sync(0xFFFFFFFFu, p1);
        if ((tid & 31) == 0) sh_wcnt[tid >> 5] = __popc(m0) + __popc(m1);
        __syncthreads();
        if (tid == 0) {
            int32_t tot = sh_wcnt[0] + sh_wcnt[1] + sh_wcnt[2] + sh_wcnt[3] +
                          sh_wcnt[4] + sh_wcnt[5] + sh_wcnt[6] + sh_wcnt[7];
            d_blk_cnt[blockIdx.x] = tot;
        }
    }
}

/* Order-preserving scatter of (k, val) for all blocks with d_blk_cnt[b] > 0: output is 100% sorted by k! */
__global__ void k_mp_scatter_ordered(const float *__restrict__ V_final, int32_t Nf, float thr, float fp16_bias,
                                     const int32_t *__restrict__ d_blk_cnt,
                                     const int32_t *__restrict__ d_blk_off,
                                     uint32_t *__restrict__ d_kout, float *__restrict__ d_vout) {
    int32_t b = (int32_t)blockIdx.x;
    if (d_blk_cnt[b] == 0) return;
    __shared__ int32_t sh_wcnt[16];
    const int tid = (int)threadIdx.x;
    const int warp = tid >> 5;
    const int lane = tid & 31;
    const int32_t blk0 = b * 512;

    int32_t k0 = blk0 + tid;
    int32_t k1 = blk0 + tid + 256;
    float v0 = (k0 < Nf) ? __ldg(V_final + k0) : -FLT_MAX;
    float v1 = (k1 < Nf) ? __ldg(V_final + k1) : -FLT_MAX;
    bool p0 = (k0 < Nf && v0 >= thr);
    bool p1 = (k1 < Nf && v1 >= thr);

    unsigned m0 = __ballot_sync(0xFFFFFFFFu, p0);
    unsigned m1 = __ballot_sync(0xFFFFFFFFu, p1);
    if (lane == 0) {
        sh_wcnt[warp] = __popc(m0);
        sh_wcnt[8 + warp] = __popc(m1);
    }
    __syncthreads();
    if (tid == 0) {
        int32_t acc = d_blk_off[b];
        for (int i = 0; i < 16; i++) {
            int32_t c = sh_wcnt[i];
            sh_wcnt[i] = acc;
            acc += c;
        }
    }
    __syncthreads();
    if (p0) {
        int32_t pos = sh_wcnt[warp] + __popc(m0 & ((1u << lane) - 1u));
        d_kout[pos] = (uint32_t)k0;
        d_vout[pos] = v0 + fp16_bias;
    }
    if (p1) {
        int32_t pos = sh_wcnt[8 + warp] + __popc(m1 & ((1u << lane) - 1u));
        d_kout[pos] = (uint32_t)k1;
        d_vout[pos] = v1 + fp16_bias;
    }
}

/* ---- multi-step fused shared-memory DP for J=0, small (a, b): 0 intermediate global writes! --------------------- */
template <typename SpT>
__global__ void k_mp_fused_j0_smem(const float *__restrict__ V_in, const SpT *__restrict__ sp_data,
                                   int64_t row_len, const vn_gmp_seg_t *__restrict__ segs,
                                   int32_t g_first_trans, int32_t T_steps, int32_t Nf, int32_t a, int32_t b,
                                   int32_t is_first, int32_t is_last,
                                   int32_t c0_lo, int32_t c0_step, int32_t c1, int32_t c2, int32_t c3,
                                   float fp16_centre, float thr, float fp16_bias,
                                   float *__restrict__ V_out,
                                   int32_t *__restrict__ d_nsurv, vn_gmp_surv_t *__restrict__ d_surv, int32_t max_surv) {
    __shared__ float sh0[512];
    __shared__ float sh1[512];
    const int32_t H_L = T_steps * a;
    const int32_t H_R = T_steps * b;
    const int32_t tile_len = 256 + H_L + H_R;
    const int32_t blk0 = (int32_t)blockIdx.x * 256;
    const int32_t base_k = blk0 - H_L;
    const int tid = (int)threadIdx.x;

    float *src = sh0;
    float *dst = sh1;
    const vn_gmp_seg_t s_init = segs[0];
    for (int i = tid; i < tile_len; i += 256) {
        int32_t gk = base_k + i;
        if (gk >= 0 && gk < Nf) {
            src[i] = is_first ? gmp_load_emit<SpT>(sp_data, row_len, s_init, gk, fp16_centre) : __ldg(V_in + gk);
        } else {
            src[i] = -FLT_MAX;
        }
    }
    __syncthreads();

    for (int32_t step = 0; step < T_steps - 1; step++) {
        const vn_gmp_seg_t sg = segs[g_first_trans + step];
        const int32_t lo_i = (step + 1) * a;
        const int32_t hi_i = tile_len - (step + 1) * b;
        for (int i = lo_i + tid; i < hi_i; i += 256) {
            int32_t gk = base_k + i;
            if (gk >= 0 && gk < Nf) {
                float m = src[i - a];
                if (a == 1 && b == 1) {
                    m = fmaxf(fmaxf(m, src[i]), src[i + 1]);
                } else {
                    for (int d = -a + 1; d <= b; d++) m = fmaxf(m, src[i + d]);
                }
                dst[i] = m + gmp_load_emit<SpT>(sp_data, row_len, sg, gk, fp16_centre);
            } else {
                dst[i] = -FLT_MAX;
            }
        }
        float *sw = src; src = dst; dst = sw;
        __syncthreads();
    }

    /* Final step of this chunk: outputs directly for [blk0, blk0 + 256) */
    const vn_gmp_seg_t sg_last = segs[g_first_trans + T_steps - 1];
    const int32_t k = blk0 + tid;
    bool pass = false;
    float val = 0.0f;
    if (k < Nf) {
        int32_t center = H_L + tid;
        float m = src[center - a];
        if (a == 1 && b == 1) {
            m = fmaxf(fmaxf(m, src[center]), src[center + 1]);
        } else {
            for (int d = -a + 1; d <= b; d++) m = fmaxf(m, src[center + d]);
        }
        val = m + gmp_load_emit<SpT>(sp_data, row_len, sg_last, k, fp16_centre);
        if (!is_last) {
            V_out[k] = val;
        } else {
            pass = (val >= thr);
        }
    }
    if (is_last) {
        gmp_emit_warp(pass, c0_lo + k * c0_step, c1, c2, c3, k, val + fp16_bias, d_nsurv, d_surv, max_surv);
    }
}

/* ---- fast shared-memory fused running-max + emit-add for J=0, a <= 32, b <= 32 ---------------------------------- */
template <typename SpT>
__global__ void k_mp_step_j0_smem(const float *__restrict__ V_in, const SpT *__restrict__ sp_data,
                                  int64_t row_len, vn_gmp_seg_t S, int32_t Nf, int32_t a, int32_t b,
                                  int32_t is_last, int32_t c0_lo, int32_t c0_step,
                                  int32_t c1, int32_t c2, int32_t c3,
                                  float fp16_centre, float thr, float fp16_bias,
                                  float *__restrict__ V_out,
                                  int32_t *__restrict__ d_nsurv, vn_gmp_surv_t *__restrict__ d_surv, int32_t max_surv) {
    /* Shared tile holds [blk_start - a, blk_start + 256 + b) -> max 256 + 64 = 320 floats */
    __shared__ float sh[320];
    const int32_t blk0 = (int32_t)blockIdx.x * 256;
    const int tid = (int)threadIdx.x;
    const int32_t tile_len = 256 + a + b;
    for (int i = tid; i < tile_len; i += 256) {
        int32_t gk = blk0 - a + i;
        sh[i] = (gk >= 0 && gk < Nf) ? __ldg(V_in + gk) : -FLT_MAX;
    }
    __syncthreads();

    const int32_t k = blk0 + tid;
    bool pass = false;
    float val = 0.0f;
    if (k < Nf) {
        int center = tid + a;
        float m = sh[center - a];
        if (a == 1 && b == 1) {
            float v1 = sh[center], v2 = sh[center + 1];
            m = fmaxf(fmaxf(m, v1), v2);
        } else {
            for (int d = -a + 1; d <= b; d++) {
                m = fmaxf(m, sh[center + d]);
            }
        }
        val = m + gmp_load_emit<SpT>(sp_data, row_len, S, k, fp16_centre);
        if (!is_last) {
            V_out[k] = val;
        } else {
            pass = (val >= thr);
        }
    }
    if (is_last) {
        gmp_emit_warp(pass, c0_lo + k * c0_step, c1, c2, c3, k, val + fp16_bias, d_nsurv, d_surv, max_surv);
    }
}

/* ---- exact GPU van Herk running max (arbitrary a, b) ------------------------------------------------------------ */
__global__ void k_vh_blocks(const float *__restrict__ src, int32_t Nf, int32_t a, int32_t W, int32_t n_win,
                            float *__restrict__ P, float *__restrict__ S) {
    int32_t w = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (w >= n_win) return;
    int32_t p0 = w * W;
    float mp = -FLT_MAX;
    for (int32_t r = 0; r < W; r++) {
        int32_t gi = p0 + r - a;
        float v = (gi >= 0 && gi < Nf) ? src[gi] : -FLT_MAX;
        if (r == 0 || v > mp) mp = v;
        P[p0 + r] = mp;
    }
    float ms = -FLT_MAX;
    for (int32_t r = W - 1; r >= 0; r--) {
        int32_t gi = p0 + r - a;
        float v = (gi >= 0 && gi < Nf) ? src[gi] : -FLT_MAX;
        if (r == W - 1 || v > ms) ms = v;
        S[p0 + r] = ms;
    }
}

__global__ void k_vh_combine(const float *__restrict__ P, const float *__restrict__ S, int32_t Nf, int32_t W,
                             float *__restrict__ dst) {
    int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (k >= Nf) return;
    dst[k] = fmaxf(S[k], P[k + W - 1]);
}

template <typename SpT>
__global__ void k_mp_add_j0(const float *__restrict__ M0, const SpT *__restrict__ sp_data, int64_t row_len,
                            vn_gmp_seg_t S, int32_t Nf, float fp16_centre, float *__restrict__ V0) {
    int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (k >= Nf) return;
    V0[k] = M0[k] + gmp_load_emit<SpT>(sp_data, row_len, S, k, fp16_centre);
}

template <typename SpT>
__global__ void k_mp_add_j1(const float *__restrict__ M0, const float *__restrict__ M1, const float *__restrict__ MJ,
                            const SpT *__restrict__ sp_data, int64_t row_len, vn_gmp_seg_t S, int32_t Nf,
                            float fp16_centre, float *__restrict__ V0, float *__restrict__ V1) {
    int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (k >= Nf) return;
    float sg = gmp_load_emit<SpT>(sp_data, row_len, S, k, fp16_centre);
    V0[k] = sg + M0[k];
    V1[k] = sg + fmaxf(M1[k], MJ[k]);
}

__global__ void k_mp_scan_final(const float *__restrict__ Vf, int32_t Nf, int32_t c0_lo, int32_t c0_step,
                                int32_t c1, int32_t c2, int32_t c3, float thr, float fp16_bias,
                                int32_t *__restrict__ d_nsurv, vn_gmp_surv_t *__restrict__ d_surv, int32_t max_surv) {
    int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    bool pass = false;
    float val = 0.0f;
    if (k < Nf) {
        val = Vf[k];
        pass = (val >= thr);
    }
    gmp_emit_warp(pass, c0_lo + k * c0_step, c1, c2, c3, k, val + fp16_bias, d_nsurv, d_surv, max_surv);
}

static void gpu_runmax(const float *d_src, float *d_dst, int32_t Nf, int32_t a, int32_t b,
                       float *d_P, float *d_S, cudaStream_t stream) {
    if (a > Nf - 1) a = Nf - 1;
    if (b > Nf - 1) b = Nf - 1;
    if (a == 0 && b == 0) {
        cudaMemcpyAsync(d_dst, d_src, (size_t)Nf * sizeof(float), cudaMemcpyDeviceToDevice, stream);
        return;
    }
    int32_t W = a + b + 1;
    int32_t M = (int32_t)VN_ROUND_UP(Nf + a + b, W);
    int32_t n_win = M / W;
    k_vh_blocks<<<(unsigned)((n_win + 255) / 256), 256, 0, stream>>>(d_src, Nf, a, W, n_win, d_P, d_S);
    k_vh_combine<<<(unsigned)((Nf + 255) / 256), 256, 0, stream>>>(d_P, d_S, Nf, W, d_dst);
}

/* ---- public internal entry point: vn_gpu_maxplus_full ----------------------------------------------------------- */
extern "C" vn_status vn_gpu_maxplus_full(const vn_combine_spec *spec, const vn_segspectra *sp,
                                         const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                                         const vn_select_spec *sel, vn_arena *arena, vn_survivors *out,
                                         vn_counters *cnt) {
    if (!spec || !sp || !bank || !sel || !arena || !out) return VN_EINVAL;
    if (spec->delta_minus < 0 || spec->delta_plus < 0) return VN_EINVAL;
    if (spec->J < 0 || spec->J > 1) return VN_EINVAL;
    if (spec->J == 1 && spec->J_cells < 1) return VN_EINVAL;
    if (spec->G < 0) return VN_EINVAL;
    const int is_coh = (sp->emit == VN_EMIT_COMPLEX) ? 1 : 0;
    const int32_t G = (spec->G > 0) ? spec->G : 1;
    if (!is_coh && G > 1) return VN_EINVAL;
    if (sp->emit != VN_EMIT_POWER && sp->emit != VN_EMIT_COMPLEX) return VN_EINVAL;

    vn_status vs = vn_comb_validate_spectra(sp, is_coh ? VN_EMIT_COMPLEX : VN_EMIT_POWER, spec->N * G);
    if (vs != VN_OK) return vs;

    vn_bank_bounds bb;
    if (!vn_bank_bounds_init(bank, &bb)) {
        return vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
    }

    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    const int32_t N = spec->N;
    const int32_t s_start = (sp->n_seg - N * G) / 2;
    const int32_t d_minus = spec->delta_minus;
    const int32_t d_plus = spec->delta_plus;
    const int32_t J = spec->J;
    const int32_t J_cells = spec->J_cells;
    const int32_t Nf_max = (int32_t)bb.n[0];
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t seg_stride = (size_t)sp->n_col * (size_t)sp->stride;
    const size_t det_stride_f = (size_t)sp->n_seg * seg_stride * (is_coh ? 4u : 1u);
    const int32_t n_det_eff = is_coh ? (sp->n_det_out > 0 ? sp->n_det_out : 1) : 1;
    const size_t sp_bytes = (size_t)n_det_eff * det_stride_f * sizeof(float);
    const double df_seg = 1.0 / ((double)sp->P * sp->T_seg);
    const double inv_df_seg = 1.0 / df_seg;
    const double df_cell = df_seg / (double)G;
    const double m2 = sp->T_seg * sp->T_seg / 12.0;
    const float thr = vn_comb_thresh(sel);

    const int use_fp16 = (!is_coh && vn_gpu_should_use_fp16_combine(spec, sp)) ? 1 : 0;
    float fp16_centre = 0.0f;
    void *d_sp = NULL;
    if (use_fp16) {
        if ((st = vn_gpu_res_get_ro_fp16(sp->data, det_stride_f, VN_GPU_FP16_CENTRE, &d_sp, &fp16_centre)) != VN_OK)
            return st;
    } else {
        if ((st = vn_gpu_res_get_ro(sp->data, sp_bytes, &d_sp)) != VN_OK) return st;
    }
    int32_t n_act_mp = 0;
    if (use_fp16) {
        for (int32_t g = 0; g < N; g++) {
            int32_t s = s_start + g;
            if (!sp->seg_active || sp->seg_active[s]) n_act_mp++;
        }
    }
    const float fp16_bias = use_fp16 ? ((float)n_act_mp * fp16_centre) : 0.0f;
    const float thr_eff = thr - fp16_bias;

    vn_col_lookup col_lk;
    vn_col_lookup_init(&col_lk, sp);

    int32_t a_max = d_plus, b_max = d_minus;
    if (J == 1 && J_cells > a_max) a_max = J_cells;
    if (J == 1 && J_cells > b_max) b_max = J_cells;
    if (a_max > Nf_max - 1) a_max = Nf_max - 1;
    if (b_max > Nf_max - 1) b_max = Nf_max - 1;
    int32_t W_max = a_max + b_max + 1;
    size_t vh_len = (size_t)VN_ROUND_UP(Nf_max + a_max + b_max + 16, W_max > 16 ? W_max : 16);
    size_t row_pad = (size_t)VN_ROUND_UP(Nf_max, 16);

    const int use_smem_fast = (J == 0 && d_plus <= 32 && d_minus <= 32);
    int32_t max_surv = 262144;

    void *d_V0 = NULL, *d_V0b = NULL, *d_V1 = NULL, *d_M = NULL, *d_PS = NULL, *d_nsurv = NULL, *d_surv = NULL;
    void *d_coh_emit = NULL, *d_coh_segs = NULL;
    float *col_cr = NULL, *col_sr = NULL;
    vn_gmp_coh_seg_t *h_csegs = NULL;
    if ((st = vn_gpu_scratch_get(0, row_pad * sizeof(float), &d_V0)) != VN_OK ||
        (st = vn_gpu_scratch_get(1, row_pad * sizeof(float), &d_V0b)) != VN_OK ||
        (st = vn_gpu_scratch_get(6, sizeof(int32_t), &d_nsurv)) != VN_OK) {
        return st;
    }
    if (!use_smem_fast) {
        size_t m_rows = J ? 3u : 1u;
        if ((st = vn_gpu_scratch_get(2, row_pad * sizeof(float), &d_V1)) != VN_OK ||
            (st = vn_gpu_scratch_get(3, m_rows * row_pad * sizeof(float), &d_M)) != VN_OK ||
            (st = vn_gpu_scratch_get(4, 2u * vh_len * sizeof(float), &d_PS)) != VN_OK) {
            return st;
        }
    }
    if (is_coh) {
        size_t coh_bytes = (size_t)N * row_pad * sizeof(float);
        size_t cseg_bytes = (size_t)(N * G) * sizeof(vn_gmp_coh_seg_t);
        if ((st = vn_gpu_scratch_get(8, coh_bytes, &d_coh_emit)) != VN_OK ||
            (st = vn_gpu_scratch_get(9, cseg_bytes, &d_coh_segs)) != VN_OK) {
            return st;
        }
        col_cr = (float *)malloc((size_t)sp->n_col * sizeof(float));
        col_sr = (float *)malloc((size_t)sp->n_col * sizeof(float));
        h_csegs = (vn_gmp_coh_seg_t *)malloc(cseg_bytes);
        if (!col_cr || !col_sr || !h_csegs) {
            free(col_cr); free(col_sr); free(h_csegs);
            return VN_ENOMEM;
        }
        for (int32_t ci = 0; ci < sp->n_col; ci++) {
            double cfd = sp->col_fd ? sp->col_fd[ci] : 0.0;
            double ang = M_PI * cfd * m2;
            col_cr[ci] = (float)cos(ang);
            col_sr[ci] = (float)sin(ang);
        }
    }

    const int64_t n1 = bb.n[1], n2 = bb.n[2], n3 = bb.n[3];
    const int64_t n_base = n1 * n2 * n3;
    uint64_t total_tpl = 0;
    int32_t h_nsurv = 0;

    /* Fast zero-sort order-preserving path for power spectra n_base == 1, J == 0, N > 1, small (d_plus, d_minus) */
    if (!is_coh && n_base == 1 && J == 0 && N > 1) {
        int32_t c1 = bb.lo[1], c2 = bb.lo[2], c3 = bb.lo[3];
        int32_t c_rest[3] = {c1, c2, c3};
        int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
        if (vn_comb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step) != VN_OK) return VN_EINVAL;
        if (c0_lo > c0_hi) {
            vn_count(cnt, VN_U_TEMPLATE, 0);
            return vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
        }
        int32_t Nf = (c0_hi - c0_lo) / c0_step + 1;
        int32_t a_eff = (d_plus > Nf - 1) ? (Nf - 1) : d_plus;
        int32_t b_eff = (d_minus > Nf - 1) ? (Nf - 1) : d_minus;
        int32_t ab_sum = a_eff + b_eff;
        if (ab_sum >= 1 && ab_sum <= 16) {
            total_tpl = (uint64_t)Nf;
            double f_step = (bank->gen[0][0] > 0.0) ? ((double)c0_step * bank->gen[0][0]) : df_seg;
            double lam0[VN_NPHYS];
            vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
            double f0 = lam0[0], fd = lam0[1], fdd = lam0[2];
            double step_bins = f_step * inv_df_seg;
            int unit_step = (fabs(step_bins - 1.0) <= 1.0e-7) ? 1 : 0;

            const int use_u1_fast = (unit_step && a_eff == 1 && b_eff == 1 && N <= 32) ? 1 : 0;
            const int32_t n_blk256 = (Nf + 255) / 256;
            const int32_t n_blocks_512 = (Nf + 511) / 512;
            const int32_t n_blk_scan = use_u1_fast ? n_blk256 : n_blocks_512;
            const int32_t n_scan = n_blk_scan + 1;
            size_t scan_bytes = ((size_t)n_scan * sizeof(int32_t) + 63u) & ~63u;
            const int use_1blk_scan = (n_blk_scan <= 4096) ? 1 : 0;
            size_t cub_bytes = 256;
            if (!use_1blk_scan) {
                cub::DeviceScan::ExclusiveSum(NULL, cub_bytes, (int32_t *)NULL, (int32_t *)NULL, n_scan, stream);
                if (cub_bytes < 256) cub_bytes = 256;
            }
            size_t k_buf_bytes = use_u1_fast ? (((size_t)Nf * sizeof(uint8_t) + 63u) & ~63u)
                                             : (((size_t)Nf * sizeof(uint32_t) + 63u) & ~63u);
            size_t v_buf_bytes = ((size_t)Nf * sizeof(float) + 63u) & ~63u;

            void *d_scan = NULL, *d_cub = NULL, *d_kv = NULL;
            if ((st = vn_gpu_scratch_get(2, 2u * scan_bytes, &d_scan)) != VN_OK ||
                (!use_1blk_scan && (st = vn_gpu_scratch_get(3, cub_bytes, &d_cub)) != VN_OK) ||
                (st = vn_gpu_scratch_get(4, k_buf_bytes + v_buf_bytes, &d_kv)) != VN_OK) {
                return st;
            }
            int32_t *d_blk_cnt = (int32_t *)d_scan;
            int32_t *d_blk_off = (int32_t *)((char *)d_scan + scan_bytes);
            uint8_t  *d_k8   = (uint8_t *)d_kv;
            uint32_t *d_kout = (uint32_t *)d_kv;
            float    *d_vout = (float *)((char *)d_kv + k_buf_bytes);
            if (!use_1blk_scan) cudaMemsetAsync(d_blk_cnt + n_blk_scan, 0, sizeof(int32_t), stream);

            float *cur = (float *)d_V0, *nxt = (float *)d_V0b;
            if (use_u1_fast) {
                vn_gmp_u1_cfg_t cfg;
                int32_t all_in = 1;
                for (int32_t g = 0; g < N; g++) {
                    int32_t s = s_start + g;
                    if (sp->seg_active && !sp->seg_active[s]) {
                        cfg.ptr_off[g] = INT64_MIN;
                        cfg.b0[g] = 0;
                    } else {
                        double t = sp->t_mid[s];
                        int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                        int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                        double nu0 = f0 + fd * t + 0.5 * fdd * t * t;
                        int64_t rb = (int64_t)(((size_t)s * (size_t)sp->n_col + (size_t)ci) * (size_t)sp->stride);
                        int64_t b0g = (int64_t)floor(nu0 * inv_df_seg - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                        cfg.b0[g] = b0g;
                        cfg.ptr_off[g] = rb + b0g;
                        if (b0g < 0 || b0g + (int64_t)Nf > row_len) all_in = 0;
                    }
                }
                unsigned n_cta_1024 = (unsigned)((Nf + 1023) / 1024);
                if (use_fp16) {
                    k_mp_fused_j0_unit_d1<__half><<<n_cta_1024, 256, 0, stream>>>(
                        (const __half *)d_sp, row_len, cfg, N, Nf, all_in, fp16_centre, thr_eff, cur, d_blk_cnt);
                } else {
                    k_mp_fused_j0_unit_d1<float><<<n_cta_1024, 256, 0, stream>>>(
                        (const float *)d_sp, row_len, cfg, N, Nf, all_in, 0.0f, thr, cur, d_blk_cnt);
                }
            } else {
                size_t seg_bytes = (size_t)N * sizeof(vn_gmp_seg_t);
                void *d_segs_mp = NULL;
                if ((st = vn_gpu_scratch_get(5, seg_bytes, &d_segs_mp)) != VN_OK) return st;
                vn_gmp_seg_t *h_segs_mp = (vn_gmp_seg_t *)vn_gpu_staging_get(seg_bytes);
                int own_segs = 0;
                if (!h_segs_mp) { h_segs_mp = (vn_gmp_seg_t *)malloc(seg_bytes); own_segs = 1; }
                if (!h_segs_mp) return VN_ENOMEM;
                for (int32_t g = 0; g < N; g++) {
                    vn_gmp_seg_t seg;
                    int32_t s = s_start + g;
                    if (sp->seg_active && !sp->seg_active[s]) {
                        seg.row_base = -1; seg.b0 = 0; seg.x0 = 0.0; seg.fstep_b = 0.0; seg.unit_step = 1;
                    } else {
                        double t = sp->t_mid[s];
                        int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                        int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                        double nu0 = f0 + fd * t + 0.5 * fdd * t * t;
                        seg.row_base = (int64_t)(((size_t)s * (size_t)sp->n_col + (size_t)ci) * (size_t)sp->stride);
                        seg.unit_step = unit_step;
                        seg.x0 = nu0 * inv_df_seg - u_s - (double)k0s + (double)sp->pad_bins;
                        seg.b0 = (int64_t)floor(nu0 * inv_df_seg - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                        seg.fstep_b = step_bins;
                    }
                    h_segs_mp[g] = seg;
                }
                cudaMemcpyAsync(d_segs_mp, h_segs_mp, seg_bytes, cudaMemcpyHostToDevice, stream);
                if (own_segs) { cudaStreamSynchronize(stream); free(h_segs_mp); }

                int32_t S_max = 256 / ab_sum;
                if (S_max > 32) S_max = 32;
                if (S_max < 1) S_max = 1;
                int32_t g_pos = 1;
                while (g_pos < N) {
                    int32_t rem = N - g_pos;
                    int32_t T_steps = (rem < S_max) ? rem : S_max;
                    int32_t is_first = (g_pos == 1) ? 1 : 0;
                    int32_t is_last = (g_pos + T_steps == N) ? 1 : 0;
                    if (use_fp16) {
                        k_mp_fused_j0_ordered<__half><<<(unsigned)n_blocks_512, 256, 0, stream>>>(
                            cur, (const __half *)d_sp, row_len, (const vn_gmp_seg_t *)d_segs_mp,
                            g_pos, T_steps, Nf, a_eff, b_eff, is_first, is_last, fp16_centre, thr_eff, nxt, d_blk_cnt);
                    } else {
                        k_mp_fused_j0_ordered<float><<<(unsigned)n_blocks_512, 256, 0, stream>>>(
                            cur, (const float *)d_sp, row_len, (const vn_gmp_seg_t *)d_segs_mp,
                            g_pos, T_steps, Nf, a_eff, b_eff, is_first, is_last, 0.0f, thr, nxt, d_blk_cnt);
                    }
                    float *sw = cur; cur = nxt; nxt = sw;
                    g_pos += T_steps;
                }
            }
            /* cur now points to V_final */
            if (use_1blk_scan) {
                k_mp_scan_1blk<<<1, 512, 0, stream>>>(d_blk_cnt, n_blk_scan, d_blk_off);
            } else {
                cub::DeviceScan::ExclusiveSum(d_cub, cub_bytes, d_blk_cnt, d_blk_off, n_scan, stream);
            }

            if (use_u1_fast) {
                /* Overlap block-offset + h_nsurv D2H on stream_xfer while k_mp_scatter_u8 runs on stream_compute! */
                static cudaEvent_t s_ev_mp_scan = NULL;
                if (!s_ev_mp_scan) cudaEventCreateWithFlags(&s_ev_mp_scan, cudaEventDisableTiming);
                cudaEventRecord(s_ev_mp_scan, stream);
                k_mp_scatter_u8<<<(unsigned)n_blk256, 256, 0, stream>>>(
                    cur, Nf, thr_eff, fp16_bias, d_blk_cnt, d_blk_off, d_k8, d_vout);

                cudaStream_t stream_xfer = (cudaStream_t)vn_gpu_stream_xfer();
                cudaStreamWaitEvent(stream_xfer, s_ev_mp_scan, 0);

                size_t off_bytes = (size_t)n_scan * sizeof(int32_t);
                size_t off_al = (off_bytes + 63u) & ~63u;
                size_t max_kv_stage = off_al + k_buf_bytes + v_buf_bytes;
                uint8_t *stg = (max_kv_stage <= (32ULL << 20)) ? (uint8_t *)vn_gpu_staging_get(max_kv_stage) : NULL;
                int32_t *h_off = stg ? (int32_t *)stg : (int32_t *)malloc(off_bytes);
                if (!h_off) return VN_ENOMEM;
                cudaMemcpyAsync(h_off, d_blk_off, off_bytes, cudaMemcpyDeviceToHost, stream_xfer);
                cudaError_t ce_x = cudaStreamSynchronize(stream_xfer);
                if (ce_x != cudaSuccess) {
                    if (!stg) free(h_off);
                    return vn_gpu_report_cuda_err("gpu_maxplus/xfer_sync", (int)ce_x, VN_EINTERNAL);
                }
                h_nsurv = h_off[n_blk256];

                if (h_nsurv == 0) {
                    cudaStreamSynchronize(stream);
                    if (!stg) free(h_off);
                    st = vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
                } else {
                    if (!out->stat || out->t.cap < h_nsurv) {
                        st = vn_survivors_alloc(arena, h_nsurv, out->stage, out);
                    }
                    if (st == VN_OK) {
                        size_t hk8_bytes = (size_t)h_nsurv * sizeof(uint8_t);
                        size_t hv_bytes = (size_t)h_nsurv * sizeof(float);
                        size_t hk8_al = (hk8_bytes + 63u) & ~63u;
                        uint8_t *h_k8 = stg ? (stg + off_al) : (uint8_t *)malloc(hk8_bytes);
                        float   *h_v  = stg ? (float *)(stg + off_al + hk8_al) : NULL;
                        if (!h_k8) {
                            st = VN_ENOMEM;
                        } else {
                            static cudaEvent_t s_ev_mp_k8 = NULL;
                            if (!s_ev_mp_k8) cudaEventCreateWithFlags(&s_ev_mp_k8, cudaEventDisableTiming);
                            cudaMemcpyAsync(h_k8, d_k8, hk8_bytes, cudaMemcpyDeviceToHost, stream);
                            cudaEventRecord(s_ev_mp_k8, stream);
                            cudaMemcpyAsync(h_v ? h_v : out->stat, d_vout, hv_bytes, cudaMemcpyDeviceToHost, stream);

                            out->t.n = h_nsurv;
                            double g00 = bank->gen[0][0] * (double)c0_step;
                            double g10 = bank->gen[1][0] * (double)c0_step;
                            double g20 = bank->gen[2][0] * (double)c0_step;
                            int32_t *oc0 = out->t.c[0], *oc1 = out->t.c[1], *oc2 = out->t.c[2], *oc3 = out->t.c[3];
                            double *ol0 = out->t.lam[0], *ol1 = out->t.lam[1], *ol2 = out->t.lam[2];
                            int64_t *opar = out->t.parent;
                            uint32_t *osh = out->t.shift_id;
                            int32_t *oaux = out->aux;
                            uint32_t sid = bank->shift_id;
                            size_t h4_bytes = (size_t)h_nsurv * sizeof(int32_t);

                            if (c1 == 0) memset(oc1, 0, h4_bytes);
                            else { for (int32_t i = 0; i < h_nsurv; i++) oc1[i] = c1; }
                            if (c2 == 0) memset(oc2, 0, h4_bytes);
                            else { for (int32_t i = 0; i < h_nsurv; i++) oc2[i] = c2; }
                            if (c3 == 0) memset(oc3, 0, h4_bytes);
                            else { for (int32_t i = 0; i < h_nsurv; i++) oc3[i] = c3; }
                            memset(opar, 0xFF, (size_t)h_nsurv * sizeof(int64_t));
                            if (sid == 0u) memset(osh, 0, h4_bytes);
                            else { for (int32_t i = 0; i < h_nsurv; i++) osh[i] = sid; }
                            memset(out->flags, 0, (size_t)h_nsurv * sizeof(out->flags[0]));
                            memset(out->cluster, 0, (size_t)h_nsurv * sizeof(out->cluster[0]));
                            if (g10 == 0.0) {
                                if (lam0[1] == 0.0) memset(ol1, 0, (size_t)h_nsurv * sizeof(double));
                                else { double v = lam0[1]; for (int32_t i = 0; i < h_nsurv; i++) ol1[i] = v; }
                            }
                            if (g20 == 0.0) {
                                if (lam0[2] == 0.0) memset(ol2, 0, (size_t)h_nsurv * sizeof(double));
                                else { double v = lam0[2]; for (int32_t i = 0; i < h_nsurv; i++) ol2[i] = v; }
                            }

                            /* Wait ONLY for tiny h_k8 (45 KB), then unpack oc0/oaux/ol0 while h_v (180 KB) DMAs! */
                            cudaError_t ce_ev = cudaEventSynchronize(s_ev_mp_k8);
                            if (ce_ev != cudaSuccess)
                                st = vn_gpu_report_cuda_err("gpu_maxplus/k8_event_sync", (int)ce_ev, VN_EINTERNAL);
                            if (st == VN_OK) {
                                const double l0 = lam0[0];
                                for (int32_t b = 0; b < n_blk256; b++) {
                                    int32_t i0 = h_off[b], i1 = h_off[b + 1];
                                    if (i0 >= i1) continue;
                                    int32_t base_k = b << 8;
                                    if (c0_step == 1) {
                                        int32_t base_c0 = c0_lo + base_k;
                                        if (oaux) {
                                            for (int32_t i = i0; i < i1; i++) {
                                                int32_t d = (int32_t)h_k8[i];
                                                int32_t k = base_k + d;
                                                oc0[i] = base_c0 + d;
                                                oaux[i] = k;
                                                ol0[i] = l0 + (double)k * g00;
                                            }
                                        } else {
                                            for (int32_t i = i0; i < i1; i++) {
                                                int32_t d = (int32_t)h_k8[i];
                                                oc0[i] = base_c0 + d;
                                                ol0[i] = l0 + (double)(base_k + d) * g00;
                                            }
                                        }
                                    } else {
                                        for (int32_t i = i0; i < i1; i++) {
                                            int32_t k = base_k + (int32_t)h_k8[i];
                                            oc0[i] = c0_lo + k * c0_step;
                                            if (oaux) oaux[i] = k;
                                            ol0[i] = l0 + (double)k * g00;
                                        }
                                    }
                                    if (g10 != 0.0) {
                                        double l1 = lam0[1];
                                        for (int32_t i = i0; i < i1; i++) ol1[i] = l1 + (double)(base_k + (int32_t)h_k8[i]) * g10;
                                    }
                                    if (g20 != 0.0) {
                                        double l2 = lam0[2];
                                        for (int32_t i = i0; i < i1; i++) ol2[i] = l2 + (double)(base_k + (int32_t)h_k8[i]) * g20;
                                    }
                                }
                            }
                            cudaError_t ce_s = cudaStreamSynchronize(stream);
                            if (ce_s != cudaSuccess && st == VN_OK)
                                st = vn_gpu_report_cuda_err("gpu_maxplus/stat_d2h_sync", (int)ce_s, VN_EINTERNAL);
                            if (st == VN_OK && h_v) memcpy(out->stat, h_v, hv_bytes);
                            if (!stg) free(h_k8);
                        }
                    }
                    if (!stg) free(h_off);
                }
            } else {
                k_mp_scatter_ordered<<<(unsigned)n_blocks_512, 256, 0, stream>>>(
                    cur, Nf, thr_eff, fp16_bias, d_blk_cnt, d_blk_off, d_kout, d_vout);

                int32_t *pin_ns = (int32_t *)vn_gpu_staging_get(sizeof(int32_t));
                cudaMemcpyAsync(pin_ns ? pin_ns : &h_nsurv, d_blk_off + n_blocks_512, sizeof(int32_t),
                                cudaMemcpyDeviceToHost, stream);
                cudaError_t ce_ns = cudaStreamSynchronize(stream);
                if (ce_ns != cudaSuccess) return vn_gpu_report_cuda_err("gpu_maxplus/nsurv_sync", (int)ce_ns, VN_EINTERNAL);
                if (pin_ns) h_nsurv = *pin_ns;

                if (h_nsurv == 0) {
                    st = vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
                } else {
                    if (!out->stat || out->t.cap < h_nsurv) {
                        st = vn_survivors_alloc(arena, h_nsurv, out->stage, out);
                    }
                    if (st == VN_OK) {
                        size_t hk_bytes = (size_t)h_nsurv * sizeof(uint32_t);
                        size_t hv_bytes = (size_t)h_nsurv * sizeof(float);
                        size_t hk_al = (hk_bytes + 63u) & ~63u;
                        uint8_t *stg = (uint8_t *)vn_gpu_staging_get(hk_al + hv_bytes);
                        uint32_t *h_k = stg ? (uint32_t *)stg : (uint32_t *)malloc(hk_bytes);
                        float    *h_v = stg ? (float *)(stg + hk_al) : NULL;
                        if (!h_k) {
                            st = VN_ENOMEM;
                        } else {
                            cudaMemcpyAsync(h_k, d_kout, hk_bytes, cudaMemcpyDeviceToHost, stream);
                            cudaMemcpyAsync(h_v ? h_v : out->stat, d_vout, hv_bytes, cudaMemcpyDeviceToHost, stream);

                            out->t.n = h_nsurv;
                            double g00 = bank->gen[0][0] * (double)c0_step;
                            double g10 = bank->gen[1][0] * (double)c0_step;
                            double g20 = bank->gen[2][0] * (double)c0_step;
                            int32_t *oc0 = out->t.c[0], *oc1 = out->t.c[1], *oc2 = out->t.c[2], *oc3 = out->t.c[3];
                            double *ol0 = out->t.lam[0], *ol1 = out->t.lam[1], *ol2 = out->t.lam[2];
                            int64_t *opar = out->t.parent;
                            uint32_t *osh = out->t.shift_id;
                            int32_t *oaux = out->aux;
                            uint32_t sid = bank->shift_id;

                            if (c1 == 0) memset(oc1, 0, hk_bytes);
                            else { for (int32_t i = 0; i < h_nsurv; i++) oc1[i] = c1; }
                            if (c2 == 0) memset(oc2, 0, hk_bytes);
                            else { for (int32_t i = 0; i < h_nsurv; i++) oc2[i] = c2; }
                            if (c3 == 0) memset(oc3, 0, hk_bytes);
                            else { for (int32_t i = 0; i < h_nsurv; i++) oc3[i] = c3; }
                            memset(opar, 0xFF, (size_t)h_nsurv * sizeof(int64_t));
                            if (sid == 0u) memset(osh, 0, hk_bytes);
                            else { for (int32_t i = 0; i < h_nsurv; i++) osh[i] = sid; }
                            memset(out->flags, 0, (size_t)h_nsurv * sizeof(out->flags[0]));
                            memset(out->cluster, 0, (size_t)h_nsurv * sizeof(out->cluster[0]));
                            if (g10 == 0.0) {
                                if (lam0[1] == 0.0) memset(ol1, 0, (size_t)h_nsurv * sizeof(double));
                                else { double v = lam0[1]; for (int32_t i = 0; i < h_nsurv; i++) ol1[i] = v; }
                            }
                            if (g20 == 0.0) {
                                if (lam0[2] == 0.0) memset(ol2, 0, (size_t)h_nsurv * sizeof(double));
                                else { double v = lam0[2]; for (int32_t i = 0; i < h_nsurv; i++) ol2[i] = v; }
                            }

                            cudaStreamSynchronize(stream);
                            if (h_v) memcpy(out->stat, h_v, hv_bytes);
                            if (oaux) memcpy(oaux, h_k, hk_bytes);
                            if (c0_step == 1 && c0_lo == 0) {
                                memcpy(oc0, h_k, hk_bytes);
                            } else if (c0_step == 1) {
                                for (int32_t i = 0; i < h_nsurv; i++) oc0[i] = c0_lo + (int32_t)h_k[i];
                            } else {
                                for (int32_t i = 0; i < h_nsurv; i++) oc0[i] = c0_lo + (int32_t)h_k[i] * c0_step;
                            }
                            double l0 = lam0[0];
                            for (int32_t i = 0; i < h_nsurv; i++) ol0[i] = l0 + (double)h_k[i] * g00;
                            if (g10 != 0.0) {
                                double l1 = lam0[1];
                                for (int32_t i = 0; i < h_nsurv; i++) ol1[i] = l1 + (double)h_k[i] * g10;
                            }
                            if (g20 != 0.0) {
                                double l2 = lam0[2];
                                for (int32_t i = 0; i < h_nsurv; i++) ol2[i] = l2 + (double)h_k[i] * g20;
                            }
                            if (!stg) free(h_k);
                        }
                    }
                }
            }
            if (st == VN_OK) {
                uint64_t n_bnd = (uint64_t)(N - 1);
                vn_count(cnt, VN_U_TEMPLATE, total_tpl);
                vn_count(cnt, VN_U_MAXPLUS_CELL, total_tpl * n_bnd);
            }
            return st;
        }
    }

    for (int attempt = 0; attempt < 2 && st == VN_OK; attempt++) {
        if ((st = vn_gpu_scratch_get(7, (size_t)max_surv * sizeof(vn_gmp_surv_t), &d_surv)) != VN_OK) break;
        cudaMemsetAsync(d_nsurv, 0, sizeof(int32_t), stream);
        total_tpl = 0;

        for (int64_t base = 0; base < n_base && st == VN_OK; base++) {
            int32_t c1 = bb.lo[1] + (int32_t)(base % n1);
            int64_t tmp = base / n1;
            int32_t c2 = bb.lo[2] + (int32_t)(tmp % n2);
            int32_t c3 = bb.lo[3] + (int32_t)(tmp / n2);

            int32_t c_rest[3] = {c1, c2, c3};
            int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
            if (vn_comb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step) != VN_OK) { st = VN_EINVAL; break; }
            if (c0_lo > c0_hi) continue;
            int32_t Nf = (c0_hi - c0_lo) / c0_step + 1;
            if (Nf > Nf_max) { st = VN_EINVAL; break; }
            total_tpl += (uint64_t)Nf;

            double f_step = (bank->gen[0][0] > 0.0) ? ((double)c0_step * bank->gen[0][0]) : df_cell;
            double lam0[VN_NPHYS];
            vn_bank_eval_lam(bank, c0_lo, c1, c2, lam0);
            double f0 = lam0[0], fd = lam0[1], fdd = lam0[2];
            double step_bins = f_step * inv_df_seg;
            int unit_step = (!is_coh && fabs(step_bins - 1.0) <= 1.0e-7) ? 1 : 0;

            const void *d_emit_src = d_sp;
            int64_t emit_row_len = row_len;
            if (is_coh) {
                if (base > 0) cudaStreamSynchronize(stream);
                int32_t M_tot = N * G;
                for (int32_t m = 0; m < M_tot; m++) {
                    int32_t s = s_start + m;
                    double t = sp->t_mid[s];
                    int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                    h_csegs[m].t_mid = t;
                    h_csegs[m].u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                    h_csegs[m].k0 = sp->k0 ? sp->k0[s] : 0;
                    h_csegs[m].A = (float)sp->abc[3 * (size_t)s + 0];
                    h_csegs[m].B = (float)sp->abc[3 * (size_t)s + 1];
                    h_csegs[m].C = (float)sp->abc[3 * (size_t)s + 2];
                    h_csegs[m].active = (!sp->seg_active || sp->seg_active[s]) ? 1 : 0;
                    h_csegs[m].ci = ci;
                    h_csegs[m].col_cr = col_cr[ci];
                    h_csegs[m].col_sr = col_sr[ci];
                }
                cudaMemcpyAsync(d_coh_segs, h_csegs, (size_t)M_tot * sizeof(vn_gmp_coh_seg_t),
                                cudaMemcpyHostToDevice, stream);
                dim3 grd_c((unsigned)((Nf + 255) / 256), (unsigned)N, 1);
                size_t det_s4 = (size_t)sp->n_seg * (size_t)sp->n_col * (size_t)sp->stride;
                size_t seg_s4 = (size_t)sp->n_col * (size_t)sp->stride;
                k_mp_coh_emit<<<grd_c, 256, 0, stream>>>(
                    (const float4 *)d_sp, det_s4, seg_s4, (size_t)sp->stride,
                    n_det_eff, row_len, sp->pad_bins, sp->P,
                    inv_df_seg, m2, (const vn_gmp_coh_seg_t *)d_coh_segs, s_start, N, G,
                    f0, fd, fdd, f_step, Nf, (float *)d_coh_emit, (int32_t)row_pad);
                d_emit_src = d_coh_emit;
                emit_row_len = (int64_t)row_pad;
            }

            auto make_seg = [&](int32_t g) -> vn_gmp_seg_t {
                vn_gmp_seg_t seg;
                if (is_coh) {
                    seg.row_base = (int64_t)g * (int64_t)row_pad;
                    seg.b0 = 0;
                    seg.x0 = 0.0;
                    seg.fstep_b = 1.0;
                    seg.unit_step = 1;
                    return seg;
                }
                int32_t s = s_start + g;
                if (sp->seg_active && !sp->seg_active[s]) {
                    seg.row_base = -1; seg.b0 = 0; seg.x0 = 0.0; seg.fstep_b = 0.0; seg.unit_step = 1;
                    return seg;
                }
                double t = sp->t_mid[s];
                int32_t ci = vn_col_lookup_find(&col_lk, fd + fdd * t, fdd);
                double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                double nu0 = f0 + fd * t + 0.5 * fdd * t * t;
                seg.row_base = (int64_t)(((size_t)s * (size_t)sp->n_col + (size_t)ci) * (size_t)sp->stride);
                seg.unit_step = unit_step;
                seg.x0 = nu0 * inv_df_seg - u_s - (double)k0s + (double)sp->pad_bins;
                seg.b0 = (int64_t)floor(nu0 * inv_df_seg - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                seg.fstep_b = step_bins;
                return seg;
            };

            unsigned grid_nf = (unsigned)((Nf + 255) / 256);
            int32_t a_eff = (d_plus > Nf - 1) ? (Nf - 1) : d_plus;
            int32_t b_eff = (d_minus > Nf - 1) ? (Nf - 1) : d_minus;
            int32_t ab_sum = a_eff + b_eff;

            if (N == 1) {
                vn_gmp_seg_t s0 = make_seg(0);
                if (use_fp16) {
                    k_mp_init<__half><<<grid_nf, 256, 0, stream>>>((const __half *)d_emit_src, emit_row_len, s0, Nf, J,
                                                                   fp16_centre, (float *)d_V0, (float *)d_V1);
                } else {
                    k_mp_init<float><<<grid_nf, 256, 0, stream>>>((const float *)d_emit_src, emit_row_len, s0, Nf, J,
                                                                  0.0f, (float *)d_V0, (float *)d_V1);
                }
                k_mp_scan_final<<<grid_nf, 256, 0, stream>>>(
                    (const float *)(J ? d_V1 : d_V0), Nf, c0_lo, c0_step, c1, c2, c3, thr_eff, fp16_bias,
                    (int32_t *)d_nsurv, (vn_gmp_surv_t *)d_surv, max_surv);
            } else if (J == 0 && ab_sum >= 1 && ab_sum <= 16) {
                /* Multi-step fused shared-memory path: up to S_max transitions per launch (N=15 delta=[1,1] = 1 launch!) */
                int32_t S_max = 256 / ab_sum;
                if (S_max > 32) S_max = 32;
                if (S_max < 1) S_max = 1;
                size_t seg_bytes = (size_t)N * sizeof(vn_gmp_seg_t);
                void *d_segs_mp = NULL;
                if ((st = vn_gpu_scratch_get(5, seg_bytes, &d_segs_mp)) != VN_OK) break;
                vn_gmp_seg_t *h_segs_mp = (vn_gmp_seg_t *)vn_gpu_staging_get(seg_bytes);
                int own_segs = 0;
                if (!h_segs_mp) { h_segs_mp = (vn_gmp_seg_t *)malloc(seg_bytes); own_segs = 1; }
                if (!h_segs_mp) { st = VN_ENOMEM; break; }
                if (base > 0) cudaStreamSynchronize(stream);
                for (int32_t g = 0; g < N; g++) h_segs_mp[g] = make_seg(g);
                cudaMemcpyAsync(d_segs_mp, h_segs_mp, seg_bytes, cudaMemcpyHostToDevice, stream);
                if (own_segs) { cudaStreamSynchronize(stream); free(h_segs_mp); }

                float *cur = (float *)d_V0, *nxt = (float *)d_V0b;
                int32_t g_pos = 1;
                while (g_pos < N) {
                    int32_t rem = N - g_pos;
                    int32_t T_steps = (rem < S_max) ? rem : S_max;
                    int32_t is_first = (g_pos == 1) ? 1 : 0;
                    int32_t is_last = (g_pos + T_steps == N) ? 1 : 0;
                    if (use_fp16) {
                        k_mp_fused_j0_smem<__half><<<grid_nf, 256, 0, stream>>>(
                            cur, (const __half *)d_emit_src, emit_row_len, (const vn_gmp_seg_t *)d_segs_mp,
                            g_pos, T_steps, Nf, a_eff, b_eff, is_first, is_last,
                            c0_lo, c0_step, c1, c2, c3, fp16_centre, thr_eff, fp16_bias, nxt,
                            (int32_t *)d_nsurv, (vn_gmp_surv_t *)d_surv, max_surv);
                    } else {
                        k_mp_fused_j0_smem<float><<<grid_nf, 256, 0, stream>>>(
                            cur, (const float *)d_emit_src, emit_row_len, (const vn_gmp_seg_t *)d_segs_mp,
                            g_pos, T_steps, Nf, a_eff, b_eff, is_first, is_last,
                            c0_lo, c0_step, c1, c2, c3, 0.0f, thr, 0.0f, nxt,
                            (int32_t *)d_nsurv, (vn_gmp_surv_t *)d_surv, max_surv);
                    }
                    float *sw = cur; cur = nxt; nxt = sw;
                    g_pos += T_steps;
                }
            } else if (use_smem_fast) {
                vn_gmp_seg_t s0 = make_seg(0);
                if (use_fp16) {
                    k_mp_init<__half><<<grid_nf, 256, 0, stream>>>((const __half *)d_emit_src, emit_row_len, s0, Nf, J,
                                                                   fp16_centre, (float *)d_V0, (float *)d_V1);
                } else {
                    k_mp_init<float><<<grid_nf, 256, 0, stream>>>((const float *)d_emit_src, emit_row_len, s0, Nf, J,
                                                                  0.0f, (float *)d_V0, (float *)d_V1);
                }
                float *cur = (float *)d_V0, *nxt = (float *)d_V0b;
                for (int32_t g = 1; g < N; g++) {
                    vn_gmp_seg_t sg = make_seg(g);
                    int32_t is_last = (g == N - 1) ? 1 : 0;
                    if (use_fp16) {
                        k_mp_step_j0_smem<__half><<<grid_nf, 256, 0, stream>>>(
                            cur, (const __half *)d_emit_src, emit_row_len, sg, Nf, a_eff, b_eff, is_last,
                            c0_lo, c0_step, c1, c2, c3, fp16_centre, thr_eff, fp16_bias, nxt,
                            (int32_t *)d_nsurv, (vn_gmp_surv_t *)d_surv, max_surv);
                    } else {
                        k_mp_step_j0_smem<float><<<grid_nf, 256, 0, stream>>>(
                            cur, (const float *)d_emit_src, emit_row_len, sg, Nf, a_eff, b_eff, is_last,
                            c0_lo, c0_step, c1, c2, c3, 0.0f, thr, 0.0f, nxt,
                            (int32_t *)d_nsurv, (vn_gmp_surv_t *)d_surv, max_surv);
                    }
                    float *sw = cur; cur = nxt; nxt = sw;
                }
            } else {
                vn_gmp_seg_t s0 = make_seg(0);
                if (use_fp16) {
                    k_mp_init<__half><<<grid_nf, 256, 0, stream>>>((const __half *)d_emit_src, emit_row_len, s0, Nf, J,
                                                                   fp16_centre, (float *)d_V0, (float *)d_V1);
                } else {
                    k_mp_init<float><<<grid_nf, 256, 0, stream>>>((const float *)d_emit_src, emit_row_len, s0, Nf, J,
                                                                  0.0f, (float *)d_V0, (float *)d_V1);
                }
                float *d_M0 = (float *)d_M;
                float *d_M1 = J ? (d_M0 + row_pad) : NULL;
                float *d_MJ = J ? (d_M0 + 2 * row_pad) : NULL;
                float *d_P = (float *)d_PS, *d_S = d_P + vh_len;
                for (int32_t g = 1; g < N; g++) {
                    vn_gmp_seg_t sg = make_seg(g);
                    if (J == 0) {
                        gpu_runmax((const float *)d_V0, d_M0, Nf, d_plus, d_minus, d_P, d_S, stream);
                        if (use_fp16) {
                            k_mp_add_j0<__half><<<grid_nf, 256, 0, stream>>>(d_M0, (const __half *)d_emit_src, emit_row_len, sg, Nf, fp16_centre, (float *)d_V0);
                        } else {
                            k_mp_add_j0<float><<<grid_nf, 256, 0, stream>>>(d_M0, (const float *)d_emit_src, emit_row_len, sg, Nf, 0.0f, (float *)d_V0);
                        }
                    } else {
                        gpu_runmax((const float *)d_V0, d_M0, Nf, d_plus, d_minus, d_P, d_S, stream);
                        gpu_runmax((const float *)d_V0, d_MJ, Nf, J_cells, J_cells, d_P, d_S, stream);
                        gpu_runmax((const float *)d_V1, d_M1, Nf, d_plus, d_minus, d_P, d_S, stream);
                        if (use_fp16) {
                            k_mp_add_j1<__half><<<grid_nf, 256, 0, stream>>>(
                                d_M0, d_M1, d_MJ, (const __half *)d_emit_src, emit_row_len, sg, Nf, fp16_centre, (float *)d_V0, (float *)d_V1);
                        } else {
                            k_mp_add_j1<float><<<grid_nf, 256, 0, stream>>>(
                                d_M0, d_M1, d_MJ, (const float *)d_emit_src, emit_row_len, sg, Nf, 0.0f, (float *)d_V0, (float *)d_V1);
                        }
                    }
                }
                k_mp_scan_final<<<grid_nf, 256, 0, stream>>>(
                    (const float *)(J ? d_V1 : d_V0), Nf, c0_lo, c0_step, c1, c2, c3, thr_eff, fp16_bias,
                    (int32_t *)d_nsurv, (vn_gmp_surv_t *)d_surv, max_surv);
            }
        }

        if (st != VN_OK) break;
        cudaMemcpyAsync(&h_nsurv, d_nsurv, sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
        cudaError_t ce_ns2 = cudaStreamSynchronize(stream);
        if (ce_ns2 != cudaSuccess) {
            st = vn_gpu_report_cuda_err("gpu_maxplus/list_nsurv_sync", (int)ce_ns2, VN_EINTERNAL);
            break;
        }
        if (h_nsurv <= max_surv) break;
        max_surv = h_nsurv;
    }

    if (st == VN_OK) {
        if (h_nsurv == 0) {
            st = vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
        } else if (n_base == 1 && h_nsurv > 256) {
            /* Fast GPU CUB radix sort by cell index k (avoids multi-ms CPU qsort when survivor count is large) */
            int32_t n_take = (h_nsurv <= max_surv) ? h_nsurv : max_surv;
            int32_t c1 = bb.lo[1], c2 = bb.lo[2], c3 = bb.lo[3];
            int32_t c_rest[3] = {c1, c2, c3};
            int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
            (void)vn_comb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step);

            int32_t end_bit = 1;
            { int32_t v = Nf_max > 1 ? (Nf_max - 1) : 1; while ((1 << end_bit) <= v && end_bit < 32) end_bit++; }
            size_t kv_bytes = ((size_t)n_take * sizeof(uint32_t) + 15) & ~15u;
            size_t tmp_bytes = 0;
            cub::DeviceRadixSort::SortPairs(NULL, tmp_bytes, (uint32_t *)NULL, (uint32_t *)NULL,
                                            (float *)NULL, (float *)NULL, n_take, 0, end_bit, stream);
            void *d_kv = NULL, *d_cub = NULL;
            if ((st = vn_gpu_scratch_get(2, 4u * kv_bytes + 64, &d_kv)) == VN_OK &&
                (st = vn_gpu_scratch_get(3, tmp_bytes > 256 ? tmp_bytes : 256, &d_cub)) == VN_OK) {
                uint32_t *d_kin  = (uint32_t *)d_kv;
                uint32_t *d_kout = (uint32_t *)((char *)d_kv + kv_bytes);
                float    *d_vin  = (float *)((char *)d_kv + 2u * kv_bytes);
                float    *d_vout = (float *)((char *)d_kv + 3u * kv_bytes);
                k_mp_unpack_keys<<<(unsigned)((n_take + 255) / 256), 256, 0, stream>>>(
                    (const vn_gmp_surv_t *)d_surv, n_take, d_kin, d_vin);
                cub::DeviceRadixSort::SortPairs(d_cub, tmp_bytes, d_kin, d_kout, d_vin, d_vout, n_take, 0, end_bit, stream);

                if (!out->stat || out->t.cap < n_take) {
                    st = vn_survivors_alloc(arena, n_take, out->stage, out);
                }
                if (st == VN_OK) {
                    size_t hk_bytes = (size_t)n_take * sizeof(uint32_t);
                    size_t hv_bytes = (size_t)n_take * sizeof(float);
                    size_t hk_al = (hk_bytes + 63u) & ~63u;
                    uint8_t *stg = (uint8_t *)vn_gpu_staging_get(hk_al + hv_bytes);
                    uint32_t *h_k = stg ? (uint32_t *)stg : (uint32_t *)malloc(hk_bytes);
                    float    *h_v = stg ? (float *)(stg + hk_al) : NULL;
                    if (!h_k) {
                        st = VN_ENOMEM;
                    } else {
                        cudaMemcpyAsync(h_k, d_kout, hk_bytes, cudaMemcpyDeviceToHost, stream);
                        cudaMemcpyAsync(h_v ? h_v : out->stat, d_vout, hv_bytes, cudaMemcpyDeviceToHost, stream);
                        cudaStreamSynchronize(stream);
                        if (h_v) memcpy(out->stat, h_v, hv_bytes);
                        out->t.n = n_take;
                        double lam_base[VN_NPHYS];
                        vn_bank_eval_lam(bank, c0_lo, c1, c2, lam_base);
                        double g00 = bank->gen[0][0] * (double)c0_step;
                        double g10 = bank->gen[1][0] * (double)c0_step;
                        double g20 = bank->gen[2][0] * (double)c0_step;
                        int32_t *oc0 = out->t.c[0], *oc1 = out->t.c[1], *oc2 = out->t.c[2], *oc3 = out->t.c[3];
                        double *ol0 = out->t.lam[0], *ol1 = out->t.lam[1], *ol2 = out->t.lam[2];
                        int64_t *opar = out->t.parent;
                        uint32_t *osh = out->t.shift_id;
                        int32_t *oaux = out->aux;
                        uint32_t sid = bank->shift_id;
                        if (c0_step == 1) {
                            for (int32_t i = 0; i < n_take; i++) oc0[i] = c0_lo + (int32_t)h_k[i];
                        } else {
                            for (int32_t i = 0; i < n_take; i++) oc0[i] = c0_lo + (int32_t)h_k[i] * c0_step;
                        }
                        if (oaux) memcpy(oaux, h_k, hk_bytes);
                        for (int32_t i = 0; i < n_take; i++) ol0[i] = lam_base[0] + (double)h_k[i] * g00;
                        if (g10 == 0.0) { double v = lam_base[1]; for (int32_t i = 0; i < n_take; i++) ol1[i] = v; }
                        else { for (int32_t i = 0; i < n_take; i++) ol1[i] = lam_base[1] + (double)h_k[i] * g10; }
                        if (g20 == 0.0) { double v = lam_base[2]; for (int32_t i = 0; i < n_take; i++) ol2[i] = v; }
                        else { for (int32_t i = 0; i < n_take; i++) ol2[i] = lam_base[2] + (double)h_k[i] * g20; }
                        for (int32_t i = 0; i < n_take; i++) oc1[i] = c1;
                        for (int32_t i = 0; i < n_take; i++) oc2[i] = c2;
                        for (int32_t i = 0; i < n_take; i++) oc3[i] = c3;
                        for (int32_t i = 0; i < n_take; i++) opar[i] = -1;
                        for (int32_t i = 0; i < n_take; i++) osh[i] = sid;
                        memset(out->flags, 0, (size_t)n_take * sizeof(out->flags[0]));
                        memset(out->cluster, 0, (size_t)n_take * sizeof(out->cluster[0]));
                        if (!stg) free(h_k);
                    }
                }
            }
        } else {
            int32_t n_take = (h_nsurv <= max_surv) ? h_nsurv : max_surv;
            vn_gmp_surv_t *tmp = (vn_gmp_surv_t *)malloc((size_t)n_take * sizeof(vn_gmp_surv_t));
            vn_surv_rec *recs = (vn_surv_rec *)malloc((size_t)n_take * sizeof(vn_surv_rec));
            if (!tmp || !recs) {
                free(tmp); free(recs); st = VN_ENOMEM;
            } else {
                cudaMemcpyAsync(tmp, d_surv, (size_t)n_take * sizeof(vn_gmp_surv_t), cudaMemcpyDeviceToHost, stream);
                cudaStreamSynchronize(stream);
                for (int32_t i = 0; i < n_take; i++) {
                    recs[i].c[0] = tmp[i].c0;
                    recs[i].c[1] = tmp[i].c1;
                    recs[i].c[2] = tmp[i].c2;
                    recs[i].c[3] = tmp[i].c3;
                    vn_bank_eval_lam(bank, recs[i].c[0], recs[i].c[1], recs[i].c[2], recs[i].lam);
                    recs[i].stat = tmp[i].stat;
                    recs[i].aux = tmp[i].aux;
                }
                st = vn_comb_finalize_survivors(out, arena, recs, n_take, bank->shift_id);
                free(tmp); free(recs);
            }
        }
    }

    free(col_cr);
    free(col_sr);
    free(h_csegs);

    if (st == VN_OK) {
        uint64_t n_bnd = (N > 1) ? (uint64_t)(N - 1) : 0u;
        vn_count(cnt, VN_U_TEMPLATE, total_tpl);
        vn_count(cnt, VN_U_MAXPLUS_CELL, (uint64_t)(1 + J) * total_tpl * n_bnd);
        if (is_coh) {
            int32_t M_act = 0;
            for (int32_t m = 0; m < N * G; m++) {
                int32_t s = s_start + m;
                if (!sp->seg_active || sp->seg_active[s]) M_act++;
            }
            vn_count(cnt, VN_U_CHILD_TERM, total_tpl * (uint64_t)M_act);
            vn_count(cnt, VN_U_SEGCOMB_FLOP, total_tpl * (52u * (uint64_t)M_act + 300u));
        }
    }
    return st;
}
