/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_incoh_tree_impl.cuh -- Instantiated twice by gpu_incoh_tree.cu:
 *   namespace gtree_f32 (gtree_t = float,  GTREE_FP16 = 0): EXACT fp32 path
 *   namespace gtree_f16 (gtree_t = __half, GTREE_FP16 = 1): APPROXIMATE centred fp16 storage + fp32 accumulators
 */
/* ---- device helpers --------------------------------------------------------------------------------------------- */
__device__ __forceinline__ float gtree_load_seg(const gtree_t *__restrict__ sp_data, int64_t row_len,
                                                const vn_gtree_seg_t S, int32_t k0_off, int32_t x) {
    if (S.row_base < 0) return 0.0f;
    int64_t idx = S.base_off + (int64_t)k0_off + (int64_t)x;
    if ((uint64_t)idx >= (uint64_t)row_len) return GTREE_OOB_VAL;
    return gtree_ldg(sp_data + (size_t)S.row_base + (size_t)idx);
}

__device__ __forceinline__ float gtree_load_buf(const gtree_t *__restrict__ row, int32_t stride, int32_t x) {
    return ((uint32_t)x < (uint32_t)stride) ? gtree_ldg(row + x) : 0.0f;
}

__device__ __forceinline__ bool gtree_seg_in_range(const vn_gtree_seg_t S, int32_t k0_off,
                                                   int32_t u_min, int32_t u_max, int64_t row_len) {
    if (S.row_base < 0) return false;
    int64_t i_min = S.base_off + (int64_t)k0_off + (int64_t)u_min;
    int64_t i_max = S.base_off + (int64_t)k0_off + (int64_t)u_max;
    return ((uint64_t)i_min < (uint64_t)row_len) && ((uint64_t)i_max < (uint64_t)row_len);
}

/* Warp-shuffle radix-4 butterfly: 4 LDG + 6 __shfl_up_sync instead of 10 LDG (-60% LSU loads, bit-exact order!).
 * MUST be called warp-convergently (all 32 lanes active, contiguous u = u_base + tx, guaranteed in-bounds!). */
__device__ __forceinline__ void gtree_radix4_warp_fast(const gtree_t *__restrict__ p0, const gtree_t *__restrict__ p1,
                                                       const gtree_t *__restrict__ p2, const gtree_t *__restrict__ p3,
                                                       int32_t u, int32_t q,
                                                       float &o0, float &o1, float &o2, float &o3) {
    const int lane = (int)(threadIdx.x & 31);
    const int32_t u1 = u - q;
    const int32_t u2 = u - 2 * q;
    const int32_t u3 = u - 3 * q;
    float a  = gtree_ldg(p0 + u);
    float b0 = gtree_ldg(p1 + u1);
    float c0 = gtree_ldg(p2 + u2);
    float e0 = gtree_ldg(p3 + u3);

    float b1 = __shfl_up_sync(0xFFFFFFFFu, b0, 1);
    if (lane == 0) b1 = gtree_ldg(p1 + (u1 - 1));

    float c1 = __shfl_up_sync(0xFFFFFFFFu, c0, 1);
    float c2 = __shfl_up_sync(0xFFFFFFFFu, c0, 2);
    if (lane < 2) {
        if (lane == 0) {
            c1 = gtree_ldg(p2 + (u2 - 1));
            c2 = gtree_ldg(p2 + (u2 - 2));
        } else {
            c2 = gtree_ldg(p2 + (u2 - 2));
        }
    }

    float e1 = __shfl_up_sync(0xFFFFFFFFu, e0, 1);
    float e2 = __shfl_up_sync(0xFFFFFFFFu, e0, 2);
    float e3 = __shfl_up_sync(0xFFFFFFFFu, e0, 3);
    if (lane < 3) {
        if (lane == 0) {
            e1 = gtree_ldg(p3 + (u3 - 1));
            e2 = gtree_ldg(p3 + (u3 - 2));
            e3 = gtree_ldg(p3 + (u3 - 3));
        } else if (lane == 1) {
            e2 = gtree_ldg(p3 + (u3 - 2));
            e3 = gtree_ldg(p3 + (u3 - 3));
        } else {
            e3 = gtree_ldg(p3 + (u3 - 3));
        }
    }

    float l0 = a + b0;
    float l1 = a + b1;
    o0 = l0 + (c0 + e0);
    o1 = l0 + (c1 + e1);
    o2 = l1 + (c1 + e2);
    o3 = l1 + (c2 + e3);
}

__device__ __forceinline__ void gtree_radix4_seg_fast(const gtree_t *__restrict__ p0, const gtree_t *__restrict__ p1,
                                                      const gtree_t *__restrict__ p2, const gtree_t *__restrict__ p3,
                                                      int32_t u, float &o0, float &o1, float &o2, float &o3) {
    float a = gtree_ldg(p0 + u);
    float l0 = a + gtree_ldg(p1 + u);
    float l1 = a + gtree_ldg(p1 + u - 1);
    float c0 = gtree_ldg(p2 + u);
    float c1 = gtree_ldg(p2 + u - 1);
    float c2 = gtree_ldg(p2 + u - 2);
    float e0 = gtree_ldg(p3 + u);
    float e1 = gtree_ldg(p3 + u - 1);
    float e2 = gtree_ldg(p3 + u - 2);
    float e3 = gtree_ldg(p3 + u - 3);
    o0 = l0 + (c0 + e0);
    o1 = l0 + (c1 + e1);
    o2 = l1 + (c1 + e2);
    o3 = l1 + (c2 + e3);
}

__device__ __forceinline__ void gtree_radix4_seg_safe(const gtree_t *__restrict__ sp_data, int64_t row_len,
                                                      const vn_gtree_seg_t S0, const vn_gtree_seg_t S1,
                                                      const vn_gtree_seg_t S2, const vn_gtree_seg_t S3,
                                                      int32_t k0_off, int32_t u,
                                                      float &o0, float &o1, float &o2, float &o3) {
    float a = gtree_load_seg(sp_data, row_len, S0, k0_off, u);
    float l0 = a + gtree_load_seg(sp_data, row_len, S1, k0_off, u);
    float l1 = a + gtree_load_seg(sp_data, row_len, S1, k0_off, u - 1);
    float c0 = gtree_load_seg(sp_data, row_len, S2, k0_off, u);
    float c1 = gtree_load_seg(sp_data, row_len, S2, k0_off, u - 1);
    float c2 = gtree_load_seg(sp_data, row_len, S2, k0_off, u - 2);
    float e0 = gtree_load_seg(sp_data, row_len, S3, k0_off, u);
    float e1 = gtree_load_seg(sp_data, row_len, S3, k0_off, u - 1);
    float e2 = gtree_load_seg(sp_data, row_len, S3, k0_off, u - 2);
    float e3 = gtree_load_seg(sp_data, row_len, S3, k0_off, u - 3);
    o0 = l0 + (c0 + e0);
    o1 = l0 + (c1 + e1);
    o2 = l1 + (c1 + e2);
    o3 = l1 + (c2 + e3);
}

__device__ __forceinline__ void gtree_radix4_buf_fast(const gtree_t *__restrict__ r0, const gtree_t *__restrict__ r1,
                                                      const gtree_t *__restrict__ r2, const gtree_t *__restrict__ r3,
                                                      int32_t u, int32_t q,
                                                      float &o0, float &o1, float &o2, float &o3) {
    float a = gtree_ldg(r0 + u);
    float l0 = a + gtree_ldg(r1 + (u - q));
    float l1 = a + gtree_ldg(r1 + (u - q - 1));
    float c0 = gtree_ldg(r2 + (u - 2 * q));
    float c1 = gtree_ldg(r2 + (u - 2 * q - 1));
    float c2 = gtree_ldg(r2 + (u - 2 * q - 2));
    float e0 = gtree_ldg(r3 + (u - 3 * q));
    float e1 = gtree_ldg(r3 + (u - 3 * q - 1));
    float e2 = gtree_ldg(r3 + (u - 3 * q - 2));
    float e3 = gtree_ldg(r3 + (u - 3 * q - 3));
    o0 = l0 + (c0 + e0);
    o1 = l0 + (c1 + e1);
    o2 = l1 + (c1 + e2);
    o3 = l1 + (c2 + e3);
}

__device__ __forceinline__ void gtree_radix4_buf_safe(const gtree_t *__restrict__ r0, const gtree_t *__restrict__ r1,
                                                      const gtree_t *__restrict__ r2, const gtree_t *__restrict__ r3,
                                                      int32_t stride, int32_t u, int32_t q,
                                                      float &o0, float &o1, float &o2, float &o3) {
    float a = gtree_load_buf(r0, stride, u);
    float l0 = a + gtree_load_buf(r1, stride, u - q);
    float l1 = a + gtree_load_buf(r1, stride, u - q - 1);
    float c0 = gtree_load_buf(r2, stride, u - 2 * q);
    float c1 = gtree_load_buf(r2, stride, u - 2 * q - 1);
    float c2 = gtree_load_buf(r2, stride, u - 2 * q - 2);
    float e0 = gtree_load_buf(r3, stride, u - 3 * q);
    float e1 = gtree_load_buf(r3, stride, u - 3 * q - 1);
    float e2 = gtree_load_buf(r3, stride, u - 3 * q - 2);
    float e3 = gtree_load_buf(r3, stride, u - 3 * q - 3);
    o0 = l0 + (c0 + e0);
    o1 = l0 + (c1 + e1);
    o2 = l1 + (c1 + e2);
    o3 = l1 + (c2 + e3);
}

__device__ __forceinline__ void gtree_emit_warp(bool pass, int32_t c0, int32_t c1, int32_t c2, int32_t c3, float val,
                                                int32_t *d_nsurv, vn_gtree_surv_t *d_surv, int32_t max_surv) {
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
            d_surv[pos].stat = val;
        }
    }
}

/* ---- kernel 1a: leaf collapse (G_inc >= 1) directly from sp_data into buf --------------------------------------- */
__global__ void k_tree_collapse_leaf(const gtree_t *__restrict__ sp_data, int64_t row_len,
                                     const vn_gtree_seg_t *__restrict__ segs, int32_t k0_off,
                                     int32_t M_sub, int32_t G_inc,
                                     int32_t stride, int32_t x0, int32_t len, gtree_t *__restrict__ dst) {
    int32_t b = (int32_t)blockIdx.y;
    int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (b >= M_sub || k >= len) return;
    int32_t x = x0 + k;
    float acc = 0.0f;
    const int32_t s0 = b * G_inc;
    for (int32_t g = 0; g < G_inc; g++) {
        acc += gtree_load_seg(sp_data, row_len, segs[s0 + g], k0_off, x);
    }
    dst[(size_t)b * (size_t)stride + (size_t)x] = gtree_from_f32(acc);
}

/* ---- kernel 1b: level-1 butterfly directly from sp_data (G_inc == 1) -------------------------------------------- */
__global__ void k_tree_lvl1_direct(const gtree_t *__restrict__ sp_data, int64_t row_len,
                                   const vn_gtree_seg_t *__restrict__ segs, int32_t k0_off, int32_t nblk,
                                   int32_t d0, int32_t d1, int32_t stride, int32_t x0, int32_t len,
                                   gtree_t *__restrict__ dst) {
    int32_t t = (int32_t)blockIdx.y;
    int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (t >= nblk || k >= len) return;
    const int32_t x = x0 + k;
    const int32_t nd = d1 - d0 + 1;
    const vn_gtree_seg_t SL = segs[2 * t];
    const vn_gtree_seg_t SR = segs[2 * t + 1];
    float a = gtree_load_seg(sp_data, row_len, SL, k0_off, x);
    gtree_t *out_blk = dst + (size_t)t * (size_t)nd * (size_t)stride;
    if (d0 == 0 && d1 == 1) {
        out_blk[(size_t)x] = gtree_from_f32(a + gtree_load_seg(sp_data, row_len, SR, k0_off, x));
        out_blk[(size_t)stride + (size_t)x] = gtree_from_f32(a + gtree_load_seg(sp_data, row_len, SR, k0_off, x - 1));
    } else {
        for (int32_t d = d0; d <= d1; d++) {
            int32_t sh = (d + 1) >> 1;
            out_blk[(size_t)(d - d0) * (size_t)stride + (size_t)x] =
                gtree_from_f32(a + gtree_load_seg(sp_data, row_len, SR, k0_off, x - sh));
        }
    }
}

/* ---- kernel 1c: radix-4 level-1+2 fused directly from sp_data (G_inc == 1, L_sub >= 2) -------------------------- */
__global__ void k_tree_lvl12_direct(const gtree_t *__restrict__ sp_data, int64_t row_len,
                                    const vn_gtree_seg_t *__restrict__ segs, int32_t k0_off, int32_t nblk,
                                    int32_t d0, int32_t d1, int32_t stride, int32_t x0, int32_t len,
                                    gtree_t *__restrict__ dst) {
    int32_t t = (int32_t)blockIdx.y;
    int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (t >= nblk || k >= len) return;
    const int32_t x = x0 + k;
    const int32_t nd = d1 - d0 + 1;
    const vn_gtree_seg_t S0 = segs[4 * t + 0];
    const vn_gtree_seg_t S1 = segs[4 * t + 1];
    const vn_gtree_seg_t S2 = segs[4 * t + 2];
    const vn_gtree_seg_t S3 = segs[4 * t + 3];
    gtree_t *out_blk = dst + (size_t)t * (size_t)nd * (size_t)stride;

    float a = gtree_load_seg(sp_data, row_len, S0, k0_off, x);
    if (d0 == 0 && d1 == 3) {
        float L0 = a + gtree_load_seg(sp_data, row_len, S1, k0_off, x);
        float L1 = a + gtree_load_seg(sp_data, row_len, S1, k0_off, x - 1);
        float c0 = gtree_load_seg(sp_data, row_len, S2, k0_off, x);
        float c1 = gtree_load_seg(sp_data, row_len, S2, k0_off, x - 1);
        float c2 = gtree_load_seg(sp_data, row_len, S2, k0_off, x - 2);
        float e0 = gtree_load_seg(sp_data, row_len, S3, k0_off, x);
        float e1 = gtree_load_seg(sp_data, row_len, S3, k0_off, x - 1);
        float e2 = gtree_load_seg(sp_data, row_len, S3, k0_off, x - 2);
        float e3 = gtree_load_seg(sp_data, row_len, S3, k0_off, x - 3);
        out_blk[(size_t)0 * (size_t)stride + (size_t)x] = gtree_from_f32(L0 + (c0 + e0));
        out_blk[(size_t)1 * (size_t)stride + (size_t)x] = gtree_from_f32(L0 + (c1 + e1));
        out_blk[(size_t)2 * (size_t)stride + (size_t)x] = gtree_from_f32(L1 + (c1 + e2));
        out_blk[(size_t)3 * (size_t)stride + (size_t)x] = gtree_from_f32(L1 + (c2 + e3));
    } else {
        float L0 = (d0 <= 1) ? (a + gtree_load_seg(sp_data, row_len, S1, k0_off, x)) : 0.0f;
        float L1 = (d1 >= 2) ? (a + gtree_load_seg(sp_data, row_len, S1, k0_off, x - 1)) : 0.0f;
        if (d0 <= 0 && 0 <= d1) {
            float R0 = gtree_load_seg(sp_data, row_len, S2, k0_off, x) +
                       gtree_load_seg(sp_data, row_len, S3, k0_off, x);
            out_blk[(size_t)(0 - d0) * (size_t)stride + (size_t)x] = gtree_from_f32(L0 + R0);
        }
        if (d0 <= 1 && 1 <= d1) {
            float R1 = gtree_load_seg(sp_data, row_len, S2, k0_off, x - 1) +
                       gtree_load_seg(sp_data, row_len, S3, k0_off, x - 1);
            out_blk[(size_t)(1 - d0) * (size_t)stride + (size_t)x] = gtree_from_f32(L0 + R1);
        }
        if (d0 <= 2 && 2 <= d1) {
            float R2 = gtree_load_seg(sp_data, row_len, S2, k0_off, x - 1) +
                       gtree_load_seg(sp_data, row_len, S3, k0_off, x - 2);
            out_blk[(size_t)(2 - d0) * (size_t)stride + (size_t)x] = gtree_from_f32(L1 + R2);
        }
        if (d0 <= 3 && 3 <= d1) {
            float R3 = gtree_load_seg(sp_data, row_len, S2, k0_off, x - 2) +
                       gtree_load_seg(sp_data, row_len, S3, k0_off, x - 3);
            out_blk[(size_t)(3 - d0) * (size_t)stride + (size_t)x] = gtree_from_f32(L1 + R3);
        }
    }
}

/* ---- kernel 1d: radix-8 level-1+2+3 fused directly from sp_data (1 barrier, 4 KiB smem, fast interior ptrs!) ---- */
__global__ void k_tree_lvl123_direct(const gtree_t *__restrict__ sp_data, int64_t row_len,
                                     const vn_gtree_seg_t *__restrict__ segs, int32_t k0_off, int32_t nblk,
                                     int32_t d0, int32_t d1, int32_t stride, int32_t x0, int32_t len,
                                     gtree_t *__restrict__ dst) {
    constexpr int BX = 256;
    __shared__ float sB0[BX + 4], sB1[BX + 4], sB2[BX + 4], sB3[BX + 4];

    const int32_t tx = (int32_t)threadIdx.x;
    const int32_t t = (int32_t)blockIdx.y;
    if (t >= nblk) return;
    const int32_t x_blk = x0 + (int32_t)blockIdx.x * BX;
    const int32_t x = x_blk + tx;
    const int32_t nd = d1 - d0 + 1;

    /* Stage 1: right 4 leaves (8*t + 4..7) directly via L1 __ldg -> 1 barrier! */
    {
        const vn_gtree_seg_t S4 = segs[8 * t + 4];
        const vn_gtree_seg_t S5 = segs[8 * t + 5];
        const vn_gtree_seg_t S6 = segs[8 * t + 6];
        const vn_gtree_seg_t S7 = segs[8 * t + 7];
        const int32_t u0 = x_blk - 4;
        const int32_t u_hi = u0 + BX + 3;
        const bool fast = gtree_seg_in_range(S4, k0_off, u0, u_hi, row_len) &&
                          gtree_seg_in_range(S5, k0_off, u0 - 1, u_hi, row_len) &&
                          gtree_seg_in_range(S6, k0_off, u0 - 2, u_hi, row_len) &&
                          gtree_seg_in_range(S7, k0_off, u0 - 3, u_hi, row_len);
        if (fast) {
            const gtree_t *p4 = sp_data + S4.row_base + S4.base_off + k0_off;
            const gtree_t *p5 = sp_data + S5.row_base + S5.base_off + k0_off;
            const gtree_t *p6 = sp_data + S6.row_base + S6.base_off + k0_off;
            const gtree_t *p7 = sp_data + S7.row_base + S7.base_off + k0_off;
            float b0, b1, b2, b3;
            gtree_radix4_warp_fast(p4, p5, p6, p7, u0 + tx, 0, b0, b1, b2, b3);
            sB0[tx] = b0; sB1[tx] = b1; sB2[tx] = b2; sB3[tx] = b3;
            if (tx < 4) {
                int32_t i = tx + BX;
                gtree_radix4_seg_fast(p4, p5, p6, p7, u0 + i, b0, b1, b2, b3);
                sB0[i] = b0; sB1[i] = b1; sB2[i] = b2; sB3[i] = b3;
            }
        } else {
            for (int32_t i = tx; i < BX + 4; i += BX) {
                float b0, b1, b2, b3;
                gtree_radix4_seg_safe(sp_data, row_len, S4, S5, S6, S7, k0_off, u0 + i, b0, b1, b2, b3);
                sB0[i] = b0; sB1[i] = b1; sB2[i] = b2; sB3[i] = b3;
            }
        }
    }
    __syncthreads();

    {
        const vn_gtree_seg_t S0 = segs[8 * t + 0];
        const vn_gtree_seg_t S1 = segs[8 * t + 1];
        const vn_gtree_seg_t S2 = segs[8 * t + 2];
        const vn_gtree_seg_t S3 = segs[8 * t + 3];
        const int32_t x_hi = x_blk + BX - 1;
        const bool fast = gtree_seg_in_range(S0, k0_off, x_blk, x_hi, row_len) &&
                          gtree_seg_in_range(S1, k0_off, x_blk - 1, x_hi, row_len) &&
                          gtree_seg_in_range(S2, k0_off, x_blk - 2, x_hi, row_len) &&
                          gtree_seg_in_range(S3, k0_off, x_blk - 3, x_hi, row_len);
        float A0 = 0.0f, A1 = 0.0f, A2 = 0.0f, A3 = 0.0f;
        if (fast) {
            const gtree_t *p0 = sp_data + S0.row_base + S0.base_off + k0_off;
            const gtree_t *p1 = sp_data + S1.row_base + S1.base_off + k0_off;
            const gtree_t *p2 = sp_data + S2.row_base + S2.base_off + k0_off;
            const gtree_t *p3 = sp_data + S3.row_base + S3.base_off + k0_off;
            gtree_radix4_warp_fast(p0, p1, p2, p3, x, 0, A0, A1, A2, A3);
        } else if (x < x0 + len) {
            gtree_radix4_seg_safe(sp_data, row_len, S0, S1, S2, S3, k0_off, x, A0, A1, A2, A3);
        }

        if (x < x0 + len) {
            gtree_t *out_blk = dst + (size_t)t * (size_t)nd * (size_t)stride;
            if (d0 == 0 && d1 == 7) {
                out_blk[(size_t)0 * (size_t)stride + x] = gtree_from_f32(A0 + sB0[tx + 4]);
                out_blk[(size_t)1 * (size_t)stride + x] = gtree_from_f32(A0 + sB0[tx + 3]);
                out_blk[(size_t)2 * (size_t)stride + x] = gtree_from_f32(A1 + sB1[tx + 3]);
                out_blk[(size_t)3 * (size_t)stride + x] = gtree_from_f32(A1 + sB1[tx + 2]);
                out_blk[(size_t)4 * (size_t)stride + x] = gtree_from_f32(A2 + sB2[tx + 2]);
                out_blk[(size_t)5 * (size_t)stride + x] = gtree_from_f32(A2 + sB2[tx + 1]);
                out_blk[(size_t)6 * (size_t)stride + x] = gtree_from_f32(A3 + sB3[tx + 1]);
                out_blk[(size_t)7 * (size_t)stride + x] = gtree_from_f32(A3 + sB3[tx + 0]);
            } else {
                if (0 >= d0 && 0 <= d1) out_blk[(size_t)(0 - d0) * (size_t)stride + x] = gtree_from_f32(A0 + sB0[tx + 4]);
                if (1 >= d0 && 1 <= d1) out_blk[(size_t)(1 - d0) * (size_t)stride + x] = gtree_from_f32(A0 + sB0[tx + 3]);
                if (2 >= d0 && 2 <= d1) out_blk[(size_t)(2 - d0) * (size_t)stride + x] = gtree_from_f32(A1 + sB1[tx + 3]);
                if (3 >= d0 && 3 <= d1) out_blk[(size_t)(3 - d0) * (size_t)stride + x] = gtree_from_f32(A1 + sB1[tx + 2]);
                if (4 >= d0 && 4 <= d1) out_blk[(size_t)(4 - d0) * (size_t)stride + x] = gtree_from_f32(A2 + sB2[tx + 2]);
                if (5 >= d0 && 5 <= d1) out_blk[(size_t)(5 - d0) * (size_t)stride + x] = gtree_from_f32(A2 + sB2[tx + 1]);
                if (6 >= d0 && 6 <= d1) out_blk[(size_t)(6 - d0) * (size_t)stride + x] = gtree_from_f32(A3 + sB3[tx + 1]);
                if (7 >= d0 && 7 <= d1) out_blk[(size_t)(7 - d0) * (size_t)stride + x] = gtree_from_f32(A3 + sB3[tx + 0]);
            }
        }
    }
}

/* ---- kernel 1e: radix-16 level-1+2+3+4 fused directly from sp_data (12.4 KiB smem, zero intermediate writes!) --- */
__global__ void k_tree_lvl1234_direct(const gtree_t *__restrict__ sp_data, int64_t row_len,
                                      const vn_gtree_seg_t *__restrict__ segs, int32_t k0_off, int32_t nblk,
                                      int32_t d0, int32_t d1, int32_t stride, int32_t x0, int32_t len,
                                      gtree_t *__restrict__ dst) {
    constexpr int BX = 256;
    __shared__ float shB[4][BX + 12];
    __shared__ float shR[8][BX + 8];

    const int32_t tx = (int32_t)threadIdx.x;
    const int32_t t = (int32_t)blockIdx.y;
    if (t >= nblk) return;
    const int32_t x_blk = x0 + (int32_t)blockIdx.x * BX;
    const int32_t x = x_blk + tx;
    const int32_t nd = d1 - d0 + 1;
    const int32_t sbase = 16 * t;

    /* Stage 1: leaves 12..15 -> shB[0..3] at v = x_blk - 12 + i, i in [0, BX + 12) */
    {
        const vn_gtree_seg_t S0 = segs[sbase + 12], S1 = segs[sbase + 13];
        const vn_gtree_seg_t S2 = segs[sbase + 14], S3 = segs[sbase + 15];
        const int32_t v0 = x_blk - 12, v_hi = v0 + BX + 11;
        const bool fast = gtree_seg_in_range(S0, k0_off, v0, v_hi, row_len) &&
                          gtree_seg_in_range(S1, k0_off, v0 - 1, v_hi, row_len) &&
                          gtree_seg_in_range(S2, k0_off, v0 - 2, v_hi, row_len) &&
                          gtree_seg_in_range(S3, k0_off, v0 - 3, v_hi, row_len);
        if (fast) {
            const gtree_t *p0 = sp_data + S0.row_base + S0.base_off + k0_off;
            const gtree_t *p1 = sp_data + S1.row_base + S1.base_off + k0_off;
            const gtree_t *p2 = sp_data + S2.row_base + S2.base_off + k0_off;
            const gtree_t *p3 = sp_data + S3.row_base + S3.base_off + k0_off;
            float b0, b1, b2, b3;
            gtree_radix4_warp_fast(p0, p1, p2, p3, v0 + tx, 0, b0, b1, b2, b3);
            shB[0][tx] = b0; shB[1][tx] = b1; shB[2][tx] = b2; shB[3][tx] = b3;
            if (tx < 12) {
                int32_t i = tx + BX;
                gtree_radix4_seg_fast(p0, p1, p2, p3, v0 + i, b0, b1, b2, b3);
                shB[0][i] = b0; shB[1][i] = b1; shB[2][i] = b2; shB[3][i] = b3;
            }
        } else {
            for (int32_t i = tx; i < BX + 12; i += BX) {
                float b0, b1, b2, b3;
                gtree_radix4_seg_safe(sp_data, row_len, S0, S1, S2, S3, k0_off, v0 + i, b0, b1, b2, b3);
                shB[0][i] = b0; shB[1][i] = b1; shB[2][i] = b2; shB[3][i] = b3;
            }
        }
    }
    __syncthreads();

    /* Stage 2: leaves 8..11 + shB -> shR[0..7] at u = x_blk - 8 + i, i in [0, BX + 8) */
    {
        const vn_gtree_seg_t S0 = segs[sbase + 8], S1 = segs[sbase + 9];
        const vn_gtree_seg_t S2 = segs[sbase + 10], S3 = segs[sbase + 11];
        const int32_t u0 = x_blk - 8, u_hi = u0 + BX + 7;
        const bool fast = gtree_seg_in_range(S0, k0_off, u0, u_hi, row_len) &&
                          gtree_seg_in_range(S1, k0_off, u0 - 1, u_hi, row_len) &&
                          gtree_seg_in_range(S2, k0_off, u0 - 2, u_hi, row_len) &&
                          gtree_seg_in_range(S3, k0_off, u0 - 3, u_hi, row_len);
        if (fast) {
            const gtree_t *p0 = sp_data + S0.row_base + S0.base_off + k0_off;
            const gtree_t *p1 = sp_data + S1.row_base + S1.base_off + k0_off;
            const gtree_t *p2 = sp_data + S2.row_base + S2.base_off + k0_off;
            const gtree_t *p3 = sp_data + S3.row_base + S3.base_off + k0_off;
            float a0, a1, a2, a3;
            gtree_radix4_warp_fast(p0, p1, p2, p3, u0 + tx, 0, a0, a1, a2, a3);
            shR[0][tx] = a0 + shB[0][tx + 4];
            shR[1][tx] = a0 + shB[0][tx + 3];
            shR[2][tx] = a1 + shB[1][tx + 3];
            shR[3][tx] = a1 + shB[1][tx + 2];
            shR[4][tx] = a2 + shB[2][tx + 2];
            shR[5][tx] = a2 + shB[2][tx + 1];
            shR[6][tx] = a3 + shB[3][tx + 1];
            shR[7][tx] = a3 + shB[3][tx + 0];
            if (tx < 8) {
                int32_t i = tx + BX;
                gtree_radix4_seg_fast(p0, p1, p2, p3, u0 + i, a0, a1, a2, a3);
                shR[0][i] = a0 + shB[0][i + 4];
                shR[1][i] = a0 + shB[0][i + 3];
                shR[2][i] = a1 + shB[1][i + 3];
                shR[3][i] = a1 + shB[1][i + 2];
                shR[4][i] = a2 + shB[2][i + 2];
                shR[5][i] = a2 + shB[2][i + 1];
                shR[6][i] = a3 + shB[3][i + 1];
                shR[7][i] = a3 + shB[3][i + 0];
            }
        } else {
            for (int32_t i = tx; i < BX + 8; i += BX) {
                float a0, a1, a2, a3;
                gtree_radix4_seg_safe(sp_data, row_len, S0, S1, S2, S3, k0_off, u0 + i, a0, a1, a2, a3);
                shR[0][i] = a0 + shB[0][i + 4];
                shR[1][i] = a0 + shB[0][i + 3];
                shR[2][i] = a1 + shB[1][i + 3];
                shR[3][i] = a1 + shB[1][i + 2];
                shR[4][i] = a2 + shB[2][i + 2];
                shR[5][i] = a2 + shB[2][i + 1];
                shR[6][i] = a3 + shB[3][i + 1];
                shR[7][i] = a3 + shB[3][i + 0];
            }
        }
    }
    __syncthreads();

    /* Stage 3: leaves 4..7 -> shB[0..3] at u = x_blk - 4 + i, i in [0, BX + 4) */
    {
        const vn_gtree_seg_t S0 = segs[sbase + 4], S1 = segs[sbase + 5];
        const vn_gtree_seg_t S2 = segs[sbase + 6], S3 = segs[sbase + 7];
        const int32_t u0 = x_blk - 4, u_hi = u0 + BX + 3;
        const bool fast = gtree_seg_in_range(S0, k0_off, u0, u_hi, row_len) &&
                          gtree_seg_in_range(S1, k0_off, u0 - 1, u_hi, row_len) &&
                          gtree_seg_in_range(S2, k0_off, u0 - 2, u_hi, row_len) &&
                          gtree_seg_in_range(S3, k0_off, u0 - 3, u_hi, row_len);
        if (fast) {
            const gtree_t *p0 = sp_data + S0.row_base + S0.base_off + k0_off;
            const gtree_t *p1 = sp_data + S1.row_base + S1.base_off + k0_off;
            const gtree_t *p2 = sp_data + S2.row_base + S2.base_off + k0_off;
            const gtree_t *p3 = sp_data + S3.row_base + S3.base_off + k0_off;
            float b0, b1, b2, b3;
            gtree_radix4_warp_fast(p0, p1, p2, p3, u0 + tx, 0, b0, b1, b2, b3);
            shB[0][tx] = b0; shB[1][tx] = b1; shB[2][tx] = b2; shB[3][tx] = b3;
            if (tx < 4) {
                int32_t i = tx + BX;
                gtree_radix4_seg_fast(p0, p1, p2, p3, u0 + i, b0, b1, b2, b3);
                shB[0][i] = b0; shB[1][i] = b1; shB[2][i] = b2; shB[3][i] = b3;
            }
        } else {
            for (int32_t i = tx; i < BX + 4; i += BX) {
                float b0, b1, b2, b3;
                gtree_radix4_seg_safe(sp_data, row_len, S0, S1, S2, S3, k0_off, u0 + i, b0, b1, b2, b3);
                shB[0][i] = b0; shB[1][i] = b1; shB[2][i] = b2; shB[3][i] = b3;
            }
        }
    }
    __syncthreads();

    /* Stage 4: leaves 0..3 + shB -> L[0..7] in regs + shR -> 16 outputs! */
    {
        const vn_gtree_seg_t S0 = segs[sbase + 0], S1 = segs[sbase + 1];
        const vn_gtree_seg_t S2 = segs[sbase + 2], S3 = segs[sbase + 3];
        const int32_t x_hi = x_blk + BX - 1;
        const bool fast = gtree_seg_in_range(S0, k0_off, x_blk, x_hi, row_len) &&
                          gtree_seg_in_range(S1, k0_off, x_blk - 1, x_hi, row_len) &&
                          gtree_seg_in_range(S2, k0_off, x_blk - 2, x_hi, row_len) &&
                          gtree_seg_in_range(S3, k0_off, x_blk - 3, x_hi, row_len);
        float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
        if (fast) {
            const gtree_t *p0 = sp_data + S0.row_base + S0.base_off + k0_off;
            const gtree_t *p1 = sp_data + S1.row_base + S1.base_off + k0_off;
            const gtree_t *p2 = sp_data + S2.row_base + S2.base_off + k0_off;
            const gtree_t *p3 = sp_data + S3.row_base + S3.base_off + k0_off;
            gtree_radix4_warp_fast(p0, p1, p2, p3, x, 0, a0, a1, a2, a3);
        } else if (x < x0 + len) {
            gtree_radix4_seg_safe(sp_data, row_len, S0, S1, S2, S3, k0_off, x, a0, a1, a2, a3);
        }
        if (x < x0 + len) {
            float L[8];
            L[0] = a0 + shB[0][tx + 4];
            L[1] = a0 + shB[0][tx + 3];
            L[2] = a1 + shB[1][tx + 3];
            L[3] = a1 + shB[1][tx + 2];
            L[4] = a2 + shB[2][tx + 2];
            L[5] = a2 + shB[2][tx + 1];
            L[6] = a3 + shB[3][tx + 1];
            L[7] = a3 + shB[3][tx + 0];

            gtree_t *out_blk = dst + (size_t)t * (size_t)nd * (size_t)stride;
            if (d0 == 0 && d1 == 15) {
                #pragma unroll
                for (int j = 0; j < 8; j++) {
                    out_blk[(size_t)(2 * j + 0) * (size_t)stride + x] = gtree_from_f32(L[j] + shR[j][tx + 8 - j]);
                    out_blk[(size_t)(2 * j + 1) * (size_t)stride + x] = gtree_from_f32(L[j] + shR[j][tx + 7 - j]);
                }
            } else {
                #pragma unroll
                for (int j = 0; j < 8; j++) {
                    int32_t d_ev = 2 * j, d_od = 2 * j + 1;
                    if (d_ev >= d0 && d_ev <= d1) out_blk[(size_t)(d_ev - d0) * (size_t)stride + x] = gtree_from_f32(L[j] + shR[j][tx + 8 - j]);
                    if (d_od >= d0 && d_od <= d1) out_blk[(size_t)(d_od - d0) * (size_t)stride + x] = gtree_from_f32(L[j] + shR[j][tx + 7 - j]);
                }
            }
        }
    }
}

/* ---- kernel 2a: radix-2 butterfly stage (paired A reuse: O0 = A + B0, O1 = A + B1) ------------------------------ */
__global__ void k_tree_butterfly(const gtree_t *__restrict__ src, int32_t nblk,
                                 int32_t d0_prev, int32_t nd_prev,
                                 int32_t d0, int32_t d1, int32_t stride, int32_t x0, int32_t len,
                                 gtree_t *__restrict__ dst) {
    const int32_t nd = d1 - d0 + 1;
    const int32_t n_pairs = (d0 & 1) ? (1 + ((d1 - d0 + 1) >> 1)) : ((nd + 1) >> 1);
    const int32_t row_id = (int32_t)blockIdx.y;
    const int32_t t = row_id / n_pairs;
    const int32_t pid = row_id % n_pairs;
    const int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (t >= nblk || k >= len) return;

    const int32_t x = x0 + k;
    int32_t d, is_pair;
    if (d0 & 1) {
        if (pid == 0) { d = d0; is_pair = 0; }
        else { d = d0 + 1 + 2 * (pid - 1); is_pair = (d + 1 <= d1) ? 1 : 0; }
    } else {
        d = d0 + 2 * pid;
        is_pair = (d + 1 <= d1) ? 1 : 0;
    }
    if (d > d1) return;

    const int32_t q = (d >> 1) - d0_prev;
    const gtree_t *pL = src + ((size_t)(2 * t) * (size_t)nd_prev + (size_t)q) * (size_t)stride;
    const gtree_t *pR = src + ((size_t)(2 * t + 1) * (size_t)nd_prev + (size_t)q) * (size_t)stride;
    gtree_t *blkO = dst + (size_t)t * (size_t)nd * (size_t)stride;

    float a = gtree_ldg(pL + x);
    if (is_pair) {
        int32_t sh0 = d >> 1;
        blkO[(size_t)(d - d0) * (size_t)stride + (size_t)x]     = gtree_from_f32(a + gtree_ldg(pR + (x - sh0)));
        blkO[(size_t)(d + 1 - d0) * (size_t)stride + (size_t)x] = gtree_from_f32(a + gtree_ldg(pR + (x - sh0 - 1)));
    } else {
        int32_t sh = (d + 1) >> 1;
        blkO[(size_t)(d - d0) * (size_t)stride + (size_t)x] = gtree_from_f32(a + gtree_ldg(pR + (x - sh)));
    }
}

/* ---- kernel 2b: radix-4 (2-level fused) butterfly: l-2 -> l bit-identical to (B0+B1)+(B2+B3), zero __syncthreads() */
__global__ void k_tree_butterfly2(const gtree_t *__restrict__ src, int32_t nblk,
                                  int32_t d0_prev, int32_t nd_prev,
                                  int32_t d0, int32_t d1, int32_t stride, int32_t x0, int32_t len,
                                  gtree_t *__restrict__ dst) {
    const int32_t nd = d1 - d0 + 1;
    const int32_t q_lo = d0 >> 2;
    const int32_t q_hi = d1 >> 2;
    const int32_t nq = q_hi - q_lo + 1;
    const int32_t row_id = (int32_t)blockIdx.y;
    const int32_t t = row_id / nq;
    const int32_t q_idx = row_id - t * nq;
    const int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (t >= nblk || k >= len) return;

    const int32_t q = q_lo + q_idx;
    const int32_t qp = q - d0_prev;
    const int32_t x = x0 + k;

    const size_t blk_elems = (size_t)nd_prev * (size_t)stride;
    const size_t row_off = (size_t)qp * (size_t)stride;
    const gtree_t *p0 = src + (size_t)(4 * t + 0) * blk_elems + row_off;
    const gtree_t *p1 = src + (size_t)(4 * t + 1) * blk_elems + row_off;
    const gtree_t *p2 = src + (size_t)(4 * t + 2) * blk_elems + row_off;
    const gtree_t *p3 = src + (size_t)(4 * t + 3) * blk_elems + row_off;
    gtree_t *blkO = dst + (size_t)t * (size_t)nd * (size_t)stride;

    const int32_t d_base = 4 * q;
    const int32_t s1 = q;
    const int32_t s2 = 2 * q;
    const int32_t s3 = 3 * q;
    float a = gtree_ldg(p0 + x);

    if (d_base >= d0 && d_base + 3 <= d1) {
        float L0 = a + gtree_ldg(p1 + (x - s1));
        float L1 = a + gtree_ldg(p1 + (x - s1 - 1));
        float c0 = gtree_ldg(p2 + (x - s2));
        float c1 = gtree_ldg(p2 + (x - s2 - 1));
        float c2 = gtree_ldg(p2 + (x - s2 - 2));
        float e0 = gtree_ldg(p3 + (x - s3));
        float e1 = gtree_ldg(p3 + (x - s3 - 1));
        float e2 = gtree_ldg(p3 + (x - s3 - 2));
        float e3 = gtree_ldg(p3 + (x - s3 - 3));
        size_t o0 = (size_t)(d_base - d0) * (size_t)stride + (size_t)x;
        blkO[o0]                         = gtree_from_f32(L0 + (c0 + e0));
        blkO[o0 + (size_t)stride]        = gtree_from_f32(L0 + (c1 + e1));
        blkO[o0 + (size_t)2u * stride]   = gtree_from_f32(L1 + (c1 + e2));
        blkO[o0 + (size_t)3u * stride]   = gtree_from_f32(L1 + (c2 + e3));
    } else {
        float L0 = (d_base + 1 >= d0 && d_base <= d1) ? (a + gtree_ldg(p1 + (x - s1))) : 0.0f;
        float L1 = (d_base + 3 >= d0 && d_base + 2 <= d1) ? (a + gtree_ldg(p1 + (x - s1 - 1))) : 0.0f;
        if (d_base >= d0 && d_base <= d1) {
            blkO[(size_t)(d_base - d0) * (size_t)stride + (size_t)x] =
                gtree_from_f32(L0 + (gtree_ldg(p2 + (x - s2)) + gtree_ldg(p3 + (x - s3))));
        }
        if (d_base + 1 >= d0 && d_base + 1 <= d1) {
            blkO[(size_t)(d_base + 1 - d0) * (size_t)stride + (size_t)x] =
                gtree_from_f32(L0 + (gtree_ldg(p2 + (x - s2 - 1)) + gtree_ldg(p3 + (x - s3 - 1))));
        }
        if (d_base + 2 >= d0 && d_base + 2 <= d1) {
            blkO[(size_t)(d_base + 2 - d0) * (size_t)stride + (size_t)x] =
                gtree_from_f32(L1 + (gtree_ldg(p2 + (x - s2 - 1)) + gtree_ldg(p3 + (x - s3 - 2))));
        }
        if (d_base + 3 >= d0 && d_base + 3 <= d1) {
            blkO[(size_t)(d_base + 3 - d0) * (size_t)stride + (size_t)x] =
                gtree_from_f32(L1 + (gtree_ldg(p2 + (x - s2 - 2)) + gtree_ldg(p3 + (x - s3 - 3))));
        }
    }
}

/* ---- kernel 2c: radix-8 (3-level fused) butterfly: l-3 -> l (1 barrier, 4 KiB smem, L1 __ldg!) ----------------- */
__global__ void k_tree_butterfly3(const gtree_t *__restrict__ src, int32_t nblk,
                                  int32_t d0_prev, int32_t nd_prev,
                                  int32_t d0, int32_t d1, int32_t stride, int32_t x0, int32_t len,
                                  gtree_t *__restrict__ dst) {
    constexpr int BX = 256;
    __shared__ float sB0[BX + 4], sB1[BX + 4], sB2[BX + 4], sB3[BX + 4];

    const int32_t tx = (int32_t)threadIdx.x;
    const int32_t nd = d1 - d0 + 1;
    const int32_t q_lo = d0 >> 3;
    const int32_t q_hi = d1 >> 3;
    const int32_t nq = q_hi - q_lo + 1;
    const int32_t row_id = (int32_t)blockIdx.y;
    const int32_t t = row_id / nq;
    const int32_t q_idx = row_id - t * nq;
    if (t >= nblk) return;

    const int32_t q = q_lo + q_idx;
    const int32_t qp = q - d0_prev;
    const int32_t d_base = 8 * q;
    const int32_t x_blk = x0 + (int32_t)blockIdx.x * BX;
    const int32_t x = x_blk + tx;

    const size_t blk_elems = (size_t)nd_prev * (size_t)stride;
    const size_t row_off = (size_t)qp * (size_t)stride;

    /* Stage 1: right 4 sub-blocks (8*t + 4..7) directly via L1 __ldg -> 1 barrier! */
    {
        const gtree_t *r4 = src + (size_t)(8 * t + 4) * blk_elems + row_off;
        const gtree_t *r5 = src + (size_t)(8 * t + 5) * blk_elems + row_off;
        const gtree_t *r6 = src + (size_t)(8 * t + 6) * blk_elems + row_off;
        const gtree_t *r7 = src + (size_t)(8 * t + 7) * blk_elems + row_off;
        const int32_t u0 = x_blk - 4 * q - 4;
        const bool fast = (u0 - 3 * q - 3 >= 0) && (u0 + BX + 3 < stride);
        if (fast) {
            float b0, b1, b2, b3;
            gtree_radix4_warp_fast(r4, r5, r6, r7, u0 + tx, q, b0, b1, b2, b3);
            sB0[tx] = b0; sB1[tx] = b1; sB2[tx] = b2; sB3[tx] = b3;
            if (tx < 4) {
                int32_t i = tx + BX;
                gtree_radix4_buf_fast(r4, r5, r6, r7, u0 + i, q, b0, b1, b2, b3);
                sB0[i] = b0; sB1[i] = b1; sB2[i] = b2; sB3[i] = b3;
            }
        } else {
            for (int32_t i = tx; i < BX + 4; i += BX) {
                float b0, b1, b2, b3;
                gtree_radix4_buf_safe(r4, r5, r6, r7, stride, u0 + i, q, b0, b1, b2, b3);
                sB0[i] = b0; sB1[i] = b1; sB2[i] = b2; sB3[i] = b3;
            }
        }
    }
    __syncthreads();

    {
        const gtree_t *p0 = src + (size_t)(8 * t + 0) * blk_elems + row_off;
        const gtree_t *p1 = src + (size_t)(8 * t + 1) * blk_elems + row_off;
        const gtree_t *p2 = src + (size_t)(8 * t + 2) * blk_elems + row_off;
        const gtree_t *p3 = src + (size_t)(8 * t + 3) * blk_elems + row_off;
        const bool fast = (x_blk - 3 * q - 3 >= 0) && (x_blk + BX - 1 < stride);
        float A0 = 0.0f, A1 = 0.0f, A2 = 0.0f, A3 = 0.0f;
        if (fast) gtree_radix4_warp_fast(p0, p1, p2, p3, x, q, A0, A1, A2, A3);
        else if (x < x0 + len) gtree_radix4_buf_safe(p0, p1, p2, p3, stride, x, q, A0, A1, A2, A3);

        if (x < x0 + len) {
            gtree_t *out_blk = dst + (size_t)t * (size_t)nd * (size_t)stride;
            if (d_base >= d0 && d_base + 7 <= d1) {
                size_t o0 = (size_t)(d_base - d0) * (size_t)stride + (size_t)x;
                out_blk[o0]                         = gtree_from_f32(A0 + sB0[tx + 4]);
                out_blk[o0 + (size_t)1u * stride]   = gtree_from_f32(A0 + sB0[tx + 3]);
                out_blk[o0 + (size_t)2u * stride]   = gtree_from_f32(A1 + sB1[tx + 3]);
                out_blk[o0 + (size_t)3u * stride]   = gtree_from_f32(A1 + sB1[tx + 2]);
                out_blk[o0 + (size_t)4u * stride]   = gtree_from_f32(A2 + sB2[tx + 2]);
                out_blk[o0 + (size_t)5u * stride]   = gtree_from_f32(A2 + sB2[tx + 1]);
                out_blk[o0 + (size_t)6u * stride]   = gtree_from_f32(A3 + sB3[tx + 1]);
                out_blk[o0 + (size_t)7u * stride]   = gtree_from_f32(A3 + sB3[tx + 0]);
            } else {
                if (d_base + 0 >= d0 && d_base + 0 <= d1) out_blk[(size_t)(d_base + 0 - d0) * (size_t)stride + x] = gtree_from_f32(A0 + sB0[tx + 4]);
                if (d_base + 1 >= d0 && d_base + 1 <= d1) out_blk[(size_t)(d_base + 1 - d0) * (size_t)stride + x] = gtree_from_f32(A0 + sB0[tx + 3]);
                if (d_base + 2 >= d0 && d_base + 2 <= d1) out_blk[(size_t)(d_base + 2 - d0) * (size_t)stride + x] = gtree_from_f32(A1 + sB1[tx + 3]);
                if (d_base + 3 >= d0 && d_base + 3 <= d1) out_blk[(size_t)(d_base + 3 - d0) * (size_t)stride + x] = gtree_from_f32(A1 + sB1[tx + 2]);
                if (d_base + 4 >= d0 && d_base + 4 <= d1) out_blk[(size_t)(d_base + 4 - d0) * (size_t)stride + x] = gtree_from_f32(A2 + sB2[tx + 2]);
                if (d_base + 5 >= d0 && d_base + 5 <= d1) out_blk[(size_t)(d_base + 5 - d0) * (size_t)stride + x] = gtree_from_f32(A2 + sB2[tx + 1]);
                if (d_base + 6 >= d0 && d_base + 6 <= d1) out_blk[(size_t)(d_base + 6 - d0) * (size_t)stride + x] = gtree_from_f32(A3 + sB3[tx + 1]);
                if (d_base + 7 >= d0 && d_base + 7 <= d1) out_blk[(size_t)(d_base + 7 - d0) * (size_t)stride + x] = gtree_from_f32(A3 + sB3[tx + 0]);
            }
        }
    }
}

/* ---- kernel 3a2: fused level-(L_half-1)->root scan (direct __ldg, zero __syncthreads(), 100% L1/L2 coalesced!) -- */
__global__ void k_tree_r2_root_scan_fast(const gtree_t *__restrict__ SL_base, const gtree_t *__restrict__ SR_base,
                                         int32_t nd_p, int32_t stride, int32_t halo_L,
                                         int32_t d_lo, int32_t d_hi, int32_t c0_start, int32_t c1_base,
                                         int32_t c2, int32_t c3, int32_t scan_len, double mid_slope, float thr,
                                         int32_t *__restrict__ d_nsurv, vn_gtree_surv_t *__restrict__ d_surv,
                                         int32_t max_surv) {
    const int32_t q2_lo = d_lo >> 2;
    const int32_t q2_idx = (int32_t)blockIdx.y;
    const int32_t q2 = q2_lo + q2_idx;
    const int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    const bool in = (k < scan_len);

    const size_t blk_elems = (size_t)nd_p * (size_t)stride;
    const size_t row_off = (size_t)q2_idx * (size_t)stride;
    const gtree_t *pSL0 = SL_base + row_off;
    const gtree_t *pSL1 = SL_base + blk_elems + row_off;
    const gtree_t *pSR0 = SR_base + row_off;
    const gtree_t *pSR1 = SR_base + blk_elems + row_off;
    const int32_t d0 = 4 * q2;

    if (mid_slope == 0.0) {
        const int32_t x_blk = halo_L + (int32_t)blockIdx.x * (int32_t)blockDim.x;
        const int32_t x = halo_L + k;
        const bool fast = (x_blk - 3 * q2 - 3 >= 0) && (x_blk + (int32_t)blockDim.x - 1 < stride);
        float o0 = -FLT_MAX, o1 = -FLT_MAX, o2 = -FLT_MAX, o3 = -FLT_MAX;
        if (fast) {
            gtree_radix4_warp_fast(pSL0, pSL1, pSR0, pSR1, x, q2, o0, o1, o2, o3);
        } else if (in) {
            gtree_radix4_buf_safe(pSL0, pSL1, pSR0, pSR1, stride, x, q2, o0, o1, o2, o3);
        }
        float v0 = (in && d0 + 0 >= d_lo && d0 + 0 <= d_hi) ? o0 : -FLT_MAX;
        float v1 = (in && d0 + 1 >= d_lo && d0 + 1 <= d_hi) ? o1 : -FLT_MAX;
        float v2 = (in && d0 + 2 >= d_lo && d0 + 2 <= d_hi) ? o2 : -FLT_MAX;
        float v3 = (in && d0 + 3 >= d_lo && d0 + 3 <= d_hi) ? o3 : -FLT_MAX;
        float vmax = fmaxf(fmaxf(v0, v1), fmaxf(v2, v3));
        if (__any_sync(0xFFFFFFFFu, vmax >= thr)) {
            if (d0 + 0 >= d_lo && d0 + 0 <= d_hi)
                gtree_emit_warp(in && (v0 >= thr), c0_start + k, c1_base + d0 + 0, c2, c3, v0, d_nsurv, d_surv, max_surv);
            if (d0 + 1 >= d_lo && d0 + 1 <= d_hi)
                gtree_emit_warp(in && (v1 >= thr), c0_start + k, c1_base + d0 + 1, c2, c3, v1, d_nsurv, d_surv, max_surv);
            if (d0 + 2 >= d_lo && d0 + 2 <= d_hi)
                gtree_emit_warp(in && (v2 >= thr), c0_start + k, c1_base + d0 + 2, c2, c3, v2, d_nsurv, d_surv, max_surv);
            if (d0 + 3 >= d_lo && d0 + 3 <= d_hi)
                gtree_emit_warp(in && (v3 >= thr), c0_start + k, c1_base + d0 + 3, c2, c3, v3, d_nsurv, d_surv, max_surv);
        }
    } else {
        #pragma unroll
        for (int r = 0; r < 4; r++) {
            int32_t d = d0 + r;
            if (d < d_lo || d > d_hi) continue;
            bool pass = false;
            float val = 0.0f;
            if (in) {
                int32_t msh = (int32_t)floor((double)d * mid_slope + 0.5);
                int32_t x = halo_L + msh + k;
                int32_t sh_r = (d + 1) >> 1;
                int32_t sh_p = ((d >> 1) + 1) >> 1;
                float L = gtree_load_buf(pSL0, stride, x) + gtree_load_buf(pSL1, stride, x - sh_p);
                float R = gtree_load_buf(pSR0, stride, x - sh_r) + gtree_load_buf(pSR1, stride, x - sh_r - sh_p);
                val = L + R;
                pass = (val >= thr);
            }
            gtree_emit_warp(pass, c0_start + k, c1_base + d, c2, c3, val, d_nsurv, d_surv, max_surv);
        }
    }
}

/* ---- kernel 3a3: fused level-(L_half-2)->root scan (radix-8 root, 1 barrier, 4 KiB smem, mid_slope==0!) --------- */
__global__ void k_tree_r3_root_scan_fast(const gtree_t *__restrict__ SL_base, const gtree_t *__restrict__ SR_base,
                                         int32_t nd_p, int32_t stride, int32_t halo_L,
                                         int32_t d_lo, int32_t d_hi, int32_t c0_start, int32_t c1_base,
                                         int32_t c2, int32_t c3, int32_t scan_len, float thr,
                                         int32_t *__restrict__ d_nsurv, vn_gtree_surv_t *__restrict__ d_surv,
                                         int32_t max_surv) {
    constexpr int BX = 256;
    __shared__ float sB0[BX + 4], sB1[BX + 4], sB2[BX + 4], sB3[BX + 4];

    const int32_t tx = (int32_t)threadIdx.x;
    const int32_t q3_idx = (int32_t)blockIdx.y;
    const int32_t q3 = (d_lo >> 3) + q3_idx;
    const int32_t d_base = 8 * q3;
    const int32_t k_blk = (int32_t)blockIdx.x * BX;
    const int32_t k = k_blk + tx;
    const int32_t x_blk = halo_L + k_blk;
    const int32_t x = x_blk + tx;
    const bool in = (k < scan_len);

    const size_t blk_elems = (size_t)nd_p * (size_t)stride;
    const size_t row_off = (size_t)q3_idx * (size_t)stride;

    /* Stage 1: SR[0..3] -> sB0..sB3 at u = x_blk - 4*q3 - 4 + i */
    {
        const gtree_t *r0 = SR_base + 0u * blk_elems + row_off;
        const gtree_t *r1 = SR_base + 1u * blk_elems + row_off;
        const gtree_t *r2 = SR_base + 2u * blk_elems + row_off;
        const gtree_t *r3 = SR_base + 3u * blk_elems + row_off;
        const int32_t u0 = x_blk - 4 * q3 - 4;
        const bool fast = (u0 - 3 * q3 - 3 >= 0) && (u0 + BX + 3 < stride);
        if (fast) {
            float b0, b1, b2, b3;
            gtree_radix4_warp_fast(r0, r1, r2, r3, u0 + tx, q3, b0, b1, b2, b3);
            sB0[tx] = b0; sB1[tx] = b1; sB2[tx] = b2; sB3[tx] = b3;
            if (tx < 4) {
                int32_t i = tx + BX;
                gtree_radix4_buf_fast(r0, r1, r2, r3, u0 + i, q3, b0, b1, b2, b3);
                sB0[i] = b0; sB1[i] = b1; sB2[i] = b2; sB3[i] = b3;
            }
        } else {
            for (int32_t i = tx; i < BX + 4; i += BX) {
                float b0, b1, b2, b3;
                gtree_radix4_buf_safe(r0, r1, r2, r3, stride, u0 + i, q3, b0, b1, b2, b3);
                sB0[i] = b0; sB1[i] = b1; sB2[i] = b2; sB3[i] = b3;
            }
        }
    }
    __syncthreads();

    float v[8];
    #pragma unroll
    for (int r = 0; r < 8; r++) v[r] = -FLT_MAX;
    {
        const gtree_t *p0 = SL_base + 0u * blk_elems + row_off;
        const gtree_t *p1 = SL_base + 1u * blk_elems + row_off;
        const gtree_t *p2 = SL_base + 2u * blk_elems + row_off;
        const gtree_t *p3 = SL_base + 3u * blk_elems + row_off;
        const bool fast = (x_blk - 3 * q3 - 3 >= 0) && (x_blk + BX - 1 < stride);
        float A0 = 0.0f, A1 = 0.0f, A2 = 0.0f, A3 = 0.0f;
        if (fast) gtree_radix4_warp_fast(p0, p1, p2, p3, x, q3, A0, A1, A2, A3);
        else if (in) gtree_radix4_buf_safe(p0, p1, p2, p3, stride, x, q3, A0, A1, A2, A3);

        if (in) {
            if (d_base >= d_lo && d_base + 7 <= d_hi) {
                v[0] = A0 + sB0[tx + 4];
                v[1] = A0 + sB0[tx + 3];
                v[2] = A1 + sB1[tx + 3];
                v[3] = A1 + sB1[tx + 2];
                v[4] = A2 + sB2[tx + 2];
                v[5] = A2 + sB2[tx + 1];
                v[6] = A3 + sB3[tx + 1];
                v[7] = A3 + sB3[tx + 0];
            } else {
                if (d_base + 0 >= d_lo && d_base + 0 <= d_hi) v[0] = A0 + sB0[tx + 4];
                if (d_base + 1 >= d_lo && d_base + 1 <= d_hi) v[1] = A0 + sB0[tx + 3];
                if (d_base + 2 >= d_lo && d_base + 2 <= d_hi) v[2] = A1 + sB1[tx + 3];
                if (d_base + 3 >= d_lo && d_base + 3 <= d_hi) v[3] = A1 + sB1[tx + 2];
                if (d_base + 4 >= d_lo && d_base + 4 <= d_hi) v[4] = A2 + sB2[tx + 2];
                if (d_base + 5 >= d_lo && d_base + 5 <= d_hi) v[5] = A2 + sB2[tx + 1];
                if (d_base + 6 >= d_lo && d_base + 6 <= d_hi) v[6] = A3 + sB3[tx + 1];
                if (d_base + 7 >= d_lo && d_base + 7 <= d_hi) v[7] = A3 + sB3[tx + 0];
            }
        }
    }
    float vmax = fmaxf(fmaxf(fmaxf(v[0], v[1]), fmaxf(v[2], v[3])),
                       fmaxf(fmaxf(v[4], v[5]), fmaxf(v[6], v[7])));
    if (__any_sync(0xFFFFFFFFu, vmax >= thr)) {
        #pragma unroll
        for (int r = 0; r < 8; r++) {
            if (d_base + r >= d_lo && d_base + r <= d_hi) {
                gtree_emit_warp(in && (v[r] >= thr), c0_start + k, c1_base + d_base + r, c2, c3, v[r],
                                d_nsurv, d_surv, max_surv);
            }
        }
    }
}

/* ---- kernel 3a4: fused level-(L_half-3)->root scan (radix-16 root, 12.4 KiB smem, mid_slope==0!) ---------------- */
__global__ void k_tree_r4_root_scan_fast(const gtree_t *__restrict__ SL_base, const gtree_t *__restrict__ SR_base,
                                         int32_t nd_p, int32_t stride, int32_t halo_L,
                                         int32_t d_lo, int32_t d_hi, int32_t c0_start, int32_t c1_base,
                                         int32_t c2, int32_t c3, int32_t scan_len, float thr,
                                         int32_t *__restrict__ d_nsurv, vn_gtree_surv_t *__restrict__ d_surv,
                                         int32_t max_surv) {
    constexpr int BX = 256;
    __shared__ float shB[4][BX + 12];
    __shared__ float shR[8][BX + 8];

    const int32_t tx = (int32_t)threadIdx.x;
    const int32_t q4_idx = (int32_t)blockIdx.y;
    const int32_t q4 = (d_lo >> 4) + q4_idx;
    const int32_t d_base = 16 * q4;
    const int32_t k_blk = (int32_t)blockIdx.x * BX;
    const int32_t k = k_blk + tx;
    const int32_t x_blk = halo_L + k_blk;
    const int32_t x = x_blk + tx;
    const bool in = (k < scan_len);

    const size_t blk_elems = (size_t)nd_p * (size_t)stride;
    const size_t row_off = (size_t)q4_idx * (size_t)stride;

    /* Stage 1: SR[4..7] -> shB[0..3] at v = x_blk - 12*q4 - 12 + i */
    {
        const gtree_t *r4 = SR_base + 4u * blk_elems + row_off;
        const gtree_t *r5 = SR_base + 5u * blk_elems + row_off;
        const gtree_t *r6 = SR_base + 6u * blk_elems + row_off;
        const gtree_t *r7 = SR_base + 7u * blk_elems + row_off;
        const int32_t v0 = x_blk - 12 * q4 - 12;
        const bool fast = (v0 - 3 * q4 - 3 >= 0) && (v0 + BX + 11 < stride);
        if (fast) {
            float b0, b1, b2, b3;
            gtree_radix4_warp_fast(r4, r5, r6, r7, v0 + tx, q4, b0, b1, b2, b3);
            shB[0][tx] = b0; shB[1][tx] = b1; shB[2][tx] = b2; shB[3][tx] = b3;
            if (tx < 12) {
                int32_t i = tx + BX;
                gtree_radix4_buf_fast(r4, r5, r6, r7, v0 + i, q4, b0, b1, b2, b3);
                shB[0][i] = b0; shB[1][i] = b1; shB[2][i] = b2; shB[3][i] = b3;
            }
        } else {
            for (int32_t i = tx; i < BX + 12; i += BX) {
                float b0, b1, b2, b3;
                gtree_radix4_buf_safe(r4, r5, r6, r7, stride, v0 + i, q4, b0, b1, b2, b3);
                shB[0][i] = b0; shB[1][i] = b1; shB[2][i] = b2; shB[3][i] = b3;
            }
        }
    }
    __syncthreads();

    /* Stage 2: SR[0..3] + shB -> shR[0..7] at u = x_blk - 8*q4 - 8 + i */
    {
        const gtree_t *r0 = SR_base + 0u * blk_elems + row_off;
        const gtree_t *r1 = SR_base + 1u * blk_elems + row_off;
        const gtree_t *r2 = SR_base + 2u * blk_elems + row_off;
        const gtree_t *r3 = SR_base + 3u * blk_elems + row_off;
        const int32_t u0 = x_blk - 8 * q4 - 8;
        const bool fast = (u0 - 3 * q4 - 3 >= 0) && (u0 + BX + 7 < stride);
        if (fast) {
            float a0, a1, a2, a3;
            gtree_radix4_warp_fast(r0, r1, r2, r3, u0 + tx, q4, a0, a1, a2, a3);
            shR[0][tx] = a0 + shB[0][tx + 4];
            shR[1][tx] = a0 + shB[0][tx + 3];
            shR[2][tx] = a1 + shB[1][tx + 3];
            shR[3][tx] = a1 + shB[1][tx + 2];
            shR[4][tx] = a2 + shB[2][tx + 2];
            shR[5][tx] = a2 + shB[2][tx + 1];
            shR[6][tx] = a3 + shB[3][tx + 1];
            shR[7][tx] = a3 + shB[3][tx + 0];
            if (tx < 8) {
                int32_t i = tx + BX;
                gtree_radix4_buf_fast(r0, r1, r2, r3, u0 + i, q4, a0, a1, a2, a3);
                shR[0][i] = a0 + shB[0][i + 4];
                shR[1][i] = a0 + shB[0][i + 3];
                shR[2][i] = a1 + shB[1][i + 3];
                shR[3][i] = a1 + shB[1][i + 2];
                shR[4][i] = a2 + shB[2][i + 2];
                shR[5][i] = a2 + shB[2][i + 1];
                shR[6][i] = a3 + shB[3][i + 1];
                shR[7][i] = a3 + shB[3][i + 0];
            }
        } else {
            for (int32_t i = tx; i < BX + 8; i += BX) {
                float a0, a1, a2, a3;
                gtree_radix4_buf_safe(r0, r1, r2, r3, stride, u0 + i, q4, a0, a1, a2, a3);
                shR[0][i] = a0 + shB[0][i + 4];
                shR[1][i] = a0 + shB[0][i + 3];
                shR[2][i] = a1 + shB[1][i + 3];
                shR[3][i] = a1 + shB[1][i + 2];
                shR[4][i] = a2 + shB[2][i + 2];
                shR[5][i] = a2 + shB[2][i + 1];
                shR[6][i] = a3 + shB[3][i + 1];
                shR[7][i] = a3 + shB[3][i + 0];
            }
        }
    }
    __syncthreads();

    /* Stage 3: SL[4..7] -> shB[0..3] at u = x_blk - 4*q4 - 4 + i */
    {
        const gtree_t *p4 = SL_base + 4u * blk_elems + row_off;
        const gtree_t *p5 = SL_base + 5u * blk_elems + row_off;
        const gtree_t *p6 = SL_base + 6u * blk_elems + row_off;
        const gtree_t *p7 = SL_base + 7u * blk_elems + row_off;
        const int32_t u0 = x_blk - 4 * q4 - 4;
        const bool fast = (u0 - 3 * q4 - 3 >= 0) && (u0 + BX + 3 < stride);
        if (fast) {
            float b0, b1, b2, b3;
            gtree_radix4_warp_fast(p4, p5, p6, p7, u0 + tx, q4, b0, b1, b2, b3);
            shB[0][tx] = b0; shB[1][tx] = b1; shB[2][tx] = b2; shB[3][tx] = b3;
            if (tx < 4) {
                int32_t i = tx + BX;
                gtree_radix4_buf_fast(p4, p5, p6, p7, u0 + i, q4, b0, b1, b2, b3);
                shB[0][i] = b0; shB[1][i] = b1; shB[2][i] = b2; shB[3][i] = b3;
            }
        } else {
            for (int32_t i = tx; i < BX + 4; i += BX) {
                float b0, b1, b2, b3;
                gtree_radix4_buf_safe(p4, p5, p6, p7, stride, u0 + i, q4, b0, b1, b2, b3);
                shB[0][i] = b0; shB[1][i] = b1; shB[2][i] = b2; shB[3][i] = b3;
            }
        }
    }
    __syncthreads();

    /* Stage 4: SL[0..3] + shB -> L[0..7] + shR -> 16 root outputs + single warp-any guard! */
    float v[16];
    #pragma unroll
    for (int r = 0; r < 16; r++) v[r] = -FLT_MAX;
    {
        const gtree_t *p0 = SL_base + 0u * blk_elems + row_off;
        const gtree_t *p1 = SL_base + 1u * blk_elems + row_off;
        const gtree_t *p2 = SL_base + 2u * blk_elems + row_off;
        const gtree_t *p3 = SL_base + 3u * blk_elems + row_off;
        const bool fast = (x_blk - 3 * q4 - 3 >= 0) && (x_blk + BX - 1 < stride);
        float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
        if (fast) gtree_radix4_warp_fast(p0, p1, p2, p3, x, q4, a0, a1, a2, a3);
        else if (in) gtree_radix4_buf_safe(p0, p1, p2, p3, stride, x, q4, a0, a1, a2, a3);
        if (in) {
            float L[8];
            L[0] = a0 + shB[0][tx + 4];
            L[1] = a0 + shB[0][tx + 3];
            L[2] = a1 + shB[1][tx + 3];
            L[3] = a1 + shB[1][tx + 2];
            L[4] = a2 + shB[2][tx + 2];
            L[5] = a2 + shB[2][tx + 1];
            L[6] = a3 + shB[3][tx + 1];
            L[7] = a3 + shB[3][tx + 0];

            if (d_base >= d_lo && d_base + 15 <= d_hi) {
                #pragma unroll
                for (int j = 0; j < 8; j++) {
                    v[2 * j + 0] = L[j] + shR[j][tx + 8 - j];
                    v[2 * j + 1] = L[j] + shR[j][tx + 7 - j];
                }
            } else {
                #pragma unroll
                for (int j = 0; j < 8; j++) {
                    if (d_base + 2 * j + 0 >= d_lo && d_base + 2 * j + 0 <= d_hi)
                        v[2 * j + 0] = L[j] + shR[j][tx + 8 - j];
                    if (d_base + 2 * j + 1 >= d_lo && d_base + 2 * j + 1 <= d_hi)
                        v[2 * j + 1] = L[j] + shR[j][tx + 7 - j];
                }
            }
        }
    }
    float vmax = v[0];
    #pragma unroll
    for (int r = 1; r < 16; r++) vmax = fmaxf(vmax, v[r]);
    if (__any_sync(0xFFFFFFFFu, vmax >= thr)) {
        #pragma unroll
        for (int r = 0; r < 16; r++) {
            if (d_base + r >= d_lo && d_base + r <= d_hi) {
                gtree_emit_warp(in && (v[r] >= thr), c0_start + k, c1_base + d_base + r, c2, c3, v[r],
                                d_nsurv, d_surv, max_surv);
            }
        }
    }
}

/* ---- kernel 3a: single-pass L_tree == 2 leaf-to-survivor fast path (ZERO smem, ZERO barriers via __shfl_up!) --- */
__global__ void k_tree_L2_fused_scan(const gtree_t *__restrict__ sp_data, int64_t row_len,
                                     const vn_gtree_seg_t *__restrict__ segs, int32_t k0_off,
                                     int32_t c0_start, int32_t c1_base, int32_t c2, int32_t c3,
                                     int32_t d_lo, int32_t d_hi, int32_t halo_L, int32_t scan_len,
                                     double mid_slope, float thr,
                                     int32_t *__restrict__ d_nsurv, vn_gtree_surv_t *__restrict__ d_surv,
                                     int32_t max_surv) {
    constexpr int BX = 256;
    const int32_t tx = (int32_t)threadIdx.x;
    const int32_t k_blk = (int32_t)blockIdx.x * BX;
    const int32_t k = k_blk + tx;
    const bool in = (k < scan_len);
    const vn_gtree_seg_t S0 = segs[0], S1 = segs[1], S2 = segs[2], S3 = segs[3];

    if (mid_slope == 0.0) {
        const int32_t x_blk = halo_L + k_blk;
        const int32_t x_hi = x_blk + BX - 1;
        const bool fast = gtree_seg_in_range(S0, k0_off, x_blk, x_hi, row_len) &&
                          gtree_seg_in_range(S1, k0_off, x_blk - 1, x_hi, row_len) &&
                          gtree_seg_in_range(S2, k0_off, x_blk - 2, x_hi, row_len) &&
                          gtree_seg_in_range(S3, k0_off, x_blk - 3, x_hi, row_len);
        float o0 = -FLT_MAX, o1 = -FLT_MAX, o2 = -FLT_MAX, o3 = -FLT_MAX;
        if (fast) {
            const gtree_t *p0 = sp_data + S0.row_base + S0.base_off + k0_off;
            const gtree_t *p1 = sp_data + S1.row_base + S1.base_off + k0_off;
            const gtree_t *p2 = sp_data + S2.row_base + S2.base_off + k0_off;
            const gtree_t *p3 = sp_data + S3.row_base + S3.base_off + k0_off;
            gtree_radix4_warp_fast(p0, p1, p2, p3, x_blk + tx, 0, o0, o1, o2, o3);
        } else if (in) {
            gtree_radix4_seg_safe(sp_data, row_len, S0, S1, S2, S3, k0_off, x_blk + tx, o0, o1, o2, o3);
        }
        float v0 = (in && 0 >= d_lo && 0 <= d_hi) ? o0 : -FLT_MAX;
        float v1 = (in && 1 >= d_lo && 1 <= d_hi) ? o1 : -FLT_MAX;
        float v2 = (in && 2 >= d_lo && 2 <= d_hi) ? o2 : -FLT_MAX;
        float v3 = (in && 3 >= d_lo && 3 <= d_hi) ? o3 : -FLT_MAX;
        float vmax = fmaxf(fmaxf(v0, v1), fmaxf(v2, v3));
        if (__any_sync(0xFFFFFFFFu, vmax >= thr)) {
            if (0 >= d_lo && 0 <= d_hi)
                gtree_emit_warp(in && (v0 >= thr), c0_start + k, c1_base + 0, c2, c3, v0, d_nsurv, d_surv, max_surv);
            if (1 >= d_lo && 1 <= d_hi)
                gtree_emit_warp(in && (v1 >= thr), c0_start + k, c1_base + 1, c2, c3, v1, d_nsurv, d_surv, max_surv);
            if (2 >= d_lo && 2 <= d_hi)
                gtree_emit_warp(in && (v2 >= thr), c0_start + k, c1_base + 2, c2, c3, v2, d_nsurv, d_surv, max_surv);
            if (3 >= d_lo && 3 <= d_hi)
                gtree_emit_warp(in && (v3 >= thr), c0_start + k, c1_base + 3, c2, c3, v3, d_nsurv, d_surv, max_surv);
        }
        return;
    }

    for (int32_t d = d_lo; d <= d_hi; d++) {
        bool pass = false;
        float val = 0.0f;
        if (in) {
            int32_t msh = (int32_t)floor((double)d * mid_slope + 0.5);
            int32_t x = halo_L + msh + k;
            int32_t q = d >> 1;
            int32_t sh_r = (d + 1) >> 1;
            int32_t sh_l = (q + 1) >> 1; /* 0 for d=0,1; 1 for d=2,3 */
            float L = gtree_load_seg(sp_data, row_len, S0, k0_off, x) +
                      gtree_load_seg(sp_data, row_len, S1, k0_off, x - sh_l);
            float R = gtree_load_seg(sp_data, row_len, S2, k0_off, x - sh_r) +
                      gtree_load_seg(sp_data, row_len, S3, k0_off, x - sh_r - sh_l);
            val = L + R;
            pass = (val >= thr);
        }
        gtree_emit_warp(pass, c0_start + k, c1_base + d, c2, c3, val, d_nsurv, d_surv, max_surv);
    }
}

/* ---- kernel 3b: closed-form paired root scan (!use_col && n_sub == 1: zero H2D descriptors, 1/2 SL reads!) ------ */
__global__ void k_tree_root_scan_fast(const gtree_t *__restrict__ SL_base, const gtree_t *__restrict__ SR_base,
                                      int32_t stride, int32_t halo_L, int32_t d_lo, int32_t d_hi,
                                      int32_t c0_start, int32_t c1_base, int32_t c2, int32_t c3,
                                      int32_t scan_len, double mid_slope, float thr,
                                      int32_t *__restrict__ d_nsurv, vn_gtree_surv_t *__restrict__ d_surv,
                                      int32_t max_surv) {
    const int32_t q_lo = d_lo >> 1;
    const int32_t q_idx = (int32_t)blockIdx.y;
    const int32_t q = q_lo + q_idx;
    const int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    const int32_t d0 = 2 * q;
    const int32_t d1 = d0 + 1;
    const bool has0 = (d0 >= d_lo && d0 <= d_hi);
    const bool has1 = (d1 >= d_lo && d1 <= d_hi);
    const bool in = (k < scan_len);

    const gtree_t *pL = SL_base + (size_t)q_idx * (size_t)stride + halo_L;
    const gtree_t *pR = SR_base + (size_t)q_idx * (size_t)stride + halo_L;
    const int32_t msh0 = (int32_t)floor((double)d0 * mid_slope + 0.5);
    const int32_t msh1 = (int32_t)floor((double)d1 * mid_slope + 0.5);

    float a0 = 0.0f;
    if (has0) {
        bool pass0 = false;
        float val0 = 0.0f;
        if (in) {
            a0 = gtree_ldg(pL + msh0 + k);
            val0 = a0 + gtree_ldg(pR + msh0 - q + k);
            pass0 = (val0 >= thr);
        }
        gtree_emit_warp(pass0, c0_start + k, c1_base + d0, c2, c3, val0, d_nsurv, d_surv, max_surv);
    }
    if (has1) {
        bool pass1 = false;
        float val1 = 0.0f;
        if (in) {
            float a1 = (has0 && msh1 == msh0) ? a0 : gtree_ldg(pL + msh1 + k);
            val1 = a1 + gtree_ldg(pR + msh1 - (q + 1) + k);
            pass1 = (val1 >= thr);
        }
        gtree_emit_warp(pass1, c0_start + k, c1_base + d1, c2, c3, val1, d_nsurv, d_surv, max_surv);
    }
}

/* ---- kernel 3c: general descriptor root scan (use_col || CS-FDMT) ----------------------------------------------- */
__global__ void k_tree_root_scan(const gtree_t *__restrict__ SL_base, const gtree_t *__restrict__ SR_base,
                                 const vn_gtree_root_row_t *__restrict__ rows, int32_t n_rows, int32_t c3, float thr,
                                 int32_t *__restrict__ d_nsurv, vn_gtree_surv_t *__restrict__ d_surv,
                                 int32_t max_surv) {
    int32_t r = (int32_t)blockIdx.y;
    int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (r >= n_rows) return;
    const vn_gtree_root_row_t R = rows[r];
    bool pass = false;
    float val = 0.0f;
    if (k < R.scan_len) {
        val = gtree_ldg(SL_base + R.a_off + k) + gtree_ldg(SR_base + R.b_off + k);
        pass = (val >= thr);
    }
    gtree_emit_warp(pass, R.c0_start + k, R.c1, R.c2, c3, val, d_nsurv, d_surv, max_surv);
}

/* ---- kernel 3d: leaf-only scan (L_tree == 0) -------------------------------------------------------------------- */
__global__ void k_tree_leaf_scan(const gtree_t *__restrict__ buf, int64_t base_off, int32_t scan_len,
                                 int32_t c0_start, int32_t c1, int32_t c2, int32_t c3, float thr,
                                 int32_t *__restrict__ d_nsurv, vn_gtree_surv_t *__restrict__ d_surv,
                                 int32_t max_surv) {
    int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    bool pass = false;
    float val = 0.0f;
    if (k < scan_len) {
        val = gtree_ldg(buf + base_off + k);
        pass = (val >= thr);
    }
    gtree_emit_warp(pass, c0_start + k, c1, c2, c3, val, d_nsurv, d_surv, max_surv);
}

/* ---- kernel 3e: 1-pass (or 2D-split when gx < 120) direct scan for tiny strips (d_lo == 0, d_hi <= 1) ----------- */
__global__ void k_tree_tiny_d01_scan(const gtree_t *__restrict__ sp_data, int64_t row_len,
                                     const vn_gtree_seg_t *__restrict__ segs, int32_t k0_off,
                                     int32_t M_half, int32_t halo_L, int32_t d_hi,
                                     int32_t c0_start, int32_t c1_base, int32_t c2, int32_t c3,
                                     int32_t scan_len, float thr,
                                     int32_t *__restrict__ d_nsurv, vn_gtree_surv_t *__restrict__ d_surv,
                                     int32_t max_surv) {
    const int32_t tx = (int32_t)threadIdx.x;
    const int32_t lane = tx & 31;
    const int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + tx;
    const bool in = (k < scan_len);
    const int32_t x = halo_L + k;

    float l0 = 0.0f, l1 = 0.0f, l2 = 0.0f, l3 = 0.0f;
    for (int32_t s = 0; s < M_half; s += 4) {
        l0 += gtree_load_seg(sp_data, row_len, segs[s + 0], k0_off, x);
        l1 += gtree_load_seg(sp_data, row_len, segs[s + 1], k0_off, x);
        l2 += gtree_load_seg(sp_data, row_len, segs[s + 2], k0_off, x);
        l3 += gtree_load_seg(sp_data, row_len, segs[s + 3], k0_off, x);
    }
    float sumL = (l0 + l1) + (l2 + l3);

    float r0 = 0.0f, r1 = 0.0f, r2 = 0.0f, r3 = 0.0f;
    float rm0 = 0.0f, rm1 = 0.0f, rm2 = 0.0f, rm3 = 0.0f;
    const int need_m1 = (d_hi >= 1 && lane == 0) ? 1 : 0;
    for (int32_t s = 0; s < M_half; s += 4) {
        const vn_gtree_seg_t S0 = segs[M_half + s + 0];
        const vn_gtree_seg_t S1 = segs[M_half + s + 1];
        const vn_gtree_seg_t S2 = segs[M_half + s + 2];
        const vn_gtree_seg_t S3 = segs[M_half + s + 3];
        r0 += gtree_load_seg(sp_data, row_len, S0, k0_off, x);
        r1 += gtree_load_seg(sp_data, row_len, S1, k0_off, x);
        r2 += gtree_load_seg(sp_data, row_len, S2, k0_off, x);
        r3 += gtree_load_seg(sp_data, row_len, S3, k0_off, x);
        if (need_m1) {
            rm0 += gtree_load_seg(sp_data, row_len, S0, k0_off, x - 1);
            rm1 += gtree_load_seg(sp_data, row_len, S1, k0_off, x - 1);
            rm2 += gtree_load_seg(sp_data, row_len, S2, k0_off, x - 1);
            rm3 += gtree_load_seg(sp_data, row_len, S3, k0_off, x - 1);
        }
    }
    float sumR = (r0 + r1) + (r2 + r3);
    float sumR_prev = __shfl_up_sync(0xFFFFFFFFu, sumR, 1);
    if (need_m1) sumR_prev = (rm0 + rm1) + (rm2 + rm3);

    float v0 = in ? (sumL + sumR) : -FLT_MAX;
    float v1 = (in && d_hi >= 1) ? (sumL + sumR_prev) : -FLT_MAX;
    if (__any_sync(0xFFFFFFFFu, fmaxf(v0, v1) >= thr)) {
        gtree_emit_warp(in && (v0 >= thr), c0_start + k, c1_base + 0, c2, c3, v0, d_nsurv, d_surv, max_surv);
        if (d_hi >= 1) {
            gtree_emit_warp(in && (v1 >= thr), c0_start + k, c1_base + 1, c2, c3, v1, d_nsurv, d_surv, max_surv);
        }
    }
}

__global__ void k_tree_tiny_d01_partial(const gtree_t *__restrict__ sp_data, int64_t row_len,
                                        const vn_gtree_seg_t *__restrict__ segs, int32_t k0_off,
                                        int32_t M_half, int32_t P_y, int32_t halo_L, int32_t stride,
                                        int32_t scan_len, float *__restrict__ pbuf) {
    /* gridDim.y = 2 * P_y: [0..P_y-1] = left half at x, [P_y..2*P_y-1] = right half at x (including x = halo_L - 1!) */
    const int32_t pid = (int32_t)blockIdx.y;
    const int32_t is_R = (pid >= P_y) ? 1 : 0;
    const int32_t py = is_R ? (pid - P_y) : pid;
    const int32_t s_per = M_half / P_y;
    const int32_t s_beg = (is_R ? M_half : 0) + py * s_per;
    const int32_t k_off = is_R ? -1 : 0;
    const int32_t n_pts = scan_len + (is_R ? 1 : 0);
    const int32_t idx = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (idx >= n_pts) return;
    const int32_t x = halo_L + k_off + idx;

    float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
    for (int32_t s = 0; s < s_per; s += 4) {
        a0 += gtree_load_seg(sp_data, row_len, segs[s_beg + s + 0], k0_off, x);
        a1 += gtree_load_seg(sp_data, row_len, segs[s_beg + s + 1], k0_off, x);
        a2 += gtree_load_seg(sp_data, row_len, segs[s_beg + s + 2], k0_off, x);
        a3 += gtree_load_seg(sp_data, row_len, segs[s_beg + s + 3], k0_off, x);
    }
    pbuf[(size_t)pid * (size_t)stride + (size_t)x] = (a0 + a1) + (a2 + a3);
}

__global__ void k_tree_tiny_d01_reduce(const float *__restrict__ pbuf, int32_t P_y, int32_t halo_L,
                                       int32_t stride, int32_t d_hi,
                                       int32_t c0_start, int32_t c1_base, int32_t c2, int32_t c3,
                                       int32_t scan_len, float thr,
                                       int32_t *__restrict__ d_nsurv, vn_gtree_surv_t *__restrict__ d_surv,
                                       int32_t max_surv) {
    const int32_t tx = (int32_t)threadIdx.x;
    const int32_t lane = tx & 31;
    const int32_t k = (int32_t)blockIdx.x * (int32_t)blockDim.x + tx;
    const bool in = (k < scan_len);
    const int32_t x = halo_L + k;
    float sumL = 0.0f, sumR = 0.0f, sumR_m1 = 0.0f;
    if (in) {
        for (int32_t p = 0; p < P_y; p++) sumL += __ldg(pbuf + (size_t)p * (size_t)stride + (size_t)x);
        for (int32_t p = 0; p < P_y; p++) sumR += __ldg(pbuf + (size_t)(P_y + p) * (size_t)stride + (size_t)x);
        if (d_hi >= 1 && lane == 0) {
            for (int32_t p = 0; p < P_y; p++) sumR_m1 += __ldg(pbuf + (size_t)(P_y + p) * (size_t)stride + (size_t)(x - 1));
        }
    }
    float sumR_prev = __shfl_up_sync(0xFFFFFFFFu, sumR, 1);
    if (d_hi >= 1 && lane == 0) sumR_prev = sumR_m1;

    float v0 = in ? (sumL + sumR) : -FLT_MAX;
    float v1 = (in && d_hi >= 1) ? (sumL + sumR_prev) : -FLT_MAX;
    if (__any_sync(0xFFFFFFFFu, fmaxf(v0, v1) >= thr)) {
        gtree_emit_warp(in && (v0 >= thr), c0_start + k, c1_base + 0, c2, c3, v0, d_nsurv, d_surv, max_surv);
        if (d_hi >= 1) {
            gtree_emit_warp(in && (v1 >= thr), c0_start + k, c1_base + 1, c2, c3, v1, d_nsurv, d_surv, max_surv);
        }
    }
}

/* ---- kernel 4: pack survivor (c0, c1, c2, c3) into exact lexicographical uint32/uint64 key for CUB radix sort --- */

static gtree_t *gpu_run_brady_subtree_ex(const gtree_t *d_sp, int64_t row_len, const vn_gtree_seg_t *d_segs,
                                       int32_t k0_off, int32_t L_sub, int32_t stop_level, int32_t G_inc,
                                       int32_t d_lo, int32_t d_hi, int32_t stride, int32_t out_j0, int32_t out_len,
                                       gtree_t *d_bufA, gtree_t *d_bufB, gtree_t *final_dst,
                                       cudaStream_t stream, uint64_t *nodes_out) {
    const int32_t M_sub = 1 << L_sub;
    const unsigned blk = 256;
    if (L_sub == 0) {
        gtree_t *dst0 = final_dst ? final_dst : d_bufA;
        dim3 g((unsigned)((out_len + blk - 1) / blk), 1);
        k_tree_collapse_leaf<<<g, blk, 0, stream>>>(d_sp, row_len, d_segs, k0_off, 1, G_inc,
                                                    stride, out_j0, out_len, dst0);
        if (nodes_out && G_inc > 1) *nodes_out += (uint64_t)(G_inc - 1) * (uint64_t)out_len;
        return dst0;
    }

    int32_t dl[16], dh[16], j_lo[16], j_hi[16];
    dl[L_sub] = d_lo;
    dh[L_sub] = d_hi;
    j_lo[L_sub] = out_j0;
    j_hi[L_sub] = out_j0 + out_len;
    for (int32_t l = L_sub - 1; l >= 0; l--) {
        dl[l] = dl[l + 1] >> 1;
        dh[l] = dh[l + 1] >> 1;
        int32_t max_sh = (dh[l + 1] + 1) >> 1;
        j_lo[l] = j_lo[l + 1] - max_sh;
        if (j_lo[l] < 0) j_lo[l] = 0;
        j_hi[l] = j_hi[l + 1];
    }

    /* Count radix-2 node budget identically to CPU */
    uint64_t nodes = 0;
    if (G_inc > 1) nodes += (uint64_t)M_sub * (uint64_t)(G_inc - 1) * (uint64_t)(j_hi[0] - j_lo[0]);
    for (int32_t l = 1; l <= L_sub; l++) {
        nodes += (uint64_t)(M_sub >> l) * (uint64_t)(dh[l] - dl[l] + 1) * (uint64_t)(j_hi[l] - j_lo[l]);
    }

    if (stop_level == 0) {
        gtree_t *dst0 = final_dst ? final_dst : d_bufA;
        int32_t x0 = j_lo[0], len = j_hi[0] - x0;
        dim3 g0((unsigned)((len + blk - 1) / blk), (unsigned)M_sub);
        k_tree_collapse_leaf<<<g0, blk, 0, stream>>>(d_sp, row_len, d_segs, k0_off, M_sub, G_inc,
                                                     stride, x0, len, dst0);
        if (nodes_out) *nodes_out += nodes;
        return dst0;
    }

    gtree_t *cur = NULL;
    gtree_t *nxt = d_bufA;
    int32_t l_cur = 0;

    if (G_inc == 1) {
        int32_t step0;
        if (stop_level >= 4 && ((stop_level - 4) % 3 == 0)) step0 = 4;
        else if (stop_level >= 3 && stop_level != 4) step0 = 3;
        else if (stop_level >= 2) step0 = 2;
        else step0 = 1;
        int32_t nblk = M_sub >> step0;
        int32_t d0 = dl[step0], d1 = dh[step0];
        int32_t x0 = j_lo[step0], len = j_hi[step0] - x0;
        gtree_t *dst0 = (stop_level == step0 && final_dst) ? final_dst : d_bufA;
        dim3 g((unsigned)((len + blk - 1) / blk), (unsigned)nblk);
        if (step0 == 4) {
            k_tree_lvl1234_direct<<<g, blk, 0, stream>>>(d_sp, row_len, d_segs, k0_off, nblk, d0, d1,
                                                         stride, x0, len, dst0);
        } else if (step0 == 3) {
            k_tree_lvl123_direct<<<g, blk, 0, stream>>>(d_sp, row_len, d_segs, k0_off, nblk, d0, d1,
                                                        stride, x0, len, dst0);
        } else if (step0 == 2) {
            k_tree_lvl12_direct<<<g, blk, 0, stream>>>(d_sp, row_len, d_segs, k0_off, nblk, d0, d1,
                                                       stride, x0, len, dst0);
        } else {
            k_tree_lvl1_direct<<<g, blk, 0, stream>>>(d_sp, row_len, d_segs, k0_off, nblk, d0, d1,
                                                      stride, x0, len, dst0);
        }
        cur = dst0;
        nxt = d_bufB;
        l_cur = step0;
    } else {
        int32_t x0 = j_lo[0], len = j_hi[0] - x0;
        dim3 g0((unsigned)((len + blk - 1) / blk), (unsigned)M_sub);
        k_tree_collapse_leaf<<<g0, blk, 0, stream>>>(d_sp, row_len, d_segs, k0_off, M_sub, G_inc,
                                                     stride, x0, len, d_bufB);
        cur = d_bufB;
        nxt = d_bufA;
        l_cur = 0;
    }

    /* Step by radix-8 (rem >= 3 && rem != 4), else radix-4 (rem >= 2), else radix-2 */
    while (l_cur < stop_level) {
        int32_t rem = stop_level - l_cur;
        int32_t step = (rem >= 3 && rem != 4) ? 3 : ((rem >= 2) ? 2 : 1);
        int32_t l_to = l_cur + step;
        int32_t nblk = M_sub >> l_to;
        int32_t d0_prev = dl[l_cur], nd_prev = dh[l_cur] - d0_prev + 1;
        int32_t d0 = dl[l_to], d1 = dh[l_to], nd = d1 - d0 + 1;
        int32_t x0 = j_lo[l_to], len = j_hi[l_to] - x0;
        gtree_t *dst_l = (l_to == stop_level && final_dst) ? final_dst : nxt;
        if (step == 3) {
            int32_t nq = (d1 >> 3) - (d0 >> 3) + 1;
            dim3 gl((unsigned)((len + blk - 1) / blk), (unsigned)(nblk * nq));
            k_tree_butterfly3<<<gl, blk, 0, stream>>>(cur, nblk, d0_prev, nd_prev, d0, d1,
                                                      stride, x0, len, dst_l);
        } else if (step == 2) {
            int32_t nq = (d1 >> 2) - (d0 >> 2) + 1;
            dim3 gl((unsigned)((len + blk - 1) / blk), (unsigned)(nblk * nq));
            k_tree_butterfly2<<<gl, blk, 0, stream>>>(cur, nblk, d0_prev, nd_prev, d0, d1,
                                                      stride, x0, len, dst_l);
        } else {
            int32_t n_pairs = (d0 & 1) ? (1 + ((d1 - d0 + 1) >> 1)) : ((nd + 1) >> 1);
            dim3 gl((unsigned)((len + blk - 1) / blk), (unsigned)(nblk * n_pairs));
            k_tree_butterfly<<<gl, blk, 0, stream>>>(cur, nblk, d0_prev, nd_prev, d0, d1,
                                                     stride, x0, len, dst_l);
        }
        cur = dst_l;
        nxt = (nxt == d_bufA) ? d_bufB : d_bufA;
        l_cur = l_to;
    }

    if (nodes_out) *nodes_out += nodes;
    return cur;
}

static gtree_t *gpu_run_brady_subtree(const gtree_t *d_sp, int64_t row_len, const vn_gtree_seg_t *d_segs,
                                    int32_t k0_off, int32_t L_sub, int32_t G_inc, int32_t d_lo, int32_t d_hi,
                                    int32_t stride, int32_t out_j0, int32_t out_len,
                                    gtree_t *d_bufA, gtree_t *d_bufB, gtree_t *final_dst,
                                    cudaStream_t stream, uint64_t *nodes_out) {
    return gpu_run_brady_subtree_ex(d_sp, row_len, d_segs, k0_off, L_sub, L_sub, G_inc,
                                    d_lo, d_hi, stride, out_j0, out_len, d_bufA, d_bufB, final_dst,
                                    stream, nodes_out);
}


static vn_status run(const vn_combine_spec *spec, const vn_segspectra *sp,
                                            const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                                            const vn_select_spec *sel, vn_arena *arena, vn_survivors *out,
                                            vn_counters *cnt) {
    vn_status vs = vn_comb_validate_spectra(sp, VN_EMIT_POWER, spec->N);
    if (vs != VN_OK) return vs;
    if (bank->kind == VN_BANK_A3STAR || bank->kind == VN_BANK_A2STAR) return VN_EINVAL;

    const int32_t N = spec->N;
    const int32_t G_inc = (spec->tree_G_inc > 0) ? spec->tree_G_inc : 1;
    int32_t L_tree = spec->tree_L;
    if (L_tree < 0 || L_tree > 15) return VN_EINVAL;
    if (L_tree == 0) {
        int32_t leaves = (N + G_inc - 1) / G_inc;
        while ((1 << L_tree) < leaves && L_tree < 15) L_tree++;
    }
    const int32_t M_tree = 1 << L_tree;
    const int32_t M_seg = M_tree * G_inc;
    if (M_seg < N) return VN_EINVAL;

    int32_t M_s = 0;
    if (spec->variant == VN_VAR_FDMT || spec->variant == VN_VAR_MC_FDMT) {
        M_s = 0;
    } else if (spec->variant == VN_VAR_CS_FDMT) {
        M_s = spec->tree_Ms;
        if (M_s < 0 || M_s > 3) return VN_EINVAL;
        if (M_s > 0 && L_tree < 2) return VN_EINVAL;
    } else {
        M_s = (L_tree >= 2 && spec->tree_Ms > 0 && spec->tree_Ms <= 3) ? spec->tree_Ms : 0;
    }

    vn_bank_bounds bb;
    if (!vn_bank_bounds_init(bank, &bb)) {
        return vn_comb_finalize_survivors(out, arena, NULL, 0, bank->shift_id);
    }

    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    const int32_t s_start = (sp->n_seg - N) / 2;
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t seg_stride = (size_t)sp->n_col * (size_t)sp->stride;
    const size_t sp_bytes = (size_t)sp->n_seg * seg_stride * sizeof(gtree_t);
    const double df = 1.0 / ((double)sp->P * sp->T_seg);
    const double inv_df = 1.0 / df;
    const float thr_raw = vn_comb_thresh(sel);
    float fp16_centre = 0.0f;
    void *d_sp = NULL;
    if (GTREE_FP16) {
        size_t sp_elems = (size_t)sp->n_seg * seg_stride;
        if ((st = vn_gpu_res_get_ro_fp16(sp->data, sp_elems, VN_GPU_FP16_CENTRE, &d_sp, &fp16_centre)) != VN_OK)
            return st;
    } else {
        if ((st = vn_gpu_res_get_ro(sp->data, sp_bytes, &d_sp)) != VN_OK) return st;
    }
    int32_t n_act_tree = 0;
    for (int32_t s_loc = 0; s_loc < N; s_loc++) {
        if (!sp->seg_active || sp->seg_active[s_start + s_loc]) n_act_tree++;
    }
    const float fp16_bias = GTREE_FP16 ? ((float)n_act_tree * fp16_centre) : 0.0f;
    const float thr = thr_raw - fp16_bias;

    vn_col_lookup col_lk;
    vn_col_lookup_init(&col_lk, sp);

    /* Mirror CPU incoh_tree.c: reverse leaf order when bank->gen[1][1] > 0 so positive fd steps match Brady's sign. */
    const int rev_seg = (bank->gen[1][1] > 0.0) ? 1 : 0;
    double t_leaf0 = 0.0;
    {
        int32_t c_cnt = 0;
        for (int32_t g = 0; g < G_inc && g < N; g++) { t_leaf0 += sp->t_mid[s_start + g]; c_cnt++; }
        if (c_cnt > 0) t_leaf0 /= (double)c_cnt;
    }
    double t_anchor = t_leaf0;
    if (rev_seg && M_tree > 1) {
        if (N == M_seg) {
            double t_last = 0.0;
            int32_t c_cnt = 0;
            for (int32_t g = 0; g < G_inc; g++) { t_last += sp->t_mid[s_start + (M_tree - 1) * G_inc + g]; c_cnt++; }
            if (c_cnt > 0) t_anchor = t_last / (double)c_cnt;
        } else {
            double dt_seg = (N >= 2) ? (sp->t_mid[s_start + N - 1] - sp->t_mid[s_start]) / (double)(N - 1) : sp->T_seg;
            t_anchor = t_leaf0 + (double)(M_tree - 1) * (double)G_inc * dt_seg;
        }
    }
    double mid_slope = (bank->gen[0][1] + bank->gen[1][1] * t_anchor) * inv_df;

    /* Partition c1 into strips */
    int64_t n1 = bb.n[1];
    int64_t max_strips = (M_tree > 1) ? (n1 / (M_tree - 1) + 3) : n1;
    gtree_strip_t *strips = (gtree_strip_t *)malloc((size_t)max_strips * sizeof *strips);
    if (!strips) return VN_ENOMEM;
    int64_t n_strips = 0;
    if (M_tree == 1) {
        for (int32_t c1 = bb.lo[1]; c1 < bb.hi[1]; c1++) {
            strips[n_strips].q_strip = 0;
            strips[n_strips].d_lo = 0;
            strips[n_strips].d_hi = 0;
            strips[n_strips].c1_base = c1;
            n_strips++;
        }
    } else {
        int32_t mod_t = M_tree - 1;
        int32_t c1 = bb.lo[1];
        while (c1 < bb.hi[1]) {
            int32_t q_s, d_lo;
            vn_floor_divmod(c1, mod_t, &q_s, &d_lo);
            int32_t c1_base = q_s * mod_t;
            int32_t c1_end = c1_base + mod_t;
            if (c1_end > bb.hi[1]) c1_end = bb.hi[1];
            int32_t d_hi = (c1_end - 1) - c1_base;
            if (c1_end == bb.hi[1] - 1 && (c1_end - c1_base) == mod_t) {
                d_hi = mod_t;
                c1_end = bb.hi[1];
            }
            strips[n_strips].q_strip = q_s;
            strips[n_strips].d_lo = d_lo;
            strips[n_strips].d_hi = d_hi;
            strips[n_strips].c1_base = c1_base;
            n_strips++;
            c1 = c1_end;
        }
    }

    /* Partition c2 into coarse fdd layers */
    int32_t R_cs = 2 * M_s + 1;
    int64_t n2 = bb.n[2];
    int64_t max_layers = (n2 + R_cs - 1) / R_cs;
    if (max_layers < 1) max_layers = 1;
    gtree_layer_t *layers = (gtree_layer_t *)malloc((size_t)max_layers * sizeof *layers);
    if (!layers) { free(strips); return VN_ENOMEM; }
    const double fdd_sh_scale = (bank->gen[2][2] != 0.0) ? (2.0 / 3.0 + bank->gen[0][2] * inv_df) : 0.0;
    vn_tree_fexec fexec;                                   /* executed-centre context of the CPU tree (incoh_tree.c) */
    if (vn_incoh_tree_fexec_init(spec, sp, bank, &fexec) != VN_OK) memset(&fexec, 0, sizeof fexec);
    int64_t n_layers = 0;
    int32_t max_mint = 0;
    int32_t max_fdd_sh = 0;
    for (int32_t c2 = bb.lo[2]; c2 < bb.hi[2]; ) {
        int32_t rem = bb.hi[2] - c2;
        int32_t nsub = (rem < R_cs) ? rem : R_cs;
        int32_t mid = c2 + nsub / 2;
        layers[n_layers].c2_start = c2;
        layers[n_layers].c2_mid = mid;
        layers[n_layers].n_sub = nsub;
        for (int32_t im = 0; im < nsub; im++) {
            int32_t m = (c2 + im) - mid;
            layers[n_layers].m_ints[im] = m;
            if (abs(m) > max_mint) max_mint = abs(m);
            int32_t fsh = (int32_t)floor((double)m * fdd_sh_scale + 0.5);
            if (abs(fsh) > max_fdd_sh) max_fdd_sh = abs(fsh);
        }
        n_layers++;
        c2 += nsub;
    }

    int32_t max_mid_shift = 0;
    for (int64_t si = 0; si < n_strips; si++) {
        int32_t s_lo = (int32_t)floor((double)strips[si].d_lo * mid_slope + 0.5);
        int32_t s_hi = (int32_t)floor((double)strips[si].d_hi * mid_slope + 0.5);
        if (abs(s_lo) > max_mid_shift) max_mid_shift = abs(s_lo);
        if (abs(s_hi) > max_mid_shift) max_mid_shift = abs(s_hi);
    }

    const int32_t Nf = (int32_t)bb.n[0];
    const int32_t L_half = (L_tree >= 1) ? (L_tree - 1) : 0;
    const int32_t M_half = (L_tree >= 1) ? (M_tree >> 1) : 1;
    const int32_t M_hseg = G_inc * M_half;
    const int use_col = (box != NULL && tile != NULL);

    /* Compute halos and L2-cache-resident GPU frequency tile F_blk:
     * When L_tree in [5..8] && G_inc==1 && max_mint==0 && !use_col && mid_slope==0, our radix-16/8 1-pass half +
     * fused root scan uses ONLY d_SL + d_bufB (2 slabs, zero d_bufA!), so 8 MiB/slab = 16 MiB fits in 32 MiB L2! */
    int32_t max_m_pad = max_mint + max_fdd_sh;
    int32_t max_rsh = M_half + max_m_pad;
    int32_t halo_L = (int32_t)VN_ROUND_UP(M_half + max_rsh + max_mid_shift + 16, 16);
    int32_t halo_R = (int32_t)VN_ROUND_UP(max_m_pad + max_mid_shift + 16, 16);

    const int two_slab_l2 = (!use_col && max_mint == 0 && G_inc == 1 && mid_slope == 0.0 && L_tree >= 5 && L_tree <= 8);
    /* With chunk-outer strip-inner (n_strips >= 2), total L2 footprint = d_sp(2*B) + d_SL(B) + d_bufB(B) = 4*B!
     * Keep 4*B <= 16 MiB on tight cards (4 MiB/slab), or up to 16 MiB/slab on high-VRAM / 40 MB L2 GPUs! */
    const int high_vram_tree = (vn_gpu_vram_budget() >= (12ULL << 30)) ? 1 : 0;
    int64_t slab_budget = high_vram_tree
        ? ((L_tree <= 9) ? (16LL << 20) : (32LL << 20))
        : ((two_slab_l2 && n_strips == 1) ? (8LL << 20) : (4LL << 20));
    int64_t target_stride = slab_budget / ((int64_t)M_half * (int64_t)sizeof(gtree_t));
    int64_t F_blk = target_stride - halo_L - halo_R;
    /* For L>=10 (M_half>=512), buf already exceeds L2 so widen F_blk to >= 3*halo_L to slash halo waste! */
    int64_t min_blk = (L_tree >= 10) ? (3LL * (int64_t)halo_L) : ((halo_L > 2048) ? (int64_t)halo_L : 2048LL);
    if (F_blk < min_blk) F_blk = min_blk;
    if (F_blk > 262144) F_blk = 262144;
    if (F_blk > Nf) F_blk = Nf;
    F_blk = (F_blk + 255) & ~255LL;
    if (F_blk > Nf) F_blk = Nf;
    const int32_t stride = (int32_t)VN_ROUND_UP(halo_L + (int32_t)F_blk + halo_R, 16);

    /* Dynamic qH range for CS-FDMT */
    int32_t qh_lo = 0, qh_hi = 0;
    if (max_mint > 0 && M_half >= 2) {
        int32_t mod_h = M_half - 1, q_tmp, r_tmp;
        vn_floor_divmod(-2 * max_mint, mod_h, &q_tmp, &r_tmp);
        qh_lo = q_tmp;
        vn_floor_divmod((M_half - 1) + 2 * max_mint, mod_h, &q_tmp, &r_tmp);
        qh_hi = q_tmp;
    }
    int32_t n_qh = qh_hi - qh_lo + 1;
    if (n_qh > 32) { free(strips); free(layers); return VN_EINVAL; }

    size_t half_bytes = (size_t)M_half * (size_t)stride * sizeof(gtree_t);
    size_t qh_off[32];
    size_t sl_total_floats = 0;
    for (int32_t qi = 0; qi < n_qh; qi++) {
        int32_t qH = qh_lo + qi;
        size_t nrows = (size_t)M_half;
        if (qH != 0) {
            size_t bnd = (size_t)(2 * max_mint + 2);
            if (bnd < nrows) nrows = bnd;
        }
        qh_off[qi] = sl_total_floats;
        sl_total_floats += nrows * (size_t)stride;
    }
    size_t sl_bytes = sl_total_floats * sizeof(gtree_t);
    size_t sr_bytes = (max_mint > 0) ? sl_bytes : 256;

    int32_t max_root_rows = M_tree * R_cs;
    int32_t max_surv = 524288;

    size_t segs_all_bytes = (size_t)M_seg * (size_t)n_qh * sizeof(vn_gtree_seg_t);
    size_t rrows_bytes = (size_t)max_root_rows * sizeof(vn_gtree_root_row_t);
    int32_t seg_ring_n = (segs_all_bytes <= 65536u) ? 32 : 8;
    int32_t rr_ring_n = (rrows_bytes <= 65536u) ? 16 : 4;

    void *d_bufA = NULL, *d_bufB = NULL, *d_SL = NULL, *d_SR = NULL;
    void *d_segs = NULL, *d_rrows = NULL, *d_nsurv = NULL, *d_surv = NULL;
    if ((st = vn_gpu_scratch_get(0, half_bytes, &d_bufA)) != VN_OK ||
        (st = vn_gpu_scratch_get(1, half_bytes, &d_bufB)) != VN_OK ||
        (st = vn_gpu_scratch_get(2, sl_bytes, &d_SL)) != VN_OK ||
        (st = vn_gpu_scratch_get(3, sr_bytes, &d_SR)) != VN_OK ||
        (st = vn_gpu_scratch_get(4, (size_t)seg_ring_n * segs_all_bytes, &d_segs)) != VN_OK ||
        (st = vn_gpu_scratch_get(5, (size_t)rr_ring_n * rrows_bytes, &d_rrows)) != VN_OK ||
        (st = vn_gpu_scratch_get(6, sizeof(int32_t), &d_nsurv)) != VN_OK) {
        free(strips); free(layers); return st;
    }
    /* The level buffers come from the shared scratch pool and are only written in the columns [j_lo, j_hi) and rows
     * [d_lo, d_hi] each level needs. The warp-wide fast loads (lanes >= len), the radix-4/8 butterflies (all 4 or 8
     * outputs of a group computed, only those in [d_lo, d_hi] stored) and the root scans also read halo columns that
     * no level wrote; those values never reach a stored node or an emitted survivor (masked: survivors are
     * bit-identical when the buffers are filled with NaN or 6e4/1e36 before every subtree). Clear the buffers once
     * per call so no load reads memory that was never written (compute-sanitizer initcheck clean) and masked lanes
     * see zeros rather than data of earlier work. */
    cudaMemsetAsync(d_bufA, 0, half_bytes, stream);
    cudaMemsetAsync(d_bufB, 0, half_bytes, stream);
    cudaMemsetAsync(d_SL, 0, sl_bytes, stream);
    cudaMemsetAsync(d_SR, 0, sr_bytes, stream);

    /* Ring-buffered pinned host staging for h_segs + h_rrows: race-free and zero per-chunk pipeline stalls */
    size_t segs_ring_bytes = (size_t)seg_ring_n * segs_all_bytes;
    size_t rr_ring_bytes = (size_t)rr_ring_n * rrows_bytes;
    size_t stage_need = ((segs_ring_bytes + 63u) & ~63u) + rr_ring_bytes;
    uint8_t *stage_ptr = (uint8_t *)vn_gpu_staging_get(stage_need);
    vn_gtree_seg_t *h_segs_ring = NULL;
    vn_gtree_root_row_t *h_rrows_ring = NULL;
    int own_host = 0;
    if (stage_ptr) {
        h_segs_ring = (vn_gtree_seg_t *)stage_ptr;
        h_rrows_ring = (vn_gtree_root_row_t *)(stage_ptr + ((segs_ring_bytes + 63u) & ~63u));
    } else {
        own_host = 1;
        h_segs_ring = (vn_gtree_seg_t *)malloc(segs_ring_bytes);
        h_rrows_ring = (vn_gtree_root_row_t *)malloc(rr_ring_bytes);
    }
    int64_t *seg_row_base = (int64_t *)malloc((size_t)M_seg * sizeof(int64_t));
    int64_t *seg_offs = (int64_t *)malloc((size_t)M_seg * sizeof(int64_t));
    if (!h_segs_ring || !h_rrows_ring || !seg_row_base || !seg_offs) {
        if (own_host) { free(h_segs_ring); free(h_rrows_ring); }
        free(seg_row_base); free(seg_offs); free(strips); free(layers);
        return VN_ENOMEM;
    }

    vn_surv_vec sv;
    memset(&sv, 0, sizeof sv);
    uint64_t total_nodes = 0, total_tpls = 0;
    int32_t h_nsurv = 0;

    for (int attempt = 0; attempt < 2 && st == VN_OK; attempt++) {
        if ((st = vn_gpu_scratch_get(7, (size_t)max_surv * sizeof(vn_gtree_surv_t), &d_surv)) != VN_OK) break;
        cudaMemsetAsync(d_nsurv, 0, sizeof(int32_t), stream);
        total_nodes = 0;
        total_tpls = 0;
        int64_t seg_ring_idx = 0;
        int64_t rr_ring_idx = 0;

        for (int32_t c3 = bb.lo[3]; c3 < bb.hi[3] && st == VN_OK; c3++) {
            for (int64_t li = 0; li < n_layers && st == VN_OK; li++) {
                const gtree_layer_t *lay = &layers[li];

                /* Fast chunk-outer, strip-inner path for multi-strip FDMT/MC-FDMT (100% L2 reuse of raw d_sp across strips!) */
                if (!use_col && lay->n_sub == 1 && lay->m_ints[0] == 0 && L_tree >= 3 && n_strips >= 2) {
                    for (int64_t si_base = 0; si_base < n_strips && st == VN_OK; si_base += seg_ring_n) {
                        int64_t si_end = si_base + seg_ring_n;
                        if (si_end > n_strips) si_end = n_strips;
                        int32_t batch_s = (int32_t)(si_end - si_base);
                        if (seg_ring_idx > 0) cudaStreamSynchronize(stream);
                        seg_ring_idx += batch_s;

                        /* Pack and upload d_segs for all strips in this batch in ONE async H2D */
                        for (int32_t bi = 0; bi < batch_s; bi++) {
                            const gtree_strip_t *stp = &strips[si_base + bi];
                            const int32_t d_lo = stp->d_lo, d_hi = stp->d_hi;
                            const int32_t c1_base = stp->c1_base;
                            const int32_t c1_mid = c1_base + (d_lo + d_hi) / 2;
                            double lam_base[VN_NPHYS], lam_mid[VN_NPHYS];
                            vn_bank_eval_lam(bank, bb.lo[0], c1_base, lay->c2_mid, lam_base);
                            vn_bank_eval_lam(bank, bb.lo[0], c1_mid, lay->c2_mid, lam_mid);
                            double f0_b = lam_base[0], fd_b = lam_base[1], fdd_c = lam_base[2];
                            double fd_col_ref = lam_mid[1];
                            vn_gtree_seg_t *h_segs = h_segs_ring + (size_t)bi * (size_t)M_seg * (size_t)n_qh;
                            for (int32_t s_loc = 0; s_loc < M_seg; s_loc++) {
                                int32_t dst = rev_seg ? (((M_tree - 1) - (s_loc / G_inc)) * G_inc + (s_loc % G_inc)) : s_loc;
                                if (s_loc >= N) { h_segs[dst].row_base = -1; h_segs[dst].base_off = 0; continue; }
                                int32_t s = s_start + s_loc;
                                if (sp->seg_active && !sp->seg_active[s]) { h_segs[dst].row_base = -1; h_segs[dst].base_off = 0; continue; }
                                double t = sp->t_mid[s];
                                int32_t ci = vn_col_lookup_find(&col_lk, fd_col_ref + fdd_c * t, fdd_c);
                                double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                                int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                                double nu = f0_b + fd_b * t + 0.5 * fdd_c * t * t;
                                int64_t off = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                                h_segs[dst].row_base = (int64_t)((size_t)s * seg_stride + (size_t)ci * (size_t)sp->stride);
                                h_segs[dst].base_off = off;
                            }
                        }
                        cudaMemcpyAsync(d_segs, h_segs_ring, (size_t)batch_s * (size_t)M_seg * (size_t)n_qh * sizeof(vn_gtree_seg_t),
                                        cudaMemcpyHostToDevice, stream);

                        /* Outer loop over frequency chunks so all strips in the batch reuse the L2-hot d_sp slice! */
                        for (int32_t k0 = 0; k0 < Nf && st == VN_OK; k0 += (int32_t)F_blk) {
                            int32_t len = (Nf - k0 < (int32_t)F_blk) ? (Nf - k0) : (int32_t)F_blk;
                            int32_t k0_off = k0 - halo_L;

                            for (int32_t bi = 0; bi < batch_s && st == VN_OK; bi++) {
                                const gtree_strip_t *stp = &strips[si_base + bi];
                                const int32_t d_lo = stp->d_lo, d_hi = stp->d_hi;
                                const int32_t c1_base = stp->c1_base;
                                const vn_gtree_seg_t *d_segs_cur = (const vn_gtree_seg_t *)d_segs + (size_t)bi * (size_t)M_seg * (size_t)n_qh;

                                if (G_inc == 1 && mid_slope == 0.0 && d_lo == 0 && d_hi <= 1 && M_half >= 4) {
                                    const int sm_tree = vn_gpu_sm_count();
                                    const int32_t target_tree_blks = (sm_tree > 0 ? sm_tree : 30) * 8;
                                    unsigned gx = (unsigned)((len + 255) / 256);
                                    if ((int32_t)gx < (target_tree_blks / 2) && M_half >= 16) {
                                        int32_t P_y = 1;
                                        while ((int32_t)gx * 2 * P_y < target_tree_blks && 4 * (P_y * 2) <= M_half && 2 * (P_y * 2) <= M_half) {
                                            P_y <<= 1;
                                        }
                                        dim3 gp((unsigned)((len + 256) / 256), (unsigned)(2 * P_y));
                                        k_tree_tiny_d01_partial<<<gp, 256, 0, stream>>>(
                                            (const gtree_t *)d_sp, row_len, d_segs_cur, k0_off, M_half, P_y,
                                            halo_L, stride, len, (float *) d_bufA);
                                        k_tree_tiny_d01_reduce<<<gx, 256, 0, stream>>>(
                                            (const float *) d_bufA, P_y, halo_L, stride, d_hi,
                                            bb.lo[0] + k0, c1_base, lay->c2_mid, c3, len, thr,
                                            (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                                    } else {
                                        k_tree_tiny_d01_scan<<<gx, 256, 0, stream>>>(
                                            (const gtree_t *)d_sp, row_len, d_segs_cur, k0_off, M_half, halo_L, d_hi,
                                            bb.lo[0] + k0, c1_base, lay->c2_mid, c3, len, thr,
                                            (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                                    }
                                    uint64_t add_n = (uint64_t)(d_hi - d_lo + 1) * (uint64_t)len;
                                    total_nodes += add_n;
                                    total_tpls += add_n;
                                    continue;
                                }

                                int32_t sh_min = (int32_t)floor((double)d_lo * mid_slope + 0.5);
                                int32_t sh_max = (int32_t)floor((double)d_hi * mid_slope + 0.5);
                                if (sh_min > sh_max) { int32_t tmp = sh_min; sh_min = sh_max; sh_max = tmp; }
                                int32_t sh_span = sh_max - sh_min;
                                int32_t tile_l0 = halo_L + sh_min;
                                int32_t tile_len = len + sh_span;
                                const int32_t q_lo = d_lo >> 1, q_hi = d_hi >> 1;
                                const int32_t max_rsh_s = (d_hi + 1) >> 1;

                                if (L_half >= 3 && mid_slope == 0.0 && (L_tree == 8 || L_tree >= 11)) {
                                    int32_t stop_l = L_half - 3;
                                    gtree_t *resL = gpu_run_brady_subtree_ex(
                                        (const gtree_t *)d_sp, row_len, d_segs_cur,
                                        k0_off, L_half, stop_l, G_inc, q_lo, q_hi, stride, tile_l0, tile_len,
                                        (gtree_t *)d_bufA, (gtree_t *)d_bufB, (gtree_t *)d_SL, stream, &total_nodes);
                                    gtree_t *resR = gpu_run_brady_subtree_ex(
                                        (const gtree_t *)d_sp, row_len, d_segs_cur + M_hseg,
                                        k0_off, L_half, stop_l, G_inc, q_lo, q_hi, stride,
                                        tile_l0 - max_rsh_s, tile_len + max_rsh_s,
                                        (gtree_t *)d_bufA, (gtree_t *)d_bufB, NULL, stream, &total_nodes);
                                    int32_t q4_lo = d_lo >> 4, q4_hi = d_hi >> 4;
                                    int32_t nd_p = q4_hi - q4_lo + 1;
                                    dim3 gr((unsigned)((len + 255) / 256), (unsigned)nd_p);
                                    k_tree_r4_root_scan_fast<<<gr, 256, 0, stream>>>(
                                        resL, resR, nd_p, stride, halo_L, d_lo, d_hi, bb.lo[0] + k0,
                                        c1_base, lay->c2_mid, c3, len, thr,
                                        (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                                } else if (L_half >= 2 && mid_slope == 0.0 && L_tree >= 5) {
                                    int32_t stop_l = L_half - 2;
                                    gtree_t *resL = gpu_run_brady_subtree_ex(
                                        (const gtree_t *)d_sp, row_len, d_segs_cur,
                                        k0_off, L_half, stop_l, G_inc, q_lo, q_hi, stride, tile_l0, tile_len,
                                        (gtree_t *)d_bufA, (gtree_t *)d_bufB, (gtree_t *)d_SL, stream, &total_nodes);
                                    gtree_t *resR = gpu_run_brady_subtree_ex(
                                        (const gtree_t *)d_sp, row_len, d_segs_cur + M_hseg,
                                        k0_off, L_half, stop_l, G_inc, q_lo, q_hi, stride,
                                        tile_l0 - max_rsh_s, tile_len + max_rsh_s,
                                        (gtree_t *)d_bufA, (gtree_t *)d_bufB, NULL, stream, &total_nodes);
                                    int32_t q3_lo = d_lo >> 3, q3_hi = d_hi >> 3;
                                    int32_t nd_p = q3_hi - q3_lo + 1;
                                    dim3 gr((unsigned)((len + 255) / 256), (unsigned)nd_p);
                                    k_tree_r3_root_scan_fast<<<gr, 256, 0, stream>>>(
                                        resL, resR, nd_p, stride, halo_L, d_lo, d_hi, bb.lo[0] + k0,
                                        c1_base, lay->c2_mid, c3, len, thr,
                                        (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                                } else if (L_half >= 1) {
                                    int32_t stop_l = L_half - 1;
                                    gtree_t *resL = gpu_run_brady_subtree_ex(
                                        (const gtree_t *)d_sp, row_len, d_segs_cur,
                                        k0_off, L_half, stop_l, G_inc, q_lo, q_hi, stride, tile_l0, tile_len,
                                        (gtree_t *)d_bufA, (gtree_t *)d_bufB, (gtree_t *)d_SL, stream, &total_nodes);
                                    gtree_t *resR = gpu_run_brady_subtree_ex(
                                        (const gtree_t *)d_sp, row_len, d_segs_cur + M_hseg,
                                        k0_off, L_half, stop_l, G_inc, q_lo, q_hi, stride,
                                        tile_l0 - max_rsh_s, tile_len + max_rsh_s,
                                        (gtree_t *)d_bufA, (gtree_t *)d_bufB, NULL, stream, &total_nodes);
                                    int32_t q2_lo = d_lo >> 2, q2_hi = d_hi >> 2;
                                    int32_t nd_p = q2_hi - q2_lo + 1;
                                    dim3 gr((unsigned)((len + 255) / 256), (unsigned)nd_p);
                                    k_tree_r2_root_scan_fast<<<gr, 256, 0, stream>>>(
                                        resL, resR, nd_p, stride, halo_L, d_lo, d_hi, bb.lo[0] + k0,
                                        c1_base, lay->c2_mid, c3, len, mid_slope, thr,
                                        (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                                } else {
                                    gtree_t *resL = gpu_run_brady_subtree(
                                        (const gtree_t *)d_sp, row_len, d_segs_cur,
                                        k0_off, L_half, G_inc, q_lo, q_hi, stride, tile_l0, tile_len,
                                        (gtree_t *)d_bufA, (gtree_t *)d_bufB, (gtree_t *)d_SL, stream, &total_nodes);
                                    gtree_t *resR = gpu_run_brady_subtree(
                                        (const gtree_t *)d_sp, row_len, d_segs_cur + M_hseg,
                                        k0_off, L_half, G_inc, q_lo, q_hi, stride,
                                        tile_l0 - max_rsh_s, tile_len + max_rsh_s,
                                        (gtree_t *)d_bufA, (gtree_t *)d_bufB, NULL, stream, &total_nodes);
                                    int32_t nq = q_hi - q_lo + 1;
                                    dim3 gr((unsigned)((len + 255) / 256), (unsigned)nq);
                                    k_tree_root_scan_fast<<<gr, 256, 0, stream>>>(
                                        resL, resR, stride, halo_L, d_lo, d_hi, bb.lo[0] + k0, c1_base, lay->c2_mid, c3,
                                        len, mid_slope, thr, (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                                }
                                uint64_t add_n = (uint64_t)(d_hi - d_lo + 1) * (uint64_t)len;
                                total_nodes += add_n;
                                total_tpls += add_n;
                            }
                        }
                    }
                    continue;
                }

                for (int64_t si = 0; si < n_strips && st == VN_OK; si++) {
                    const gtree_strip_t *stp = &strips[si];
                    const int32_t d_lo = stp->d_lo, d_hi = stp->d_hi;
                    const int32_t c1_base = stp->c1_base;
                    const int32_t c1_mid = c1_base + (d_lo + d_hi) / 2;

                    int32_t k_min = 0, k_max = Nf - 1;
                    if (use_col) {
                        k_min = Nf; k_max = -1;
                        for (int32_t im = 0; im < lay->n_sub && st == VN_OK; im++) {
                            int32_t c2_fine = lay->c2_start + im;
                            for (int32_t d = d_lo; d <= d_hi; d++) {
                                int32_t c_rest[3] = {c1_base + d, c2_fine, c3};
                                int32_t col_lo = 1, col_hi = 0, col_step = 1;
                                if (vn_comb_column(bank, box, tile, c_rest, &col_lo, &col_hi, &col_step) != VN_OK ||
                                    col_step != 1) {
                                    st = VN_EINVAL; break;
                                }
                                if (col_lo <= col_hi) {
                                    int32_t kl = col_lo - bb.lo[0], kh = col_hi - bb.lo[0];
                                    if (kl < 0) kl = 0;
                                    if (kh >= Nf) kh = Nf - 1;
                                    if (kl <= kh) {
                                        if (kl < k_min) k_min = kl;
                                        if (kh > k_max) k_max = kh;
                                    }
                                }
                            }
                        }
                        if (st != VN_OK || k_min > k_max) continue;
                    }

                    double lam_base[VN_NPHYS], lam_mid[VN_NPHYS];
                    vn_bank_eval_lam(bank, bb.lo[0], c1_base, lay->c2_mid, lam_base);
                    vn_bank_eval_lam(bank, bb.lo[0], c1_mid, lay->c2_mid, lam_mid);
                    double f0_b = lam_base[0], fd_b = lam_base[1], fdd_c = lam_base[2];
                    double fd_col_ref = lam_mid[1];

                    for (int32_t s_loc = 0; s_loc < M_seg; s_loc++) {
                        int32_t dst = rev_seg ? (((M_tree - 1) - (s_loc / G_inc)) * G_inc + (s_loc % G_inc)) : s_loc;
                        if (s_loc >= N) { seg_row_base[dst] = -1; seg_offs[dst] = 0; continue; }
                        int32_t s = s_start + s_loc;
                        if (sp->seg_active && !sp->seg_active[s]) { seg_row_base[dst] = -1; seg_offs[dst] = 0; continue; }
                        double t = sp->t_mid[s];
                        int32_t ci = vn_col_lookup_find(&col_lk, fd_col_ref + fdd_c * t, fdd_c);
                        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
                        int64_t k0s = sp->k0 ? sp->k0[s] : 0;
                        double nu = f0_b + fd_b * t + 0.5 * fdd_c * t * t;
                        int64_t off = (int64_t)floor(nu * inv_df - u_s + 0.5) - k0s + (int64_t)sp->pad_bins;
                        seg_row_base[dst] = (int64_t)((size_t)s * seg_stride + (size_t)ci * (size_t)sp->stride);
                        seg_offs[dst] = off;
                    }

                    /* Upload d_segs ONCE per strip into next ring slot (race-free & async) */
                    int32_t sslot = (int32_t)(seg_ring_idx % seg_ring_n);
                    if (seg_ring_idx >= seg_ring_n && sslot == 0) cudaStreamSynchronize(stream);
                    seg_ring_idx++;
                    vn_gtree_seg_t *h_segs = h_segs_ring + (size_t)sslot * (size_t)M_seg * (size_t)n_qh;
                    vn_gtree_seg_t *d_segs_cur = (vn_gtree_seg_t *)d_segs + (size_t)sslot * (size_t)M_seg * (size_t)n_qh;
                    if (lay->n_sub == 1 && lay->m_ints[0] == 0) {
                        for (int32_t s_loc = 0; s_loc < M_seg; s_loc++) {
                            h_segs[s_loc].row_base = seg_row_base[s_loc];
                            h_segs[s_loc].base_off = seg_offs[s_loc];
                        }
                        cudaMemcpyAsync(d_segs_cur, h_segs, (size_t)M_seg * sizeof(vn_gtree_seg_t),
                                        cudaMemcpyHostToDevice, stream);
                    } else {
                        for (int32_t qi = 0; qi < n_qh; qi++) {
                            int32_t qH = qh_lo + qi;
                            vn_gtree_seg_t *dst_q = h_segs + (size_t)qi * (size_t)M_seg;
                            for (int32_t bh = 0; bh < M_half; bh++) {
                                int64_t extra = -(int64_t)qH * (int64_t)bh;
                                for (int32_t g = 0; g < G_inc; g++) {
                                    int32_t sL = bh * G_inc + g;
                                    dst_q[sL].row_base = seg_row_base[sL];
                                    dst_q[sL].base_off = seg_offs[sL] + extra;
                                    int32_t sR = M_hseg + bh * G_inc + g;
                                    dst_q[sR].row_base = seg_row_base[sR];
                                    dst_q[sR].base_off = seg_offs[sR] + extra;
                                }
                            }
                        }
                        cudaMemcpyAsync(d_segs_cur, h_segs, segs_all_bytes, cudaMemcpyHostToDevice, stream);
                    }

                    int32_t sh_min = (int32_t)floor((double)d_lo * mid_slope + 0.5);
                    int32_t sh_max = (int32_t)floor((double)d_hi * mid_slope + 0.5);
                    if (sh_min > sh_max) { int32_t tmp = sh_min; sh_min = sh_max; sh_max = tmp; }
                    int32_t sh_span = sh_max - sh_min;

                    /* Fast single-pass L_tree == 2 leaf-to-survivor path (zero intermediate writes!) */
                    if (L_tree == 2 && G_inc == 1 && !use_col && lay->n_sub == 1 && lay->m_ints[0] == 0) {
                        int32_t scan_len = k_max - k_min + 1;
                        int32_t k0_off = k_min - halo_L;
                        k_tree_L2_fused_scan<<<(unsigned)((scan_len + 255) / 256), 256, 0, stream>>>(
                            (const gtree_t *)d_sp, row_len, (const vn_gtree_seg_t *)d_segs_cur, k0_off,
                            bb.lo[0] + k_min, c1_base, lay->c2_mid, c3, d_lo, d_hi, halo_L, scan_len,
                            mid_slope, thr, (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                        int32_t nd_strip = d_hi - d_lo + 1;
                        int32_t q_lo = d_lo >> 1, q_hi = d_hi >> 1;
                        int32_t nq = q_hi - q_lo + 1;
                        total_tpls += (uint64_t)nd_strip * (uint64_t)scan_len;
                        total_nodes += (uint64_t)(2 * nq + nd_strip) * (uint64_t)scan_len;
                        continue;
                    }

                    /* Process frequency chunks [k0, k0 + len) with ZERO per-chunk d_segs uploads */
                    for (int32_t k0 = k_min; k0 <= k_max && st == VN_OK; k0 += (int32_t)F_blk) {
                        int32_t len = (k_max + 1 - k0 < (int32_t)F_blk) ? (k_max + 1 - k0) : (int32_t)F_blk;
                        int32_t tile_l0 = halo_L + sh_min;
                        int32_t tile_len = len + sh_span;
                        int32_t k0_off = k0 - halo_L;

                        if (L_tree == 0) {
                            gtree_t *res = gpu_run_brady_subtree((const gtree_t *)d_sp, row_len, (const vn_gtree_seg_t *)d_segs_cur,
                                                               k0_off, 0, G_inc, 0, 0, stride, halo_L, len,
                                                               (gtree_t *)d_bufA, (gtree_t *)d_bufB, NULL, stream, &total_nodes);
                            int32_t a0 = bb.lo[0] + k0, b0 = a0 + len - 1;
                            if (use_col) {
                                int32_t c_rest[3] = {c1_base, lay->c2_mid, c3};
                                int32_t col_lo = 1, col_hi = 0, col_step = 1;
                                (void)vn_comb_column(bank, box, tile, c_rest, &col_lo, &col_hi, &col_step);
                                if (col_lo > a0) a0 = col_lo;
                                if (col_hi < b0) b0 = col_hi;
                            }
                            if (a0 <= b0) {
                                int32_t off_k = a0 - (bb.lo[0] + k0);
                                int32_t scan_len = b0 - a0 + 1;
                                k_tree_leaf_scan<<<(unsigned)((scan_len + 255) / 256), 256, 0, stream>>>(
                                    res, (int64_t)(halo_L + off_k), scan_len, a0, c1_base, lay->c2_mid, c3, thr,
                                    (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                                total_tpls += (uint64_t)scan_len;
                            }
                        } else if (lay->n_sub == 1 && lay->m_ints[0] == 0) {
                            /* FDMT / MC-FDMT */
                            const int32_t q_lo = d_lo >> 1, q_hi = d_hi >> 1;
                            const int32_t max_rsh_s = (d_hi + 1) >> 1;

                            if (!use_col && G_inc == 1 && mid_slope == 0.0 && d_lo == 0 && d_hi <= 1 && M_half >= 4) {
                                k_tree_tiny_d01_scan<<<(unsigned)((len + 255) / 256), 256, 0, stream>>>(
                                    (const gtree_t *)d_sp, row_len, (const vn_gtree_seg_t *)d_segs_cur, k0_off, M_half,
                                    halo_L, d_hi, bb.lo[0] + k0, c1_base, lay->c2_mid, c3, len, thr,
                                    (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                                uint64_t add_n = (uint64_t)(d_hi - d_lo + 1) * (uint64_t)len;
                                total_nodes += add_n;
                                total_tpls += add_n;
                            } else if (!use_col && L_half >= 3 && mid_slope == 0.0 &&
                                (L_tree == 8 || L_tree >= 11)) {
                                /* Fused radix-16 root scan (L_half-3 -> root): cuts L=8 to 3 passes and L=11 to 5! */
                                int32_t stop_l = L_half - 3;
                                gtree_t *resL = gpu_run_brady_subtree_ex(
                                    (const gtree_t *)d_sp, row_len, (const vn_gtree_seg_t *)d_segs_cur,
                                    k0_off, L_half, stop_l, G_inc, q_lo, q_hi, stride, tile_l0, tile_len,
                                    (gtree_t *)d_bufA, (gtree_t *)d_bufB, (gtree_t *)d_SL, stream, &total_nodes);
                                gtree_t *resR = gpu_run_brady_subtree_ex(
                                    (const gtree_t *)d_sp, row_len, (const vn_gtree_seg_t *)d_segs_cur + M_hseg,
                                    k0_off, L_half, stop_l, G_inc, q_lo, q_hi, stride,
                                    tile_l0 - max_rsh_s, tile_len + max_rsh_s,
                                    (gtree_t *)d_bufA, (gtree_t *)d_bufB, NULL, stream, &total_nodes);
                                int32_t q4_lo = d_lo >> 4, q4_hi = d_hi >> 4;
                                int32_t nd_p = q4_hi - q4_lo + 1;
                                dim3 gr((unsigned)((len + 255) / 256), (unsigned)nd_p);
                                k_tree_r4_root_scan_fast<<<gr, 256, 0, stream>>>(
                                    resL, resR, nd_p, stride, halo_L, d_lo, d_hi, bb.lo[0] + k0,
                                    c1_base, lay->c2_mid, c3, len, thr,
                                    (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                                uint64_t add_n = (uint64_t)(d_hi - d_lo + 1) * (uint64_t)len;
                                total_nodes += add_n;
                                total_tpls += add_n;
                            } else if (!use_col && L_half >= 2 && mid_slope == 0.0 && L_tree >= 5) {
                                /* Fused radix-8 root scan (L_half-2 -> root): cuts L=6,7 to 3 passes and L=10 to 5! */
                                int32_t stop_l = L_half - 2;
                                gtree_t *resL = gpu_run_brady_subtree_ex(
                                    (const gtree_t *)d_sp, row_len, (const vn_gtree_seg_t *)d_segs_cur,
                                    k0_off, L_half, stop_l, G_inc, q_lo, q_hi, stride, tile_l0, tile_len,
                                    (gtree_t *)d_bufA, (gtree_t *)d_bufB, (gtree_t *)d_SL, stream, &total_nodes);
                                gtree_t *resR = gpu_run_brady_subtree_ex(
                                    (const gtree_t *)d_sp, row_len, (const vn_gtree_seg_t *)d_segs_cur + M_hseg,
                                    k0_off, L_half, stop_l, G_inc, q_lo, q_hi, stride,
                                    tile_l0 - max_rsh_s, tile_len + max_rsh_s,
                                    (gtree_t *)d_bufA, (gtree_t *)d_bufB, NULL, stream, &total_nodes);
                                int32_t q3_lo = d_lo >> 3, q3_hi = d_hi >> 3;
                                int32_t nd_p = q3_hi - q3_lo + 1;
                                dim3 gr((unsigned)((len + 255) / 256), (unsigned)nd_p);
                                k_tree_r3_root_scan_fast<<<gr, 256, 0, stream>>>(
                                    resL, resR, nd_p, stride, halo_L, d_lo, d_hi, bb.lo[0] + k0,
                                    c1_base, lay->c2_mid, c3, len, thr,
                                    (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                                uint64_t add_n = (uint64_t)(d_hi - d_lo + 1) * (uint64_t)len;
                                total_nodes += add_n;
                                total_tpls += add_n;
                            } else if (!use_col && L_half >= 1) {
                                /* Fused level-(L_half-1) -> root scan: eliminates 2 full DRAM/L2 passes! */
                                int32_t stop_l = L_half - 1;
                                gtree_t *resL = gpu_run_brady_subtree_ex(
                                    (const gtree_t *)d_sp, row_len, (const vn_gtree_seg_t *)d_segs_cur,
                                    k0_off, L_half, stop_l, G_inc, q_lo, q_hi, stride, tile_l0, tile_len,
                                    (gtree_t *)d_bufA, (gtree_t *)d_bufB, (gtree_t *)d_SL, stream, &total_nodes);
                                gtree_t *resR = gpu_run_brady_subtree_ex(
                                    (const gtree_t *)d_sp, row_len, (const vn_gtree_seg_t *)d_segs_cur + M_hseg,
                                    k0_off, L_half, stop_l, G_inc, q_lo, q_hi, stride,
                                    tile_l0 - max_rsh_s, tile_len + max_rsh_s,
                                    (gtree_t *)d_bufA, (gtree_t *)d_bufB, NULL, stream, &total_nodes);
                                int32_t q2_lo = d_lo >> 2, q2_hi = d_hi >> 2;
                                int32_t nd_p = q2_hi - q2_lo + 1;
                                dim3 gr((unsigned)((len + 255) / 256), (unsigned)nd_p);
                                k_tree_r2_root_scan_fast<<<gr, 256, 0, stream>>>(
                                    resL, resR, nd_p, stride, halo_L, d_lo, d_hi, bb.lo[0] + k0,
                                    c1_base, lay->c2_mid, c3, len, mid_slope, thr,
                                    (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                                uint64_t add_n = (uint64_t)(d_hi - d_lo + 1) * (uint64_t)len;
                                total_nodes += add_n;
                                total_tpls += add_n;
                            } else {
                                gtree_t *resL = gpu_run_brady_subtree((const gtree_t *)d_sp, row_len, (const vn_gtree_seg_t *)d_segs_cur,
                                                                    k0_off, L_half, G_inc, q_lo, q_hi, stride, tile_l0, tile_len,
                                                                    (gtree_t *)d_bufA, (gtree_t *)d_bufB, (gtree_t *)d_SL, stream, &total_nodes);

                                gtree_t *resR = gpu_run_brady_subtree((const gtree_t *)d_sp, row_len,
                                                                    (const vn_gtree_seg_t *)d_segs_cur + M_hseg,
                                                                    k0_off, L_half, G_inc, q_lo, q_hi, stride,
                                                                    tile_l0 - max_rsh_s, tile_len + max_rsh_s,
                                                                    (gtree_t *)d_bufA, (gtree_t *)d_bufB, NULL, stream, &total_nodes);

                                if (!use_col) {
                                    /* Closed-form paired root scan: zero h_rrows H2D, 1/2 SL reads! */
                                    int32_t nq = q_hi - q_lo + 1;
                                    dim3 gr((unsigned)((len + 255) / 256), (unsigned)nq);
                                    k_tree_root_scan_fast<<<gr, 256, 0, stream>>>(
                                        resL, resR, stride, halo_L, d_lo, d_hi, bb.lo[0] + k0, c1_base, lay->c2_mid, c3,
                                        len, mid_slope, thr, (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                                    uint64_t add_n = (uint64_t)(d_hi - d_lo + 1) * (uint64_t)len;
                                    total_nodes += add_n;
                                    total_tpls += add_n;
                                } else {
                                    int32_t rslot = (int32_t)(rr_ring_idx % rr_ring_n);
                                    if (rr_ring_idx >= rr_ring_n && rslot == 0) cudaStreamSynchronize(stream);
                                    rr_ring_idx++;
                                    vn_gtree_root_row_t *h_rrows = h_rrows_ring + (size_t)rslot * (size_t)max_root_rows;
                                    vn_gtree_root_row_t *d_rrows_cur = (vn_gtree_root_row_t *)d_rrows + (size_t)rslot * (size_t)max_root_rows;
                                    int32_t n_rr = 0, max_scan = 0;
                                    for (int32_t d = d_lo; d <= d_hi; d++) {
                                        int32_t a0 = bb.lo[0] + k0, b0 = a0 + len - 1;
                                        int32_t c_rest[3] = {c1_base + d, lay->c2_mid, c3};
                                        int32_t col_lo = 1, col_hi = 0, col_step = 1;
                                        (void)vn_comb_column(bank, box, tile, c_rest, &col_lo, &col_hi, &col_step);
                                        if (col_lo > a0) a0 = col_lo;
                                        if (col_hi < b0) b0 = col_hi;
                                        if (a0 > b0) continue;
                                        int32_t off_k = a0 - (bb.lo[0] + k0);
                                        int32_t scan_len = b0 - a0 + 1;
                                        int32_t iq = (d >> 1) - q_lo;
                                        int32_t sh = (d + 1) >> 1;
                                        int32_t msh = (int32_t)floor((double)d * mid_slope + 0.5);
                                        h_rrows[n_rr].c0_start = a0;
                                        h_rrows[n_rr].c1 = c1_base + d;
                                        h_rrows[n_rr].c2 = lay->c2_mid;
                                        h_rrows[n_rr].scan_len = scan_len;
                                        h_rrows[n_rr].a_off = (int64_t)iq * (int64_t)stride + halo_L + msh + off_k;
                                        h_rrows[n_rr].b_off = (int64_t)iq * (int64_t)stride + halo_L + msh - sh + off_k;
                                        n_rr++;
                                        if (scan_len > max_scan) max_scan = scan_len;
                                        total_nodes += (uint64_t)scan_len;
                                        total_tpls += (uint64_t)scan_len;
                                    }
                                    if (n_rr > 0) {
                                        cudaMemcpyAsync(d_rrows_cur, h_rrows, (size_t)n_rr * sizeof(vn_gtree_root_row_t),
                                                        cudaMemcpyHostToDevice, stream);
                                        dim3 gr((unsigned)((max_scan + 255) / 256), (unsigned)n_rr);
                                        k_tree_root_scan<<<gr, 256, 0, stream>>>(
                                            resL, resR, (const vn_gtree_root_row_t *)d_rrows_cur, n_rr, c3, thr,
                                            (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                                    }
                                }
                            }
                        } else {
                            /* CS-FDMT: d_segs_cur for all qH planes already on GPU! */
                            const int32_t mod_h = M_half - 1;
                            const int32_t q_lo = d_lo >> 1, q_hi = d_hi >> 1;
                            int32_t lay_a_pad = 0, lay_b_pad = 0;
                            for (int32_t im = 0; im < lay->n_sub; im++) {
                                int32_t m = lay->m_ints[im];
                                int32_t fsh = (int32_t)floor((double)m * fdd_sh_scale + 0.5);
                                int32_t ap = abs(m + fsh), bp = abs(-m + fsh);
                                if (ap > lay_a_pad) lay_a_pad = ap;
                                if (bp > lay_b_pad) lay_b_pad = bp;
                            }
                            int32_t need_lo[32], need_hi[32];
                            for (int32_t qi = 0; qi < n_qh; qi++) { need_lo[qi] = 1000000; need_hi[qi] = -1000000; }
                            for (int32_t q0 = q_lo; q0 <= q_hi; q0++) {
                                for (int32_t im = 0; im < lay->n_sub; im++) {
                                    int32_t m = lay->m_ints[im];
                                    int32_t vals[2] = {q0 + 2 * m, q0 - 2 * m};
                                    for (int v = 0; v < 2; v++) {
                                        int32_t qH, dH;
                                        vn_floor_divmod(vals[v], mod_h, &qH, &dH);
                                        int32_t qi = qH - qh_lo;
                                        if (dH < need_lo[qi]) need_lo[qi] = dH;
                                        if (dH > need_hi[qi]) need_hi[qi] = dH;
                                    }
                                }
                            }
                            const int32_t max_rsh_s = ((d_hi + 1) >> 1) + lay_b_pad;

                            for (int32_t qi = 0; qi < n_qh; qi++) {
                                if (need_lo[qi] > need_hi[qi]) continue;
                                const vn_gtree_seg_t *d_segs_q = (const vn_gtree_seg_t *)d_segs_cur + (size_t)qi * (size_t)M_seg;

                                int32_t l_j0 = tile_l0 - lay_a_pad, l_len = tile_len + 2 * lay_a_pad;
                                (void)gpu_run_brady_subtree((const gtree_t *)d_sp, row_len, d_segs_q,
                                                            k0_off, L_half, G_inc, need_lo[qi], need_hi[qi], stride,
                                                            l_j0, l_len, (gtree_t *)d_bufA, (gtree_t *)d_bufB,
                                                            (gtree_t *)d_SL + qh_off[qi], stream, &total_nodes);

                                int32_t r_j0 = tile_l0 - max_rsh_s, r_len = tile_len + max_rsh_s + lay_b_pad;
                                (void)gpu_run_brady_subtree((const gtree_t *)d_sp, row_len, d_segs_q + M_hseg,
                                                            k0_off, L_half, G_inc, need_lo[qi], need_hi[qi], stride,
                                                            r_j0, r_len, (gtree_t *)d_bufA, (gtree_t *)d_bufB,
                                                            (gtree_t *)d_SR + qh_off[qi], stream, &total_nodes);
                            }

                            int32_t rslot = (int32_t)(rr_ring_idx % rr_ring_n);
                            if (rr_ring_idx >= rr_ring_n && rslot == 0) cudaStreamSynchronize(stream);
                            rr_ring_idx++;
                            vn_gtree_root_row_t *h_rrows = h_rrows_ring + (size_t)rslot * (size_t)max_root_rows;
                            vn_gtree_root_row_t *d_rrows_cur = (vn_gtree_root_row_t *)d_rrows + (size_t)rslot * (size_t)max_root_rows;
                            int32_t n_rr = 0, max_scan = 0;
                            for (int32_t im = 0; im < lay->n_sub; im++) {
                                int32_t m_int = lay->m_ints[im];
                                int32_t fdd_sh = (int32_t)floor((double)m_int * fdd_sh_scale + 0.5);
                                int32_t c2_fine = lay->c2_start + im;
                                for (int32_t d = d_lo; d <= d_hi; d++) {
                                    int32_t a0 = bb.lo[0] + k0, b0 = a0 + len - 1;
                                    if (use_col) {
                                        int32_t c_rest[3] = {c1_base + d, c2_fine, c3};
                                        int32_t col_lo = 1, col_hi = 0, col_step = 1;
                                        (void)vn_comb_column(bank, box, tile, c_rest, &col_lo, &col_hi, &col_step);
                                        if (col_lo > a0) a0 = col_lo;
                                        if (col_hi < b0) b0 = col_hi;
                                        if (a0 > b0) continue;
                                    }
                                    int32_t off_k = a0 - (bb.lo[0] + k0);
                                    int32_t scan_len = b0 - a0 + 1;
                                    int32_t q0 = d >> 1, r0 = d & 1;
                                    int32_t qL, dL, qR, dR;
                                    vn_floor_divmod(q0 + 2 * m_int, mod_h, &qL, &dL);
                                    vn_floor_divmod(q0 - 2 * m_int, mod_h, &qR, &dR);
                                    int32_t qiL = qL - qh_lo, qiR = qR - qh_lo;
                                    int32_t msh = (int32_t)floor((double)d * mid_slope + 0.5);
                                    h_rrows[n_rr].c0_start = a0;
                                    h_rrows[n_rr].c1 = c1_base + d;
                                    h_rrows[n_rr].c2 = c2_fine;
                                    h_rrows[n_rr].scan_len = scan_len;
                                    h_rrows[n_rr].a_off = (int64_t)qh_off[qiL] + (int64_t)(dL - need_lo[qiL]) * (int64_t)stride +
                                                          halo_L + msh + m_int + fdd_sh + off_k;
                                    h_rrows[n_rr].b_off = (int64_t)qh_off[qiR] + (int64_t)(dR - need_lo[qiR]) * (int64_t)stride +
                                                          halo_L + msh - (q0 + r0) - m_int + fdd_sh + off_k;
                                    n_rr++;
                                    if (scan_len > max_scan) max_scan = scan_len;
                                    total_nodes += (uint64_t)scan_len;
                                    total_tpls += (uint64_t)scan_len;
                                }
                            }
                            if (n_rr > 0) {
                                cudaMemcpyAsync(d_rrows_cur, h_rrows, (size_t)n_rr * sizeof(vn_gtree_root_row_t),
                                                cudaMemcpyHostToDevice, stream);
                                dim3 gr((unsigned)((max_scan + 255) / 256), (unsigned)n_rr);
                                k_tree_root_scan<<<gr, 256, 0, stream>>>(
                                    (const gtree_t *)d_SL, (const gtree_t *)d_SR,
                                    (const vn_gtree_root_row_t *)d_rrows_cur, n_rr, c3, thr,
                                    (int32_t *)d_nsurv, (vn_gtree_surv_t *)d_surv, max_surv);
                            }
                        }
                    }
                }
            }
        }

        if (st != VN_OK) break;
        cudaMemcpyAsync(&h_nsurv, d_nsurv, sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
        if (cudaStreamSynchronize(stream) != cudaSuccess) { st = VN_EINTERNAL; break; }
        if (h_nsurv <= max_surv) break;
        max_surv = h_nsurv;
    }

    int sorted_direct = 0;
    if (st == VN_OK && h_nsurv > 0) {
        /* Release tree-pass scratch slots (1..5) before CUB sort / survivor output allocation to keep VRAM <= 4 GB! */
        for (int sl = 1; sl <= 5; sl++) vn_gpu_scratch_release_slot(sl);
        int32_t n_take = (h_nsurv <= max_surv) ? h_nsurv : max_surv;
        int32_t b0 = ceil_log2_i64(bb.n[0]);
        int32_t b1 = ceil_log2_i64(bb.n[1]);
        int32_t b2 = ceil_log2_i64(bb.n[2]);
        int32_t b3 = ceil_log2_i64(bb.n[3]);
        int32_t total_bits = b0 + b1 + b2 + b3;

        if (n_take > 256 && total_bits <= 64) {
            /* Sort on GPU via CUB radix sort (uint32 when total_bits<=32 -> 2x less sort/PCIe D2H!) + overlap D2H! */
            int32_t sh2 = b3;
            int32_t sh1 = b2 + b3;
            int32_t sh0 = b1 + b2 + b3;
            const int use_k32 = (total_bits <= 32) ? 1 : 0;
            size_t k_elem_sz = use_k32 ? sizeof(uint32_t) : sizeof(uint64_t);
            size_t k_bytes = (size_t)n_take * k_elem_sz;
            size_t v_bytes = (size_t)n_take * sizeof(float);
            size_t tmp_bytes = 0;
            int32_t end_bit = (total_bits > 0) ? total_bits : 1;
            if (use_k32) {
                cub::DeviceRadixSort::SortPairs(NULL, tmp_bytes, (uint32_t *)NULL, (uint32_t *)NULL,
                                                (float *)NULL, (float *)NULL, n_take, 0, end_bit, stream);
            } else {
                cub::DeviceRadixSort::SortPairs(NULL, tmp_bytes, (uint64_t *)NULL, (uint64_t *)NULL,
                                                (float *)NULL, (float *)NULL, n_take, 0, end_bit, stream);
            }
            size_t k_al = (k_bytes + 255u) & ~255u;
            size_t v_al = (v_bytes + 255u) & ~255u;
            size_t need_sort = 2u * k_al + 2u * v_al + ((tmp_bytes + 255u) & ~255u);
            void *d_sort_buf = NULL;
            /* Reuse scratch slot 0 (d_bufA is no longer needed!) */
            if (vn_gpu_scratch_get(0, need_sort, &d_sort_buf) == VN_OK) {
                uint8_t *sb = (uint8_t *)d_sort_buf;
                void  *d_kin  = sb;
                void  *d_kout = sb + k_al;
                float *d_vin  = (float *)(sb + 2u * k_al);
                float *d_vout = (float *)(sb + 2u * k_al + v_al);
                void  *d_tmp  = sb + 2u * k_al + 2u * v_al;

                if (use_k32) {
                    k_tree_pack_sort_keys32<<<(unsigned)((n_take + 255) / 256), 256, 0, stream>>>(
                        (const vn_gtree_surv_t *)d_surv, n_take, bb.lo[0], bb.lo[1], bb.lo[2], bb.lo[3],
                        sh0, sh1, sh2, (uint32_t *)d_kin, d_vin);
                    cub::DeviceRadixSort::SortPairs(d_tmp, tmp_bytes, (uint32_t *)d_kin, (uint32_t *)d_kout,
                                                    d_vin, d_vout, n_take, 0, end_bit, stream);
                } else {
                    k_tree_pack_sort_keys<<<(unsigned)((n_take + 255) / 256), 256, 0, stream>>>(
                        (const vn_gtree_surv_t *)d_surv, n_take, bb.lo[0], bb.lo[1], bb.lo[2], bb.lo[3],
                        sh0, sh1, sh2, (uint64_t *)d_kin, d_vin);
                    cub::DeviceRadixSort::SortPairs(d_tmp, tmp_bytes, (uint64_t *)d_kin, (uint64_t *)d_kout,
                                                    d_vin, d_vout, n_take, 0, end_bit, stream);
                }

                if (!out->stat || out->t.cap < n_take) {
                    st = vn_survivors_alloc(arena, n_take, out->stage, out);
                }
                if (st == VN_OK) {
                    /* Download sorted keys & stats into ONE pinned staging block; unpack keys while stats DMA! */
                    size_t kb_al = (k_bytes + 63u) & ~63u;
                    uint8_t *stg = (uint8_t *)vn_gpu_staging_get(kb_al + v_bytes);
                    int k_owned = 0;
                    void  *h_k_raw = stg ? (void *)stg : malloc(k_bytes);
                    float *h_v = stg ? (float *)(stg + kb_al) : NULL;
                    if (!stg) k_owned = 1;
                    if (!h_k_raw) {
                        st = VN_ENOMEM;
                    } else {
                        static cudaEvent_t s_ev_tree_k = NULL;
                        if (!s_ev_tree_k) cudaEventCreateWithFlags(&s_ev_tree_k, cudaEventDisableTiming);
                        cudaMemcpyAsync(h_k_raw, d_kout, k_bytes, cudaMemcpyDeviceToHost, stream);
                        cudaEventRecord(s_ev_tree_k, stream);
                        cudaMemcpyAsync(h_v ? h_v : out->stat, d_vout, v_bytes, cudaMemcpyDeviceToHost, stream);

                        /* Overlap constant/zero survivor array fills with GPU radix sort + PCIe D2H! */
                        out->t.n = n_take;
                        int32_t *oc0 = out->t.c[0], *oc1 = out->t.c[1], *oc2 = out->t.c[2], *oc3 = out->t.c[3];
                        double *ol0 = out->t.lam[0], *ol1 = out->t.lam[1], *ol2 = out->t.lam[2];
                        int64_t *opar = out->t.parent;
                        uint32_t *osh = out->t.shift_id;
                        uint32_t sid = bank->shift_id;
                        memset(opar, 0xFF, (size_t)n_take * sizeof(int64_t));
                        if (sid == 0u) memset(osh, 0, (size_t)n_take * sizeof(uint32_t));
                        else { for (int32_t i = 0; i < n_take; i++) osh[i] = sid; }
                        memset(out->flags, 0, (size_t)n_take * sizeof(out->flags[0]));
                        memset(out->cluster, 0, (size_t)n_take * sizeof(out->cluster[0]));
                        if (out->aux) memset(out->aux, 0, (size_t)n_take * sizeof(out->aux[0]));

                        const int32_t lo0 = bb.lo[0], lo1 = bb.lo[1], lo2 = bb.lo[2], lo3 = bb.lo[3];
                        const double g00 = bank->gen[0][0], g01 = bank->gen[0][1], g02 = bank->gen[0][2];
                        const double g10 = bank->gen[1][0], g11 = bank->gen[1][1], g12 = bank->gen[1][2];
                        const double g20 = bank->gen[2][0], g21 = bank->gen[2][1], g22 = bank->gen[2][2];
                        const double s0 = bank->shift[0], s1 = bank->shift[1], s2 = bank->shift[2];
                        const double o0 = bank->origin[0] + g00 * s0 + g01 * s1 + g02 * s2;
                        const double o1 = bank->origin[1] + g10 * s0 + g11 * s1 + g12 * s2;
                        const double o2 = bank->origin[2] + g20 * s0 + g21 * s1 + g22 * s2;
                        const int is_diag = (g01 == 0.0 && g02 == 0.0 && g10 == 0.0 && g12 == 0.0 &&
                                             g20 == 0.0 && g21 == 0.0);
                        if (is_diag && b2 == 0 && b3 == 0) {
                            if (lo2 == 0) memset(oc2, 0, (size_t)n_take * sizeof(int32_t));
                            else { for (int32_t i = 0; i < n_take; i++) oc2[i] = lo2; }
                            if (lo3 == 0) memset(oc3, 0, (size_t)n_take * sizeof(int32_t));
                            else { for (int32_t i = 0; i < n_take; i++) oc3[i] = lo3; }
                            double l2v = o2 + g22 * (double)lo2;
                            if (l2v == 0.0) memset(ol2, 0, (size_t)n_take * sizeof(double));
                            else { for (int32_t i = 0; i < n_take; i++) ol2[i] = l2v; }
                        }

                        if (cudaEventSynchronize(s_ev_tree_k) != cudaSuccess) {
                            st = VN_EINTERNAL;
                        } else {
                            const uint64_t m1 = (b1 > 0) ? ((1ULL << b1) - 1ULL) : 0ULL;
                            const uint64_t m2 = (b2 > 0) ? ((1ULL << b2) - 1ULL) : 0ULL;
                            const uint64_t m3 = (b3 > 0) ? ((1ULL << b3) - 1ULL) : 0ULL;
                            if (use_k32) {
                                const uint32_t *h_k32 = (const uint32_t *)h_k_raw;
                                const uint32_t m1_32 = (uint32_t)m1, m2_32 = (uint32_t)m2, m3_32 = (uint32_t)m3;
                                if (is_diag && b2 == 0 && b3 == 0) {
                                    for (int32_t i = 0; i < n_take; i++) {
                                        uint32_t k = h_k32[i];
                                        int32_t c0 = lo0 + (int32_t)(k >> sh0);
                                        int32_t c1 = lo1 + (int32_t)((k >> sh1) & m1_32);
                                        oc0[i] = c0;
                                        oc1[i] = c1;
                                        ol0[i] = o0 + g00 * (double)c0;
                                        ol1[i] = o1 + g11 * (double)c1;
                                    }
                                } else {
                                    for (int32_t i = 0; i < n_take; i++) {
                                        uint32_t k = h_k32[i];
                                        int32_t c0 = lo0 + (int32_t)(k >> sh0);
                                        int32_t c1 = lo1 + (int32_t)((k >> sh1) & m1_32);
                                        int32_t c2 = lo2 + (int32_t)((k >> sh2) & m2_32);
                                        int32_t c3 = lo3 + (int32_t)(k & m3_32);
                                        oc0[i] = c0; oc1[i] = c1; oc2[i] = c2; oc3[i] = c3;
                                        ol0[i] = o0 + g00 * c0 + g01 * c1 + g02 * c2;
                                        ol1[i] = o1 + g10 * c0 + g11 * c1 + g12 * c2;
                                        ol2[i] = o2 + g20 * c0 + g21 * c1 + g22 * c2;
                                    }
                                }
                            } else {
                                const uint64_t *h_k = (const uint64_t *)h_k_raw;
                                if (is_diag && b2 == 0 && b3 == 0) {
                                    for (int32_t i = 0; i < n_take; i++) {
                                        uint64_t k = h_k[i];
                                        int32_t c0 = lo0 + (int32_t)(k >> sh0);
                                        int32_t c1 = lo1 + (int32_t)((k >> sh1) & m1);
                                        oc0[i] = c0;
                                        oc1[i] = c1;
                                        ol0[i] = o0 + g00 * (double)c0;
                                        ol1[i] = o1 + g11 * (double)c1;
                                    }
                                } else {
                                    for (int32_t i = 0; i < n_take; i++) {
                                        uint64_t k = h_k[i];
                                        int32_t c0 = lo0 + (int32_t)(k >> sh0);
                                        int32_t c1 = lo1 + (int32_t)((k >> sh1) & m1);
                                        int32_t c2 = lo2 + (int32_t)((k >> sh2) & m2);
                                        int32_t c3 = lo3 + (int32_t)(k & m3);
                                        oc0[i] = c0; oc1[i] = c1; oc2[i] = c2; oc3[i] = c3;
                                        ol0[i] = o0 + g00 * c0 + g01 * c1 + g02 * c2;
                                        ol1[i] = o1 + g10 * c0 + g11 * c1 + g12 * c2;
                                        ol2[i] = o2 + g20 * c0 + g21 * c1 + g22 * c2;
                                    }
                                }
                            }
                            if (cudaStreamSynchronize(stream) != cudaSuccess) {
                                st = VN_EINTERNAL;
                            } else {
                                if (h_v) memcpy(out->stat, h_v, v_bytes);
                                if (fp16_bias != 0.0f) {
                                    for (int32_t i = 0; i < n_take; i++) out->stat[i] += fp16_bias;
                                }
                                /* survivor frequency = executed track centre (as the CPU tree) */
                                for (int32_t i = 0; i < n_take; i++)
                                    out->t.lam[0][i] += vn_tree_fexec_shift(&fexec, out->t.c[1][i], out->t.c[2][i]);
                                sorted_direct = 1;
                            }
                        }
                        if (k_owned) free(h_k_raw);
                    }
                }
            }
        }
        if (st == VN_OK && !sorted_direct) {
            vn_gtree_surv_t *tmp = (vn_gtree_surv_t *)malloc((size_t)n_take * sizeof(vn_gtree_surv_t));
            if (!tmp) {
                st = VN_ENOMEM;
            } else {
                cudaMemcpyAsync(tmp, d_surv, (size_t)n_take * sizeof(vn_gtree_surv_t), cudaMemcpyDeviceToHost, stream);
                cudaStreamSynchronize(stream);
                for (int32_t i = 0; i < n_take; i++) {
                    vn_surv_rec rec;
                    rec.c[0] = tmp[i].c0;
                    rec.c[1] = tmp[i].c1;
                    rec.c[2] = tmp[i].c2;
                    rec.c[3] = tmp[i].c3;
                    vn_bank_eval_lam(bank, rec.c[0], rec.c[1], rec.c[2], rec.lam);
                    rec.lam[0] += vn_tree_fexec_shift(&fexec, rec.c[1], rec.c[2]); /* executed track centre */
                    rec.stat = tmp[i].stat + fp16_bias;
                    rec.aux = 0;
                    if (!vn_surv_vec_push(&sv, &rec)) { st = VN_ENOMEM; break; }
                }
                free(tmp);
            }
        }
    }

    if (own_host) { free(h_segs_ring); free(h_rrows_ring); }
    free(seg_row_base); free(seg_offs);
    free(strips); free(layers);

    if (st == VN_OK && !sorted_direct) {
        st = vn_comb_finalize_survivors(out, arena, sv.data, sv.n, bank->shift_id);
    }
    vn_surv_vec_free(&sv);

    if (st == VN_OK) {
        vn_count(cnt, VN_U_TEMPLATE, total_tpls);
        vn_count(cnt, VN_U_TREE_NODE, total_nodes);
    }
    return st;
}

