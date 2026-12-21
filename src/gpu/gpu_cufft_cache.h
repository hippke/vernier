/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_cufft_cache.h -- internal CUDA-only header for the tracked cuFFT 1D plan cache.
 */
#ifndef VN_GPU_CUFFT_CACHE_H
#define VN_GPU_CUFFT_CACHE_H

#include <cufft.h>
#include <stdint.h>
#include "vernier.h"

#ifdef __cplusplus
extern "C" {
#endif

vn_status vn_gpu_cufft_plan_get(int64_t Nf, int32_t batch, int dir, cufftHandle *plan_out);
vn_status vn_gpu_cufft_plan_get_strided(int64_t Nf, int32_t batch, int64_t dist, int dir, cufftHandle *plan_out);

#ifdef __cplusplus
}
#endif

#endif /* VN_GPU_CUFFT_CACHE_H */
