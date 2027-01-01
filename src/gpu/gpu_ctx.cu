/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_ctx.cu -- CUDA runtime context, 4 GB VRAM guard, streams, pinned host staging,
 *               cuFFT 1D plan cache (external workspace), and tile residency table (G1).
 */
#include <cuda_runtime.h>
#include <cuda_fp16.h>
#include <cufft.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "gpu_internal.h"
#include "gpu_cufft_cache.h"

/* ---- CUDA / cuFFT error string reporting into vn_x_set_error ---------------------------------------------------- */
extern "C" const char *vn_gpu_cufft_strerror(int cufft_err) {
    switch ((cufftResult)cufft_err) {
    case CUFFT_SUCCESS:                   return "CUFFT_SUCCESS";
    case CUFFT_INVALID_PLAN:              return "CUFFT_INVALID_PLAN";
    case CUFFT_ALLOC_FAILED:              return "CUFFT_ALLOC_FAILED";
    case CUFFT_INVALID_TYPE:              return "CUFFT_INVALID_TYPE";
    case CUFFT_INVALID_VALUE:             return "CUFFT_INVALID_VALUE";
    case CUFFT_INTERNAL_ERROR:            return "CUFFT_INTERNAL_ERROR";
    case CUFFT_EXEC_FAILED:               return "CUFFT_EXEC_FAILED";
    case CUFFT_SETUP_FAILED:              return "CUFFT_SETUP_FAILED";
    case CUFFT_INVALID_SIZE:              return "CUFFT_INVALID_SIZE";
    case CUFFT_UNALIGNED_DATA:            return "CUFFT_UNALIGNED_DATA";
    case CUFFT_INVALID_DEVICE:            return "CUFFT_INVALID_DEVICE";
    case CUFFT_NO_WORKSPACE:              return "CUFFT_NO_WORKSPACE";
    case CUFFT_NOT_IMPLEMENTED:           return "CUFFT_NOT_IMPLEMENTED";
    case CUFFT_NOT_SUPPORTED:             return "CUFFT_NOT_SUPPORTED";
    default:                              return "CUFFT_UNKNOWN_ERROR";
    }
}

extern "C" vn_status vn_gpu_report_cuda_err(const char *where, int cuda_err, vn_status fallback_st) {
    cudaError_t ce = (cudaError_t)cuda_err;
    vn_x_set_error("%s: CUDA error %d (%s): %s", where ? where : "cuda", (int)ce,
                   cudaGetErrorName(ce), cudaGetErrorString(ce));
    return fallback_st;
}

extern "C" vn_status vn_gpu_report_cufft_err(const char *where, int cufft_err) {
    cudaError_t ce = cudaGetLastError();
    if (ce != cudaSuccess) {
        vn_x_set_error("%s: cuFFT error %d (%s); cuda=%d (%s): %s", where ? where : "cufft",
                       cufft_err, vn_gpu_cufft_strerror(cufft_err),
                       (int)ce, cudaGetErrorName(ce), cudaGetErrorString(ce));
    } else {
        vn_x_set_error("%s: cuFFT error %d (%s)", where ? where : "cufft",
                       cufft_err, vn_gpu_cufft_strerror(cufft_err));
    }
    return ((cufftResult)cufft_err == CUFFT_ALLOC_FAILED) ? VN_ENOMEM : VN_EINTERNAL;
}

/* ---- fast content sample hash + full hash for compact bitmasks (e.g. bs->valid) -------------------------------- */
static uint64_t hash_host_full(const void *ptr, size_t bytes) {
    uint64_t h = 0xcbf29ce484222325ULL ^ (uint64_t)bytes;
    if (!ptr || bytes == 0) return h;
    const uint8_t *p = (const uint8_t *)ptr;
    size_t off = 0;
    for (; off + 8 <= bytes; off += 8) {
        uint64_t v = 0;
        memcpy(&v, p + off, 8);
        h ^= v;
        h *= 0x100000001b3ULL;
    }
    if (off < bytes) {
        uint64_t v = 0;
        memcpy(&v, p + off, bytes - off);
        h ^= v;
        h *= 0x100000001b3ULL;
    }
    return h;
}

static uint64_t hash_host_sample(const void *ptr, size_t bytes) {
    uint64_t h = 0xcbf29ce484222325ULL ^ (uint64_t)bytes;
    if (!ptr || bytes == 0) return h;
    if (bytes <= 4096) return hash_host_full(ptr, bytes);
    const uint8_t *p = (const uint8_t *)ptr;
    const size_t n_probes = 32;
    for (size_t i = 0; i < n_probes; i++) {
        size_t off = ((bytes - 8) * i) / (n_probes - 1);
        uint64_t v = 0;
        memcpy(&v, p + off, 8);
        h ^= v;
        h *= 0x100000001b3ULL;
    }
    return h;
}

/* ---- residency table -------------------------------------------------------------------------------------------- */
#define VN_GPU_RES_MAX 64

typedef struct {
    const void *host_ptr;
    void *dev_ptr;
    size_t bytes;
    size_t n_elems;      /* logical element count for fp16 entries (bytes = n_elems * 2) */
    uint64_t host_hash;
    uint64_t lru_tick;
    uint64_t gen;        /* strictly monotonic content generation; bumped on alloc/re-upload/commit */
    float fp16_centre;   /* centring offset subtracted before fp16 storage (4.0f for 2F - 4) */
    int valid;
    int device_only; /* 1: produced on GPU in resident mode (host_ptr may be zeroed) */
    int tile_owned;  /* 1: allocated during vn_gpu_tile_begin..end */
    int is_fp16;     /* 1: dev_ptr stores centred __half (2 B/elem) */
    int full_hash;   /* 1: host_hash was computed with hash_host_full (exact over entire buffer) */
    int pin_cnt;     /* >0: active kernel input; res_evict_lru must not evict */
} vn_gpu_res_entry;

/* ---- cuFFT 1D plan cache ---------------------------------------------------------------------------------------- */
#define VN_GPU_CUFFT_CACHE_MAX 24

typedef struct {
    int64_t Nf;
    int64_t dist;
    int32_t batch;
    int32_t dir;       /* CUFFT_FORWARD or CUFFT_INVERSE */
    cufftHandle plan;
    size_t work_bytes;
    void *bound_ws;
    cudaStream_t bound_stream;
    uint64_t lru_tick;
    int valid;
} vn_gpu_cufft_entry;

/* ---- reusable scratch slots & per-run exact-size device free-pool (avoids repeated GB cudaMalloc/VA churn) ---- */
#define VN_GPU_SCRATCH_MAX 12
#define VN_GPU_POOL_MAX    64

typedef struct {
    void *dev_ptr;
    size_t cap_bytes;
    uint64_t gen; /* allocation generation (vn_gpu_scratch_gen); 0 = no buffer */
} vn_gpu_scratch_slot;

static uint64_t g_scratch_gen_ctr = 0; /* never reset (not part of g_gpu), so generations stay unique */

typedef struct {
    void *dev_ptr;
    size_t bytes;
    uint64_t tick;
} vn_gpu_pool_slot;

/* ---- global GPU context ----------------------------------------------------------------------------------------- */
typedef struct {
    int initialized;
    int device_id;
    int sm_count;
    int in_tile;
    int resident_mode;
    size_t budget_bytes;
    size_t used_bytes;
    size_t pool_bytes;
    size_t peak_bytes;
    cudaStream_t stream_compute;
    cudaStream_t stream_xfer;
    cudaEvent_t ev_fft_setup; /* orders stream_compute after cuFFT plan-creation work on the legacy default stream */
    void *staging_host;
    size_t staging_bytes;
    void *cufft_ws;
    size_t cufft_ws_bytes;
    uint64_t tick;
    uint64_t res_gen;
    vn_gpu_res_entry res[VN_GPU_RES_MAX];
    vn_gpu_cufft_entry fft[VN_GPU_CUFFT_CACHE_MAX];
    vn_gpu_scratch_slot scratch[VN_GPU_SCRATCH_MAX];
    vn_gpu_pool_slot pool[VN_GPU_POOL_MAX];
} vn_gpu_state;

static vn_gpu_state g_gpu = {0};
static void vn_gpu_fuzz_point(unsigned bit); /* VN_GPU_FUZZ test hook (below) */

static int free_pool_drain_one(void) {
    int best = -1;
    uint64_t oldest = UINT64_MAX;
    for (int i = 0; i < VN_GPU_POOL_MAX; i++) {
        if (g_gpu.pool[i].dev_ptr && g_gpu.pool[i].tick < oldest) {
            oldest = g_gpu.pool[i].tick;
            best = i;
        }
    }
    if (best < 0) return 0;
    cudaFree(g_gpu.pool[best].dev_ptr);
    if (g_gpu.pool_bytes >= g_gpu.pool[best].bytes) g_gpu.pool_bytes -= g_gpu.pool[best].bytes;
    else g_gpu.pool_bytes = 0;
    g_gpu.pool[best].dev_ptr = NULL;
    g_gpu.pool[best].bytes = 0;
    g_gpu.pool[best].tick = 0;
    return 1;
}

static int free_pool_drain_all(void) {
    int any = 0;
    while (free_pool_drain_one()) any = 1;
    return any;
}

static void res_evict_entry(int idx) {
    if (idx < 0 || idx >= VN_GPU_RES_MAX || !g_gpu.res[idx].valid) return;
    if (g_gpu.res[idx].dev_ptr) {
        vn_gpu_free(g_gpu.res[idx].dev_ptr, g_gpu.res[idx].bytes);
    }
    memset(&g_gpu.res[idx], 0, sizeof(g_gpu.res[idx]));
}

static int res_evict_lru(const void *protect_host) {
    int best = -1;
    uint64_t best_tick = UINT64_MAX;
    for (int i = 0; i < VN_GPU_RES_MAX; i++) {
        if (!g_gpu.res[i].valid) continue;
        if (g_gpu.res[i].host_ptr == protect_host) continue;
        if (g_gpu.res[i].pin_cnt > 0) continue;
        /* Never evict active in-tile or device-only buffers while a tile/kernel holds raw device pointers */
        if (g_gpu.in_tile && (g_gpu.res[i].tile_owned || g_gpu.res[i].device_only)) continue;
        uint64_t score = g_gpu.res[i].lru_tick + (g_gpu.res[i].device_only ? (1ULL << 62) : 0ULL);
        if (score < best_tick) {
            best_tick = score;
            best = i;
        }
    }
    if (best >= 0) {
        res_evict_entry(best);
        return 1;
    }
    return 0;
}

extern "C" int vn_gpu_available(void) {
    int count = 0;
    if (cudaGetDeviceCount(&count) != cudaSuccess || count < 1) return 0;
    return 1;
}

static void gpu_refresh_device_budget(void) {
    size_t free_b = 0, total_b = 0;
    if (cudaMemGetInfo(&free_b, &total_b) != cudaSuccess) return;
    size_t avail = (free_b > VN_GPU_HEADROOM_BYTES) ? (free_b - VN_GPU_HEADROOM_BYTES) : 0;
    if (avail >= (64ULL << 20)) g_gpu.budget_bytes = avail;
}

static size_t gpu_effective_budget(void) {
    size_t bud = g_gpu.budget_bytes;
    const char *env = getenv("VERNIER_GPU_BUDGET_MB");
    if (env && env[0] != '\0') {
        char *end = NULL;
        unsigned long long mb = strtoull(env, &end, 10);
        if (end != env && mb > 0) {
            size_t cap = (size_t)mb * (1024ULL * 1024ULL);
            if (cap < bud) bud = cap;
        }
    }
    return bud;
}

extern "C" void vn_gpu_exec_cleanup(void); /* gpu_exec.cu */

static pid_t g_atexit_pid = 0;

static void gpu_atexit_release(void) {
    /* forked children inherit the handler but not a usable CUDA context: only the initialising process releases */
    if (!g_gpu.initialized || getpid() != g_atexit_pid) return;
    vn_gpu_exec_cleanup();
    vn_gpu_shutdown();
}

extern "C" vn_status vn_gpu_ensure_init(void) {
    if (g_gpu.initialized) return VN_OK;
    int count = 0;
    cudaError_t ce = cudaGetDeviceCount(&count);
    if (ce != cudaSuccess || count < 1) {
        if (ce != cudaSuccess) return vn_gpu_report_cuda_err("vn_gpu_ensure_init/cudaGetDeviceCount", (int)ce, VN_EBACKEND);
        vn_x_set_error("vn_gpu_ensure_init: no CUDA devices found");
        return VN_EBACKEND;
    }
    ce = cudaSetDevice(0);
    if (ce != cudaSuccess) return vn_gpu_report_cuda_err("vn_gpu_ensure_init/cudaSetDevice", (int)ce, VN_EBACKEND);

    size_t free_b = 0, total_b = 0;
    ce = cudaMemGetInfo(&free_b, &total_b);
    if (ce != cudaSuccess) return vn_gpu_report_cuda_err("vn_gpu_ensure_init/cudaMemGetInfo", (int)ce, VN_EBACKEND);
    size_t avail = (free_b > VN_GPU_HEADROOM_BYTES) ? (free_b - VN_GPU_HEADROOM_BYTES) : 0;
    if (avail < (64ULL << 20)) {
        vn_x_set_error("vn_gpu_ensure_init: insufficient free VRAM (free=%.1f MiB)", free_b / (1024.0 * 1024.0));
        return VN_ENOMEM;
    }

    ce = cudaStreamCreateWithFlags(&g_gpu.stream_compute, cudaStreamNonBlocking);
    if (ce != cudaSuccess) return vn_gpu_report_cuda_err("vn_gpu_ensure_init/stream_compute", (int)ce, VN_EBACKEND);
    ce = cudaStreamCreateWithFlags(&g_gpu.stream_xfer, cudaStreamNonBlocking);
    if (ce != cudaSuccess) {
        cudaStreamDestroy(g_gpu.stream_compute);
        g_gpu.stream_compute = NULL;
        return vn_gpu_report_cuda_err("vn_gpu_ensure_init/stream_xfer", (int)ce, VN_EBACKEND);
    }
    ce = cudaEventCreateWithFlags(&g_gpu.ev_fft_setup, cudaEventDisableTiming);
    if (ce != cudaSuccess) {
        cudaStreamDestroy(g_gpu.stream_compute);
        cudaStreamDestroy(g_gpu.stream_xfer);
        g_gpu.stream_compute = g_gpu.stream_xfer = NULL;
        return vn_gpu_report_cuda_err("vn_gpu_ensure_init/ev_fft_setup", (int)ce, VN_EBACKEND);
    }
    g_gpu.device_id = 0;
    int sm_cnt = 30;
    if (cudaDeviceGetAttribute(&sm_cnt, cudaDevAttrMultiProcessorCount, g_gpu.device_id) != cudaSuccess || sm_cnt < 1)
        sm_cnt = 30;
    g_gpu.sm_count = sm_cnt;
    g_gpu.budget_bytes = avail;
    g_gpu.used_bytes = 0;
    g_gpu.peak_bytes = 0;
    g_gpu.initialized = 1;
    /* Release the process-lifetime caches (pinned staging, exec slots, scratch, pools, cuFFT plans) at exit so
     * leak checkers stay quiet. Registered after the CUDA runtime initialised, so it runs before the runtime's own
     * teardown (atexit is LIFO). */
    static int atexit_done = 0;
    if (!__atomic_exchange_n(&atexit_done, 1, __ATOMIC_ACQ_REL)) {
        g_atexit_pid = getpid();
        (void)atexit(gpu_atexit_release);
    }
    return VN_OK;
}

extern "C" int vn_gpu_sm_count(void) {
    if (!g_gpu.initialized && vn_gpu_ensure_init() != VN_OK) return 30;
    return g_gpu.sm_count > 0 ? g_gpu.sm_count : 30;
}

extern "C" void vn_gpu_shutdown(void) {
    if (!g_gpu.initialized) return;
    cudaDeviceSynchronize();
    for (int i = 0; i < VN_GPU_RES_MAX; i++) res_evict_entry(i);
    for (int i = 0; i < VN_GPU_SCRATCH_MAX; i++) {
        if (g_gpu.scratch[i].dev_ptr) {
            vn_gpu_free(g_gpu.scratch[i].dev_ptr, g_gpu.scratch[i].cap_bytes);
            g_gpu.scratch[i].dev_ptr = NULL;
            g_gpu.scratch[i].cap_bytes = 0;
        }
    }
    for (int i = 0; i < VN_GPU_CUFFT_CACHE_MAX; i++) {
        if (g_gpu.fft[i].valid) {
            cufftDestroy(g_gpu.fft[i].plan);
            g_gpu.fft[i].valid = 0;
        }
    }
    if (g_gpu.cufft_ws) {
        vn_gpu_free(g_gpu.cufft_ws, g_gpu.cufft_ws_bytes);
        g_gpu.cufft_ws = NULL;
        g_gpu.cufft_ws_bytes = 0;
    }
    free_pool_drain_all();
    if (g_gpu.staging_host) {
        cudaFreeHost(g_gpu.staging_host);
        g_gpu.staging_host = NULL;
        g_gpu.staging_bytes = 0;
    }
    if (g_gpu.staging_host && g_gpu.staging_bytes > (16ULL << 20)) {
        cudaFreeHost(g_gpu.staging_host);
        g_gpu.staging_host = NULL;
        g_gpu.staging_bytes = 0;
    }
    vn_gpu_coh_segcomb_invalidate_cache();
    vn_gpu_incoh_direct_invalidate_cache();
    vn_gpu_prep_invalidate_cache();
    vn_gpu_zoom_invalidate_cache();
    if (g_gpu.stream_compute) cudaStreamDestroy(g_gpu.stream_compute);
    if (g_gpu.stream_xfer) cudaStreamDestroy(g_gpu.stream_xfer);
    if (g_gpu.ev_fft_setup) cudaEventDestroy(g_gpu.ev_fft_setup);
    memset(&g_gpu, 0, sizeof(g_gpu));
}

extern "C" void vn_gpu_set_resident_mode(int on) { g_gpu.resident_mode = on ? 1 : 0; }
extern "C" int vn_gpu_is_resident_mode(void) { return g_gpu.resident_mode; }

extern "C" void vn_gpu_tile_begin(void) {
    if (vn_gpu_ensure_init() != VN_OK) return;
    if (g_gpu.used_bytes == 0 && g_gpu.pool_bytes == 0) gpu_refresh_device_budget();
    g_gpu.in_tile = 1;
    g_gpu.peak_bytes = g_gpu.used_bytes;
}

extern "C" void vn_gpu_tile_end(void) {
    if (!g_gpu.initialized) return;
    cudaStreamSynchronize(g_gpu.stream_compute);
    cudaStreamSynchronize(g_gpu.stream_xfer);
    for (int i = 0; i < VN_GPU_RES_MAX; i++) {
        if (g_gpu.res[i].valid) res_evict_entry(i);
    }
    /* Release scratch, large cuFFT workspace/plans, free-pool, and module caches between runs so CUDA unmaps
     * large VA regions cleanly under 16 GB RLIMIT_AS. */
    for (int i = 0; i < VN_GPU_SCRATCH_MAX; i++) {
        if (g_gpu.scratch[i].dev_ptr) {
            vn_gpu_free(g_gpu.scratch[i].dev_ptr, g_gpu.scratch[i].cap_bytes);
            g_gpu.scratch[i].dev_ptr = NULL;
            g_gpu.scratch[i].cap_bytes = 0;
        }
    }
    const size_t eff_budget = gpu_effective_budget();
    const int high_vram = (eff_budget >= (8ULL << 30)) ? 1 : 0;
    if (!high_vram) {
        if (g_gpu.cufft_ws) {
            vn_gpu_free(g_gpu.cufft_ws, g_gpu.cufft_ws_bytes);
            g_gpu.cufft_ws = NULL;
            g_gpu.cufft_ws_bytes = 0;
            for (int i = 0; i < VN_GPU_CUFFT_CACHE_MAX; i++) g_gpu.fft[i].bound_ws = NULL;
        }
        free_pool_drain_all();
        for (int i = 0; i < VN_GPU_CUFFT_CACHE_MAX; i++) {
            if (g_gpu.fft[i].valid && g_gpu.fft[i].work_bytes > (32ULL << 20)) {
                cufftDestroy(g_gpu.fft[i].plan);
                g_gpu.fft[i].valid = 0;
            }
        }
        if (g_gpu.staging_host && g_gpu.staging_bytes > (16ULL << 20)) {
            cudaFreeHost(g_gpu.staging_host);
            g_gpu.staging_host = NULL;
            g_gpu.staging_bytes = 0;
        }
    }
    vn_gpu_coh_segcomb_invalidate_cache();
    vn_gpu_incoh_direct_invalidate_cache();
    vn_gpu_prep_invalidate_cache();
    vn_gpu_zoom_invalidate_cache();
    g_gpu.in_tile = 0;
}

extern "C" size_t vn_gpu_vram_used(void) { return g_gpu.used_bytes; }
extern "C" size_t vn_gpu_vram_peak(void) { return g_gpu.peak_bytes; }
extern "C" size_t vn_gpu_slab_cap_high(void) {
    static size_t cap = 0;
    if (cap == 0) {
        size_t v = 64ULL << 20;
        const char *e = getenv("VERNIER_GPU_SLAB_MB");
        if (e && *e) {
            long mb = strtol(e, NULL, 10);
            if (mb >= 8 && mb <= 4096) v = (size_t)mb << 20;
        }
        cap = v;
    }
    return cap;
}

extern "C" size_t vn_gpu_vram_budget(void) {
    if (!g_gpu.initialized && vn_gpu_ensure_init() != VN_OK) return 0;
    if (g_gpu.used_bytes == 0 && g_gpu.pool_bytes == 0) gpu_refresh_device_budget();
    return gpu_effective_budget();
}

/* Last-resort VRAM/VA reclamation: release cached cuFFT plans & shared cuFFT workspace (rebuilt lazily). */
static int cufft_evict_all(void) {
    int freed = 0;
    if (g_gpu.cufft_ws) {
        cudaStreamSynchronize(g_gpu.stream_compute);
        vn_gpu_free(g_gpu.cufft_ws, g_gpu.cufft_ws_bytes);
        g_gpu.cufft_ws = NULL;
        g_gpu.cufft_ws_bytes = 0;
        for (int i = 0; i < VN_GPU_CUFFT_CACHE_MAX; i++) g_gpu.fft[i].bound_ws = NULL;
        freed = 1;
    }
    for (int i = 0; i < VN_GPU_CUFFT_CACHE_MAX; i++) {
        if (g_gpu.fft[i].valid) {
            if (!freed) cudaStreamSynchronize(g_gpu.stream_compute);
            cufftDestroy(g_gpu.fft[i].plan);
            g_gpu.fft[i].valid = 0;
            freed = 1;
        }
    }
    /* Note: NEVER free g_gpu.staging_host here! Callers (fstat_seg, spectra_pow, incoh_tree) hold
     * live pointers into g_gpu.staging_host across vn_gpu_alloc / vn_gpu_cufft_plan_get calls.
     * Staging memory is reclaimed only at vn_gpu_tile_end() / vn_gpu_shutdown(). */
    return freed;
}

extern "C" vn_status vn_gpu_alloc(size_t bytes, void **dev_ptr) {
    if (!dev_ptr) return VN_EINVAL;
    *dev_ptr = NULL;
    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    if (bytes == 0) bytes = 256;

    /* Fast exact-size reuse from per-run free-pool (eliminates repeated multi-GB cudaMalloc/VA churn across tiles!) */
    for (int i = 0; i < VN_GPU_POOL_MAX; i++) {
        if (g_gpu.pool[i].dev_ptr && g_gpu.pool[i].bytes == bytes) {
            void *p = g_gpu.pool[i].dev_ptr;
            g_gpu.pool[i].dev_ptr = NULL;
            g_gpu.pool[i].bytes = 0;
            g_gpu.pool[i].tick = 0;
            if (g_gpu.pool_bytes >= bytes) g_gpu.pool_bytes -= bytes;
            else g_gpu.pool_bytes = 0;
            g_gpu.used_bytes += bytes;
            if (g_gpu.used_bytes > g_gpu.peak_bytes) g_gpu.peak_bytes = g_gpu.used_bytes;
            *dev_ptr = p;
            return VN_OK;
        }
    }

    /* Evict pooled buffers, cached read-only entries, and idle cuFFT plans/ws to stay under active VRAM budget */
    const size_t eff_budget = gpu_effective_budget();
    while (g_gpu.used_bytes + g_gpu.pool_bytes + bytes > eff_budget) {
        if (free_pool_drain_one()) continue;
        if (!res_evict_lru(NULL)) {
            if (!cufft_evict_all()) {
                if (getenv("VN_GPU_DEBUG"))
                    fprintf(stderr, "[vn_gpu_alloc] budget fail: used=%.1fM pool=%.1fM req=%.1fM bud=%.1fM\n",
                            g_gpu.used_bytes / 1e6, g_gpu.pool_bytes / 1e6, bytes / 1e6, eff_budget / 1e6);
                return VN_ENOMEM;
            }
        }
    }

    /* Live cudaMemGetInfo headroom guard so desktop VRAM is never touched */
    size_t free_b = 0, total_b = 0;
    cudaError_t ce_info = cudaMemGetInfo(&free_b, &total_b);
    if (ce_info != cudaSuccess) return vn_gpu_report_cuda_err("vn_gpu_alloc/cudaMemGetInfo", (int)ce_info, VN_EBACKEND);
    while (free_b < bytes + VN_GPU_HEADROOM_BYTES) {
        if (!free_pool_drain_one()) {
            if (!res_evict_lru(NULL)) {
                if (!cufft_evict_all()) {
                    if (getenv("VN_GPU_DEBUG"))
                        fprintf(stderr, "[vn_gpu_alloc] headroom fail: free=%.1fM req=%.1fM head=%.1fM used=%.1fM\n",
                                free_b / 1e6, bytes / 1e6, VN_GPU_HEADROOM_BYTES / 1e6, g_gpu.used_bytes / 1e6);
                    vn_x_set_error("vn_gpu_alloc: headroom limit reached (free=%.1f MiB, req=%.1f MiB)",
                                   free_b / (1024.0 * 1024.0), bytes / (1024.0 * 1024.0));
                    return VN_ENOMEM;
                }
            }
        }
        ce_info = cudaMemGetInfo(&free_b, &total_b);
        if (ce_info != cudaSuccess) return vn_gpu_report_cuda_err("vn_gpu_alloc/cudaMemGetInfo", (int)ce_info, VN_EBACKEND);
    }

    void *p = NULL;
    cudaError_t ce = cudaMalloc(&p, bytes);
    if (ce != cudaSuccess) {
        /* Clear sticky cudaErrorMemoryAllocation BEFORE eviction/retry so a successful retry
         * never leaves a stale error for a downstream cudaGetLastError() check! */
        (void)cudaGetLastError();
        /* Try evicting free-pool, inactive cache entries & idle cuFFT plans/ws on fragmentation/VA pressure */
        int evicted = free_pool_drain_all();
        while (res_evict_lru(NULL)) evicted = 1;
        if (cufft_evict_all()) evicted = 1;
        if (evicted) ce = cudaMalloc(&p, bytes);
        if (ce != cudaSuccess) {
            if (getenv("VN_GPU_DEBUG"))
                fprintf(stderr, "[vn_gpu_alloc] cudaMalloc fail: ce=%d (%s) req=%.1fM free=%.1fM used=%.1fM\n",
                        (int)ce, cudaGetErrorString(ce), bytes / 1e6, free_b / 1e6, g_gpu.used_bytes / 1e6);
            (void)cudaGetLastError();
            return vn_gpu_report_cuda_err("vn_gpu_alloc/cudaMalloc", (int)ce, VN_ENOMEM);
        }
    }
    g_gpu.used_bytes += bytes;
    if (g_gpu.used_bytes > g_gpu.peak_bytes) g_gpu.peak_bytes = g_gpu.used_bytes;
    *dev_ptr = p;
    return VN_OK;
}

extern "C" void vn_gpu_free(void *dev_ptr, size_t bytes) {
    if (!dev_ptr) return;
    if (bytes == 0) bytes = 256;
    if (g_gpu.used_bytes >= bytes) g_gpu.used_bytes -= bytes;
    else g_gpu.used_bytes = 0;

    /* Keep buffers in exact-size free-pool to avoid repeated multi-GB cudaMalloc/cudaFree churn across tiles.
     * On tight 4 GB cards cap pool at 256 MiB; on high-VRAM GPUs (>= 8 GiB) allow up to min(budget/2, 16 GiB). */
    const size_t eff_budget = gpu_effective_budget();
    const size_t pool_cap = (eff_budget >= (8ULL << 30))
        ? ((eff_budget / 2 < (16ULL << 30)) ? (eff_budget / 2) : (16ULL << 30))
        : (256ULL << 20);
    const size_t pool_min = (eff_budget >= (8ULL << 30)) ? (64ULL << 10) : (4ULL << 20);
    if (g_gpu.in_tile && bytes >= pool_min && (g_gpu.pool_bytes + bytes) <= pool_cap) {
        for (int i = 0; i < VN_GPU_POOL_MAX; i++) {
            if (!g_gpu.pool[i].dev_ptr) {
                cudaStreamSynchronize(g_gpu.stream_compute);
                cudaStreamSynchronize(g_gpu.stream_xfer);
                g_gpu.pool[i].dev_ptr = dev_ptr;
                g_gpu.pool[i].bytes = bytes;
                g_gpu.pool[i].tick = ++g_gpu.tick;
                g_gpu.pool_bytes += bytes;
                return;
            }
        }
    }
    cudaStreamSynchronize(g_gpu.stream_compute);
    cudaStreamSynchronize(g_gpu.stream_xfer);
    cudaFree(dev_ptr);
}

extern "C" void vn_gpu_scratch_release_slot(int slot) {
    if (!g_gpu.initialized || slot < 0 || slot >= VN_GPU_SCRATCH_MAX) return;
    if (g_gpu.scratch[slot].dev_ptr) {
        cudaStreamSynchronize(g_gpu.stream_compute);
        cudaStreamSynchronize(g_gpu.stream_xfer);
        vn_gpu_free(g_gpu.scratch[slot].dev_ptr, g_gpu.scratch[slot].cap_bytes);
        g_gpu.scratch[slot].dev_ptr = NULL;
        g_gpu.scratch[slot].cap_bytes = 0;
    }
}

extern "C" void vn_gpu_scratch_release_all(void) {
    if (!g_gpu.initialized) return;
    cudaStreamSynchronize(g_gpu.stream_compute);
    cudaStreamSynchronize(g_gpu.stream_xfer);
    for (int i = 0; i < VN_GPU_SCRATCH_MAX; i++) {
        if (g_gpu.scratch[i].dev_ptr) {
            vn_gpu_free(g_gpu.scratch[i].dev_ptr, g_gpu.scratch[i].cap_bytes);
            g_gpu.scratch[i].dev_ptr = NULL;
            g_gpu.scratch[i].cap_bytes = 0;
        }
    }
    free_pool_drain_all();
}

extern "C" vn_status vn_gpu_scratch_get(int slot, size_t bytes, void **dev_ptr) {
    if (!dev_ptr || slot < 0 || slot >= VN_GPU_SCRATCH_MAX) return VN_EINVAL;
    *dev_ptr = NULL;
    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    if (bytes == 0) bytes = 256;
    vn_gpu_fuzz_point(4u); vn_gpu_fuzz_point(8u);
    if (g_gpu.scratch[slot].dev_ptr && g_gpu.scratch[slot].cap_bytes >= bytes) {
        *dev_ptr = g_gpu.scratch[slot].dev_ptr;
        return VN_OK;
    }
    if (g_gpu.scratch[slot].dev_ptr) {
        cudaStreamSynchronize(g_gpu.stream_compute);
        cudaStreamSynchronize(g_gpu.stream_xfer);
        vn_gpu_free(g_gpu.scratch[slot].dev_ptr, g_gpu.scratch[slot].cap_bytes);
        g_gpu.scratch[slot].dev_ptr = NULL;
        g_gpu.scratch[slot].cap_bytes = 0;
    }
    void *p = NULL;
    st = vn_gpu_alloc(bytes, &p);
    if (st != VN_OK) return st;
    g_gpu.scratch[slot].dev_ptr = p;
    g_gpu.scratch[slot].cap_bytes = bytes;
    g_gpu.scratch[slot].gen = ++g_scratch_gen_ctr;
    *dev_ptr = p;
    return VN_OK;
}

extern "C" uint64_t vn_gpu_scratch_gen(int slot) {
    if (slot < 0 || slot >= VN_GPU_SCRATCH_MAX || !g_gpu.scratch[slot].dev_ptr) return 0;
    return g_gpu.scratch[slot].gen;
}

extern "C" void *vn_gpu_stream_compute(void) {
    if (vn_gpu_ensure_init() != VN_OK) return NULL;
    return (void *)g_gpu.stream_compute;
}

extern "C" void *vn_gpu_stream_xfer(void) {
    if (vn_gpu_ensure_init() != VN_OK) return NULL;
    return (void *)g_gpu.stream_xfer;
}

extern "C" vn_status vn_gpu_sync(void) {
    if (!g_gpu.initialized) return VN_OK;
    cudaError_t e1 = cudaStreamSynchronize(g_gpu.stream_compute);
    cudaError_t e2 = cudaStreamSynchronize(g_gpu.stream_xfer);
    if (e1 != cudaSuccess) return vn_gpu_report_cuda_err("vn_gpu_sync/stream_compute", (int)e1, VN_EINTERNAL);
    if (e2 != cudaSuccess) return vn_gpu_report_cuda_err("vn_gpu_sync/stream_xfer", (int)e2, VN_EINTERNAL);
    return VN_OK;
}

extern "C" void *vn_gpu_staging_get(size_t bytes) {
    if (vn_gpu_ensure_init() != VN_OK) return NULL;
    const size_t max_stage = 96ULL << 20;
    if (bytes > max_stage) return NULL;
    if (bytes <= g_gpu.staging_bytes && g_gpu.staging_host) {
        vn_gpu_fuzz_point(1u); vn_gpu_fuzz_point(2u);
        return g_gpu.staging_host;
    }
    size_t want = bytes < (4ULL << 20) ? (4ULL << 20) : bytes;
    if (want > max_stage) want = max_stage;
    if (g_gpu.staging_host) {
        cudaStreamSynchronize(g_gpu.stream_compute);
        cudaStreamSynchronize(g_gpu.stream_xfer);
        cudaFreeHost(g_gpu.staging_host);
        g_gpu.staging_host = NULL;
        g_gpu.staging_bytes = 0;
    }
    cudaError_t ce_pin = cudaHostAlloc(&g_gpu.staging_host, want, cudaHostAllocDefault);
    if (ce_pin != cudaSuccess) {
        (void)cudaGetLastError();
        if (free_pool_drain_all() || cufft_evict_all()) {
            ce_pin = cudaHostAlloc(&g_gpu.staging_host, want, cudaHostAllocDefault);
            if (ce_pin == cudaSuccess) {
                g_gpu.staging_bytes = want;
                return g_gpu.staging_host;
            }
            (void)cudaGetLastError();
        }
        (void)vn_gpu_report_cuda_err("vn_gpu_staging_get/cudaHostAlloc", (int)ce_pin, VN_ENOMEM);
        return NULL;
    }
    g_gpu.staging_bytes = want;
    return g_gpu.staging_host;
}

/* ---- VN_GPU_FUZZ: test-only GPU delay injection ------------------------------------------------------------------
 * VN_GPU_FUZZ="US[,MASK[,SEED]]" enqueues a spin kernel of 0..US microseconds (pseudo-random) on a stream at buffer
 * hand-out points, so the device lags the host and any missing host/stream ordering on reused buffers turns into a
 * visible corruption. MASK bits: 1 compute@staging_get, 2 xfer@staging_get, 4 compute@scratch_get,
 * 8 xfer@scratch_get, 16 compute@res_get/alloc_out, 64 destroy all cached cuFFT plans + workspace before every plan
 * lookup (plan churn; provokes the cuFFT illegal-address fault), 128 full-US spin on the LEGACY default stream right after a
 * new cuFFT plan is made (tests that stream_compute is ordered after plan-creation work). Unset (default): no effect
 * beyond one cached getenv. */
__global__ void k_vn_fuzz_spin(long long cycles) {
    long long t0 = clock64();
    while (clock64() - t0 < cycles) { }
}

static int g_fuzz_init = 0;
static unsigned g_fuzz_us = 0, g_fuzz_mask = 0;
static uint64_t g_fuzz_rng = 0x9E3779B97F4A7C15ULL;

static void vn_gpu_fuzz_point(unsigned bit) {
    if (!g_fuzz_init) {
        g_fuzz_init = 1;
        const char *e = getenv("VN_GPU_FUZZ");
        if (e && *e) {
            unsigned us = 0, mask = 31;
            unsigned long long seed = 0;
            int n = sscanf(e, "%u,%u,%llu", &us, &mask, &seed);
            if (n >= 1) { g_fuzz_us = us; g_fuzz_mask = (n >= 2) ? mask : 31u; }
            if (n >= 3) g_fuzz_rng ^= (uint64_t)seed * 0xD1B54A32D192ED03ULL;
        }
    }
    if (!g_fuzz_us || !(g_fuzz_mask & bit) || !g_gpu.initialized) return;
    if (bit == 64u) { (void)cufft_evict_all(); return; }
    g_fuzz_rng ^= g_fuzz_rng << 13; g_fuzz_rng ^= g_fuzz_rng >> 7; g_fuzz_rng ^= g_fuzz_rng << 17;
    long long us = (bit == 128u) ? (long long)g_fuzz_us : (long long)(g_fuzz_rng % (uint64_t)(g_fuzz_us + 1));
    cudaStream_t s = (bit == 128u) ? cudaStreamLegacy : (bit & (2u | 8u)) ? g_gpu.stream_xfer : g_gpu.stream_compute;
    k_vn_fuzz_spin<<<1, 1, 0, s>>>(us * 2500LL);   /* ~2.5 GHz SM clock: approximate, only the order matters */
}

/* ---- residency cache -------------------------------------------------------------------------------------------- */
static int res_find_slot(const void *host_ptr) {
    for (int i = 0; i < VN_GPU_RES_MAX; i++) {
        if (g_gpu.res[i].valid && g_gpu.res[i].host_ptr == host_ptr) return i;
    }
    return -1;
}

static int res_alloc_slot(const void *protect_host) {
    for (int i = 0; i < VN_GPU_RES_MAX; i++) {
        if (!g_gpu.res[i].valid) return i;
    }
    if (res_evict_lru(protect_host)) {
        for (int i = 0; i < VN_GPU_RES_MAX; i++) {
            if (!g_gpu.res[i].valid) return i;
        }
    }
    return -1;
}

extern "C" void *vn_gpu_res_find(const void *host_ptr, size_t bytes) {
    if (!g_gpu.initialized || !host_ptr || bytes == 0) return NULL;
    int idx = res_find_slot(host_ptr);
    if (idx < 0) return NULL;
    vn_gpu_res_entry *e = &g_gpu.res[idx];
    if (e->bytes != bytes) return NULL;
    if (!e->device_only) {
        uint64_t h = hash_host_sample(host_ptr, bytes);
        if (h != e->host_hash) return NULL;
    }
    e->lru_tick = ++g_gpu.tick;
    return e->dev_ptr;
}

extern "C" uint64_t vn_gpu_res_gen(const void *host_ptr) {
    if (!g_gpu.initialized || !host_ptr) return 0;
    int idx = res_find_slot(host_ptr);
    return (idx >= 0) ? g_gpu.res[idx].gen : 0;
}

extern "C" void vn_gpu_res_set_pin(const void *host_ptr, int delta) {
    if (!g_gpu.initialized || !host_ptr || delta == 0) return;
    int idx = res_find_slot(host_ptr);
    if (idx < 0) return;
    g_gpu.res[idx].pin_cnt += delta;
    if (g_gpu.res[idx].pin_cnt < 0) g_gpu.res[idx].pin_cnt = 0;
}

extern "C" void vn_gpu_res_invalidate(const void *host_ptr) {
    if (!g_gpu.initialized || !host_ptr) return;
    int idx = res_find_slot(host_ptr);
    if (idx >= 0) res_evict_entry(idx);
    const void *fp16_alias = (const void *)((uintptr_t)host_ptr | (uintptr_t)1u);
    int idx2 = res_find_slot(fp16_alias);
    if (idx2 >= 0) res_evict_entry(idx2);
}

static vn_status gpu_res_get_ro_impl(const void *host_ptr, size_t bytes, int use_full_hash, void **dev_ptr_out) {
    if (!host_ptr || !dev_ptr_out) return VN_EINVAL;
    *dev_ptr_out = NULL;
    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;

    vn_gpu_fuzz_point(16u);
    int idx = res_find_slot(host_ptr);
    if (idx >= 0) {
        vn_gpu_res_entry *e = &g_gpu.res[idx];
        if (e->bytes == bytes) {
            if (e->device_only) {
                /* Produced on GPU directly in resident mode: already fresh on device! */
                e->lru_tick = ++g_gpu.tick;
                *dev_ptr_out = e->dev_ptr;
                return VN_OK;
            }
            uint64_t h = use_full_hash ? hash_host_full(host_ptr, bytes) : hash_host_sample(host_ptr, bytes);
            if ((!use_full_hash || e->full_hash) && h == e->host_hash) {
                e->lru_tick = ++g_gpu.tick;
                *dev_ptr_out = e->dev_ptr;
                return VN_OK;
            }
            /* Content changed (or upgraded to full hash): re-upload into same device buffer and bump gen! */
            cudaError_t ce_h2d = cudaMemcpyAsync(e->dev_ptr, host_ptr, bytes, cudaMemcpyHostToDevice, g_gpu.stream_compute);
            if (ce_h2d != cudaSuccess)
                return vn_gpu_report_cuda_err("gpu_res_get_ro/cudaMemcpyAsync_update", (int)ce_h2d, VN_EINTERNAL);
            e->host_hash = h;
            e->full_hash = use_full_hash ? 1 : 0;
            e->gen = ++g_gpu.res_gen;
            e->lru_tick = ++g_gpu.tick;
            *dev_ptr_out = e->dev_ptr;
            return VN_OK;
        }
        res_evict_entry(idx);
    }

    void *dp = NULL;
    st = vn_gpu_alloc(bytes, &dp);
    if (st != VN_OK) return st;

    cudaError_t ce_up = cudaMemcpyAsync(dp, host_ptr, bytes, cudaMemcpyHostToDevice, g_gpu.stream_compute);
    if (ce_up != cudaSuccess) {
        vn_gpu_free(dp, bytes);
        return vn_gpu_report_cuda_err("gpu_res_get_ro/cudaMemcpyAsync_new", (int)ce_up, VN_EINTERNAL);
    }

    int slot = res_alloc_slot(host_ptr);
    if (slot < 0) {
        vn_gpu_free(dp, bytes);
        return VN_ENOMEM;
    }
    g_gpu.res[slot].host_ptr = host_ptr;
    g_gpu.res[slot].dev_ptr = dp;
    g_gpu.res[slot].bytes = bytes;
    g_gpu.res[slot].host_hash = use_full_hash ? hash_host_full(host_ptr, bytes) : hash_host_sample(host_ptr, bytes);
    g_gpu.res[slot].lru_tick = ++g_gpu.tick;
    g_gpu.res[slot].gen = ++g_gpu.res_gen;
    g_gpu.res[slot].valid = 1;
    g_gpu.res[slot].device_only = 0;
    g_gpu.res[slot].tile_owned = g_gpu.in_tile;
    g_gpu.res[slot].is_fp16 = 0;
    g_gpu.res[slot].full_hash = use_full_hash ? 1 : 0;
    g_gpu.res[slot].pin_cnt = 0;
    g_gpu.res[slot].n_elems = 0;
    g_gpu.res[slot].fp16_centre = 0.0f;
    *dev_ptr_out = dp;
    return VN_OK;
}

extern "C" vn_status vn_gpu_res_get_ro(const void *host_ptr, size_t bytes, void **dev_ptr_out) {
    return gpu_res_get_ro_impl(host_ptr, bytes, 0, dev_ptr_out);
}

extern "C" vn_status vn_gpu_res_get_ro_fullhash(const void *host_ptr, size_t bytes, void **dev_ptr_out) {
    return gpu_res_get_ro_impl(host_ptr, bytes, 1, dev_ptr_out);
}

extern "C" vn_status vn_gpu_res_alloc_out(const void *host_ptr, size_t bytes, void **dev_ptr_out) {
    if (!host_ptr || !dev_ptr_out) return VN_EINVAL;
    *dev_ptr_out = NULL;
    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;

    const void *fp16_alias = (const void *)((uintptr_t)host_ptr | (uintptr_t)1u);
    int idx2 = res_find_slot(fp16_alias);
    if (idx2 >= 0) res_evict_entry(idx2);

    int idx = res_find_slot(host_ptr);
    if (idx >= 0) {
        if (!g_gpu.res[idx].is_fp16 && g_gpu.res[idx].bytes == bytes) {
            g_gpu.res[idx].lru_tick = ++g_gpu.tick;
            g_gpu.res[idx].gen = ++g_gpu.res_gen;
            g_gpu.res[idx].full_hash = 0;
            *dev_ptr_out = g_gpu.res[idx].dev_ptr;
            return VN_OK;
        }
        res_evict_entry(idx);
    }

    void *dp = NULL;
    st = vn_gpu_alloc(bytes, &dp);
    if (st != VN_OK) return st;

    int slot = res_alloc_slot(host_ptr);
    if (slot < 0) {
        vn_gpu_free(dp, bytes);
        return VN_ENOMEM;
    }
    g_gpu.res[slot].host_ptr = host_ptr;
    g_gpu.res[slot].dev_ptr = dp;
    g_gpu.res[slot].bytes = bytes;
    g_gpu.res[slot].host_hash = 0;
    g_gpu.res[slot].lru_tick = ++g_gpu.tick;
    g_gpu.res[slot].gen = ++g_gpu.res_gen;
    g_gpu.res[slot].valid = 1;
    g_gpu.res[slot].device_only = 1;
    g_gpu.res[slot].tile_owned = g_gpu.in_tile;
    g_gpu.res[slot].is_fp16 = 0;
    g_gpu.res[slot].full_hash = 0;
    g_gpu.res[slot].pin_cnt = 0;
    g_gpu.res[slot].n_elems = 0;
    g_gpu.res[slot].fp16_centre = 0.0f;
    *dev_ptr_out = dp;
    return VN_OK;
}

extern "C" void vn_gpu_res_commit_out(const void *host_ptr, size_t bytes, void *dev_ptr, int synced_to_host) {
    if (!g_gpu.initialized || !host_ptr) return;
    int idx = res_find_slot(host_ptr);
    if (idx < 0 || g_gpu.res[idx].dev_ptr != dev_ptr) return;
    g_gpu.res[idx].device_only = synced_to_host ? 0 : 1;
    g_gpu.res[idx].host_hash = synced_to_host ? hash_host_sample(host_ptr, bytes) : 0;
    g_gpu.res[idx].full_hash = 0;
    g_gpu.res[idx].gen = ++g_gpu.res_gen;
    g_gpu.res[idx].lru_tick = ++g_gpu.tick;
}

/* ---- centred fp16 conversion & fill kernels (prec.h R4: 2F - 4 in __half) -------------------------------------- */
__global__ void k_f32_to_fp16_centred(const float *__restrict__ src, __half *__restrict__ dst,
                                      size_t n, float centre) {
    size_t i = (size_t)blockIdx.x * (size_t)blockDim.x + (size_t)threadIdx.x;
    if (i >= n) return;
    float v = src[i] - centre;
    if (v > VN_GPU_FP16_MAX) v = VN_GPU_FP16_MAX;
    else if (v < VN_GPU_FP16_MIN) v = VN_GPU_FP16_MIN;
    dst[i] = __float2half_rn(v);
}

__global__ void k_fp16_centred_to_f32(const __half *__restrict__ src, float *__restrict__ dst,
                                      size_t n, float centre) {
    size_t i = (size_t)blockIdx.x * (size_t)blockDim.x + (size_t)threadIdx.x;
    if (i >= n) return;
    dst[i] = __half2float(src[i]) + centre;
}

__global__ void k_fill_fp16_val(__half *__restrict__ dst, size_t n, __half val) {
    size_t i = (size_t)blockIdx.x * (size_t)blockDim.x + (size_t)threadIdx.x;
    if (i >= n) return;
    dst[i] = val;
}

extern "C" vn_status vn_gpu_fill_fp16(void *dev_fp16, size_t n_elems, float val) {
    if (!dev_fp16 || n_elems == 0) return VN_OK;
    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    if (val > VN_GPU_FP16_MAX) val = VN_GPU_FP16_MAX;
    else if (val < VN_GPU_FP16_MIN) val = VN_GPU_FP16_MIN;
    __half hv = __float2half_rn(val);
    const unsigned blk = 256;
    const size_t max_chunk = 1ULL << 28;
    for (size_t off = 0; off < n_elems; off += max_chunk) {
        size_t cnt = (off + max_chunk <= n_elems) ? max_chunk : (n_elems - off);
        unsigned grd = (unsigned)((cnt + blk - 1u) / blk);
        k_fill_fp16_val<<<grd, blk, 0, g_gpu.stream_compute>>>((__half *)dev_fp16 + off, cnt, hv);
    }
    cudaError_t ce_fill = cudaGetLastError();
    return (ce_fill == cudaSuccess) ? VN_OK
                                    : vn_gpu_report_cuda_err("vn_gpu_fill_fp16/k_fill_fp16_val", (int)ce_fill, VN_EINTERNAL);
}

extern "C" vn_status vn_gpu_res_dequant_to_host(void *host_ptr, const void *dev_fp16, size_t n_elems, float centre) {
    if (!host_ptr || !dev_fp16 || n_elems == 0) return VN_OK;
    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;

    const size_t chunk_elems = (n_elems < (16ULL << 20)) ? n_elems : (16ULL << 20); /* <= 64 MiB */
    size_t chunk_bytes = chunk_elems * sizeof(float);
    void *d_tmp = NULL;
    st = vn_gpu_alloc(chunk_bytes, &d_tmp);
    if (st != VN_OK) return st;

    const unsigned blk = 256;
    float *h_dst = (float *)host_ptr;
    const __half *d_src = (const __half *)dev_fp16;
    for (size_t off = 0; off < n_elems; off += chunk_elems) {
        size_t cnt = (off + chunk_elems <= n_elems) ? chunk_elems : (n_elems - off);
        unsigned grd = (unsigned)((cnt + blk - 1u) / blk);
        k_fp16_centred_to_f32<<<grd, blk, 0, g_gpu.stream_compute>>>(d_src + off, (float *)d_tmp, cnt, centre);
        cudaError_t ce = cudaMemcpyAsync(h_dst + off, d_tmp, cnt * sizeof(float), cudaMemcpyDeviceToHost,
                                         g_gpu.stream_compute);
        if (ce != cudaSuccess) {
            st = vn_gpu_report_cuda_err("vn_gpu_res_dequant_to_host/cudaMemcpyAsync", (int)ce, VN_EINTERNAL);
            break;
        }
        ce = cudaStreamSynchronize(g_gpu.stream_compute);
        if (ce != cudaSuccess) {
            st = vn_gpu_report_cuda_err("vn_gpu_res_dequant_to_host/cudaStreamSynchronize", (int)ce, VN_EINTERNAL);
            break;
        }
    }
    vn_gpu_free(d_tmp, chunk_bytes);
    return st;
}

extern "C" vn_status vn_gpu_res_alloc_out_fp16(const void *host_ptr, size_t n_elems, float centre, void **dev_ptr_out) {
    if (!host_ptr || !dev_ptr_out) return VN_EINVAL;
    *dev_ptr_out = NULL;
    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;

    size_t bytes = n_elems * sizeof(__half);
    /* Invalidate any stale fp16 companion alias for this host pointer */
    const void *fp16_alias = (const void *)((uintptr_t)host_ptr | (uintptr_t)1u);
    int idx2 = res_find_slot(fp16_alias);
    if (idx2 >= 0) res_evict_entry(idx2);

    int idx = res_find_slot(host_ptr);
    if (idx >= 0) {
        if (g_gpu.res[idx].is_fp16 && g_gpu.res[idx].bytes == bytes && g_gpu.res[idx].n_elems == n_elems) {
            g_gpu.res[idx].fp16_centre = centre;
            g_gpu.res[idx].lru_tick = ++g_gpu.tick;
            *dev_ptr_out = g_gpu.res[idx].dev_ptr;
            return VN_OK;
        }
        res_evict_entry(idx);
    }

    void *dp = NULL;
    st = vn_gpu_alloc(bytes, &dp);
    if (st != VN_OK) return st;

    int slot = res_alloc_slot(host_ptr);
    if (slot < 0) {
        vn_gpu_free(dp, bytes);
        return VN_ENOMEM;
    }
    g_gpu.res[slot].host_ptr = host_ptr;
    g_gpu.res[slot].dev_ptr = dp;
    g_gpu.res[slot].bytes = bytes;
    g_gpu.res[slot].n_elems = n_elems;
    g_gpu.res[slot].fp16_centre = centre;
    g_gpu.res[slot].host_hash = 0;
    g_gpu.res[slot].lru_tick = ++g_gpu.tick;
    g_gpu.res[slot].valid = 1;
    g_gpu.res[slot].device_only = 1;
    g_gpu.res[slot].tile_owned = g_gpu.in_tile;
    g_gpu.res[slot].is_fp16 = 1;
    *dev_ptr_out = dp;
    return VN_OK;
}

extern "C" void vn_gpu_res_commit_out_fp16(const void *host_ptr, size_t n_elems, float centre, void *dev_ptr,
                                           int synced_to_host) {
    if (!g_gpu.initialized || !host_ptr) return;
    int idx = res_find_slot(host_ptr);
    if (idx < 0 || g_gpu.res[idx].dev_ptr != dev_ptr) return;
    g_gpu.res[idx].is_fp16 = 1;
    g_gpu.res[idx].n_elems = n_elems;
    g_gpu.res[idx].fp16_centre = centre;
    g_gpu.res[idx].device_only = synced_to_host ? 0 : 1;
    g_gpu.res[idx].host_hash = synced_to_host ? hash_host_sample(host_ptr, n_elems * sizeof(float)) : 0;
    g_gpu.res[idx].lru_tick = ++g_gpu.tick;
}

extern "C" vn_status vn_gpu_res_get_ro_fp16(const void *host_ptr, size_t n_elems, float centre, void **dev_fp16_out,
                                            float *centre_out) {
    if (!host_ptr || !dev_fp16_out) return VN_EINVAL;
    *dev_fp16_out = NULL;
    if (centre_out) *centre_out = centre;
    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;

    const size_t f32_bytes = n_elems * sizeof(float);
    const size_t f16_bytes = n_elems * sizeof(__half);

    /* 1. Direct zero-copy hit if host_ptr itself was produced on GPU in centred fp16! */
    int idx = res_find_slot(host_ptr);
    if (idx >= 0 && g_gpu.res[idx].is_fp16 && g_gpu.res[idx].n_elems == n_elems) {
        vn_gpu_res_entry *e = &g_gpu.res[idx];
        if (e->device_only || hash_host_sample(host_ptr, f32_bytes) == e->host_hash) {
            e->lru_tick = ++g_gpu.tick;
            *dev_fp16_out = e->dev_ptr;
            if (centre_out) *centre_out = e->fp16_centre;
            return VN_OK;
        }
    }

    /* 2. Check cached fp16 companion slot keyed by (host_ptr | 1) for fp32/host inputs. */
    const void *fp16_alias = (const void *)((uintptr_t)host_ptr | (uintptr_t)1u);
    int aidx = res_find_slot(fp16_alias);
    int src_is_dev_f32 = (idx >= 0 && !g_gpu.res[idx].is_fp16 && g_gpu.res[idx].bytes == f32_bytes);
    uint64_t h_now = (src_is_dev_f32 && g_gpu.res[idx].device_only) ? 0ULL : hash_host_sample(host_ptr, f32_bytes);
    if (aidx >= 0 && g_gpu.res[aidx].is_fp16 && g_gpu.res[aidx].n_elems == n_elems &&
        g_gpu.res[aidx].fp16_centre == centre) {
        vn_gpu_res_entry *ae = &g_gpu.res[aidx];
        if ((src_is_dev_f32 && g_gpu.res[idx].device_only && ae->device_only) ||
            (!ae->device_only && ae->host_hash == h_now)) {
            ae->lru_tick = ++g_gpu.tick;
            *dev_fp16_out = ae->dev_ptr;
            if (centre_out) *centre_out = ae->fp16_centre;
            return VN_OK;
        }
        res_evict_entry(aidx);
    }

    /* 3. Allocate 2 B/elem fp16 device buffer and populate from GPU fp32 or chunked host float*. */
    void *d_fp16 = NULL;
    st = vn_gpu_alloc(f16_bytes, &d_fp16);
    if (st != VN_OK) return st;

    const unsigned blk = 256;
    if (src_is_dev_f32 && (g_gpu.res[idx].device_only || g_gpu.res[idx].host_hash == h_now)) {
        const float *d_src = (const float *)g_gpu.res[idx].dev_ptr;
        const size_t max_chunk = 1ULL << 28;
        for (size_t off = 0; off < n_elems; off += max_chunk) {
            size_t cnt = (off + max_chunk <= n_elems) ? max_chunk : (n_elems - off);
            unsigned grd = (unsigned)((cnt + blk - 1u) / blk);
            k_f32_to_fp16_centred<<<grd, blk, 0, g_gpu.stream_compute>>>(d_src + off, (__half *)d_fp16 + off, cnt, centre);
        }
        cudaError_t ce_k = cudaGetLastError();
        if (ce_k != cudaSuccess) {
            vn_gpu_free(d_fp16, f16_bytes);
            return vn_gpu_report_cuda_err("vn_gpu_res_get_ro_fp16/k_f32_to_fp16_centred", (int)ce_k, VN_EINTERNAL);
        }
    } else {
        /* Stream host float* -> temp 32 MiB GPU chunk -> centred fp16 (never needs full fp32 VRAM!). */
        const size_t chunk_elems = (n_elems < (8ULL << 20)) ? n_elems : (8ULL << 20); /* <= 32 MiB */
        size_t chunk_bytes = chunk_elems * sizeof(float);
        void *d_tmp = NULL;
        st = vn_gpu_alloc(chunk_bytes, &d_tmp);
        if (st != VN_OK) {
            vn_gpu_free(d_fp16, f16_bytes);
            return st;
        }
        const float *h_src = (const float *)host_ptr;
        for (size_t off = 0; off < n_elems; off += chunk_elems) {
            size_t cnt = (off + chunk_elems <= n_elems) ? chunk_elems : (n_elems - off);
            cudaError_t ce = cudaMemcpyAsync(d_tmp, h_src + off, cnt * sizeof(float), cudaMemcpyHostToDevice,
                                             g_gpu.stream_compute);
            if (ce != cudaSuccess) {
                st = vn_gpu_report_cuda_err("vn_gpu_res_get_ro_fp16/cudaMemcpyAsync", (int)ce, VN_EINTERNAL);
                break;
            }
            unsigned grd = (unsigned)((cnt + blk - 1u) / blk);
            k_f32_to_fp16_centred<<<grd, blk, 0, g_gpu.stream_compute>>>((const float *)d_tmp, (__half *)d_fp16 + off,
                                                                         cnt, centre);
        }
        if (st == VN_OK) {
            cudaError_t ce_s = cudaStreamSynchronize(g_gpu.stream_compute);
            if (ce_s != cudaSuccess)
                st = vn_gpu_report_cuda_err("vn_gpu_res_get_ro_fp16/cudaStreamSynchronize", (int)ce_s, VN_EINTERNAL);
        }
        vn_gpu_free(d_tmp, chunk_bytes);
        if (st != VN_OK) {
            vn_gpu_free(d_fp16, f16_bytes);
            return st;
        }
    }

    int slot = res_alloc_slot(host_ptr);
    if (slot < 0) {
        vn_gpu_free(d_fp16, f16_bytes);
        return VN_ENOMEM;
    }
    g_gpu.res[slot].host_ptr = fp16_alias;
    g_gpu.res[slot].dev_ptr = d_fp16;
    g_gpu.res[slot].bytes = f16_bytes;
    g_gpu.res[slot].n_elems = n_elems;
    g_gpu.res[slot].fp16_centre = centre;
    g_gpu.res[slot].host_hash = h_now;
    g_gpu.res[slot].lru_tick = ++g_gpu.tick;
    g_gpu.res[slot].valid = 1;
    g_gpu.res[slot].device_only = (src_is_dev_f32 && g_gpu.res[idx].device_only) ? 1 : 0;
    g_gpu.res[slot].tile_owned = g_gpu.in_tile;
    g_gpu.res[slot].is_fp16 = 1;
    *dev_fp16_out = d_fp16;
    if (centre_out) *centre_out = centre;
    return VN_OK;
}

extern "C" int vn_gpu_res_is_fp16(const void *host_ptr) {
    if (!g_gpu.initialized || !host_ptr) return 0;
    int idx = res_find_slot(host_ptr);
    return (idx >= 0 && g_gpu.res[idx].is_fp16) ? 1 : 0;
}

extern "C" float vn_gpu_res_fp16_centre(const void *host_ptr) {
    if (!g_gpu.initialized || !host_ptr) return 0.0f;
    int idx = res_find_slot(host_ptr);
    return (idx >= 0 && g_gpu.res[idx].is_fp16) ? g_gpu.res[idx].fp16_centre : 0.0f;
}

extern "C" vn_status vn_gpu_res_ensure_host(void *host_ptr, size_t bytes) {
    if (!g_gpu.initialized || !host_ptr || bytes == 0) return VN_OK;
    int idx = res_find_slot(host_ptr);
    if (idx < 0) return VN_OK;
    vn_gpu_res_entry *e = &g_gpu.res[idx];
    if (!e->device_only) return VN_OK;
    if (e->is_fp16) {
        if (e->n_elems * sizeof(float) != bytes) return VN_OK;
        vn_status st = vn_gpu_res_dequant_to_host(host_ptr, e->dev_ptr, e->n_elems, e->fp16_centre);
        if (st != VN_OK) return st;
        e->device_only = 0;
        e->host_hash = hash_host_sample(host_ptr, bytes);
        e->lru_tick = ++g_gpu.tick;
        return VN_OK;
    }
    if (e->bytes != bytes) return VN_OK;
    cudaError_t ce_d2h = cudaMemcpyAsync(host_ptr, e->dev_ptr, bytes, cudaMemcpyDeviceToHost, g_gpu.stream_compute);
    if (ce_d2h != cudaSuccess)
        return vn_gpu_report_cuda_err("vn_gpu_res_ensure_host/cudaMemcpyAsync", (int)ce_d2h, VN_EINTERNAL);
    cudaError_t ce_sync = cudaStreamSynchronize(g_gpu.stream_compute);
    if (ce_sync != cudaSuccess)
        return vn_gpu_report_cuda_err("vn_gpu_res_ensure_host/cudaStreamSynchronize", (int)ce_sync, VN_EINTERNAL);
    e->device_only = 0;
    e->host_hash = hash_host_sample(host_ptr, bytes);
    e->lru_tick = ++g_gpu.tick;
    return VN_OK;
}

extern "C" int vn_gpu_res_is_host_valid(const void *host_ptr, size_t bytes) {
    if (!host_ptr || !g_gpu.initialized) return 1;
    int idx = res_find_slot(host_ptr);
    if (idx < 0 || g_gpu.res[idx].bytes != bytes) return 1;
    return g_gpu.res[idx].device_only ? 0 : 1;
}

/* ---- cuFFT 1D C2C plan cache with tracked external workspace ---------------------------------------------------- */
extern "C" vn_status vn_gpu_cufft_plan_get_strided(int64_t Nf, int32_t batch, int64_t dist, int dir,
                                                   cufftHandle *plan_out) {
    if (!plan_out || Nf < 1 || batch < 1 || dist < Nf) return VN_EINVAL;
    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    vn_gpu_fuzz_point(64u);

    for (int i = 0; i < VN_GPU_CUFFT_CACHE_MAX; i++) {
        if (g_gpu.fft[i].valid && g_gpu.fft[i].Nf == Nf && g_gpu.fft[i].dist == dist &&
            g_gpu.fft[i].batch == batch && g_gpu.fft[i].dir == dir) {
            g_gpu.fft[i].lru_tick = ++g_gpu.tick;
            if (g_gpu.fft[i].work_bytes > g_gpu.cufft_ws_bytes) {
                /* Workspace shrunk or was released at vn_gpu_tile_end() */
                if (g_gpu.cufft_ws) {
                    cudaStreamSynchronize(g_gpu.stream_compute);
                    vn_gpu_free(g_gpu.cufft_ws, g_gpu.cufft_ws_bytes);
                    g_gpu.cufft_ws = NULL;
                    g_gpu.cufft_ws_bytes = 0;
                    for (int j = 0; j < VN_GPU_CUFFT_CACHE_MAX; j++) g_gpu.fft[j].bound_ws = NULL;
                }
                size_t want_ws = g_gpu.fft[i].work_bytes;
                void *ws = NULL;
                st = vn_gpu_alloc(want_ws, &ws);
                if (st != VN_OK) return st;
                g_gpu.cufft_ws = ws;
                g_gpu.cufft_ws_bytes = want_ws;
                /* vn_gpu_alloc may have invoked cufft_evict_all(), destroying g_gpu.fft[i].plan! */
                if (!g_gpu.fft[i].valid) break;
            }
            if (g_gpu.fft[i].work_bytes > 0 && g_gpu.fft[i].bound_ws != g_gpu.cufft_ws) {
                cudaStreamSynchronize(g_gpu.stream_compute);
                cufftResult cr_ws = cufftSetWorkArea(g_gpu.fft[i].plan, g_gpu.cufft_ws);
                if (cr_ws != CUFFT_SUCCESS) {
                    if (getenv("VN_GPU_DEBUG"))
                        fprintf(stderr, "[cufft] cached SetWorkArea fail cr=%d (%s) Nf=%lld batch=%d\n",
                                (int)cr_ws, vn_gpu_cufft_strerror((int)cr_ws), (long long)Nf, (int)batch);
                    return vn_gpu_report_cufft_err("vn_gpu_cufft_plan_get/cached_SetWorkArea", (int)cr_ws);
                }
                g_gpu.fft[i].bound_ws = g_gpu.cufft_ws;
            }
            if (g_gpu.fft[i].bound_stream != g_gpu.stream_compute) {
                cufftSetStream(g_gpu.fft[i].plan, g_gpu.stream_compute);
                g_gpu.fft[i].bound_stream = g_gpu.stream_compute;
            }
            *plan_out = g_gpu.fft[i].plan;
            return VN_OK;
        }
    }

    int slot = -1;
    uint64_t best_tick = UINT64_MAX;
    for (int i = 0; i < VN_GPU_CUFFT_CACHE_MAX; i++) {
        if (!g_gpu.fft[i].valid) { slot = i; break; }
        if (g_gpu.fft[i].lru_tick < best_tick) { best_tick = g_gpu.fft[i].lru_tick; slot = i; }
    }
    if (g_gpu.fft[slot].valid) {
        cudaStreamSynchronize(g_gpu.stream_compute);
        cufftDestroy(g_gpu.fft[slot].plan);
        g_gpu.fft[slot].valid = 0;
    }

    cufftHandle plan;
    cufftResult cr_init = cufftCreate(&plan);
    if (cr_init != CUFFT_SUCCESS) return vn_gpu_report_cufft_err("vn_gpu_cufft_plan_get/cufftCreate", (int)cr_init);
    /* Bind the stream BEFORE planning, so device work that cuFFT issues while making the plan goes to stream_compute
     * (see the ev_fft_setup wait below for work it still puts on the legacy default stream). */
    cufftSetStream(plan, g_gpu.stream_compute);
    cr_init = cufftSetAutoAllocation(plan, 0);
    if (cr_init != CUFFT_SUCCESS) {
        cufftDestroy(plan);
        return vn_gpu_report_cufft_err("vn_gpu_cufft_plan_get/cufftSetAutoAllocation", (int)cr_init);
    }

    long long int n_ll[1] = {(long long int)Nf};
    long long int inembed[1] = {(long long int)dist};
    long long int onembed[1] = {(long long int)dist};
    size_t work_bytes = 0;
    cufftResult cr = cufftMakePlanMany64(plan, 1, n_ll, inembed, 1, (long long int)dist,
                                         onembed, 1, (long long int)dist, CUFFT_C2C,
                                         (long long int)batch, &work_bytes);
    if (cr != CUFFT_SUCCESS) {
        (void)cudaGetLastError();
        int reclaimed = free_pool_drain_all();
        while (res_evict_lru(NULL)) reclaimed = 1;
        if (cufft_evict_all()) reclaimed = 1;
        if (reclaimed) {
            cufftDestroy(plan);
            cr_init = cufftCreate(&plan);
            if (cr_init != CUFFT_SUCCESS)
                return vn_gpu_report_cufft_err("vn_gpu_cufft_plan_get/retry_cufftCreate", (int)cr_init);
            cufftSetStream(plan, g_gpu.stream_compute);
            cr_init = cufftSetAutoAllocation(plan, 0);
            if (cr_init != CUFFT_SUCCESS) {
                cufftDestroy(plan);
                return vn_gpu_report_cufft_err("vn_gpu_cufft_plan_get/retry_cufftSetAutoAllocation", (int)cr_init);
            }
            cr = cufftMakePlanMany64(plan, 1, n_ll, inembed, 1, (long long int)dist,
                                     onembed, 1, (long long int)dist, CUFFT_C2C,
                                     (long long int)batch, &work_bytes);
            if (cr == CUFFT_SUCCESS) (void)cudaGetLastError();
        }
    }
    if (cr != CUFFT_SUCCESS) {
        cudaError_t ce_last = cudaGetLastError();
        if (getenv("VN_GPU_DEBUG"))
            fprintf(stderr, "[cufft] MakePlanMany64 fail cr=%d (%s) cuda=%d (%s) Nf=%lld batch=%d dist=%lld\n",
                    (int)cr, vn_gpu_cufft_strerror((int)cr), (int)ce_last, cudaGetErrorString(ce_last),
                    (long long)Nf, (int)batch, (long long)dist);
        cufftDestroy(plan);
        if (ce_last != cudaSuccess) {
            vn_x_set_error("vn_gpu_cufft_plan_get/cufftMakePlanMany64(Nf=%lld,batch=%d,dist=%lld): cuFFT %d (%s); cuda=%d (%s): %s",
                           (long long)Nf, (int)batch, (long long)dist, (int)cr, vn_gpu_cufft_strerror((int)cr),
                           (int)ce_last, cudaGetErrorName(ce_last), cudaGetErrorString(ce_last));
        } else {
            vn_x_set_error("vn_gpu_cufft_plan_get/cufftMakePlanMany64(Nf=%lld,batch=%d,dist=%lld): cuFFT %d (%s)",
                           (long long)Nf, (int)batch, (long long)dist, (int)cr, vn_gpu_cufft_strerror((int)cr));
        }
        return (cr == CUFFT_ALLOC_FAILED) ? VN_ENOMEM : VN_EINTERNAL;
    }

    if (work_bytes > g_gpu.cufft_ws_bytes) {
        if (g_gpu.cufft_ws) {
            cudaStreamSynchronize(g_gpu.stream_compute);
            vn_gpu_free(g_gpu.cufft_ws, g_gpu.cufft_ws_bytes);
            g_gpu.cufft_ws = NULL;
            g_gpu.cufft_ws_bytes = 0;
            for (int j = 0; j < VN_GPU_CUFFT_CACHE_MAX; j++) g_gpu.fft[j].bound_ws = NULL;
        }
        void *ws = NULL;
        st = vn_gpu_alloc(work_bytes, &ws);
        if (st != VN_OK) {
            cufftDestroy(plan);
            return st;
        }
        g_gpu.cufft_ws = ws;
        g_gpu.cufft_ws_bytes = work_bytes;
    }
    if (work_bytes > 0) {
        cufftResult cr_ws = cufftSetWorkArea(plan, g_gpu.cufft_ws);
        if (cr_ws != CUFFT_SUCCESS) {
            if (getenv("VN_GPU_DEBUG"))
                fprintf(stderr, "[cufft] new SetWorkArea fail cr=%d (%s) Nf=%lld batch=%d ws=%zu\n",
                        (int)cr_ws, vn_gpu_cufft_strerror((int)cr_ws), (long long)Nf, (int)batch, work_bytes);
            cufftDestroy(plan);
            return vn_gpu_report_cufft_err("vn_gpu_cufft_plan_get/new_SetWorkArea", (int)cr_ws);
        }
    }
    cufftSetStream(plan, g_gpu.stream_compute);
    /* cuFFT keeps library-global device state (e.g. a __device__ pointer to its shared twiddle tables) that plan
     * creation (re)builds with work on the LEGACY default stream. stream_compute is cudaStreamNonBlocking, so without
     * this wait the first execution of a new plan could start before that work finished and read a stale table
     * pointer (cudaErrorIllegalAddress in vector_fft; most likely when plans are rebuilt after
     * cufft_evict_all() under VRAM pressure). Event wait on the device: no host block, only on plan creation. */
    vn_gpu_fuzz_point(128u);
    if (cudaEventRecord(g_gpu.ev_fft_setup, cudaStreamLegacy) == cudaSuccess)
        cudaStreamWaitEvent(g_gpu.stream_compute, g_gpu.ev_fft_setup, 0);

    g_gpu.fft[slot].Nf = Nf;
    g_gpu.fft[slot].dist = dist;
    g_gpu.fft[slot].batch = batch;
    g_gpu.fft[slot].dir = dir;
    g_gpu.fft[slot].plan = plan;
    g_gpu.fft[slot].work_bytes = work_bytes;
    g_gpu.fft[slot].bound_ws = (work_bytes > 0) ? g_gpu.cufft_ws : NULL;
    g_gpu.fft[slot].bound_stream = g_gpu.stream_compute;
    g_gpu.fft[slot].lru_tick = ++g_gpu.tick;
    g_gpu.fft[slot].valid = 1;
    *plan_out = plan;
    return VN_OK;
}

extern "C" vn_status vn_gpu_cufft_plan_get(int64_t Nf, int32_t batch, int dir, cufftHandle *plan_out) {
    return vn_gpu_cufft_plan_get_strided(Nf, batch, Nf, dir, plan_out);
}
