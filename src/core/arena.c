/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Bump arena with marks. One arena per tile or thread; not thread-safe. Accounting counts every byte taken
 * from the arena including alignment padding, so used/peak are what the planner's memory twin must bound.
 * Backing chunks are recycled through a bounded thread-local pool (EXACT) to avoid per-tile
 * mmap/page-fault/munmap overhead without altering logical used/peak/limit accounting. Enabled by default in
 * CPU builds for chunks >= 16 MB (VERNIER_ARENA_POOL=0 disables; GPU builds keep it opt-in, VERNIER_ARENA_POOL=1),
 * capped at 1/32 of a finite RLIMIT_AS, drained and retried when an allocation fails; chunks >= 64 MB are 2 MB aligned with
 * MADV_HUGEPAGE (one fault per 2 MB on THP=madvise hosts too). Memory contents never affect results: every arena
 * user writes before it reads (verified bit-identical with the pool on and off). */
#define _DEFAULT_SOURCE 1
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#include "vernier.h"

#define VN_ARENA_CHUNK (1u << 20)
#define VN_ARENA_POOL_SLOTS 16
#define VN_ARENA_POOL_CAP_1T (288ULL << 20)
#define VN_ARENA_POOL_CAP_MT (64ULL << 20)
#define VN_ARENA_HUGE_MIN (64ULL << 20)   /* chunks from this size on: 2 MB aligned + MADV_HUGEPAGE */
#define VN_ARENA_HUGE_ALIGN (2ULL << 20)

typedef struct {
    unsigned char *mem;
    size_t size;
    size_t alloc_size; /* backing allocation size (for pool recycling; logical size stays exact) */
    size_t base;       /* arena position at the start of this chunk */
} vn_chunk;

typedef struct {
    unsigned char *mem;
    size_t size;
} vn_pool_slot;

typedef struct {
    vn_pool_slot slots[VN_ARENA_POOL_SLOTS];
    int n;
    size_t total_bytes;
} vn_arena_tl_pool;

static pthread_once_t g_arena_pool_once = PTHREAD_ONCE_INIT;
static pthread_key_t g_arena_pool_key;
/* The pool is opt-in: retained chunks (up to 288 MB per thread) are outside the planner's memory twin and
 * made a long-lived GPU test process (CUDA reserves most of the 16 GB address space) hit its address-space cap.
 * K1-LOWPASS: default on in CPU builds (a finite RLIMIT_AS caps the pool at 1/32 of it, and a failed chunk allocation
 * drains the pool and retries); GPU builds keep the batch-43 opt-in. VERNIER_ARENA_POOL=0/1 overrides both. */
#ifdef VN_GPU
static int g_arena_pool_enabled = 0;
#else
static int g_arena_pool_enabled = 1;
#endif
static size_t g_arena_pool_rlim_cap = 0;   /* 0 = no RLIMIT_AS cap */
/* Chunks below 16 MB go back to malloc (VERNIER_ARENA_POOL_MIN_MB overrides): glibc already recycles them through its
 * heap once its dynamic mmap threshold (<= 32 MB) has risen, and pooling them made e1100_smooth's stage 2 2.7 % slower
 * on CPU 10 (fresh glibc memory serves the non-arena mallocs of combine better); larger chunks are mmap'ed and
 * page-faulted afresh on every tile without the pool (e1200_smooth in-process 1.18x with it). */
static size_t g_arena_pool_min = 16ULL << 20;

static void arena_pool_dtor(void *ptr) {
    vn_arena_tl_pool *p = (vn_arena_tl_pool *)ptr;
    if (!p) return;
    for (int i = 0; i < p->n; i++) free(p->slots[i].mem);
    free(p);
}

static void arena_pool_init(void) {
    const char *env = getenv("VERNIER_ARENA_POOL");
    if (env && env[0] && strcmp(env, "1") == 0) g_arena_pool_enabled = 1;
    else if (env && env[0] && strcmp(env, "0") == 0) g_arena_pool_enabled = 0;
    const char *mn = getenv("VERNIER_ARENA_POOL_MIN_MB");
    if (mn && mn[0]) g_arena_pool_min = (size_t)(atof(mn) * 1048576.0);
    struct rlimit rl;
    if (getrlimit(RLIMIT_AS, &rl) == 0 && rl.rlim_cur != RLIM_INFINITY) g_arena_pool_rlim_cap = (size_t)(rl.rlim_cur / 32);
    (void)pthread_key_create(&g_arena_pool_key, arena_pool_dtor);
}

static size_t arena_pool_cap(void) {
    size_t cap = VN_ARENA_POOL_CAP_1T;
#ifdef _OPENMP
    if (omp_get_max_threads() > 1) cap = VN_ARENA_POOL_CAP_MT;
#endif
    if (g_arena_pool_rlim_cap && g_arena_pool_rlim_cap < cap) cap = g_arena_pool_rlim_cap;
    return cap;
}

/* Fresh backing memory: page aligned; from VN_ARENA_HUGE_MIN on 2 MB aligned with a transparent-huge-page hint. */
static unsigned char *arena_chunk_alloc(size_t size) {
    if (size >= VN_ARENA_HUGE_MIN) {
        void *m = NULL;
        if (posix_memalign(&m, VN_ARENA_HUGE_ALIGN, size) != 0) return NULL;
#ifdef MADV_HUGEPAGE
        (void)madvise(m, size, MADV_HUGEPAGE);
#endif
        return (unsigned char *)m;
    }
    return (unsigned char *)aligned_alloc(4096, size);
}

static void arena_pool_drain(vn_arena_tl_pool *p) {
    if (!p) return;
    for (int i = 0; i < p->n; i++) free(p->slots[i].mem);
    p->n = 0;
    p->total_bytes = 0;
}

static vn_arena_tl_pool *arena_pool_get(int create) {
    (void)pthread_once(&g_arena_pool_once, arena_pool_init);
    if (!g_arena_pool_enabled) return NULL;
    vn_arena_tl_pool *p = (vn_arena_tl_pool *)pthread_getspecific(g_arena_pool_key);
    if (!p && create) {
        p = (vn_arena_tl_pool *)calloc(1, sizeof *p);
        if (p && pthread_setspecific(g_arena_pool_key, p) != 0) {
            free(p);
            p = NULL;
        }
    }
    return p;
}

static unsigned char *arena_chunk_take(size_t size, size_t *alloc_out) {
    vn_arena_tl_pool *p = arena_pool_get(0);
    if (p && p->n > 0) {
        size_t max_ok = size + (size >> 1) + (4ULL << 20);
        int best = -1;
        for (int i = 0; i < p->n; i++) {
            size_t s = p->slots[i].size;
            if (s >= size && s <= max_ok) {
                if (best < 0 || s < p->slots[best].size) best = i;
            }
        }
        if (best >= 0) {
            unsigned char *mem = p->slots[best].mem;
            size_t sz = p->slots[best].size;
            p->total_bytes -= sz;
            p->n--;
            if (best < p->n) memmove(&p->slots[best], &p->slots[best + 1],
                                     sizeof(vn_pool_slot) * (size_t)(p->n - best));
            *alloc_out = sz;
            return mem;
        }
    }
    unsigned char *mem = arena_chunk_alloc(size);
    if (!mem && p && p->n > 0) {   /* address space or RAM short: give the retained chunks back and retry */
        arena_pool_drain(p);
        mem = arena_chunk_alloc(size);
    }
    *alloc_out = mem ? size : 0;
    return mem;
}

static void arena_chunk_put(unsigned char *mem, size_t alloc_size) {
    if (!mem) return;
    size_t cap = arena_pool_cap();
    vn_arena_tl_pool *p = (alloc_size <= cap && alloc_size >= g_arena_pool_min) ? arena_pool_get(1) : NULL;
    if (!p) {
        free(mem);
        return;
    }
    while (p->n > 0 && (p->n >= VN_ARENA_POOL_SLOTS || p->total_bytes + alloc_size > cap)) {
        free(p->slots[0].mem);
        p->total_bytes -= p->slots[0].size;
        p->n--;
        if (p->n > 0) memmove(&p->slots[0], &p->slots[1], sizeof(vn_pool_slot) * (size_t)p->n);
    }
    p->slots[p->n].mem = mem;
    p->slots[p->n].size = alloc_size;
    p->n++;
    p->total_bytes += alloc_size;
}

struct vn_arena {
    vn_chunk *chunks;
    size_t n_chunks, cap_chunks;
    size_t off;   /* offset inside the last chunk */
    size_t used, peak, limit;
};

vn_status vn_arena_create(size_t limit_bytes, vn_arena **out) {
    if (!out) return VN_EINVAL;
    vn_arena *a = calloc(1, sizeof *a);
    if (!a) return VN_ENOMEM;
    a->limit = limit_bytes;
    *out = a;
    return VN_OK;
}

void vn_arena_destroy(vn_arena *a) {
    if (!a) return;
    for (size_t i = 0; i < a->n_chunks; i++) arena_chunk_put(a->chunks[i].mem, a->chunks[i].alloc_size);
    free(a->chunks);
    free(a);
}

static int vn_arena_new_chunk(vn_arena *a, size_t need) {
    if (need > SIZE_MAX - 4095u) return 0;
    if (a->n_chunks == a->cap_chunks) {
        size_t nc = a->cap_chunks ? 2 * a->cap_chunks : 16;
        if (nc > SIZE_MAX / sizeof *a->chunks) return 0;
        vn_chunk *c = realloc(a->chunks, nc * sizeof *c);
        if (!c) return 0;
        a->chunks = c;
        a->cap_chunks = nc;
    }
    size_t size = need > VN_ARENA_CHUNK ? need : VN_ARENA_CHUNK;
    size = VN_ROUND_UP(size, 4096);
    if (size < need) return 0;
    size_t alloc_size = 0;
    unsigned char *mem = arena_chunk_take(size, &alloc_size);
    if (!mem) return 0;
    a->chunks[a->n_chunks].mem = mem;
    a->chunks[a->n_chunks].size = size;
    a->chunks[a->n_chunks].alloc_size = alloc_size;
    a->chunks[a->n_chunks].base = a->used;
    a->n_chunks++;
    a->off = 0;
    return 1;
}

void *vn_arena_alloc(vn_arena *a, size_t bytes, size_t align) {
    if (!a) return NULL;
    if (align == 0) align = VN_ALIGN;
    if (align > 4096 || (align & (align - 1)) != 0) return NULL;
    if (bytes > SIZE_MAX - 4096u) return NULL;
    if (bytes == 0) bytes = 1;
    for (int attempt = 0; attempt < 2; attempt++) {
        if (a->n_chunks > 0) {
            vn_chunk *c = &a->chunks[a->n_chunks - 1];
            size_t start = VN_ROUND_UP(a->off, align);
            if (start <= c->size && bytes <= c->size - start) {
                size_t new_used = c->base + start + bytes;
                if (a->limit && new_used > a->limit) return NULL;
                a->off = start + bytes;
                a->used = new_used;
                if (a->used > a->peak) a->peak = a->used;
                return c->mem + start;
            }
        }
        if (attempt == 1) break;
        /* the unused tail of the current chunk counts as used, so marks stay monotone */
        if (a->n_chunks > 0) a->used = a->chunks[a->n_chunks - 1].base + a->chunks[a->n_chunks - 1].size;
        if (a->limit && (bytes > a->limit || a->used > a->limit - bytes)) return NULL;
        if (!vn_arena_new_chunk(a, bytes)) return NULL;
    }
    return NULL;
}

size_t vn_arena_mark(const vn_arena *a) { return a ? a->used : 0; }

void vn_arena_release(vn_arena *a, size_t mark) {
    if (!a || mark >= a->used) return;
    while (a->n_chunks > 0 && a->chunks[a->n_chunks - 1].base > mark) {
        arena_chunk_put(a->chunks[a->n_chunks - 1].mem, a->chunks[a->n_chunks - 1].alloc_size);
        a->n_chunks--;
    }
    if (a->n_chunks == 0) {
        a->off = 0;
        a->used = 0;
        return;
    }
    vn_chunk *c = &a->chunks[a->n_chunks - 1];
    a->off = mark - c->base;
    if (a->off > c->size) a->off = c->size;
    a->used = mark;
}

size_t vn_arena_used(const vn_arena *a) { return a ? a->used : 0; }
size_t vn_arena_peak(const vn_arena *a) { return a ? a->peak : 0; }
size_t vn_arena_limit(const vn_arena *a) { return a ? a->limit : 0; }

vn_status vn_templates_alloc(vn_arena *a, int64_t cap, vn_templates *out) {
    if (!a || !out || cap < 0) return VN_EINVAL;
    memset(out, 0, sizeof *out);
    if ((uint64_t)cap > (uint64_t)(SIZE_MAX / sizeof(double))) return VN_ENOMEM;
    size_t n = (size_t)(cap > 0 ? cap : 1);
    size_t mark = vn_arena_mark(a);
    for (int d = 0; d < VN_NDIM; d++)
        if (!(out->c[d] = vn_arena_alloc(a, n * sizeof(int32_t), 0))) { vn_arena_release(a, mark); memset(out, 0, sizeof *out); return VN_ENOMEM; }
    for (int d = 0; d < VN_NPHYS; d++)
        if (!(out->lam[d] = vn_arena_alloc(a, n * sizeof(double), 0))) { vn_arena_release(a, mark); memset(out, 0, sizeof *out); return VN_ENOMEM; }
    if (!(out->parent = vn_arena_alloc(a, n * sizeof(int64_t), 0))) { vn_arena_release(a, mark); memset(out, 0, sizeof *out); return VN_ENOMEM; }
    if (!(out->shift_id = vn_arena_alloc(a, n * sizeof(uint32_t), 0))) { vn_arena_release(a, mark); memset(out, 0, sizeof *out); return VN_ENOMEM; }
    out->n = 0;
    out->cap = cap;
    return VN_OK;
}

vn_status vn_survivors_alloc(vn_arena *a, int64_t cap, int32_t stage, vn_survivors *out) {
    if (!a || !out || cap < 0) return VN_EINVAL;
    memset(out, 0, sizeof *out);
    if ((uint64_t)cap > (uint64_t)(SIZE_MAX / sizeof(double))) return VN_ENOMEM;
    size_t mark = vn_arena_mark(a);
    vn_status s = vn_templates_alloc(a, cap, &out->t);
    if (s != VN_OK) return s;
    size_t n = (size_t)(cap > 0 ? cap : 1);
    if (!(out->stat = vn_arena_alloc(a, n * sizeof(float), 0)) ||
        !(out->flags = vn_arena_alloc(a, n * sizeof(uint32_t), 0)) ||
        !(out->cluster = vn_arena_alloc(a, n * sizeof(uint32_t), 0)) ||
        !(out->aux = vn_arena_alloc(a, n * sizeof(int32_t), 0))) {
        vn_arena_release(a, mark);
        memset(out, 0, sizeof *out);
        return VN_ENOMEM;
    }
    out->stage = stage;
    return VN_OK;
}
