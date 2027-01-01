/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Bump arena with marks. One arena per tile or thread; not thread-safe. Accounting counts every byte taken
 * from the arena including alignment padding, so used/peak are what the planner's memory twin must bound.
 * Backing chunks are recycled through a bounded thread-local pool (EXACT) to avoid per-tile
 * mmap/page-fault/munmap overhead without altering logical used/peak/limit accounting. Enabled by default in
 * CPU builds for chunks >= 4 MB (VERNIER_ARENA_POOL=0 disables; GPU builds keep it opt-in, VERNIER_ARENA_POOL=1),
 * capped at 1/32 of a finite RLIMIT_AS, drained and retried when an allocation fails; on Linux CPU builds chunks
 * >= 2 MB use exact 2 MB-aligned anonymous mmap + MADV_HUGEPAGE (one fault per 2 MB on THP=madvise hosts too) and
 * support O(1) intra-tile mremap reuse (vn_x_arena_tile_begin/end, drained completely on tile exit so zero multi-GB
 * memory is retained across tiles). Memory contents never affect results: every arena user writes before it reads
 * (verified bit-identical with the pool on and off). */
#define _GNU_SOURCE 1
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
#define VN_ARENA_TILE_SLOTS 8
#define VN_ARENA_POOL_CAP_1T (768ULL << 20)
#define VN_ARENA_POOL_CAP_MT (64ULL << 20)
#define VN_ARENA_HUGE_MIN (64ULL << 20)   /* non-Linux fallback threshold */
#define VN_ARENA_MMAP_MIN (2ULL << 20)    /* Linux CPU: exact 2 MB-aligned mmap + MADV_HUGEPAGE */
#define VN_ARENA_HUGE_ALIGN (2ULL << 20)

typedef struct {
    unsigned char *mem;
    size_t size;
    size_t alloc_size; /* backing allocation size (for pool recycling; logical size stays exact) */
    size_t prefaulted; /* prefix [0, prefaulted) known resident from prior tile/stage reuse */
    size_t touched;    /* high-water offset handed out in this chunk */
    size_t base;       /* arena position at the start of this chunk */
    int is_mmap;       /* 1 = allocated via mmap_2mb_exact (munmap to free), 0 = libc heap */
} vn_chunk;

typedef struct {
    unsigned char *mem;
    size_t size;
    size_t prefaulted;
    int is_mmap;
} vn_pool_slot;

typedef struct {
    vn_pool_slot slots[VN_ARENA_POOL_SLOTS];
    int n;
    size_t total_bytes;
    /* Intra-tile pool (active only inside vn_x_arena_tile_begin/end, 100% drained on tile exit). */
    vn_pool_slot tile_slots[VN_ARENA_TILE_SLOTS];
    int tile_n;
    size_t tile_bytes;
    size_t tile_cap;
    int tile_depth;
} vn_arena_tl_pool;

static pthread_once_t g_arena_pool_once = PTHREAD_ONCE_INIT;
static pthread_key_t g_arena_pool_key;
#ifdef VN_GPU
static int g_arena_pool_enabled = 0;
#else
static int g_arena_pool_enabled = 1;
#endif
static size_t g_arena_pool_rlim_cap = 0;   /* 0 = no RLIMIT_AS cap */
/* Pool chunks from 1 MB (VN_ARENA_CHUNK) up to arena_pool_cap() (VERNIER_ARENA_POOL_MIN_MB overrides).
 * The minimum was lowered from 16 MB to 1 MB (with hugetlb=1, aligned_alloc of 1-15 MB chunks faulted per tile on
 * short-span tiles hm40/hm35); the 1 MB minimum is combined with the 768 MB pool cap. */
static size_t g_arena_pool_min = 1ULL << 20;
static size_t g_arena_pool_cap_1t = VN_ARENA_POOL_CAP_1T;
static int g_arena_tile_pool_enabled = 1;

static void arena_chunk_os_free(unsigned char *mem, size_t alloc_size, int is_mmap) {
    if (!mem) return;
#if defined(__linux__) && !defined(VN_GPU)
    if (is_mmap) {
        (void)munmap(mem, alloc_size);
        return;
    }
#else
    (void)alloc_size;
    (void)is_mmap;
#endif
    free(mem);
}

static void arena_tile_drain(vn_arena_tl_pool *p) {
    if (!p) return;
    for (int i = 0; i < p->tile_n; i++) {
        arena_chunk_os_free(p->tile_slots[i].mem, p->tile_slots[i].size, p->tile_slots[i].is_mmap);
    }
    p->tile_n = 0;
    p->tile_bytes = 0;
}

static void arena_pool_drain(vn_arena_tl_pool *p) {
    if (!p) return;
    for (int i = 0; i < p->n; i++) {
        arena_chunk_os_free(p->slots[i].mem, p->slots[i].size, p->slots[i].is_mmap);
    }
    p->n = 0;
    p->total_bytes = 0;
}

static void arena_pool_dtor(void *ptr) {
    vn_arena_tl_pool *p = (vn_arena_tl_pool *)ptr;
    if (!p) return;
    arena_tile_drain(p);
    arena_pool_drain(p);
    free(p);
}

static void arena_pool_init(void) {
    const char *env = getenv("VERNIER_ARENA_POOL");
    if (env && env[0] && strcmp(env, "1") == 0) g_arena_pool_enabled = 1;
    else if (env && env[0] && strcmp(env, "0") == 0) g_arena_pool_enabled = 0;
    const char *mn = getenv("VERNIER_ARENA_POOL_MIN_MB");
    if (mn && mn[0]) g_arena_pool_min = (size_t)(atof(mn) * 1048576.0);
    const char *cm = getenv("VERNIER_ARENA_POOL_CAP_MB");
    if (cm && cm[0]) g_arena_pool_cap_1t = (size_t)(atof(cm) * 1048576.0);
    const char *tp = getenv("VERNIER_ARENA_TILE_POOL");
    if (tp && tp[0] && strcmp(tp, "0") == 0) g_arena_tile_pool_enabled = 0;
    struct rlimit rl;
    if (getrlimit(RLIMIT_AS, &rl) == 0 && rl.rlim_cur != RLIM_INFINITY) g_arena_pool_rlim_cap = (size_t)(rl.rlim_cur / 32);
    (void)pthread_key_create(&g_arena_pool_key, arena_pool_dtor);
}

static size_t arena_pool_cap(void) {
    size_t cap = g_arena_pool_cap_1t;
#ifdef _OPENMP
    if (omp_get_max_threads() > 1) cap = VN_ARENA_POOL_CAP_MT;
#endif
    if (g_arena_pool_rlim_cap && g_arena_pool_rlim_cap < cap) cap = g_arena_pool_rlim_cap;
    return cap;
}

#if defined(__linux__) && !defined(VN_GPU)
static unsigned char *mmap_2mb_exact(size_t sz) {
    const size_t align = VN_ARENA_HUGE_ALIGN;
    if (sz <= SIZE_MAX - align) {
        unsigned char *raw = (unsigned char *)mmap(NULL, sz + align, PROT_READ | PROT_WRITE,
                                                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (raw != MAP_FAILED) {
            uintptr_t p = (uintptr_t)raw;
            uintptr_t aligned = (p + align - 1u) & ~(align - 1u);
            size_t head = aligned - p;
            size_t tail = align - head;
            if (head) (void)munmap(raw, head);
            if (tail) (void)munmap((unsigned char *)aligned + sz, tail);
#ifdef MADV_HUGEPAGE
            (void)madvise((void *)aligned, sz, MADV_HUGEPAGE);
#endif
            return (unsigned char *)aligned;
        }
    }
    unsigned char *raw = (unsigned char *)mmap(NULL, sz, PROT_READ | PROT_WRITE,
                                               MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) return NULL;
#ifdef MADV_HUGEPAGE
    (void)madvise(raw, sz, MADV_HUGEPAGE);
#endif
    return raw;
}
#endif

/* Fresh backing memory: on Linux CPU builds chunks >= 2 MB are exact 2 MB-aligned anonymous mmap + MADV_HUGEPAGE. */
static unsigned char *arena_chunk_alloc(size_t size, size_t *alloc_out, int *is_mmap_out) {
#if defined(__linux__) && !defined(VN_GPU)
    if (size >= VN_ARENA_MMAP_MIN) {
        size_t sz2m = VN_ROUND_UP(size, VN_ARENA_HUGE_ALIGN);
        if (sz2m >= size) {
            unsigned char *m = mmap_2mb_exact(sz2m);
            if (m) {
                *alloc_out = sz2m;
                *is_mmap_out = 1;
                return m;
            }
        }
        *alloc_out = 0;
        *is_mmap_out = 0;
        return NULL;
    }
#endif
    *is_mmap_out = 0;
    if (size >= VN_ARENA_HUGE_MIN) {
        void *m = NULL;
        if (posix_memalign(&m, VN_ARENA_HUGE_ALIGN, size) != 0) {
            *alloc_out = 0;
            return NULL;
        }
#ifdef MADV_HUGEPAGE
        (void)madvise(m, size, MADV_HUGEPAGE);
#endif
        *alloc_out = size;
        return (unsigned char *)m;
    }
    unsigned char *m = (unsigned char *)aligned_alloc(4096, size);
    *alloc_out = m ? size : 0;
    return m;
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

void vn_x_arena_tile_begin(size_t max_bytes);
void vn_x_arena_tile_end(void);
size_t vn_x_arena_prefaulted_bytes(const vn_arena *a, const void *ptr);

void vn_x_arena_tile_begin(size_t max_bytes) {
#if defined(__linux__) && !defined(VN_GPU)
    vn_arena_tl_pool *p = arena_pool_get(1);
    if (!p || !g_arena_tile_pool_enabled) return;
    if (p->tile_depth++ == 0) {
        p->tile_cap = max_bytes;
    } else if (max_bytes && (!p->tile_cap || max_bytes < p->tile_cap)) {
        p->tile_cap = max_bytes;
    }
#else
    (void)max_bytes;
#endif
}

void vn_x_arena_tile_end(void) {
#if defined(__linux__) && !defined(VN_GPU)
    vn_arena_tl_pool *p = arena_pool_get(0);
    if (!p || p->tile_depth <= 0) return;
    if (--p->tile_depth == 0) {
        arena_tile_drain(p);
        p->tile_cap = 0;
    }
#endif
}

static unsigned char *arena_chunk_take(size_t size, size_t *alloc_out, size_t *prefaulted_out, int *is_mmap_out) {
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
            size_t pf = p->slots[best].prefaulted;
            int mm = p->slots[best].is_mmap;
            p->total_bytes -= sz;
            p->n--;
            if (best < p->n) memmove(&p->slots[best], &p->slots[best + 1],
                                     sizeof(vn_pool_slot) * (size_t)(p->n - best));
            *alloc_out = sz;
            *prefaulted_out = pf;
            *is_mmap_out = mm;
            return mem;
        }
    }
#if defined(__linux__) && !defined(VN_GPU)
    /* Intra-tile exact/larger hit first (zero mremap/faults), then cross-tile mremap for slight size drift
     * (within the cross-tile cap), then intra-tile mremap growth (100% drained on tile exit). */
    if (p && size >= VN_ARENA_MMAP_MIN) {
        size_t sz2m = VN_ROUND_UP(size, VN_ARENA_HUGE_ALIGN);
        if (p->tile_depth > 0 && p->tile_n > 0) {
            int best_ge = -1;
            for (int i = 0; i < p->tile_n; i++) {
                if (!p->tile_slots[i].is_mmap) continue;
                size_t s = p->tile_slots[i].size;
                if (s >= sz2m && (best_ge < 0 || s < p->tile_slots[best_ge].size)) best_ge = i;
            }
            if (best_ge >= 0) {
                vn_pool_slot sl = p->tile_slots[best_ge];
                p->tile_bytes -= sl.size;
                p->tile_n--;
                if (best_ge < p->tile_n) memmove(&p->tile_slots[best_ge], &p->tile_slots[best_ge + 1],
                                                 sizeof(vn_pool_slot) * (size_t)(p->tile_n - best_ge));
                *alloc_out = sl.size;
                *prefaulted_out = sl.prefaulted;
                *is_mmap_out = 1;
                return sl.mem;
            }
        }
        /* Cross-tile pool mremap for tile-to-tile size drift when grown chunk stays within cap. */
        size_t cap = arena_pool_cap();
        if (p->n > 0 && sz2m >= size && sz2m <= cap) {
            size_t min_grow = sz2m >> 1;
            int best_lt = -1;
            for (int i = 0; i < p->n; i++) {
                if (!p->slots[i].is_mmap) continue;
                size_t s = p->slots[i].size;
                if (s < sz2m && s >= min_grow && (best_lt < 0 || s > p->slots[best_lt].size)) best_lt = i;
            }
            if (best_lt >= 0) {
                vn_pool_slot sl = p->slots[best_lt];
                p->total_bytes -= sl.size;
                p->n--;
                if (best_lt < p->n) memmove(&p->slots[best_lt], &p->slots[best_lt + 1],
                                            sizeof(vn_pool_slot) * (size_t)(p->n - best_lt));
                void *nm = mremap(sl.mem, sl.size, sz2m, MREMAP_MAYMOVE);
                if (nm != MAP_FAILED) {
#ifdef MADV_HUGEPAGE
                    if (sz2m > sl.size) (void)madvise((unsigned char *)nm + sl.size, sz2m - sl.size, MADV_HUGEPAGE);
#endif
                    *alloc_out = sz2m;
                    *prefaulted_out = sl.prefaulted < sl.size ? sl.prefaulted : sl.size;
                    *is_mmap_out = 1;
                    return (unsigned char *)nm;
                }
                arena_chunk_os_free(sl.mem, sl.size, 1);
            }
        }
        if (p->tile_depth > 0 && p->tile_n > 0 && sz2m >= size) {
            int best_lt = -1;
            for (int i = 0; i < p->tile_n; i++) {
                if (!p->tile_slots[i].is_mmap) continue;
                size_t s = p->tile_slots[i].size;
                if (s < sz2m && (best_lt < 0 || s > p->tile_slots[best_lt].size)) best_lt = i;
            }
            if (best_lt >= 0) {
                vn_pool_slot sl = p->tile_slots[best_lt];
                p->tile_bytes -= sl.size;
                p->tile_n--;
                if (best_lt < p->tile_n) memmove(&p->tile_slots[best_lt], &p->tile_slots[best_lt + 1],
                                                 sizeof(vn_pool_slot) * (size_t)(p->tile_n - best_lt));
                void *nm = mremap(sl.mem, sl.size, sz2m, MREMAP_MAYMOVE);
                if (nm != MAP_FAILED) {
#ifdef MADV_HUGEPAGE
                    if (sz2m > sl.size) (void)madvise((unsigned char *)nm + sl.size, sz2m - sl.size, MADV_HUGEPAGE);
#endif
                    *alloc_out = sz2m;
                    *prefaulted_out = sl.prefaulted < sl.size ? sl.prefaulted : sl.size;
                    *is_mmap_out = 1;
                    return (unsigned char *)nm;
                }
                /* mremap failed (e.g. tight RLIMIT_AS): release old chunk and fall through to fresh alloc. */
                arena_chunk_os_free(sl.mem, sl.size, 1);
            }
        }
    }
#endif
    unsigned char *mem = arena_chunk_alloc(size, alloc_out, is_mmap_out);
    if (!mem && p && (p->tile_n > 0 || p->n > 0)) {
        arena_tile_drain(p);
        arena_pool_drain(p);
        mem = arena_chunk_alloc(size, alloc_out, is_mmap_out);
    }
    *prefaulted_out = 0;
    return mem;
}

static void arena_chunk_put(unsigned char *mem, size_t alloc_size, size_t prefaulted, int is_mmap) {
    if (!mem) return;
    if (prefaulted > alloc_size) prefaulted = alloc_size;
    size_t cap = arena_pool_cap();
    vn_arena_tl_pool *p = (alloc_size <= cap && alloc_size >= g_arena_pool_min) ? arena_pool_get(1) : NULL;
    if (p) {
        /* Anti-thrash admission: if the incoming chunk would require evicting >= 2 smaller slots while being larger
         * than all of them, keep the working set of smaller chunks instead of flushing the pool in FIFO order. */
        if (p->n >= 2 && p->total_bytes + alloc_size > cap) {
            size_t max_slot = 0;
            for (int i = 0; i < p->n; i++)
                if (p->slots[i].size > max_slot) max_slot = p->slots[i].size;
            if (alloc_size > max_slot && p->total_bytes - max_slot + alloc_size > cap) {
                p = NULL;
            }
        }
    }
    if (p) {
        while (p->n > 0 && (p->n >= VN_ARENA_POOL_SLOTS || p->total_bytes + alloc_size > cap)) {
            int vic = 0;
            for (int i = 1; i < p->n; i++) {
                if (p->slots[i].size > p->slots[vic].size) vic = i;
            }
            arena_chunk_os_free(p->slots[vic].mem, p->slots[vic].size, p->slots[vic].is_mmap);
            p->total_bytes -= p->slots[vic].size;
            p->n--;
            if (vic < p->n) memmove(&p->slots[vic], &p->slots[vic + 1],
                                    sizeof(vn_pool_slot) * (size_t)(p->n - vic));
        }
        p->slots[p->n].mem = mem;
        p->slots[p->n].size = alloc_size;
        p->slots[p->n].prefaulted = prefaulted;
        p->slots[p->n].is_mmap = is_mmap;
        p->n++;
        p->total_bytes += alloc_size;
        return;
    }
#if defined(__linux__) && !defined(VN_GPU)
    /* Intra-tile pool fallback (for chunks > cap or rejected by small pool): drained 100% on tile exit. */
    if (is_mmap && g_arena_tile_pool_enabled) {
        vn_arena_tl_pool *tp = arena_pool_get(0);
        if (tp && tp->tile_depth > 0 && (!tp->tile_cap || alloc_size <= tp->tile_cap)) {
            while (tp->tile_n > 0 && (tp->tile_n >= VN_ARENA_TILE_SLOTS ||
                                      (tp->tile_cap && tp->tile_bytes + alloc_size > tp->tile_cap))) {
                /* Evict smallest intra-tile slot (keep largest pre-faulted VMA for mremap). */
                int vic = 0;
                for (int i = 1; i < tp->tile_n; i++) {
                    if (tp->tile_slots[i].size < tp->tile_slots[vic].size) vic = i;
                }
                arena_chunk_os_free(tp->tile_slots[vic].mem, tp->tile_slots[vic].size, tp->tile_slots[vic].is_mmap);
                tp->tile_bytes -= tp->tile_slots[vic].size;
                tp->tile_n--;
                if (vic < tp->tile_n) memmove(&tp->tile_slots[vic], &tp->tile_slots[vic + 1],
                                              sizeof(vn_pool_slot) * (size_t)(tp->tile_n - vic));
            }
            tp->tile_slots[tp->tile_n].mem = mem;
            tp->tile_slots[tp->tile_n].size = alloc_size;
            tp->tile_slots[tp->tile_n].prefaulted = prefaulted;
            tp->tile_slots[tp->tile_n].is_mmap = 1;
            tp->tile_n++;
            tp->tile_bytes += alloc_size;
            return;
        }
    }
#endif
    arena_chunk_os_free(mem, alloc_size, is_mmap);
}

struct vn_arena {
    vn_chunk *chunks;
    size_t n_chunks, cap_chunks;
    size_t off;   /* offset inside the last chunk */
    size_t used, peak, limit;
};

size_t vn_x_arena_prefaulted_bytes(const vn_arena *a, const void *ptr) {
    if (!a || !ptr) return 0;
    const unsigned char *p = (const unsigned char *)ptr;
    for (size_t i = a->n_chunks; i > 0; i--) {
        const vn_chunk *c = &a->chunks[i - 1];
        if (p >= c->mem && p < c->mem + c->size) {
            size_t off = (size_t)(p - c->mem);
            return off < c->prefaulted ? (c->prefaulted - off) : 0;
        }
    }
    return 0;
}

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
    for (size_t i = 0; i < a->n_chunks; i++) {
        size_t pf = a->chunks[i].touched > a->chunks[i].prefaulted ? a->chunks[i].touched : a->chunks[i].prefaulted;
        arena_chunk_put(a->chunks[i].mem, a->chunks[i].alloc_size, pf, a->chunks[i].is_mmap);
    }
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
    size_t alloc_size = 0, prefaulted = 0;
    int is_mmap = 0;
    unsigned char *mem = arena_chunk_take(size, &alloc_size, &prefaulted, &is_mmap);
    if (!mem) return 0;
    a->chunks[a->n_chunks].mem = mem;
    a->chunks[a->n_chunks].size = size;
    a->chunks[a->n_chunks].alloc_size = alloc_size;
    a->chunks[a->n_chunks].prefaulted = prefaulted;
    a->chunks[a->n_chunks].touched = 0;
    a->chunks[a->n_chunks].base = a->used;
    a->chunks[a->n_chunks].is_mmap = is_mmap;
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
                if (a->off > c->touched) c->touched = a->off;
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
        vn_chunk *c = &a->chunks[a->n_chunks - 1];
        size_t pf = c->touched > c->prefaulted ? c->touched : c->prefaulted;
        arena_chunk_put(c->mem, c->alloc_size, pf, c->is_mmap);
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
