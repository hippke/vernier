/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * vernier.h -- public C ABI of the Vernier engine (ABI 5).
 *
 * Conventions:
 *  - prefix vn_ / VN_; every entry point returns vn_status (VN_OK = 0) unless it cannot fail;
 *  - opaque handles for the plan, the data set and tile results; plain structs of plain arrays for everything a
 *    primitive reads or writes, so that each primitive can be called on its own (tests, twins, calibration);
 *  - buffers inside structs are owned by the vn_arena they were allocated from (or by the caller), never by the
 *    struct; no entry point frees memory it did not allocate, except the explicit *_free functions;
 *  - all arrays are SoA, 64-byte aligned (VN_ALIGN), with the layouts stated next to each struct
 *    (see include/vernier/prec.h for precision and conformance rules);
 *  - precision rules: vernier/prec.h;
 *  - units of every counter: docs/UNITS.md (catalogue python/vernier/schemas/units.json).
 * Stage loop, plan semantics and certificate fields: docs/SPEC.md and the schemas in python/vernier/schemas/.
 */
#ifndef VERNIER_H
#define VERNIER_H

#include <stddef.h>
#include <stdint.h>

#include "vernier/prec.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ------------------------------------------------------------------------------------------------------------------
 * Versions and limits
 * ---------------------------------------------------------------------------------------------------------------- */
#define VN_ABI_VERSION 5   /* ABI 5: additive spectra/select/conformance fields (min_valid_frac, adapt_dof, q_t,
                              dof_used) and optional orbital source fields (zero = isolated star, default). Since 0.1.0
                              (still numbered 5, all zero = previous behaviour): vn_spectra_spec.antenna (per_detector /
                              ab / f), vn_box.fdd_k_hi cap and fdd_curved, vn_combine_spec.bt_* (block table) and stat
                              (lmax2); these change struct sizes (vn_stage_spec, vn_box), so callers must use this header. */
#define VN_VERSION_STRING "0.2.0"
#define VN_PLAN_SCHEMA "vernier-plan/1"
#define VN_CERT_SCHEMA "vernier-cert/1"

#define VN_MAX_STAGES 16   /* stages k = 0..K, K <= 15 */
#define VN_MAX_SPECTRA 8   /* spectra providers per plan */
#define VN_MAX_DET 8       /* detectors per data set */
#define VN_NDIM 4          /* lattice / template dimensions: f, fd, fdd, spare (sky patch later) */
#define VN_NPHYS 3         /* physical dimensions in v1: f, fd, fdd */
#define VN_SHA256_HEX 65   /* 64 hex digits + NUL */

/* ------------------------------------------------------------------------------------------------------------------
 * Status codes
 * ---------------------------------------------------------------------------------------------------------------- */
typedef enum {
    VN_OK = 0,
    VN_ENOTIMPL = 1,   /* not implemented */
    VN_EINVAL = 2,     /* invalid argument */
    VN_ENOMEM = 3,     /* allocation failed or arena limit reached */
    VN_EIO = 4,        /* file I/O */
    VN_EFORMAT = 5,    /* malformed input (JSON, SFT, array shapes) */
    VN_ESCHEMA = 6,    /* plan violates vernier-plan/1 */
    VN_EHASH = 7,      /* plan or data-layout hash differs from the certificate's */
    VN_ECONFORM = 8,   /* run conformance violated (bank count > K_k or children > m_k): run aborted */
    VN_ECAP = 9,       /* cap exceeded with overflow policy "error" */
    VN_ERANGE = 10,    /* numeric range: a precision rule (prec.h) cannot be met */
    VN_EBACKEND = 11,  /* requested backend unavailable (AVX2, FFTW, GPU) */
    VN_ESTATE = 12,    /* call out of order / object in the wrong state */
    VN_EINTERNAL = 13, /* bug: internal invariant broken */
    VN_NSTATUS
} vn_status;

const char *vn_strerror(vn_status s);

/* ABI 3 (P1): kernel implementation registry (src/core/impl.c). Kernels: the combiner kinds ("INCOH_DIRECT", ...),
 * "spectra" (variant = spectra kind), "pass" (variant = resampler kind). "default" (id 0) exists for every pair.
 * vn_impl_id: id of a name, -1 if unknown (the plan decoder then rejects the plan); vn_impl_count: number of impls
 * incl. default; vn_impl_name: name of an id (NULL if none); vn_impl_device: 0 = cpu, 1 = cuda, -1 if unknown. */
int32_t vn_impl_id(const char *kernel, const char *variant, const char *impl);
int32_t vn_impl_count(const char *kernel, const char *variant);
const char *vn_impl_name(const char *kernel, const char *variant, int32_t id);
int32_t vn_impl_device(const char *kernel, const char *variant, int32_t id);
/* entry i of the registry (non-default impls); returns the number of entries (the Python mirror test reads it) */
int32_t vn_impl_registry(int32_t i, const char **kernel, const char **variant, const char **impl, int32_t *device,
                         int32_t *id);

/* ------------------------------------------------------------------------------------------------------------------
 * Build information
 * ---------------------------------------------------------------------------------------------------------------- */
typedef struct {
    int abi;                   /* VN_ABI_VERSION of the library */
    const char *version;       /* VN_VERSION_STRING */
    int avx2;                  /* 1: AVX2/FMA kernels compiled in; 0: scalar reference build (-DVN_SCALAR) */
    int openmp;                /* 1 if built with OpenMP */
    int fftw;                  /* 1 if linked against FFTW3f */
    int callgrind;             /* 1 for the cost-measurement build (-DVN_CG) */
    const char *fftw_version;  /* fftwf_version or "" */
    const char *cflags;        /* compiler flags the library was built with */
} vn_build_info;

vn_build_info vn_build(void);

/* ------------------------------------------------------------------------------------------------------------------
 * Enumerations shared by plan, primitives and Python (string names in the plan schema are given in comments)
 * ---------------------------------------------------------------------------------------------------------------- */
typedef enum { VN_BACKEND_AUTO = 0, VN_BACKEND_SCALAR = 1, VN_BACKEND_AVX2 = 2, VN_BACKEND_GPU = 3 /* reserved */ }
    vn_backend;

/* Spectra providers (plan: spectra[].kind). */
typedef enum {
    VN_SPEC_FFT_SEG = 0,   /* "fft_seg":   plain FFT per segment and detector, no demodulation */
    VN_SPEC_DIB = 1,       /* "dib":       bin + interbin power with antenna weights (DIB_DET) */
    VN_SPEC_H4 = 2,        /* "h4":        exact 4-tap half-bin filter (N1 Lemma FI) */
    VN_SPEC_SC_A = 3,      /* "sc_a":      sub-bin-shifted FFT + per-column chirp filters (N2 Theorem SC-A) */
    VN_SPEC_FSTAT_SEG = 4, /* "fstat_seg": F-statistic segments on chirp-demodulated columns */
    VN_SPEC_ZOOM = 5,      /* "zoom":      zoom FFT / short DFT around survivors, may read beyond T_read */
    VN_SPEC_COH_SPAN = 6,  /* "coh_span":  coherent F-statistic over a long span at given child templates */
    VN_SPEC_NKINDS
} vn_spectra_kind;

typedef enum {
    VN_EMIT_POWER = 0,   /* "power":   detector-combined 2F or power, fp32 [seg][col][stride] */
    VN_EMIT_COMPLEX = 1  /* "complex": (Fa_re, Fa_im, Fb_re, Fb_im) fp32 [det][seg][col][bin][4] */
} vn_emission;

typedef enum { VN_STORE_F32 = 0 /* "f32" */, VN_STORE_F16C = 1 /* "f16c": centred fp16, GPU only, reserved */ }
    vn_storage;

/* The five combiners (plan: stages[].combine.kind), docs/SPEC.md section 3. */
typedef enum {
    VN_COMB_INCOH_DIRECT = 0,  /* "INCOH_DIRECT":  direct StackSlide sums (rows, blk64, BCC stage 0, child batches) */
    VN_COMB_INCOH_TREE = 1,    /* "INCOH_TREE":    tree sums (FDMT, MC-FDMT, CS-FDMT), cache-tiled */
    VN_COMB_COH_SEGCOMB = 2,   /* "COH_SEGCOMB":   coherent combination of G fine segments; xFFT */
    VN_COMB_COH_DIRECT = 3,    /* "COH_DIRECT":    span FFT / zoom FFT / DFT at children */
    VN_COMB_MAXPLUS_TRACK = 4, /* "MAXPLUS_TRACK": max-plus tracking with tolerance (delta-, delta+), optional J */
    VN_COMB_NKINDS
} vn_combiner_kind;

/* Variants (plan: stages[].combine.variant). Each is valid for one combiner only. */
typedef enum {
    VN_VAR_AUTO = 0,         /* "auto": the kernel chooses the fastest matching variant */
    VN_VAR_ROW = 1,          /* INCOH_DIRECT "row":         Weave-style row streaming */
    VN_VAR_BLK64 = 2,        /* INCOH_DIRECT "blk64":       register-blocked */
    VN_VAR_BCC = 3,          /* INCOH_DIRECT "bcc":         A3* (BCC) stage 0, integer f stride */
    VN_VAR_CHILD_BATCH = 4,  /* INCOH_DIRECT "child_batch": class-batched children (stage >= 1) */
    VN_VAR_SHARED = 5,       /* ABI 4 additive: INCOH_DIRECT "shared": stage k >= 1 evaluated as one
                                full-bank pass over the child grid, selection on the parents' children (same output as
                                child_batch; kernels fall back to child_batch where the shared pass does not apply) */
    VN_VAR_FDMT = 10,        /* INCOH_TREE "fdmt" */
    VN_VAR_MC_FDMT = 11,     /* INCOH_TREE "mc_fdmt" */
    VN_VAR_CS_FDMT = 12,     /* INCOH_TREE "cs_fdmt" */
    VN_VAR_SEG_REC = 20,     /* COH_SEGCOMB "rec":    cubic midpoint phase recurrence */
    VN_VAR_SEG_SINCOS = 21,  /* COH_SEGCOMB "sincos": AVX2 octant sincos */
    VN_VAR_SEG_D4 = 22,      /* COH_SEGCOMB "d4":     N2 D4 / C2-SC direct extraction */
    VN_VAR_XFFT = 23,        /* COH_SEGCOMB "xfft":   cross-segment FFT on the global block partition */
    VN_VAR_SPAN_FFT = 30,    /* COH_DIRECT "span_fft" */
    VN_VAR_ZOOM = 31,        /* COH_DIRECT "zoom" */
    VN_VAR_SPAN_DFT = 32,    /* COH_DIRECT "dft" */
    VN_VAR_VANHERK = 40,     /* MAXPLUS_TRACK "vanherk": running max, ~3 compares per cell */
    VN_VAR_MAXPLUS_NAIVE = 41 /* MAXPLUS_TRACK "naive":  reference, (delta- + delta+ + 1) compares per cell */
} vn_combiner_variant;

/* Banks (plan: stages[].bank.kind / .lattice). */
typedef enum {
    VN_BANK_FFTGRID = 0,    /* "fftgrid":    bins 1/(P T) x drift columns */
    VN_BANK_A3STAR = 1,     /* "a3star":     A3* / BCC lattice in a metric */
    VN_BANK_A2STAR = 2,     /* "a2star":     hexagonal, fdd unresolved or disabled */
    VN_BANK_RECT_FMEAN = 3, /* "rect_fmean": FDMT rectangular grid in f_mean coordinates */
    VN_BANK_CHILDREN = 4    /* "children":   points of a lattice inside each parent's enclosure */
} vn_bank_kind;

typedef enum { VN_METRIC_NONE = 0 /* "none" */, VN_METRIC_COH = 1 /* "coh" */, VN_METRIC_SEMI = 2 /* "semi" */ }
    vn_metric_kind;

/* Random shifts: the offset law of each lattice (bank, child and per-segment shifts). */
typedef enum {
    VN_SHIFT_NONE = 0,          /* "none": allowed only in uncertified plans or where the twin's law needs none */
    VN_SHIFT_UNIFORM_CELL = 1,  /* "uniform_cell":  uniform on the fundamental cell */
    VN_SHIFT_NESTED = 2,        /* "nested":        common coarse shift, nested fine lattice (map_offset_coarse) */
    VN_SHIFT_PER_SEGMENT = 3,   /* "per_segment":   independent sub-bin / column shifts per segment */
    VN_SHIFT_STRIP = 4          /* "strip": as per_segment, but on an INCOH_TREE stage's fd axis uniform on
                                   [0, M_tree - 1) (random strip offset): a whole number of fd steps
                                   relabels the same nodes, so the Brady residue c1 mod (M_tree - 1) is uniform and
                                   independent of the sub-cell offset */
} vn_shift_kind;

typedef enum {
    VN_ENCL_NONE = 0,                /* stage 0 */
    VN_ENCL_MINKOWSKI_ELLIPSOID = 1, /* "minkowski_ellipsoid": parent ball (+) child covering ball, outer ellipsoid */
    VN_ENCL_RECT_WINDOW = 2,         /* "rect_window": FFT-grid children, fixed half-widths */
    VN_ENCL_PATH_TUBE = 3,           /* "path_tube": children of a MAXPLUS_TRACK parent along its traceback */
    VN_ENCL_EXACT_CELL = 4,          /* "exact_cell": A3* children whose Voronoi cell meets the parent's */
    VN_ENCL_PATTERN = 5              /* "pattern": k fixed offsets per parent in the parent frame */
} vn_enclosure_kind;

/* Selectors (plan: stages[].select.kind). */
typedef enum {
    VN_SEL_CHI2_TAIL = 0,   /* "chi2_tail":   x from the pass fraction q of the null law */
    VN_SEL_FIXED = 1,       /* "fixed":       x given */
    VN_SEL_UNION_FINAL = 2, /* "union_final": final stage, x from the full-box union bound or R11 Theorem F */
    VN_SEL_EMPIRICAL = 3    /* "empirical":   calibrated on noise (calibration.json): run is "measured only" */
} vn_select_kind;

typedef enum {
    VN_OVF_DECLARE = 0,     /* "declare":     overflowing cluster becomes a flagged candidate (certifiable) */
    VN_OVF_DROP_LOWEST = 1, /* "drop_lowest": uncertified runs only */
    VN_OVF_ERROR = 2        /* "error":       return VN_ECAP */
} vn_overflow_policy;

/* Preparation. */
typedef enum { VN_RESAMP_WLS = 0 /* "wls" */, VN_RESAMP_SINC_REF = 1 /* "sinc_ref": fp64 reference, tests */ }
    vn_resampler_kind;
typedef enum { VN_NOISE_KNOWN = 0 /* "known" */, VN_NOISE_RUNNING_MEDIAN = 1 /* "running_median" */ }
    vn_noise_kind;
typedef enum { VN_DECHIRP_NONE = 0 /* "none": single-tile mode */, VN_DECHIRP_TILE_CENTRE = 1 /* "tile_centre" */ }
    vn_dechirp_kind;

/* ABI 5: source model of the box (plan: box.source); the phase maps are in vernier/phase_model.h. */
typedef enum {
    VN_SOURCE_ISOLATED = 0,    /* "isolated":    Taylor polynomial in (f, fd, fdd) */
    VN_SOURCE_BINARY_CIRC = 1  /* "binary_circ": f with a circular orbit (a sin i, T_asc, P_orb), fixed sky */
} vn_source_kind;

/* Box rules. */
typedef enum { VN_FD_RANGE = 0 /* "range" */, VN_FD_AGE = 1 /* "age": fd in [-f/tau, 0] */ } vn_fd_rule;
typedef enum {
    VN_FDD_RANGE = 0,   /* "range":   fdd in [lo, hi] */
    VN_FDD_AGE = 1,     /* "age":     fdd in [0, k_hi f / tau^2] */
    VN_FDD_BRAKING = 2  /* "braking": fdd in [n_lo fd^2 / f, n_hi fd^2 / f] */
} vn_fdd_rule;

/* Segment selection inside the data window (aligned to the global block partition of R10 Lemma H6). */
typedef enum { VN_SEGSEL_CENTRAL = 0 /* "central" */, VN_SEGSEL_ALL = 1 /* "all" */, VN_SEGSEL_LIST = 2 /* "list" */ }
    vn_segsel_kind;

/* ------------------------------------------------------------------------------------------------------------------
 * Cost counters (unit catalogue: docs/UNITS.md). Kernels add to a thread-private vn_counters once per call or per
 * block (never per inner iteration); the executor merges them per stage. Names are those of units.json.
 * ---------------------------------------------------------------------------------------------------------------- */
typedef enum {
    /* barycentring pass (category "pass": excluded from b excl) */
    VN_U_PASS_SAMPLE = 0,     /* "pass_sample":      pass samples at the tile bandwidth (paper convention p x this) */
    VN_U_SFT_BIN_READ = 1,    /* "sft_bin_read":     SFT bins read from file or array */
    VN_U_SERIES_IN = 2,       /* "series_in":        complex samples into SFT -> detector-frame series */
    VN_U_RESAMPLE_OUT = 3,    /* "resample_out":     complex samples out of the barycentric resampler */
    VN_U_DECHIRP_SAMPLE = 4,  /* "dechirp_sample":   samples through merge / weight / de-chirp / decimate */
    /* coherent spectra (category "search") */
    VN_U_FFT_CALL = 5,        /* "fft_call":         FFT executions (sizes in vn_counters.fft_calls[class]) */
    VN_U_SC_TAP = 6,          /* "sc_tap":           chirp-filter taps (SC-A, H4, DIB) x columns x detectors */
    VN_U_DEMOD_SAMPLE = 7,    /* "demod_sample":     samples demodulated per column (fstat_seg, coh_span) */
    VN_U_FSTAT_BIN = 8,       /* "fstat_bin":        F-statistic assemblies from (Fa, Fb) per bin */
    VN_U_ZOOM_SAMPLE = 9,     /* "zoom_sample":      samples read by zoom spectra on survivors */
    /* combiners */
    VN_U_SUM_TERM = 10,       /* "sum_term":         one segment term added to one template (INCOH_DIRECT) */
    VN_U_TREE_NODE = 11,      /* "tree_node":        tree node evaluations (INCOH_TREE) */
    VN_U_SEGCOMB_FLOP = 12,   /* "segcomb_flop":     R5 flops of segment combination (52 per segment) */
    VN_U_CHILD_TERM = 13,     /* "child_term":       one fine segment term of one child (COH_SEGCOMB) */
    VN_U_MAXPLUS_CELL = 14,   /* "maxplus_cell":     cells x boundaries of max-plus tracking */
    /* banks and selection */
    VN_U_TEMPLATE = 15,       /* "template":         templates evaluated (full bank + children) */
    VN_U_CHILD = 16,          /* "child":            children enumerated */
    VN_U_SURVIVOR = 17,       /* "survivor":         templates passing the stage threshold */
    VN_U_CAP_OVERFLOW = 18,   /* "cap_overflow":     clusters declared by a cap */
    VN_NUNITS
} vn_unit;

/* Wall-time slots per primitive class (CLOCK_MONOTONIC ns, merged as sums over threads). */
typedef enum {
    VN_P_SFT_READ = 0, VN_P_SERIES = 1, VN_P_RESAMPLE = 2, VN_P_DECHIRP = 3, VN_P_SPECTRA = 4,
    VN_P_COMBINE_FULL = 5, VN_P_COMBINE_LIST = 6, VN_P_CHILDREN = 7, VN_P_SELECT = 8, VN_P_EXEC = 9,
    VN_NPRIM
} vn_prim;

/* FFT size classes: n = r * 2^m with r in {1, 3, 5, 9} and 0 <= m < VN_FFT_MAXLOG2. Plans use only these sizes
 * (other sizes are a schema error), so the price of every FFT is that of its class (paper prices depend on n). */
#define VN_FFT_NRADIX 4
#define VN_FFT_MAXLOG2 40
#define VN_FFT_NCLASS (VN_FFT_NRADIX * VN_FFT_MAXLOG2)

typedef struct {
    uint64_t u[VN_NUNITS];
    uint64_t fft_calls[VN_FFT_NCLASS]; /* executions per size class (forward + inverse, complex) */
    double ns[VN_NPRIM];
} vn_counters;

/* Counters of one tile: the pass (prep) and each stage separately. */
typedef struct {
    int32_t n_stages;
    vn_counters prep;
    vn_counters stage[VN_MAX_STAGES];
    double wall_ns;      /* tile wall time */
    double cpu_ns;       /* tile CPU time, all threads */
    int64_t peak_bytes;  /* arena peak */
} vn_tile_counters;

void vn_counters_zero(vn_counters *c);
void vn_counters_add(vn_counters *dst, const vn_counters *src);
const char *vn_unit_name(vn_unit u);       /* units.json name, NULL if out of range */
const char *vn_prim_name(vn_prim p);
int32_t vn_fft_class(int64_t n);           /* size class of n, -1 if n is not r * 2^m with r in {1,3,5,9} */
int64_t vn_fft_class_size(int32_t cls);    /* inverse; -1 if out of range */
static inline void vn_count(vn_counters *c, vn_unit u, uint64_t n) { if (c) c->u[u] += n; }
/* Adds n_calls FFTs of size n (class lookup + VN_U_FFT_CALL); VN_EINVAL if n has no class. */
vn_status vn_count_fft(vn_counters *c, int64_t n, uint64_t n_calls);

/* ------------------------------------------------------------------------------------------------------------------
 * Memory arena (one per tile; the planner supplies the bound)
 * ---------------------------------------------------------------------------------------------------------------- */
typedef struct vn_arena vn_arena;

vn_status vn_arena_create(size_t limit_bytes, vn_arena **out);   /* limit 0 = unlimited */
void vn_arena_destroy(vn_arena *a);
/* Aligned bump allocation; align = 0 means VN_ALIGN; align must be a power of two <= 4096. Returns NULL when the
 * limit would be exceeded or malloc fails. Memory is not zeroed. Not thread-safe: one arena per thread or tile. */
void *vn_arena_alloc(vn_arena *a, size_t bytes, size_t align);
size_t vn_arena_mark(const vn_arena *a);                 /* current position */
void vn_arena_release(vn_arena *a, size_t mark);         /* free everything allocated after mark */
size_t vn_arena_used(const vn_arena *a);
size_t vn_arena_peak(const vn_arena *a);
size_t vn_arena_limit(const vn_arena *a);

/* ------------------------------------------------------------------------------------------------------------------
 * Counter-based RNG: Philox4x32-10 (Salmon et al. 2011). A stream is keyed by the plan seed; the 128-bit counter is
 *   ctr = (index lo32, index hi32, tile lo32, stage | purpose << 8 | rng_stream << 16)
 * so every draw is a pure function of (seed, stage, tile, purpose, rng_stream, index), and every shift is replayable
 * from the run report. End-to-end execution results are bit-identical across thread counts and tile execution order
 * when using a fixed FFTW plan (VERNIER_FFTW_MODE=estimate or a shared wisdom file via VERNIER_FFTW_WISDOM); with the
 * default adaptive FFTW planner, results agree up to FFT-plan floating-point rounding at threshold edges. Box-level
 * draws (lattice shifts, per-segment sub-bin shifts: one lattice for the whole box) use tile = VN_RNG_TILE_BOX.
 * ---------------------------------------------------------------------------------------------------------------- */
typedef enum {
    VN_RNG_BANK_SHIFT = 1,    /* lattice shift of a stage bank (uniform_cell / nested) */
    VN_RNG_SUBBIN_SHIFT = 2,  /* per-segment sub-bin shifts u_s */
    VN_RNG_COLUMN_SHIFT = 3,  /* per-segment drift-column shifts */
    VN_RNG_CHILD_SHIFT = 4,   /* child lattice shift (nested or independent) */
    VN_RNG_INJECTION = 5,     /* test injections */
    VN_RNG_BLOCKTAB = 6,      /* COH_SEGCOMB block-table cell offsets u_g (ABI 5, shared block table) */
    VN_RNG_TEST = 15
} vn_rng_purpose;

#define VN_RNG_TILE_BOX 0xffffffffu

typedef struct { uint32_t key[2]; uint32_t ctr2, ctr3; } vn_rng_stream;

void vn_philox4x32_10(const uint32_t ctr[4], const uint32_t key[2], uint32_t out[4]);
vn_rng_stream vn_rng_stream_make(uint64_t seed, uint32_t stage, uint32_t tile, vn_rng_purpose purpose,
                                 uint32_t rng_stream);
void vn_rng_block(const vn_rng_stream *s, uint64_t index, uint32_t out[4]);
double vn_rng_u01(const vn_rng_stream *s, uint64_t index);  /* uniform on [0, 1), 53 bits of block index */

/* ------------------------------------------------------------------------------------------------------------------
 * Plan (vernier-plan/1): decoded, validated, immutable. Its hash is the SHA-256 of the exact bytes passed to
 * vn_plan_load_json; Python writes plans in canonical form (python/vernier/plan.py: canonical_bytes), and the
 * certificate's plan_sha256 is the hash of those bytes.
 * ---------------------------------------------------------------------------------------------------------------- */
typedef struct vn_plan vn_plan;
typedef struct vn_data vn_data;

#define VN_BOX_PER_TILE 2    /* vn_box.rect_at_fmax value of the per-tile box */

typedef struct {
    double sky[2];           /* ra, dec [rad] */
    vn_gps_t ref_time_gps;
    double f[2];             /* [Hz] */
    vn_fd_rule fd_rule;
    double fd[2];            /* VN_FD_RANGE: [lo, hi] in Hz/s */
    double tau_s;            /* VN_FD_AGE, VN_FDD_AGE: characteristic age [s] */
    vn_fdd_rule fdd_rule;
    double fdd[2];           /* VN_FDD_RANGE: [lo, hi] in Hz/s^2 */
    double fdd_k_hi;         /* VN_FDD_AGE: upper factor k_hi; VN_FDD_BRAKING: optional age cap k_hi (fdd <= k_hi f / tau^2), 0 = none */
    double fdd_n[2];         /* VN_FDD_BRAKING: braking-index range [n_lo, n_hi] */
    int32_t rect_at_fmax;    /* 1: fd and fdd ranges evaluated at f_max (rectangular box); 0: exact per-f age halfspaces;
                                VN_BOX_PER_TILE (2, plan "per_tile"): axis-aligned box per f tile, its age / braking ranges
                                evaluated at the tile's f_hi plus the largest covering f pad of the plan's banks */
    int32_t pad_r2;          /* 1: R2 / AUDIT_R7 lattice padding of the box */
    double tau_fdd_s;        /* ABI 2 (B3): age for the fdd rule; <= 0: use tau_s */
    /* ABI 5: source model (plan: box.source) and the circular-orbit box (plan: box.orbit). Isolated boxes
       have source = VN_SOURCE_ISOLATED and all orbit fields 0. Binary boxes: fd = fdd = 0 (no spin-down in v1). */
    vn_source_kind source;
    double orb_a[2];         /* a sin i [light-s] */
    double orb_tasc[2];      /* time of ascending node T_asc [GPS s, SSB] */
    double orb_porb[2];      /* orbital period [s] */
    /* Additive field: 1 = exact curved braking region (plan box.fdd.region "curved"): with VN_FDD_BRAKING and a
       per-tile box, every bank keeps only the lattice points whose axis-aligned covering box meets
       n_lo fd^2 / f <= fdd <= n_hi fd^2 / f (per-column f interval, bank.c); 0 = the per-tile braking polytope only */
    int32_t fdd_curved;
    /* Additive field: > 0 = age-consistent cap of the braking rule (plan box.fdd.age_tau_s, per-tile boxes): every
       source with a constant braking index n >= 0 and a true age >= fdd_age_tau_s [s] has
       fdd <= |fd| / fdd_age_tau_s + fd^2 / f (docs/method.md); 0 = off (plans without the key decode as before) */
    double fdd_age_tau_s;
} vn_box;

typedef struct {
    vn_resampler_kind resampler;
    int32_t taps;            /* WLS taps: 12 (default) or 16 */
    double fs_over_band;     /* output rate / tile bandwidth, >= 1.25 */
    vn_dechirp_kind dechirp;
    int32_t merge_detectors; /* 1: one merged (x_a, x_b) series for all detectors */
    vn_noise_kind noise;
    int32_t median_bins;     /* running-median width (VN_NOISE_RUNNING_MEDIAN) */
    double tile_df_hz;       /* tile width in f */
    double tile_dfd;         /* tile height in fd [Hz/s]; <= 0: whole fd range */
    double tile_dfdd;        /* tile depth in fdd [Hz/s^2]; <= 0: whole fdd range */
    double halo_hz;          /* SFT read halo; < 0: auto (Doppler 1.06e-4 f_max + filter support) */
    int32_t resampler_impl;  /* ABI 3 (P1): implementation id of ("pass", resampler kind); 0 = "default" */
    /* ABI 5: orbital tile size of binary boxes (plan: prep.tile.da_lts / dtasc_s); <= 0: whole range */
    double tile_da_lts;      /* tile width in a sin i [light-s] */
    double tile_dtasc_s;     /* tile width in T_asc [s] */
    /* ABI 5 additive: running-median floor estimator (plan: prep.median_bias).
     * 0 "lal": median of the window incl. the bin itself / LAL bias (E[median]); E[|X|^2/S^] ~ 1.010 and the per-SFT
     *   weight correlation lift the statistic by kappa ~ 1.011-1.026 in Gaussian noise (legacy).
     * 1 "unbiased": leave-self-out lower median scaled by 1/E[1/X_(k:n)] (exact E[S/S^] = 1) times the residual
     *   weight-correlation factor (1 + k_res(W, n_core)): Gaussian-noise statistic scale 1 to ~1e-4.
     * Plan default: a plan without prep.median_bias decodes to 1 ("unbiased") when data.noise is
     * "running_median" and to 0 otherwise (the field is unused with known noise). A zero-initialised spec passed
     * directly to the prep is "lal". */
    int32_t median_bias;
    /* ABI 5 additive: fill of masked SFT bins (plan: prep.mask_fill).
     * 0 "zero" (default): masked bins are zero; 1 "noise": unit-variance complex Gaussian noise, a pure function of
     * (mask_fill_seed, detector, SFT start, bin) (src/prep/mask_fill.h), CPU and GPU prep. */
    int32_t mask_fill;
    uint64_t mask_fill_seed; /* set by the plan decoder from rng.seed when mask_fill = 1 */
} vn_prep_spec;

typedef struct {
    vn_segsel_kind kind;
    int32_t count;           /* number of segments selected */
    const int32_t *list;     /* VN_SEGSEL_LIST: indices in the global partition of the window, [count] */
} vn_seg_sel;

typedef struct {
    int32_t index;           /* position in plan.spectra[] */
    vn_spectra_kind kind;
    vn_emission emit;
    double T_seg;            /* segment length [s] */
    int32_t n_seg;           /* segments computed (from segments) */
    vn_seg_sel segments;
    int32_t P;               /* FFT oversampling 1, 2, 4, 8, 16 */
    int32_t n_col_fd;        /* drift columns in fd */
    int32_t n_col_fdd;       /* drift columns in fdd (1 = none) */
    int32_t pad_bins;        /* halo bins each side (max shift) */
    int32_t sc_R;            /* SC-A filter half-width R; 0 = per column from the plan rule (spectra_internal.h) */
    vn_storage storage;
    vn_shift_kind subbin_shift; /* VN_SHIFT_NONE or VN_SHIFT_PER_SEGMENT */
    uint32_t rng_stream;
    int32_t lazy;            /* 1: computed on demand for survivors (zoom, coh_span) */
    double read_factor;      /* zoom: data read up to read_factor x T_read on survivors (1 = none) */
    int32_t phase64;         /* ABI 2 (B2): 1 = fp64 phase evaluation (set by the decoder per prec.h R2) */
    int32_t impl;            /* ABI 3 (P1): implementation id of ("spectra", kind); 0 = "default" */
    /* ABI 4 (APPROXIMATE, opt-in): fft_seg power only; a detector term of a segment is used only if it has at least
       ceil(min_valid_frac x n_seg_samp) valid samples (0 = any valid sample, the default) */
    double min_valid_frac;
    /* ABI 5 (opt-in, CPU only): detector combination of a power provider (fft_seg, sc_a).
       VN_ANT_PER_DETECTOR (0, default): one chi2_2 term per segment and detector.
       VN_ANT_AB (1): one chi2_2 term per segment: the detectors projected on the principal axis of the segment's
       antenna matrix (A, B, C), normalised per sample to unit variance (dominant-response 2-dof statistic).
       VN_ANT_F (2, sc_a power only; CPU and cuda_sc_a): one chi2_4 term per segment: the 4-dof F-statistic of the
       a, b demodulated channels with the exact window-weighted 2x2 covariance (no antenna-modulation loss). */
    int32_t antenna;
    /* ABI 5 additive (segment weighting, APPROXIMATE, opt-in, CPU only; keep_n = 0 = off, the default): explicit term
       keep mask of a per-detector power provider (fft_seg / sc_a power, antenna per_detector).  The term of resolved
       provider segment s and detector d is summed only if keep_mask[s * n_det + d] != 0 (indices >= keep_n: kept).
       A dropped term behaves exactly like a min_valid_frac-masked term: no FFT, no power, not counted by adapt_dof.
       Antenna 'f': one entry per resolved segment s (keep_mask[s]); a dropped segment is an empty segment
       (zero output, seg_active 0, not counted by adapt_dof). */
    int32_t keep_n;
    const int32_t *keep_mask;
    /* ABI 5 additive (per-term weights, opt-in, CPU only; weight_n = 0 = off, the default): the power of the term
       of resolved provider segment s and detector d is multiplied by term_weight[s * n_det + d] (in (0, 1]; indices
       >= weight_n: 1).  Per-detector power providers only; the stage null law is then a weighted chi2 sum (no
       adapt_dof; thresholds and certificate from python/vernier/weighted_chi2.py). */
    int32_t weight_n;
    const float *term_weight;
    /* ABI 5 additive (opt-in, CPU only): per-segment random fd-column offset
       (VN_SHIFT_NONE = off, default; VN_SHIFT_PER_SEGMENT = uniform shift in [-0.5, 0.5) dfd per segment from
       VN_RNG_COLUMN_SHIFT, with no-clamping spacing W / (n_col_fd - 1); requires fstat_seg, n_col_fd >= 2, n_col_fdd == 1). */
    vn_shift_kind col_shift;
} vn_spectra_spec;

#define VN_ANT_PER_DETECTOR 0
#define VN_ANT_AB 1
#define VN_ANT_F 2

typedef struct {
    vn_combiner_kind kind;
    vn_combiner_variant variant;
    vn_backend backend;
    int32_t N;               /* N_k blocks combined incoherently (1 = coherent) */
    int32_t G;               /* COH_SEGCOMB: fine segments per block (T_k = G T_seg); 1 otherwise */
    int32_t tree_L, tree_G_inc, tree_Ms, tree_TF;   /* INCOH_TREE: levels, leaf collapse, cubic sharing, tile */
    int32_t delta_minus, delta_plus;                 /* MAXPLUS_TRACK: step tolerance in cells (0, 0 = rigid) */
    int32_t J;               /* MAXPLUS_TRACK: number of allowed jumps (0 or 1) */
    int32_t J_cells;         /* MAXPLUS_TRACK: maximum jump size in cells */
    int32_t impl;            /* ABI 3 (P1): implementation id of (kind, variant); 0 = "default" */
    /* ABI 5 (APPROXIMATE, opt-in, COH_SEGCOMB rec only; bt_P = 0 = off, the default): shared block table.
       Children of one parent (a run of equal tpl->parent) read, per block g, the block 2F of the parent group's
       reference template (fd_ref, fdd_ref = midpoints of the group's (fd, fdd) ranges) at the nearest cell of the grid
       nu = (c + u_g) / (bt_P T_k) around the child's frequency nu(t_g) at the block centre t_g; stat = sum_g of these
       genuine block 2F values (null law chi2_4N unchanged). u_g = 0 (bt_shift 0) or U[0,1) per block from the stream
       (bt_seed, purpose VN_RNG_BLOCKTAB) (bt_shift 1). A group whose fd / fdd half-range exceeds bt_hr_fd / bt_hr_fdd
       (the certified drift bound; <= 0 = no bound) or that lacks parent ids runs the exact kernel. CPU only: the GPU
       paths return VN_ENOTIMPL for such stages (host fallback). */
    int32_t bt_P;
    int32_t bt_shift;
    double bt_hr_fd, bt_hr_fdd;
    uint64_t bt_seed;
    /* ABI 5 additive: COH_SEGCOMB block statistic (plan: combine.stat). 0 = "2f": sum of the
       blocks' 2F; 1 = "lmax2": largest eigenvalue of W = sum_b w_b w_b^H, w_b = sqrt(2) M_b^{-1/2} (Fa, Fb)_b
       (shared polarisation; null law: largest eigenvalue of a complex Wishart CW_2(n_blocks, 2 I)) */
    int32_t stat;
} vn_combine_spec;

typedef struct {
    vn_bank_kind kind;
    vn_bank_kind lattice;    /* VN_BANK_CHILDREN: the child lattice kind; otherwise = kind */
    vn_metric_kind metric;
    double mu;               /* maximum mismatch (covering radius^2 in the metric) */
    vn_shift_kind shift;
    vn_enclosure_kind enclosure;
    int32_t win[VN_NDIM];    /* VN_ENCL_RECT_WINDOW: half-widths in lattice steps */
    int32_t f_stride_q0;     /* A3* contraction to an integer f stride (I100: q0), 0 = none */
    double contraction;      /* contraction factor (I100: 0.915), 0 = none */
    int64_t m_max;           /* certified bound on children per parent (0 for stage 0) */
    int64_t K_max;           /* certified bound on templates per tile, 0 = take from the certificate at run time */
    uint32_t rng_stream;
    /* ABI 3 (R1): geometry from the stage's spectra and segments, filled by the plan decoder (0 = not used) */
    double f_bin_hz;            /* 1/(P T_seg) of spectra[stage.spectra]; > 0 enables the integer f stride of a3star /
                                   a2star (q = f_stride_q0, or floor(a / (U00 f_bin)) with contraction > 0: I100 Lemma
                                   F3); fftgrid and rect_fmean use it as the f step when step[0] = 0 */
    double step[VN_NPHYS];      /* fftgrid / rect_fmean steps (f, fd, fdd) [Hz, Hz/s, Hz/s^2]; fd, fdd = tile height /
                                   provider columns (0 = dimension unused); 0 for lattices */
    double t_centre;            /* centre of the stage's segments minus refTime [s] (metric frame shift); 0 = centred */
    double nest_cell[VN_NPHYS]; /* shift "nested" on rectangular grids: physical cell of the coarse grid of the nest */
    /* ABI 3 (I7b): rect_window offsets [win_lo, win_hi] in child steps around the parent's rounded child coordinates,
       per dimension; the decoder fills them from `win` (a number w gives [-w, w], a pair [lo, hi] is taken as is).
       All zero: [-win, win] (specs built without the decoder). */
    int32_t win_lo[VN_NDIM], win_hi[VN_NDIM];
    /* ABI 3 (I4): 1 = rectangular bank anchored on the provider's bins and columns (nodes coincide with them, no
       fd/fdd padding, whole-column shift only); set by the decoder for fftgrid / rect_fmean banks of power-spectra
       stages. 0: box-centred lattice with the random sub-cell shift (coherent stages, lattices). */
    int32_t anchored;
    /* ABI 5 additive: A3* lattice orientation of a stage-0 a3star bank. 0 = cube axis
       [100] along f (default, bit-identical); 1 = body diagonal [111] along f: gen = U^-1 diag(kappa, 1, 1) M (a/2) with
       M = R S (S a parity-lattice automorphism sending (2,0,0) to (1,1,1), R a rotation; M upper triangular, det 1), so
       the f step of the uncontracted lattice is sqrt(3)/2 of the [100] step and the lattice stays A3* with covering
       radius sqrt(mu); the f contraction acts along the whitened f axis (row 0 of M), which only shortens distances. */
    int32_t orient;
    /* Additive fields (zero = unused): VN_ENCL_PATTERN children are the points of the refined child lattice
       gen / pattern_M nearest to y + pattern_M o_j (y = the parent in fine child coordinates, o_j = the pattern
       offsets in the child lattice's c space, pattern[3 j + d], decoder-owned). pattern_tmax: certified bound on
       mismatch / mu of a source to its nearest pattern child (incl. the rounding to the fine lattice); the next
       stage encloses a pattern parent with mu * pattern_tmax instead of the lattice covering mu. */
    int32_t pattern_k, pattern_M;
    const double *pattern;
    double pattern_tmax;
} vn_bank_spec;

typedef struct {
    vn_select_kind kind;
    float x;                 /* threshold; compared with VN_PASSES (prec.h R7) */
    double q;                /* VN_SEL_CHI2_TAIL: pass fraction */
    int32_t dof;             /* degrees of freedom of the null law (4 N_k for rigid sums) */
    double alpha;            /* VN_SEL_UNION_FINAL: false-alarm level of the box */
    int64_t cap_per_tile;    /* 0 = none */
    int64_t cap_per_cluster; /* 0 = none */
    vn_overflow_policy overflow;
    int32_t cluster_radius[VN_NDIM]; /* neighbour radius in lattice steps for clustering */
    /* ABI 4 (APPROXIMATE, opt-in): 1 = the executor counts the stage statistic's ACTIVE dof d_act on each tile (2 per
       provider segment x detector term with data, fft_seg power providers) and uses x = Q^-1_{chi2, d_act}(q_t)
       instead of x (the plan's x stays the full-coverage threshold, recorded in the report) */
    int32_t adapt_dof;
    double q_t;              /* per-template null tail of the adapted threshold (adapt_dof) */
} vn_select_spec;

typedef struct {
    int32_t k;
    double T;                /* coherence time T_k [s] */
    double L;                /* span L_k [s] */
    int32_t N;               /* N_k = L_k / T_k */
    int32_t spectra;         /* index into plan.spectra[] */
    vn_seg_sel segments;     /* which N_k blocks of length T_k inside the window */
    vn_combine_spec combine;
    vn_bank_spec bank;
    vn_select_spec select;
} vn_stage_spec;

vn_status vn_plan_load_json(const char *json, size_t n, vn_plan **out);  /* VN_ESCHEMA on a schema violation */
void vn_plan_free(vn_plan *p);
vn_status vn_plan_sha256(const vn_plan *p, char out[VN_SHA256_HEX]);
int32_t vn_plan_n_stages(const vn_plan *p);
int32_t vn_plan_n_spectra(const vn_plan *p);
vn_status vn_plan_box(const vn_plan *p, vn_box *out);
vn_status vn_plan_prep(const vn_plan *p, vn_prep_spec *out);
vn_status vn_plan_spectra(const vn_plan *p, int32_t i, vn_spectra_spec *out);
vn_status vn_plan_stage(const vn_plan *p, int32_t k, vn_stage_spec *out);
vn_status vn_plan_seed(const vn_plan *p, uint64_t *seed);

/* ------------------------------------------------------------------------------------------------------------------
 * Data: SFT set or raw arrays, timing tables, noise floors, line masks
 * ---------------------------------------------------------------------------------------------------------------- */
typedef struct {            /* per detector: t_det -> SSB on a regular grid (60 s), fp64 (prec.h R1) */
    vn_gps_t t0_gps;
    double dt;
    int64_t n;
    const double *delay;    /* SSB delay Delta(t) [s] */
    const double *ddelay;   /* dDelta/dt */
    const double *a, *b;    /* antenna pattern functions for the box sky position */
} vn_timing_table;

typedef struct {
    int32_t det;            /* detector index */
    double f_lo, f_hi;      /* [Hz] */
    vn_gps_t t_lo, t_hi;    /* time range; t_lo = t_hi = 0: whole window */
} vn_line_mask;

typedef struct {            /* raw SFT bins of one detector (T0/T2 npz, or a block read by vn_sft_read) */
    char detector[4];       /* "H1", "L1", ... */
    int64_t n_sft;
    double T_sft;           /* [s] */
    double df;              /* = 1 / T_sft */
    int64_t k0;             /* index of the first bin: f = (k0 + j) df */
    int32_t n_bins;
    const vn_gps_t *t_start;   /* [n_sft] */
    const vn_cf32 *bins;       /* [n_sft][n_bins], LAL normalisation E|X|^2 = T_sft S_n / 2 */
    const double *sqrt_sn;     /* [n_sft] noise floor per SFT, or NULL: data.sqrt_sn_known */
} vn_sft_block;

typedef enum { VN_DATA_SFT_FILES = 0, VN_DATA_ARRAYS = 1 } vn_data_source;

typedef struct {
    vn_data_source source;
    int32_t n_det;
    const char *const *sft_paths;  /* VN_DATA_SFT_FILES: SFT v3 files (all detectors) */
    int64_t n_paths;
    vn_sft_block arrays[VN_MAX_DET];   /* VN_DATA_ARRAYS */
    vn_timing_table timing[VN_MAX_DET];
    vn_noise_kind noise;
    double sqrt_sn_known[VN_MAX_DET];  /* VN_NOISE_KNOWN */
    const vn_line_mask *masks;
    int64_t n_masks;
} vn_data_desc;

vn_status vn_data_open(const vn_data_desc *desc, vn_data **out);  /* copies descriptors, not the bins */
void vn_data_free(vn_data *d);
/* SHA-256 over timestamps, detectors, noise floors and weights: the data layout the certificate is for. */
vn_status vn_data_layout_sha256(const vn_data *d, char out[VN_SHA256_HEX]);

/* Native SFT v3 reader (no LAL at run time): bins in [f_lo, f_hi] of all files; arrays allocated in the arena. */
typedef struct {
    vn_sft_block block;
    char path_sha256[VN_SHA256_HEX];   /* provenance */
} vn_sft_read_result;
vn_status vn_sft_read(const char *const *paths, int64_t n_paths, const char *detector, double f_lo, double f_hi,
                      vn_arena *arena, vn_sft_read_result *out, vn_counters *cnt);

/* ------------------------------------------------------------------------------------------------------------------
 * Tiles: f x fd (x fdd) cells of the box, each de-chirped along its centre track during preparation
 * ---------------------------------------------------------------------------------------------------------------- */
typedef struct {
    int64_t id;
    double f[2], fd[2], fdd[2];     /* tile extent at refTime */
    double f_c, fd_c, fdd_c;        /* centre track used for de-chirping (prec.h R1: fp64) */
    double band_hz;                 /* W_tile after de-chirping */
    double read_lo_hz, read_hi_hz;  /* SFT band read, incl. Doppler halo and filter support */
    int32_t sky_patch;              /* 0 in v1 */
    /* ABI 5: orbital cell of a binary tile (all 0 for isolated tiles). The tile's band series is resampled
       to the source frame of the centre orbit (a_c, tasc_c, porb_c); orb_* are the cell extents. */
    double orb_a[2], orb_tasc[2], orb_porb[2];
    double a_c, tasc_c, porb_c;
} vn_tile_geom;

vn_status vn_plan_n_tiles(const vn_plan *p, const vn_data *d, int64_t *n);
vn_status vn_plan_tile(const vn_plan *p, const vn_data *d, int64_t tile, vn_tile_geom *out);

/* ------------------------------------------------------------------------------------------------------------------
 * Primitive data structures
 * ---------------------------------------------------------------------------------------------------------------- */
/* Band series of one tile (output of the barycentring pass). Split complex (SoA) for the AVX2 resampler and phasor
 * recurrences; FFTs use FFTW's guru split interface.
 *   re, im:   [n_det][n_chan][stride] fp32, 64-B aligned rows (stride >= n_samp, multiple of VN_ROW_PAD_FLOATS)
 *   weight:   unmerged [n_det][2][stride] fp32 per sample (a sqrt(w), b sqrt(w)) (antenna x relative noise weight;
 *             0 in gaps); merged [3][stride] = (sum_X a~^2, sum_X b~^2, sum_X a~ b~)
 *   valid:    [n_det][ceil(n_samp / 64)] bitmask, bit = 1 for a sample with data
 * n_chan = 1: whitened z per detector (x_a = weight[0] z, x_b = weight[1] z); n_chan = 2: (x_a, x_b) for F-statistic
 * spectra. merged = 1: one pseudo-detector (n_det = 1, n_chan = 2) holding (x_a, x_b) = sum_X (a~_X z_X, b~_X z_X). */
typedef struct {
    int32_t n_det, n_chan, merged;
    int64_t n_samp, stride;
    vn_gps_t t0_gps;          /* time of sample 0 (SSB) */
    double dt;                /* sample interval [s] */
    double f_het;             /* heterodyne frequency [Hz] (tile f_c at refTime when de-chirped) */
    vn_gps_t ref_time_gps;
    double scale[VN_MAX_DET]; /* ingress rescale factor per detector (prec.h R3) */
    float *re, *im;
    float *weight;
    uint64_t *valid;
} vn_bandseries;

/* Segment spectra of one provider on one tile.
 *   POWER:   data = fp32 [n_seg][n_col][stride], row = halo pad_bins + n_bins + pad_bins, stride multiple of 16
 *   COMPLEX: data = fp32 [n_det_out][n_seg][n_col][stride][4] with (Fa_re, Fa_im, Fb_re, Fb_im) per bin
 * Frequency convention (end-to-end baseband relative to f_het):
 *   Column c has spin-down offset (col_fd[c], col_fdd[c]) relative to the band-series de-chirp track (tile fd_c, fdd_c).
 *   k0[s] is a signed baseband bin index relative to f_het; bin j of segment s (j in [0, n_bins + 2*pad_bins)) has
 *   baseband frequency nu = (k0[s] + j - pad_bins + subbin_u[s]) / (P T_seg) and physical frequency f_het + nu. */
typedef struct {
    vn_emission emit;
    int32_t n_seg, n_col, n_bins, pad_bins, P;
    int32_t n_det_out;        /* COMPLEX: 1 (detector-combined, v1) or n_det (per-detector statistics, later) */
    int64_t stride;
    double T_seg;
    int32_t centred;          /* 1: stores 2F - 4 (only with VN_STORE_F16C, reserved) */
    double f_het;
    vn_gps_t ref_time_gps;
    double *t_mid;            /* [n_seg] segment midpoints relative to refTime [s] */
    double *col_fd, *col_fdd; /* [n_col] */
    double *subbin_u;         /* [n_seg] in [0, 1), 0 if no sub-bin shift */
    double *abc;              /* [n_seg][3] F-statistic norms A, B, C per segment (fp64) */
    int64_t *k0;              /* [n_seg] first baseband bin index (signed, relative to f_het) */
    uint8_t *seg_active;      /* [n_seg] 0 for empty or ill-conditioned segments */
    float *data;
    double *col_fd_u;         /* [n_seg] per-segment fd-column shift in [-0.5, 0.5) dfd, or NULL when col_shift == none */
    double col_dfd;           /* fd-column spacing [Hz/s] */
} vn_segspectra;

/* Request for lazily computed spectra (zoom, coh_span): one (segment, column, half-open baseband bin range [bin_lo, bin_hi))
 * where bin k denotes baseband frequency k / (P T_seg) relative to bs->f_het (physical frequency f_het + k / (P T_seg)). */
typedef struct { int32_t seg, col; int64_t bin_lo, bin_hi; } vn_spectra_request;

/* Templates and survivors (SoA). Lattice coordinates c[d][i] are in the stage's bank; lam[d][i] are the physical
 * offsets (f - f_c, fd - fd_c, fdd - fdd_c) at refTime from the tile's centre track, fp64. */
typedef struct {
    int64_t n, cap;
    int32_t *c[VN_NDIM];
    double *lam[VN_NPHYS];
    int64_t *parent;          /* index into the previous stage's survivors; -1 at stage 0 */
    uint32_t *shift_id;       /* random-shift draw index (replay) */
} vn_templates;

enum {
    VN_SF_CAP_DECLARED = 1u << 0,  /* member of a cluster declared by a cap overflow */
    VN_SF_CLUSTER_HEAD = 1u << 1,  /* loudest member of its cluster */
    VN_SF_OUT_OF_BOX = 1u << 2,    /* outside the nominal final bank: never declared */
    VN_SF_FOLLOWUP = 1u << 3,      /* queued for a dedicated follow-up plan */
    VN_SF_DECL_KEPT = 1u << 4      /* one of the loudest members of a declared cluster, kept as a parent of the next
                                      stage (declare-follow, VERNIER_DECLARE_FOLLOW); the cluster is still reported */
};

typedef struct {
    vn_templates t;
    float *stat;              /* stage statistic */
    uint32_t *flags;          /* VN_SF_* */
    uint32_t *cluster;        /* cluster id, 0 = none */
    int32_t *aux;             /* MAXPLUS_TRACK: end cell of the best track; unused otherwise (may be NULL) */
    int32_t stage;
} vn_survivors;

/* A stage bank realised on a tile: lam = origin + gen (c + shift), gen columns are the basis vectors in
 * physical units; enumeration runs over the integer box [lo, hi) and keeps points inside the (padded) box. */
typedef struct {
    vn_bank_kind kind;
    int32_t ndim;
    double gen[VN_NPHYS][VN_NPHYS];
    double origin[VN_NPHYS];
    double shift[VN_NPHYS];
    int32_t lo[VN_NDIM], hi[VN_NDIM];
    uint32_t shift_id;
    int32_t anchored;        /* ABI 3 (I4): nodes on the provider's bins / columns; padding along f only */
    int32_t orient;          /* ABI 5 additive: vn_bank_spec.orient of an a3star bank (covering ellipsoid) */
    int32_t is_pattern;      /* ABI 5 additive: 1 = fine Z^3 pattern bank (no A3* parity filter) */
    double pat_cover_Q[VN_NPHYS][VN_NPHYS]; /* mu * pattern_tmax * G^-1 covering ellipsoid for R2/R3 box padding */
} vn_bank_tile;

vn_status vn_templates_alloc(vn_arena *a, int64_t cap, vn_templates *out);
vn_status vn_survivors_alloc(vn_arena *a, int64_t cap, int32_t stage, vn_survivors *out);

/* ------------------------------------------------------------------------------------------------------------------
 * Primitives (each callable on its own). Every primitive takes a thread-private vn_counters (may be NULL).
 * ---------------------------------------------------------------------------------------------------------------- */
/* prep */
vn_status vn_prep_bandseries(const vn_data *d, const vn_prep_spec *spec, const vn_box *box, const vn_tile_geom *tile,
                             vn_arena *arena, vn_bandseries *out, vn_counters *cnt);

/* spectra */
vn_status vn_spectra(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                     const vn_rng_stream *rng, vn_arena *arena, vn_segspectra *out, vn_counters *cnt);
/* Exact FFT length the provider uses for one segment of this tile at output rate fs [Hz]. */
int64_t vn_spectra_fft_size(const vn_spectra_spec *spec, const vn_tile_geom *tile, double fs);
/* Selected segment midpoints relative to refTime [s]. Returns the number of
 * selected segments, or -1 on error; writes up to cap entries when t_mid != NULL. */
int32_t vn_spectra_segments(const vn_spectra_spec *spec, const vn_bandseries *bs, double *t_mid, int32_t cap);
vn_status vn_spectra_lazy(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                          const vn_spectra_request *req, int64_t n_req, vn_arena *arena, vn_segspectra *out,
                          vn_counters *cnt);
/* ABI 3 (I3): FFTW wisdom of the spectra plan cache; follows FFTW's convention: returns 1 on success,
 * 0 on failure, NULL path, or without FFTW. */
int vn_fft_wisdom_import(const char *path);
int vn_fft_wisdom_export(const char *path);

/* combine. full_bank: streams the whole stage bank of a tile with the threshold compare fused; writes only
 * survivors (no full-bank output array). list: evaluates given templates (children). */
vn_status vn_combine_full_bank(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                               const vn_select_spec *sel, vn_arena *arena, vn_survivors *out, vn_counters *cnt);
/* Full-bank entry point used by the executor. Columns are enumerated with vn_bank_column on
 * (box, tile), so the tiles of a tiling evaluate the padded-box bank exactly once (count = twin). vn_combine_full_bank
 * is the box-less fallback (parity-aware enumeration of the bank's integer box [lo, hi)). */
vn_status vn_combine_full_bank_x(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                                 const vn_box *box, const vn_tile_geom *tile, const vn_select_spec *sel,
                                 vn_arena *arena, vn_survivors *out, vn_counters *cnt);
vn_status vn_combine_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl, float *stat,
                          vn_counters *cnt);
/* MAXPLUS_TRACK: recompute the best track of survivor i (cells per block, [spec->N]). */
vn_status vn_maxplus_traceback(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_survivors *s, int64_t i,
                               int32_t *path, vn_counters *cnt);

/* bank. Conventions: vn_bank_tile.kind is the lattice kind (fftgrid, a3star, a2star, rect_fmean), never
 * children; shift_id = 0 and the shift draws are vn_rng_u01(rng, d), d = 0..2, on the stream (seed, stage,
 * VN_RNG_TILE_BOX, VN_RNG_BANK_SHIFT (stage 0) or VN_RNG_CHILD_SHIFT, bank.rng_stream). The tiles of
 * vn_plan_tile partition the padded-box bank exactly: adjacent tiles share bitwise-equal faces and edge tiles carry
 * the exact box bounds (fd age rule: tau_s, fdd age rule: tau_fdd_s, B3). */
vn_status vn_bank_realise(const vn_stage_spec *st, const vn_box *box, const vn_tile_geom *tile,
                          const vn_rng_stream *rng, vn_bank_tile *out);  /* R1 geometry from st->bank (ABI 3) */
vn_status vn_bank_count(const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile, int64_t *n);
/* ABI 3 (R2): members of a realised bank on its tile, column by column. For c_rest = (c1, c2, c3) the members are
 * c0 = *c0_lo, *c0_lo + *c0_step, ..., <= *c0_hi (empty when *c0_lo > *c0_hi). The union over the tiles of a tiling
 * is the padded-box bank, every point exactly once. Full-bank combiners MUST enumerate columns through this. */
vn_status vn_bank_column(const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile, const int32_t c_rest[3],
                         int32_t *c0_lo, int32_t *c0_hi, int32_t *c0_step);
/* ABI 3 (R3): 1 if the point c lies in the padded box (tile_faces = 0) or in the tile's share of it (tile_faces = 1) */
int vn_bank_contains(const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile, const int32_t c[VN_NDIM],
                     int tile_faces);
/* Children of parents [i0, i1) in the child stage's bank; VN_ECONFORM if a parent has more than m_max children.
 * Bounding-rectangle clipping only: children are clipped to the child bank's integer box [lo, hi). */
vn_status vn_children(const vn_stage_spec *child_stage, const vn_bank_tile *child_bank, const vn_stage_spec *parent_stage,
                      const vn_survivors *parents, int64_t i0, int64_t i1, vn_arena *arena, vn_templates *out,
                      vn_counters *cnt);
/* ABI 3 (R4): vn_children clipped to the padded box (the exact final-bank region); *max_children (may be NULL) is
 * the largest child count of one parent before the clip (the m_max conformance number). The executor uses this. */
vn_status vn_children_box(const vn_stage_spec *child_stage, const vn_bank_tile *child_bank,
                          const vn_stage_spec *parent_stage, const vn_survivors *parents, int64_t i0, int64_t i1,
                          const vn_box *box, const vn_tile_geom *tile, vn_arena *arena, vn_templates *out,
                          vn_counters *cnt, int64_t *max_children);

/* select: caps, clusters and declarations in place; deterministic order afterwards. */
typedef struct {
    int64_t n_in, n_out, n_clusters, n_overflows, n_declared;
} vn_select_stats;
vn_status vn_select_apply(const vn_select_spec *spec, vn_survivors *s, vn_arena *arena, vn_select_stats *st,
                          vn_counters *cnt);
/* Sort survivors by (c[0..3], shift_id): deterministic order. End-to-end bit-identity across thread counts holds
 * with a fixed FFTW plan (VERNIER_FFTW_MODE=estimate or shared wisdom); default adaptive plans may differ by FFT
 * rounding at threshold edges. */
vn_status vn_survivors_sort(vn_survivors *s);
/* ABI 3 (R6): the same sort with its 3 x 8 n bytes of scratch from the caller's arena (released before returning);
 * scratch = NULL: a private temporary arena (= vn_survivors_sort). */
vn_status vn_survivors_sort_arena(vn_survivors *s, vn_arena *scratch);

/* ------------------------------------------------------------------------------------------------------------------
 * Executor
 * ---------------------------------------------------------------------------------------------------------------- */
enum {
    VN_EXEC_UNCERTIFIED = 1u << 0,  /* run without a certificate (report says "measured only") */
    VN_EXEC_NO_CHECKPOINT = 1u << 1,
    VN_EXEC_KEEP_SPECTRA = 1u << 2  /* debugging: keep stage spectra in the tile result */
};

typedef struct {
    int32_t nthreads;               /* OpenMP threads inside the tile; 0 = default */
    size_t arena_bytes;             /* memory bound of the tile, 0 = plan's bound */
    vn_backend backend;
    uint32_t flags;                 /* VN_EXEC_* */
    const char *cert_plan_sha256;   /* from the certificate; must equal vn_plan_sha256 unless UNCERTIFIED */
    const char *cert_data_sha256;   /* must equal vn_data_layout_sha256 unless UNCERTIFIED */
    const int64_t *cert_K;          /* [n_stages] certified template bounds per tile (conformance), or NULL */
    const char *checkpoint_dir;     /* NULL: none */
    const char *data_content_sha256; /* ABI 3 (I8): content id of the data (SHA-256 hex of the bins / SFT files), stored
                                        in each checkpoint; a resume with another content id is refused (VN_EHASH);
                                        NULL or "": unknown (checkpoints carry ""), e.g. the mock */
} vn_exec_opts;

typedef struct vn_tile_result vn_tile_result;

typedef struct {
    int64_t n;
    int32_t n_stages;
    double *f, *fd, *fdd;           /* [n] absolute template parameters at refTime (fp64) */
    float *stat;                    /* [n] final statistic */
    float *chain;                   /* [n][n_stages] statistics along the lineage */
    uint32_t *cluster, *flags;      /* [n] */
    int64_t *cluster_size;          /* [n] members of the candidate's cluster (loud clusters are summarised) */
    uint32_t *shift_id;             /* [n] */
    int64_t tile;
    /* ABI 5: orbit of each candidate for binary plans (fd = fdd = 0 there); NULL for isolated plans */
    double *a_lts, *tasc_gps, *porb_s; /* [n] */
} vn_candidates;

typedef struct {
    int32_t n_stages;
    int64_t evaluated[VN_MAX_STAGES];       /* templates evaluated per stage (<= K bound) */
    int64_t K_bound[VN_MAX_STAGES];
    int64_t max_children[VN_MAX_STAGES];    /* max children of one parent (<= m bound) */
    int64_t m_bound[VN_MAX_STAGES];
    int64_t survivors[VN_MAX_STAGES];
    int64_t cap_overflows[VN_MAX_STAGES];
    int64_t clusters_declared[VN_MAX_STAGES];
    float x_used[VN_MAX_STAGES];
    uint64_t seed;
    int32_t plan_hash_ok, data_hash_ok, counts_ok, thresholds_ok;
    int32_t certified;                      /* 1 iff plan_hash_ok, data_hash_ok, counts_ok, thresholds_ok */
    int32_t resumed;                        /* ABI 2 (B6): 1 if the tile result was loaded from a checkpoint */
    int32_t dof_used[VN_MAX_STAGES];        /* active dof of an adapt_dof stage on this tile (0 = plan's x) */
} vn_conformance;

/* ABI 2 (B1): thread-local message of the last failing call in this thread (field path, numbers); never NULL */
const char *vn_last_error(void);

vn_status vn_execute_tile(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                          vn_tile_result **out);
/* Pointers in cand stay valid until vn_tile_result_free. Any output pointer may be NULL. */
vn_status vn_tile_result_export(const vn_tile_result *r, vn_candidates *cand, vn_tile_counters *cnt,
                                vn_conformance *conf);
void vn_tile_result_free(vn_tile_result *r);

#ifdef __cplusplus
}
#endif

#endif /* VERNIER_H */
