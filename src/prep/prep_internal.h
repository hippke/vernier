/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * prep_internal.h -- internal interfaces of the prep package. Not included by other packages; the symbols
 * marked "test hook" are exported for the package's own tests (tests/unit/test_prep*), not part of the ABI.
 */
#ifndef VN_PREP_INTERNAL_H
#define VN_PREP_INTERNAL_H

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#include <stdio.h>
#include <time.h>

#include "vernier.h"

#define VN_EXPORT __attribute__((visibility("default")))

/* Thread-local error message helpers (defined in src/exec/plan.c). */
void vn_x_set_error(const char *fmt, ...);
void vn_x_clear_error(void);

/* ---- SHA-256 (FIPS 180-4): single copy in src/core; thin local wrappers ----------------------------------------- */
#include "../core/vn_sha256.h"
static inline void vn__sha256_init(vn_sha256_ctx *c) { vn_sha256_init(c); }
static inline void vn__sha256_update(vn_sha256_ctx *c, const void *data, size_t n) { vn_sha256_update(c, data, n); }
static inline void vn__sha256_hex(vn_sha256_ctx *c, char out[VN_SHA256_HEX]) { /* finalises */
    unsigned char d[32];
    vn_sha256_final(c, d);
    vn_sha256_tohex(d, out);
}
VN_EXPORT void vn__sha256_buf_hex(const void *data, size_t n, char out[VN_SHA256_HEX]); /* test hook */

/* ---- CRC-64 of the SFT format (LAL crc64, polynomial 0xD800000000000000, initial ~0) ---------------------------- */
uint64_t vn__crc64(const uint8_t *data, size_t n, uint64_t crc);

/* ---- SFT v3 files ---------------------------------------------------------------------------------------------- */
#define VN_SFT_HEADER_BYTES 48
typedef struct {                /* one SFT block inside a (merged) file */
    int32_t path;               /* index into the path list */
    int64_t offset;             /* file offset of the header */
    vn_gps_t t_start;
    double T_sft;
    int64_t k0;                 /* first_frequency_index */
    int32_t n_bins;
    int32_t comment_len;
    uint64_t crc;
    char detector[4];
    uint16_t windowspec;
} vn_sft_entry;

/* Scans the headers of all files (no bins read). Entries of all detectors, in file order; *out malloc'ed. */
vn_status vn__sft_scan(const char *const *paths, int64_t n_paths, vn_sft_entry **out, int64_t *n_out);
/* Reads bins [k_lo, k_lo + n) of one entry into dst (complex64, as stored); VN_EFORMAT if outside the block. */
vn_status vn__sft_read_bins(FILE *f, const vn_sft_entry *e, int64_t k_lo, int32_t n, vn_cf32 *dst);
/* Verifies the CRC-64 of one SFT block (header with crc field 0, comment, data). */
VN_EXPORT vn_status vn__sft_check_crc(const char *path, int64_t offset); /* test hook */

/* ---- data set -------------------------------------------------------------------------------------------------- */
typedef struct {
    char name[4];
    int64_t n_sft;
    double T_sft;
    vn_gps_t *t_start;          /* [n_sft], owned */
    double *sqrt_sn;            /* [n_sft] owned copy, or NULL (known floor) */
    /* VN_DATA_ARRAYS: bins of the caller (not copied) */
    int64_t k0;
    int32_t n_bins;
    const vn_cf32 *bins;
    /* VN_DATA_SFT_FILES: entries of this detector, sorted by t_start */
    vn_sft_entry *ent;          /* [n_sft], owned */
    vn_timing_table timing;     /* descriptor copy; arrays are the caller's */
} vn_data_det;

struct vn_data {
    vn_data_source source;
    int32_t n_det;
    vn_data_det det[VN_MAX_DET];
    char **paths;               /* owned copies */
    int64_t n_paths;
    vn_noise_kind noise;
    double sqrt_sn_known[VN_MAX_DET];
    vn_line_mask *masks;        /* owned copy */
    int64_t n_masks;
    int layout_sha_valid;       /* cached vn_data_layout_sha256 (vn_data is immutable after open) */
    char layout_sha[VN_SHA256_HEX];
};

/* ---- timing (src/prep/timing.c) -------------------------------------------------------------------------------- */
/* Evaluates the table at detector time t (cubic Hermite delay / derivative, Catmull-Rom a and b). Any output may be
 * NULL. Outside the table the end cell is extrapolated (callers check the range first). */
VN_EXPORT void vn__timing_eval(const vn_timing_table *tt, vn_gps_t t, double *delay, double *ddelay, double *a,
                               double *b); /* test hook */
/* Detector time t_det with t_det + delay(t_det) = tau (fixed-point iteration, converges to < 1e-12 s). */
VN_EXPORT vn_gps_t vn__timing_det_time(const vn_timing_table *tt, vn_gps_t tau); /* test hook */
int vn__timing_covers(const vn_timing_table *tt, vn_gps_t t0, vn_gps_t t1);

/* ---- WLS fractional-delay filter (src/prep/wls.c) ----------------------------------------------------------- */
#define VN_WLS_QT 512            /* table rows over the fractional delay [0, 1]; linear interpolation between rows */
#define VN_WLS_FAST_QT 128       /* L1-resident fast table rows (192 B/row * 128 = 24 KB; Gauss-Legendre L2 fit) */
#define VN_WLS_MAXTAP 16
typedef struct {
    struct {
        float k0[8];             /* c[0..1]: pre-duplicated taps 0..3, 4..7; c[2]: pre-dup 8..11 (12-tap) */
        float dk[8];             /* or compact involution {8,9,12,13,10,11,14,15} (16-tap, balances load & P5) */
    } c[3];
} vn_wls_row;
/* Compact 64-B-aligned AVX-512 fast table row (128 B/row * 128 = 16 KB L1D, power-of-2 row stride):
 * - 12-tap: k0/dk[0..15] = {t0,t8, t1,t9, t2,t10, t3,t11, t4,0, t5,0, t6,0, t7,0} so vmovsldup gives
 *   pre-duplicated taps 0..7 (ZMM) and vmovshdup on low 256 gives taps 8..11 (YMM), bit-identical to vn_wls_row.
 * - 16-tap: k0/dk[0..15] = {t0,t8, t1,t9, ..., t7,t15} (vmovsldup = taps 0..7, vmovshdup = taps 8..15). */
typedef struct {
    float k0[16];
    float dk[16];
} vn_wls_row512;
/* Table [(QT + 1)][ntap_pad] fp32, ntap = 2 W taps at offsets m = -W + 1 .. W (sample n0 + m for position n0 + u),
 * padded with zeros to ntap_pad = 16. fmax: passband edge in cycles per input sample (< 0.5). */
vn_status vn__wls_table(int32_t ntap, double fmax, float *tab);
/* Cached immutable fast WLS table (64-B aligned, VN_WLS_FAST_QT rows of (k0, dk)), thread-safe via vn_x_fftw_lock. */
vn_status vn__wls_fast_table(int32_t ntap, double fmax, const vn_wls_row **rows_out);
vn_status vn__wls_fast_table_512(int32_t ntap, double fmax, const vn_wls_row512 **rows_out);
/* Kaiser-windowed sinc low-pass (odd length 2 h + 1, unit DC gain): cutoff fc and Kaiser beta, cycles per sample. */
void vn__kaiser_lowpass(int32_t h, double fc, double beta, double *taps);
double vn__kaiser_beta(double atten_db);
int32_t vn__kaiser_halflen(double atten_db, double transition);  /* transition in cycles per sample */

/* ---- the pass (src/prep/bandseries.c) -------------------------------------------------------------------------- */
enum {
    VN_PREP_OPT_LAL_TIMING = 1u << 0,  /* LAL resampling conventions: per-SFT linear t_det(tau) about the SFT midpoint
                                          and per-SFT constant a, b (XLALBarycentricResampleMultiCOMPLEX8TimeSeries) */
    VN_PREP_OPT_T0 = 1u << 1,          /* use opts.t0_gps as the time of output sample 0 (default: refTime grid) */
    VN_PREP_OPT_N = 1u << 2,           /* use opts.n_samp output samples */
    VN_PREP_OPT_CONST_AB = 1u << 3,    /* per-SFT constant a, b only */
    VN_PREP_OPT_LAL_BAND = 1u << 4,    /* LAL detector series: bins k_c - n_half .. k_c + n_half, n_fft = 2 n_half + 1,
                                          fixed heterodyne bin k_c, Hamming-windowed sinc with Dterms terms
                                          (XLALSincInterpolateCOMPLEX8TimeSeries) */
    VN_PREP_OPT_REF_WLS = 1u << 5,     /* force the original unfused WLS code path (reference / regression checks) */
    VN_PREP_OPT_ZEROFIR = 1u << 6      /* I10N-style Zero-FIR carrier-phase demodulator (APPROXIMATE, impl=2) */
};
typedef struct {
    uint32_t flags;
    vn_gps_t t0_gps;
    int64_t n_samp;
    int64_t lal_k_c;
    int32_t lal_n_half;
    int32_t lal_dterms;
} vn_prep_opts;

/* vn_prep_bandseries with test options (NULL = the public behaviour). Test hook. */
VN_EXPORT vn_status vn__prep_bandseries_opts(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                             const vn_tile_geom *tile, const vn_prep_opts *opts, vn_arena *arena,
                                             vn_bandseries *out, vn_counters *cnt);
/* Time-span helpers for the executor (T_read slicing and zoom read_factor > 1.0): zero-copy SFT subsetting. */
VN_EXPORT vn_status vn_x_data_span(const vn_data *d, double *t_lo, double *t_hi);
VN_EXPORT vn_status vn_x_prep_bandseries_span(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                              const vn_tile_geom *tile, double t_lo_gps, double t_hi_gps,
                                              vn_arena *arena, vn_bandseries *out, vn_counters *cnt);
VN_EXPORT vn_status vn_x_prep_bandseries_span_mode(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                         const vn_tile_geom *tile, double t_lo_gps, double t_hi_gps, int mode,
                                         vn_arena *arena, vn_bandseries *out, vn_counters *cnt);
VN_EXPORT vn_status vn_x_data_ssb_span(const vn_data *d, double *tau_lo, double *tau_hi);
VN_EXPORT vn_status vn_x_base_window_span(const vn_data *d, double w_lo, double w_hi, double *lo, double *hi);
VN_EXPORT vn_status vn_x_bandseries_grid(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                         const vn_tile_geom *tile, int mode, double t_lo_gps, double t_hi_gps,
                                         double *t0_out, int64_t *n_samp_out, double *dt_out);

/* Running median over |X|^2 (fp64) with window w (odd); out[k] = median of the window centred on k (clamped at the
 * ends); LAL's bias of the median of w exponentials (alternating harmonic sum) is NOT applied here. */
VN_EXPORT void vn__running_median(const double *x, int64_t n, int32_t w, double *out, double *work); /* test hook */
VN_EXPORT double vn__rngmed_bias(int32_t w); /* test hook */
/* prep.median_bias = "unbiased": leave-self-out lower median, E[1/X_(k:n)] of Exp(1), divisor incl. the
 * residual weight-correlation factor, and the floor of one read window (legacy or unbiased; returns the divisor). */
VN_EXPORT void vn__running_median_loo(const double *x, int64_t n, int32_t w, double *out, double *work); /* test hook */
VN_EXPORT double vn__os_inv_mean(int32_t k, int32_t n);                                    /* test hook */
VN_EXPORT double vn__rm_unbiased_bias(int32_t w, int64_t n_core, double *k_res_out);      /* test hook */
double vn__rm_floor(const double *p2, int32_t nr, int32_t mwin, int32_t mode, int64_t n_core, double *med, double *work);
/* Noise fill of masked SFT bins (plan key prep.mask_fill; mask_fill.h, bandseries.c).
 * active = masks present and spec->mask_fill == "noise"; env_check refuses the removed VERNIER_MASK_FILL* switches. */
VN_EXPORT int vn__mask_fill_active(const vn_data *d, const vn_prep_spec *spec);
VN_EXPORT vn_status vn__mask_fill_env_check(void);

static inline double vn__now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return 1e9 * (double)ts.tv_sec + (double)ts.tv_nsec;
}

#endif /* VN_PREP_INTERNAL_H */
