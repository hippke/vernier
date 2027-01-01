/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * spectra_internal.h -- internal declarations for coherent spectra providers.
 */
#ifndef VN_SPECTRA_INTERNAL_H
#define VN_SPECTRA_INTERNAL_H

#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <time.h>

#include "vernier.h"

#ifdef VN_HAVE_FFTW
#include <fftw3.h>
#endif

#if !defined(VN_SCALAR) && defined(__AVX2__)
#define VN_USE_AVX2 1
#include <immintrin.h>
#else
#define VN_USE_AVX2 0
#endif

#if defined(VN_CG)
#if defined(__has_include)
#if __has_include(<valgrind/callgrind.h>)
#include <valgrind/callgrind.h>
#define VN_CG_ON  CALLGRIND_TOGGLE_COLLECT
#define VN_CG_OFF CALLGRIND_TOGGLE_COLLECT
#endif
#endif
#endif
#ifndef VN_CG_ON
#define VN_CG_ON  do {} while (0)
#define VN_CG_OFF do {} while (0)
#endif

#define VN_PI     3.14159265358979323846264338327950288
#define VN_TWO_PI 6.28318530717958647692528676655900577

#define VN_SC_A_RMAX_GEN 16

static inline double vn_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1.0e9 + (double)ts.tv_nsec;
}

static inline int vn_bs_is_valid(const vn_bandseries *bs, int32_t d, int64_t j) {
    if (!bs->valid) return 1;
    int64_t n_words = (bs->n_samp + 63) / 64;
    const uint64_t *row = bs->valid + (size_t)d * (size_t)n_words;
    return (int)((row[j >> 6] >> (j & 63)) & 1ULL);
}

/* Fast word-wise validity test for [a, a + len) of detector d:
 * returns 1 if every bit is 1, 0 if every bit is 0, -1 if mixed. */
static inline int vn_bs_range_valid_state(const vn_bandseries *bs, int32_t d, int64_t a, int64_t len) {
    if (len <= 0) return 0;
    if (!bs->valid) return 1;
    int64_t n_words = (bs->n_samp + 63) / 64;
    const uint64_t *row = bs->valid + (size_t)d * (size_t)n_words;
    int64_t j = a, b = a + len;
    int seen_one = 0, seen_zero = 0;
    if ((j & 63) != 0) {
        int64_t w_end = (j & ~63LL) + 64;
        int64_t stop = (b < w_end) ? b : w_end;
        uint64_t mask = ((stop - j) == 64) ? ~0ULL : (((1ULL << (stop - j)) - 1ULL) << (j & 63));
        uint64_t v = row[j >> 6] & mask;
        if (v != 0ULL) seen_one = 1;
        if (v != mask) seen_zero = 1;
        if (seen_one && seen_zero) return -1;
        j = stop;
    }
    while (j + 64 <= b) {
        uint64_t w = row[j >> 6];
        if (w != 0ULL) seen_one = 1;
        if (w != ~0ULL) seen_zero = 1;
        if (seen_one && seen_zero) return -1;
        j += 64;
    }
    if (j < b) {
        uint64_t mask = (1ULL << (b - j)) - 1ULL;
        uint64_t v = row[j >> 6] & mask;
        if (v != 0ULL) seen_one = 1;
        if (v != mask) seen_zero = 1;
        if (seen_one && seen_zero) return -1;
    }
    return seen_one ? 1 : 0;
}

/* Fast popcount of valid samples in [a, a + len) of detector d. */
static inline int64_t vn_bs_count_valid(const vn_bandseries *bs, int32_t d, int64_t a, int64_t len) {
    if (len <= 0) return 0;
    if (!bs->valid) return len;
    int64_t n_words = (bs->n_samp + 63) / 64;
    const uint64_t *row = bs->valid + (size_t)d * (size_t)n_words;
    int64_t j = a, b = a + len, cnt = 0;
    if ((j & 63) != 0) {
        int64_t w_end = (j & ~63LL) + 64;
        int64_t stop = (b < w_end) ? b : w_end;
        uint64_t mask = ((stop - j) == 64) ? ~0ULL : (((1ULL << (stop - j)) - 1ULL) << (j & 63));
        cnt += (int64_t)__builtin_popcountll(row[j >> 6] & mask);
        j = stop;
    }
    while (j + 64 <= b) {
        cnt += (int64_t)__builtin_popcountll(row[j >> 6]);
        j += 64;
    }
    if (j < b) {
        uint64_t mask = (1ULL << (b - j)) - 1ULL;
        cnt += (int64_t)__builtin_popcountll(row[j >> 6] & mask);
    }
    return cnt;
}

static inline const float *vn_bs_re(const vn_bandseries *bs, int32_t d, int32_t ch) {
    return bs->re + ((size_t)d * (size_t)bs->n_chan + (size_t)ch) * (size_t)bs->stride;
}

static inline const float *vn_bs_im(const vn_bandseries *bs, int32_t d, int32_t ch) {
    return bs->im + ((size_t)d * (size_t)bs->n_chan + (size_t)ch) * (size_t)bs->stride;
}

static inline const float *vn_bs_wa(const vn_bandseries *bs, int32_t d) {
    return bs->weight ? (bs->weight + ((size_t)d * 2 + 0) * (size_t)bs->stride) : NULL;
}

static inline const float *vn_bs_wb(const vn_bandseries *bs, int32_t d) {
    return bs->weight ? (bs->weight + ((size_t)d * 2 + 1) * (size_t)bs->stride) : NULL;
}

/* Smooth FFT length >= target of form r * 2^m with r in {1, 3, 5, 9}. Returns -1 on overflow. */
int64_t vn_fft_next_size(int64_t target);

/* Thread-safe FFTW3f 1D complex plan cache with optional wisdom file (env VERNIER_FFTW_WISDOM). */
#ifdef VN_HAVE_FFTW
vn_status vn_fft_plan_get(int64_t n, int dir, fftwf_plan *out);
vn_status vn_fft_plan_get_inplace(int64_t n, int dir, fftwf_plan *out);
vn_status vn_fft_plan_get_preserve(int64_t n, int dir, fftwf_plan *out);
/* Execution counting for the adaptive planning policy (fft_cache.c): every fftwf_execute_dft in src/spectra goes
 * through vn_fft_execute_dft_counted (thread-local memo, ~1 ns per call); plans outside the cache are not counted. */
void vn_fft_exec_note(fftwf_plan p);
void vn_fft_execute_dft_counted(fftwf_plan p, fftwf_complex *in, fftwf_complex *out);
#define fftwf_execute_dft(p, i, o) vn_fft_execute_dft_counted((p), (i), (o))

/* Cache-tiled 4-step Bailey FFT for large M >= 524288 (L1-resident R x C sub-FFTs + 4x4 AVX2 transposes). */
typedef struct {
    int enabled;
    int plan_R_oop;
    int64_t R;
    int64_t C;
    int64_t C_pad;
    int64_t R_pad;
    fftwf_plan plan_R;
    fftwf_plan plan_C;
} vn_fft_4step;

typedef struct {
    fftwf_complex *work;
    fftwf_complex *strip;
} vn_fft_4step_ws;

vn_status vn_fft_4step_init(int64_t M, int dir, vn_fft_4step *out);
vn_status vn_fft_4step_init_min(int64_t M, int dir, int64_t min_M, vn_fft_4step *out);
size_t vn_fft_4step_ws_bytes(const vn_fft_4step *p);
int vn_fft_4step_ws_alloc(const vn_fft_4step *p, vn_fft_4step_ws *ws);
void vn_fft_4step_ws_free(vn_fft_4step_ws *ws);
void vn_fft_4step_exec(const vn_fft_4step *p, fftwf_complex *buf, vn_fft_4step_ws *ws);
void vn_fft_4step_exec_oop(const vn_fft_4step *p, const fftwf_complex *in, fftwf_complex *out, vn_fft_4step_ws *ws);
void vn_fft_4step_pass1_w1(const vn_fft_4step *p, const fftwf_complex *in, fftwf_complex *work_out,
                           fftwf_complex *strip_buf, int64_t r_step, int64_t P_step, int use_nt_work);
void vn_fft_4step_pass1_w1_multi(const vn_fft_4step *p, const fftwf_complex *in, fftwf_complex *work_all,
                                 size_t work_ld, fftwf_complex *strip2_buf, int64_t P_step, int use_nt_work);
void vn_fft_4step_pass1_w1_multi_split(const vn_fft_4step *p, const float *xr, const float *xi, int64_t len,
                                       double u0, double dt, double fd, double u_fft,
                                       fftwf_complex *work_all, size_t work_ld,
                                       fftwf_complex *strip2_buf, int64_t P_step, int use_nt_work);
void vn_fft_4step_exec_oop_w1(const vn_fft_4step *p, const fftwf_complex *in, fftwf_complex *out,
                              vn_fft_4step_ws *ws, int64_t r_step, int64_t P_step,
                              int64_t q_lo, int64_t q_count, int use_nt);

/* Thread-local bounded pre-faulted 64B-aligned scratch slab (<= 128 MB/thread, leak-free via pthread_key). */
typedef struct {
    uint8_t *base;
    size_t cap;
    size_t off;
    int from_pool;
} vn_spec_scratch;

int vn_spec_scratch_begin(vn_spec_scratch *sc, size_t total_bytes);
void *vn_spec_scratch_alloc(vn_spec_scratch *sc, size_t bytes);
void vn_spec_scratch_end(vn_spec_scratch *sc);
int vn_fft_4step_ws_bind(const vn_fft_4step *p, vn_spec_scratch *sc, vn_fft_4step_ws *ws);

/* Zero-transpose Radix-4 DIT FFT for L2-boundary sizes (65536 <= M < 196608): 4x L2-resident Q=M/4 FFTs
 * (FFTW_PRESERVE_INPUT) + 1-pass AVX2 radix-4 combine. Preserves split input for W1-step & contiguous P-way extract. */
typedef struct {
    int enabled;
    int64_t M;
    int64_t Q;
    int64_t Q_ld;
    fftwf_plan plan_Q;
} vn_fft_r4;

vn_status vn_fft_r4_init_min(int64_t M, int dir, int64_t min_M, vn_fft_r4 *out);
vn_status vn_fft_r4_init(int64_t M, int dir, vn_fft_r4 *out);
void vn_fft_r4_split(const float *in, int64_t len, int64_t Q, int64_t Q_ld, float *sub);
void vn_fft_r4_step_w1(float *sub, int64_t len, int64_t Q, int64_t Q_ld, int64_t Nf);
void vn_fft_r4_exec_sub_only(const vn_fft_r4 *p, const fftwf_complex *sub_in, fftwf_complex *sub_out);
void vn_fft_r4_step_exec_sub_only(const vn_fft_r4 *p, fftwf_complex *sub_in, fftwf_complex *sub_out,
                                  int64_t len, int64_t Nf);
void vn_fft_r4_exec_p2_sub_only(const vn_fft_r4 *p, fftwf_complex *sub_in,
                                fftwf_complex *sub_out0, fftwf_complex *sub_out1,
                                int64_t len, int64_t Nf);
void vn_fft_r4_step_lut_exec_sub_only(const vn_fft_r4 *p, fftwf_complex *sub_in, fftwf_complex *sub_out,
                                      const float *w1_q_lut, int64_t len);
void vn_fft_r4_exec_multi_lut_sub_only(const vn_fft_r4 *p, fftwf_complex *sub_in, fftwf_complex *sub_out_all,
                                       size_t sub_ld, int64_t P_step, const float *w1_q_lut, int64_t len);
void vn_fft_r4_step_lut_exec_sub(const vn_fft_r4 *p, fftwf_complex *sub_in, fftwf_complex *sub_out,
                                 fftwf_complex *out, const float *w1_q_lut, int64_t len,
                                 int64_t r_step, int64_t P_step);
void vn_fft_r4_exec_sub(const vn_fft_r4 *p, const fftwf_complex *sub_in, fftwf_complex *sub_out, fftwf_complex *out);
void vn_fft_r4_step_exec_sub(const vn_fft_r4 *p, fftwf_complex *sub_in, fftwf_complex *sub_out,
                             fftwf_complex *out, int64_t len, int64_t Nf);
#endif
int vn_fft_wisdom_import(const char *path);
int vn_fft_wisdom_export(const char *path);

/* Precomputed segment & column geometry for one vn_spectra / vn_spectra_lazy invocation. */
typedef struct {
    int32_t n_seg;
    int32_t n_col;
    int32_t n_col_fd;
    int32_t n_col_fdd;
    int32_t out_P;          /* output bin density per 1/T_seg (2 for dib/h4/sc_a, spec->P otherwise) */
    int32_t pad_bins;
    int32_t n_bins;
    int64_t stride;
    int64_t n_seg_samp;     /* nominal samples per segment: round(T_seg / dt) */
    int64_t Nf;             /* FFT length (r * 2^m) */
    double df_fft;          /* 1.0 / (Nf * dt) */
    double df_out;          /* df_fft / (out_P / fft_P) */
    int64_t *j0;            /* [n_seg] start sample index in bs (heap/arena scratch) */
    int64_t *j1;            /* [n_seg] end sample index in bs */
    double *u_fft;          /* [n_seg] raw FFT sub-bin shift in [0, 1) */
    double col_dfd;         /* fd width of one drift column (fill_columns), 0 if not set */
    size_t data_prefaulted_bytes; /* prefix of out->data known pre-faulted (for reuse-aware NT stores) */
} vn_spec_geom;

/* Query resident pre-faulted byte prefix for an arena pointer (src/core/arena.c). */
size_t vn_x_arena_prefaulted_bytes(const vn_arena *a, const void *ptr);

/* SC-A automatic tap half-width (plan sc_R 0) of a column at normalised chirp y_c = col_fd T_eff^2:
 * ceil(|y_c| / 2) + 1, and for the column at the de-chirp centre (y_c == 0) its neighbours' R, ceil(w_y / 2) + 1 with
 * w_y = column width x T_eff^2. Formerly the y_c == 0 column had R = 0 (2-tap interbinning half bins), which
 * keeps ~4.5 % less power per segment than R >= 1 (twins_spectra.sc_a_capture_bounds mean 0.855 vs 0.905) and is not
 * covered by the N2 certificate model (R >= 1 for every chirp bank with dy > 1.25). Mirrors: twins_spectra.sc_a_r_rule,
 * gpu_spectra_pow.cu, planner_shapes sc_tap pricing. */
static inline int vn__sc_a_auto_R(double yc, double w_y) {
    if (fabs(yc) < 1e-12) return (int)ceil(0.5 * fabs(w_y)) + 1;
    int R = (int)ceil(0.5 * fabs(yc)) + 1;
    return R < 1 ? 1 : R;
}

/* Build segment/column geometry and allocate vn_segspectra output arrays in arena. */
vn_status vn_spec_prepare(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                          const vn_rng_stream *rng, vn_arena *arena, vn_segspectra *out, vn_spec_geom *geom);

/* Metadata-only variant of vn_spec_prepare: populates all metadata arrays in arena, leaves out->data = NULL. */
vn_status vn_spec_prepare_meta(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                               const vn_rng_stream *rng, vn_arena *arena, vn_segspectra *out, vn_spec_geom *geom);

/* Group-streamed fstat_seg context (F-stat stream): computes fstat_seg segments [s_lo, s_hi) on demand into
 * a reusable L3-resident block buffer instead of materializing the full multi-GB tile cube. */
typedef struct vn_fstat_stream_ctx vn_fstat_stream_ctx;

vn_status vn_spec_fstat_stream_init(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                                    const vn_rng_stream *rng, vn_arena *meta_arena, vn_segspectra *sp_meta,
                                    int32_t max_blk_segs, vn_fstat_stream_ctx **ctx_out,
                                    float **blk_data_out, size_t *blk_bytes_out);
vn_status vn_spec_fstat_stream_fill(vn_fstat_stream_ctx *ctx, int32_t s_lo, int32_t s_hi,
                                    const uint8_t *col_mask, const int64_t *slot_lo, const int64_t *slot_hi,
                                    const uint64_t *bin_mask_all, int64_t bin_mask_words,
                                    float *blk_data, vn_counters *cnt);
void vn_spec_fstat_stream_free(vn_fstat_stream_ctx *ctx);

/* Build segment/column geometry for lazy requests and allocate vn_segspectra output arrays in arena. */
vn_status vn_spec_prepare_lazy(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                               const vn_spectra_request *req, int64_t n_req, vn_arena *arena,
                               vn_segspectra *out, vn_spec_geom *geom);

/* Lazy spectra with explicit per-column (col_fd, col_fdd) overrides (n_col_override <= 0 uses spec/tile columns). */
vn_status vn_x_spectra_lazy_cols(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                                 const vn_spectra_request *req, int64_t n_req,
                                 const double *col_fd, const double *col_fdd, int32_t n_col_override,
                                 vn_arena *arena, vn_segspectra *out, vn_counters *cnt);

/* Release temporary heap buffers inside vn_spec_geom (output buffers stay in arena). */
void vn_spec_geom_free(vn_spec_geom *geom);

/* Apply sub-bin frequency shift ramp exp(-2 pi i u_fft * j / Nf) to split complex input -> interleaved complex buf.
 * Zero-pads [len, Nf). When u_fft == 0, copies without trig. When phase64 != 0, evaluates fp64 phases directly. */
void vn_apply_subbin_ramp(const float *re, const float *im, int64_t len, int64_t Nf,
                          double u_fft, int phase64, float *out_interleaved);

/* Compute per-segment F-statistic norms A, B, C (fp64) over [a, b). */
void vn_segment_abc(const vn_bandseries *bs, int64_t a, int64_t b, double *A_out, double *B_out, double *C_out);

/* Provider implementations */
vn_status vn_spec_run_fft_seg(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                              vn_segspectra *out, vn_counters *cnt);
vn_status vn_spec_run_dib(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                          vn_segspectra *out, vn_counters *cnt);
vn_status vn_spec_run_h4(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                         vn_segspectra *out, vn_counters *cnt);
vn_status vn_spec_run_sc_a(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                           vn_segspectra *out, vn_counters *cnt);
vn_status vn_spec_run_fstat_seg(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                                vn_segspectra *out, vn_counters *cnt);
vn_status vn_spec_run_coh_span(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                               vn_segspectra *out, vn_counters *cnt);
vn_status vn_spec_run_coh_span_lazy(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                                    const vn_spectra_request *req, int64_t n_req,
                                    vn_segspectra *out, vn_counters *cnt);
vn_status vn_spec_run_zoom_lazy(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_spec_geom *g,
                                const vn_spectra_request *req, int64_t n_req,
                                vn_segspectra *out, vn_counters *cnt);

#endif /* VN_SPECTRA_INTERNAL_H */
