/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * spectra.c -- public entry points (vn_spectra, vn_spectra_lazy) and shared geometry/ramp/norm helpers.
 */
#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "spectra_internal.h"
#include "../exec/gapseg.h"
#include "../gpu/gpu_internal.h"
#include "../gpu/gpu_exec.h"

/* 5-smooth P: a provider oversampling P is valid when it is r 2^k <= 64 with r in {1, 3, 5, 9}, i.e. an FFT
 * size class of fft_cache.c (powers of 2 as before); the segment FFT length n P then stays in a size class. */
static inline int vn__spec_P_ok(int64_t P) { return P >= 1 && P <= 64 && vn_fft_class(P) >= 0; }

typedef struct {
    int32_t g;
    double abs_t;
} vn_seg_rank;

static int cmp_seg_rank(const void *a, const void *b) {
    const vn_seg_rank *x = (const vn_seg_rank *)a;
    const vn_seg_rank *y = (const vn_seg_rank *)b;
    if (x->abs_t < y->abs_t) return -1;
    if (x->abs_t > y->abs_t) return 1;
    return (x->g > y->g) - (x->g < y->g);
}

static int cmp_i32(const void *a, const void *b) {
    int32_t x = *(const int32_t *)a;
    int32_t y = *(const int32_t *)b;
    return (x > y) - (x < y);
}

static int kind_is_halfbin_filter(vn_spectra_kind kind) {
    return kind == VN_SPEC_DIB || kind == VN_SPEC_H4 || kind == VN_SPEC_SC_A;
}

static vn_status validate_common(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                                 vn_arena *arena, vn_segspectra *out, int is_lazy) {
    if (!spec || !bs || !tile || !arena || !out) return VN_EINVAL;
    if ((int)spec->kind < 0 || spec->kind >= VN_SPEC_NKINDS) return VN_EINVAL;
#ifdef VN_HAVE_CUDA
    if (spec->storage != VN_STORE_F32 &&
        !(spec->storage == VN_STORE_F16C && spec->emit == VN_EMIT_POWER && vn_gpu_should_use_spectra(spec)))
        return VN_EBACKEND;
#else
    if (spec->storage != VN_STORE_F32) return VN_EBACKEND;
#endif
    if (spec->emit != VN_EMIT_POWER && spec->emit != VN_EMIT_COMPLEX) return VN_EINVAL;
    if (kind_is_halfbin_filter(spec->kind) && spec->emit != VN_EMIT_POWER) {
        return VN_EINVAL;
    }
    if (spec->kind == VN_SPEC_FFT_SEG && spec->emit == VN_EMIT_COMPLEX && bs->n_det > 2) {
        return VN_EINVAL;
    }
    if (!is_lazy && spec->kind == VN_SPEC_ZOOM) return VN_EINVAL;
    if (!(spec->T_seg > 0.0) || !isfinite(spec->T_seg)) return VN_EINVAL;
    if (!vn__spec_P_ok(spec->P)) return VN_EINVAL;
    if (spec->n_col_fd < 1 || spec->n_col_fdd < 1 || spec->pad_bins < 0 || spec->sc_R < 0) return VN_EINVAL;
    if (spec->subbin_shift != VN_SHIFT_NONE && spec->subbin_shift != VN_SHIFT_PER_SEGMENT) return VN_EINVAL;
    if (spec->col_shift != VN_SHIFT_NONE && spec->col_shift != VN_SHIFT_PER_SEGMENT) return VN_EINVAL;
    if (spec->col_shift == VN_SHIFT_PER_SEGMENT &&
        (spec->kind != VN_SPEC_FSTAT_SEG || spec->n_col_fd < 2 || spec->n_col_fdd != 1 || is_lazy)) return VN_EINVAL;

    if (bs->n_det < 1 || bs->n_det > VN_MAX_DET) return VN_EINVAL;
    if (bs->n_chan != 1 && bs->n_chan != 2) return VN_EINVAL;
    if (bs->n_chan != 1 &&
        (spec->kind == VN_SPEC_FFT_SEG || spec->kind == VN_SPEC_DIB ||
         spec->kind == VN_SPEC_H4 || spec->kind == VN_SPEC_SC_A))
        return VN_EINVAL;
    if (bs->n_samp < 1 || bs->stride < bs->n_samp) return VN_EINVAL;
    if (!(bs->dt > 0.0) || !isfinite(bs->dt)) return VN_EINVAL;
    if (!bs->re || !bs->im) return VN_EINVAL;
    if ((spec->kind == VN_SPEC_FSTAT_SEG || spec->kind == VN_SPEC_COH_SPAN) && !bs->weight) return VN_EINVAL;

    if (tile->f[0] > tile->f[1] || tile->fd[0] > tile->fd[1] || tile->fdd[0] > tile->fdd[1]) return VN_EINVAL;

#ifndef VN_HAVE_FFTW
    return VN_EBACKEND;
#else
    return VN_OK;
#endif
}

static vn_status resolve_segments(const vn_spectra_spec *spec, const vn_bandseries *bs,
                                  int32_t *n_seg_out, int32_t **g_idx_out, double *t_part0_out,
                                  int32_t *n_total_out) {
    double T_bs = (double)bs->n_samp * bs->dt;
    int32_t n_total = (int32_t)floor(T_bs / spec->T_seg + 1.0e-9);
    if (n_total < 1) {
        int32_t req_n = (spec->segments.count > 0) ? spec->segments.count : spec->n_seg;
        if (req_n == 1) {
            n_total = 1;
        } else {
            return VN_EINVAL;
        }
    }
    double t_part0 = (T_bs >= (double)n_total * spec->T_seg)
                         ? (bs->t0_gps + 0.5 * (T_bs - (double)n_total * spec->T_seg))
                         : bs->t0_gps;

    int32_t n_seg = 0;
    if (spec->segments.kind == VN_SEGSEL_ALL) {
        n_seg = (spec->n_seg > 0) ? spec->n_seg : n_total;
        if (n_seg < 1 || n_seg > n_total) return VN_EINVAL;
    } else if (spec->segments.kind == VN_SEGSEL_CENTRAL) {
        n_seg = (spec->segments.count > 0) ? spec->segments.count : spec->n_seg;
        if (n_seg < 1 || n_seg > n_total) return VN_EINVAL;
    } else if (spec->segments.kind == VN_SEGSEL_LIST) {
        n_seg = (spec->segments.count > 0) ? spec->segments.count : spec->n_seg;
        if (n_seg < 1 || !spec->segments.list) return VN_EINVAL;
    } else {
        return VN_EINVAL;
    }

    int32_t *g_idx = (int32_t *)malloc(sizeof(int32_t) * (size_t)n_seg);
    if (!g_idx) return VN_ENOMEM;

    if (spec->segments.kind == VN_SEGSEL_ALL && n_seg == n_total) {
        for (int32_t s = 0; s < n_seg; s++) g_idx[s] = s;
    } else if (spec->segments.kind == VN_SEGSEL_CENTRAL || spec->segments.kind == VN_SEGSEL_ALL) {
        /* When select='all' requests a strict subset (n_seg < n_total, e.g. L_plan < T_data_span),
         * center around ref_time_gps just like 'central' so fine and coarse stage epochs align. */
        vn_seg_rank *ranks = (vn_seg_rank *)malloc(sizeof(vn_seg_rank) * (size_t)n_total);
        if (!ranks) {
            free(g_idx);
            return VN_ENOMEM;
        }
        /* Rank by twice the distance of the segment centre from ref_time_gps in segment units, with the
         * reference snapped to the nearest half segment when it lies within max(1e-3 T_seg, 10 s) of it: segments placed
         * symmetrically about the reference then tie EXACTLY and the lower index wins, instead of a tie decided by
         * floating-point rounding on the tile's band-series geometry (t0_gps is sample-quantised per tile). The
         * certificate model (python gap_law._provider_segments) applies the same rule. */
        const double x2 = 2.0 * (bs->ref_time_gps - t_part0);
        const double m2 = nearbyint(x2 / spec->T_seg);
        const double snap = 2.0 * fmax(1.0e-3 * spec->T_seg, 10.0);   /* on x2 = twice the offset */
        const double gc2 = (fabs(x2 - m2 * spec->T_seg) < snap) ? m2 : x2 / spec->T_seg;
        for (int32_t g = 0; g < n_total; g++) {
            ranks[g].g = g;
            ranks[g].abs_t = fabs(2.0 * (double)g + 1.0 - gc2);
        }
        qsort(ranks, (size_t)n_total, sizeof(vn_seg_rank), cmp_seg_rank);
        for (int32_t s = 0; s < n_seg; s++) g_idx[s] = ranks[s].g;
        qsort(g_idx, (size_t)n_seg, sizeof(int32_t), cmp_i32);
        free(ranks);
    } else {
        for (int32_t s = 0; s < n_seg; s++) {
            int32_t idx = spec->segments.list[s];
            if (idx < 0 || idx >= n_total) {
                free(g_idx);
                return VN_EINVAL;
            }
            g_idx[s] = idx;
        }
    }

    *n_seg_out = n_seg;
    *g_idx_out = g_idx;
    *t_part0_out = t_part0;
    *n_total_out = n_total;
    return VN_OK;
}

static void segment_bounds_and_tmid(const vn_spectra_spec *spec, const vn_bandseries *bs,
                                    int32_t n_seg, int32_t n_total, double t_part0, int32_t g_s,
                                    int64_t *j0_out, int64_t *j1_out, double *t_mid_out) {
    double T_bs = (double)bs->n_samp * bs->dt;
    int full_span = (n_total == 1 && n_seg == 1 && T_bs <= 1.25 * spec->T_seg &&
                     (spec->kind == VN_SPEC_COH_SPAN || spec->kind == VN_SPEC_FSTAT_SEG ||
                      spec->kind == VN_SPEC_ZOOM));
    if (full_span) {
        if (j0_out) *j0_out = 0;
        if (j1_out) *j1_out = bs->n_samp;
        if (spec->kind == VN_SPEC_COH_SPAN || spec->kind == VN_SPEC_ZOOM) {
            /* coh_span and zoom demodulate directly around ref_time_gps (t = 0). */
            *t_mid_out = 0.0;
        } else if (bs->ref_time_gps >= bs->t0_gps && bs->ref_time_gps <= bs->t0_gps + T_bs) {
            /* Single-span fstat_seg with refTime inside the SSB span: reference to ref_time_gps so Earth's
             * Roemer delay on bs->t0_gps does not shift the segment epoch away from ref_time_gps. */
            *t_mid_out = 0.0;
        } else {
            *t_mid_out = (bs->t0_gps + 0.5 * T_bs) - bs->ref_time_gps;
        }
    } else {
        double t_lo = t_part0 + (double)g_s * spec->T_seg;
        double t_hi = t_lo + spec->T_seg;
        *t_mid_out = 0.5 * (t_lo + t_hi) - bs->ref_time_gps;
        if (j0_out && j1_out) {
            int64_t a = (int64_t)llround((t_lo - bs->t0_gps) / bs->dt);
            int64_t b = (int64_t)llround((t_hi - bs->t0_gps) / bs->dt);
            if (a < 0) a = 0;
            if (a > bs->n_samp) a = bs->n_samp;
            if (b < a) b = a;
            if (b > bs->n_samp) b = bs->n_samp;
            *j0_out = a;
            *j1_out = b;
        }
    }
}

int32_t vn_spectra_segments(const vn_spectra_spec *spec, const vn_bandseries *bs, double *t_mid, int32_t cap) {
    if (!spec || !bs) return -1;
    if ((int)spec->kind < 0 || spec->kind >= VN_SPEC_NKINDS) return -1;
    if (!(spec->T_seg > 0.0) || !isfinite(spec->T_seg)) return -1;
    if (bs->n_samp < 1 || !(bs->dt > 0.0) || !isfinite(bs->dt)) return -1;
    if (cap < 0 || (cap > 0 && !t_mid)) return -1;

    int32_t n_seg = 0, n_total = 0;
    int32_t *g_idx = NULL;
    double t_part0 = 0.0;
    if (resolve_segments(spec, bs, &n_seg, &g_idx, &t_part0, &n_total) != VN_OK) return -1;

    if (t_mid) {
        int32_t m = (n_seg < cap) ? n_seg : cap;
        for (int32_t s = 0; s < m; s++) {
            segment_bounds_and_tmid(spec, bs, n_seg, n_total, t_part0, g_idx[s], NULL, NULL, &t_mid[s]);
        }
    }
    free(g_idx);
    return n_seg;
}

/* Sample ranges [j0, j1) of the provider's resolved segments on the band series (resolve_segments +
 * segment_bounds_and_tmid, as vn_spectra uses them); returns n_seg (fills min(n_seg, cap) entries) or -1. */
int32_t vn_x_spectra_segment_ranges(const vn_spectra_spec *spec, const vn_bandseries *bs, int64_t *j0, int64_t *j1,
                                    int32_t cap) {
    if (!spec || !bs || bs->n_samp < 1 || !(bs->dt > 0.0) || !(spec->T_seg > 0.0)) return -1;
    if (cap < 0 || (cap > 0 && (!j0 || !j1))) return -1;
    int32_t n_seg = 0, n_total = 0;
    int32_t *g_idx = NULL;
    double t_part0 = 0.0;
    if (resolve_segments(spec, bs, &n_seg, &g_idx, &t_part0, &n_total) != VN_OK) return -1;
    int32_t m = (n_seg < cap) ? n_seg : cap;
    for (int32_t s = 0; s < m; s++) {
        double tm = 0.0;
        segment_bounds_and_tmid(spec, bs, n_seg, n_total, t_part0, g_idx[s], &j0[s], &j1[s], &tm);
    }
    free(g_idx);
    return n_seg;
}

/* Active chi2_2 terms of an fft_seg power provider (same segment geometry and mask as fft_seg). */
int64_t vn_x_spectra_active_terms(const vn_spectra_spec *spec, const vn_bandseries *bs, int32_t s_start, int32_t n_use) {
    if (!spec || !bs || bs->n_samp < 1 || !(bs->dt > 0.0) || !(spec->T_seg > 0.0)) return -1;
    int32_t n_seg = 0, n_total = 0;
    int32_t *g_idx = NULL;
    double t_part0 = 0.0;
    if (resolve_segments(spec, bs, &n_seg, &g_idx, &t_part0, &n_total) != VN_OK) return -1;
    if (s_start < 0 || n_use < 0 || s_start + n_use > n_seg) {
        free(g_idx);
        return -1;
    }
    int64_t n_seg_samp = (int64_t)llround(spec->T_seg / bs->dt);
    if (n_seg_samp < 1) n_seg_samp = 1;
    const int64_t need = vn_x_min_valid_samples(spec, n_seg_samp);
    int64_t terms = 0;
    for (int32_t s = s_start; s < s_start + n_use; s++) {
        int64_t j0 = 0, j1 = 0;
        double tm = 0.0;
        segment_bounds_and_tmid(spec, bs, n_seg, n_total, t_part0, g_idx[s], &j0, &j1, &tm);
        if (spec->antenna == VN_ANT_F) {    /* antenna "f": one chi2_4 (= 2 chi2_2) term per segment with data */
            if (!vn_x_term_kept(spec, s, 0, 1)) continue;   /* keep mask: one entry per segment */
            for (int32_t d = 0; d < bs->n_det; d++)
                if (vn_bs_count_valid(bs, d, j0, j1 - j0) >= 1) { terms += 2; break; }
            continue;
        }
        if (spec->antenna == VN_ANT_AB) {   /* antenna "ab": one projected term per segment with data in any detector */
            for (int32_t d = 0; d < bs->n_det; d++)
                if (vn_bs_count_valid(bs, d, j0, j1 - j0) >= 1) { terms++; break; }
            continue;
        }
        for (int32_t d = 0; d < bs->n_det; d++)
            if (vn_bs_count_valid(bs, d, j0, j1 - j0) >= need && vn_x_term_kept(spec, s, d, bs->n_det)) terms++;
    }
    free(g_idx);
    return terms;
}

/* Active terms by weight level (gapseg.h).  Same activity rule as vn_x_spectra_active_terms. */
static int add_level(double w, int64_t dof, double *w_lvl, int64_t *d_lvl, int *n, int max_lvl) {
    for (int i = 0; i < *n; i++)
        if (w_lvl[i] == w) { d_lvl[i] += dof; return 0; }
    if (*n >= max_lvl) return -1;
    int i = *n;
    while (i > 0 && w_lvl[i - 1] < w) { w_lvl[i] = w_lvl[i - 1]; d_lvl[i] = d_lvl[i - 1]; i--; }   /* descending */
    w_lvl[i] = w;
    d_lvl[i] = dof;
    (*n)++;
    return 0;
}

int vn_x_spectra_active_levels(const vn_spectra_spec *spec, const vn_bandseries *bs, int32_t s_start, int32_t n_use,
                               double *w_lvl, int64_t *d_lvl, int max_lvl) {
    if (!spec || !bs || bs->n_samp < 1 || !(bs->dt > 0.0) || !(spec->T_seg > 0.0) || max_lvl < 1) return -1;
    if (spec->antenna == VN_ANT_AB) return -1;
    int32_t n_seg = 0, n_total = 0;
    int32_t *g_idx = NULL;
    double t_part0 = 0.0;
    if (resolve_segments(spec, bs, &n_seg, &g_idx, &t_part0, &n_total) != VN_OK) return -1;
    if (s_start < 0 || n_use < 0 || s_start + n_use > n_seg) {
        free(g_idx);
        return -1;
    }
    int64_t n_seg_samp = (int64_t)llround(spec->T_seg / bs->dt);
    if (n_seg_samp < 1) n_seg_samp = 1;
    const int64_t need = vn_x_min_valid_samples(spec, n_seg_samp);
    int n = 0, bad = 0;
    for (int32_t s = s_start; s < s_start + n_use && !bad; s++) {
        int64_t j0 = 0, j1 = 0;
        double tm = 0.0;
        segment_bounds_and_tmid(spec, bs, n_seg, n_total, t_part0, g_idx[s], &j0, &j1, &tm);
        if (spec->antenna == VN_ANT_F) {    /* one chi2_4 term per segment with data; one weight per segment */
            if (!vn_x_term_kept(spec, s, 0, 1)) continue;
            for (int32_t d = 0; d < bs->n_det; d++)
                if (vn_bs_count_valid(bs, d, j0, j1 - j0) >= 1) {
                    bad = add_level((double)vn_x_term_weight(spec, s, 0, 1), 4, w_lvl, d_lvl, &n, max_lvl);
                    break;
                }
            continue;
        }
        for (int32_t d = 0; d < bs->n_det && !bad; d++)
            if (vn_bs_count_valid(bs, d, j0, j1 - j0) >= need && vn_x_term_kept(spec, s, d, bs->n_det))
                bad = add_level((double)vn_x_term_weight(spec, s, d, bs->n_det), 2, w_lvl, d_lvl, &n, max_lvl);
    }
    free(g_idx);
    return bad ? -1 : n;
}

/* The combiners look a template's column up at its instantaneous fd + fdd t_mid (incoh_direct.c,
 * coh_segcomb.c: vn_col_lookup_find(.., fd + fdd * t, ..), clamped to the column range). With several fd columns the
 * range therefore spans the tile's fd range widened by max |fdd - fdd_c| max_s |t_mid[s]|: before, segments far from
 * the reference time of sources at the fdd edge of an fdd-untiled tile were read from an edge column several cycles
 * off (1e21 sc_bcc stage 0: 0.91 of lambda at the fdd centre, 0.60 at the fdd edge). */
static double fill_columns(const vn_spectra_spec *spec, const vn_tile_geom *tile, const double *t_mid, int64_t n_seg,
                           double *col_fd, double *col_fdd) {
    double fd_lo = tile->fd[0] - tile->fd_c;
    double fd_hi = tile->fd[1] - tile->fd_c;
    double fdd_lo = tile->fdd[0] - tile->fdd_c;
    double fdd_hi = tile->fdd[1] - tile->fdd_c;
    int32_t nfd = spec->n_col_fd;
    int32_t nfdd = spec->n_col_fdd;
    if (nfd > 1 && t_mid && n_seg > 0) {
        double tmax = 0.0;
        for (int64_t s = 0; s < n_seg; s++) tmax = fmax(tmax, fabs(t_mid[s]));
        double ext = fmax(fabs(fdd_lo), fabs(fdd_hi)) * tmax;
        fd_lo -= ext;
        fd_hi += ext;
    }
    double dfd = (spec->col_shift == VN_SHIFT_PER_SEGMENT && nfd >= 2)
                     ? ((fd_hi - fd_lo) / (double)(nfd - 1))
                     : ((fd_hi - fd_lo) / (double)nfd);
    double dfdd = (fdd_hi - fdd_lo) / (double)nfdd;
    for (int32_t j = 0; j < nfdd; j++) {
        double fdd_v = (nfdd == 1) ? 0.5 * (fdd_lo + fdd_hi) : (fdd_lo + ((double)j + 0.5) * dfdd);
        for (int32_t i = 0; i < nfd; i++) {
            double fd_v = (nfd == 1) ? 0.5 * (fd_lo + fd_hi)
                          : (spec->col_shift == VN_SHIFT_PER_SEGMENT
                                 ? (fd_lo + (double)i * dfd)
                                 : (fd_lo + ((double)i + 0.5) * dfd));
            int32_t c = j * nfd + i;
            col_fd[c] = fd_v;
            col_fdd[c] = fdd_v;
        }
    }
    return dfd;
}

void vn_spec_geom_free(vn_spec_geom *geom) {
    if (!geom) return;
    free(geom->j0);
    free(geom->j1);
    free(geom->u_fft);
    memset(geom, 0, sizeof *geom);
}

int64_t vn_spectra_fft_size(const vn_spectra_spec *spec, const vn_tile_geom *tile, double fs) {
    (void)tile;
    if (!spec) return -1;
    if ((int)spec->kind < 0 || spec->kind >= VN_SPEC_NKINDS) return -1;
    if (!(spec->T_seg > 0.0) || !isfinite(spec->T_seg)) return -1;
    if (!(fs > 0.0) || !isfinite(fs)) return -1;
    if (!vn__spec_P_ok(spec->P)) return -1;

    const double max_sz = (double)(9LL << (VN_FFT_MAXLOG2 - 1));
    double n_samp_d = spec->T_seg * fs;
    if (n_samp_d > max_sz) return -1;
    int64_t n_seg_samp = (int64_t)llround(n_samp_d);
    if (n_seg_samp < 1) n_seg_samp = 1;

    if (kind_is_halfbin_filter(spec->kind)) {
        int64_t target = (n_seg_samp < 2) ? 2 : n_seg_samp;
        return vn_fft_next_size(target);
    }
    double need = (double)n_seg_samp * (double)spec->P;
    if (need > max_sz) return -1;
    return vn_fft_next_size(n_seg_samp * (int64_t)spec->P);
}

static vn_status spec_prepare_impl(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                                   const vn_rng_stream *rng, vn_arena *arena, vn_segspectra *out, vn_spec_geom *geom,
                                   int alloc_data) {
    memset(geom, 0, sizeof *geom);
    vn_status st = validate_common(spec, bs, tile, arena, out, 0);
    if (st != VN_OK) return st;
    if ((spec->subbin_shift == VN_SHIFT_PER_SEGMENT || spec->col_shift == VN_SHIFT_PER_SEGMENT) && !rng) return VN_EINVAL;

    int32_t n_seg = 0, n_total = 0;
    int32_t *g_idx = NULL;
    double t_part0 = 0.0;
    st = resolve_segments(spec, bs, &n_seg, &g_idx, &t_part0, &n_total);
    if (st != VN_OK) return st;

    int32_t n_col = spec->n_col_fd * spec->n_col_fdd;
    geom->n_seg = n_seg;
    geom->n_col = n_col;
    geom->n_col_fd = spec->n_col_fd;
    geom->n_col_fdd = spec->n_col_fdd;
    geom->pad_bins = spec->pad_bins;
    geom->n_seg_samp = (int64_t)llround(spec->T_seg / bs->dt);
    if (geom->n_seg_samp < 1) geom->n_seg_samp = 1;

    geom->j0 = (int64_t *)malloc(sizeof(int64_t) * (size_t)n_seg);
    geom->j1 = (int64_t *)malloc(sizeof(int64_t) * (size_t)n_seg);
    geom->u_fft = (double *)calloc((size_t)n_seg, sizeof(double));
    double *t_mid_tmp = (double *)malloc(sizeof(double) * (size_t)n_seg);
    if (!geom->j0 || !geom->j1 || !geom->u_fft || !t_mid_tmp) {
        free(g_idx);
        free(t_mid_tmp);
        vn_spec_geom_free(geom);
        return VN_ENOMEM;
    }

    for (int32_t s = 0; s < n_seg; s++) {
        segment_bounds_and_tmid(spec, bs, n_seg, n_total, t_part0, g_idx[s],
                                &geom->j0[s], &geom->j1[s], &t_mid_tmp[s]);
    }
    free(g_idx);

    int is_hb = kind_is_halfbin_filter(spec->kind);
    int64_t nom_nf = vn_spectra_fft_size(spec, tile, 1.0 / bs->dt);
    if (nom_nf < 1) {
        free(t_mid_tmp);
        vn_spec_geom_free(geom);
        return VN_ERANGE;
    }
    if (is_hb) {
        geom->out_P = 2;
        geom->Nf = nom_nf;
        if (geom->Nf < 2) {
            free(t_mid_tmp);
            vn_spec_geom_free(geom);
            return VN_ERANGE;
        }
        geom->df_fft = 1.0 / ((double)geom->Nf * bs->dt);
        geom->df_out = 0.5 * geom->df_fft;
    } else {
        geom->out_P = spec->P;
        geom->Nf = nom_nf;
        if (geom->Nf < 1) {
            free(t_mid_tmp);
            vn_spec_geom_free(geom);
            return VN_ERANGE;
        }
        geom->df_fft = 1.0 / ((double)geom->Nf * bs->dt);
        geom->df_out = geom->df_fft;
    }

    /* Sub-bin shifts and per-segment k0 / n_bins */
    double fd_lo = tile->fd[0] - tile->fd_c;
    double fd_hi = tile->fd[1] - tile->fd_c;
    double fdd_lo = tile->fdd[0] - tile->fdd_c;
    double fdd_hi = tile->fdd[1] - tile->fdd_c;

    int64_t *k0_tmp = (int64_t *)malloc(sizeof(int64_t) * (size_t)n_seg);
    double *subu_tmp = (double *)calloc((size_t)n_seg, sizeof(double));
    if (!k0_tmp || !subu_tmp) {
        free(k0_tmp);
        free(subu_tmp);
        free(t_mid_tmp);
        vn_spec_geom_free(geom);
        return VN_ENOMEM;
    }

    int64_t max_nbins = 1;
    for (int32_t s = 0; s < n_seg; s++) {
        if (spec->subbin_shift == VN_SHIFT_PER_SEGMENT) {
            geom->u_fft[s] = vn_rng_u01(rng, (uint64_t)s);
        } else {
            geom->u_fft[s] = 0.0;
        }
        double ts = t_mid_tmp[s];
        double d1a = fd_lo * ts, d1b = fd_hi * ts;
        double d1_min = d1a < d1b ? d1a : d1b;
        double d1_max = d1a > d1b ? d1a : d1b;
        double d2_min = 0.5 * fdd_lo * ts * ts;
        double d2_max = 0.5 * fdd_hi * ts * ts;
        double f_seg_lo, f_seg_hi;
        if (spec->kind == VN_SPEC_COH_SPAN && n_seg == 1) {
            f_seg_lo = tile->f[0];
            f_seg_hi = tile->f[1];
        } else {
            f_seg_lo = tile->f[0] + d1_min + d2_min;
            f_seg_hi = tile->f[1] + d1_max + d2_max;
        }

        if (is_hb) {
            int64_t k_fft_lo = (int64_t)floor((f_seg_lo - bs->f_het) / geom->df_fft - geom->u_fft[s] + 1.0e-9);
            int64_t k_fft_hi = (int64_t)ceil((f_seg_hi - bs->f_het) / geom->df_fft - geom->u_fft[s] - 1.0e-9) + 1;
            int64_t carry = (geom->u_fft[s] >= 0.5) ? 1 : 0;
            subu_tmp[s] = 2.0 * geom->u_fft[s] - (double)carry;
            k0_tmp[s] = 2 * k_fft_lo + carry;
            int64_t nb = 2 * (k_fft_hi - k_fft_lo);
            if (nb < 2) nb = 2;
            if (nb > max_nbins) max_nbins = nb;
        } else {
            int64_t klo = (int64_t)floor((f_seg_lo - bs->f_het) / geom->df_out - geom->u_fft[s] + 1.0e-9);
            int64_t khi = (int64_t)ceil((f_seg_hi - bs->f_het) / geom->df_out - geom->u_fft[s] - 1.0e-9) + 1;
            subu_tmp[s] = geom->u_fft[s];
            k0_tmp[s] = klo;
            int64_t nb = khi - klo;
            if (nb < 1) nb = 1;
            if (nb > max_nbins) max_nbins = nb;
        }
    }

    if (max_nbins > INT32_MAX - 2 * geom->pad_bins) {
        free(k0_tmp);
        free(subu_tmp);
        free(t_mid_tmp);
        vn_spec_geom_free(geom);
        return VN_ERANGE;
    }

    geom->n_bins = (int32_t)max_nbins;
    int64_t row_len = (int64_t)geom->n_bins + 2 * (int64_t)geom->pad_bins;
    geom->stride = VN_ROUND_UP(row_len, VN_ROW_PAD_FLOATS);

    /* Allocate vn_segspectra output arrays in arena */
    memset(out, 0, sizeof *out);
    out->emit = spec->emit;
    out->n_seg = n_seg;
    out->n_col = n_col;
    out->n_bins = geom->n_bins;
    out->pad_bins = geom->pad_bins;
    out->P = geom->out_P;
    out->n_det_out = 1;
    out->stride = geom->stride;
    out->T_seg = 1.0 / ((double)geom->out_P * geom->df_out);
    out->centred = 0;
    out->f_het = bs->f_het;
    out->ref_time_gps = bs->ref_time_gps;

    size_t mark = vn_arena_mark(arena);
    out->t_mid = (double *)vn_arena_alloc(arena, sizeof(double) * (size_t)n_seg, 0);
    out->col_fd = (double *)vn_arena_alloc(arena, sizeof(double) * (size_t)n_col, 0);
    out->col_fdd = (double *)vn_arena_alloc(arena, sizeof(double) * (size_t)n_col, 0);
    out->subbin_u = (double *)vn_arena_alloc(arena, sizeof(double) * (size_t)n_seg, 0);
    out->col_fd_u = (spec->col_shift == VN_SHIFT_PER_SEGMENT)
                        ? (double *)vn_arena_alloc(arena, sizeof(double) * (size_t)n_seg, 0)
                        : NULL;
    out->abc = (double *)vn_arena_alloc(arena, sizeof(double) * (size_t)n_seg * 3, 0);
    out->k0 = (int64_t *)vn_arena_alloc(arena, sizeof(int64_t) * (size_t)n_seg, 0);
    out->seg_active = (uint8_t *)vn_arena_alloc(arena, sizeof(uint8_t) * (size_t)n_seg, 0);
    if (alloc_data) {
        size_t data_floats = (size_t)n_seg * (size_t)n_col * (size_t)geom->stride *
                             (spec->emit == VN_EMIT_COMPLEX ? 4u : 1u);
        int dev_only_key = vn_gpu_exec_device_only_alloc() && vn_gpu_should_use_spectra(spec) &&
                           (spec->kind == VN_SPEC_FSTAT_SEG || spec->kind == VN_SPEC_FFT_SEG ||
                            spec->kind == VN_SPEC_DIB || spec->kind == VN_SPEC_H4 || spec->kind == VN_SPEC_SC_A);
        out->data = (float *)vn_arena_alloc(arena, dev_only_key ? 64u : sizeof(float) * data_floats, VN_ALIGN);
        geom->data_prefaulted_bytes = dev_only_key ? 0u : vn_x_arena_prefaulted_bytes(arena, out->data);
    } else {
        out->data = NULL;
        geom->data_prefaulted_bytes = 0u;
    }

    if (!out->t_mid || !out->col_fd || !out->col_fdd || !out->subbin_u ||
        (spec->col_shift == VN_SHIFT_PER_SEGMENT && !out->col_fd_u) ||
        !out->abc || !out->k0 || !out->seg_active || (alloc_data && !out->data)) {
        vn_arena_release(arena, mark);
        memset(out, 0, sizeof *out);
        free(k0_tmp);
        free(subu_tmp);
        free(t_mid_tmp);
        vn_spec_geom_free(geom);
        return VN_ENOMEM;
    }

    memcpy(out->t_mid, t_mid_tmp, sizeof(double) * (size_t)n_seg);
    memcpy(out->subbin_u, subu_tmp, sizeof(double) * (size_t)n_seg);
    memcpy(out->k0, k0_tmp, sizeof(int64_t) * (size_t)n_seg);
    memset(out->abc, 0, sizeof(double) * (size_t)n_seg * 3);
    memset(out->seg_active, 0, sizeof(uint8_t) * (size_t)n_seg);
    /* Every eager provider zeroes inactive rows and [row_len, stride) alignment tails directly. */
    geom->col_dfd = fill_columns(spec, tile, t_mid_tmp, n_seg, out->col_fd, out->col_fdd);
    out->col_dfd = geom->col_dfd;
    if (out->col_fd_u) {
        /* Independent counter stream with purpose VN_RNG_COLUMN_SHIFT (same key/tile/stage/rng_stream). */
        vn_rng_stream rng_col = *rng;
        rng_col.ctr3 = (rng->ctr3 & ~0xff00u) | (((uint32_t)VN_RNG_COLUMN_SHIFT & 0xffu) << 8);
        for (int32_t s = 0; s < n_seg; s++) {
            out->col_fd_u[s] = vn_rng_u01(&rng_col, (uint64_t)s) - 0.5;
        }
    }

    free(k0_tmp);
    free(subu_tmp);
    free(t_mid_tmp);
    return VN_OK;
}

vn_status vn_spec_prepare(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                          const vn_rng_stream *rng, vn_arena *arena, vn_segspectra *out, vn_spec_geom *geom) {
    return spec_prepare_impl(spec, bs, tile, rng, arena, out, geom, 1);
}

vn_status vn_spec_prepare_meta(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                               const vn_rng_stream *rng, vn_arena *arena, vn_segspectra *out, vn_spec_geom *geom) {
    return spec_prepare_impl(spec, bs, tile, rng, arena, out, geom, 0);
}

static void zero_buf_fast(void *ptr, size_t bytes) {
#if VN_USE_AVX2
    if (bytes >= (2u << 20)) {
        uint8_t *p = (uint8_t *)ptr;
        size_t i = 0;
        while (i < bytes && (((uintptr_t)(p + i)) & 31u)) p[i++] = 0;
        __m256 z = _mm256_setzero_ps();
        for (; i + 128u <= bytes; i += 128u) {
            _mm256_stream_ps((float *)(p + i),      z);
            _mm256_stream_ps((float *)(p + i + 32), z);
            _mm256_stream_ps((float *)(p + i + 64), z);
            _mm256_stream_ps((float *)(p + i + 96), z);
        }
        for (; i + 32u <= bytes; i += 32u) {
            _mm256_stream_ps((float *)(p + i), z);
        }
        _mm_sfence();
        for (; i < bytes; i++) p[i] = 0;
        return;
    }
#endif
    memset(ptr, 0, bytes);
}

static vn_status spec_prepare_lazy_cols(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                                        const double *col_fd_in, const double *col_fdd_in, int32_t n_col_override,
                                        const vn_spectra_request *req, int64_t n_req, vn_arena *arena,
                                        vn_segspectra *out, vn_spec_geom *geom) {
    memset(geom, 0, sizeof *geom);
    if (!req || n_req < 1) return VN_EINVAL;
    if (n_col_override > 0 && (!col_fd_in || !col_fdd_in)) return VN_EINVAL;
    vn_status st = validate_common(spec, bs, tile, arena, out, 1);
    if (st != VN_OK) return st;

    int32_t n_seg = 0, n_total = 0;
    int32_t *g_idx = NULL;
    double t_part0 = 0.0;
    st = resolve_segments(spec, bs, &n_seg, &g_idx, &t_part0, &n_total);
    if (st != VN_OK) return st;

    int32_t n_col = (n_col_override > 0) ? n_col_override : (spec->n_col_fd * spec->n_col_fdd);
    for (int64_t r = 0; r < n_req; r++) {
        if (req[r].seg < 0 || req[r].seg >= n_seg ||
            req[r].col < 0 || req[r].col >= n_col ||
            req[r].bin_hi <= req[r].bin_lo) {
            free(g_idx);
            return VN_EINVAL;
        }
    }

    geom->n_seg = n_seg;
    geom->n_col = n_col;
    geom->n_col_fd = (n_col_override > 0) ? n_col_override : spec->n_col_fd;
    geom->n_col_fdd = (n_col_override > 0) ? 1 : spec->n_col_fdd;
    geom->out_P = spec->P;
    geom->pad_bins = spec->pad_bins;
    geom->n_seg_samp = (int64_t)llround(spec->T_seg / bs->dt);
    if (geom->n_seg_samp < 1) geom->n_seg_samp = 1;
    geom->df_out = 1.0 / ((double)spec->P * spec->T_seg);
    geom->df_fft = geom->df_out;
    geom->Nf = vn_spectra_fft_size(spec, tile, 1.0 / bs->dt);

    geom->j0 = (int64_t *)malloc(sizeof(int64_t) * (size_t)n_seg);
    geom->j1 = (int64_t *)malloc(sizeof(int64_t) * (size_t)n_seg);
    geom->u_fft = (double *)calloc((size_t)n_seg, sizeof(double));
    double *t_mid_tmp = (double *)malloc(sizeof(double) * (size_t)n_seg);
    int64_t *seg_lo = (int64_t *)malloc(sizeof(int64_t) * (size_t)n_seg);
    int64_t *seg_hi = (int64_t *)malloc(sizeof(int64_t) * (size_t)n_seg);
    uint8_t *seg_has = (uint8_t *)calloc((size_t)n_seg, sizeof(uint8_t));
    if (!geom->j0 || !geom->j1 || !geom->u_fft || !t_mid_tmp || !seg_lo || !seg_hi || !seg_has) {
        free(g_idx); free(t_mid_tmp); free(seg_lo); free(seg_hi); free(seg_has);
        vn_spec_geom_free(geom);
        return VN_ENOMEM;
    }

    for (int32_t s = 0; s < n_seg; s++) {
        segment_bounds_and_tmid(spec, bs, n_seg, n_total, t_part0, g_idx[s],
                                &geom->j0[s], &geom->j1[s], &t_mid_tmp[s]);
        seg_lo[s] = 0;
        seg_hi[s] = 0;
    }
    free(g_idx);

    for (int64_t r = 0; r < n_req; r++) {
        int32_t s = req[r].seg;
        if (!seg_has[s]) {
            seg_has[s] = 1;
            seg_lo[s] = req[r].bin_lo;
            seg_hi[s] = req[r].bin_hi;
        } else {
            if (req[r].bin_lo < seg_lo[s]) seg_lo[s] = req[r].bin_lo;
            if (req[r].bin_hi > seg_hi[s]) seg_hi[s] = req[r].bin_hi;
        }
    }

    int64_t max_nbins = 1;
    for (int32_t s = 0; s < n_seg; s++) {
        if (seg_has[s]) {
            int64_t span = seg_hi[s] - seg_lo[s];
            if (span > max_nbins) max_nbins = span;
        }
    }

    if (max_nbins > INT32_MAX - 2 * geom->pad_bins) {
        free(t_mid_tmp); free(seg_lo); free(seg_hi); free(seg_has);
        vn_spec_geom_free(geom);
        return VN_ERANGE;
    }

    geom->n_bins = (int32_t)max_nbins;
    int64_t row_len = (int64_t)geom->n_bins + 2 * (int64_t)geom->pad_bins;
    geom->stride = VN_ROUND_UP(row_len, VN_ROW_PAD_FLOATS);

    memset(out, 0, sizeof *out);
    out->emit = spec->emit;
    out->n_seg = n_seg;
    out->n_col = n_col;
    out->n_bins = geom->n_bins;
    out->pad_bins = geom->pad_bins;
    out->P = geom->out_P;
    out->n_det_out = 1;
    out->stride = geom->stride;
    out->T_seg = spec->T_seg;
    out->centred = 0;
    out->f_het = bs->f_het;
    out->ref_time_gps = bs->ref_time_gps;

    size_t mark = vn_arena_mark(arena);
    out->t_mid = (double *)vn_arena_alloc(arena, sizeof(double) * (size_t)n_seg, 0);
    out->col_fd = (double *)vn_arena_alloc(arena, sizeof(double) * (size_t)n_col, 0);
    out->col_fdd = (double *)vn_arena_alloc(arena, sizeof(double) * (size_t)n_col, 0);
    out->subbin_u = (double *)vn_arena_alloc(arena, sizeof(double) * (size_t)n_seg, 0);
    out->abc = (double *)vn_arena_alloc(arena, sizeof(double) * (size_t)n_seg * 3, 0);
    out->k0 = (int64_t *)vn_arena_alloc(arena, sizeof(int64_t) * (size_t)n_seg, 0);
    out->seg_active = (uint8_t *)vn_arena_alloc(arena, sizeof(uint8_t) * (size_t)n_seg, 0);
    size_t data_floats = (size_t)n_seg * (size_t)n_col * (size_t)geom->stride *
                         (spec->emit == VN_EMIT_COMPLEX ? 4u : 1u);
    int dev_only_key = vn_gpu_exec_device_only_alloc() && vn_gpu_should_use_spectra(spec) &&
                       (spec->kind == VN_SPEC_FSTAT_SEG || spec->kind == VN_SPEC_FFT_SEG ||
                        spec->kind == VN_SPEC_DIB || spec->kind == VN_SPEC_H4 || spec->kind == VN_SPEC_SC_A);
    out->data = (float *)vn_arena_alloc(arena, dev_only_key ? 64u : sizeof(float) * data_floats, VN_ALIGN);
    geom->data_prefaulted_bytes = dev_only_key ? 0u : vn_x_arena_prefaulted_bytes(arena, out->data);

    if (!out->t_mid || !out->col_fd || !out->col_fdd || !out->subbin_u ||
        !out->abc || !out->k0 || !out->seg_active || !out->data) {
        vn_arena_release(arena, mark);
        memset(out, 0, sizeof *out);
        free(t_mid_tmp); free(seg_lo); free(seg_hi); free(seg_has);
        vn_spec_geom_free(geom);
        return VN_ENOMEM;
    }

    memcpy(out->t_mid, t_mid_tmp, sizeof(double) * (size_t)n_seg);
    memset(out->subbin_u, 0, sizeof(double) * (size_t)n_seg);
    memcpy(out->k0, seg_lo, sizeof(int64_t) * (size_t)n_seg);
    memset(out->abc, 0, sizeof(double) * (size_t)n_seg * 3);
    memset(out->seg_active, 0, sizeof(uint8_t) * (size_t)n_seg);
    if (!vn_gpu_should_use_spectra(spec)) {
        const char *zenv = (spec->kind == VN_SPEC_ZOOM) ? getenv("VERNIER_SPECTRA_ZOOM_IMPL") : NULL;
        const int is_zoom_fast = (spec->kind == VN_SPEC_ZOOM && spec->impl == 0 &&
                                  !(zenv && strcmp(zenv, "ref") == 0));
        const int full_single_zoom = (is_zoom_fast && n_req == 1 && n_seg == 1 && n_col == 1 &&
                                      req[0].seg == 0 && req[0].col == 0 &&
                                      req[0].bin_lo == seg_lo[0] && req[0].bin_hi == seg_hi[0]);
        if (full_single_zoom) {
            /* zoom_lazy_fast overwrites [pad_bins, pad_bins + n_bins) (or zeroes full row if inactive). */
            size_t ef = (spec->emit == VN_EMIT_COMPLEX ? 4u : 1u);
            if (geom->pad_bins > 0) {
                memset(out->data, 0, sizeof(float) * (size_t)geom->pad_bins * ef);
            }
            int64_t filled_end = (int64_t)geom->pad_bins + (int64_t)geom->n_bins;
            if (geom->stride > filled_end) {
                memset(out->data + (size_t)filled_end * ef, 0,
                       sizeof(float) * (size_t)(geom->stride - filled_end) * ef);
            }
        } else {
            zero_buf_fast(out->data, sizeof(float) * data_floats);
        }
    }
    if (n_col_override > 0) {
        memcpy(out->col_fd, col_fd_in, sizeof(double) * (size_t)n_col);
        memcpy(out->col_fdd, col_fdd_in, sizeof(double) * (size_t)n_col);
    } else {
        fill_columns(spec, tile, t_mid_tmp, n_seg, out->col_fd, out->col_fdd);
    }

    free(t_mid_tmp); free(seg_lo); free(seg_hi); free(seg_has);
    return VN_OK;
}

vn_status vn_spec_prepare_lazy(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                               const vn_spectra_request *req, int64_t n_req, vn_arena *arena,
                               vn_segspectra *out, vn_spec_geom *geom) {
    return spec_prepare_lazy_cols(spec, bs, tile, NULL, NULL, 0, req, n_req, arena, out, geom);
}

/* Sub-bin ramp exp(-2 pi i u_fft * j / Nf) via block-factored table T2[j/B] * T1[j%B] (or direct fp64 if phase64).
 * When len > Nf (e.g. P = 1 with n_samp > T_seg * fs), extra samples are folded mod Nf so the length-Nf FFT yields
 * the exact DFT on every bin (k + u_fft) / (Nf * dt). */
void vn_apply_subbin_ramp(const float *re, const float *im, int64_t len, int64_t Nf,
                          double u_fft, int phase64, float *out_interleaved) {
    int64_t n_init = (len < Nf) ? len : Nf;
    if (u_fft == 0.0) {
        int64_t j = 0;
#if VN_USE_AVX2
        for (; j + 8 <= n_init; j += 8) {
            __m256 r = _mm256_loadu_ps(re + j);
            __m256 i = _mm256_loadu_ps(im + j);
            __m256 lo = _mm256_unpacklo_ps(r, i);
            __m256 hi = _mm256_unpackhi_ps(r, i);
            _mm256_storeu_ps(out_interleaved + 2 * j,     _mm256_permute2f128_ps(lo, hi, 0x20));
            _mm256_storeu_ps(out_interleaved + 2 * j + 8, _mm256_permute2f128_ps(lo, hi, 0x31));
        }
#endif
        for (; j < n_init; j++) {
            out_interleaved[2 * j + 0] = re[j];
            out_interleaved[2 * j + 1] = im[j];
        }
        if (len < Nf) {
            memset(out_interleaved + 2 * len, 0, sizeof(float) * 2 * (size_t)(Nf - len));
        } else {
            for (int64_t jj = Nf; jj < len; jj++) {
                int64_t r = jj % Nf;
                out_interleaved[2 * r + 0] += re[jj];
                out_interleaved[2 * r + 1] += im[jj];
            }
        }
        return;
    }

    if (phase64) {
        const double invNf = 1.0 / (double)Nf;
        for (int64_t j = 0; j < n_init; j++) {
            double cyc = -u_fft * (double)j * invNf;
            cyc -= floor(cyc);
            double ang = VN_TWO_PI * cyc;
            double rr = cos(ang), ri = sin(ang);
            double xr = (double)re[j], xi = (double)im[j];
            out_interleaved[2 * j + 0] = (float)(xr * rr - xi * ri);
            out_interleaved[2 * j + 1] = (float)(xr * ri + xi * rr);
        }
        if (len < Nf) {
            memset(out_interleaved + 2 * len, 0, sizeof(float) * 2 * (size_t)(Nf - len));
        } else {
            for (int64_t j = Nf; j < len; j++) {
                double cyc = -u_fft * (double)j * invNf;
                cyc -= floor(cyc);
                double ang = VN_TWO_PI * cyc;
                double rr = cos(ang), ri = sin(ang);
                double xr = (double)re[j], xi = (double)im[j];
                int64_t r = j % Nf;
                out_interleaved[2 * r + 0] += (float)(xr * rr - xi * ri);
                out_interleaved[2 * r + 1] += (float)(xr * ri + xi * rr);
            }
        }
        return;
    }

    const double slope = -u_fft / (double)Nf;
    double d1_cyc = slope; d1_cyc -= floor(d1_cyc);
    const double d1r = cos(VN_TWO_PI * d1_cyc), d1i = sin(VN_TWO_PI * d1_cyc);
#if VN_USE_AVX2
    enum { RMP_BLK = 256 };
    double d16_cyc = 16.0 * slope; d16_cyc -= floor(d16_cyc);
    const __m256 vstep_r = _mm256_set1_ps((float)cos(VN_TWO_PI * d16_cyc));
    const __m256 vstep_i = _mm256_set1_ps((float)sin(VN_TWO_PI * d16_cyc));
    double o8_cyc = 8.0 * slope; o8_cyc -= floor(o8_cyc);
    const __m256 vo8_r = _mm256_set1_ps((float)cos(VN_TWO_PI * o8_cyc));
    const __m256 vo8_i = _mm256_set1_ps((float)sin(VN_TWO_PI * o8_cyc));
    double dblk_cyc = (double)RMP_BLK * slope; dblk_cyc -= floor(dblk_cyc);
    const double dbr = cos(VN_TWO_PI * dblk_cyc), dbi = sin(VN_TWO_PI * dblk_cyc);

    float lane_r[8], lane_i[8];
    {
        double cr = 1.0, ci = 0.0;
        for (int l = 0; l < 8; l++) {
            lane_r[l] = (float)cr; lane_i[l] = (float)ci;
            double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
        }
    }
    const __m256 vlr = _mm256_loadu_ps(lane_r), vli = _mm256_loadu_ps(lane_i);
    double b0r = 1.0, b0i = 0.0;

    for (int64_t j0 = 0; j0 < n_init; j0 += RMP_BLK) {
        int64_t j1 = (j0 + RMP_BLK < n_init) ? (j0 + RMP_BLK) : n_init;
        if ((j0 & 16383) == 0) {
            double c0 = slope * (double)j0; c0 -= floor(c0);
            b0r = cos(VN_TWO_PI * c0); b0i = sin(VN_TWO_PI * c0);
        }
        __m256 vb0r = _mm256_set1_ps((float)b0r), vb0i = _mm256_set1_ps((float)b0i);
        {
            double tr = b0r * dbr - b0i * dbi; b0i = b0r * dbi + b0i * dbr; b0r = tr;
        }
        __m256 wr0 = _mm256_fnmadd_ps(vb0i, vli, _mm256_mul_ps(vb0r, vlr));
        __m256 wi0 = _mm256_fmadd_ps(vb0i, vlr, _mm256_mul_ps(vb0r, vli));
        __m256 wr1 = _mm256_fnmadd_ps(wi0, vo8_i, _mm256_mul_ps(wr0, vo8_r));
        __m256 wi1 = _mm256_fmadd_ps(wi0, vo8_r, _mm256_mul_ps(wr0, vo8_i));

        int64_t j = j0;
        for (; j + 16 <= j1; j += 16) {
            __m256 xr0 = _mm256_loadu_ps(re + j),     xi0 = _mm256_loadu_ps(im + j);
            __m256 xr1 = _mm256_loadu_ps(re + j + 8), xi1 = _mm256_loadu_ps(im + j + 8);
            __m256 yr0 = _mm256_fnmadd_ps(xi0, wi0, _mm256_mul_ps(xr0, wr0));
            __m256 yi0 = _mm256_fmadd_ps(xi0, wr0, _mm256_mul_ps(xr0, wi0));
            __m256 lo0 = _mm256_unpacklo_ps(yr0, yi0), hi0 = _mm256_unpackhi_ps(yr0, yi0);
            _mm256_storeu_ps(out_interleaved + 2 * j,      _mm256_permute2f128_ps(lo0, hi0, 0x20));
            _mm256_storeu_ps(out_interleaved + 2 * j + 8,  _mm256_permute2f128_ps(lo0, hi0, 0x31));

            __m256 yr1 = _mm256_fnmadd_ps(xi1, wi1, _mm256_mul_ps(xr1, wr1));
            __m256 yi1 = _mm256_fmadd_ps(xi1, wr1, _mm256_mul_ps(xr1, wi1));
            __m256 lo1 = _mm256_unpacklo_ps(yr1, yi1), hi1 = _mm256_unpackhi_ps(yr1, yi1);
            _mm256_storeu_ps(out_interleaved + 2 * j + 16, _mm256_permute2f128_ps(lo1, hi1, 0x20));
            _mm256_storeu_ps(out_interleaved + 2 * j + 24, _mm256_permute2f128_ps(lo1, hi1, 0x31));

            __m256 nwr0 = _mm256_fnmadd_ps(wi0, vstep_i, _mm256_mul_ps(wr0, vstep_r));
            __m256 nwi0 = _mm256_fmadd_ps(wi0, vstep_r, _mm256_mul_ps(wr0, vstep_i));
            __m256 nwr1 = _mm256_fnmadd_ps(wi1, vstep_i, _mm256_mul_ps(wr1, vstep_r));
            __m256 nwi1 = _mm256_fmadd_ps(wi1, vstep_r, _mm256_mul_ps(wr1, vstep_i));
            wr0 = nwr0; wi0 = nwi0; wr1 = nwr1; wi1 = nwi1;
        }
        if (j < j1) {
            double ct = slope * (double)j; ct -= floor(ct);
            double cr = cos(VN_TWO_PI * ct), ci = sin(VN_TWO_PI * ct);
            for (; j < j1; j++) {
                float rr = (float)cr, ri = (float)ci;
                float xr = re[j], xi = im[j];
                out_interleaved[2 * j + 0] = xr * rr - xi * ri;
                out_interleaved[2 * j + 1] = xr * ri + xi * rr;
                double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
            }
        }
    }
#else
    double cr = 1.0, ci = 0.0;
    for (int64_t j = 0; j < n_init; j++) {
        if ((j & 1023) == 0) {
            double ct = slope * (double)j; ct -= floor(ct);
            cr = cos(VN_TWO_PI * ct); ci = sin(VN_TWO_PI * ct);
        }
        float rr = (float)cr, ri = (float)ci;
        float xr = re[j], xi = im[j];
        out_interleaved[2 * j + 0] = xr * rr - xi * ri;
        out_interleaved[2 * j + 1] = xr * ri + xi * rr;
        double tr = cr * d1r - ci * d1i; ci = cr * d1i + ci * d1r; cr = tr;
    }
#endif
    if (len < Nf) {
        memset(out_interleaved + 2 * len, 0, sizeof(float) * 2 * (size_t)(Nf - len));
    } else {
        const double invNf = 1.0 / (double)Nf;
        for (int64_t j = Nf; j < len; j++) {
            double cyc = -u_fft * (double)j * invNf;
            cyc -= floor(cyc);
            double ang = VN_TWO_PI * cyc;
            float rr = (float)cos(ang), ri = (float)sin(ang);
            float xr = re[j], xi = im[j];
            int64_t r = j % Nf;
            out_interleaved[2 * r + 0] += xr * rr - xi * ri;
            out_interleaved[2 * r + 1] += xr * ri + xi * rr;
        }
    }
}

#if VN_USE_AVX2
static inline double hsum256_pd(__m256d v) {
    __m128d lo = _mm256_castpd256_pd128(v);
    __m128d hi = _mm256_extractf128_pd(v, 1);
    __m128d s = _mm_add_pd(lo, hi);
    __m128d sh = _mm_unpackhi_pd(s, s);
    return _mm_cvtsd_f64(_mm_add_sd(s, sh));
}

static inline void abc_accum_merged_avx2(const float *na, const float *nb, const float *nab,
                                         int64_t a, int64_t b,
                                         double *A_io, double *B_io, double *C_io) {
    __m256d vA0 = _mm256_setzero_pd(), vA1 = _mm256_setzero_pd();
    __m256d vB0 = _mm256_setzero_pd(), vB1 = _mm256_setzero_pd();
    __m256d vC0 = _mm256_setzero_pd(), vC1 = _mm256_setzero_pd();
    int64_t j = a;
    for (; j + 8 <= b; j += 8) {
        vA0 = _mm256_add_pd(vA0, _mm256_cvtps_pd(_mm_loadu_ps(na + j)));
        vA1 = _mm256_add_pd(vA1, _mm256_cvtps_pd(_mm_loadu_ps(na + j + 4)));
        vB0 = _mm256_add_pd(vB0, _mm256_cvtps_pd(_mm_loadu_ps(nb + j)));
        vB1 = _mm256_add_pd(vB1, _mm256_cvtps_pd(_mm_loadu_ps(nb + j + 4)));
        vC0 = _mm256_add_pd(vC0, _mm256_cvtps_pd(_mm_loadu_ps(nab + j)));
        vC1 = _mm256_add_pd(vC1, _mm256_cvtps_pd(_mm_loadu_ps(nab + j + 4)));
    }
    double A = *A_io + hsum256_pd(_mm256_add_pd(vA0, vA1));
    double B = *B_io + hsum256_pd(_mm256_add_pd(vB0, vB1));
    double C = *C_io + hsum256_pd(_mm256_add_pd(vC0, vC1));
    for (; j < b; j++) {
        A += (double)na[j];
        B += (double)nb[j];
        C += (double)nab[j];
    }
    *A_io = A; *B_io = B; *C_io = C;
}

static inline void abc_accum_det_avx2(const float *wa, const float *wb,
                                      int64_t a, int64_t b,
                                      double *A_io, double *B_io, double *C_io) {
    __m256d vA0 = _mm256_setzero_pd(), vA1 = _mm256_setzero_pd();
    __m256d vB0 = _mm256_setzero_pd(), vB1 = _mm256_setzero_pd();
    __m256d vC0 = _mm256_setzero_pd(), vC1 = _mm256_setzero_pd();
    int64_t j = a;
    for (; j + 8 <= b; j += 8) {
        __m256d a0 = _mm256_cvtps_pd(_mm_loadu_ps(wa + j));
        __m256d a1 = _mm256_cvtps_pd(_mm_loadu_ps(wa + j + 4));
        __m256d b0 = _mm256_cvtps_pd(_mm_loadu_ps(wb + j));
        __m256d b1 = _mm256_cvtps_pd(_mm_loadu_ps(wb + j + 4));
        vA0 = _mm256_fmadd_pd(a0, a0, vA0);
        vA1 = _mm256_fmadd_pd(a1, a1, vA1);
        vB0 = _mm256_fmadd_pd(b0, b0, vB0);
        vB1 = _mm256_fmadd_pd(b1, b1, vB1);
        vC0 = _mm256_fmadd_pd(a0, b0, vC0);
        vC1 = _mm256_fmadd_pd(a1, b1, vC1);
    }
    double A = *A_io + hsum256_pd(_mm256_add_pd(vA0, vA1));
    double B = *B_io + hsum256_pd(_mm256_add_pd(vB0, vB1));
    double C = *C_io + hsum256_pd(_mm256_add_pd(vC0, vC1));
    for (; j < b; j++) {
        double aw = (double)wa[j];
        double bw = (double)wb[j];
        A += aw * aw;
        B += bw * bw;
        C += aw * bw;
    }
    *A_io = A; *B_io = B; *C_io = C;
}
#endif

void vn_segment_abc(const vn_bandseries *bs, int64_t a, int64_t b, double *A_out, double *B_out, double *C_out) {
    double A = 0.0, B = 0.0, C = 0.0;
    if (bs->weight && b > a && bs->merged) {
        /* merged series: weight rows [3][stride] = (sum a~^2, sum b~^2, sum a~ b~) already summed
         * over detectors, so A, B, C are plain sums of the rows */
        const float *na = bs->weight, *nb = bs->weight + bs->stride, *nab = bs->weight + 2 * bs->stride;
        if (!bs->valid) {
#if VN_USE_AVX2
            abc_accum_merged_avx2(na, nb, nab, a, b, &A, &B, &C);
#else
            for (int64_t j = a; j < b; j++) {
                A += (double)na[j];
                B += (double)nb[j];
                C += (double)nab[j];
            }
#endif
        } else {
            const uint64_t *vrow = bs->valid;
            int64_t j = a;
            while (j < b && (j & 63)) {
                if ((vrow[j >> 6] >> (j & 63)) & 1ULL) {
                    A += (double)na[j]; B += (double)nb[j]; C += (double)nab[j];
                }
                j++;
            }
#if VN_USE_AVX2
            __m256d vA0 = _mm256_setzero_pd(), vA1 = _mm256_setzero_pd();
            __m256d vB0 = _mm256_setzero_pd(), vB1 = _mm256_setzero_pd();
            __m256d vC0 = _mm256_setzero_pd(), vC1 = _mm256_setzero_pd();
#endif
            while (j + 64 <= b) {
                uint64_t w = vrow[j >> 6];
                if (w == ~0ULL) {
#if VN_USE_AVX2
                    for (int64_t k = j; k < j + 64; k += 8) {
                        vA0 = _mm256_add_pd(vA0, _mm256_cvtps_pd(_mm_loadu_ps(na + k)));
                        vA1 = _mm256_add_pd(vA1, _mm256_cvtps_pd(_mm_loadu_ps(na + k + 4)));
                        vB0 = _mm256_add_pd(vB0, _mm256_cvtps_pd(_mm_loadu_ps(nb + k)));
                        vB1 = _mm256_add_pd(vB1, _mm256_cvtps_pd(_mm_loadu_ps(nb + k + 4)));
                        vC0 = _mm256_add_pd(vC0, _mm256_cvtps_pd(_mm_loadu_ps(nab + k)));
                        vC1 = _mm256_add_pd(vC1, _mm256_cvtps_pd(_mm_loadu_ps(nab + k + 4)));
                    }
#else
                    for (int64_t k = j; k < j + 64; k++) {
                        A += (double)na[k]; B += (double)nb[k]; C += (double)nab[k];
                    }
#endif
                } else if (w != 0ULL) {
                    while (w) {
                        int bit = __builtin_ctzll(w);
                        int64_t k = j + bit;
                        A += (double)na[k]; B += (double)nb[k]; C += (double)nab[k];
                        w &= w - 1;
                    }
                }
                j += 64;
            }
#if VN_USE_AVX2
            A += hsum256_pd(_mm256_add_pd(vA0, vA1));
            B += hsum256_pd(_mm256_add_pd(vB0, vB1));
            C += hsum256_pd(_mm256_add_pd(vC0, vC1));
#endif
            for (; j < b; j++) {
                if ((vrow[j >> 6] >> (j & 63)) & 1ULL) {
                    A += (double)na[j]; B += (double)nb[j]; C += (double)nab[j];
                }
            }
        }
    } else if (bs->weight && b > a) {
        int64_t n_words = (bs->n_samp + 63) / 64;
        for (int32_t d = 0; d < bs->n_det; d++) {
            const float *wa = vn_bs_wa(bs, d);
            const float *wb = vn_bs_wb(bs, d);
            if (!bs->valid) {
#if VN_USE_AVX2
                abc_accum_det_avx2(wa, wb, a, b, &A, &B, &C);
#else
                for (int64_t j = a; j < b; j++) {
                    double aw = (double)wa[j], bw = (double)wb[j];
                    A += aw * aw; B += bw * bw; C += aw * bw;
                }
#endif
            } else {
                const uint64_t *vrow = bs->valid + (size_t)d * (size_t)n_words;
                int64_t j = a;
                while (j < b && (j & 63)) {
                    if ((vrow[j >> 6] >> (j & 63)) & 1ULL) {
                        double aw = (double)wa[j], bw = (double)wb[j];
                        A += aw * aw; B += bw * bw; C += aw * bw;
                    }
                    j++;
                }
#if VN_USE_AVX2
                __m256d vA0 = _mm256_setzero_pd(), vA1 = _mm256_setzero_pd();
                __m256d vB0 = _mm256_setzero_pd(), vB1 = _mm256_setzero_pd();
                __m256d vC0 = _mm256_setzero_pd(), vC1 = _mm256_setzero_pd();
#endif
                while (j + 64 <= b) {
                    uint64_t w = vrow[j >> 6];
                    if (w == ~0ULL) {
#if VN_USE_AVX2
                        for (int64_t k = j; k < j + 64; k += 8) {
                            __m256d a0 = _mm256_cvtps_pd(_mm_loadu_ps(wa + k));
                            __m256d a1 = _mm256_cvtps_pd(_mm_loadu_ps(wa + k + 4));
                            __m256d b0 = _mm256_cvtps_pd(_mm_loadu_ps(wb + k));
                            __m256d b1 = _mm256_cvtps_pd(_mm_loadu_ps(wb + k + 4));
                            vA0 = _mm256_fmadd_pd(a0, a0, vA0);
                            vA1 = _mm256_fmadd_pd(a1, a1, vA1);
                            vB0 = _mm256_fmadd_pd(b0, b0, vB0);
                            vB1 = _mm256_fmadd_pd(b1, b1, vB1);
                            vC0 = _mm256_fmadd_pd(a0, b0, vC0);
                            vC1 = _mm256_fmadd_pd(a1, b1, vC1);
                        }
#else
                        for (int64_t k = j; k < j + 64; k++) {
                            double aw = (double)wa[k], bw = (double)wb[k];
                            A += aw * aw; B += bw * bw; C += aw * bw;
                        }
#endif
                    } else if (w != 0ULL) {
                        while (w) {
                            int bit = __builtin_ctzll(w);
                            int64_t k = j + bit;
                            double aw = (double)wa[k], bw = (double)wb[k];
                            A += aw * aw; B += bw * bw; C += aw * bw;
                            w &= w - 1;
                        }
                    }
                    j += 64;
                }
#if VN_USE_AVX2
                A += hsum256_pd(_mm256_add_pd(vA0, vA1));
                B += hsum256_pd(_mm256_add_pd(vB0, vB1));
                C += hsum256_pd(_mm256_add_pd(vC0, vC1));
#endif
                for (; j < b; j++) {
                    if ((vrow[j >> 6] >> (j & 63)) & 1ULL) {
                        double aw = (double)wa[j], bw = (double)wb[j];
                        A += aw * aw; B += bw * bw; C += aw * bw;
                    }
                }
            }
        }
    }
    *A_out = A;
    *B_out = B;
    *C_out = C;
}

/* Antenna "ab" (ABI 5, opt-in, CPU): dominant-response projection of the per-detector band series for a power provider.
 * Per selected segment s (the provider's own segment geometry): M_s = sum_X sum_{j valid} (a~, b~)(a~, b~)^T
 * (vn_segment_abc), principal axis u_s = (cos th, sin th), th = atan2(2 C, A - B) / 2 (fp64). Per sample j of s:
 *   w_X = u_s . (a~_X[j], b~_X[j]) over the detectors with a valid sample, p = sum_X w_X^2,
 *   y[j] = sum_X w_X z_X[j] / sqrt(p),   valid iff p > 0.
 * Each valid y[j] is a unit-variance whitened sample (the detectors' noise is independent), so every provider
 * normalisation that assumes unit-variance valid samples (fft_seg 2 / n_valid, sc_a's gap-aware filter energies)
 * stays exact and each segment term is chi2_2 under Gaussian noise. The signal part is u_s^T M_g v with
 * M_g = sum_j (a~, b~)(a~, b~)^T / sqrt(p_j): python/vernier/antenna_ab.py bounds its loss against the 4-dof
 * F-statistic (the certificate's per-stage factor). Output: 1 detector, 1 channel, same sample grid and stride;
 * samples outside the selected segments are invalid. Buffers are malloc'ed into *mem (free(*mem) after use). */
static vn_status project_ab(const vn_spectra_spec *spec, const vn_bandseries *bs, vn_bandseries *out, void **mem) {
    *mem = NULL;
    if (!bs->weight || bs->merged || bs->n_chan != 1) return VN_EINVAL;
    int32_t n_seg = 0, n_total = 0;
    int32_t *g_idx = NULL;
    double t_part0 = 0.0;
    vn_status st = resolve_segments(spec, bs, &n_seg, &g_idx, &t_part0, &n_total);
    if (st != VN_OK) return st;
    const int64_t n_words = (bs->n_samp + 63) / 64;
    const size_t f_bytes = sizeof(float) * (size_t)bs->stride;
    const size_t v_bytes = sizeof(uint64_t) * (size_t)n_words;
    size_t total = 2 * f_bytes + v_bytes + 128;
    unsigned char *buf = NULL;
    if (posix_memalign((void **)&buf, 64, total) != 0 || !buf) {
        free(g_idx);
        return VN_ENOMEM;
    }
    float *re = (float *)buf, *im = (float *)(buf + f_bytes);
    uint64_t *valid = (uint64_t *)(buf + 2 * f_bytes);
    memset(buf, 0, total);
    const int32_t n_det = bs->n_det;
    #pragma omp parallel for schedule(dynamic, 1) if (n_seg > 4)
    for (int32_t s = 0; s < n_seg; s++) {
        int64_t j0 = 0, j1 = 0;
        double tm = 0.0;
        segment_bounds_and_tmid(spec, bs, n_seg, n_total, t_part0, g_idx[s], &j0, &j1, &tm);
        if (j1 <= j0) continue;
        double A = 0.0, B = 0.0, C = 0.0;
        vn_segment_abc(bs, j0, j1, &A, &B, &C);
        if (!(A + B > 0.0)) continue;
        const double th = 0.5 * atan2(2.0 * C, A - B);
        const double u0 = cos(th), u1 = sin(th);
        for (int64_t j = j0; j < j1; j++) {
            double p = 0.0, yr = 0.0, yi = 0.0;
            for (int32_t d = 0; d < n_det; d++) {
                if (!vn_bs_is_valid(bs, d, j)) continue;
                const double w = u0 * (double)vn_bs_wa(bs, d)[j] + u1 * (double)vn_bs_wb(bs, d)[j];
                p += w * w;
                yr += w * (double)vn_bs_re(bs, d, 0)[j];
                yi += w * (double)vn_bs_im(bs, d, 0)[j];
            }
            if (p > 1e-30) {
                const double g = 1.0 / sqrt(p);
                re[j] = (float)(yr * g);
                im[j] = (float)(yi * g);
                __atomic_fetch_or(&valid[j >> 6], 1ULL << (j & 63), __ATOMIC_RELAXED);
            }
        }
    }
    free(g_idx);
    *out = *bs;
    out->n_det = 1;
    out->n_chan = 1;
    out->merged = 0;
    out->re = re;
    out->im = im;
    out->weight = NULL;
    out->valid = valid;
    for (int d = 1; d < VN_MAX_DET; d++) out->scale[d] = 0.0;
    *mem = buf;
    return VN_OK;
}

vn_status vn_x_spectra_project_ab(const vn_spectra_spec *spec, const vn_bandseries *bs, vn_bandseries *out, void **mem) {
    if (!spec || !bs || !out || !mem) return VN_EINVAL;
    return project_ab(spec, bs, out, mem);
}

vn_status vn_spectra(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                     const vn_rng_stream *rng, vn_arena *arena, vn_segspectra *out, vn_counters *cnt) {
    if (spec && spec->antenna == VN_ANT_AB) {
        /* Antenna "ab": project the detectors onto one unit-variance series, then run the provider on it (CPU) */
        if ((spec->kind != VN_SPEC_FFT_SEG && spec->kind != VN_SPEC_SC_A) || spec->emit != VN_EMIT_POWER)
            return VN_EINVAL;
        if (!bs || !tile || !arena || !out) return VN_EINVAL;
        if (bs->n_det < 1 || bs->n_det > VN_MAX_DET || bs->n_samp < 1 || bs->stride < bs->n_samp) return VN_EINVAL;
        size_t re_bytes = sizeof(float) * (size_t)bs->n_det * (size_t)bs->n_chan * (size_t)bs->stride;
        size_t w_rows = bs->merged ? 3u : (size_t)bs->n_det * 2u;
        size_t n_words = (size_t)((bs->n_samp + 63) / 64);
        vn_gpu_res_ensure_host(bs->re, re_bytes);
        vn_gpu_res_ensure_host(bs->im, re_bytes);
        if (bs->weight) vn_gpu_res_ensure_host(bs->weight, sizeof(float) * w_rows * (size_t)bs->stride);
        if (bs->valid) vn_gpu_res_ensure_host(bs->valid, sizeof(uint64_t) * (size_t)bs->n_det * n_words);
        vn_bandseries pb;
        void *mem = NULL;
        vn_status pst = project_ab(spec, bs, &pb, &mem);
        if (pst != VN_OK) return pst;
        vn_spectra_spec s1 = *spec;
        s1.antenna = VN_ANT_PER_DETECTOR;
        vn_spec_geom geom;
        pst = vn_spec_prepare(&s1, &pb, tile, rng, arena, out, &geom);
        if (pst == VN_OK) {
            const unsigned int csr = vn_prec_save();
            VN_CG_ON;
            pst = (spec->kind == VN_SPEC_FFT_SEG) ? vn_spec_run_fft_seg(&s1, &pb, &geom, out, cnt)
                                                  : vn_spec_run_sc_a(&s1, &pb, &geom, out, cnt);
            VN_CG_OFF;
            vn_prec_restore(csr);
            vn_spec_geom_free(&geom);
        }
        free(mem);
        return pst;
    }
    vn_spec_geom geom;
    vn_status st = vn_spec_prepare(spec, bs, tile, rng, arena, out, &geom);
    if (st != VN_OK) return st;

    if (vn_gpu_should_use_spectra(spec)) {
        vn_gpu_spec_geom gg;
        gg.n_seg = geom.n_seg;
        gg.n_col = geom.n_col;
        gg.n_col_fd = geom.n_col_fd;
        gg.n_col_fdd = geom.n_col_fdd;
        gg.out_P = geom.out_P;
        gg.pad_bins = geom.pad_bins;
        gg.n_bins = geom.n_bins;
        gg.stride = geom.stride;
        gg.n_seg_samp = geom.n_seg_samp;
        gg.Nf = geom.Nf;
        gg.df_fft = geom.df_fft;
        gg.df_out = geom.df_out;
        gg.j0 = geom.j0;
        gg.j1 = geom.j1;
        gg.u_fft = geom.u_fft;
        gg.col_dfd = geom.col_dfd;
        vn_status gst = VN_ENOTIMPL;
        switch (spec->kind) {
        case VN_SPEC_FSTAT_SEG:
            gst = vn_gpu_spec_fstat_seg(spec, bs, &gg, out, cnt);
            break;
        case VN_SPEC_FFT_SEG:
            gst = vn_gpu_spec_fft_seg(spec, bs, &gg, out, cnt);
            break;
        case VN_SPEC_DIB:
        case VN_SPEC_H4:
            gst = vn_gpu_spec_dib_h4(spec, bs, &gg, out, cnt);
            break;
        case VN_SPEC_SC_A:
            gst = vn_gpu_spec_sc_a(spec, bs, &gg, out, cnt);
            break;
        default:
            gst = VN_ENOTIMPL;
            break;
        }
        if (gst != VN_ENOTIMPL) {
            vn_spec_geom_free(&geom);
            return gst;
        }
    }

    /* CPU provider (no GPU kernel for it, or vn_gpu_should_use_spectra said CPU, e.g. col_shift / keep mask): pull the
     * bandseries to host if prep ran in resident GPU mode (no-op for host-resident or untracked buffers). Before the
     * col_shift guard this pull ran only in the GPU-kernel-missing branch, so a CPU provider in GPU mode would read a
     * stale host bandseries. */
    if (bs->re && bs->im) {
        size_t re_bytes = sizeof(float) * (size_t)bs->n_det * (size_t)bs->n_chan * (size_t)bs->stride;
        size_t w_rows = bs->merged ? 3u : (size_t)bs->n_det * 2u;
        size_t w_bytes = sizeof(float) * w_rows * (size_t)bs->stride;
        size_t n_words = (size_t)((bs->n_samp + 63) / 64);
        vn_status hs = vn_gpu_res_ensure_host(bs->re, re_bytes);
        if (hs == VN_OK) hs = vn_gpu_res_ensure_host(bs->im, re_bytes);
        if (hs == VN_OK && bs->weight) hs = vn_gpu_res_ensure_host(bs->weight, w_bytes);
        if (hs == VN_OK && bs->valid) hs = vn_gpu_res_ensure_host(bs->valid, sizeof(uint64_t) * (size_t)bs->n_det * n_words);
        if (hs != VN_OK) {
            vn_spec_geom_free(&geom);
            return hs;
        }
    }

    const unsigned int csr = vn_prec_save();
    VN_CG_ON;
    switch (spec->kind) {
    case VN_SPEC_FFT_SEG:
        st = vn_spec_run_fft_seg(spec, bs, &geom, out, cnt);
        break;
    case VN_SPEC_DIB:
        st = vn_spec_run_dib(spec, bs, &geom, out, cnt);
        break;
    case VN_SPEC_H4:
        st = vn_spec_run_h4(spec, bs, &geom, out, cnt);
        break;
    case VN_SPEC_SC_A:
        st = vn_spec_run_sc_a(spec, bs, &geom, out, cnt);
        break;
    case VN_SPEC_FSTAT_SEG:
        st = vn_spec_run_fstat_seg(spec, bs, &geom, out, cnt);
        break;
    case VN_SPEC_COH_SPAN:
        st = vn_spec_run_coh_span(spec, bs, &geom, out, cnt);
        break;
    default:
        st = VN_EINVAL;
        break;
    }
    VN_CG_OFF;
    vn_prec_restore(csr);

    vn_spec_geom_free(&geom);
    /* Wall time ns[VN_P_SPECTRA] is filled by the caller/executor. */
    return st;
}

vn_status vn_x_spectra_lazy_cols(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                                 const vn_spectra_request *req, int64_t n_req,
                                 const double *col_fd, const double *col_fdd, int32_t n_col_override,
                                 vn_arena *arena, vn_segspectra *out, vn_counters *cnt) {
    if (spec && spec->antenna != VN_ANT_PER_DETECTOR) return VN_EINVAL;   /* antenna modes: eager providers only */
    vn_spec_geom geom;
    vn_status st = spec_prepare_lazy_cols(spec, bs, tile, col_fd, col_fdd, n_col_override, req, n_req, arena, out, &geom);
    if (st != VN_OK) return st;

    if (vn_gpu_should_use_spectra(spec)) {
        vn_gpu_spec_geom gg;
        gg.n_seg = geom.n_seg;
        gg.n_col = geom.n_col;
        gg.n_col_fd = geom.n_col_fd;
        gg.n_col_fdd = geom.n_col_fdd;
        gg.out_P = geom.out_P;
        gg.pad_bins = geom.pad_bins;
        gg.n_bins = geom.n_bins;
        gg.stride = geom.stride;
        gg.n_seg_samp = geom.n_seg_samp;
        gg.Nf = geom.Nf;
        gg.df_fft = geom.df_fft;
        gg.df_out = geom.df_out;
        gg.j0 = geom.j0;
        gg.j1 = geom.j1;
        gg.u_fft = geom.u_fft;
        gg.col_dfd = geom.col_dfd;
        vn_status gst = VN_ENOTIMPL;
        if (spec->kind == VN_SPEC_ZOOM) {
            gst = vn_gpu_spec_zoom_lazy(spec, bs, &gg, req, n_req, out, cnt);
        }
        if (gst != VN_ENOTIMPL) {
            vn_spec_geom_free(&geom);
            return gst;
        }
        size_t data_floats = (size_t)geom.n_seg * (size_t)geom.n_col * (size_t)geom.stride *
                             (spec->emit == VN_EMIT_COMPLEX ? 4u : 1u);
        memset(out->data, 0, sizeof(float) * data_floats);
    }

    /* Pull GPU-only bandseries to host if prep ran in resident GPU mode */
    if (bs->re && bs->im) {
        size_t re_bytes = sizeof(float) * (size_t)bs->n_det * (size_t)bs->n_chan * (size_t)bs->stride;
        size_t w_rows = bs->merged ? 3u : (size_t)bs->n_det * 2u;
        size_t w_bytes = sizeof(float) * w_rows * (size_t)bs->stride;
        size_t n_words = (size_t)((bs->n_samp + 63) / 64);
        vn_gpu_res_ensure_host(bs->re, re_bytes);
        vn_gpu_res_ensure_host(bs->im, re_bytes);
        if (bs->weight) vn_gpu_res_ensure_host(bs->weight, w_bytes);
        if (bs->valid) vn_gpu_res_ensure_host(bs->valid, sizeof(uint64_t) * (size_t)bs->n_det * n_words);
    }

    const unsigned int csr = vn_prec_save();
    VN_CG_ON;
    switch (spec->kind) {
    case VN_SPEC_ZOOM:
        st = vn_spec_run_zoom_lazy(spec, bs, &geom, req, n_req, out, cnt);
        break;
    case VN_SPEC_COH_SPAN:
        st = vn_spec_run_coh_span_lazy(spec, bs, &geom, req, n_req, out, cnt);
        break;
    default:
        if (spec->kind == VN_SPEC_FSTAT_SEG) {
            st = vn_spec_run_coh_span_lazy(spec, bs, &geom, req, n_req, out, cnt);
        } else {
            st = VN_ENOTIMPL;
        }
        break;
    }
    VN_CG_OFF;
    vn_prec_restore(csr);

    vn_spec_geom_free(&geom);
    /* Wall time ns[VN_P_SPECTRA] is filled by the caller/executor. */
    return st;
}

vn_status vn_spectra_lazy(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                          const vn_spectra_request *req, int64_t n_req, vn_arena *arena, vn_segspectra *out,
                          vn_counters *cnt) {
    if (spec && spec->antenna != VN_ANT_PER_DETECTOR) return VN_EINVAL;   /* antenna modes: eager providers only */
    return vn_x_spectra_lazy_cols(spec, bs, tile, req, n_req, NULL, NULL, 0, arena, out, cnt);
}
