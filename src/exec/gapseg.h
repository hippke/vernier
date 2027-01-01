/* SPDX-License-Identifier: GPL-3.0-or-later
 * gapseg.h -- data-aware thresholds on gapped data (adapt_dof) and the chi2 tail helpers. */
#ifndef VN_EXEC_GAPSEG_H
#define VN_EXEC_GAPSEG_H
#include <stdint.h>
#include "vernier.h"

/* Q(dof/2, x/2): upper tail of the central chi2 law with dof degrees of freedom (relative accuracy ~1e-13). */
double vn_x_chi2_sf(double x, int32_t dof);
/* Smallest x with Q_dof(x) <= q (to ~1e-12 relative in x); q in (0, 1), dof >= 1.  Returns NAN on bad input. */
double vn_x_chi2_isf(double q, int32_t dof);
/* Weighted adapt_dof: null law S = sum_l w_l chi2(d_l) (gapseg.c).  Upper bound of P(S >= x) (double, Ruben
 * mixture, omitted mass added in full) and the smallest x (with a 1e-9 relative margin) whose tail bound is <= q.
 * d_l >= 0 (levels with d_l = 0 are ignored), w_l > 0, L <= VN_WCHI2_MAX_LEVELS.  NAN on bad input. */
#define VN_WCHI2_MAX_LEVELS 16
double vn_x_wchi2_sf(double x, const double *w, const int64_t *d, int L);
double vn_x_wchi2_isf(double q, const double *w, const int64_t *d, int L);
/* Active terms of a weighted power provider by weight level: for the provider segments [s_start, s_start + n_use)
 * the distinct weights w_lvl[0..n) (descending) and the chi2 dof of the ACTIVE terms with that weight (2 per
 * per-detector term, 4 per antenna-'f' segment; same activity rule as vn_x_spectra_active_terms) in d_lvl.
 * Returns the number of levels n (<= max_lvl), or -1 on bad input / more than max_lvl distinct weights. */
int vn_x_spectra_active_levels(const vn_spectra_spec *spec, const vn_bandseries *bs, int32_t s_start, int32_t n_use,
                               double *w_lvl, int64_t *d_lvl, int max_lvl);
/* Active chi2_2 terms of an fft_seg power provider on this tile: for the provider segments [s_start, s_start + n_use)
 * (index in the provider's resolved segment list) the number of (segment, detector) terms with at least
 * max(1, ceil(min_valid_frac x n_seg_samp)) valid band-series samples -- exactly the terms fft_seg sums.
 * Returns -1 on bad input. */
int64_t vn_x_spectra_active_terms(const vn_spectra_spec *spec, const vn_bandseries *bs, int32_t s_start, int32_t n_use);
/* Same rule as fft_seg: minimum valid samples of a detector term. */
static inline int64_t vn_x_min_valid_samples(const vn_spectra_spec *spec, int64_t n_seg_samp) {
    int64_t need = 1;
    if (spec && spec->min_valid_frac > 0.0) {
        double v = spec->min_valid_frac * (double)n_seg_samp;
        int64_t c = (int64_t)v;
        if ((double)c < v) c++;
        if (c > need) need = c;
    }
    return need;
}
/* Term keep mask (vn_spectra_spec.keep_mask): 1 if the (segment s, detector d) term of the provider is summed. */
static inline int vn_x_term_kept(const vn_spectra_spec *spec, int64_t s, int32_t d, int32_t n_det) {
    if (!spec || spec->keep_n <= 0 || !spec->keep_mask) return 1;
    int64_t i = s * (int64_t)n_det + (int64_t)d;
    return (i < 0 || i >= (int64_t)spec->keep_n) ? 1 : (spec->keep_mask[i] != 0);
}
/* Per-term weight (vn_spectra_spec.term_weight): 1.0f when absent (bit-identical default). */
static inline float vn_x_term_weight(const vn_spectra_spec *spec, int64_t s, int32_t d, int32_t n_det) {
    if (!spec || spec->weight_n <= 0 || !spec->term_weight) return 1.0f;
    int64_t i = s * (int64_t)n_det + (int64_t)d;
    return (i < 0 || i >= (int64_t)spec->weight_n) ? 1.0f : spec->term_weight[i];
}
#endif
