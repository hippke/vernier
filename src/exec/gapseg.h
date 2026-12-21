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
#endif
