/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Multi-harmonic emission for MAXPLUS_TRACK (dual-harmonic Viterbi; Sun, Melatos & Lasky 2019, PRD 99 123010, Sec. III).
 *
 * vn_segspectra_harmonic_sum builds the power spectra of the dual-harmonic (generally n_h-harmonic) Viterbi emission
 * on the bin grid of the fundamental provider sp[0]:
 *     out[s][c][j] = sum_h sp[h][s][c][o_h(s) + r_h j],      r_h = harm[h] df_0 / df_h  (a positive integer),
 * where bin j of sp[0] has physical frequency f_j = f_het0 + (k0_0[s] + j - pad_0 + u_0[s]) df_0 and bin
 * o_h(s) + r_h j of sp[h] has physical frequency harm[h] f_j (checked to 1e-6 bin; VN_EINVAL otherwise).
 * MAXPLUS_TRACK on `out` is then the max-plus track of sum_h 2F_h(harm[h] f(t)) along one fundamental path, i.e.
 * the dual-harmonic statistic with log emission F1(f_i) + F2(2 f_i) (power emission stores 2F, so the track is 2x the paper's
 * log likelihood; a constant factor). EXACT: one fp32 addition per harmonic in the order h = 0, 1, ..., n_h - 1.
 * Requirements: power emission; equal n_seg, n_col and segment midpoints (to 1e-5 T_seg: the band series of
 * the harmonics start on their own sample grids, so the partitions differ by < 1 sample); column h c has the spin-down of
 * column c of the fundamental times harm[h] (1e-9 relative), so drift columns map 1:1 (n_col = 1 for dual-harmonic).
 * Bins of sp[0] whose harmonic bin lies outside sp[h] get no contribution from sp[h]; *n_uncovered (may be NULL)
 * counts them over the interior [pad_0, pad_0 + n_bins) of all rows (0 when the harmonic band covers the box).
 * seg_active of out is the AND over the harmonics. Metadata arrays (t_mid, k0, ...) alias sp[0]'s. */
#include "combine_internal.h"

#include <math.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#define HDBG(...) do { if (getenv("VN_HARM_DEBUG")) fprintf(stderr, __VA_ARGS__); } while (0)

vn_status vn_segspectra_harmonic_sum(const vn_segspectra *const *sp, const int32_t *harm, int32_t n_h,
                                     vn_arena *arena, vn_segspectra *out, int64_t *n_uncovered, vn_counters *cnt) {
    (void)cnt;
    if (!sp || !harm || n_h < 1 || n_h > 8 || !out || !sp[0]) return VN_EINVAL;
    const vn_segspectra *s0 = sp[0];
    if (s0->emit != VN_EMIT_POWER || harm[0] != 1 || !s0->data || !s0->t_mid) return VN_EINVAL;
    const double df0 = 1.0 / ((double)s0->P * s0->T_seg);
    int32_t r[8];
    for (int32_t h = 1; h < n_h; h++) {
        const vn_segspectra *sh = sp[h];
        if (!sh || sh->emit != VN_EMIT_POWER || !sh->data || !sh->t_mid || harm[h] < 1) return VN_EINVAL;
        if (sh->n_seg != s0->n_seg || sh->n_col != s0->n_col) return VN_EINVAL;
        for (int32_t s = 0; s < s0->n_seg; s++)
            if (fabs(sh->t_mid[s] + (sh->ref_time_gps - s0->ref_time_gps) - s0->t_mid[s]) > 1e-5 * s0->T_seg) {
                HDBG("harm sum: t_mid[%d] %.9f vs %.9f\n", s, sh->t_mid[s], s0->t_mid[s]);
                return VN_EINVAL;
            }
        for (int32_t c = 0; c < s0->n_col; c++) {
            double a = harm[h] * (s0->col_fd ? s0->col_fd[c] : 0.0), b = sh->col_fd ? sh->col_fd[c] : 0.0;
            double a2 = harm[h] * (s0->col_fdd ? s0->col_fdd[c] : 0.0), b2 = sh->col_fdd ? sh->col_fdd[c] : 0.0;
            if (fabs(a - b) > 1e-9 * (fabs(a) + 1e-30) && fabs(a - b) > 1e-30) return VN_EINVAL;
            if (fabs(a2 - b2) > 1e-9 * (fabs(a2) + 1e-40) && fabs(a2 - b2) > 1e-40) return VN_EINVAL;
        }
        const double dfh = 1.0 / ((double)sh->P * sh->T_seg);
        double rr = harm[h] * df0 / dfh;
        r[h] = (int32_t)llround(rr);
        if (r[h] < 1 || fabs(rr - r[h]) > 1e-9 * rr) return VN_EINVAL;
    }
    *out = *s0;
    const int64_t row = (int64_t)s0->n_bins + 2 * (int64_t)s0->pad_bins;
    const size_t nfl = (size_t)s0->n_seg * (size_t)s0->n_col * (size_t)s0->stride;
    float *data = (float *)vn_arena_alloc(arena, nfl * sizeof(float), 64);
    uint8_t *act = (uint8_t *)vn_arena_alloc(arena, (size_t)s0->n_seg, 8);
    if (!data || !act) return VN_ENOMEM;
    memcpy(data, s0->data, nfl * sizeof(float));
    for (int32_t s = 0; s < s0->n_seg; s++) act[s] = s0->seg_active ? s0->seg_active[s] : 1;
    int64_t unc = 0;
    for (int32_t h = 1; h < n_h; h++) {
        const vn_segspectra *sh = sp[h];
        const double dfh = 1.0 / ((double)sh->P * sh->T_seg);
        const int64_t rowh = (int64_t)sh->n_bins + 2 * (int64_t)sh->pad_bins;
        for (int32_t s = 0; s < s0->n_seg; s++) {
            if (sh->seg_active && !sh->seg_active[s]) act[s] = 0;
            /* physical frequency of bin 0 of the fundamental row, times harm[h], as a bin index of sp[h] */
            double nu0 = ((double)(s0->k0 ? s0->k0[s] : 0) - s0->pad_bins + (s0->subbin_u ? s0->subbin_u[s] : 0.0)) * df0;
            double fh = harm[h] * (s0->f_het + nu0);
            double x = (fh - sh->f_het) / dfh - (double)(sh->k0 ? sh->k0[s] : 0) + sh->pad_bins -
                       (sh->subbin_u ? sh->subbin_u[s] : 0.0);
            int64_t o = llround(x);
            if (fabs(x - (double)o) > 1e-6) {
                HDBG("harm sum: seg %d bin offset %.9f (f_het %.9f %.9f k0 %lld %lld pad %d %d)\n", s, x, s0->f_het,
                     sh->f_het, (long long)(s0->k0 ? s0->k0[s] : 0), (long long)(sh->k0 ? sh->k0[s] : 0), s0->pad_bins,
                     sh->pad_bins);
                return VN_EINVAL;
            }
            for (int32_t c = 0; c < s0->n_col; c++) {
                float *dst = data + ((size_t)s * s0->n_col + c) * s0->stride;
                const float *src = sh->data + ((size_t)s * sh->n_col + c) * sh->stride;
                const int64_t rh = r[h];
                int64_t j_lo = o >= 0 ? 0 : (-o + rh - 1) / rh;          /* first j with o + rh j >= 0 */
                int64_t j_hi = (rowh - 1 - o) < 0 ? -1 : (rowh - 1 - o) / rh; /* last j with o + rh j <= rowh - 1 */
                if (j_hi > row - 1) j_hi = row - 1;
                for (int64_t j = j_lo; j <= j_hi; j++) dst[j] += src[o + rh * j];
                int64_t a = s0->pad_bins, b = s0->pad_bins + s0->n_bins - 1;
                if (j_lo > a) unc += (j_lo < b + 1 ? j_lo : b + 1) - a;
                if (j_hi < b) unc += b - (j_hi > a - 1 ? j_hi : a - 1);
            }
        }
    }
    out->data = data;
    out->seg_active = act;
    if (n_uncovered) *n_uncovered = unc;
    return VN_OK;
}
