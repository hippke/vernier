/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Tiling: the box's bounding box in (f, fd, fdd) is cut into n_f x n_fd x n_fdd equal cells,
 *   n_f = ceil(W_f / prep.tile.df_hz), n_fd = ceil(H_fd / dfd) (1 if dfd <= 0), n_fdd likewise;
 * tile id = (i_f n_fd + i_fd) n_fdd + i_fdd (f outermost). Each tile is de-chirped along its centre track
 * (f_c, fd_c, fdd_c) at refTime. With tau = max |t - refTime| over the data window:
 *   band_hz = W + dfd tau + dfdd tau^2 / 2           (tile_centre; = W + dfd T/2 + dfdd T^2/8 at mid-span refTime)
 *   band_hz = max f(t) - min f(t) over tile x window  (dechirp none: single-tile mode)
 * read band = [min f(t), max f(t)] over tile x window, widened by the halo (auto: 1.06e-4 f_max + taps / T_sft).
 * Tiles are slices of the bounding box; the bank keeps only points inside the (padded) box. The data set is
 * not needed (d may be NULL). */
#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "exec_internal.h"
#include "../bank/bank_internal.h"

typedef struct {
    double f[2], fd[2], fdd[2];
} bbox;

static void box_bounds(const vn_plan *p, bbox *b) {
    const vn_box *x = &p->box;
    b->f[0] = x->f[0];
    b->f[1] = x->f[1];
    double f_hi = x->f[1], f_lo = x->f[0];
    if (x->fd_rule == VN_FD_RANGE) {
        b->fd[0] = x->fd[0];
        b->fd[1] = x->fd[1];
    } else {
        b->fd[0] = -f_hi / x->tau_s;
        b->fd[1] = 0.0;
    }
    if (x->fdd_rule == VN_FDD_RANGE) {
        b->fdd[0] = x->fdd[0];
        b->fdd[1] = x->fdd[1];
    } else if (x->fdd_rule == VN_FDD_AGE) {
        /* The fdd age rule uses tau_fdd_s (<= 0: tau_s); same operations as vn__box_bounds (bitwise) */
        double tf = x->tau_fdd_s > 0 ? x->tau_fdd_s : x->tau_s;
        b->fdd[0] = 0.0;
        b->fdd[1] = x->fdd_k_hi * f_hi / (tf * tf);
    } else {
        double a2 = b->fd[0] * b->fd[0], b2 = b->fd[1] * b->fd[1];
        double fd2[2] = {(b->fd[0] <= 0 && b->fd[1] >= 0) ? 0.0 : fmin(a2, b2), fmax(a2, b2)};
        double lo = INFINITY, hi = -INFINITY;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++)
                for (int k = 0; k < 2; k++) {
                    double v = x->fdd_n[i] * fd2[j] / (k ? f_hi : f_lo);
                    lo = fmin(lo, v);
                    hi = fmax(hi, v);
                }
        if (x->fdd_k_hi > 0) { /* braking wedge capped by the age rule (same operations as vn__box_bounds) */
            double tf = x->tau_fdd_s > 0 ? x->tau_fdd_s : x->tau_s;
            double cap = x->fdd_k_hi * f_hi / (tf * tf);
            lo = fmin(lo, cap);
            hi = fmin(hi, cap);
        }
        if (x->fdd_age_tau_s > 0 && !(x->fdd_k_hi > 0)) { /* age-consistent cap: as vn__box_bounds (k_hi set: age box anchor) */
            double cap = vn__agecons_cap(x->fdd_age_tau_s, b->fd[0], b->fd[1], f_lo);
            lo = fmin(lo, cap);
            hi = fmin(hi, cap);
        }
        b->fdd[0] = lo;
        b->fdd[1] = hi;
    }
}

static int64_t ncells(double extent, double step) {
    if (!(step > 0) || !(extent > 0)) return 1;
    double n = ceil(extent / step * (1 - 1e-12));
    return n < 1 ? 1 : (int64_t)n;
}

static void grid(const vn_plan *p, const bbox *b, int64_t n[3]) {
    n[0] = ncells(b->f[1] - b->f[0], p->prep.tile_df_hz);
    n[1] = ncells(b->fd[1] - b->fd[0], p->prep.tile_dfd);
    n[2] = ncells(b->fdd[1] - b->fdd[0], p->prep.tile_dfdd);
}

void vn_x_plan_box_bounds(const vn_plan *p, double lo[3], double hi[3]) {
    bbox b;
    box_bounds(p, &b);
    const double *ext[3] = {b.f, b.fd, b.fdd};
    for (int k = 0; k < 3; k++) { lo[k] = ext[k][0]; hi[k] = ext[k][1]; }
}

void vn_x_plan_tile_size(const vn_plan *p, double size[3]) {
    bbox b;
    box_bounds(p, &b);
    int64_t g[3];
    grid(p, &b, g);
    const double *ext[3] = {b.f, b.fd, b.fdd};
    for (int k = 0; k < 3; k++) size[k] = (ext[k][1] - ext[k][0]) / (double)g[k];
}

/* ---- ABI 5: tiling of binary_circ boxes ----------------------------------------------------------------------------
 * The box (f) x (a sin i) x (T_asc) is cut into n_f x n_a x n_t equal cells (P_orb is not tiled: it is resolved only
 * by the semicoherent sum); tile id = (i_f n_a + i_a) n_t + i_t (f outermost). The tile's band series is prepared in
 * the SSB frame at heterodyne f_c with fd = fdd = 0 and then resampled to the source frame of the centre orbit
 * (a_c, tasc_c, porb_c) by the binary module. band_hz covers the cell plus the orbital Doppler spread 2 f_hi a_hi Omega;
 * the read band adds the Earth Doppler halo as for isolated tiles. */
static void bin_grid(const vn_plan *p, int64_t n[3]) {
    const vn_box *x = &p->box;
    n[0] = ncells(x->f[1] - x->f[0], p->prep.tile_df_hz);
    n[1] = ncells(x->orb_a[1] - x->orb_a[0], p->prep.tile_da_lts);
    n[2] = ncells(x->orb_tasc[1] - x->orb_tasc[0], p->prep.tile_dtasc_s);
}

static vn_status bin_n_tiles(const vn_plan *p, int64_t *n) {
    int64_t g[3];
    bin_grid(p, g);
    if (g[0] > (int64_t)1 << 40 || g[1] > (int64_t)1 << 20 || g[2] > (int64_t)1 << 20 || g[0] * g[1] * g[2] > (int64_t)1 << 40)
        return VN_ERANGE;
    *n = g[0] * g[1] * g[2];
    return VN_OK;
}

static vn_status bin_tile(const vn_plan *p, int64_t tile, vn_tile_geom *out) {
    const vn_box *x = &p->box;
    int64_t g[3], nt;
    bin_grid(p, g);
    vn_status s = bin_n_tiles(p, &nt);
    if (s != VN_OK) return s;
    if (tile < 0 || tile >= nt) return VN_EINVAL;
    int64_t i2 = tile % g[2], i1 = (tile / g[2]) % g[1], i0 = tile / (g[1] * g[2]);
    memset(out, 0, sizeof *out);
    out->id = tile;
    const double *ext[3] = {x->f, x->orb_a, x->orb_tasc};
    double *dst[3] = {out->f, out->orb_a, out->orb_tasc};
    int64_t idx[3] = {i0, i1, i2};
    for (int k = 0; k < 3; k++) {
        double w = (ext[k][1] - ext[k][0]) / (double)g[k];
        dst[k][0] = ext[k][0] + w * (double)idx[k];
        dst[k][1] = idx[k] == g[k] - 1 ? ext[k][1] : ext[k][0] + w * (double)(idx[k] + 1);
    }
    out->orb_porb[0] = x->orb_porb[0];
    out->orb_porb[1] = x->orb_porb[1];
    out->f_c = 0.5 * (out->f[0] + out->f[1]);
    out->a_c = 0.5 * (out->orb_a[0] + out->orb_a[1]);
    out->tasc_c = 0.5 * (out->orb_tasc[0] + out->orb_tasc[1]);
    out->porb_c = 0.5 * (out->orb_porb[0] + out->orb_porb[1]);
    double om = 6.283185307179586 / x->orb_porb[0];
    double dop = x->orb_a[1] * om; /* max |dR/dtau| over the box */
    out->band_hz = (out->f[1] - out->f[0]) + 2.0 * out->f[1] * dop;
    double lo = out->f[0] * (1.0 - dop), hi = out->f[1] * (1.0 + dop);
    double halo = p->prep.halo_hz;
    if (halo < 0) halo = 1.06e-4 * hi + (p->prep.taps > 0 ? p->prep.taps : 12) / p->T_sft;
    out->read_lo_hz = lo - halo;
    out->read_hi_hz = hi + halo;
    return VN_OK;
}

vn_status vn_plan_n_tiles(const vn_plan *p, const vn_data *d, int64_t *n) {
    (void)d;
    if (n) *n = -1;
    if (!p || !n) return VN_EINVAL;
    if (p->box.source == VN_SOURCE_BINARY_CIRC) return bin_n_tiles(p, n);
    if (p->pt_off) {
        *n = p->pt_off[p->pt_nf];
        return VN_OK;
    }
    bbox b;
    box_bounds(p, &b);
    int64_t g[3];
    grid(p, &b, g);
    if (g[0] > (int64_t)1 << 40 || g[1] > (int64_t)1 << 20 || g[2] > (int64_t)1 << 20 || g[0] * g[1] * g[2] > (int64_t)1 << 40)
        return VN_ERANGE;
    *n = g[0] * g[1] * g[2];
    return VN_OK;
}

/* extremes of f(tau) = f + fd tau + fdd tau^2 / 2 over the tile corners and tau in [t0, t1] */
static void track_extremes(const double f[2], const double fd[2], const double fdd[2], double t0, double t1,
                           double *lo, double *hi) {
    *lo = INFINITY;
    *hi = -INFINITY;
    for (int a = 0; a < 2; a++)
        for (int b = 0; b < 2; b++)
            for (int c = 0; c < 2; c++) {
                double ts[3] = {t0, t1, t0};
                int nt = 2;
                if (fdd[c] != 0) {
                    double tv = -fd[b] / fdd[c];
                    if (tv > t0 && tv < t1) ts[nt++] = tv;
                }
                for (int i = 0; i < nt; i++) {
                    double v = f[a] + fd[b] * ts[i] + 0.5 * fdd[c] * ts[i] * ts[i];
                    if (v < *lo) *lo = v;
                    if (v > *hi) *hi = v;
                }
            }
}

/* Per-tile box (box rect_at_fmax "per_tile"): the f tile's fd / fdd ranges are the age (braking) rules evaluated at
 *   f_eff = min(f_tile_hi + delta, f_max),  f_lo_eff = max(f_tile_lo - delta, f_min),
 *   delta = max_k (covering support of stage k's bank in +f)  (R2 pad; 0 without),
 * and the f tile is cut into the plan's n_fd x n_fdd cells of THESE ranges (equal slices; prep.tile.dfd / dfdd set the
 * counts from the global bounding box, as for rectangle boxes, so the tile ids are unchanged). Every source of the per-f
 * box that a lattice point of this f tile covers (at any stage) has f in [f_lo - delta, f_hi + delta), so the tile's
 * cells contain it; each cell is a padded box of its own (bank.c), so the cells cover the per-tile box with a pad
 * overlap at interior fd / fdd faces (a superset). Braking: each fd cell gets the corner rule of n fd^2 / f over its fd
 * range and [f_lo_eff, f_eff]. Range rules keep the global range (cut as for rectangles). */
static double plan_fpad_delta(const vn_plan *p) {
    double delta = 0.0;
    if (p->box.pad_r2)
        for (int k = 0; k < p->n_stages; k++) {
            double fp = vn__stage_fpad(&p->stages[k]);
            if (fp > delta) delta = fp;
        }
    return delta;
}

/* f_hi of f tile i of n (the tiler's slice rule) and its f_eff */
static double tile_f_hi(const bbox *b, int64_t n, int64_t i) {
    double w = (b->f[1] - b->f[0]) / (double)n;
    return i == n - 1 ? b->f[1] : b->f[0] + w * (double)(i + 1);
}

/* number of fd cells of f tile i: the per-tile fd range cut at prep.tile.dfd (variable-cell per-tile tilings only) */
static int64_t per_tile_nfd(const vn_plan *p, const bbox *b, int64_t n_f, int64_t i, double delta) {
    double fe = tile_f_hi(b, n_f, i) + delta;
    if (fe > p->box.f[1]) fe = p->box.f[1];
    return ncells(fe / p->box.tau_s, p->prep.tile_dfd);
}

static int per_tile_variable(const vn_plan *p) {
    return p->box.rect_at_fmax == VN_BOX_PER_TILE && p->box.fd_rule == VN_FD_AGE && p->prep.tile_dfd > 0;
}

vn_status vn_x_per_tile_offsets(vn_plan *p) {
    free(p->pt_off);
    p->pt_off = NULL;
    p->pt_nf = 0;
    if (!per_tile_variable(p) || p->box.source != VN_SOURCE_ISOLATED) return VN_OK;
    bbox b;
    box_bounds(p, &b);
    int64_t g[3];
    grid(p, &b, g);
    if (g[0] > ((int64_t)1 << 26)) return VN_ERANGE;
    int64_t *off = malloc(sizeof(int64_t) * (size_t)(g[0] + 1));
    if (!off) return VN_ENOMEM;
    double delta = plan_fpad_delta(p);
    off[0] = 0;
    for (int64_t i = 0; i < g[0]; i++) {
        off[i + 1] = off[i] + per_tile_nfd(p, &b, g[0], i, delta) * g[2];
        if (off[i + 1] > ((int64_t)1 << 40)) {
            free(off);
            return VN_ERANGE;
        }
    }
    p->pt_off = off;
    p->pt_nf = g[0];
    return VN_OK;
}

static void cut(double lo, double hi, int64_t n, int64_t i, double out[2]) {
    double w = (hi - lo) / (double)n;
    out[0] = lo + w * (double)i;
    out[1] = i == n - 1 ? hi : lo + w * (double)(i + 1);
}

static void per_tile_ranges(const vn_plan *p, vn_tile_geom *out, const int64_t g[3], const int64_t idx[3]) {
    const vn_box *x = &p->box;
    double delta = plan_fpad_delta(p);
    double fe = out->f[1] + delta;
    if (fe > x->f[1]) fe = x->f[1];
    if (x->fd_rule == VN_FD_AGE) cut(-fe / x->tau_s, 0.0, g[1], idx[1], out->fd);
    if (x->fdd_rule == VN_FDD_AGE) {
        double tf = x->tau_fdd_s > 0 ? x->tau_fdd_s : x->tau_s;
        cut(0.0, x->fdd_k_hi * fe / (tf * tf), g[2], idx[2], out->fdd);
    } else if (x->fdd_rule == VN_FDD_BRAKING) {
        /* Braking polytope: corner rule of n fd^2 / f over this cell's fd range and [f_lo_eff, f_eff] (as vn__box_bounds) */
        double fl = out->f[0] - delta;
        if (fl < x->f[0]) fl = x->f[0];
        double a2 = out->fd[0] * out->fd[0], b2 = out->fd[1] * out->fd[1];
        double q_min = (out->fd[0] <= 0.0 && out->fd[1] >= 0.0) ? 0.0 : fmin(a2, b2), q_max = fmax(a2, b2);
        double l = INFINITY, h = -INFINITY;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++)
                for (int k = 0; k < 2; k++) {
                    double v = x->fdd_n[i] * (j ? q_max : q_min) / (k ? fe : fl);
                    l = fmin(l, v);
                    h = fmax(h, v);
                }
        if (x->fdd_k_hi > 0) { /* age cap of the wedge at this tile's f_eff (the cell's fdd face) */
            double tf = x->tau_fdd_s > 0 ? x->tau_fdd_s : x->tau_s;
            double cap = x->fdd_k_hi * fe / (tf * tf);
            l = fmin(l, cap);
            h = fmin(h, cap);
        }
        if (x->fdd_age_tau_s > 0) { /* age-consistent cap over this cell's fd range and f >= f_lo_eff */
            double cap = vn__agecons_cap(x->fdd_age_tau_s, out->fd[0], out->fd[1], fl);
            l = fmin(l, cap);
            h = fmin(h, cap);
        }
        cut(l, h, g[2], idx[2], out->fdd);
    }
}

vn_status vn_plan_tile(const vn_plan *p, const vn_data *d, int64_t tile, vn_tile_geom *out) {
    (void)d;
    if (!p || !out) return VN_EINVAL;
    if (p->box.source == VN_SOURCE_BINARY_CIRC) return bin_tile(p, tile, out);
    int64_t nt;
    vn_status s = vn_plan_n_tiles(p, d, &nt);
    if (s != VN_OK) return s;
    if (tile < 0 || tile >= nt) return VN_EINVAL;
    bbox b;
    box_bounds(p, &b);
    int64_t g[3];
    grid(p, &b, g);
    int64_t i2 = tile % g[2], i1 = (tile / g[2]) % g[1], i0 = tile / (g[1] * g[2]);
    if (p->pt_off) {
        /* Per-tile variable cells: f tile = last offset <= tile (binary search), then (fd cell, fdd cell) */
        int64_t lo = 0, hi = p->pt_nf - 1;
        while (lo < hi) {
            int64_t mid = (lo + hi + 1) / 2;
            if (p->pt_off[mid] <= tile) lo = mid;
            else hi = mid - 1;
        }
        i0 = lo;
        int64_t rem = tile - p->pt_off[i0];
        g[1] = (p->pt_off[i0 + 1] - p->pt_off[i0]) / g[2];
        i1 = rem / g[2];
        i2 = rem % g[2];
    }
    memset(out, 0, sizeof *out);
    out->id = tile;
    const double *ext[3] = {b.f, b.fd, b.fdd};
    double *dst[3] = {out->f, out->fd, out->fdd};
    int64_t idx[3] = {i0, i1, i2};
    for (int k = 0; k < 3; k++) {
        double w = (ext[k][1] - ext[k][0]) / (double)g[k];
        dst[k][0] = ext[k][0] + w * (double)idx[k];
        dst[k][1] = idx[k] == g[k] - 1 ? ext[k][1] : ext[k][0] + w * (double)(idx[k] + 1);
    }
    if (p->box.rect_at_fmax == VN_BOX_PER_TILE) per_tile_ranges(p, out, g, idx);
    out->f_c = 0.5 * (out->f[0] + out->f[1]);
    /* I4: with an anchored stage-0 bank every tile's f_c (= heterodyne frequency, the spectra's bin origin) lies on one
     * global grid box_f_lo + m f_step, so that the bins of all tiles are one lattice */
    const vn_bank_spec *b0 = p->n_stages > 0 ? &p->stages[0].bank : NULL;
    if (b0 && b0->anchored) {
        double fb = b0->step[0] > 0 ? b0->step[0] : b0->f_bin_hz;
        if (fb > 0) out->f_c = b.f[0] + floor((out->f_c - b.f[0]) / fb + 0.5) * fb;
    }
    /* the centre track is what prep removes: dechirp "none" heterodynes at f_c only (bandseries.c), so the track is
     * (f_c, 0, 0) and spectra columns, bank offsets and candidates are relative to it */
    int dc = p->prep.dechirp == VN_DECHIRP_TILE_CENTRE;
    out->fd_c = dc ? 0.5 * (out->fd[0] + out->fd[1]) : 0.0;
    out->fdd_c = dc ? 0.5 * (out->fdd[0] + out->fdd[1]) : 0.0;
    double t0 = p->window_gps[0] - p->box.ref_time_gps, t1 = p->window_gps[1] - p->box.ref_time_gps;
    double tm = fmax(fabs(t0), fabs(t1));
    double lo, hi;
    track_extremes(out->f, out->fd, out->fdd, t0, t1, &lo, &hi);
    if (p->prep.dechirp == VN_DECHIRP_TILE_CENTRE)
        out->band_hz = (out->f[1] - out->f[0]) + (out->fd[1] - out->fd[0]) * tm +
                       0.5 * (out->fdd[1] - out->fdd[0]) * tm * tm;
    else
        out->band_hz = hi - lo;
    double halo = p->prep.halo_hz;
    if (halo < 0) halo = 1.06e-4 * hi + (p->prep.taps > 0 ? p->prep.taps : 12) / p->T_sft;
    out->read_lo_hz = lo - halo;
    out->read_hi_hz = hi + halo;
    out->sky_patch = 0;
    return VN_OK;
}
