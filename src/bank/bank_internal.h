/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * bank_internal.h -- bank internals: metrics, lattice generators, padded tile regions, column intervals.
 *
 * Geometry derivations:
 *  - One lattice per box: theta_abs = O + gen (N + s), N in Z^3 (global integer coordinates), O = centre of the box's
 *    bounding rectangle, s = random shift in lattice units. A tile stores c = N - n_t with n_t an even integer vector
 *    near the tile centre, so lam = theta_abs - tile_centre = origin + gen (c + s), origin = O - tile_c + gen n_t.
 *  - gen is upper triangular, so column 0 is the pure f direction: for a fixed column (N1, N2) membership of the
 *    padded region is one integer interval of N0, computed by vn__column_range from the global N (tile independent;
 *    the twin python/vernier/twins_bank.py repeats the same floating-point operations in the same order).
 *  - Parity lattices: A3* (BCC) = { N : N0 = N1 = N2 mod 2 } with gen = U^-1 (a/2) (a = 4 R / sqrt 5), A2* (hex) =
 *    { N : N0 = N1 mod 2 } with gen = U^-1 diag(a/2, a sqrt3 / 2) (a = sqrt3 R); U = upper Cholesky factor of the
 *    metric. Rectangular grids (fftgrid, rect_fmean) have no parity rule.
 *  - Covering ellipsoid of a lattice in c space: x^T C x <= 1 with C^-1 = 5/4 I (A3*), diag(4/3, 4/9) (A2*), ndim/4 I
 *    (rect, outer ellipsoid of the Voronoi box). In physical units Q = gen C^-1 gen^T; a contraction of column 0 by
 *    kappa <= 1 contracts Q accordingly and stays a covering (rule template U^-1 D lambda).
 */
#ifndef VN_BANK_INTERNAL_H
#define VN_BANK_INTERNAL_H

#include "vernier.h"
#include "vn_bank_x.h"

#define VN_BANK_MAX_HS 16
#define VN_PI 3.14159265358979323846

typedef struct {
    double n[3];  /* normal in (f, fd, fdd) */
    double b;     /* n . theta <= b (closed) or < b (open) */
    int open;
} vn__hs;

typedef struct {
    int nhs;
    vn__hs hs[VN_BANK_MAX_HS];
    double O[3];        /* lattice anchor (box bounding-rectangle centre) */
    double tc[3];       /* tile centre track */
    int64_t nt[3];      /* tile offset of the integer coordinates (even) */
    double blo[3], bhi[3]; /* bounding rectangle of the region (incl. padding) */
} vn__region;

/* box bounding rectangle in (f, fd, fdd) at refTime */
vn_status vn__box_bounds(const vn_box *box, double lo[3], double hi[3]);
/* 3x3 metric of a stage in (f, fd, fdd) at refTime: semicoherent G_semi(L, N) or coherent G_coh(T); frame shift by
 * t_centre (stage centre - refTime) */
vn_status vn__stage_metric(const vn_stage_spec *st, vn_metric_kind m, double t_centre, double G[3][3]);
void vn__gsemi(double L, int32_t N, double G[3][3]);
/* upper Cholesky G = U^T U of the leading n x n block (n = 2, 3); VN_EINVAL if not positive definite */
vn_status vn__chol_upper(const double G[3][3], int n, double U[3][3]);
void vn__inv_upper(const double U[3][3], int n, double Ui[3][3]);
/* parity period of lattice dims (2 for the A3-star and A2-star dims, 1 otherwise) and the active dimension count */
int vn__bank_ndim(const vn_bank_tile *b);
int vn__is_parity(vn_bank_kind k);
/* covering ellipsoid in physical units Q = gen C^-1 gen^T */
void vn__cover_Q(const vn_bank_tile *b, double Q[3][3]);
/* support of the covering set in direction n (padding of a halfspace) */
double vn__pad(const vn_bank_tile *b, const double n[3]);
/* region of a bank on a tile: padded box halfspaces (+ interior tile faces if tile_faces) */
vn_status vn__region_make(const vn_bank_tile *b, const vn_box *box, const vn_tile_geom *tile, int tile_faces,
                          vn__region *r);
/* N0 interval [*lo, *hi] (parity respected; empty if *lo > *hi) of the column (N1, N2); 0 if the column is empty */
int vn__column_range(const vn_bank_tile *b, const vn__region *r, int64_t N1, int64_t N2, int64_t *lo, int64_t *hi);
/* membership of the global point N in the region (column interval test) */
int vn__region_contains(const vn_bank_tile *b, const vn__region *r, const int64_t N[3]);

double vn__now_ns(void);


/* SHARED1: exact membership rule of FFT-grid rect_window children (children.c's fast path): the children of a
 * parent with lam are c = r + w, r_d = floor((lam_d - o_d) * ig_d - s_d + 0.5), w_d in [wlo_d, whi_d], clipped to
 * the integer box [g_lo, g_hi] (bank box and axis-aligned tile region, rect_clip_box_exact). Returns 1 and fills g
 * when the child bank qualifies (rect_window, diagonal generator, non-parity lattice, axis-aligned region), 0 else. */
typedef struct {
    int nd;                       /* leading active dims */
    int64_t g_lo[3], g_hi[3];     /* clip box, inclusive (empty if g_lo > g_hi in a dim) */
    int32_t wlo[3], whi[3];       /* window offsets (0 for inactive dims) */
    double o[3], s[3], ig[3], g[3]; /* origin, shift, 1 / gen[d][d], gen[d][d] */
    int64_t u_cnt;                /* unclipped children per parent (window volume) */
} vn__rect_children_geom;
int vn__children_rect_geom(const vn_stage_spec *cs, const vn_bank_tile *cb, const vn_stage_spec *ps,
                           const vn_box *box, const vn_tile_geom *tile, vn__rect_children_geom *g);

#endif
