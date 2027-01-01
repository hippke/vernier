/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Stage banks on tiles -- fftgrid, a3star (BCC), a2star (hex), rect_fmean; random shifts; R2 padding; exact
 * counts per tile (Lattice, contraction to an integer f stride, stage-0 columns,
 * N4 scbcc.py (G_semi, slab-dilated box of dilated_box_vertices_G), R2/AUDIT_R2 (padded covering count).
 * Geometry conventions: bank_internal.h. Every floating-point expression that decides membership is repeated in the
 * same order by python/vernier/twins_bank.py (counts = twin exactly). */
#include <math.h>
#include <string.h>

#include "bank_internal.h"

#define VN_I64_SAFE 4.0e18

/* age of the fdd rule: ABI 2 (B3) vn_box.tau_fdd_s, <= 0 means tau_s */
static double tau_fdd(const vn_box *b) { return b->tau_fdd_s > 0 ? b->tau_fdd_s : b->tau_s; }

int vn__is_parity(vn_bank_kind k) { return k == VN_BANK_A3STAR || k == VN_BANK_A2STAR; }

int vn__bank_ndim(const vn_bank_tile *b) {
    int n = 0;
    for (int d = 0; d < VN_NPHYS; d++) n += b->gen[d][d] != 0.0;
    return n;
}

static int is_active(const vn_bank_tile *b, int d) { return b->gen[d][d] != 0.0; }

/* ---------------------------------------------------------------------------------------------- box geometry */
vn_status vn__box_bounds(const vn_box *box, double lo[3], double hi[3]) {
    if (!box || !(box->f[1] > box->f[0]) || !(box->f[0] > 0)) return VN_EINVAL;
    lo[0] = box->f[0];
    hi[0] = box->f[1];
    if (box->fd_rule == VN_FD_RANGE) {
        if (!(box->fd[1] >= box->fd[0])) return VN_EINVAL;
        lo[1] = box->fd[0];
        hi[1] = box->fd[1];
    } else if (box->fd_rule == VN_FD_AGE) {
        if (!(box->tau_s > 0)) return VN_EINVAL;
        lo[1] = -box->f[1] / box->tau_s;
        hi[1] = 0.0;
    } else {
        return VN_EINVAL;
    }
    if (box->fdd_rule == VN_FDD_RANGE) {
        if (!(box->fdd[1] >= box->fdd[0])) return VN_EINVAL;
        lo[2] = box->fdd[0];
        hi[2] = box->fdd[1];
    } else if (box->fdd_rule == VN_FDD_AGE) {
        double tf = tau_fdd(box);
        if (!(tf > 0) || !(box->fdd_k_hi > 0)) return VN_EINVAL;
        lo[2] = 0.0;
        hi[2] = box->fdd_k_hi * box->f[1] / (tf * tf);
    } else if (box->fdd_rule == VN_FDD_BRAKING) {
        /* bounding rectangle of n fd^2 / f (conservative superset of the braking box) */
        if (!(box->fdd_n[1] >= box->fdd_n[0])) return VN_EINVAL;
        double q_min = (lo[1] <= 0.0 && hi[1] >= 0.0) ? 0.0 : fmin(lo[1] * lo[1], hi[1] * hi[1]);
        double q_max = fmax(lo[1] * lo[1], hi[1] * hi[1]);
        double l = INFINITY, h = -INFINITY;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++)
                for (int k = 0; k < 2; k++) {
                    double v = box->fdd_n[i] * (j ? q_max : q_min) / box->f[k];
                    l = fmin(l, v);
                    h = fmax(h, v);
                }
        if (box->fdd_k_hi > 0) { /* age cap of the wedge (tiles.c box_bounds, same operations) */
            double tf = tau_fdd(box);
            double cap = box->fdd_k_hi * box->f[1] / (tf * tf);
            l = fmin(l, cap);
            h = fmin(h, cap);
        }
        /* Age-consistent cap of the bounding rectangle (tiles.c box_bounds, same operations). With an age cap
         * k_hi the rectangle stays the age box's (lattice anchor O and tiling of the per-tile age box design, so the
         * region's lattice is the age box's and its templates a subset of them); per-tile cells are capped either way. */
        if (box->fdd_age_tau_s > 0 && !(box->fdd_k_hi > 0)) {
            double cap = vn__agecons_cap(box->fdd_age_tau_s, lo[1], hi[1], box->f[0]);
            l = fmin(l, cap);
            h = fmin(h, cap);
        }
        lo[2] = l;
        hi[2] = h;
    } else {
        return VN_EINVAL;
    }
    return VN_OK;
}

/* ---------------------------------------------------------------------------------------------- covering geometry */
/* [111]-oriented A3* (vn_bank_spec.orient = 1). M = R S in units of a/2: S maps the parity lattice
 * {n0 = n1 = n2 mod 2} onto itself with S (2,0,0) = (1,1,1) (S e0 = (1,1,1)/2, S e1 = e1, S e2 = (-3,3,1)/2, det 1),
 * R the rotation with rows (1,1,1)/sqrt3, (-1,2,-1)/sqrt6, (-1,0,1)/sqrt2 (sign of row 2 chosen so M22 > 0).
 * M is upper triangular, so gen = U^-1 M (a/2) keeps a pure-f column 0 and the back-substitution enumeration.
 * The covering ball of radius sqrt(5)/2 (in a/2 units) is {c : c^T M^T M c <= 5/4} in c space: C^-1 = 5/4 (M^T M)^-1. */
const double VN_A3_M111[3][3] = {
    {0.86602540378443864676, 0.57735026918962576451, 0.28867513459481288225},
    {0.0, 0.81649658092772603273, 1.63299316185545206546},
    {0.0, 0.0, 1.41421356237309504880}};

static void cinv_m111(double C[3][3]) {
    /* 5/4 (M^T M)^-1 = 5/4 M^-1 M^-T, M^-1 upper triangular */
    double Mi[3][3];
    vn__inv_upper(VN_A3_M111, 3, Mi);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) C[i][j] = 1.25 * (Mi[i][0] * Mi[j][0] + Mi[i][1] * Mi[j][1] + Mi[i][2] * Mi[j][2]);
}

static void cinv_diag(const vn_bank_tile *b, double ci[3]) {
    int nd = vn__bank_ndim(b);
    for (int d = 0; d < 3; d++) ci[d] = 0.0;
    if (b->kind == VN_BANK_A3STAR) {
        ci[0] = ci[1] = ci[2] = 1.25;
    } else if (b->kind == VN_BANK_A2STAR) {
        ci[0] = 4.0 / 3.0;
        ci[1] = 4.0 / 9.0;
    } else {
        for (int d = 0; d < 3; d++)
            if (is_active(b, d)) ci[d] = (double)nd / 4.0;
    }
}

void vn__cover_Q(const vn_bank_tile *b, double Q[3][3]) {
    if (b->is_pattern) {
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) Q[i][j] = b->pat_cover_Q[i][j];
        return;
    }
    double ci[3];
    if (b->kind == VN_BANK_A3STAR && b->orient == 1) {
        double C[3][3], T[3][3];
        cinv_m111(C);
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) T[i][j] = b->gen[i][0] * C[0][j] + b->gen[i][1] * C[1][j] + b->gen[i][2] * C[2][j];
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) Q[i][j] = T[i][0] * b->gen[j][0] + T[i][1] * b->gen[j][1] + T[i][2] * b->gen[j][2];
        return;
    }
    cinv_diag(b, ci);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            Q[i][j] = b->gen[i][0] * ci[0] * b->gen[j][0] + b->gen[i][1] * ci[1] * b->gen[j][1] +
                      b->gen[i][2] * ci[2] * b->gen[j][2];
}

double vn__pad(const vn_bank_tile *b, const double n[3]) {
    if (vn__is_parity(b->kind)) {
        double Q[3][3];
        vn__cover_Q(b, Q);
        double q = 0.0;
        for (int i = 0; i < 3; i++) q = q + n[i] * (Q[i][0] * n[0] + Q[i][1] * n[1] + Q[i][2] * n[2]);
        return sqrt(q > 0.0 ? q : 0.0);
    }
    /* rectangular grids: support of the centred fundamental parallelepiped (rule template = rounding in c); anchored
     * banks (I4) are not padded in fd / fdd: only the f column of gen contributes */
    double s = 0.0;
    for (int k = 0; k < (b->anchored ? 1 : 3); k++)
        if (is_active(b, k)) s = s + fabs(n[0] * b->gen[0][k] + n[1] * b->gen[1][k] + n[2] * b->gen[2][k]);
    return 0.5 * s;
}

static void add_hs(vn__region *r, double n0, double n1, double n2, double bb, int open) {
    vn__hs *h = &r->hs[r->nhs++];
    h->n[0] = n0;
    h->n[1] = n1;
    h->n[2] = n2;
    h->b = bb;
    h->open = open;
}

static double even_round(double x) { return 2.0 * floor(0.5 * x + 0.5); }

/* Region of the bank on the tile. Box halfspaces are moved outward by the covering support when box->pad_r2 (R2 /
 * AUDIT_R7: every lattice point whose covering cell meets the box is kept); interior tile faces are half-open
 * [lo, hi) so that the tiles partition the padded box bank. */
vn_status vn__region_make(const vn_bank_tile *b, const vn_box *box, const vn_tile_geom *tile, int tile_faces,
                          vn__region *r) {
    double lo[3], hi[3];
    vn_status s = vn__box_bounds(box, lo, hi);
    if (s != VN_OK) return s;
    memset(r, 0, sizeof *r);
    for (int d = 0; d < 3; d++) r->O[d] = 0.5 * (lo[d] + hi[d]);
    /* Per-tile box: replaces the fd / fdd ranges by the tile's own (vn_plan_tile: the box at the tile's
     * f_hi plus the plans' largest covering f pad, capped at f_max); the lattice origin O stays the global box centre,
     * so every tile realises the same global lattice and only the region differs. Only the f faces are tile faces. */
    int per_tile = box->rect_at_fmax == VN_BOX_PER_TILE;
    if (per_tile) {
        if (!(tile->fd[0] <= tile->fd[1]) || !(tile->fdd[0] <= tile->fdd[1])) return VN_EINVAL;
        lo[1] = tile->fd[0];
        hi[1] = tile->fd[1];
        lo[2] = tile->fdd[0];
        hi[2] = tile->fdd[1];
        /* a dimension the bank does not resolve (gen[d][d] = 0: one row at O[d]) keeps its row at the centre of the
         * tile's own range, as the rectangle does (there O[d] is the centre of every tile's range) */
        for (int d = 1; d < 3; d++)
            if (!is_active(b, d)) r->O[d] = 0.5 * (lo[d] + hi[d]);
    }
    /* per-f box (rect_at_fmax false): the region is the age polytope, so an unresolved dimension's one row at the
     * global box centre can lie outside a low-f tile's part of it (fd: -f_max / (2 tau) < -f_tile / tau); put it at the
     * centre of the tile's per-f range, as the rectangle and the per-tile box do */
    if (!box->rect_at_fmax) {
        double ft = fmin(tile->f[1], hi[0]);
        if (!is_active(b, 1) && box->fd_rule == VN_FD_AGE) r->O[1] = -0.5 * ft / box->tau_s;
        if (!is_active(b, 2) && box->fdd_rule == VN_FDD_AGE) {
            double tf = tau_fdd(box);
            r->O[2] = 0.5 * box->fdd_k_hi * ft / (tf * tf);
        }
    }
    r->tc[0] = tile->f_c;
    r->tc[1] = tile->fd_c;
    r->tc[2] = tile->fdd_c;
    int pad = box->pad_r2 != 0;
    double e[3][3] = {{1, 0, 0}, {0, 1, 0}, {0, 0, 1}};
    double m[3][3] = {{-1, 0, 0}, {0, -1, 0}, {0, 0, -1}};
    double pp[3], pm[3]; /* pads of +e_d and -e_d */
    for (int d = 0; d < 3; d++) {
        pp[d] = pad ? vn__pad(b, e[d]) : 0.0;
        pm[d] = pad ? vn__pad(b, m[d]) : 0.0;
    }
    /* f */
    add_hs(r, -1, 0, 0, -lo[0] + pm[0], 0);
    add_hs(r, 1, 0, 0, hi[0] + pp[0], 0);
    r->blo[0] = lo[0] - pm[0];
    r->bhi[0] = hi[0] + pp[0];
    /* fd */
    if (box->fd_rule == VN_FD_AGE && !box->rect_at_fmax) {
        double n[3] = {-1.0 / box->tau_s, -1.0, 0.0};
        double p = pad ? vn__pad(b, n) : 0.0;
        add_hs(r, n[0], n[1], n[2], p, 0);  /* fd >= -f / tau */
        add_hs(r, 0, 1, 0, 0.0 + pp[1], 0); /* fd <= 0 */
        r->blo[1] = -r->bhi[0] / box->tau_s - p;
        r->bhi[1] = pp[1];
    } else {
        add_hs(r, 0, -1, 0, -lo[1] + pm[1], 0);
        add_hs(r, 0, 1, 0, hi[1] + pp[1], 0);
        r->blo[1] = lo[1] - pm[1];
        r->bhi[1] = hi[1] + pp[1];
    }
    /* fdd */
    if (box->fdd_rule == VN_FDD_AGE && !box->rect_at_fmax) {
        double kt = box->fdd_k_hi / (tau_fdd(box) * tau_fdd(box));
        double n[3] = {-kt, 0.0, 1.0};
        double p = pad ? vn__pad(b, n) : 0.0;
        add_hs(r, 0, 0, -1, 0.0 + pm[2], 0); /* fdd >= 0 */
        add_hs(r, n[0], n[1], n[2], p, 0);   /* fdd <= k f / tau^2 */
        r->blo[2] = -pm[2];
        r->bhi[2] = kt * r->bhi[0] + p;
    } else {
        add_hs(r, 0, 0, -1, -lo[2] + pm[2], 0);
        add_hs(r, 0, 0, 1, hi[2] + pp[2], 0);
        r->blo[2] = lo[2] - pm[2];
        r->bhi[2] = hi[2] + pp[2];
    }
    /* Per-tile braking region n_lo fd^2 / f <= fdd <= n_hi fd^2 / f inside the tile's (cell's) fd range
     * [fd_lo, fd_hi] (fd_hi <= 0) as a convex polytope in (fd, fdd) of halfspaces only, so that every membership path
     * (CPU and GPU) stays exact:
     *  - upper: the chord of c_hi fd^2 over [fd_lo, fd_hi]; the region lies below c_hi fd^2, which lies below its chord
     *    on that interval (the sources a cell must cover have fd in it);
     *  - lower: tangents of c_lo fd^2 at fd_lo (1, 3/4, 1/2, 1/4); the region lies above the convex parabola.
     * The sources of an f tile have f in [f_tile_lo - delta, f_tile_hi + delta] (tiles.c); with the tile width W >= delta:
     * c_hi = n_hi / max(f_min, f_tile_lo - W) >= n_hi / f and c_lo = n_lo / min(f_max, f_tile_hi + W) <= n_lo / f, valid
     * for every fd / fdd cell of the tile; 1e-12 outward margins for rounding. */
    /* Unresolved dimensions (curved region and braking polytope): a dimension the bank does not resolve (gen[d][d] = 0)
     * has one row at the tile's centre O[d] that stands for the tile's whole range [lo[d], hi[d]] (the stage tolerates
     * it by design), so a face with a component along it is moved out by |n_d| times the half range ext[d] (the row
     * covers every source within ext[d] of it in that dimension); without this the braking faces cut sources whose fdd
     * (fd) differs from the row's. ext = 0 for resolved dimensions (unchanged). */
    double ext[3] = {0.0, 0.0, 0.0};
    if (per_tile)
        for (int d = 1; d < 3; d++)
            if (!is_active(b, d)) ext[d] = 0.5 * (hi[d] - lo[d]);
    if (per_tile && box->fdd_rule == VN_FDD_BRAKING && tile->fd[1] <= 0.0 && tile->fd[0] < tile->fd[1] &&
        box->fdd_n[0] >= 0.0 && box->fdd_n[1] > box->fdd_n[0]) {
        double a = tile->fd[0], bq = tile->fd[1];
        double W = tile->f[1] - tile->f[0];
        double fl = tile->f[0] - W, fh = tile->f[1] + W;
        if (fl < box->f[0]) fl = box->f[0];
        if (fh > box->f[1]) fh = box->f[1];
        double c_hi = box->fdd_n[1] / fl * (1.0 + 1e-12);
        double c_lo = box->fdd_n[0] / fh * (1.0 - 1e-12);
        double nc[3] = {0.0, -c_hi * (a + bq), 1.0};
        add_hs(r, nc[0], nc[1], nc[2],
               -c_hi * a * bq + (pad ? vn__pad(b, nc) : 0.0) + (fabs(nc[1]) * ext[1] + fabs(nc[2]) * ext[2]), 0);
        if (c_lo > 0.0) {
            static const double fr[4] = {1.0, 0.75, 0.5, 0.25};
            for (int i = 0; i < 4; i++) {
                double t = a * fr[i];
                double nt[3] = {0.0, 2.0 * c_lo * t, -1.0};
                add_hs(r, nt[0], nt[1], nt[2],
                       c_lo * t * t + (pad ? vn__pad(b, nt) : 0.0) + (fabs(nt[1]) * ext[1] + fabs(nt[2]) * ext[2]), 0);
            }
        }
    }
    /* Age-consistent face. A source with a constant braking index n >= 0 and a true age t >= tau_a obeys
     * fdd <= |fd| / tau_a + fd^2 / f (docs/method.md: t = f / ((n - 1) |fd|) (1 - (f / f_i)^(n - 1)) < f / ((n - 1) |fd|)
     * for n > 1, so n < 1 + f / (tau_a |fd|); n <= 1 gives fdd <= fd^2 / f). With fd in the cell's [fd_lo, fd_hi]
     * (fd_hi <= 0) and f >= fl (as the chord above): |fd| / tau_a + fd^2 / f <= -s fd + c fd^2 <= -s fd + chord of c fd^2,
     * s = (1 / tau_a)(1 + 1e-12), c = (1 / fl)(1 + 1e-12): one halfspace fdd + (s - c (fd_lo + fd_hi)) fd <= -c fd_lo fd_hi,
     * padded like the chord (covering support, unresolved dimensions). It is intersected with the braking polytope. */
    if (per_tile && box->fdd_rule == VN_FDD_BRAKING && box->fdd_age_tau_s > 0 && tile->fd[1] <= 0.0 &&
        tile->fd[0] < tile->fd[1]) {
        double a = tile->fd[0], bq = tile->fd[1];
        double W = tile->f[1] - tile->f[0];
        double fl = tile->f[0] - W;
        if (fl < box->f[0]) fl = box->f[0];
        double c = (1.0 / fl) * (1.0 + 1e-12);
        double sl = (1.0 / box->fdd_age_tau_s) * (1.0 + 1e-12);
        double na[3] = {0.0, sl - c * (a + bq), 1.0};
        add_hs(r, na[0], na[1], na[2],
               -c * a * bq + (pad ? vn__pad(b, na) : 0.0) + (fabs(na[1]) * ext[1] + fabs(na[2]) * ext[2]), 0);
    }
    /* Exact curved braking test (on top of the polytope above, which it refines; vn__curved_fbounds). The
     * covering set of a lattice point lies in the axis box of half widths w_d = max(pad(+e_d), pad(-e_d)) (the
     * support of the set in +-e_d), so a point is kept iff that box meets the braking region of the tile's (cell's) fd
     * range; for a column (fd, fdd) this is one f interval. */
    if (per_tile && box->fdd_curved && box->fdd_rule == VN_FDD_BRAKING && box->fdd_n[0] >= 0.0 &&
        box->fdd_n[1] >= box->fdd_n[0]) {
        r->cv = 1;
        r->cv_n[0] = box->fdd_n[0];
        r->cv_n[1] = box->fdd_n[1];
        for (int d = 0; d < 3; d++) r->cv_w[d] = (pp[d] > pm[d] ? pp[d] : pm[d]) + ext[d];
        r->cv_fd[0] = tile->fd[0];
        r->cv_fd[1] = tile->fd[1];
    }
    if (tile_faces) {
        const double *tl[3] = {tile->f, tile->fd, tile->fdd};
        for (int d = 0; d < (per_tile ? 1 : 3); d++) {
            double tol = 1e-12 * (fabs(lo[d]) + fabs(hi[d]));
            double nl[3] = {0, 0, 0};
            if (tl[d][0] > lo[d] + tol) { /* closed lower face theta_d >= tile lo */
                nl[d] = -1.0;
                add_hs(r, nl[0], nl[1], nl[2], -tl[d][0], 0);
                if (tl[d][0] > r->blo[d]) r->blo[d] = tl[d][0];
            }
            if (tl[d][1] < hi[d] - tol) { /* open upper face theta_d < tile hi */
                double nu[3] = {0, 0, 0};
                nu[d] = 1.0;
                add_hs(r, nu[0], nu[1], nu[2], tl[d][1], 1);
                if (tl[d][1] < r->bhi[d]) r->bhi[d] = tl[d][1];
            }
        }
    }
    /* tile offset of the integer coordinates: even, by back substitution (gen upper triangular) */
    double n2 = is_active(b, 2) ? even_round((r->tc[2] - r->O[2]) / b->gen[2][2]) : 0.0;
    double n1 = is_active(b, 1) ? even_round((r->tc[1] - r->O[1] - b->gen[1][2] * n2) / b->gen[1][1]) : 0.0;
    double n0 = even_round((r->tc[0] - r->O[0] - b->gen[0][1] * n1 - b->gen[0][2] * n2) / b->gen[0][0]);
    if (!(fabs(n0) < VN_I64_SAFE && fabs(n1) < VN_I64_SAFE && fabs(n2) < VN_I64_SAFE)) return VN_ERANGE;
    r->nt[0] = (int64_t)n0;
    r->nt[1] = (int64_t)n1;
    r->nt[2] = (int64_t)n2;
    return VN_OK;
}

static int parity_of(int64_t x) { return (int)(x & 1); }

/* Per-column f interval of the curved braking test. A lattice point p = (f, fd, fdd) is kept iff its covering
 * box [f +- w0] x [fd +- w1] x [fdd +- w2] meets R = { n_lo fd'^2 / f' <= fdd' <= n_hi fd'^2 / f', fd' in [fd_a, fd_b] }.
 * With I = [fd - w1, fd + w1] cut to [fd_a, fd_b], q_max = max I^2, q_min = min I^2 (0 if 0 in I), a source x in R
 * covered by p satisfies fdd - w2 <= n_hi q_max / (f - w0) and fdd + w2 >= n_lo q_min / (f + w0), i.e.
 *   f <= F_h = w0 + n_hi q_max / (fdd - w2)  (if fdd - w2 > 0; else no upper bound),
 *   f >= F_l = n_lo q_min / (fdd + w2) - w0  (if n_lo q_min > 0; then fdd + w2 > 0 is required).
 * Outward margins 1e-12 (relative) on fdd - w2, fdd + w2 and both bounds cover the rounding of every operation. An
 * empty cut interval I (only by rounding: the fd halfspaces bound fd to [fd_a - w1, fd_b + w1]) uses the nearest
 * endpoint. Repeated bit for bit by children.c (through this function), python/vernier/twins_bank.py and the GPU. */
int vn__curved_fbounds(const vn__region *r, double fd, double fdd, double *Fl, double *Fh) {
    double w0 = r->cv_w[0], w1 = r->cv_w[1], w2 = r->cv_w[2];
    double a = fd - w1, c = fd + w1;
    if (a < r->cv_fd[0]) a = r->cv_fd[0];
    if (c > r->cv_fd[1]) c = r->cv_fd[1];
    if (a > c) {
        if (fd > r->cv_fd[1]) a = c;
        else c = a;
    }
    double a2 = a * a, c2 = c * c;
    double qmax = a2 > c2 ? a2 : c2;
    double qmin = (a <= 0.0 && c >= 0.0) ? 0.0 : (a2 < c2 ? a2 : c2);
    double m = 1e-12 * (fabs(fdd) + w2);
    *Fl = -INFINITY;
    *Fh = INFINITY;
    double du = fdd - w2 - m;
    if (du > 0.0) *Fh = (w0 + r->cv_n[1] * qmax / du) * (1.0 + 1e-12);
    double nl = r->cv_n[0] * qmin;
    if (nl > 0.0) {
        double dl = fdd + w2 + m;
        if (!(dl > 0.0)) return 0;
        *Fl = (nl / dl) * (1.0 - 1e-12) - w0 * (1.0 + 1e-12);
    }
    return 1;
}

static int column_range_clamped(const vn_bank_tile *b, const vn__region *r, int64_t N1, int64_t N2, double xl,
                                double xh, int64_t *lo, int64_t *hi) {
    double x1 = (double)N1 + b->shift[1];
    double x2 = (double)N2 + b->shift[2];
    double fd = r->O[1] + b->gen[1][1] * x1 + b->gen[1][2] * x2;
    double fdd = r->O[2] + b->gen[2][2] * x2;
    double fb = r->O[0] + b->gen[0][1] * x1 + b->gen[0][2] * x2;
    for (int i = 0; i < r->nhs; i++) {
        const vn__hs *h = &r->hs[i];
        double v = h->n[1] * fd + h->n[2] * fdd;
        if (h->n[0] == 0.0) {
            if (h->open ? !(v < h->b) : !(v <= h->b)) return 0;
            continue;
        }
        double F = (h->b - v) / h->n[0];
        double x = (F - fb) / b->gen[0][0] - b->shift[0];
        if (h->n[0] > 0.0) {
            double bound = h->open ? ceil(x) - 1.0 : floor(x);
            if (bound < xh) xh = bound;
        } else {
            double bound = h->open ? floor(x) + 1.0 : ceil(x);
            if (bound > xl) xl = bound;
        }
    }
    if (r->cv) { /* the curved braking f interval of this column */
        double Fl, Fh;
        if (!vn__curved_fbounds(r, fd, fdd, &Fl, &Fh)) return 0;
        if (Fh < INFINITY) {
            double bound = floor((Fh - fb) / b->gen[0][0] - b->shift[0]);
            if (bound < xh) xh = bound;
        }
        if (Fl > -INFINITY) {
            double bound = ceil((Fl - fb) / b->gen[0][0] - b->shift[0]);
            if (bound > xl) xl = bound;
        }
    }
    if (!(xl <= xh)) return 0;
    int64_t L = (int64_t)xl, H = (int64_t)xh;
    if (vn__is_parity(b->kind) && !b->is_pattern) {
        int p = parity_of(N1);
        if (parity_of(L) != p) L++;
        if (parity_of(H) != p) H--;
        if (L > H) return 0;
    }
    *lo = L;
    *hi = H;
    return 1;
}

int vn__column_range(const vn_bank_tile *b, const vn__region *r, int64_t N1, int64_t N2, int64_t *lo, int64_t *hi) {
    double xl = (double)((int64_t)b->lo[0] + r->nt[0]);
    double xh = (double)((int64_t)b->hi[0] - 1 + r->nt[0]);
    return column_range_clamped(b, r, N1, N2, xl, xh, lo, hi);
}

int vn__region_contains(const vn_bank_tile *b, const vn__region *r, const int64_t N[3]) {
    if (b->kind == VN_BANK_A3STAR && !b->is_pattern &&
        (parity_of(N[0]) != parity_of(N[1]) || parity_of(N[1]) != parity_of(N[2])))
        return 0;
    if (b->kind == VN_BANK_A2STAR && !b->is_pattern && parity_of(N[0]) != parity_of(N[1])) return 0;
    for (int d = 1; d < 3; d++)
        if (!is_active(b, d) && N[d] != 0) return 0;
    int64_t lo, hi;
    if (!column_range_clamped(b, r, N[1], N[2], -VN_I64_SAFE, VN_I64_SAFE, &lo, &hi)) return 0;
    return N[0] >= lo && N[0] <= hi;
}

/* c box [lo, hi) of the region: conservative (corner extremes of the triangular map, +-1).
 * saturate (children banks, fix/bank-erange): a CHILDREN bank's region is the whole padded box (tile_faces = 0, so
 * that children of parents near a tile face are not cut), and for a fine child lattice on a wide box the box ends lie
 * more than 2^31 cells from the tile offset (box 1480 Hz / step 5e-7 Hz). The c box of a children bank is only a
 * clamp for children of this tile's parents (children.c), which lie within a few parent cells of the tile; it is
 * therefore saturated at the int32-safe range instead of failing with VN_ERANGE, provided the tile's own f extent
 * widened by its band (everything a child of this tile can be computed on) fits inside that range. Tiles whose c box
 * fits are unchanged bit for bit; the twin (twins_bank.py _cbox, Python ints) never had the limit. */
#define VN_CBOX_LIM 2147483000.0
static vn_status region_cbox(const vn_bank_tile *b, const vn__region *r, int32_t lo[VN_NDIM], int32_t hi[VN_NDIM],
                             const vn_tile_geom *saturate) {
    double N2l = 0, N2h = 0, N1l = 0, N1h = 0;
    if (is_active(b, 2)) {
        double a = (r->blo[2] - r->O[2]) / b->gen[2][2] - b->shift[2];
        double c = (r->bhi[2] - r->O[2]) / b->gen[2][2] - b->shift[2];
        N2l = floor(fmin(a, c)) - 1.0;
        N2h = ceil(fmax(a, c)) + 1.0;
    }
    if (is_active(b, 1)) {
        N1l = INFINITY;
        N1h = -INFINITY;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++) {
                double fd = i ? r->bhi[1] : r->blo[1];
                double n2 = j ? N2h : N2l;
                double v = (fd - r->O[1] - b->gen[1][2] * (n2 + b->shift[2])) / b->gen[1][1] - b->shift[1];
                N1l = fmin(N1l, v);
                N1h = fmax(N1h, v);
            }
        N1l = floor(N1l) - 1.0;
        N1h = ceil(N1h) + 1.0;
    }
    double N0l = INFINITY, N0h = -INFINITY;
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++)
            for (int k = 0; k < 2; k++) {
                double f = i ? r->bhi[0] : r->blo[0];
                double n1 = j ? N1h : N1l;
                double n2 = k ? N2h : N2l;
                double v = (f - r->O[0] - b->gen[0][1] * (n1 + b->shift[1]) - b->gen[0][2] * (n2 + b->shift[2])) /
                               b->gen[0][0] -
                           b->shift[0];
                N0l = fmin(N0l, v);
                N0h = fmax(N0h, v);
            }
    N0l = floor(N0l) - 1.0;
    N0h = ceil(N0h) + 1.0;
    double Nl[3] = {N0l, N1l, N2l}, Nh[3] = {N0h, N1h, N2h};
    if (saturate) {
        /* the tile's reach in lattice index space along f (fd, fdd: the tile spans the box's columns) */
        double w = saturate->band_hz > 0 ? saturate->band_hz : 0.0;
        double fl = saturate->f[0] - w, fh = saturate->f[1] + w;
        double a = (fl - r->O[0]) / b->gen[0][0] - b->shift[0] - (double)r->nt[0];
        double c = (fh - r->O[0]) / b->gen[0][0] - b->shift[0] - (double)r->nt[0];
        if (!(fabs(a) < 0.5 * VN_CBOX_LIM && fabs(c) < 0.5 * VN_CBOX_LIM)) {
            /* known limit (int32 c box of vn_bank_tile): fail with a reason instead of a bare VN_ERANGE */
            vn_x_set_error("children bank: tile f range [%.6g, %.6g] Hz plus band %.4g Hz spans more than +-%.4g Hz of "
                           "this stage's lattice (f step %.3g Hz) around the tile offset, beyond the int32 index range of "
                           "vn_bank_tile; use narrower f tiles (prep.tile.df_hz) or a coarser child lattice",
                           saturate->f[0], saturate->f[1], w, 0.5 * VN_CBOX_LIM * fabs(b->gen[0][0]), fabs(b->gen[0][0]));
            return VN_ERANGE;
        }
    }
    for (int d = 0; d < 3; d++) {
        double l = Nl[d] - (double)r->nt[d], h = Nh[d] - (double)r->nt[d] + 1.0;
        if (saturate) {
            if (l < -VN_CBOX_LIM) l = -VN_CBOX_LIM;
            if (h > VN_CBOX_LIM) h = VN_CBOX_LIM;
        }
        if (!(l >= -VN_CBOX_LIM && h <= VN_CBOX_LIM)) return VN_ERANGE;
        lo[d] = (int32_t)l;
        hi[d] = (int32_t)h;
    }
    lo[3] = 0;
    hi[3] = 1;
    return VN_OK;
}

/* Generator of a metric lattice (A3*, A2*) of a stage, as vn_bank_realise sets it (the same operations in
 * the same order): U^-1 sc, then the f-axis contraction (integer stride q f_bin or a given factor). gen is zeroed
 * first; lk is the lattice kind (bank kind, or bank.lattice of a children bank). */
vn_status vn__lattice_gen(const vn_stage_spec *st, vn_bank_kind lk, double gen[3][3]) {
    const vn_bank_spec *bs = &st->bank;
    double t_c = bs->t_centre;
    memset(gen, 0, 9 * sizeof(double));
    if (lk != VN_BANK_A3STAR && lk != VN_BANK_A2STAR) return VN_EINVAL;
    if (!(bs->mu > 0)) return VN_EINVAL;
    int n = lk == VN_BANK_A3STAR ? 3 : 2;
    double G[3][3], U[3][3], Ui[3][3];
    vn_status s = vn__stage_metric(st, bs->metric, t_c, G);
    if (s != VN_OK) return s;
    if ((s = vn__chol_upper(G, n, U)) != VN_OK) return s;
    vn__inv_upper(U, n, Ui);
    double R = sqrt(bs->mu);
    double sc[3];
    if (n == 3) {
        double a = 4.0 * R / sqrt(5.0);
        sc[0] = sc[1] = sc[2] = 0.5 * a;
    } else {
        double a = sqrt(3.0) * R;
        sc[0] = 0.5 * a;
        sc[1] = 0.5 * a * sqrt(3.0);
        sc[2] = 0.0;
    }
    if (n == 3 && bs->orient == 1 && lk == VN_BANK_A3STAR && bs->kind == VN_BANK_A3STAR) {
        /* orient 1: [111] along f, gen = U^-1 M (a/2); contraction along the whitened f axis = row 0 of M */
        double W[3][3];
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) W[i][j] = VN_A3_M111[i][j] * sc[0];
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) gen[i][j] = Ui[i][0] * W[0][j] + Ui[i][1] * W[1][j] + Ui[i][2] * W[2][j];
        double fbin = bs->f_bin_hz;
        double kap = 1.0, g00 = 0.0;
        if (fbin > 0 && (bs->f_stride_q0 > 0 || bs->contraction > 0)) {
            double step = 2.0 * gen[0][0];
            double q = bs->f_stride_q0 > 0 ? (double)bs->f_stride_q0 : floor(step / fbin);
            if (q < 1.0) q = 1.0;
            if (q * fbin > step * (1.0 + 1e-12)) return VN_EINVAL; /* an expansion would break the covering */
            g00 = 0.5 * (q * fbin);
            kap = g00 / gen[0][0];
        } else if (fbin > 0 && st->combine.kind == VN_COMB_INCOH_DIRECT && st->combine.variant == VN_VAR_BCC) {
            if (fbin > 2.0 * gen[0][0] * (1.0 + 1e-12)) return VN_EINVAL;
        } else if (bs->contraction > 0) {
            if (bs->contraction > 1.0) return VN_EINVAL;
            kap = bs->contraction;
            g00 = gen[0][0] * kap;
        } else if (bs->f_stride_q0 > 0) {
            return VN_EINVAL;
        }
        if (kap != 1.0) {
            /* gen <- U^-1 diag(kap, 1, 1) W: only row 0 changes, by (kap - 1) Ui00 W[0][j] (Ui column 0 is pure f) */
            gen[0][1] += (kap - 1.0) * Ui[0][0] * W[0][1];
            gen[0][2] += (kap - 1.0) * Ui[0][0] * W[0][2];
            gen[0][0] = g00;
        }
        return VN_OK;
    }
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) gen[i][j] = Ui[i][j] * sc[j];
    /* contraction of the f axis (column 0 is pure f): integer stride q f_bin (Lemma F3) or a given factor */
    double fbin = bs->f_bin_hz;
    const vn_combine_spec *cs = &st->combine;
    int need_fbin = ((cs->kind == VN_COMB_COH_DIRECT && cs->variant != VN_VAR_SPAN_DFT && cs->G <= 1) ||
                     (cs->kind == VN_COMB_INCOH_DIRECT && cs->variant == VN_VAR_BCC));
    if (fbin > 0 && (bs->f_stride_q0 > 0 || bs->contraction > 0)) {
        double step = 2.0 * gen[0][0];
        double q = bs->f_stride_q0 > 0 ? (double)bs->f_stride_q0 : floor(step / fbin);
        if (q < 1.0) q = 1.0;
        if (q * fbin > step * (1.0 + 1e-12)) return VN_EINVAL; /* an expansion would break the covering */
        gen[0][0] = 0.5 * (q * fbin);
    } else if (fbin > 0 && need_fbin) {
        double step = 2.0 * gen[0][0];
        if (fbin > step * (1.0 + 1e-12)) return VN_EINVAL; /* unrealisable on FFT bins (q >= 1 breaks covering) */
    } else if (bs->contraction > 0) {
        if (bs->contraction > 1.0) return VN_EINVAL;
        gen[0][0] = gen[0][0] * bs->contraction;
    } else if (bs->f_stride_q0 > 0) {
        return VN_EINVAL; /* integer stride needs the bin width (vn_bank_spec.f_bin_hz) */
    }
    return VN_OK;
}

/* ---------------------------------------------------------------------------------------------- realise */
/* ABI 3 (R1): the geometry (f_bin_hz, step, t_centre, nest_cell) comes from st->bank, filled by the plan decoder */
/* kind and generator of a stage's bank (no shift, no region): the part of vn_bank_realise that does not depend on the
 * tile. Also used for the covering f pad of a per-tile box (vn__stage_fpad). */
static vn_status bank_gen(const vn_stage_spec *st, vn_bank_tile *out) {
    const vn_bank_spec *bs = &st->bank;
    vn_bank_kind lk = bs->kind == VN_BANK_CHILDREN ? bs->lattice : bs->kind;
    if (lk < VN_BANK_FFTGRID || lk > VN_BANK_RECT_FMEAN) return VN_EINVAL;
    double t_c = bs->t_centre;
    memset(out, 0, sizeof *out);
    out->kind = lk;
    if (lk == VN_BANK_A3STAR || lk == VN_BANK_A2STAR) {
        vn_status s = vn__lattice_gen(st, lk, out->gen);
        if (s != VN_OK) return s;
        out->orient = (lk == VN_BANK_A3STAR && bs->kind == VN_BANK_A3STAR) ? bs->orient : 0;
        if (bs->kind == VN_BANK_CHILDREN && bs->enclosure == VN_ENCL_PATTERN) {
            /* Pattern children live on the refined Z^3 grid gen / M (no A3* parity
               filter in vn__region_contains) and cover sources within mu * pattern_tmax in the stage metric. */
            if (!(bs->mu > 0.0) || !(bs->pattern_tmax > 0.0) || bs->pattern_M < 1) return VN_EINVAL;
            double G[3][3], U[3][3], Ui[3][3];
            int n = lk == VN_BANK_A3STAR ? 3 : 2;
            if ((s = vn__stage_metric(st, bs->metric, t_c, G)) != VN_OK) return s;
            if ((s = vn__chol_upper(G, n, U)) != VN_OK) return s;
            vn__inv_upper(U, n, Ui);
            double mu_eff = bs->mu * bs->pattern_tmax;
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++)
                    out->pat_cover_Q[i][j] = mu_eff * (Ui[i][0] * Ui[j][0] + Ui[i][1] * Ui[j][1] + Ui[i][2] * Ui[j][2]);
            out->is_pattern = 1;
            if (bs->pattern_M > 1) {
                double iM = 1.0 / (double)bs->pattern_M;
                for (int i = 0; i < 3; i++)
                    for (int j = 0; j < 3; j++) out->gen[i][j] = out->gen[i][j] * iM;
            }
        }
    } else {
        const double *stp = bs->step;
        double st0 = stp[0] > 0 ? stp[0] : bs->f_bin_hz;
        if (!(st0 > 0) || stp[1] < 0 || stp[2] < 0) return VN_EINVAL;
        if (stp[2] > 0 && !(stp[1] > 0)) return VN_EINVAL;
        const vn_combine_spec *cs = &st->combine;
        if (bs->f_bin_hz > 0 && cs->kind == VN_COMB_COH_DIRECT && cs->variant != VN_VAR_SPAN_DFT && cs->G <= 1 &&
            bs->f_bin_hz > st0 * (1.0 + 1e-12))
            return VN_EINVAL;
        out->gen[0][0] = st0;
        out->gen[1][1] = stp[1];
        out->gen[2][2] = stp[2];
        if (lk == VN_BANK_RECT_FMEAN) {
            /* rectangular in f_mean = f + fd <t> + fdd <t^2> / 2 over the stage span (N2 Lemma L-MEAN) */
            double m1 = t_c, m2 = st->L * st->L / 12.0 + t_c * t_c;
            out->gen[0][1] = -m1 * stp[1];
            out->gen[0][2] = -0.5 * m2 * stp[2];
        }
    }
    out->ndim = vn__bank_ndim(out);
    return VN_OK;
}

/* R2 covering support of a stage's bank in +f (vn__pad(bank, e_f)); 0 for unrealisable banks */
double vn__stage_fpad(const vn_stage_spec *st) {
    vn_bank_tile b;
    if (!st || bank_gen(st, &b) != VN_OK) return 0.0;
    b.anchored = st->bank.anchored && !vn__is_parity(b.kind);
    double e[3] = {1.0, 0.0, 0.0};
    return vn__pad(&b, e);
}

vn_status vn_bank_realise(const vn_stage_spec *st, const vn_box *box, const vn_tile_geom *tile,
                          const vn_rng_stream *rng, vn_bank_tile *out) {
    if (!st || !box || !tile || !out) return VN_EINVAL;
    const vn_bank_spec *bs = &st->bank;
    vn_bank_kind lk = bs->kind == VN_BANK_CHILDREN ? bs->lattice : bs->kind;
    if (lk < VN_BANK_FFTGRID || lk > VN_BANK_RECT_FMEAN) return VN_EINVAL;
    if (bs->shift != VN_SHIFT_NONE && !rng) return VN_EINVAL;
    double t_c = bs->t_centre;
    vn_status sg = bank_gen(st, out);
    if (sg != VN_OK) return sg;
    out->ndim = vn__bank_ndim(out);
    /* random shift: uniform on the cube [0, period)^ndim, a union of fundamental cells (Q14 3a) */
    int per = (vn__is_parity(lk) && !out->is_pattern) ? 2 : 1;
    if (bs->anchored && !vn__is_parity(lk)) {
        /* I4: nodes on the provider's grid: f on the bins f_c + m f_step (the tiler puts every f_c on one global bin
         * grid), fd / fdd on the column centres box_lo + (j + 1/2) step (provider columns of equal tile slices). The
         * shift is the fractional offset that puts the box-centred lattice on that grid; a random whole-column shift
         * leaves the node set unchanged and is not applied. f_mean grids (rect_fmean) anchor f_mean = f + m1 fd +
         * m2 fdd / 2 of the anchor point. */
        double blo[3], bhi[3], O[3];
        vn_status s0 = vn__box_bounds(box, blo, bhi);
        if (s0 != VN_OK) return s0;
        for (int d = 0; d < 3; d++) O[d] = 0.5 * (blo[d] + bhi[d]);
        out->anchored = 1;
        for (int d = 1; d < 3; d++)
            if (is_active(out, d)) {
                double a = blo[d] + 0.5 * out->gen[d][d];
                double u = (a - O[d]) / out->gen[d][d];
                out->shift[d] = u - floor(u);
            }
        double fa = tile->f_c, fo = O[0];
        if (lk == VN_BANK_RECT_FMEAN) {
            double m1 = t_c, m2 = st->L * st->L / 12.0 + t_c * t_c;
            double a1 = blo[1] + 0.5 * out->gen[1][1], a2 = blo[2] + 0.5 * out->gen[2][2];
            fa = tile->f_c + (is_active(out, 1) ? m1 * a1 : 0.0) + (is_active(out, 2) ? 0.5 * m2 * a2 : 0.0);
            fo = O[0] + m1 * O[1] + 0.5 * m2 * O[2];
        }
        double u0 = (fa - fo) / out->gen[0][0];
        out->shift[0] = u0 - floor(u0);
    } else if (bs->shift != VN_SHIFT_NONE) {
        /* Random strip offset (shift "strip"): the fd shift of an INCOH_TREE bank is uniform on [0, M_tree - 1)
         * instead of [0, 1). The node set is the same (a whole number of fd steps only relabels c1); the tree's
         * strip residue c1 mod (M_tree - 1) (incoh_tree.c strip partition) is then uniform on 0..M_tree-2 and
         * independent of the sub-cell offset, so the certificate may average over Brady residues. Same u draw as
         * uniform_cell. */
        double per1 = (double)per;
        if (bs->shift == VN_SHIFT_STRIP && st->combine.kind == VN_COMB_INCOH_TREE && !vn__is_parity(lk)) {
            int32_t G_inc = st->combine.tree_G_inc > 0 ? st->combine.tree_G_inc : 1;
            int32_t L_tree = st->combine.tree_L;
            if (L_tree <= 0) {
                int32_t leaves = (st->N + G_inc - 1) / G_inc;
                L_tree = 0;
                while ((1 << L_tree) < leaves && L_tree < 15) L_tree++;
            }
            if (L_tree < 0 || L_tree > 15) return VN_EINVAL;
            if (L_tree >= 1) per1 = (double)((1 << L_tree) - 1);
        }
        for (int d = 0; d < 3; d++) {
            if (!is_active(out, d)) continue;
            double u = vn_rng_u01(rng, (uint64_t)d);
            if (bs->shift == VN_SHIFT_NESTED && bs->nest_cell[d] > 0 && !vn__is_parity(lk))
                out->shift[d] = (bs->nest_cell[d] / out->gen[d][d]) * u;
            else
                out->shift[d] = (d == 1 ? per1 : (double)per) * u;
        }
    }
    out->shift_id = 0;
    vn__region r;
    vn_status s = vn__region_make(out, box, tile, bs->kind != VN_BANK_CHILDREN, &r);
    if (s != VN_OK) return s;
    for (int d = 0; d < 3; d++)
        out->origin[d] = (r.O[d] - r.tc[d]) + (out->gen[d][0] * (double)r.nt[0] + out->gen[d][1] * (double)r.nt[1] +
                                               out->gen[d][2] * (double)r.nt[2]);
    return region_cbox(out, &r, out->lo, out->hi, bs->kind == VN_BANK_CHILDREN ? tile : NULL);
}

static vn_status check_bank(const vn_bank_tile *b) {
    if (!b) return VN_EINVAL;
    if (b->kind < VN_BANK_FFTGRID || b->kind > VN_BANK_RECT_FMEAN) return VN_EINVAL;
    if (!(b->gen[0][0] > 0)) return VN_EINVAL;
    for (int d = 0; d < VN_NDIM; d++)
        if (b->hi[d] < b->lo[d]) return VN_EINVAL;
    return VN_OK;
}

/* ---------------------------------------------------------------------------------------------- counts, columns */
vn_status vn_bank_count(const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile, int64_t *n) {
    if (n) *n = -1;
    if (!n || !box || !tile || check_bank(bank) != VN_OK) return VN_EINVAL;
    vn__region r;
    vn_status s = vn__region_make(bank, box, tile, 1, &r);
    if (s != VN_OK) return s;
    int step = vn__is_parity(bank->kind) ? 2 : 1;
    int64_t tot = 0;
    for (int64_t c2 = bank->lo[2]; c2 < bank->hi[2]; c2++)
        for (int64_t c1 = bank->lo[1]; c1 < bank->hi[1]; c1++) {
            int64_t N1 = c1 + r.nt[1], N2 = c2 + r.nt[2], lo, hi;
            if (bank->kind == VN_BANK_A3STAR && parity_of(N1) != parity_of(N2)) continue;
            if (vn__column_range(bank, &r, N1, N2, &lo, &hi)) tot += (hi - lo) / step + 1;
        }
    *n = tot;
    return VN_OK;
}

vn_status vn_bank_column(const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile, const int32_t c_rest[3],
                         int32_t *c0_lo, int32_t *c0_hi, int32_t *c0_step) {
    if (!c_rest || !c0_lo || !c0_hi || !c0_step || !box || !tile || check_bank(bank) != VN_OK) return VN_EINVAL;
    vn__region r;
    vn_status s = vn__region_make(bank, box, tile, 1, &r);
    if (s != VN_OK) return s;
    *c0_step = vn__is_parity(bank->kind) ? 2 : 1;
    *c0_lo = 1;
    *c0_hi = 0;
    int64_t N1 = (int64_t)c_rest[0] + r.nt[1], N2 = (int64_t)c_rest[1] + r.nt[2], lo, hi;
    if (c_rest[2] != 0) return VN_OK;
    if (c_rest[0] < bank->lo[1] || c_rest[0] >= bank->hi[1] || c_rest[1] < bank->lo[2] || c_rest[1] >= bank->hi[2])
        return VN_OK;
    if (bank->kind == VN_BANK_A3STAR && parity_of(N1) != parity_of(N2)) return VN_OK;
    if (vn__column_range(bank, &r, N1, N2, &lo, &hi)) {
        *c0_lo = (int32_t)(lo - r.nt[0]);
        *c0_hi = (int32_t)(hi - r.nt[0]);
    }
    return VN_OK;
}

int vn_bank_contains(const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile, const int32_t c[VN_NDIM],
                     int tile_faces) {
    if (!c || !box || !tile || check_bank(bank) != VN_OK || c[3] != 0) return 0;
    vn__region r;
    if (vn__region_make(bank, box, tile, tile_faces, &r) != VN_OK) return 0;
    int64_t N[3] = {(int64_t)c[0] + r.nt[0], (int64_t)c[1] + r.nt[1], (int64_t)c[2] + r.nt[2]};
    return vn__region_contains(bank, &r, N);
}

vn_status vn_bank_cover_Q(const vn_bank_tile *bank, double Q[3][3]) {
    if (!Q || check_bank(bank) != VN_OK) return VN_EINVAL;
    vn__cover_Q(bank, Q);
    return VN_OK;
}
