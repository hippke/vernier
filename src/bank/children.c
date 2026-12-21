/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Children of parents in the next stage's lattice.
 *  - minkowski_ellipsoid: lattice points of the child bank inside the outer ellipsoid of (parent covering ellipsoid
 *    mu_p G_p^-1) (+) (child covering ellipsoid Q_c), centred on each parent. The outer-ellipsoid parameter t minimises the
 *    determinant on N4's grid t in geomspace(1e-5, 1e5, 481). Lineage: a source theta has its parent rule template p
 *    with theta - p in E_p and its child rule template q with theta - q in E_c, so q - p lies in E_p (+) E_c, inside
 *    the outer ellipsoid, for every shift value.
 *  - rect_window: c_d - round(y_d) in [win_lo[d], win_hi[d]] (default [-win[d], win[d]]) around the parent's
 *    continuous child coordinates y (R8, I10 grids; I7b).
 *  - path_tube: needs the parent's max-plus path (not in the current signature): VN_ENOTIMPL.
 * Children are deduplicated across the parents of one call (first parent wins) and emitted sorted by c. */
#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "bank_internal.h"
#include "../gpu/gpu_internal.h"

#if !defined(VN_SCALAR) && defined(__AVX2__)
#include <immintrin.h>
#define VN_CH_AVX2 1
#else
#define VN_CH_AVX2 0
#endif

typedef struct {
    const vn_bank_tile *b;
    vn_enclosure_kind encl;
    int nd;                 /* leading active dims of the child lattice */
    double gi[3][3];        /* gen^-1 (active block) */
    double Mi[3][3];        /* inverse of the enclosure in c space */
    double invA;            /* 1.0 / Mi[0][0] */
    double d11, inv_d11;    /* Schur complement A*Mi[1][1] - Mi[0][1]^2 for exact c1 slice bounds */
    double inv_g[3];        /* 1.0 / b->gen[d][d] for active dims */
    double h[3];            /* half widths in c space */
    int32_t wlo[3], whi[3]; /* rect_window offsets (I7b) */
    int clip_region;        /* 1: clip with region membership (box given) */
    vn__region r;
    double hs_a[VN_BANK_MAX_HS][3]; /* precomputed gen^T * hs.n for fast interior-box test */
    double hs_rhs[VN_BANK_MAX_HS];  /* hs.b - hs.n . (O + gen * (nt + shift)) */
} child_ctx;

static double det3(const double M[3][3], int n) {
    if (n == 1) return M[0][0];
    if (n == 2) return M[0][0] * M[1][1] - M[0][1] * M[1][0];
    return M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0]) +
           M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]);
}

static int inv_sym(const double M[3][3], int n, double Mi[3][3]) {
    memset(Mi, 0, 9 * sizeof(double));
    double d = det3(M, n);
    if (!(d > 0)) return 0;
    if (n == 1) {
        Mi[0][0] = 1.0 / M[0][0];
    } else if (n == 2) {
        Mi[0][0] = M[1][1] / d;
        Mi[1][1] = M[0][0] / d;
        Mi[0][1] = Mi[1][0] = -M[0][1] / d;
    } else {
        Mi[0][0] = (M[1][1] * M[2][2] - M[1][2] * M[2][1]) / d;
        Mi[0][1] = (M[0][2] * M[2][1] - M[0][1] * M[2][2]) / d;
        Mi[0][2] = (M[0][1] * M[1][2] - M[0][2] * M[1][1]) / d;
        Mi[1][1] = (M[0][0] * M[2][2] - M[0][2] * M[2][0]) / d;
        Mi[1][2] = (M[0][2] * M[1][0] - M[0][0] * M[1][2]) / d;
        Mi[2][2] = (M[0][0] * M[1][1] - M[0][1] * M[1][0]) / d;
        Mi[1][0] = Mi[0][1];
        Mi[2][0] = Mi[0][2];
        Mi[2][1] = Mi[1][2];
    }
    return 1;
}

static int leading_active(const vn_bank_tile *b) {
    int n = 0;
    while (n < 3 && b->gen[n][n] != 0.0) n++;
    return n;
}

/* parent covering ellipsoid mu G^-1 (uncontracted: contains the contracted one) */
static vn_status parent_Q(const vn_stage_spec *ps, double QA[3][3], int *n_out) {
    const vn_bank_spec *bs = &ps->bank;
    vn_bank_kind lk = bs->kind == VN_BANK_CHILDREN ? bs->lattice : bs->kind;
    if (lk != VN_BANK_A3STAR && lk != VN_BANK_A2STAR) return VN_EINVAL; /* rect parents: use rect_window */
    if (!(bs->mu > 0)) return VN_EINVAL;
    int n = lk == VN_BANK_A3STAR ? 3 : 2;
    double G[3][3], U[3][3], Ui[3][3];
    vn_status s = vn__stage_metric(ps, bs->metric, 0.0, G);
    if (s != VN_OK) return s;
    if ((s = vn__chol_upper(G, n, U)) != VN_OK) return s;
    vn__inv_upper(U, n, Ui);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            QA[i][j] = bs->mu * (Ui[i][0] * Ui[j][0] + Ui[i][1] * Ui[j][1] + Ui[i][2] * Ui[j][2]);
    *n_out = n;
    return VN_OK;
}

/* enclosure in the child's c space (leading nd dims) */
static vn_status enclosure_c(const vn_stage_spec *ps, const vn_bank_tile *b, int nd, const double gi[3][3],
                             double Ec[3][3]) {
    double QA[3][3];
    int np = 0;
    vn_status s = parent_Q(ps, QA, &np);
    if (s != VN_OK) return s;
    if (np < nd) return VN_EINVAL; /* parent does not resolve a child dimension (A2* parent, 3-D child) */
    double Ac[3][3], T[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) T[i][j] = gi[i][0] * QA[0][j] + gi[i][1] * QA[1][j] + gi[i][2] * QA[2][j];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) Ac[i][j] = T[i][0] * gi[j][0] + T[i][1] * gi[j][1] + T[i][2] * gi[j][2];
    double ci[3];
    double Q[3][3];
    (void)Q;
    /* C^-1 of the child lattice (diagonal, bank_internal.h) */
    if (b->kind == VN_BANK_A3STAR) {
        ci[0] = ci[1] = ci[2] = 1.25;
    } else if (b->kind == VN_BANK_A2STAR) {
        ci[0] = 4.0 / 3.0;
        ci[1] = 4.0 / 9.0;
        ci[2] = 0.0;
    } else {
        for (int d = 0; d < 3; d++) ci[d] = d < nd ? (double)nd / 4.0 : 0.0;
    }
    double best = INFINITY, tb = 1.0;
    for (int k = 0; k <= 480; k++) {
        double t = pow(10.0, -5.0 + 10.0 * (double)k / 480.0);
        double M[3][3];
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) M[i][j] = (1.0 + 1.0 / t) * Ac[i][j] + (i == j ? (1.0 + t) * ci[i] : 0.0);
        double d = det3(M, nd);
        if (d < best) {
            best = d;
            tb = t;
        }
    }
    memset(Ec, 0, 9 * sizeof(double));
    for (int i = 0; i < nd; i++)
        for (int j = 0; j < nd; j++) Ec[i][j] = (1.0 + 1.0 / tb) * Ac[i][j] + (i == j ? (1.0 + tb) * ci[i] : 0.0);
    return VN_OK;
}

static void gen_inverse(const vn_bank_tile *b, int nd, double gi[3][3]) {
    double U[3][3];
    memset(U, 0, sizeof U);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) U[i][j] = b->gen[i][j];
    memset(gi, 0, 9 * sizeof(double));
    if (nd == 1) {
        gi[0][0] = 1.0 / U[0][0];
        return;
    }
    vn__inv_upper(U, nd, gi);
}

static inline void parent_coords(const child_ctx *x, const double lam[3], double y[3]) {
    const vn_bank_tile *b = x->b;
    double r0 = lam[0] - b->origin[0], r1 = lam[1] - b->origin[1], r2 = lam[2] - b->origin[2];
    y[0] = y[1] = y[2] = 0.0;
    if (x->nd >= 3) y[2] = r2 * x->inv_g[2] - b->shift[2];
    if (x->nd >= 2) y[1] = (r1 - b->gen[1][2] * (y[2] + b->shift[2])) * x->inv_g[1] - b->shift[1];
    y[0] = (r0 - b->gen[0][1] * (y[1] + b->shift[1]) - b->gen[0][2] * (y[2] + b->shift[2])) * x->inv_g[0] - b->shift[0];
}

typedef struct {
    int32_t c0, c1, c2;
    uint32_t par_off; /* parent - i0 (monotone in emission order -> stable radix sort preserves first-parent-wins) */
} child_rec;

static inline int par(int64_t v) { return (int)(v & 1); }

/* Bit-exact inline twin of vn__column_range checking ONLY half-spaces in active_hs (skips strictly interior faces). */
static inline int children_column_range_active(const vn_bank_tile *b, const vn__region *r, uint32_t active_hs,
                                               int64_t N1, int64_t N2, int64_t *lo, int64_t *hi) {
    double xl = (double)((int64_t)b->lo[0] + r->nt[0]);
    double xh = (double)((int64_t)b->hi[0] - 1 + r->nt[0]);
    double x1 = (double)N1 + b->shift[1];
    double x2 = (double)N2 + b->shift[2];
    double fd = r->O[1] + b->gen[1][1] * x1 + b->gen[1][2] * x2;
    double fdd = r->O[2] + b->gen[2][2] * x2;
    double fb = r->O[0] + b->gen[0][1] * x1 + b->gen[0][2] * x2;
    uint32_t m = active_hs;
    while (m) {
        int i = __builtin_ctz(m);
        m &= m - 1u;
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
    if (!(xl <= xh)) return 0;
    int64_t L = (int64_t)xl, H = (int64_t)xh;
    if (vn__is_parity(b->kind)) {
        int p = par(N1);
        if (par(L) != p) L++;
        if (par(H) != p) H--;
        if (L > H) return 0;
    }
    *lo = L;
    *hi = H;
    return 1;
}

/* enumerate the children of one parent; returns the unclipped count, adds clipped ones to *nk and stores them if
 * out_rec != NULL and *nk + col_n <= rec_cap (sets *cap_exceeded = 1 otherwise without overflowing).
 * Intersects each (c1, c2) column with the bank box and region ONCE per column (instead of per c0). */
static int64_t enum_parent(const child_ctx *x, const double y[3], child_rec *out_rec, int64_t rec_cap,
                           int *cap_exceeded, uint32_t par_off, int64_t *nk, int32_t min_c[3], int32_t max_c[3]) {
    const vn_bank_tile *b = x->b;
    const int A3 = (b->kind == VN_BANK_A3STAR), A2 = (b->kind == VN_BANK_A2STAR);
    const int st_shift = (A3 || A2) ? 1 : 0;
    const int st = 1 << st_shift;
    const int c1_step = A3 ? 2 : 1;
    const int is_rect = (x->encl == VN_ENCL_RECT_WINDOW);
    int64_t n_all = 0;
    int64_t lo2 = 0, hi2 = 0, lo1 = 0, hi1 = 0;
    if (is_rect) {
        int64_t r1 = x->nd >= 2 ? (int64_t)floor(y[1] + 0.5) : 0, r2 = x->nd >= 3 ? (int64_t)floor(y[2] + 0.5) : 0;
        lo1 = r1 + (x->nd >= 2 ? x->wlo[1] : 0);
        hi1 = r1 + (x->nd >= 2 ? x->whi[1] : 0);
        lo2 = r2 + (x->nd >= 3 ? x->wlo[2] : 0);
        hi2 = r2 + (x->nd >= 3 ? x->whi[2] : 0);
    } else {
        if (x->nd >= 3) {
            lo2 = (int64_t)ceil(y[2] - x->h[2]);
            hi2 = (int64_t)floor(y[2] + x->h[2]);
        }
        if (x->nd >= 2) {
            lo1 = (int64_t)ceil(y[1] - x->h[1]);
            hi1 = (int64_t)floor(y[1] + x->h[1]);
        }
    }
    int64_t r0_rect = is_rect ? (int64_t)floor(y[0] + 0.5) : 0;
    int64_t blo0 = is_rect ? (r0_rect + x->wlo[0]) : (int64_t)ceil(y[0] - x->h[0]);
    int64_t bhi0 = is_rect ? (r0_rect + x->whi[0]) : (int64_t)floor(y[0] + x->h[0]);
    int box_interior = (blo0 >= b->lo[0] && bhi0 < b->hi[0] && lo1 >= b->lo[1] && hi1 < b->hi[1] &&
                        lo2 >= b->lo[2] && hi2 < b->hi[2]);
    int reg_interior = !x->clip_region;
    uint32_t active_hs = 0u;
    int use_active_hs = 0;
    if (!reg_interior) {
        int64_t cl_lo0 = blo0 < b->lo[0] ? (int64_t)b->lo[0] : blo0;
        int64_t cl_hi0 = bhi0 >= b->hi[0] ? (int64_t)b->hi[0] - 1 : bhi0;
        int64_t cl_lo1 = lo1 < b->lo[1] ? (int64_t)b->lo[1] : lo1;
        int64_t cl_hi1 = hi1 >= b->hi[1] ? (int64_t)b->hi[1] - 1 : hi1;
        int64_t cl_lo2 = lo2 < b->lo[2] ? (int64_t)b->lo[2] : lo2;
        int64_t cl_hi2 = hi2 >= b->hi[2] ? (int64_t)b->hi[2] - 1 : hi2;
        if (cl_lo0 <= cl_hi0 && cl_lo1 <= cl_hi1 && cl_lo2 <= cl_hi2) {
            double c_lo[3] = {(double)cl_lo0, (double)cl_lo1, (double)cl_lo2};
            double c_hi[3] = {(double)cl_hi0, (double)cl_hi1, (double)cl_hi2};
            use_active_hs = (x->r.nhs <= 32);
            for (int hi_i = 0; hi_i < x->r.nhs; hi_i++) {
                const double *a = x->hs_a[hi_i];
                double mx = a[0] * (a[0] >= 0.0 ? c_hi[0] : c_lo[0]) +
                            a[1] * (a[1] >= 0.0 ? c_hi[1] : c_lo[1]) +
                            a[2] * (a[2] >= 0.0 ? c_hi[2] : c_lo[2]);
                double rhs = x->hs_rhs[hi_i];
                double slack = 1e-9 * (fabs(rhs) + fabs(mx) + 1.0);
                if (!(mx < rhs - slack)) {
                    if (use_active_hs) active_hs |= (1u << hi_i);
                    else { active_hs = ~0u; break; }
                }
            }
            if (active_hs == 0u) reg_interior = 1;
        }
    }
    int interior = box_interior && reg_interior;
    const double A = x->Mi[0][0], invA = x->invA;
    const double M01 = x->Mi[0][1], M02 = x->Mi[0][2];
    const double M11 = x->Mi[1][1], M12 = x->Mi[1][2], M22 = x->Mi[2][2];
    const int use_c1_slice = (!is_rect && x->nd >= 2 && x->d11 > 0.0);

    for (int64_t c2 = lo2; c2 <= hi2; c2++) {
        int c2_in = interior || (c2 >= b->lo[2] && c2 < b->hi[2]);
        double x2 = (double)c2 - y[2];
        double B2 = M02 * x2;
        double C2 = M22 * x2 * x2 - 1.0;
        double M12_2x2 = 2.0 * M12 * x2;
        int64_t c1_a = lo1, c1_b = hi1;
        if (use_c1_slice) {
            double P1 = M01 * B2 - A * M12 * x2;
            double Q1 = B2 * B2 - A * C2;
            double delta1 = P1 * P1 + x->d11 * Q1;
            if (delta1 < -1e-9) continue;
            double s1 = (delta1 > 0.0) ? sqrt(delta1) : 0.0;
            int64_t sl_lo = (int64_t)floor(y[1] + (P1 - s1) * x->inv_d11) - 1;
            int64_t sl_hi = (int64_t)ceil(y[1] + (P1 + s1) * x->inv_d11) + 1;
            if (sl_lo > c1_a) c1_a = sl_lo;
            if (sl_hi < c1_b) c1_b = sl_hi;
        }
        if (A3 && par(c1_a) != par(c2)) c1_a++;
        int64_t c1 = c1_a;
#if VN_CH_AVX2
        if (!is_rect && out_rec != NULL && c1 + c1_step <= c1_b) {
            const __m256d vA = _mm256_set1_pd(A), vinvA = _mm256_set1_pd(invA);
            const __m256d vM01 = _mm256_set1_pd(M01), vM11 = _mm256_set1_pd(M11);
            const __m256d vB2 = _mm256_set1_pd(B2), vC2 = _mm256_set1_pd(C2);
            const __m256d vM12_2x2 = _mm256_set1_pd(M12_2x2);
            const __m256d vy0 = _mm256_set1_pd(y[0]), vy1 = _mm256_set1_pd(y[1]);
            const __m256d vzero = _mm256_setzero_pd();
            const __m256d voff = _mm256_setr_pd(0.0, (double)c1_step, (double)(2 * c1_step), (double)(3 * c1_step));
            const int32_t ic2 = (int32_t)c2;
            int32_t lmin0 = min_c[0], lmax0 = max_c[0], lmin1 = min_c[1], lmax1 = max_c[1];
            int emitted_c2 = 0;
            for (; c1 <= c1_b; c1 += 4 * c1_step) {
                int lane_lim = 4;
                if (c1 + 3 * c1_step > c1_b) lane_lim = (int)((c1_b - c1) / c1_step) + 1;
                /* Use separate mul/add/sub (no FMA) to stay IEEE-754 bit-exact with scalar & GPU. */
                __m256d vc1 = _mm256_add_pd(_mm256_set1_pd((double)c1), voff);
                __m256d vx1 = _mm256_sub_pd(vc1, vy1);
                __m256d vB = _mm256_add_pd(_mm256_mul_pd(vM01, vx1), vB2);
                __m256d vCm1 = _mm256_add_pd(_mm256_mul_pd(_mm256_add_pd(_mm256_mul_pd(vM11, vx1), vM12_2x2), vx1), vC2);
                __m256d vdisc = _mm256_sub_pd(_mm256_mul_pd(vB, vB), _mm256_mul_pd(vA, vCm1));
                int dmask = _mm256_movemask_pd(_mm256_cmp_pd(vdisc, vzero, _CMP_GE_OQ)) & ((1 << lane_lim) - 1);
                if (!dmask) continue;
                __m256d vrt = _mm256_sqrt_pd(_mm256_max_pd(vdisc, vzero));
                __m256d vnegB = _mm256_sub_pd(vzero, vB);
                __m256d vl0d = _mm256_ceil_pd(_mm256_add_pd(vy0, _mm256_mul_pd(_mm256_sub_pd(vnegB, vrt), vinvA)));
                __m256d vh0d = _mm256_floor_pd(_mm256_add_pd(vy0, _mm256_mul_pd(_mm256_add_pd(vnegB, vrt), vinvA)));
                double l0_a[4], h0_a[4];
                _mm256_storeu_pd(l0_a, vl0d);
                _mm256_storeu_pd(h0_a, vh0d);
                while (dmask) {
                    int lane = __builtin_ctz(dmask);
                    dmask &= dmask - 1;
                    int64_t cc1 = c1 + (int64_t)lane * c1_step;
                    int64_t l0 = (int64_t)l0_a[lane], h0 = (int64_t)h0_a[lane];
                    if (st_shift) {
                        int p = par(cc1);
                        if (par(l0) != p) l0++;
                        if (par(h0) != p) h0--;
                    }
                    if (l0 > h0) continue;
                    int64_t col_n = ((h0 - l0) >> st_shift) + 1;
                    n_all += col_n;
                    int64_t cl0 = l0, ch0 = h0;
                    if (!interior) {
                        if (!c2_in || cc1 < b->lo[1] || cc1 >= b->hi[1]) continue;
                        if (!box_interior) {
                            if (cl0 < b->lo[0]) cl0 = (int64_t)b->lo[0];
                            if (ch0 >= b->hi[0]) ch0 = (int64_t)b->hi[0] - 1;
                            if (st_shift) {
                                int p = par(cc1);
                                if (par(cl0) != p) cl0++;
                                if (par(ch0) != p) ch0--;
                            }
                            if (cl0 > ch0) continue;
                        }
                        if (!reg_interior) {
                            int64_t rlo, rhi;
                            int rok = use_active_hs
                                ? children_column_range_active(b, &x->r, active_hs, cc1 + x->r.nt[1], c2 + x->r.nt[2], &rlo, &rhi)
                                : vn__column_range(b, &x->r, cc1 + x->r.nt[1], c2 + x->r.nt[2], &rlo, &rhi);
                            if (!rok) continue;
                            int64_t tlo = rlo - x->r.nt[0], thi = rhi - x->r.nt[0];
                            if (tlo > cl0) cl0 = tlo;
                            if (thi < ch0) ch0 = thi;
                            if (st_shift) {
                                int p = par(cc1);
                                if (par(cl0) != p) cl0++;
                                if (par(ch0) != p) ch0--;
                            }
                            if (cl0 > ch0) continue;
                        }
                        col_n = ((ch0 - cl0) >> st_shift) + 1;
                    }
                    int64_t pos = *nk;
                    if (__builtin_expect(pos + col_n > rec_cap, 0)) {
                        if (cap_exceeded) *cap_exceeded = 1;
                        *nk = pos + col_n;
                        continue;
                    }
                    int32_t ic1 = (int32_t)cc1, il0 = (int32_t)cl0, ih0 = (int32_t)ch0;
                    if (il0 < lmin0) lmin0 = il0;
                    if (ih0 > lmax0) lmax0 = ih0;
                    if (ic1 < lmin1) lmin1 = ic1;
                    if (ic1 > lmax1) lmax1 = ic1;
                    emitted_c2 = 1;
                    __m128i vrec = _mm_setr_epi32(il0, ic1, ic2, (int32_t)par_off);
                    __m128i vstep = _mm_setr_epi32(st, 0, 0, 0);
                    for (int64_t c0 = cl0; c0 <= ch0; c0 += st) {
                        _mm_storeu_si128((__m128i *)&out_rec[pos], vrec);
                        vrec = _mm_add_epi32(vrec, vstep);
                        pos++;
                    }
                    *nk = pos;
                }
            }
            if (emitted_c2) {
                min_c[0] = lmin0; max_c[0] = lmax0;
                min_c[1] = lmin1; max_c[1] = lmax1;
                if (ic2 < min_c[2]) min_c[2] = ic2;
                if (ic2 > max_c[2]) max_c[2] = ic2;
            }
        }
#endif
        for (; c1 <= c1_b; c1 += c1_step) {
            int64_t l0, h0;
            if (is_rect) {
                l0 = r0_rect + x->wlo[0];
                h0 = r0_rect + x->whi[0];
            } else {
                double x1 = (double)c1 - y[1];
                double B = M01 * x1 + B2;
                double C_m1 = (M11 * x1 + M12_2x2) * x1 + C2;
                double disc = B * B - A * C_m1;
                if (disc < 0.0) continue;
                double rt = sqrt(disc);
                l0 = (int64_t)ceil(y[0] + (-B - rt) * invA);
                h0 = (int64_t)floor(y[0] + (-B + rt) * invA);
            }
            if (st_shift) {
                int p = par(c1);
                if (par(l0) != p) l0++;
                if (par(h0) != p) h0--;
            }
            if (l0 > h0) continue;
            int64_t col_n = ((h0 - l0) >> st_shift) + 1;
            n_all += col_n;
            int64_t cl0 = l0, ch0 = h0;
            if (!interior) {
                if (!c2_in || c1 < b->lo[1] || c1 >= b->hi[1]) continue;
                cl0 = l0 < b->lo[0] ? (int64_t)b->lo[0] : l0;
                ch0 = h0 >= b->hi[0] ? (int64_t)b->hi[0] - 1 : h0;
                if (st_shift) {
                    int p = par(c1);
                    if (par(cl0) != p) cl0++;
                    if (par(ch0) != p) ch0--;
                }
                if (cl0 > ch0) continue;
                if (!reg_interior) {
                    int64_t rlo, rhi;
                    int rok = use_active_hs
                        ? children_column_range_active(b, &x->r, active_hs, c1 + x->r.nt[1], c2 + x->r.nt[2], &rlo, &rhi)
                        : vn__column_range(b, &x->r, c1 + x->r.nt[1], c2 + x->r.nt[2], &rlo, &rhi);
                    if (!rok) continue;
                    int64_t tlo = rlo - x->r.nt[0], thi = rhi - x->r.nt[0];
                    if (tlo > cl0) cl0 = tlo;
                    if (thi < ch0) ch0 = thi;
                    if (st_shift) {
                        int p = par(c1);
                        if (par(cl0) != p) cl0++;
                        if (par(ch0) != p) ch0--;
                    }
                    if (cl0 > ch0) continue;
                }
                col_n = ((ch0 - cl0) >> st_shift) + 1;
            }
            if (!out_rec) {
                *nk += col_n;
                continue;
            }
            int64_t pos = *nk;
            if (__builtin_expect(pos + col_n > rec_cap, 0)) {
                if (cap_exceeded) *cap_exceeded = 1;
                *nk = pos + col_n;
                continue;
            }
            int32_t ic1 = (int32_t)c1, ic2 = (int32_t)c2, il0 = (int32_t)cl0, ih0 = (int32_t)ch0;
            if (il0 < min_c[0]) min_c[0] = il0;
            if (ih0 > max_c[0]) max_c[0] = ih0;
            if (ic1 < min_c[1]) min_c[1] = ic1;
            if (ic1 > max_c[1]) max_c[1] = ic1;
            if (ic2 < min_c[2]) min_c[2] = ic2;
            if (ic2 > max_c[2]) max_c[2] = ic2;
            for (int64_t c0 = cl0; c0 <= ch0; c0 += st) {
                out_rec[pos].c0 = (int32_t)c0;
                out_rec[pos].c1 = ic1;
                out_rec[pos].c2 = ic2;
                out_rec[pos].par_off = par_off;
                pos++;
            }
            *nk = pos;
        }
    }
    return n_all;
}

static vn_status ctx_make(const vn_stage_spec *cs, const vn_bank_tile *cb, const vn_stage_spec *ps, child_ctx *x) {
    memset(x, 0, sizeof *x);
    x->b = cb;
    x->encl = cs->bank.enclosure;
    x->nd = leading_active(cb);
    if (x->nd < 1 || x->nd != vn__bank_ndim(cb)) return VN_EINVAL;
    for (int d = 0; d < x->nd; d++) x->inv_g[d] = 1.0 / cb->gen[d][d];
    gen_inverse(cb, x->nd, x->gi);
    if (x->encl == VN_ENCL_MINKOWSKI_ELLIPSOID) {
        double Ec[3][3];
        vn_status s = enclosure_c(ps, cb, x->nd, x->gi, Ec);
        if (s != VN_OK) return s;
        if (!inv_sym(Ec, x->nd, x->Mi)) return VN_EINVAL;
        x->invA = 1.0 / x->Mi[0][0];
        if (x->nd >= 2) {
            x->d11 = x->Mi[0][0] * x->Mi[1][1] - x->Mi[0][1] * x->Mi[0][1];
            x->inv_d11 = (x->d11 > 0.0) ? (1.0 / x->d11) : 0.0;
        }
        for (int d = 0; d < x->nd; d++) x->h[d] = sqrt(Ec[d][d]);
    } else if (x->encl == VN_ENCL_RECT_WINDOW) {
        int expl = 0;
        for (int d = 0; d < 3; d++) expl |= cs->bank.win_lo[d] != 0 || cs->bank.win_hi[d] != 0;
        for (int d = 0; d < 3; d++) {
            if (expl) {
                x->wlo[d] = cs->bank.win_lo[d];
                x->whi[d] = cs->bank.win_hi[d];
            } else {
                if (cs->bank.win[d] < 0) return VN_EINVAL;
                x->wlo[d] = -cs->bank.win[d];
                x->whi[d] = cs->bank.win[d];
            }
            if (x->wlo[d] > x->whi[d]) return VN_EINVAL;
        }
    } else if (x->encl == VN_ENCL_PATH_TUBE) {
        return VN_ENOTIMPL;
    } else {
        return VN_EINVAL;
    }
    return VN_OK;
}

vn_status vn_children_enclosure(const vn_stage_spec *child_stage, const vn_bank_tile *child_bank,
                                const vn_stage_spec *parent_stage, double E[3][3]) {
    if (!child_stage || !child_bank || !parent_stage || !E) return VN_EINVAL;
    child_ctx x;
    memset(&x, 0, sizeof x);
    x.b = child_bank;
    x.nd = leading_active(child_bank);
    if (x.nd < 1 || !(child_bank->gen[0][0] > 0)) return VN_EINVAL;
    gen_inverse(child_bank, x.nd, x.gi);
    double Ec[3][3];
    vn_status s = enclosure_c(parent_stage, child_bank, x.nd, x.gi, Ec);
    if (s != VN_OK) return s;
    double T[3][3];
    const double (*g)[3] = child_bank->gen;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) T[i][j] = g[i][0] * Ec[0][j] + g[i][1] * Ec[1][j] + g[i][2] * Ec[2][j];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) E[i][j] = T[i][0] * g[j][0] + T[i][1] * g[j][1] + T[i][2] * g[j][2];
    return VN_OK;
}

/* ---- compact AoS adaptive LSD radix sort (thread-safe, stable, deterministic; first parent wins on ties) */
static inline int rec_gt(const child_rec *a, const child_rec *b) {
    if (a->c0 != b->c0) return a->c0 > b->c0;
    if (a->c1 != b->c1) return a->c1 > b->c1;
    if (a->c2 != b->c2) return a->c2 > b->c2;
    return a->par_off > b->par_off;
}

static void isort_rec(child_rec *v, int64_t n) {
    for (int64_t i = 1; i < n; i++) {
        child_rec x = v[i];
        int64_t j = i - 1;
        while (j >= 0 && rec_gt(&v[j], &x)) {
            v[j + 1] = v[j];
            j--;
        }
        v[j + 1] = x;
    }
}

/* 11-bit LSD radix pass over one signed int32_t coordinate of child_rec (<=2048 buckets in L1d). */
static void radix_pass_c(const child_rec *src, child_rec *dst, int64_t n, int coord, uint32_t base, unsigned shift,
                         uint32_t nbuck) {
    size_t cnt[2048];
    memset(cnt, 0, (size_t)nbuck * sizeof(size_t));
    if (coord == 2) {
        for (int64_t i = 0; i < n; i++) {
            uint32_t k = ((uint32_t)src[i].c2 ^ 0x80000000u) - base;
            cnt[(k >> shift) & 2047u]++;
        }
    } else if (coord == 1) {
        for (int64_t i = 0; i < n; i++) {
            uint32_t k = ((uint32_t)src[i].c1 ^ 0x80000000u) - base;
            cnt[(k >> shift) & 2047u]++;
        }
    } else {
        for (int64_t i = 0; i < n; i++) {
            uint32_t k = ((uint32_t)src[i].c0 ^ 0x80000000u) - base;
            cnt[(k >> shift) & 2047u]++;
        }
    }
    size_t sum = 0;
    for (uint32_t b = 0; b < nbuck; b++) {
        size_t c = cnt[b];
        cnt[b] = sum;
        sum += c;
    }
    if (coord == 2) {
        for (int64_t i = 0; i < n; i++) {
            uint32_t k = ((uint32_t)src[i].c2 ^ 0x80000000u) - base;
            dst[cnt[(k >> shift) & 2047u]++] = src[i];
        }
    } else if (coord == 1) {
        for (int64_t i = 0; i < n; i++) {
            uint32_t k = ((uint32_t)src[i].c1 ^ 0x80000000u) - base;
            dst[cnt[(k >> shift) & 2047u]++] = src[i];
        }
    } else {
        for (int64_t i = 0; i < n; i++) {
            uint32_t k = ((uint32_t)src[i].c0 ^ 0x80000000u) - base;
            dst[cnt[(k >> shift) & 2047u]++] = src[i];
        }
    }
}

/* Stable sort of rec[0..n-1] by (c0, c1, c2); returns pointer to sorted buffer (either rec or tmp).
 * Input is emitted in ascending parent order, so stability preserves ascending parent (first parent wins). */
static child_rec *radix_sort_rec(child_rec *rec, child_rec *tmp, int64_t n, const int32_t min_c[3],
                                 const int32_t max_c[3]) {
    if (n <= 64) {
        isort_rec(rec, n);
        return rec;
    }
    child_rec *src = rec, *dst = tmp;
    for (int d = 2; d >= 0; d--) {
        uint32_t umin = (uint32_t)min_c[d] ^ 0x80000000u;
        uint32_t umax = (uint32_t)max_c[d] ^ 0x80000000u;
        uint32_t span = umax - umin;
        if (span == 0u) continue;
        for (unsigned sh = 0; sh < 32 && (span >> sh) != 0u; sh += 11) {
            uint32_t hi_b = span >> sh;
            uint32_t nbuck = (hi_b < 2047u) ? (hi_b + 1u) : 2048u;
            radix_pass_c(src, dst, n, d, umin, sh, nbuck);
            child_rec *sw = src;
            src = dst;
            dst = sw;
        }
    }
    return src;
}

/* Sort a single c0-bucket [0..bn-1] stably by (c1, c2) inside L1d cache; returns pointer to sorted buffer. */
static child_rec *sort_c12_bucket(child_rec *b_src, child_rec *b_tmp, int64_t bn) {
    if (bn <= 1) return b_src;
    if (bn <= 32) {
        for (int64_t i = 1; i < bn; i++) {
            child_rec x = b_src[i];
            int64_t j = i - 1;
            while (j >= 0 && (b_src[j].c1 > x.c1 || (b_src[j].c1 == x.c1 && (b_src[j].c2 > x.c2 ||
                   (b_src[j].c2 == x.c2 && b_src[j].par_off > x.par_off))))) {
                b_src[j + 1] = b_src[j];
                j--;
            }
            b_src[j + 1] = x;
        }
        return b_src;
    }
    int32_t mn1 = b_src[0].c1, mx1 = mn1, mn2 = b_src[0].c2, mx2 = mn2;
    for (int64_t i = 1; i < bn; i++) {
        int32_t v1 = b_src[i].c1, v2 = b_src[i].c2;
        if (v1 < mn1) mn1 = v1; else if (v1 > mx1) mx1 = v1;
        if (v2 < mn2) mn2 = v2; else if (v2 > mx2) mx2 = v2;
    }
    child_rec *src = b_src, *dst = b_tmp;
    uint32_t umin2 = (uint32_t)mn2 ^ 0x80000000u;
    uint32_t span2 = ((uint32_t)mx2 ^ 0x80000000u) - umin2;
    if (span2 != 0u) {
        for (unsigned sh = 0; sh < 32 && (span2 >> sh) != 0u; sh += 11) {
            uint32_t hi_b = span2 >> sh;
            uint32_t nbuck = (hi_b < 2047u) ? (hi_b + 1u) : 2048u;
            radix_pass_c(src, dst, bn, 2, umin2, sh, nbuck);
            child_rec *sw = src; src = dst; dst = sw;
        }
    }
    uint32_t umin1 = (uint32_t)mn1 ^ 0x80000000u;
    uint32_t span1 = ((uint32_t)mx1 ^ 0x80000000u) - umin1;
    if (span1 != 0u) {
        for (unsigned sh = 0; sh < 32 && (span1 >> sh) != 0u; sh += 11) {
            uint32_t hi_b = span1 >> sh;
            uint32_t nbuck = (hi_b < 2047u) ? (hi_b + 1u) : 2048u;
            radix_pass_c(src, dst, bn, 1, umin1, sh, nbuck);
            child_rec *sw = src; src = dst; dst = sw;
        }
    }
    return src;
}

/* Fast L1d-resident in-place sort for small uint64_t arrays (median-of-3 quicksort + insertion sort). */
static void sort_u64_small(uint64_t *a, int64_t n) {
    struct { int64_t lo, hi; } stk[64];
    int sp = 0;
    stk[sp].lo = 0;
    stk[sp].hi = n - 1;
    sp++;
    while (sp > 0) {
        sp--;
        int64_t lo = stk[sp].lo, hi = stk[sp].hi;
        while (hi - lo > 24) {
            int64_t mid = lo + ((hi - lo) >> 1);
            uint64_t va = a[lo], vb = a[mid], vc = a[hi];
            if (va > vb) { uint64_t t = va; va = vb; vb = t; }
            if (vb > vc) { vb = vc; if (va > vb) vb = va; }
            uint64_t piv = vb;
            int64_t i = lo, j = hi;
            for (;;) {
                while (a[i] < piv) i++;
                while (a[j] > piv) j--;
                if (i >= j) break;
                uint64_t t = a[i]; a[i] = a[j]; a[j] = t;
                i++; j--;
            }
            if (j - lo < hi - j) {
                if (j + 1 < hi) { stk[sp].lo = j + 1; stk[sp].hi = hi; sp++; }
                hi = j;
            } else {
                if (lo < j) { stk[sp].lo = lo; stk[sp].hi = j; sp++; }
                lo = j + 1;
            }
        }
        for (int64_t i = lo + 1; i <= hi; i++) {
            uint64_t x = a[i];
            int64_t j = i - 1;
            while (j >= lo && a[j] > x) { a[j + 1] = a[j]; j--; }
            a[j + 1] = x;
        }
    }
}

/* 5-bit stable radix pass on uint64_t keys (64 B L1d count array for top 5 bits of 21-bit u2 field, n <= 65535). */
static inline void radix5_u64(const uint64_t *src, uint64_t *dst, int64_t n, unsigned shift, uint32_t nbuck) {
    uint16_t cnt[32];
    memset(cnt, 0, (size_t)nbuck * sizeof(uint16_t));
    for (int64_t i = 0; i < n; i++) cnt[(src[i] >> shift) & 31u]++;
    uint16_t sum = 0;
    for (uint32_t b = 0; b < nbuck; b++) { uint16_t c = cnt[b]; cnt[b] = sum; sum = (uint16_t)(sum + c); }
    for (int64_t i = 0; i < n; i++) dst[cnt[(src[i] >> shift) & 31u]++] = src[i];
}

/* 8-bit stable radix pass on uint64_t keys (512 B L1d count array for n <= 4096). */
static inline void radix8_u64(const uint64_t *src, uint64_t *dst, int64_t n, unsigned shift, uint32_t nbuck) {
    uint16_t cnt[256];
    memset(cnt, 0, (size_t)nbuck * sizeof(uint16_t));
    for (int64_t i = 0; i < n; i++) cnt[(src[i] >> shift) & 255u]++;
    uint16_t sum = 0;
    for (uint32_t b = 0; b < nbuck; b++) { uint16_t c = cnt[b]; cnt[b] = sum; sum = (uint16_t)(sum + c); }
    for (int64_t i = 0; i < n; i++) dst[cnt[(src[i] >> shift) & 255u]++] = src[i];
}

/* 11-bit stable radix pass on uint64_t keys (4 KB L1d uint16_t count array for n <= 4096). */
static inline void radix11_u64(const uint64_t *src, uint64_t *dst, int64_t n, unsigned shift, uint32_t nbuck) {
    uint16_t cnt[2048];
    memset(cnt, 0, (size_t)nbuck * sizeof(uint16_t));
    for (int64_t i = 0; i < n; i++) cnt[(src[i] >> shift) & 2047u]++;
    uint16_t sum = 0;
    for (uint32_t b = 0; b < nbuck; b++) { uint16_t c = cnt[b]; cnt[b] = sum; sum = (uint16_t)(sum + c); }
    for (int64_t i = 0; i < n; i++) dst[cnt[(src[i] >> shift) & 2047u]++] = src[i];
}

/* 5-bit/8-bit/11-bit uint32_t radix passes for large buckets (bn > 65535). */
static inline void radix5_u64_u32(const uint64_t *src, uint64_t *dst, int64_t n, unsigned shift, uint32_t nbuck) {
    uint32_t cnt[32];
    memset(cnt, 0, (size_t)nbuck * sizeof(uint32_t));
    for (int64_t i = 0; i < n; i++) cnt[(src[i] >> shift) & 31u]++;
    uint32_t sum = 0;
    for (uint32_t b = 0; b < nbuck; b++) { uint32_t c = cnt[b]; cnt[b] = sum; sum += c; }
    for (int64_t i = 0; i < n; i++) dst[cnt[(src[i] >> shift) & 31u]++] = src[i];
}

static inline void radix8_u64_u32(const uint64_t *src, uint64_t *dst, int64_t n, unsigned shift, uint32_t nbuck) {
    uint32_t cnt[256];
    memset(cnt, 0, (size_t)nbuck * sizeof(uint32_t));
    for (int64_t i = 0; i < n; i++) cnt[(src[i] >> shift) & 255u]++;
    uint32_t sum = 0;
    for (uint32_t b = 0; b < nbuck; b++) { uint32_t c = cnt[b]; cnt[b] = sum; sum += c; }
    for (int64_t i = 0; i < n; i++) dst[cnt[(src[i] >> shift) & 255u]++] = src[i];
}

static inline void radix11_u64_u32(const uint64_t *src, uint64_t *dst, int64_t n, unsigned shift, uint32_t nbuck) {
    uint32_t cnt[2048];
    memset(cnt, 0, (size_t)nbuck * sizeof(uint32_t));
    for (int64_t i = 0; i < n; i++) cnt[(src[i] >> shift) & 2047u]++;
    uint32_t sum = 0;
    for (uint32_t b = 0; b < nbuck; b++) { uint32_t c = cnt[b]; cnt[b] = sum; sum += c; }
    for (int64_t i = 0; i < n; i++) dst[cnt[(src[i] >> shift) & 2047u]++] = src[i];
}

/* Fast packed 8-byte uint64_t MSD-c0 sort + dedup:
 * scatters rec[0..n-1] directly into 8-byte keys in tmp64 = (uint64_t *)tmp (half the scatter traffic!),
 * sorts + deduplicates each c0 bucket inside L1d with zero repacking, and writes unique 8-byte keys into
 * uniq64 = (uint64_t *)rec with per-bucket end offsets uniq_off[0..nb0] for fused direct output fill (EXACT). */
static int sort_dedup_packed_u64(child_rec *rec, child_rec *tmp, int64_t n, const int32_t min_c[3],
                                 const int32_t max_c[3], int64_t np_span, uint32_t uniq_off[4097],
                                 uint32_t *nb0_out, int64_t *n_uniq_out) {
    const uint32_t umin0 = (uint32_t)min_c[0] ^ 0x80000000u;
    const uint32_t span0 = ((uint32_t)max_c[0] ^ 0x80000000u) - umin0;
    const uint32_t umin1_g = (uint32_t)min_c[1] ^ 0x80000000u;
    const uint32_t span1_g = ((uint32_t)max_c[1] ^ 0x80000000u) - umin1_g;
    const uint32_t umin2_g = (uint32_t)min_c[2] ^ 0x80000000u;
    const uint32_t span2_g = ((uint32_t)max_c[2] ^ 0x80000000u) - umin2_g;
    if (!(n > 64 && span0 < 4096u && n <= (int64_t)UINT32_MAX &&
          span1_g < (1u << 21) && span2_g < (1u << 21) && np_span < (1LL << 22))) {
        return 0;
    }
    const uint32_t nb0 = span0 + 1u;
    uint32_t off[4097];
    memset(off, 0, (size_t)(nb0 + 1u) * sizeof(uint32_t));
    for (int64_t i = 0; i < n; i++) {
        uint32_t k = ((uint32_t)rec[i].c0 ^ 0x80000000u) - umin0;
        off[k + 1u]++;
    }
    for (uint32_t b = 1; b <= nb0; b++) off[b] += off[b - 1u];

    /* Scatter directly into 8-byte uint64_t keys (tmp has n*16 bytes -> tmp64[0..n-1] + scratch tmp64[n..2n-1]). */
    uint64_t *tmp64 = (uint64_t *)tmp;
    uint64_t *scr64 = tmp64 + n;
    uint64_t *uniq64 = (uint64_t *)rec;
    uint32_t cur[4096];
    memcpy(cur, off, (size_t)nb0 * sizeof(uint32_t));
    for (int64_t i = 0; i < n; i++) {
        uint32_t k = ((uint32_t)rec[i].c0 ^ 0x80000000u) - umin0;
        uint64_t u1 = (uint64_t)(((uint32_t)rec[i].c1 ^ 0x80000000u) - umin1_g);
        uint64_t u2 = (uint64_t)(((uint32_t)rec[i].c2 ^ 0x80000000u) - umin2_g);
        tmp64[cur[k]++] = (u1 << 43) | (u2 << 22) | (uint64_t)rec[i].par_off;
    }

    int64_t w = 0;
    uniq_off[0] = 0u;
    for (uint32_t b = 0; b < nb0; b++) {
        int64_t lo = (int64_t)off[b], hi = (int64_t)off[b + 1u];
        int64_t bn = hi - lo;
        if (bn <= 0) { uniq_off[b + 1u] = (uint32_t)w; continue; }
        uint64_t *kb = tmp64 + lo;
        if (bn == 1) {
            uniq64[w++] = kb[0];
            uniq_off[b + 1u] = (uint32_t)w;
            continue;
        }
        if (bn == 2) {
            uint64_t a = kb[0], c = kb[1];
            if (a > c) { uint64_t t = a; a = c; c = t; }
            uniq64[w++] = a;
            if ((a >> 22) != (c >> 22)) uniq64[w++] = c;
            uniq_off[b + 1u] = (uint32_t)w;
            continue;
        }
        uint64_t *ks = kb;
        if (bn <= 96) {
            sort_u64_small(ks, bn);
        } else {
            uint64_t mn1 = ks[0] >> 43, mx1 = mn1;
            uint64_t mn2 = (ks[0] >> 22) & 0x1FFFFFull, mx2 = mn2;
            for (int64_t j = 1; j < bn; j++) {
                uint64_t v = ks[j];
                uint64_t v1 = v >> 43, v2 = (v >> 22) & 0x1FFFFFull;
                if (v1 < mn1) mn1 = v1; else if (v1 > mx1) mx1 = v1;
                if (v2 < mn2) mn2 = v2; else if (v2 > mx2) mx2 = v2;
            }
            uint64_t *kd = scr64;
            if (mn2 != mx2) {
                uint32_t max2 = (uint32_t)mx2;
                if (bn <= 65535) {
                    if (max2 < 2048u && max2 <= (uint32_t)bn * 2u) {
                        radix11_u64(ks, kd, bn, 22u, max2 + 1u);
                        uint64_t *sw = ks; ks = kd; kd = sw;
                    } else {
                        for (unsigned sh = 0; sh < 21 && (max2 >> sh) != 0u; sh += 8) {
                            uint32_t hi_b = max2 >> sh;
                            if (sh == 16u) radix5_u64(ks, kd, bn, 22u + sh, hi_b + 1u);
                            else radix8_u64(ks, kd, bn, 22u + sh, (hi_b < 255u) ? (hi_b + 1u) : 256u);
                            uint64_t *sw = ks; ks = kd; kd = sw;
                        }
                    }
                } else {
                    if (max2 < 2048u) {
                        radix11_u64_u32(ks, kd, bn, 22u, max2 + 1u);
                        uint64_t *sw = ks; ks = kd; kd = sw;
                    } else {
                        for (unsigned sh = 0; sh < 21 && (max2 >> sh) != 0u; sh += 8) {
                            uint32_t hi_b = max2 >> sh;
                            if (sh == 16u) radix5_u64_u32(ks, kd, bn, 22u + sh, hi_b + 1u);
                            else radix8_u64_u32(ks, kd, bn, 22u + sh, (hi_b < 255u) ? (hi_b + 1u) : 256u);
                            uint64_t *sw = ks; ks = kd; kd = sw;
                        }
                    }
                }
            }
            if (mn1 != mx1) {
                uint32_t max1 = (uint32_t)mx1;
                if (bn <= 65535) {
                    if (max1 < 2048u && max1 <= (uint32_t)bn * 2u) {
                        radix11_u64(ks, kd, bn, 43u, max1 + 1u);
                        uint64_t *sw = ks; ks = kd; kd = sw;
                    } else {
                        for (unsigned sh = 0; sh < 21 && (max1 >> sh) != 0u; sh += 8) {
                            uint32_t hi_b = max1 >> sh;
                            radix8_u64(ks, kd, bn, 43u + sh, (hi_b < 255u) ? (hi_b + 1u) : 256u);
                            uint64_t *sw = ks; ks = kd; kd = sw;
                        }
                    }
                } else {
                    if (max1 < 2048u) {
                        radix11_u64_u32(ks, kd, bn, 43u, max1 + 1u);
                        uint64_t *sw = ks; ks = kd; kd = sw;
                    } else {
                        for (unsigned sh = 0; sh < 21 && (max1 >> sh) != 0u; sh += 8) {
                            uint32_t hi_b = max1 >> sh;
                            radix8_u64_u32(ks, kd, bn, 43u + sh, (hi_b < 255u) ? (hi_b + 1u) : 256u);
                            uint64_t *sw = ks; ks = kd; kd = sw;
                        }
                    }
                }
            }
        }
        uint64_t prev_c12 = ~0ull;
        for (int64_t j = 0; j < bn; j++) {
            uint64_t kv = ks[j];
            uint64_t c12 = kv >> 22;
            if (c12 != prev_c12) {
                prev_c12 = c12;
                uniq64[w++] = kv;
            }
        }
        uniq_off[b + 1u] = (uint32_t)w;
    }
    *nb0_out = nb0;
    *n_uniq_out = w;
    return 1;
}

/* Stable sort + dedup of rec[0..n-1] by (c0, c1, c2); returns sorted unique array and sets *n_uniq_out.
 * When c0 spans < 4096 values, does a single MSD scatter by c0 into tmp, then packs each c0 bucket into
 * 8-byte uint64_t keys sorted + deduplicated inside L1d (eliminating per-bucket 16 KB radix memsets). */
static child_rec *sort_dedup_rec(child_rec *rec, child_rec *tmp, int64_t n, const int32_t min_c[3],
                                 const int32_t max_c[3], int64_t np_span, int64_t *n_uniq_out) {
    uint32_t umin0 = (uint32_t)min_c[0] ^ 0x80000000u;
    uint32_t span0 = ((uint32_t)max_c[0] ^ 0x80000000u) - umin0;
    if (n > 64 && span0 < 4096u && n <= (int64_t)UINT32_MAX) {
        uint32_t nb0 = span0 + 1u;
        uint32_t off[4097];
        memset(off, 0, (size_t)(nb0 + 1u) * sizeof(uint32_t));
        for (int64_t i = 0; i < n; i++) {
            uint32_t k = ((uint32_t)rec[i].c0 ^ 0x80000000u) - umin0;
            off[k + 1u]++;
        }
        for (uint32_t b = 1; b <= nb0; b++) off[b] += off[b - 1u];
        uint32_t cur[4096];
        memcpy(cur, off, (size_t)nb0 * sizeof(uint32_t));
        for (int64_t i = 0; i < n; i++) {
            uint32_t k = ((uint32_t)rec[i].c0 ^ 0x80000000u) - umin0;
            tmp[cur[k]++] = rec[i];
        }
        const uint32_t umin1_g = (uint32_t)min_c[1] ^ 0x80000000u;
        const uint32_t span1_g = ((uint32_t)max_c[1] ^ 0x80000000u) - umin1_g;
        const uint32_t umin2_g = (uint32_t)min_c[2] ^ 0x80000000u;
        const uint32_t span2_g = ((uint32_t)max_c[2] ^ 0x80000000u) - umin2_g;
        const int can_pack = (span1_g < (1u << 21) && span2_g < (1u << 21) && np_span < (1LL << 22));
        uint64_t kbuf[4096], ktmp[4096];

        int64_t w = 0;
        for (uint32_t b = 0; b < nb0; b++) {
            int64_t lo = (int64_t)off[b], hi = (int64_t)off[b + 1u];
            int64_t bn = hi - lo;
            if (bn <= 0) continue;
            if (bn == 1) {
                rec[w++] = tmp[lo];
                continue;
            }
            if (can_pack && bn <= 4096) {
                const int32_t c0_val = tmp[lo].c0;
                const child_rec *tb = tmp + lo;
                if (bn <= 128) {
                    for (int64_t j = 0; j < bn; j++) {
                        uint64_t u1 = (uint64_t)(((uint32_t)tb[j].c1 ^ 0x80000000u) - umin1_g);
                        uint64_t u2 = (uint64_t)(((uint32_t)tb[j].c2 ^ 0x80000000u) - umin2_g);
                        kbuf[j] = (u1 << 43) | (u2 << 22) | (uint64_t)tb[j].par_off;
                    }
                    sort_u64_small(kbuf, bn);
                    uint64_t prev_c12 = ~0ull;
                    for (int64_t j = 0; j < bn; j++) {
                        uint64_t kv = kbuf[j];
                        uint64_t c12 = kv >> 22;
                        if (c12 != prev_c12) {
                            prev_c12 = c12;
                            rec[w].c0 = c0_val;
                            rec[w].c1 = (int32_t)((umin1_g + (uint32_t)(kv >> 43)) ^ 0x80000000u);
                            rec[w].c2 = (int32_t)((umin2_g + (uint32_t)((kv >> 22) & 0x1FFFFFu)) ^ 0x80000000u);
                            rec[w].par_off = (uint32_t)(kv & 0x3FFFFFu);
                            w++;
                        }
                    }
                } else {
                    int32_t mn1 = tb[0].c1, mx1 = mn1, mn2 = tb[0].c2, mx2 = mn2;
                    for (int64_t j = 1; j < bn; j++) {
                        int32_t v1 = tb[j].c1, v2 = tb[j].c2;
                        if (v1 < mn1) mn1 = v1; else if (v1 > mx1) mx1 = v1;
                        if (v2 < mn2) mn2 = v2; else if (v2 > mx2) mx2 = v2;
                    }
                    uint32_t umin1 = (uint32_t)mn1 ^ 0x80000000u, span1 = ((uint32_t)mx1 ^ 0x80000000u) - umin1;
                    uint32_t umin2 = (uint32_t)mn2 ^ 0x80000000u, span2 = ((uint32_t)mx2 ^ 0x80000000u) - umin2;
                    for (int64_t j = 0; j < bn; j++) {
                        uint64_t u1 = (uint64_t)(((uint32_t)tb[j].c1 ^ 0x80000000u) - umin1);
                        uint64_t u2 = (uint64_t)(((uint32_t)tb[j].c2 ^ 0x80000000u) - umin2);
                        kbuf[j] = (u1 << 43) | (u2 << 22) | (uint64_t)tb[j].par_off;
                    }
                    uint64_t *ks = kbuf, *kd = ktmp;
                    if (span2 != 0u) {
                        if (span2 < 2048u && span2 <= (uint32_t)bn * 2u) {
                            radix11_u64(ks, kd, bn, 22u, span2 + 1u);
                            uint64_t *sw = ks; ks = kd; kd = sw;
                        } else {
                            for (unsigned sh = 0; sh < 21 && (span2 >> sh) != 0u; sh += 8) {
                                uint32_t hi_b = span2 >> sh;
                                if (sh == 16u) radix5_u64(ks, kd, bn, 22u + sh, hi_b + 1u);
                                else radix8_u64(ks, kd, bn, 22u + sh, (hi_b < 255u) ? (hi_b + 1u) : 256u);
                                uint64_t *sw = ks; ks = kd; kd = sw;
                            }
                        }
                    }
                    if (span1 != 0u) {
                        if (span1 < 2048u && span1 <= (uint32_t)bn * 2u) {
                            radix11_u64(ks, kd, bn, 43u, span1 + 1u);
                            uint64_t *sw = ks; ks = kd; kd = sw;
                        } else {
                            for (unsigned sh = 0; sh < 21 && (span1 >> sh) != 0u; sh += 8) {
                                uint32_t hi_b = span1 >> sh;
                                radix8_u64(ks, kd, bn, 43u + sh, (hi_b < 255u) ? (hi_b + 1u) : 256u);
                                uint64_t *sw = ks; ks = kd; kd = sw;
                            }
                        }
                    }
                    uint64_t prev_c12 = ~0ull;
                    for (int64_t j = 0; j < bn; j++) {
                        uint64_t kv = ks[j];
                        uint64_t c12 = kv >> 22;
                        if (c12 != prev_c12) {
                            prev_c12 = c12;
                            rec[w].c0 = c0_val;
                            rec[w].c1 = (int32_t)((umin1 + (uint32_t)(kv >> 43)) ^ 0x80000000u);
                            rec[w].c2 = (int32_t)((umin2 + (uint32_t)((kv >> 22) & 0x1FFFFFu)) ^ 0x80000000u);
                            rec[w].par_off = (uint32_t)(kv & 0x3FFFFFu);
                            w++;
                        }
                    }
                }
                continue;
            }
            child_rec *bs = sort_c12_bucket(tmp + lo, rec + lo, bn);
            int32_t p1 = bs[0].c1, p2 = bs[0].c2;
            rec[w++] = bs[0];
            for (int64_t j = 1; j < bn; j++) {
                if (bs[j].c1 != p1 || bs[j].c2 != p2) {
                    p1 = bs[j].c1;
                    p2 = bs[j].c2;
                    rec[w++] = bs[j];
                }
            }
        }
        *n_uniq_out = w;
        return rec;
    }
    child_rec *sorted = radix_sort_rec(rec, tmp, n, min_c, max_c);
    int64_t w = 1;
    int32_t u0 = sorted[0].c0, u1 = sorted[0].c1, u2 = sorted[0].c2;
    for (int64_t j = 1; j < n; j++) {
        int32_t c0 = sorted[j].c0, c1 = sorted[j].c1, c2 = sorted[j].c2;
        if (c0 != u0 || c1 != u1 || c2 != u2) {
            u0 = c0; u1 = c1; u2 = c2;
            if (w != j) sorted[w] = sorted[j];
            w++;
        }
    }
    *n_uniq_out = w;
    return sorted;
}

typedef struct {
    child_rec *buf;
    size_t cap;
} child_tls_buf;

static _Thread_local child_tls_buf g_child_tls_rec = {NULL, 0};
static _Thread_local child_tls_buf g_child_tls_tmp = {NULL, 0};

/* ---- Fast exact fftgrid (VN_ENCL_RECT_WINDOW + diagonal gen + axis-aligned region) path (WP N9: COHSEG-FG) ----
 * Replaces 16-byte child_rec emission + double RAM scan + multi-pass radix sort over duplicates with:
 *   1) Exact O(1) per-parent clipped integer boxes (rect_pbox) using precomputed global axis-aligned clip box;
 *   2) O(n_pb + nb0) c0-bucket scatter of 4-byte pbox indices (25x smaller than scattering children);
 *   3) Per-c0 L1d-resident generation-stamped hash-table dedup (preserving first-parent-wins) + sort of unique keys;
 *   4) Direct diagonal AVX2/scalar output fill (constant ol0 per c0 bucket, zero off-diagonal multiplies). */
typedef struct {
    int32_t c0a, c0b, c1a, c1b, c2a, c2b;
    uint32_t par_off;
} rect_pbox;

typedef struct {
    rect_pbox *pbox;
    size_t pbox_cap;
    int32_t *diff;
    uint32_t *off;
    uint32_t *cur;
    uint32_t *uniq_off;
    size_t nb0_cap;
    uint32_t *pb_idx;
    size_t idx_cap;
    uint64_t *ht;
    size_t ht_cap;
    uint32_t ht_gen;
    uint64_t *kb;
    uint64_t *ktmp;
    size_t kb_cap;
    uint64_t *bm;
    size_t bm_cap;
    uint32_t *pgrid;
    size_t pgrid_cap;
} rect_tls_state;

static _Thread_local rect_tls_state g_rect_tls = {0};

static int rect_tls_ensure_nb0(rect_tls_state *st, size_t need) {
    if (st->nb0_cap >= need) return 1;
    size_t nc = st->nb0_cap ? st->nb0_cap : 4097u;
    while (nc < need) nc <<= 1;
    int32_t *d = (int32_t *)realloc(st->diff, nc * sizeof(int32_t));
    if (!d) return 0;
    st->diff = d;
    uint32_t *o = (uint32_t *)realloc(st->off, nc * sizeof(uint32_t));
    if (!o) return 0;
    st->off = o;
    uint32_t *c = (uint32_t *)realloc(st->cur, nc * sizeof(uint32_t));
    if (!c) return 0;
    st->cur = c;
    uint32_t *u = (uint32_t *)realloc(st->uniq_off, nc * sizeof(uint32_t));
    if (!u) return 0;
    st->uniq_off = u;
    st->nb0_cap = nc;
    return 1;
}

static int rect_tls_ensure_ht(rect_tls_state *st, size_t need) {
    if (st->ht_cap >= need) return 1;
    size_t nc = st->ht_cap ? st->ht_cap : 1024u;
    while (nc < need) nc <<= 1;
    uint64_t *h = (uint64_t *)malloc(nc * sizeof(uint64_t));
    if (!h) return 0;
    memset(h, 0, nc * sizeof(uint64_t));
    free(st->ht);
    st->ht = h;
    st->ht_cap = nc;
    st->ht_gen = 0u;
    return 1;
}

static int rect_tls_ensure_kb(rect_tls_state *st, size_t need) {
    if (st->kb_cap >= need) return 1;
    size_t nc = st->kb_cap ? st->kb_cap : 4096u;
    while (nc < need) nc <<= 1;
    uint64_t *a = (uint64_t *)realloc(st->kb, nc * sizeof(uint64_t));
    if (!a) return 0;
    st->kb = a;
    uint64_t *b = (uint64_t *)realloc(st->ktmp, nc * sizeof(uint64_t));
    if (!b) return 0;
    st->ktmp = b;
    st->kb_cap = nc;
    return 1;
}

static int rect_tls_ensure_bm(rect_tls_state *st, size_t need_words, size_t need_grid) {
    if (st->bm_cap < need_words) {
        size_t nc = st->bm_cap ? st->bm_cap : 1024u;
        while (nc < need_words) nc <<= 1;
        uint64_t *m = (uint64_t *)calloc(nc, sizeof(uint64_t));
        if (!m) return 0;
        free(st->bm);
        st->bm = m;
        st->bm_cap = nc;
    }
    if (st->pgrid_cap < need_grid) {
        size_t nc = st->pgrid_cap ? st->pgrid_cap : 4096u;
        while (nc < need_grid) nc <<= 1;
        uint32_t *g = (uint32_t *)realloc(st->pgrid, nc * sizeof(uint32_t));
        if (!g) return 0;
        st->pgrid = g;
        st->pgrid_cap = nc;
    }
    return 1;
}

/* Exact bit-for-bit integer clip box [g_lo[d], g_hi[d]] for diagonal gen + axis-aligned region half-spaces.
 * Returns 1 if all region half-spaces are axis-aligned, 0 if any tilted half-space is present. */
static int rect_clip_box_exact(const child_ctx *x, int64_t g_lo[3], int64_t g_hi[3]) {
    const vn_bank_tile *b = x->b;
    for (int d = 0; d < 3; d++) {
        g_lo[d] = (int64_t)b->lo[d];
        g_hi[d] = (int64_t)b->hi[d] - 1;
    }
    if (!x->clip_region) return 1;
    const vn__region *r = &x->r;
    for (int i = 0; i < r->nhs; i++) {
        const vn__hs *h = &r->hs[i];
        int nz0 = (h->n[0] != 0.0), nz1 = (h->n[1] != 0.0), nz2 = (h->n[2] != 0.0);
        int nnz = nz0 + nz1 + nz2;
        if (nnz > 1) return 0;
        if (nnz == 0) {
            if (!(h->open ? (0.0 < h->b) : (0.0 <= h->b))) {
                g_lo[0] = 1;
                g_hi[0] = 0;
            }
            continue;
        }
        if (nz0) {
            double F = (h->b - 0.0) / h->n[0];
            double xv = (F - r->O[0]) / b->gen[0][0] - b->shift[0];
            if (h->n[0] > 0.0) {
                double bound = h->open ? ceil(xv) - 1.0 : floor(xv);
                if (!(bound >= (double)((int64_t)b->lo[0] + r->nt[0]))) {
                    g_lo[0] = 1;
                    g_hi[0] = 0;
                    continue;
                }
                if (bound < (double)((int64_t)b->hi[0] - 1 + r->nt[0])) {
                    int64_t hi = (int64_t)bound - r->nt[0];
                    if (hi < g_hi[0]) g_hi[0] = hi;
                }
            } else {
                double bound = h->open ? floor(xv) + 1.0 : ceil(xv);
                if (!(bound <= (double)((int64_t)b->hi[0] - 1 + r->nt[0]))) {
                    g_lo[0] = 1;
                    g_hi[0] = 0;
                    continue;
                }
                if (bound > (double)((int64_t)b->lo[0] + r->nt[0])) {
                    int64_t lo = (int64_t)bound - r->nt[0];
                    if (lo > g_lo[0]) g_lo[0] = lo;
                }
            }
        } else {
            int d = nz1 ? 1 : 2;
            if (g_lo[d] > g_hi[d]) continue;
            if (d >= x->nd) {
                double v = h->n[d] * r->O[d];
                if (!(h->open ? (v < h->b) : (v <= h->b))) {
                    g_lo[d] = 1;
                    g_hi[d] = 0;
                }
                continue;
            }
            const double nd_v = h->n[d], gd = b->gen[d][d], od = r->O[d], sd = b->shift[d], hb = h->b;
            const int64_t ntd = r->nt[d];
            #define HS_OK(C) (h->open ? (nd_v * (od + gd * ((double)((C) + ntd) + sd)) < hb) \
                                      : (nd_v * (od + gd * ((double)((C) + ntd) + sd)) <= hb))
            if (nd_v > 0.0) {
                if (!HS_OK(g_lo[d])) {
                    g_lo[d] = 1;
                    g_hi[d] = 0;
                } else if (!HS_OK(g_hi[d])) {
                    double est = (hb / nd_v - od) / gd - sd - (double)ntd;
                    int64_t c = (est < (double)g_lo[d]) ? g_lo[d]
                                : ((est > (double)g_hi[d]) ? g_hi[d] : (int64_t)floor(est));
                    while (c < g_hi[d] && HS_OK(c + 1)) c++;
                    while (c >= g_lo[d] && !HS_OK(c)) c--;
                    if (c < g_hi[d]) g_hi[d] = c;
                }
            } else {
                if (!HS_OK(g_hi[d])) {
                    g_lo[d] = 1;
                    g_hi[d] = 0;
                } else if (!HS_OK(g_lo[d])) {
                    double est = (hb / nd_v - od) / gd - sd - (double)ntd;
                    int64_t c = (est < (double)g_lo[d]) ? g_lo[d]
                                : ((est > (double)g_hi[d]) ? g_hi[d] : (int64_t)ceil(est));
                    while (c > g_lo[d] && HS_OK(c - 1)) c--;
                    while (c <= g_hi[d] && !HS_OK(c)) c++;
                    if (c > g_lo[d]) g_lo[d] = c;
                }
            }
            #undef HS_OK
        }
    }
    return 1;
}

static child_rec *child_tls_acquire(child_tls_buf *t, size_t need, int *used_tls);

/* Fast exact fftgrid child generation; returns 1 if handled (status in *st_out), 0 to fall back to general path. */
static int children_rect_fast(const child_ctx *x, const vn_stage_spec *cs, const vn_survivors *P,
                              int64_t i0, int64_t i1, vn_arena *arena, vn_templates *out,
                              vn_counters *cnt, int64_t *max_children, double t0, vn_status *st_out) {
    const vn_bank_tile *cb = x->b;
    if (x->encl != VN_ENCL_RECT_WINDOW || vn__is_parity(cb->kind)) return 0;
    if (cb->gen[0][1] != 0.0 || cb->gen[0][2] != 0.0 || cb->gen[1][0] != 0.0 ||
        cb->gen[1][2] != 0.0 || cb->gen[2][0] != 0.0 || cb->gen[2][1] != 0.0) return 0;
    if (!(cb->gen[0][0] > 0.0) || (x->nd >= 2 && !(cb->gen[1][1] > 0.0)) ||
        (x->nd >= 3 && !(cb->gen[2][2] > 0.0))) return 0;

    int64_t g_lo[3], g_hi[3];
    if (!rect_clip_box_exact(x, g_lo, g_hi)) return 0;

    const int64_t np_span = i1 - i0;
    const int64_t m_max = cs->bank.m_max;
    const int nd = x->nd;
    const double o0 = cb->origin[0], o1 = cb->origin[1], o2 = cb->origin[2];
    const double s0 = cb->shift[0], s1 = cb->shift[1], s2 = cb->shift[2];
    const double ig0 = x->inv_g[0], ig1 = x->inv_g[1], ig2 = x->inv_g[2];
    const int64_t wlo0 = x->wlo[0], whi0 = x->whi[0];
    const int64_t wlo1 = (nd >= 2) ? x->wlo[1] : 0, whi1 = (nd >= 2) ? x->whi[1] : 0;
    const int64_t wlo2 = (nd >= 3) ? x->wlo[2] : 0, whi2 = (nd >= 3) ? x->whi[2] : 0;
    const int64_t u_cnt_fixed = (whi0 - wlo0 + 1) * (whi1 - wlo1 + 1) * (whi2 - wlo2 + 1);
    const int box_empty = (g_lo[0] > g_hi[0] || g_lo[1] > g_hi[1] || g_lo[2] > g_hi[2]);

    rect_tls_state *st = &g_rect_tls;
    rect_pbox *pbox = NULL;
    int pbox_heap = 0;
    if (np_span > 0) {
        if ((size_t)np_span <= (1u << 20)) {
            if (st->pbox_cap < (size_t)np_span) {
                size_t nc = st->pbox_cap ? st->pbox_cap : 4096u;
                while (nc < (size_t)np_span) nc <<= 1;
                if (nc > (1u << 20)) nc = (size_t)np_span;
                rect_pbox *np = (rect_pbox *)realloc(st->pbox, nc * sizeof(rect_pbox));
                if (!np) return 0;
                st->pbox = np;
                st->pbox_cap = nc;
            }
            pbox = st->pbox;
        } else {
            pbox = (rect_pbox *)malloc((size_t)np_span * sizeof(rect_pbox));
            if (!pbox) return 0;
            pbox_heap = 1;
        }
    }

    const double *pl0 = P->t.lam[0], *pl1 = P->t.lam[1], *pl2 = P->t.lam[2];
    const uint32_t *pflags = P->flags;
    int64_t mx = 0, total = 0, total_c0_refs = 0, n_pb = 0;
    int32_t min_c[3] = {INT32_MAX, INT32_MAX, INT32_MAX};
    int32_t max_c[3] = {INT32_MIN, INT32_MIN, INT32_MIN};

    for (int64_t i = i0; i < i1; i++) {
        if (pflags && (pflags[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) continue;
        if (u_cnt_fixed > mx) mx = u_cnt_fixed;
        if (box_empty) continue;
        double y0 = (pl0[i] - o0) * ig0 - s0;
        int64_t r0 = (int64_t)floor(y0 + 0.5);
        int64_t c0a = r0 + wlo0, c0b = r0 + whi0;
        if (c0a < g_lo[0]) c0a = g_lo[0];
        if (c0b > g_hi[0]) c0b = g_hi[0];
        if (c0a > c0b) continue;
        int64_t c1a = 0, c1b = 0;
        if (nd >= 2) {
            double y1 = (pl1[i] - o1) * ig1 - s1;
            int64_t r1 = (int64_t)floor(y1 + 0.5);
            c1a = r1 + wlo1; c1b = r1 + whi1;
        }
        if (c1a < g_lo[1]) c1a = g_lo[1];
        if (c1b > g_hi[1]) c1b = g_hi[1];
        if (c1a > c1b) continue;
        int64_t c2a = 0, c2b = 0;
        if (nd >= 3) {
            double y2 = (pl2[i] - o2) * ig2 - s2;
            int64_t r2 = (int64_t)floor(y2 + 0.5);
            c2a = r2 + wlo2; c2b = r2 + whi2;
        }
        if (c2a < g_lo[2]) c2a = g_lo[2];
        if (c2b > g_hi[2]) c2b = g_hi[2];
        if (c2a > c2b) continue;

        int64_t n0 = c0b - c0a + 1;
        total += n0 * (c1b - c1a + 1) * (c2b - c2a + 1);
        total_c0_refs += n0;
        int32_t i0a = (int32_t)c0a, i0b = (int32_t)c0b;
        int32_t i1a = (int32_t)c1a, i1b = (int32_t)c1b;
        int32_t i2a = (int32_t)c2a, i2b = (int32_t)c2b;
        if (i0a < min_c[0]) min_c[0] = i0a;
        if (i0b > max_c[0]) max_c[0] = i0b;
        if (i1a < min_c[1]) min_c[1] = i1a;
        if (i1b > max_c[1]) max_c[1] = i1b;
        if (i2a < min_c[2]) min_c[2] = i2a;
        if (i2b > max_c[2]) max_c[2] = i2b;
        pbox[n_pb].c0a = i0a; pbox[n_pb].c0b = i0b;
        pbox[n_pb].c1a = i1a; pbox[n_pb].c1b = i1b;
        pbox[n_pb].c2a = i2a; pbox[n_pb].c2b = i2b;
        pbox[n_pb].par_off = (uint32_t)(i - i0);
        n_pb++;
    }

    if (max_children) *max_children = mx;
    if (m_max > 0 && mx > m_max) {
        if (pbox_heap) free(pbox);
        *st_out = VN_ECONFORM;
        return 1;
    }
    if (total == 0) {
        if (pbox_heap) free(pbox);
        vn_status s = vn_templates_alloc(arena, 0, out);
        if (s != VN_OK) { *st_out = s; return 1; }
        out->n = 0;
        if (cnt) cnt->ns[VN_P_CHILDREN] += vn__now_ns() - t0;
        *st_out = VN_OK;
        return 1;
    }

    const uint32_t umin0 = (uint32_t)min_c[0] ^ 0x80000000u;
    const uint32_t span0 = ((uint32_t)max_c[0] ^ 0x80000000u) - umin0;
    const uint32_t umin1_g = (uint32_t)min_c[1] ^ 0x80000000u;
    const uint32_t span1_g = ((uint32_t)max_c[1] ^ 0x80000000u) - umin1_g;
    const uint32_t umin2_g = (uint32_t)min_c[2] ^ 0x80000000u;
    const uint32_t span2_g = ((uint32_t)max_c[2] ^ 0x80000000u) - umin2_g;
    if (!(span0 < 262144u && span1_g < (1u << 21) && span2_g < (1u << 21) &&
          np_span < (1LL << 22) && total <= (int64_t)UINT32_MAX && total_c0_refs <= (int64_t)UINT32_MAX)) {
        if (pbox_heap) free(pbox);
        return 0;
    }

    const uint32_t nb0 = span0 + 1u;
    if (!rect_tls_ensure_nb0(st, (size_t)(nb0 + 1u))) {
        if (pbox_heap) free(pbox);
        return 0;
    }
    uint32_t *pb_idx = NULL;
    int idx_heap = 0;
    if ((size_t)total_c0_refs <= (1u << 21)) {
        if (st->idx_cap < (size_t)total_c0_refs) {
            size_t nc = st->idx_cap ? st->idx_cap : 8192u;
            while (nc < (size_t)total_c0_refs) nc <<= 1;
            if (nc > (1u << 21)) nc = (size_t)total_c0_refs;
            uint32_t *ni = (uint32_t *)realloc(st->pb_idx, nc * sizeof(uint32_t));
            if (!ni) { if (pbox_heap) free(pbox); return 0; }
            st->pb_idx = ni;
            st->idx_cap = nc;
        }
        pb_idx = st->pb_idx;
    } else {
        pb_idx = (uint32_t *)malloc((size_t)total_c0_refs * sizeof(uint32_t));
        if (!pb_idx) { if (pbox_heap) free(pbox); return 0; }
        idx_heap = 1;
    }

    /* Acquire 8-byte uniq64 buffer via g_child_tls_rec (16-byte child_rec units -> half the units!). */
    int uniq_tls = 0;
    size_t need_rec_units = ((size_t)total + 1u) / 2u;
    child_rec *uniq_raw = child_tls_acquire(&g_child_tls_rec, need_rec_units, &uniq_tls);
    if (!uniq_raw) {
        if (idx_heap) free(pb_idx);
        if (pbox_heap) free(pbox);
        return 0;
    }
    uint64_t *uniq64 = (uint64_t *)uniq_raw;

    /* O(n_pb + nb0) c0-bucket counts via difference array, then scatter 4-byte pbox indices. */
    int32_t *pb_diff = st->diff;
    uint32_t *pb_off = st->off;
    uint32_t *pb_cur = st->cur;
    uint32_t *uniq_off = st->uniq_off;
    memset(pb_diff, 0, (size_t)(nb0 + 1u) * sizeof(int32_t));
    for (int64_t p = 0; p < n_pb; p++) {
        uint32_t a = ((uint32_t)pbox[p].c0a ^ 0x80000000u) - umin0;
        uint32_t e = ((uint32_t)pbox[p].c0b ^ 0x80000000u) - umin0;
        pb_diff[a]++;
        pb_diff[e + 1u]--;
    }
    uint32_t acc = 0u;
    int32_t run = 0;
    for (uint32_t b = 0; b < nb0; b++) {
        pb_off[b] = acc;
        run += pb_diff[b];
        acc += (uint32_t)run;
    }
    pb_off[nb0] = acc;
    memcpy(pb_cur, pb_off, (size_t)nb0 * sizeof(uint32_t));
    for (int64_t p = 0; p < n_pb; p++) {
        uint32_t a = ((uint32_t)pbox[p].c0a ^ 0x80000000u) - umin0;
        uint32_t e = ((uint32_t)pbox[p].c0b ^ 0x80000000u) - umin0;
        for (uint32_t b = a; b <= e; b++) pb_idx[pb_cur[b]++] = (uint32_t)p;
    }

    /* Per-c0 L1d expand + timestamped hash dedup (first-parent-wins) + sort of unique keys only. */
    int64_t w = 0;
    uniq_off[0] = 0u;
    for (uint32_t b = 0; b < nb0; b++) {
        uint32_t p_lo = pb_off[b], p_hi = pb_off[b + 1u];
        uint32_t np_b = p_hi - p_lo;
        if (np_b == 0u) {
            uniq_off[b + 1u] = (uint32_t)w;
            continue;
        }
        if (np_b == 1u) {
            /* Single parent: zero duplicates, already in exact sorted (c1, c2) order! */
            const rect_pbox pb = pbox[pb_idx[p_lo]];
            const uint64_t po = (uint64_t)pb.par_off;
            const uint32_t u1a = ((uint32_t)pb.c1a ^ 0x80000000u) - umin1_g;
            const uint32_t u1b = ((uint32_t)pb.c1b ^ 0x80000000u) - umin1_g;
            const uint32_t u2a = ((uint32_t)pb.c2a ^ 0x80000000u) - umin2_g;
            const uint32_t u2b = ((uint32_t)pb.c2b ^ 0x80000000u) - umin2_g;
            for (uint32_t u1 = u1a; u1 <= u1b; u1++) {
                uint64_t base1 = ((uint64_t)u1 << 43) | po;
                for (uint32_t u2 = u2a; u2 <= u2b; u2++) {
                    uniq64[w++] = base1 | ((uint64_t)u2 << 22);
                }
            }
            uniq_off[b + 1u] = (uint32_t)w;
            continue;
        }

        int64_t bn_raw = 0;
        int32_t b_mn1 = INT32_MAX, b_mx1 = INT32_MIN, b_mn2 = INT32_MAX, b_mx2 = INT32_MIN;
        for (uint32_t q = p_lo; q < p_hi; q++) {
            const rect_pbox *pb = &pbox[pb_idx[q]];
            bn_raw += (int64_t)(pb->c1b - pb->c1a + 1) * (int64_t)(pb->c2b - pb->c2a + 1);
            if (pb->c1a < b_mn1) b_mn1 = pb->c1a;
            if (pb->c1b > b_mx1) b_mx1 = pb->c1b;
            if (pb->c2a < b_mn2) b_mn2 = pb->c2a;
            if (pb->c2b > b_mx2) b_mx2 = pb->c2b;
        }

        if (bn_raw <= 32) {
            uint64_t sbuf[32];
            int64_t k = 0;
            for (uint32_t q = p_lo; q < p_hi; q++) {
                const rect_pbox pb = pbox[pb_idx[q]];
                const uint64_t po = (uint64_t)pb.par_off;
                const uint32_t u1a = ((uint32_t)pb.c1a ^ 0x80000000u) - umin1_g;
                const uint32_t u1b = ((uint32_t)pb.c1b ^ 0x80000000u) - umin1_g;
                const uint32_t u2a = ((uint32_t)pb.c2a ^ 0x80000000u) - umin2_g;
                const uint32_t u2b = ((uint32_t)pb.c2b ^ 0x80000000u) - umin2_g;
                for (uint32_t u1 = u1a; u1 <= u1b; u1++) {
                    uint64_t base1 = ((uint64_t)u1 << 43) | po;
                    for (uint32_t u2 = u2a; u2 <= u2b; u2++) {
                        sbuf[k++] = base1 | ((uint64_t)u2 << 22);
                    }
                }
            }
            sort_u64_small(sbuf, k);
            uint64_t prev_c12 = ~0ull;
            for (int64_t j = 0; j < k; j++) {
                uint64_t kv = sbuf[j];
                uint64_t c12 = kv >> 22;
                if (c12 != prev_c12) {
                    prev_c12 = c12;
                    uniq64[w++] = kv;
                }
            }
            uniq_off[b + 1u] = (uint32_t)w;
            continue;
        }

        /* Direct L1d bitset + parent-grid dedup (ZERO hashing, ZERO sorting, self-clearing bm!):
         * covers dense 1D (nd==2, len2==1) and 2D (len1*len2 <= 65536) c0 buckets directly in lexicographic order. */
        const uint32_t u1_base = ((uint32_t)b_mn1 ^ 0x80000000u) - umin1_g;
        const uint32_t u2_base = ((uint32_t)b_mn2 ^ 0x80000000u) - umin2_g;
        const uint32_t len1 = (((uint32_t)b_mx1 ^ 0x80000000u) - ((uint32_t)b_mn1 ^ 0x80000000u)) + 1u;
        const uint32_t len2 = (((uint32_t)b_mx2 ^ 0x80000000u) - ((uint32_t)b_mn2 ^ 0x80000000u)) + 1u;
        const uint64_t area_b = (uint64_t)len1 * (uint64_t)len2;
        if (len2 == 1u && len1 <= 65536u && len1 <= (uint32_t)bn_raw * 8u) {
            const uint32_t n_words = (len1 + 63u) >> 6;
            if (rect_tls_ensure_bm(st, n_words, len1)) {
                uint64_t *bm = st->bm;
                uint32_t *pg = st->pgrid;
                const uint64_t u2_sh = (uint64_t)u2_base << 22;
                for (uint32_t q = p_lo; q < p_hi; q++) {
                    const rect_pbox pb = pbox[pb_idx[q]];
                    const uint32_t po = pb.par_off;
                    const uint32_t r1a = (uint32_t)(pb.c1a - b_mn1);
                    const uint32_t r1b = (uint32_t)(pb.c1b - b_mn1);
                    const uint32_t wa = r1a >> 6, wb = r1b >> 6;
                    for (uint32_t wi = wa; wi <= wb; wi++) {
                        uint32_t blo = (wi == wa) ? (r1a & 63u) : 0u;
                        uint32_t bhi = (wi == wb) ? (r1b & 63u) : 63u;
                        uint64_t rmask = ((~0ull) >> (63u - (bhi - blo))) << blo;
                        uint64_t nb = rmask & ~bm[wi];
                        if (nb) {
                            bm[wi] |= nb;
                            uint32_t *pgo = pg + ((size_t)wi << 6);
                            while (nb) {
                                uint32_t bit = (uint32_t)__builtin_ctzll(nb);
                                nb &= nb - 1ull;
                                pgo[bit] = po;
                            }
                        }
                    }
                }
                for (uint32_t wi = 0; wi < n_words; wi++) {
                    uint64_t bits = bm[wi];
                    if (!bits) continue;
                    bm[wi] = 0ull;
                    const uint32_t base_r1 = wi << 6;
                    const uint32_t *pgo = pg + base_r1;
                    while (bits) {
                        uint32_t bit = (uint32_t)__builtin_ctzll(bits);
                        bits &= bits - 1ull;
                        uint32_t u1 = u1_base + base_r1 + bit;
                        uniq64[w++] = ((uint64_t)u1 << 43) | u2_sh | (uint64_t)pgo[bit];
                    }
                }
                uniq_off[b + 1u] = (uint32_t)w;
                continue;
            }
        } else if (len2 <= 64u && area_b <= 65536ull && area_b <= (uint64_t)bn_raw * 8ull) {
            if (rect_tls_ensure_bm(st, len1, (size_t)area_b)) {
                uint64_t *bm = st->bm;
                uint32_t *pg = st->pgrid;
                for (uint32_t q = p_lo; q < p_hi; q++) {
                    const rect_pbox pb = pbox[pb_idx[q]];
                    const uint32_t po = pb.par_off;
                    const uint32_t r1a = (uint32_t)(pb.c1a - b_mn1);
                    const uint32_t r1b = (uint32_t)(pb.c1b - b_mn1);
                    const uint32_t r2a = (uint32_t)(pb.c2a - b_mn2);
                    const uint32_t r2b = (uint32_t)(pb.c2b - b_mn2);
                    const uint64_t rmask = ((~0ull) >> (63u - (r2b - r2a))) << r2a;
                    for (uint32_t r1 = r1a; r1 <= r1b; r1++) {
                        uint64_t nb = rmask & ~bm[r1];
                        if (nb) {
                            bm[r1] |= nb;
                            uint32_t *pgo = pg + (size_t)r1 * len2;
                            while (nb) {
                                uint32_t r2 = (uint32_t)__builtin_ctzll(nb);
                                nb &= nb - 1ull;
                                pgo[r2] = po;
                            }
                        }
                    }
                }
                for (uint32_t r1 = 0; r1 < len1; r1++) {
                    uint64_t bits = bm[r1];
                    if (!bits) continue;
                    bm[r1] = 0ull;
                    const uint64_t u1_sh = (uint64_t)(u1_base + r1) << 43;
                    const uint32_t *pgo = pg + (size_t)r1 * len2;
                    while (bits) {
                        uint32_t r2 = (uint32_t)__builtin_ctzll(bits);
                        bits &= bits - 1ull;
                        uniq64[w++] = u1_sh | ((uint64_t)(u2_base + r2) << 22) | (uint64_t)pgo[r2];
                    }
                }
                uniq_off[b + 1u] = (uint32_t)w;
                continue;
            }
        } else if (area_b <= 65536ull && area_b <= (uint64_t)bn_raw * 6ull) {
            const uint32_t row_words = (len2 + 63u) >> 6;
            const size_t n_words = (size_t)len1 * (size_t)row_words;
            if (rect_tls_ensure_bm(st, n_words, (size_t)area_b)) {
                uint64_t *bm = st->bm;
                uint32_t *pg = st->pgrid;
                for (uint32_t q = p_lo; q < p_hi; q++) {
                    const rect_pbox pb = pbox[pb_idx[q]];
                    const uint32_t po = pb.par_off;
                    const uint32_t r1a = (uint32_t)(pb.c1a - b_mn1);
                    const uint32_t r1b = (uint32_t)(pb.c1b - b_mn1);
                    const uint32_t r2a = (uint32_t)(pb.c2a - b_mn2);
                    const uint32_t r2b = (uint32_t)(pb.c2b - b_mn2);
                    const uint32_t wa = r2a >> 6, wb = r2b >> 6;
                    for (uint32_t r1 = r1a; r1 <= r1b; r1++) {
                        uint64_t *bmr = bm + (size_t)r1 * row_words;
                        uint32_t *pgo = pg + (size_t)r1 * len2;
                        for (uint32_t rw = wa; rw <= wb; rw++) {
                            uint32_t blo = (rw == wa) ? (r2a & 63u) : 0u;
                            uint32_t bhi = (rw == wb) ? (r2b & 63u) : 63u;
                            uint64_t rmask = ((~0ull) >> (63u - (bhi - blo))) << blo;
                            uint64_t nb = rmask & ~bmr[rw];
                            if (nb) {
                                bmr[rw] |= nb;
                                uint32_t *pgw = pgo + ((size_t)rw << 6);
                                while (nb) {
                                    uint32_t bit = (uint32_t)__builtin_ctzll(nb);
                                    nb &= nb - 1ull;
                                    pgw[bit] = po;
                                }
                            }
                        }
                    }
                }
                for (uint32_t r1 = 0; r1 < len1; r1++) {
                    uint64_t *bmr = bm + (size_t)r1 * row_words;
                    const uint64_t u1_sh = (uint64_t)(u1_base + r1) << 43;
                    const uint32_t *pgo = pg + (size_t)r1 * len2;
                    for (uint32_t rw = 0; rw < row_words; rw++) {
                        uint64_t bits = bmr[rw];
                        if (!bits) continue;
                        bmr[rw] = 0ull;
                        const uint32_t base_r2 = rw << 6;
                        const uint32_t *pgw = pgo + base_r2;
                        while (bits) {
                            uint32_t bit = (uint32_t)__builtin_ctzll(bits);
                            bits &= bits - 1ull;
                            uniq64[w++] = u1_sh | ((uint64_t)(u2_base + base_r2 + bit) << 22) | (uint64_t)pgw[bit];
                        }
                    }
                }
                uniq_off[b + 1u] = (uint32_t)w;
                continue;
            }
        }

        if (!rect_tls_ensure_kb(st, (size_t)bn_raw)) {
            if (!uniq_tls) free(uniq_raw);
            if (idx_heap) free(pb_idx);
            if (pbox_heap) free(pbox);
            return 0;
        }
        uint64_t *kb = st->kb;
        uint64_t *ktmp = st->ktmp;
        int64_t u_cnt = 0;

        /* Use L1d timestamped hash table dedup when table <= 1M entries (8 MiB), else direct emit + sort + dedup. */
        size_t ht_sz = 64u;
        while (ht_sz < (size_t)bn_raw * 2u && ht_sz <= (1u << 20)) ht_sz <<= 1;
        if (ht_sz <= (1u << 20) && (size_t)bn_raw * 2u <= ht_sz && rect_tls_ensure_ht(st, ht_sz)) {
            uint64_t *ht = st->ht;
            st->ht_gen++;
            if (st->ht_gen >= (1u << 22)) {
                memset(ht, 0, st->ht_cap * sizeof(uint64_t));
                st->ht_gen = 1u;
            }
            const uint64_t gen_u = (uint64_t)st->ht_gen;
            const uint64_t gen_hi = gen_u << 42;
            const uint32_t ht_mask = (uint32_t)(ht_sz - 1u);
            const unsigned ht_shift = 64u - (unsigned)__builtin_ctz((unsigned)ht_sz);
            for (uint32_t q = p_lo; q < p_hi; q++) {
                const rect_pbox pb = pbox[pb_idx[q]];
                const uint64_t po = (uint64_t)pb.par_off;
                const uint32_t u1a = ((uint32_t)pb.c1a ^ 0x80000000u) - umin1_g;
                const uint32_t u1b = ((uint32_t)pb.c1b ^ 0x80000000u) - umin1_g;
                const uint32_t u2a = ((uint32_t)pb.c2a ^ 0x80000000u) - umin2_g;
                const uint32_t u2b = ((uint32_t)pb.c2b ^ 0x80000000u) - umin2_g;
                for (uint32_t u1 = u1a; u1 <= u1b; u1++) {
                    const uint64_t u1_sh = (uint64_t)u1 << 21;
                    const uint64_t h1 = (uint64_t)u1 * 0x9E3779B97F4A7C15ull;
                    for (uint32_t u2 = u2a; u2 <= u2b; u2++) {
                        uint64_t c12 = u1_sh | (uint64_t)u2;
                        uint64_t entry = gen_hi | c12;
                        uint32_t h = (uint32_t)((h1 ^ ((uint64_t)u2 * 0xBF58476D1CE4E5B9ull)) >> ht_shift);
                        for (;;) {
                            uint64_t sl = ht[h];
                            if (sl == entry) goto rect_dup_hit;
                            if ((sl >> 42) != gen_u) {
                                ht[h] = entry;
                                kb[u_cnt++] = (c12 << 22) | po;
                                break;
                            }
                            h = (h + 1u) & ht_mask;
                        }
                    rect_dup_hit:;
                    }
                }
            }
            /* Sort ONLY the unique keys kb[0..u_cnt-1] (already 100% deduplicated!). */
            uint64_t *ks = kb;
            if (u_cnt <= 96) {
                sort_u64_small(ks, u_cnt);
            } else {
                uint64_t *kd = ktmp;
                uint32_t max2 = ((uint32_t)b_mx2 ^ 0x80000000u) - umin2_g;
                if (b_mn2 != b_mx2) {
                    if (u_cnt <= 65535) {
                        if (max2 < 2048u && max2 <= (uint32_t)u_cnt * 2u) {
                            radix11_u64(ks, kd, u_cnt, 22u, max2 + 1u);
                            uint64_t *sw = ks; ks = kd; kd = sw;
                        } else {
                            for (unsigned sh = 0; sh < 21 && (max2 >> sh) != 0u; sh += 8) {
                                uint32_t hi_b = max2 >> sh;
                                if (sh == 16u) radix5_u64(ks, kd, u_cnt, 22u + sh, hi_b + 1u);
                                else radix8_u64(ks, kd, u_cnt, 22u + sh, (hi_b < 255u) ? (hi_b + 1u) : 256u);
                                uint64_t *sw = ks; ks = kd; kd = sw;
                            }
                        }
                    } else {
                        if (max2 < 2048u) {
                            radix11_u64_u32(ks, kd, u_cnt, 22u, max2 + 1u);
                            uint64_t *sw = ks; ks = kd; kd = sw;
                        } else {
                            for (unsigned sh = 0; sh < 21 && (max2 >> sh) != 0u; sh += 8) {
                                uint32_t hi_b = max2 >> sh;
                                if (sh == 16u) radix5_u64_u32(ks, kd, u_cnt, 22u + sh, hi_b + 1u);
                                else radix8_u64_u32(ks, kd, u_cnt, 22u + sh, (hi_b < 255u) ? (hi_b + 1u) : 256u);
                                uint64_t *sw = ks; ks = kd; kd = sw;
                            }
                        }
                    }
                }
                uint32_t max1 = ((uint32_t)b_mx1 ^ 0x80000000u) - umin1_g;
                if (b_mn1 != b_mx1) {
                    if (u_cnt <= 65535) {
                        if (max1 < 2048u && max1 <= (uint32_t)u_cnt * 2u) {
                            radix11_u64(ks, kd, u_cnt, 43u, max1 + 1u);
                            uint64_t *sw = ks; ks = kd; kd = sw;
                        } else {
                            for (unsigned sh = 0; sh < 21 && (max1 >> sh) != 0u; sh += 8) {
                                uint32_t hi_b = max1 >> sh;
                                radix8_u64(ks, kd, u_cnt, 43u + sh, (hi_b < 255u) ? (hi_b + 1u) : 256u);
                                uint64_t *sw = ks; ks = kd; kd = sw;
                            }
                        }
                    } else {
                        if (max1 < 2048u) {
                            radix11_u64_u32(ks, kd, u_cnt, 43u, max1 + 1u);
                            uint64_t *sw = ks; ks = kd; kd = sw;
                        } else {
                            for (unsigned sh = 0; sh < 21 && (max1 >> sh) != 0u; sh += 8) {
                                uint32_t hi_b = max1 >> sh;
                                radix8_u64_u32(ks, kd, u_cnt, 43u + sh, (hi_b < 255u) ? (hi_b + 1u) : 256u);
                                uint64_t *sw = ks; ks = kd; kd = sw;
                            }
                        }
                    }
                }
            }
            memcpy(uniq64 + w, ks, (size_t)u_cnt * sizeof(uint64_t));
            w += u_cnt;
        } else {
            /* Very large single-c0 bucket fallback: emit raw keys, radix sort, dedup. */
            int64_t k = 0;
            for (uint32_t q = p_lo; q < p_hi; q++) {
                const rect_pbox pb = pbox[pb_idx[q]];
                const uint64_t po = (uint64_t)pb.par_off;
                const uint32_t u1a = ((uint32_t)pb.c1a ^ 0x80000000u) - umin1_g;
                const uint32_t u1b = ((uint32_t)pb.c1b ^ 0x80000000u) - umin1_g;
                const uint32_t u2a = ((uint32_t)pb.c2a ^ 0x80000000u) - umin2_g;
                const uint32_t u2b = ((uint32_t)pb.c2b ^ 0x80000000u) - umin2_g;
                for (uint32_t u1 = u1a; u1 <= u1b; u1++) {
                    uint64_t base1 = ((uint64_t)u1 << 43) | po;
                    for (uint32_t u2 = u2a; u2 <= u2b; u2++) {
                        kb[k++] = base1 | ((uint64_t)u2 << 22);
                    }
                }
            }
            uint64_t *ks = kb, *kd = ktmp;
            uint32_t max2 = ((uint32_t)b_mx2 ^ 0x80000000u) - umin2_g;
            if (b_mn2 != b_mx2) {
                for (unsigned sh = 0; sh < 21 && (max2 >> sh) != 0u; sh += 8) {
                    uint32_t hi_b = max2 >> sh;
                    if (sh == 16u) radix5_u64_u32(ks, kd, k, 22u + sh, hi_b + 1u);
                    else radix8_u64_u32(ks, kd, k, 22u + sh, (hi_b < 255u) ? (hi_b + 1u) : 256u);
                    uint64_t *sw = ks; ks = kd; kd = sw;
                }
            }
            uint32_t max1 = ((uint32_t)b_mx1 ^ 0x80000000u) - umin1_g;
            if (b_mn1 != b_mx1) {
                for (unsigned sh = 0; sh < 21 && (max1 >> sh) != 0u; sh += 8) {
                    uint32_t hi_b = max1 >> sh;
                    radix8_u64_u32(ks, kd, k, 43u + sh, (hi_b < 255u) ? (hi_b + 1u) : 256u);
                    uint64_t *sw = ks; ks = kd; kd = sw;
                }
            }
            uint64_t prev_c12 = ~0ull;
            for (int64_t j = 0; j < k; j++) {
                uint64_t kv = ks[j];
                uint64_t c12 = kv >> 22;
                if (c12 != prev_c12) {
                    prev_c12 = c12;
                    uniq64[w++] = kv;
                }
            }
        }
        uniq_off[b + 1u] = (uint32_t)w;
    }

    const int64_t m_uniq = w;
    vn_status s = vn_templates_alloc(arena, m_uniq, out);
    if (s != VN_OK) {
        if (!uniq_tls) free(uniq_raw);
        if (idx_heap) free(pb_idx);
        if (pbox_heap) free(pbox);
        *st_out = s;
        return 1;
    }

    /* Direct diagonal output fill: constant ol0 per c0 bucket, zero off-diagonal multiplies (bit-identical to scalar). */
    const double g00 = cb->gen[0][0], g11 = cb->gen[1][1], g22 = cb->gen[2][2];
    const double o0_s = o0 + g00 * s0;
    const double o1_s = o1 + g11 * s1;
    const double o2_s = o2 + g22 * s2;
    const uint32_t sid = cb->shift_id;
    int32_t *oc0 = out->c[0], *oc1 = out->c[1], *oc2 = out->c[2], *oc3 = out->c[3];
    double *ol0 = out->lam[0], *ol1 = out->lam[1], *ol2 = out->lam[2];
    int64_t *opar = out->parent;
    uint32_t *osid = out->shift_id;

    memset(oc3, 0, (size_t)m_uniq * sizeof(int32_t));
    for (int64_t m = 0; m < m_uniq; m++) osid[m] = sid;
#if VN_CH_AVX2
    const __m256d vg11 = _mm256_set1_pd(g11), vg22 = _mm256_set1_pd(g22);
    const __m256d vo1_s = _mm256_set1_pd(o1_s), vo2_s = _mm256_set1_pd(o2_s);
#endif
    for (uint32_t b = 0; b < nb0; b++) {
        int64_t w0 = (int64_t)uniq_off[b], w1 = (int64_t)uniq_off[b + 1u];
        if (w0 >= w1) continue;
        const int32_t c0 = (int32_t)((umin0 + b) ^ 0x80000000u);
        const double o0_c0 = o0_s + g00 * (double)c0;
        int64_t m = w0;
#if VN_CH_AVX2
        const __m128i vc0 = _mm_set1_epi32(c0);
        const __m256d vo0_c0 = _mm256_set1_pd(o0_c0);
        for (; m + 4 <= w1; m += 4) {
            uint64_t k0 = uniq64[m + 0], k1 = uniq64[m + 1], k2 = uniq64[m + 2], k3 = uniq64[m + 3];
            int32_t c1_0 = (int32_t)((umin1_g + (uint32_t)(k0 >> 43)) ^ 0x80000000u);
            int32_t c1_1 = (int32_t)((umin1_g + (uint32_t)(k1 >> 43)) ^ 0x80000000u);
            int32_t c1_2 = (int32_t)((umin1_g + (uint32_t)(k2 >> 43)) ^ 0x80000000u);
            int32_t c1_3 = (int32_t)((umin1_g + (uint32_t)(k3 >> 43)) ^ 0x80000000u);
            int32_t c2_0 = (int32_t)((umin2_g + (uint32_t)((k0 >> 22) & 0x1FFFFFu)) ^ 0x80000000u);
            int32_t c2_1 = (int32_t)((umin2_g + (uint32_t)((k1 >> 22) & 0x1FFFFFu)) ^ 0x80000000u);
            int32_t c2_2 = (int32_t)((umin2_g + (uint32_t)((k2 >> 22) & 0x1FFFFFu)) ^ 0x80000000u);
            int32_t c2_3 = (int32_t)((umin2_g + (uint32_t)((k3 >> 22) & 0x1FFFFFu)) ^ 0x80000000u);
            __m128i vc1 = _mm_setr_epi32(c1_0, c1_1, c1_2, c1_3);
            __m128i vc2 = _mm_setr_epi32(c2_0, c2_1, c2_2, c2_3);
            _mm_storeu_si128((__m128i *)(oc0 + m), vc0);
            _mm_storeu_si128((__m128i *)(oc1 + m), vc1);
            _mm_storeu_si128((__m128i *)(oc2 + m), vc2);
            __m256d dc1 = _mm256_cvtepi32_pd(vc1);
            __m256d dc2 = _mm256_cvtepi32_pd(vc2);
            _mm256_storeu_pd(ol0 + m, vo0_c0);
            _mm256_storeu_pd(ol1 + m, _mm256_add_pd(vo1_s, _mm256_mul_pd(vg11, dc1)));
            _mm256_storeu_pd(ol2 + m, _mm256_add_pd(vo2_s, _mm256_mul_pd(vg22, dc2)));
            opar[m + 0] = i0 + (int64_t)(k0 & 0x3FFFFFu);
            opar[m + 1] = i0 + (int64_t)(k1 & 0x3FFFFFu);
            opar[m + 2] = i0 + (int64_t)(k2 & 0x3FFFFFu);
            opar[m + 3] = i0 + (int64_t)(k3 & 0x3FFFFFu);
        }
#endif
        for (; m < w1; m++) {
            uint64_t kv = uniq64[m];
            int32_t c1 = (int32_t)((umin1_g + (uint32_t)(kv >> 43)) ^ 0x80000000u);
            int32_t c2 = (int32_t)((umin2_g + (uint32_t)((kv >> 22) & 0x1FFFFFu)) ^ 0x80000000u);
            oc0[m] = c0; oc1[m] = c1; oc2[m] = c2;
            ol0[m] = o0_c0;
            ol1[m] = o1_s + g11 * (double)c1;
            ol2[m] = o2_s + g22 * (double)c2;
            opar[m] = i0 + (int64_t)(kv & 0x3FFFFFu);
        }
    }

    out->n = m_uniq;
    if (!uniq_tls) free(uniq_raw);
    if (idx_heap) free(pb_idx);
    if (pbox_heap) free(pbox);
    vn_count(cnt, VN_U_CHILD, (uint64_t)total);
    if (cnt) cnt->ns[VN_P_CHILDREN] += vn__now_ns() - t0;
    *st_out = VN_OK;
    return 1;
}

static child_rec *child_tls_acquire(child_tls_buf *t, size_t need, int *used_tls) {
    if (need <= (1u << 21)) { /* cache up to 2M child_rec (32 MiB) per thread */
        if (t->cap < need) {
            size_t nc = t->cap ? t->cap : 4096u;
            while (nc < need) nc <<= 1;
            if (nc > (1u << 21)) nc = need;
            child_rec *p = (child_rec *)realloc(t->buf, nc * sizeof(child_rec));
            if (!p) { *used_tls = 0; return NULL; }
            t->buf = p;
            t->cap = nc;
        }
        *used_tls = 1;
        return t->buf;
    }
    *used_tls = 0;
    return (child_rec *)malloc(need * sizeof(child_rec));
}

static vn_status children_impl(const vn_stage_spec *cs, const vn_bank_tile *cb, const vn_stage_spec *ps,
                               const vn_survivors *P, int64_t i0, int64_t i1, const vn_box *box,
                               const vn_tile_geom *tile, vn_arena *arena, vn_templates *out, vn_counters *cnt,
                               int64_t *max_children) {
    if (!cs || !cb || !ps || !P || !arena || !out) return VN_EINVAL;
    if (i0 < 0 || i1 < i0 || i1 > P->t.n) return VN_EINVAL;
    if (i1 - i0 > (int64_t)UINT32_MAX) return VN_ERANGE;
    if (i1 > i0 && (!P->t.lam[0] || !P->t.lam[1] || !P->t.lam[2])) return VN_EINVAL;
    if (!(cb->gen[0][0] > 0)) return VN_EINVAL;
    if (vn_gpu_get_active_backend() == VN_BACKEND_GPU) {
        vn_status gst = vn_gpu_children_box(cs, cb, ps, P, i0, i1, box, tile, arena, out, cnt, max_children);
        if (gst != VN_ENOTIMPL && gst != VN_EBACKEND) return gst;
    }
    double t0 = vn__now_ns();
    child_ctx x;
    vn_status s = ctx_make(cs, cb, ps, &x);
    if (s != VN_OK) return s;
    if (box && tile) {
        if ((s = vn__region_make(cb, box, tile, 0, &x.r)) != VN_OK) return s;
        x.clip_region = 1;
        double ns[3] = {(double)x.r.nt[0] + cb->shift[0], (double)x.r.nt[1] + cb->shift[1],
                        (double)x.r.nt[2] + cb->shift[2]};
        double th0[3];
        for (int i = 0; i < 3; i++)
            th0[i] = x.r.O[i] + cb->gen[i][0] * ns[0] + cb->gen[i][1] * ns[1] + cb->gen[i][2] * ns[2];
        for (int hi_i = 0; hi_i < x.r.nhs; hi_i++) {
            const vn__hs *hs = &x.r.hs[hi_i];
            for (int d = 0; d < 3; d++)
                x.hs_a[hi_i][d] = hs->n[0] * cb->gen[0][d] + hs->n[1] * cb->gen[1][d] + hs->n[2] * cb->gen[2][d];
            x.hs_rhs[hi_i] = hs->b - (hs->n[0] * th0[0] + hs->n[1] * th0[1] + hs->n[2] * th0[2]);
        }
    }
    if (x.encl == VN_ENCL_RECT_WINDOW) {
        vn_status r_st = VN_OK;
        if (children_rect_fast(&x, cs, P, i0, i1, arena, out, cnt, max_children, t0, &r_st)) {
            return r_st;
        }
    }
    int64_t m_max = cs->bank.m_max, total = 0, mx = 0;
    int64_t np_span = i1 - i0;
    int32_t min_c[3] = {INT32_MAX, INT32_MAX, INT32_MAX};
    int32_t max_c[3] = {INT32_MIN, INT32_MIN, INT32_MIN};
    child_rec *rec = NULL, *tmp = NULL;
    int rec_tls = 0, tmp_tls = 0, single_pass_done = 0;

    /* Single-pass fast path when m_max > 0 bounds total <= np_span * m_max <= 2M:
     * eliminates the entire Pass-1 enumeration and vn__column_range calls (EXACT). */
    if (m_max > 0 && np_span > 0 && (uint64_t)np_span <= (uint64_t)(1u << 21) / (uint64_t)m_max) {
        int64_t cap = np_span * m_max;
        rec = child_tls_acquire(&g_child_tls_rec, (size_t)cap, &rec_tls);
        if (rec) {
            int cap_exceeded = 0;
            int64_t n = 0;
            for (int64_t i = i0; i < i1; i++) {
                if (P->flags && (P->flags[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) continue;
                double lam[3] = {P->t.lam[0][i], P->t.lam[1][i], P->t.lam[2][i]}, y[3];
                parent_coords(&x, lam, y);
                int64_t na = enum_parent(&x, y, cap_exceeded ? NULL : rec, cap, &cap_exceeded,
                                         (uint32_t)(i - i0), &n, min_c, max_c);
                if (na > mx) mx = na;
                if (na > m_max) cap_exceeded = 1;
            }
            if (max_children) *max_children = mx;
            if (mx > m_max) {
                if (!rec_tls) free(rec);
                return VN_ECONFORM;
            }
            total = n;
            single_pass_done = !cap_exceeded;
            if (!single_pass_done) {
                if (!rec_tls) free(rec);
                rec = NULL;
                rec_tls = 0;
            }
        }
    }

    size_t mark = vn_arena_mark(arena);
    int64_t n = total;
    if (!single_pass_done) {
        total = 0;
        mx = 0;
        /* pass 1: counts and conformance (O(1) per (c1, c2) column) */
        for (int64_t i = i0; i < i1; i++) {
            if (P->flags && (P->flags[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) continue;
            double lam[3] = {P->t.lam[0][i], P->t.lam[1][i], P->t.lam[2][i]}, y[3];
            parent_coords(&x, lam, y);
            int64_t nk = 0;
            int64_t na = enum_parent(&x, y, NULL, 0, NULL, 0u, &nk, NULL, NULL);
            if (na > mx) mx = na;
            total += nk;
        }
        if (max_children) *max_children = mx;
        if (m_max > 0 && mx > m_max) return VN_ECONFORM;
        if (total == 0) {
            if ((s = vn_templates_alloc(arena, 0, out)) != VN_OK) return s;
            out->n = 0;
            if (cnt) cnt->ns[VN_P_CHILDREN] += vn__now_ns() - t0;
            return VN_OK;
        }
        size_t nb = (size_t)total;
        rec = child_tls_acquire(&g_child_tls_rec, nb, &rec_tls);
        if (!rec) rec = vn_arena_alloc(arena, nb * sizeof *rec, 0);
        if (!rec) {
            vn_arena_release(arena, mark);
            return VN_ENOMEM;
        }
        n = 0;
        min_c[0] = min_c[1] = min_c[2] = INT32_MAX;
        max_c[0] = max_c[1] = max_c[2] = INT32_MIN;
        for (int64_t i = i0; i < i1; i++) {
            if (P->flags && (P->flags[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) continue;
            double lam[3] = {P->t.lam[0][i], P->t.lam[1][i], P->t.lam[2][i]}, y[3];
            parent_coords(&x, lam, y);
            enum_parent(&x, y, rec, total, NULL, (uint32_t)(i - i0), &n, min_c, max_c);
        }
    }

    if (n == 0) {
        if (!rec_tls && rec && single_pass_done) free(rec);
        if ((s = vn_templates_alloc(arena, 0, out)) != VN_OK) return s;
        out->n = 0;
        if (cnt) cnt->ns[VN_P_CHILDREN] += vn__now_ns() - t0;
        return VN_OK;
    }

    int rec_on_arena = (!rec_tls && !single_pass_done);
    int tmp_on_arena = 0;
    if (n > 64) {
        tmp = child_tls_acquire(&g_child_tls_tmp, (size_t)n, &tmp_tls);
        if (!tmp) {
            tmp = vn_arena_alloc(arena, (size_t)n * sizeof *tmp, 0);
            tmp_on_arena = 1;
        }
        if (!tmp) {
            if (!rec_tls && !rec_on_arena) free(rec);
            vn_arena_release(arena, mark);
            return VN_ENOMEM;
        }
    }

    int64_t m_uniq = 0;
    uint32_t packed_off[4097];
    uint32_t packed_nb0 = 0;
    int used_packed = 0;
    child_rec *uniq = NULL;
    if (tmp && sort_dedup_packed_u64(rec, tmp, n, min_c, max_c, np_span, packed_off, &packed_nb0, &m_uniq)) {
        used_packed = 1;
    } else {
        uniq = sort_dedup_rec(rec, tmp, n, min_c, max_c, np_span, &m_uniq);
    }

    /* If neither rec nor tmp lives on arena, release mark before allocating out so out sits cleanly at mark. */
    if (!rec_on_arena && !tmp_on_arena) {
        if ((s = vn_templates_alloc(arena, m_uniq, out)) != VN_OK) {
            if (!rec_tls) free(rec);
            if (!tmp_tls && tmp) free(tmp);
            return s;
        }
    } else {
        /* Fallback path where scratch came from arena: allocate out at current arena top (cannot release mark). */
        if ((s = vn_templates_alloc(arena, m_uniq, out)) != VN_OK) {
            if (!rec_tls && !rec_on_arena) free(rec);
            if (!tmp_tls && !tmp_on_arena && tmp) free(tmp);
            vn_arena_release(arena, mark);
            return s;
        }
    }

    const double s0 = cb->shift[0], s1 = cb->shift[1], s2 = cb->shift[2];
    const double o0 = cb->origin[0], o1 = cb->origin[1], o2 = cb->origin[2];
    const double g00 = cb->gen[0][0], g01 = cb->gen[0][1], g02 = cb->gen[0][2];
    const double g10 = cb->gen[1][0], g11 = cb->gen[1][1], g12 = cb->gen[1][2];
    const double g20 = cb->gen[2][0], g21 = cb->gen[2][1], g22 = cb->gen[2][2];
    const int upper_tri = (g10 == 0.0 && g20 == 0.0 && g21 == 0.0);
    const double o0_s = o0 + g00 * s0 + g01 * s1 + g02 * s2;
    const double o1_s = o1 + g11 * s1 + g12 * s2;
    const double o2_s = o2 + g22 * s2;
    const uint32_t sid = cb->shift_id;
    int32_t *oc0 = out->c[0], *oc1 = out->c[1], *oc2 = out->c[2], *oc3 = out->c[3];
    double *ol0 = out->lam[0], *ol1 = out->lam[1], *ol2 = out->lam[2];
    int64_t *opar = out->parent;
    uint32_t *osid = out->shift_id;
    if (used_packed) {
        const uint64_t *uniq64 = (const uint64_t *)rec;
        const uint32_t umin0 = (uint32_t)min_c[0] ^ 0x80000000u;
        const uint32_t umin1_g = (uint32_t)min_c[1] ^ 0x80000000u;
        const uint32_t umin2_g = (uint32_t)min_c[2] ^ 0x80000000u;
        memset(oc3, 0, (size_t)m_uniq * sizeof(int32_t));
        for (int64_t m = 0; m < m_uniq; m++) osid[m] = sid;
        if (upper_tri) {
#if VN_CH_AVX2
            const __m256d vg01 = _mm256_set1_pd(g01), vg02 = _mm256_set1_pd(g02);
            const __m256d vg11 = _mm256_set1_pd(g11), vg12 = _mm256_set1_pd(g12);
            const __m256d vg22 = _mm256_set1_pd(g22);
            const __m256d vo1_s = _mm256_set1_pd(o1_s), vo2_s = _mm256_set1_pd(o2_s);
#endif
            for (uint32_t b = 0; b < packed_nb0; b++) {
                int64_t w0 = (int64_t)packed_off[b], w1 = (int64_t)packed_off[b + 1u];
                if (w0 >= w1) continue;
                const int32_t c0 = (int32_t)((umin0 + b) ^ 0x80000000u);
                const double o0_c0 = o0_s + g00 * (double)c0;
                int64_t m = w0;
#if VN_CH_AVX2
                const __m128i vc0 = _mm_set1_epi32(c0);
                const __m256d vo0_c0 = _mm256_set1_pd(o0_c0);
                for (; m + 4 <= w1; m += 4) {
                    uint64_t k0 = uniq64[m + 0], k1 = uniq64[m + 1], k2 = uniq64[m + 2], k3 = uniq64[m + 3];
                    int32_t c1_0 = (int32_t)((umin1_g + (uint32_t)(k0 >> 43)) ^ 0x80000000u);
                    int32_t c1_1 = (int32_t)((umin1_g + (uint32_t)(k1 >> 43)) ^ 0x80000000u);
                    int32_t c1_2 = (int32_t)((umin1_g + (uint32_t)(k2 >> 43)) ^ 0x80000000u);
                    int32_t c1_3 = (int32_t)((umin1_g + (uint32_t)(k3 >> 43)) ^ 0x80000000u);
                    int32_t c2_0 = (int32_t)((umin2_g + (uint32_t)((k0 >> 22) & 0x1FFFFFu)) ^ 0x80000000u);
                    int32_t c2_1 = (int32_t)((umin2_g + (uint32_t)((k1 >> 22) & 0x1FFFFFu)) ^ 0x80000000u);
                    int32_t c2_2 = (int32_t)((umin2_g + (uint32_t)((k2 >> 22) & 0x1FFFFFu)) ^ 0x80000000u);
                    int32_t c2_3 = (int32_t)((umin2_g + (uint32_t)((k3 >> 22) & 0x1FFFFFu)) ^ 0x80000000u);
                    __m128i vc1 = _mm_setr_epi32(c1_0, c1_1, c1_2, c1_3);
                    __m128i vc2 = _mm_setr_epi32(c2_0, c2_1, c2_2, c2_3);
                    _mm_storeu_si128((__m128i *)(oc0 + m), vc0);
                    _mm_storeu_si128((__m128i *)(oc1 + m), vc1);
                    _mm_storeu_si128((__m128i *)(oc2 + m), vc2);
                    __m256d dc1 = _mm256_cvtepi32_pd(vc1);
                    __m256d dc2 = _mm256_cvtepi32_pd(vc2);
                    /* Separate mul/add (no FMA) to stay bit-identical to scalar & GPU. */
                    _mm256_storeu_pd(ol0 + m, _mm256_add_pd(_mm256_add_pd(vo0_c0, _mm256_mul_pd(vg01, dc1)), _mm256_mul_pd(vg02, dc2)));
                    _mm256_storeu_pd(ol1 + m, _mm256_add_pd(_mm256_add_pd(vo1_s, _mm256_mul_pd(vg11, dc1)), _mm256_mul_pd(vg12, dc2)));
                    _mm256_storeu_pd(ol2 + m, _mm256_add_pd(vo2_s, _mm256_mul_pd(vg22, dc2)));
                    opar[m + 0] = i0 + (int64_t)(k0 & 0x3FFFFFu);
                    opar[m + 1] = i0 + (int64_t)(k1 & 0x3FFFFFu);
                    opar[m + 2] = i0 + (int64_t)(k2 & 0x3FFFFFu);
                    opar[m + 3] = i0 + (int64_t)(k3 & 0x3FFFFFu);
                }
#endif
                for (; m < w1; m++) {
                    uint64_t kv = uniq64[m];
                    int32_t c1 = (int32_t)((umin1_g + (uint32_t)(kv >> 43)) ^ 0x80000000u);
                    int32_t c2 = (int32_t)((umin2_g + (uint32_t)((kv >> 22) & 0x1FFFFFu)) ^ 0x80000000u);
                    double dc1 = (double)c1, dc2 = (double)c2;
                    oc0[m] = c0; oc1[m] = c1; oc2[m] = c2;
                    ol0[m] = o0_c0 + g01 * dc1 + g02 * dc2;
                    ol1[m] = o1_s + g11 * dc1 + g12 * dc2;
                    ol2[m] = o2_s + g22 * dc2;
                    opar[m] = i0 + (int64_t)(kv & 0x3FFFFFu);
                }
            }
        } else {
            for (uint32_t b = 0; b < packed_nb0; b++) {
                int64_t w0 = (int64_t)packed_off[b], w1 = (int64_t)packed_off[b + 1u];
                const int32_t c0 = (int32_t)((umin0 + b) ^ 0x80000000u);
                const double cc0 = (double)c0 + s0;
                for (int64_t m = w0; m < w1; m++) {
                    uint64_t kv = uniq64[m];
                    int32_t c1 = (int32_t)((umin1_g + (uint32_t)(kv >> 43)) ^ 0x80000000u);
                    int32_t c2 = (int32_t)((umin2_g + (uint32_t)((kv >> 22) & 0x1FFFFFu)) ^ 0x80000000u);
                    double cc1 = (double)c1 + s1, cc2 = (double)c2 + s2;
                    oc0[m] = c0; oc1[m] = c1; oc2[m] = c2;
                    ol0[m] = o0 + g00 * cc0 + g01 * cc1 + g02 * cc2;
                    ol1[m] = o1 + g10 * cc0 + g11 * cc1 + g12 * cc2;
                    ol2[m] = o2 + g20 * cc0 + g21 * cc1 + g22 * cc2;
                    opar[m] = i0 + (int64_t)(kv & 0x3FFFFFu);
                }
            }
        }
    } else if (upper_tri) {
        for (int64_t m = 0; m < m_uniq; m++) {
            int32_t c0 = uniq[m].c0, c1 = uniq[m].c1, c2 = uniq[m].c2;
            double dc0 = (double)c0, dc1 = (double)c1, dc2 = (double)c2;
            oc0[m] = c0; oc1[m] = c1; oc2[m] = c2; oc3[m] = 0;
            ol0[m] = o0_s + g00 * dc0 + g01 * dc1 + g02 * dc2;
            ol1[m] = o1_s + g11 * dc1 + g12 * dc2;
            ol2[m] = o2_s + g22 * dc2;
            opar[m] = i0 + (int64_t)uniq[m].par_off;
            osid[m] = sid;
        }
    } else {
        for (int64_t m = 0; m < m_uniq; m++) {
            int32_t c0 = uniq[m].c0, c1 = uniq[m].c1, c2 = uniq[m].c2;
            double cc0 = (double)c0 + s0, cc1 = (double)c1 + s1, cc2 = (double)c2 + s2;
            oc0[m] = c0; oc1[m] = c1; oc2[m] = c2; oc3[m] = 0;
            ol0[m] = o0 + g00 * cc0 + g01 * cc1 + g02 * cc2;
            ol1[m] = o1 + g10 * cc0 + g11 * cc1 + g12 * cc2;
            ol2[m] = o2 + g20 * cc0 + g21 * cc1 + g22 * cc2;
            opar[m] = i0 + (int64_t)uniq[m].par_off;
            osid[m] = sid;
        }
    }
    out->n = m_uniq;
    if (!rec_tls && !rec_on_arena) free(rec);
    if (!tmp_tls && !tmp_on_arena && tmp) free(tmp);
    vn_count(cnt, VN_U_CHILD, (uint64_t)n);
    if (cnt) cnt->ns[VN_P_CHILDREN] += vn__now_ns() - t0;
    return VN_OK;
}

vn_status vn_children(const vn_stage_spec *child_stage, const vn_bank_tile *child_bank, const vn_stage_spec *parent_stage,
                      const vn_survivors *parents, int64_t i0, int64_t i1, vn_arena *arena, vn_templates *out,
                      vn_counters *cnt) {
    return children_impl(child_stage, child_bank, parent_stage, parents, i0, i1, NULL, NULL, arena, out, cnt, NULL);
}

vn_status vn_children_box(const vn_stage_spec *child_stage, const vn_bank_tile *child_bank,
                          const vn_stage_spec *parent_stage, const vn_survivors *parents, int64_t i0, int64_t i1,
                          const vn_box *box, const vn_tile_geom *tile, vn_arena *arena, vn_templates *out,
                          vn_counters *cnt, int64_t *max_children) {
    if (!box || !tile) return VN_EINVAL;
    return children_impl(child_stage, child_bank, parent_stage, parents, i0, i1, box, tile, arena, out, cnt,
                         max_children);
}

/* SHARED1 (bank_internal.h): the fast path's membership rule, exported for the executor's shared stage. */
int vn__children_rect_geom(const vn_stage_spec *cs, const vn_bank_tile *cb, const vn_stage_spec *ps,
                           const vn_box *box, const vn_tile_geom *tile, vn__rect_children_geom *g) {
    if (!cs || !cb || !ps || !g || !box || !tile) return 0;
    memset(g, 0, sizeof *g);
    if (cs->bank.enclosure != VN_ENCL_RECT_WINDOW || vn__is_parity(cb->kind)) return 0;
    if (cb->gen[0][1] != 0.0 || cb->gen[0][2] != 0.0 || cb->gen[1][0] != 0.0 ||
        cb->gen[1][2] != 0.0 || cb->gen[2][0] != 0.0 || cb->gen[2][1] != 0.0) return 0;
    child_ctx x;
    if (ctx_make(cs, cb, ps, &x) != VN_OK) return 0;
    if (!(cb->gen[0][0] > 0.0) || (x.nd >= 2 && !(cb->gen[1][1] > 0.0)) || (x.nd >= 3 && !(cb->gen[2][2] > 0.0)))
        return 0;
    if (vn__region_make(cb, box, tile, 0, &x.r) != VN_OK) return 0;
    x.clip_region = 1;
    if (!rect_clip_box_exact(&x, g->g_lo, g->g_hi)) return 0;
    g->nd = x.nd;
    g->u_cnt = 1;
    for (int d = 0; d < 3; d++) {
        int act = d < x.nd;
        g->wlo[d] = act ? x.wlo[d] : 0;
        g->whi[d] = act ? x.whi[d] : 0;
        g->o[d] = cb->origin[d];
        g->s[d] = cb->shift[d];
        g->ig[d] = act ? x.inv_g[d] : 0.0;
        g->g[d] = cb->gen[d][d];
        g->u_cnt *= (int64_t)(g->whi[d] - g->wlo[d] + 1);
    }
    return 1;
}
