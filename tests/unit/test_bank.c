/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Bank unit tests: realise (I100 stage-0 geometry), covering radius and offset law (1e6 shifts, A3* exact mismatch
 * CDF, KS of the nested fftgrid offset), tile partition (every padded-box point in exactly one tile, counts add up),
 * lineage self-test (noise-free injections: the stage chain of rule templates is always enumerated by vn_children_box),
 * mean children = twin expectation, m_max conformance, rect_window, declared parents, NULL safety. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "vernier.h"
#include "../../src/bank/vn_bank_x.h"

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static int fails = 0;
#define CHECK(c)                                                                                                       \
    do {                                                                                                               \
        if (!(c)) {                                                                                                    \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #c);                                               \
            fails++;                                                                                                   \
        }                                                                                                              \
    } while (0)

/* ------------------------------------------------------------------------------------------------ fixtures */
static vn_box i100_box(double f0, double f1) {
    vn_box b;
    memset(&b, 0, sizeof b);
    b.ref_time_gps = 1371567618.0;
    b.f[0] = f0;
    b.f[1] = f1;
    b.fd_rule = VN_FD_AGE;
    b.tau_s = 10414000000.0;
    b.fdd_rule = VN_FDD_AGE;
    b.fdd_k_hi = 5.0;
    b.rect_at_fmax = 1;
    b.pad_r2 = 1;
    return b;
}

static vn_tile_geom whole_tile(const vn_box *b) {
    vn_tile_geom t;
    memset(&t, 0, sizeof t);
    double lo1 = b->fd_rule == VN_FD_AGE ? -b->f[1] / b->tau_s : b->fd[0];
    double hi1 = b->fd_rule == VN_FD_AGE ? 0.0 : b->fd[1];
    double lo2 = b->fdd_rule == VN_FDD_AGE ? 0.0 : b->fdd[0];
    double hi2 = b->fdd_rule == VN_FDD_AGE ? b->fdd_k_hi * b->f[1] / (b->tau_s * b->tau_s) : b->fdd[1];
    t.f[0] = b->f[0];
    t.f[1] = b->f[1];
    t.fd[0] = lo1;
    t.fd[1] = hi1;
    t.fdd[0] = lo2;
    t.fdd[1] = hi2;
    t.f_c = 0.5 * (t.f[0] + t.f[1]);
    t.fd_c = 0.5 * (lo1 + hi1);
    t.fdd_c = 0.5 * (lo2 + hi2);
    return t;
}

static vn_tile_geom sub_tile(const vn_tile_geom *w, int i, int ni, int j, int nj) {
    vn_tile_geom t = *w;
    double df = (w->f[1] - w->f[0]) / ni, dd = (w->fd[1] - w->fd[0]) / nj;
    t.f[0] = i == 0 ? w->f[0] : w->f[0] + df * i;
    t.f[1] = i == ni - 1 ? w->f[1] : w->f[0] + df * (i + 1);
    t.fd[0] = j == 0 ? w->fd[0] : w->fd[0] + dd * j;
    t.fd[1] = j == nj - 1 ? w->fd[1] : w->fd[0] + dd * (j + 1);
    t.f_c = 0.5 * (t.f[0] + t.f[1]);
    t.fd_c = 0.5 * (t.fd[0] + t.fd[1]);
    t.id = i * nj + j;
    return t;
}

static vn_stage_spec stage_lat(int k, double T, double L, int N, vn_bank_kind kind, vn_bank_kind lat, vn_metric_kind m,
                               double mu) {
    vn_stage_spec s;
    memset(&s, 0, sizeof s);
    s.k = k;
    s.T = T;
    s.L = L;
    s.N = N;
    s.bank.kind = kind;
    s.bank.lattice = lat;
    s.bank.metric = m;
    s.bank.mu = mu;
    s.bank.shift = VN_SHIFT_UNIFORM_CELL;
    s.bank.rng_stream = (uint32_t)k;
    if (kind == VN_BANK_CHILDREN) s.bank.enclosure = VN_ENCL_MINKOWSKI_ELLIPSOID;
    return s;
}

/* c-space covering quadratic (diagonal) */
static void cdiag(const vn_bank_tile *b, double C[3]) {
    if (b->kind == VN_BANK_A3STAR) {
        C[0] = C[1] = C[2] = 0.8;
    } else if (b->kind == VN_BANK_A2STAR) {
        C[0] = 0.75;
        C[1] = 2.25;
        C[2] = 0;
    } else {
        int nd = 0;
        for (int d = 0; d < 3; d++) nd += b->gen[d][d] != 0;
        for (int d = 0; d < 3; d++) C[d] = b->gen[d][d] != 0 ? 4.0 / nd : 0;
    }
}

/* continuous c coordinates of lam (back substitution) */
static void cont_c(const vn_bank_tile *b, const double lam[3], double y[3]) {
    double r[3] = {lam[0] - b->origin[0], lam[1] - b->origin[1], lam[2] - b->origin[2]};
    y[2] = b->gen[2][2] != 0 ? r[2] / b->gen[2][2] - b->shift[2] : 0;
    y[1] = b->gen[1][1] != 0 ? (r[1] - b->gen[1][2] * (y[2] + b->shift[2])) / b->gen[1][1] - b->shift[1] : 0;
    y[0] = (r[0] - b->gen[0][1] * (y[1] + b->shift[1]) - b->gen[0][2] * (y[2] + b->shift[2])) / b->gen[0][0] - b->shift[0];
}

/* rule template: nearest lattice point in the c-space covering metric; returns q = x^T C x */
static double nearest(const vn_bank_tile *b, const double y[3], int32_t c[3]) {
    double C[3];
    cdiag(b, C);
    int par = b->kind == VN_BANK_A3STAR || b->kind == VN_BANK_A2STAR;
    double best = INFINITY;
    int64_t r[3];
    for (int d = 0; d < 3; d++) r[d] = (int64_t)floor(y[d] + 0.5);
    int w = par ? 2 : 1;
    for (int64_t i = r[0] - w; i <= r[0] + w; i++)
        for (int64_t j = (C[1] ? r[1] - w : 0); j <= (C[1] ? r[1] + w : 0); j++)
            for (int64_t k = (C[2] ? r[2] - w : 0); k <= (C[2] ? r[2] + w : 0); k++) {
                if (b->kind == VN_BANK_A3STAR && (((i ^ j) & 1) || ((j ^ k) & 1))) continue;
                if (b->kind == VN_BANK_A2STAR && ((i ^ j) & 1)) continue;
                double x0 = y[0] - i, x1 = y[1] - j, x2 = y[2] - k, q;
                if (par)
                    q = C[0] * x0 * x0 + C[1] * x1 * x1 + C[2] * x2 * x2;
                else /* rectangular: rounding cell, report the ellipsoid value of the rounded point */
                    q = (fabs(x0) <= 0.5 && fabs(x1) <= 0.5 && fabs(x2) <= 0.5) ? C[0] * x0 * x0 + C[1] * x1 * x1 + C[2] * x2 * x2 : INFINITY;
                if (q < best) {
                    best = q;
                    c[0] = (int32_t)i;
                    c[1] = (int32_t)j;
                    c[2] = (int32_t)k;
                }
            }
    return best;
}

static int cmp_d(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double ks_uniform(double *u, int n) {
    qsort(u, (size_t)n, sizeof *u, cmp_d);
    double D = 0;
    for (int i = 0; i < n; i++) {
        double a = fabs(u[i] - (double)i / n), b = fabs((double)(i + 1) / n - u[i]);
        if (a > D) D = a;
        if (b > D) D = b;
    }
    return D;
}

/* draws per offset law: 1e6 with VN_TEST_FULL=1 (KS on 1e6 draws), 1e5 in make test */
static int n_draws(void) {
    const char *e = getenv("VN_TEST_FULL");
    return (e && e[0] == '1') ? 1000000 : 100000;
}

/* R1 geometry (ABI 3: fields of vn_bank_spec filled by the plan decoder); the tests set it through this helper */
typedef struct {
    double f_bin_hz, step[VN_NPHYS], t_centre, nest_cell[VN_NPHYS];
} bank_geom;

static vn_status realise_g(const vn_stage_spec *st, const vn_box *box, const vn_tile_geom *tile,
                           const vn_rng_stream *rng, const bank_geom *g, vn_bank_tile *out) {
    if (!st) return vn_bank_realise(st, box, tile, rng, out);
    vn_stage_spec s = *st;
    bank_geom z;
    memset(&z, 0, sizeof z);
    if (!g) g = &z;
    s.bank.f_bin_hz = g->f_bin_hz;
    s.bank.t_centre = g->t_centre;
    for (int d = 0; d < VN_NPHYS; d++) {
        s.bank.step[d] = g->step[d];
        s.bank.nest_cell[d] = g->nest_cell[d];
    }
    return vn_bank_realise(&s, box, tile, rng, out);
}

/* ------------------------------------------------------------------------------------------------ tests */
static void test_realise_i100(void) {
    vn_box box = i100_box(200.0, 200.1);
    vn_tile_geom t = whole_tile(&box);
    vn_stage_spec s0 = stage_lat(0, 129600.0, 3110400.0, 24, VN_BANK_A3STAR, VN_BANK_A3STAR, VN_METRIC_SEMI, 0.3);
    s0.bank.contraction = 0.915;
    vn_rng_stream rng = vn_rng_stream_make(1, 0, VN_RNG_TILE_BOX, VN_RNG_BANK_SHIFT, 0);
    vn_bank_tile b, bc;
    bank_geom g;
    memset(&g, 0, sizeof g);
    g.f_bin_hz = 1.0 / (2.0 * 129600.0);
    CHECK(realise_g(&s0, &box, &t, &rng, &g, &b) == VN_OK);
    CHECK(b.kind == VN_BANK_A3STAR && b.ndim == 3);
    CHECK(2.0 * b.gen[0][0] == 1.0 * g.f_bin_hz); /* q0 = 1 bin: exact integer stride */
    CHECK(vn_bank_realise(&s0, &box, &t, &rng, &bc) == VN_OK);
    CHECK(bc.gen[0][0] < b.gen[0][0]); /* 0.915 contracts more than the 1-bin stride (kappa 0.926) */
    int64_t n = 0, nc = 0;
    CHECK(vn_bank_count(&b, &box, &t, &n) == VN_OK);
    CHECK(vn_bank_count(&bc, &box, &t, &nc) == VN_OK);
    printf("I100 stage-0 bank, 0.1 Hz box: %lld templates (integer stride 1 bin), %lld (contraction 0.915)\n",
           (long long)n, (long long)nc);
    CHECK(n > 4e8 && n < 5e8);
    /* errors */
    vn_stage_spec bad = s0;
    bad.bank.mu = 0;
    CHECK(vn_bank_realise(&bad, &box, &t, &rng, &bc) == VN_EINVAL);
    bad = s0;
    bad.bank.contraction = 0;
    bad.bank.f_stride_q0 = 1;
    CHECK(vn_bank_realise(&bad, &box, &t, &rng, &bc) == VN_EINVAL);
    bad.bank.f_stride_q0 = 3; /* 3 bins > lattice step: expansion */
    CHECK(realise_g(&bad, &box, &t, &rng, &g, &bc) == VN_EINVAL);
    vn_stage_spec fg = s0;
    fg.bank.kind = VN_BANK_FFTGRID;
    CHECK(vn_bank_realise(&fg, &box, &t, &rng, &bc) == VN_EINVAL); /* needs steps */
    CHECK(vn_bank_realise(&s0, &box, &t, NULL, &bc) == VN_EINVAL); /* shift without rng */
}

/* covering radius + offset law over 1e6 shifts for a fixed source */
static void offset_law(const char *name, vn_stage_spec *st, const bank_geom *g, int nd_expect) {
    vn_box box = i100_box(200.0, 200.001);
    vn_tile_geom t = whole_tile(&box);
    const int n = n_draws();
    double lam[3] = {3.3e-4, -1.1e-9, 1.7e-18 - t.fdd_c};
    double *u[3];
    for (int d = 0; d < 3; d++) u[d] = malloc(sizeof(double) * n);
    double qmax = 0;
    int64_t cnt[3] = {0, 0, 0};
    double tq[3] = {0.2, 0.4, 0.6};
    vn_bank_tile b;
    for (int i = 0; i < n; i++) {
        vn_rng_stream rng = vn_rng_stream_make(1000 + (uint64_t)i, (uint32_t)st->k, VN_RNG_TILE_BOX,
                                               VN_RNG_BANK_SHIFT, 0);
        if (realise_g(st, &box, &t, &rng, g, &b) != VN_OK) {
            CHECK(0);
            break;
        }
        double y[3];
        int32_t c[3];
        cont_c(&b, lam, y);
        double q = nearest(&b, y, c);
        if (q > qmax) qmax = q;
        for (int k = 0; k < 3; k++) cnt[k] += q <= tq[k];
        double per = (b.kind == VN_BANK_A3STAR || b.kind == VN_BANK_A2STAR) ? 2.0 : 1.0;
        for (int d = 0; d < 3; d++) {
            double v = y[d] / per;
            u[d][i] = v - floor(v);
        }
    }
    CHECK(b.ndim == nd_expect);
    double crit = 1.95 / sqrt((double)n); /* KS 0.1 % */
    printf("%-22s covering: max x^T C x = %.9f;", name, qmax);
    CHECK(qmax <= 1.0 + 1e-9);
    for (int d = 0; d < nd_expect; d++) {
        double D = ks_uniform(u[d], n);
        printf(" KS_%d = %.2e", d, D);
        CHECK(D < crit);
    }
    if (b.kind == VN_BANK_A3STAR) { /* exact mismatch CDF while the ball is inside the Voronoi cell (t <= 3/5) */
        for (int k = 0; k < 3; k++) {
            double p = 4.0 * M_PI / 3.0 * pow(1.25 * tq[k], 1.5) / 4.0, ph = (double)cnt[k] / n;
            double z = (ph - p) / sqrt(p * (1 - p) / n);
            printf(" P(m<=%.1f)=%.5f/%.5f", tq[k], ph, p);
            CHECK(fabs(z) < 5.0);
        }
    }
    if (b.kind == VN_BANK_A2STAR) { /* hex: ball inside the cell for t <= 3/4 */
        for (int k = 0; k < 3; k++) {
            double p = M_PI * (tq[k] * sqrt(4.0 / 3.0 * 4.0 / 9.0)) / 2.0, ph = (double)cnt[k] / n;
            double z = (ph - p) / sqrt(p * (1 - p) / n);
            printf(" P(m<=%.1f)=%.5f/%.5f", tq[k], ph, p);
            CHECK(fabs(z) < 5.0);
        }
    }
    printf("\n");
    for (int d = 0; d < 3; d++) free(u[d]);
}

static void test_offsets(void) {
    bank_geom g;
    memset(&g, 0, sizeof g);
    vn_stage_spec a3 = stage_lat(0, 129600.0, 3110400.0, 24, VN_BANK_A3STAR, VN_BANK_A3STAR, VN_METRIC_SEMI, 0.3);
    offset_law("a3star semi", &a3, &g, 3);
    vn_stage_spec a3c = a3;
    a3c.bank.contraction = 0.915;
    offset_law("a3star semi kappa", &a3c, &g, 3);
    vn_stage_spec a2 = stage_lat(0, 864000.0, 864000.0, 1, VN_BANK_A2STAR, VN_BANK_A2STAR, VN_METRIC_COH, 0.3);
    offset_law("a2star coh", &a2, &g, 2);
    vn_stage_spec fgs = a3;
    fgs.bank.kind = VN_BANK_FFTGRID;
    g.step[0] = 1.0 / 7200.0;
    g.step[1] = 2e-11;
    g.step[2] = 1e-18;
    offset_law("fftgrid", &fgs, &g, 3);
    vn_stage_spec rf = fgs;
    rf.bank.kind = VN_BANK_RECT_FMEAN;
    offset_law("rect_fmean", &rf, &g, 3);
    /* nested fd grids (Q14 3b / R8Shifts grid_offset_uniform_nested): coarse D0 = 4 D1, one shared draw u ~ U[0,1):
     * coarse shift u D0; fine shift (nest_cell D0) u D0: coarse points are fine points and the fine offset is uniform */
    vn_box box = i100_box(200.0, 200.001);
    vn_tile_geom t = whole_tile(&box);
    vn_stage_spec fine = fgs;
    fine.bank.shift = VN_SHIFT_NESTED;
    bank_geom gc = g, gf = g;
    gf.step[1] = g.step[1] / 4.0;
    gf.nest_cell[1] = g.step[1];
    const int n = n_draws();
    double *u = malloc(sizeof(double) * n);
    int nested_ok = 1;
    for (int i = 0; i < n; i++) {
        vn_rng_stream rng = vn_rng_stream_make(77 + (uint64_t)i, 0, VN_RNG_TILE_BOX, VN_RNG_BANK_SHIFT, 0);
        vn_bank_tile bc, bf;
        vn_stage_spec coarse = fgs;
        if (realise_g(&coarse, &box, &t, &rng, &gc, &bc) != VN_OK ||
            realise_g(&fine, &box, &t, &rng, &gf, &bf) != VN_OK) {
            nested_ok = 0;
            break;
        }
        /* coarse point c1 = 0 is a fine point: fine continuous coordinate is an integer */
        double y = (bc.origin[1] + bc.gen[1][1] * (0 + bc.shift[1]) - bf.origin[1]) / bf.gen[1][1] - bf.shift[1];
        if (fabs(y - floor(y + 0.5)) > 1e-6) nested_ok = 0;
        double v = (1.3e-9 - bf.origin[1]) / bf.gen[1][1] - bf.shift[1];
        u[i] = v - floor(v);
    }
    double D = ks_uniform(u, n);
    printf("nested fftgrid fd (D0 = 4 D1): coarse grid inside fine grid: %s; fine offset KS = %.2e\n",
           nested_ok ? "yes" : "NO", D);
    CHECK(nested_ok);
    CHECK(D < 1.95 / sqrt((double)n));
    free(u);
}

/* every padded-box point in exactly one tile; tile counts add up */
static void test_partition(vn_box box, const char *name, int every) {
    vn_tile_geom w = whole_tile(&box);
    vn_stage_spec s0 = stage_lat(0, 129600.0, 3110400.0, 24, VN_BANK_A3STAR, VN_BANK_A3STAR, VN_METRIC_SEMI, 0.3);
    bank_geom g;
    memset(&g, 0, sizeof g);
    g.f_bin_hz = 1.0 / (2.0 * 129600.0);
    s0.bank.contraction = 0.915;
    vn_rng_stream rng = vn_rng_stream_make(5, 0, VN_RNG_TILE_BOX, VN_RNG_BANK_SHIFT, 0);
    vn_bank_tile bw, bt[6];
    vn_tile_geom tt[6];
    CHECK(realise_g(&s0, &box, &w, &rng, &g, &bw) == VN_OK);
    int64_t nw = 0, sum = 0;
    CHECK(vn_bank_count(&bw, &box, &w, &nw) == VN_OK);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 2; j++) {
            int k = i * 2 + j;
            tt[k] = sub_tile(&w, i, 3, j, 2);
            CHECK(realise_g(&s0, &box, &tt[k], &rng, &g, &bt[k]) == VN_OK);
            int64_t n = 0;
            CHECK(vn_bank_count(&bt[k], &box, &tt[k], &n) == VN_OK);
            sum += n;
        }
    /* enumerate the whole-box bank by columns and check each point's tile multiplicity */
    int64_t seen = 0, bad = 0;
    for (int32_t c2 = bw.lo[2]; c2 < bw.hi[2]; c2++)
        for (int32_t c1 = bw.lo[1]; c1 < bw.hi[1]; c1++) {
            int32_t cr[3] = {c1, c2, 0}, l, h, st;
            CHECK(vn_bank_column(&bw, &box, &w, cr, &l, &h, &st) == VN_OK);
            for (int32_t c0 = l; c0 <= h; c0 += st) {
                seen++;
                if (seen % every != 0) continue; /* sampled points */
                double lam[3], cc[3] = {c0 + bw.shift[0], c1 + bw.shift[1], c2 + bw.shift[2]};
                for (int d = 0; d < 3; d++)
                    lam[d] = bw.origin[d] + bw.gen[d][0] * cc[0] + bw.gen[d][1] * cc[1] + bw.gen[d][2] * cc[2];
                int32_t cw[4] = {c0, c1, c2, 0};
                CHECK(vn_bank_contains(&bw, &box, &w, cw, 1));
                int mult = 0;
                for (int k = 0; k < 6; k++) {
                    double th[3] = {lam[0] + w.f_c - tt[k].f_c, lam[1] + w.fd_c - tt[k].fd_c, lam[2] + w.fdd_c - tt[k].fdd_c}, y[3];
                    cont_c(&bt[k], th, y);
                    int32_t ck[4] = {(int32_t)floor(y[0] + 0.5), (int32_t)floor(y[1] + 0.5), (int32_t)floor(y[2] + 0.5), 0};
                    mult += vn_bank_contains(&bt[k], &box, &tt[k], ck, 1);
                }
                bad += mult != 1;
            }
        }
    printf("partition %-26s: whole %lld = sum of 6 tiles %lld; %lld sampled points, %lld not in exactly one tile\n",
           name, (long long)nw, (long long)sum, (long long)(seen / every), (long long)bad);
    CHECK(nw == sum && seen == nw && bad == 0);
}

/* lineage: rule templates of a 3-stage I100-like ladder are always parent -> child chains */
static void test_lineage(void) {
    vn_box box = i100_box(200.0, 200.0006);
    vn_tile_geom w = whole_tile(&box);
    vn_stage_spec s[3];
    s[0] = stage_lat(0, 129600.0, 3110400.0, 24, VN_BANK_A3STAR, VN_BANK_A3STAR, VN_METRIC_SEMI, 0.3);
    s[0].bank.contraction = 0.915;
    s[1] = stage_lat(1, 648000.0, 5184000.0, 8, VN_BANK_CHILDREN, VN_BANK_A3STAR, VN_METRIC_SEMI, 0.6);
    s[2] = stage_lat(2, 5184000.0, 5184000.0, 1, VN_BANK_CHILDREN, VN_BANK_A3STAR, VN_METRIC_COH, 0.4);
    s[1].bank.m_max = 4096;
    s[2].bank.m_max = 4096;
    bank_geom g;
    memset(&g, 0, sizeof g);
    g.f_bin_hz = 1.0 / (2.0 * 129600.0);
    vn_tile_geom tt[3];
    vn_bank_tile b[3][3];
    for (int i = 0; i < 3; i++) {
        tt[i] = sub_tile(&w, i, 3, 0, 1);
        for (int k = 0; k < 3; k++) {
            vn_rng_stream rng = vn_rng_stream_make(11, (uint32_t)k, VN_RNG_TILE_BOX,
                                                   k ? VN_RNG_CHILD_SHIFT : VN_RNG_BANK_SHIFT, (uint32_t)k);
            CHECK(realise_g(&s[k], &box, &tt[i], &rng, k ? NULL : &g, &b[i][k]) == VN_OK);
        }
    }
    vn_arena *a = NULL;
    CHECK(vn_arena_create(0, &a) == VN_OK);
    vn_rng_stream inj = vn_rng_stream_make(3, 0, 0, VN_RNG_INJECTION, 0);
    int n_inj = 400, ok_chain = 0, in_box_tiles = 0;
    int64_t sum_ch[3] = {0, 0, 0}, mx[3] = {0, 0, 0};
    vn_counters cnt;
    vn_counters_zero(&cnt);
    for (int it = 0; it < n_inj; it++) {
        double th[3] = {w.f[0] + (w.f[1] - w.f[0]) * vn_rng_u01(&inj, 3 * (uint64_t)it),
                        w.fd[0] + (w.fd[1] - w.fd[0]) * vn_rng_u01(&inj, 3 * (uint64_t)it + 1),
                        w.fdd[0] + (w.fdd[1] - w.fdd[0]) * vn_rng_u01(&inj, 3 * (uint64_t)it + 2)};
        /* stage 0 rule template and its tile */
        int tile = -1;
        int32_t c[4] = {0, 0, 0, 0};
        for (int i = 0; i < 3; i++) {
            double lam[3] = {th[0] - tt[i].f_c, th[1] - tt[i].fd_c, th[2] - tt[i].fdd_c}, y[3];
            cont_c(&b[i][0], lam, y);
            int32_t ci[4] = {0, 0, 0, 0};
            nearest(&b[i][0], y, ci);
            if (vn_bank_contains(&b[i][0], &box, &tt[i], ci, 1)) {
                CHECK(tile < 0);
                tile = i;
                memcpy(c, ci, sizeof c);
            }
        }
        if (tile < 0) continue;
        in_box_tiles++;
        int chain = 1;
        for (int k = 1; k < 3 && chain; k++) {
            /* parent survivor = rule template of stage k-1 */
            vn_survivors P;
            size_t mark = vn_arena_mark(a);
            CHECK(vn_survivors_alloc(a, 1, k - 1, &P) == VN_OK);
            const vn_bank_tile *pb = &b[tile][k - 1];
            double cc[3] = {c[0] + pb->shift[0], c[1] + pb->shift[1], c[2] + pb->shift[2]};
            for (int d = 0; d < 3; d++) {
                P.t.lam[d][0] = pb->origin[d] + pb->gen[d][0] * cc[0] + pb->gen[d][1] * cc[1] + pb->gen[d][2] * cc[2];
                P.t.c[d][0] = c[d];
            }
            P.t.c[3][0] = 0;
            P.t.n = 1;
            P.flags[0] = 0;
            vn_templates ch;
            int64_t m = 0;
            CHECK(vn_children_box(&s[k], &b[tile][k], &s[k - 1], &P, 0, 1, &box, &tt[tile], a, &ch, &cnt, &m) == VN_OK);
            sum_ch[k] += m;
            if (m > mx[k]) mx[k] = m;
            double lam[3] = {th[0] - tt[tile].f_c, th[1] - tt[tile].fd_c, th[2] - tt[tile].fdd_c}, y[3];
            int32_t q[4] = {0, 0, 0, 0};
            cont_c(&b[tile][k], lam, y);
            nearest(&b[tile][k], y, q);
            int found = 0;
            for (int64_t j = 0; j < ch.n; j++)
                found |= ch.c[0][j] == q[0] && ch.c[1][j] == q[1] && ch.c[2][j] == q[2];
            if (!found) chain = 0;
            memcpy(c, q, sizeof q);
            vn_arena_release(a, mark);
        }
        ok_chain += chain;
    }
    printf("lineage: %d of %d injections in the box, %d complete chains (stage 0 -> 1 -> 2); children per parent "
           "mean %.1f / %.1f, max %lld / %lld\n",
           in_box_tiles, n_inj, ok_chain, (double)sum_ch[1] / in_box_tiles, (double)sum_ch[2] / in_box_tiles,
           (long long)mx[1], (long long)mx[2]);
    CHECK(in_box_tiles == n_inj);
    CHECK(ok_chain == in_box_tiles);
    CHECK(cnt.u[VN_U_CHILD] > 0);
    /* enclosure volume -> expected children (uniform shift) vs the mean */
    double E[3][3];
    CHECK(vn_children_enclosure(&s[1], &b[0][1], &s[0], E) == VN_OK);
    /* m_max conformance */
    vn_survivors P;
    CHECK(vn_survivors_alloc(a, 2, 0, &P) == VN_OK);
    for (int d = 0; d < 3; d++) P.t.lam[d][0] = P.t.lam[d][1] = 0;
    P.t.n = 2;
    P.flags[0] = 0;
    P.flags[1] = VN_SF_CAP_DECLARED;
    vn_stage_spec sm = s[1];
    sm.bank.m_max = 10;
    vn_templates ch;
    CHECK(vn_children(&sm, &b[1][1], &s[0], &P, 0, 2, a, &ch, NULL) == VN_ECONFORM);
    /* declared parents have no children */
    int64_t m1 = 0, m2 = 0;
    CHECK(vn_children_box(&s[1], &b[1][1], &s[0], &P, 0, 1, &box, &tt[1], a, &ch, NULL, &m1) == VN_OK);
    int64_t n1 = ch.n;
    CHECK(vn_children_box(&s[1], &b[1][1], &s[0], &P, 0, 2, &box, &tt[1], a, &ch, NULL, &m2) == VN_OK);
    CHECK(ch.n == n1 && n1 > 0);
    /* sorted, unique, parents recorded */
    for (int64_t j = 1; j < ch.n; j++) {
        int lt = ch.c[0][j - 1] < ch.c[0][j] ||
                 (ch.c[0][j - 1] == ch.c[0][j] &&
                  (ch.c[1][j - 1] < ch.c[1][j] || (ch.c[1][j - 1] == ch.c[1][j] && ch.c[2][j - 1] < ch.c[2][j])));
        CHECK(lt);
        CHECK(ch.parent[j] == 0);
    }
    /* path tube: not implemented (needs the parent path) */
    vn_stage_spec sp = s[1];
    sp.bank.enclosure = VN_ENCL_PATH_TUBE;
    CHECK(vn_children(&sp, &b[1][1], &s[0], &P, 0, 1, a, &ch, NULL) == VN_ENOTIMPL);
    vn_arena_destroy(a);
}

/* mean children of random parents vs vol(enclosure) / vol(cell); rect_window counts */
static void test_children_mean(void) {
    vn_box box = i100_box(200.0, 200.01);
    box.fdd_rule = VN_FDD_RANGE;
    box.fdd[0] = -1e-15;
    box.fdd[1] = 1e-15;
    box.fd_rule = VN_FD_RANGE;
    box.fd[0] = -1e-8;
    box.fd[1] = 1e-8;
    vn_tile_geom w = whole_tile(&box);
    vn_stage_spec s0 = stage_lat(0, 129600.0, 3110400.0, 24, VN_BANK_A3STAR, VN_BANK_A3STAR, VN_METRIC_SEMI, 0.3);
    vn_stage_spec s1 = stage_lat(1, 648000.0, 5184000.0, 8, VN_BANK_CHILDREN, VN_BANK_A3STAR, VN_METRIC_SEMI, 0.6);
    vn_rng_stream rng = vn_rng_stream_make(21, 1, VN_RNG_TILE_BOX, VN_RNG_CHILD_SHIFT, 1);
    vn_bank_tile cb;
    CHECK(vn_bank_realise(&s1, &box, &w, &rng, &cb) == VN_OK);
    double E[3][3], gi[3][3];
    CHECK(vn_children_enclosure(&s1, &cb, &s0, E) == VN_OK);
    /* vol(E) / vol(cell) with vol(cell) = det(gen) * 4 (A3* parity coding) */
    double detE = E[0][0] * (E[1][1] * E[2][2] - E[1][2] * E[2][1]) - E[0][1] * (E[1][0] * E[2][2] - E[1][2] * E[2][0]) +
                  E[0][2] * (E[1][0] * E[2][1] - E[1][1] * E[2][0]);
    double detg = cb.gen[0][0] * cb.gen[1][1] * cb.gen[2][2];
    (void)gi;
    double expect = 4.0 * M_PI / 3.0 * sqrt(detE) / (4.0 * fabs(detg));
    vn_arena *a = NULL;
    CHECK(vn_arena_create(0, &a) == VN_OK);
    int np = 2000;
    vn_survivors P;
    CHECK(vn_survivors_alloc(a, np, 0, &P) == VN_OK);
    vn_rng_stream pr = vn_rng_stream_make(9, 0, 0, VN_RNG_TEST, 0);
    for (int i = 0; i < np; i++) {
        P.t.lam[0][i] = (vn_rng_u01(&pr, 3 * (uint64_t)i) - 0.5) * 0.004;
        P.t.lam[1][i] = (vn_rng_u01(&pr, 3 * (uint64_t)i + 1) - 0.5) * 4e-9;
        P.t.lam[2][i] = (vn_rng_u01(&pr, 3 * (uint64_t)i + 2) - 0.5) * 4e-16;
        P.flags[i] = 0;
    }
    P.t.n = np;
    int64_t tot = 0;
    for (int i = 0; i < np; i++) {
        size_t mk = vn_arena_mark(a);
        vn_templates ch;
        CHECK(vn_children(&s1, &cb, &s0, &P, i, i + 1, a, &ch, NULL) == VN_OK);
        tot += ch.n;
        vn_arena_release(a, mk);
    }
    double mean = (double)tot / np, sd = sqrt(expect / np) * 3.0;
    printf("children per parent (A3* semi mu 0.3 -> 0.6): mean %.2f, twin vol(E)/vol(cell) %.2f\n", mean, expect);
    CHECK(fabs(mean - expect) < 5.0 * sd + 0.01 * expect);
    /* batch dedup: overlapping parents share children */
    vn_templates chb;
    vn_counters cnt;
    vn_counters_zero(&cnt);
    CHECK(vn_children(&s1, &cb, &s0, &P, 0, np, a, &chb, &cnt) == VN_OK);
    CHECK((int64_t)cnt.u[VN_U_CHILD] == tot && chb.n <= tot);
    /* rect_window on an fftgrid child lattice */
    vn_stage_spec sr = s1;
    sr.bank.lattice = VN_BANK_FFTGRID;
    sr.bank.enclosure = VN_ENCL_RECT_WINDOW;
    sr.bank.win[0] = 8;
    sr.bank.win[1] = 7;
    sr.bank.win[2] = 0;
    bank_geom g;
    memset(&g, 0, sizeof g);
    g.step[0] = 1.0 / 648000.0;
    g.step[1] = 1e-12;
    vn_bank_tile rb;
    CHECK(realise_g(&sr, &box, &w, &rng, &g, &rb) == VN_OK);
    CHECK(rb.ndim == 2);
    vn_templates chr;
    CHECK(vn_children(&sr, &rb, &s0, &P, 5, 6, a, &chr, NULL) == VN_OK);
    CHECK(chr.n == 17 * 15);
    vn_arena_destroy(a);
}

static void test_null(void) {
    vn_bank_tile b;
    memset(&b, 0, sizeof b);
    int64_t n;
    CHECK(realise_g(NULL, NULL, NULL, NULL, NULL, &b) == VN_EINVAL);
    CHECK(vn_bank_count(&b, NULL, NULL, &n) == VN_EINVAL);
    CHECK(vn_bank_column(NULL, NULL, NULL, NULL, NULL, NULL, NULL) == VN_EINVAL);
    CHECK(vn_bank_contains(NULL, NULL, NULL, NULL, 0) == 0);
    CHECK(vn_children_box(NULL, NULL, NULL, NULL, 0, 0, NULL, NULL, NULL, NULL, NULL, NULL) == VN_EINVAL);
}

int main(void) {
    test_null();
    test_realise_i100();
    test_offsets();
    vn_box b1 = i100_box(200.0, 200.0003);
    test_partition(b1, "(age box, rect_at_fmax)", 7);
    vn_box b2 = i100_box(200.0, 200.0003);
    b2.rect_at_fmax = 0;
    b2.tau_s = 1.0e9; /* slanted fd face: fd >= -f / tau */
    b2.fdd_rule = VN_FDD_RANGE;
    b2.fdd[0] = 0.0;
    b2.fdd[1] = 2e-18;
    test_partition(b2, "(slanted fd age face)", 41);
    vn_box b3 = i100_box(200.0, 200.0003);
    b3.rect_at_fmax = 0;
    b3.fd_rule = VN_FD_RANGE;
    b3.fd[0] = -2e-9;
    b3.fd[1] = 0.0;
    b3.tau_s = 3.0e8; /* slanted fdd face: fdd <= k f / tau^2 */
    b3.fdd_k_hi = 5.0 * 9.0e-18 * 3.0e8 * 3.0e8 / 200.1 / 1.0;
    test_partition(b3, "(slanted fdd age face)", 41);
    test_lineage();
    test_children_mean();
    if (fails) {
        fprintf(stderr, "test_bank: %d failures\n", fails);
        return 1;
    }
    printf("test_bank: all passed\n");
    return 0;
}
