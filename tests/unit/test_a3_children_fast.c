/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Unit test: bit-identical parity of the fast A3* children path (minkowski_ellipsoid & exact_cell)
 * against the general fallback path (m_max=0 forces fallback) and across AVX-512 / AVX2 (`VERNIER_AVX512=0`).
 * Covers interior & boundary parents, overlapping parents (first-parent-wins), f/fd/fdd/braking/age/curved
 * half-spaces, orient '111' parent banks, box==NULL, declared flags, and m_max conformance. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "vernier.h"
#include "../../src/bank/vn_bank_x.h"

static int fails = 0;
#define CHECK(c)                                                                                                       \
    do {                                                                                                               \
        if (!(c)) {                                                                                                    \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #c);                                               \
            fails++;                                                                                                   \
        }                                                                                                              \
    } while (0)

static vn_box make_box(double f0, double f1, int per_tile, int braking, int curved) {
    vn_box b;
    memset(&b, 0, sizeof b);
    b.ref_time_gps = 1371567618.0;
    b.f[0] = f0;
    b.f[1] = f1;
    b.fd_rule = VN_FD_AGE;
    b.tau_s = 10414008000.0;
    b.fdd_rule = braking ? VN_FDD_BRAKING : VN_FDD_AGE;
    b.fdd_k_hi = 5.0;
    b.fdd_n[0] = 2.0;
    b.fdd_n[1] = 7.0;
    b.fdd_age_tau_s = braking ? 10414008000.0 : 0.0;
    b.fdd_curved = curved ? 1 : 0;
    b.rect_at_fmax = per_tile ? VN_BOX_PER_TILE : 1;
    b.pad_r2 = 1;
    return b;
}

static vn_tile_geom make_tile(const vn_box *b, double fd_lo, double fd_hi, double fdd_lo, double fdd_hi) {
    vn_tile_geom t;
    memset(&t, 0, sizeof t);
    t.f[0] = b->f[0];
    t.f[1] = b->f[1];
    t.fd[0] = fd_lo;
    t.fd[1] = fd_hi;
    t.fdd[0] = fdd_lo;
    t.fdd[1] = fdd_hi;
    t.f_c = 0.5 * (t.f[0] + t.f[1]);
    t.fd_c = 0.5 * (t.fd[0] + t.fd[1]);
    t.fdd_c = 0.5 * (t.fdd[0] + t.fdd[1]);
    return t;
}

static vn_stage_spec make_stage(int k, double T, double L, int N, vn_bank_kind kind, vn_enclosure_kind encl,
                                double mu, int orient111) {
    vn_stage_spec s;
    memset(&s, 0, sizeof s);
    s.k = k;
    s.T = T;
    s.L = L;
    s.N = N;
    s.bank.kind = kind;
    s.bank.lattice = VN_BANK_A3STAR;
    s.bank.metric = (N == 1) ? VN_METRIC_COH : VN_METRIC_SEMI;
    s.bank.mu = mu;
    s.bank.shift = VN_SHIFT_UNIFORM_CELL;
    s.bank.rng_stream = (uint32_t)k;
    s.bank.enclosure = encl;
    s.bank.orient = orient111 ? 1 : 0;
    return s;
}

static uint64_t splitmix64(uint64_t *st) {
    uint64_t z = (*st += 0x9e3779b97f4a7c15ull);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}

static double urand(uint64_t *st, double a, double b) {
    double u = (double)(splitmix64(st) >> 11) * (1.0 / 9007199254740992.0);
    return a + (b - a) * u;
}

static void compare_exact(const char *label, const vn_stage_spec *cs, const vn_bank_tile *cb,
                          const vn_stage_spec *ps, const vn_survivors *P, int64_t i0, int64_t i1,
                          const vn_box *box, const vn_tile_geom *tile) {
    vn_arena *a_fast = NULL, *a_ref = NULL;
    CHECK(vn_arena_create(0, &a_fast) == VN_OK);
    CHECK(vn_arena_create(0, &a_ref) == VN_OK);

    vn_stage_spec cs_fast = *cs;
    cs_fast.bank.m_max = 10000; /* triggers children_a3_fast */
    vn_stage_spec cs_ref = *cs;
    cs_ref.bank.m_max = 0; /* forces general fallback path */

    vn_templates t_fast, t_ref;
    vn_counters c_fast, c_ref;
    memset(&c_fast, 0, sizeof c_fast);
    memset(&c_ref, 0, sizeof c_ref);
    int64_t mx_fast = -1, mx_ref = -1;

    vn_status sf, sr;
    if (box && tile) {
        sf = vn_children_box(&cs_fast, cb, ps, P, i0, i1, box, tile, a_fast, &t_fast, &c_fast, &mx_fast);
        sr = vn_children_box(&cs_ref, cb, ps, P, i0, i1, box, tile, a_ref, &t_ref, &c_ref, &mx_ref);
    } else {
        sf = vn_children(&cs_fast, cb, ps, P, i0, i1, a_fast, &t_fast, &c_fast);
        sr = vn_children(&cs_ref, cb, ps, P, i0, i1, a_ref, &t_ref, &c_ref);
        mx_fast = mx_ref = 0;
    }
    CHECK(sf == VN_OK && sr == VN_OK);
    if (sf != VN_OK || sr != VN_OK) {
        fprintf(stderr, "  [%s] status fast=%d ref=%d\n", label, (int)sf, (int)sr);
        vn_arena_destroy(a_fast);
        vn_arena_destroy(a_ref);
        return;
    }
    CHECK(t_fast.n == t_ref.n);
    CHECK(mx_fast == mx_ref);
    CHECK(c_fast.u[VN_U_CHILD] == c_ref.u[VN_U_CHILD]);
    if (t_fast.n != t_ref.n || mx_fast != mx_ref) {
        fprintf(stderr, "  [%s] n fast=%lld ref=%lld | mx fast=%lld ref=%lld | u_child fast=%llu ref=%llu\n",
                label, (long long)t_fast.n, (long long)t_ref.n, (long long)mx_fast, (long long)mx_ref,
                (unsigned long long)c_fast.u[VN_U_CHILD], (unsigned long long)c_ref.u[VN_U_CHILD]);
    }
    int64_t nmin = t_fast.n < t_ref.n ? t_fast.n : t_ref.n;
    int diffs = 0;
    for (int64_t j = 0; j < nmin; j++) {
        int bad = (t_fast.c[0][j] != t_ref.c[0][j]) || (t_fast.c[1][j] != t_ref.c[1][j]) ||
                  (t_fast.c[2][j] != t_ref.c[2][j]) || (t_fast.c[3][j] != t_ref.c[3][j]) ||
                  (t_fast.parent[j] != t_ref.parent[j]) || (t_fast.shift_id[j] != t_ref.shift_id[j]) ||
                  (memcmp(&t_fast.lam[0][j], &t_ref.lam[0][j], sizeof(double)) != 0) ||
                  (memcmp(&t_fast.lam[1][j], &t_ref.lam[1][j], sizeof(double)) != 0) ||
                  (memcmp(&t_fast.lam[2][j], &t_ref.lam[2][j], sizeof(double)) != 0);
        if (bad) {
            if (diffs < 5) {
                fprintf(stderr,
                        "  [%s] diff at j=%lld: c=(%d,%d,%d) vs (%d,%d,%d), par=%lld vs %lld\n",
                        label, (long long)j, t_fast.c[0][j], t_fast.c[1][j], t_fast.c[2][j],
                        t_ref.c[0][j], t_ref.c[1][j], t_ref.c[2][j],
                        (long long)t_fast.parent[j], (long long)t_ref.parent[j]);
            }
            diffs++;
        }
    }
    CHECK(diffs == 0);
    vn_arena_destroy(a_fast);
    vn_arena_destroy(a_ref);
}

static void run_case(const char *label, int per_tile, int braking, int curved, vn_enclosure_kind encl,
                     int orient111, double df_hz, double dfd, double dfdd, int n_par, uint64_t seed) {
    vn_box box = make_box(200.0, 200.0 + df_hz, per_tile, braking, curved);
    double fd_hi = -1.0e-9, fd_lo = fd_hi - dfd;
    double fdd_lo = braking ? (2.0 * fd_hi * fd_hi / 200.0) : 0.0;
    double fdd_hi = fdd_lo + dfdd;
    vn_tile_geom tile = make_tile(&box, fd_lo, fd_hi, fdd_lo, fdd_hi);

    vn_stage_spec ps = make_stage(0, 810532.0, 810532.0 * 24.0, 24, VN_BANK_A3STAR, VN_ENCL_MINKOWSKI_ELLIPSOID, 0.25, orient111);
    vn_stage_spec cs = make_stage(1, 810532.0, 810532.0 * 38.0, 38, VN_BANK_CHILDREN, encl, 0.16, 0);
    vn_bank_tile cb;
    vn_rng_stream rng = vn_rng_stream_make(seed, 1, VN_RNG_TILE_BOX, VN_RNG_BANK_SHIFT, 1);
    CHECK(vn_bank_realise(&cs, &box, &tile, &rng, &cb) == VN_OK);

    vn_arena *a = NULL;
    CHECK(vn_arena_create(0, &a) == VN_OK);
    vn_survivors P;
    CHECK(vn_survivors_alloc(a, n_par, 0, &P) == VN_OK);
    P.t.n = n_par;
    uint64_t st = seed ^ 0x123456789abcdef0ull;
    double half_f = 0.5 * (tile.f[1] - tile.f[0]);
    double half_fd = 0.5 * (tile.fd[1] - tile.fd[0]);
    double half_fdd = 0.5 * (tile.fdd[1] - tile.fdd[0]);
    for (int i = 0; i < n_par; i++) {
        /* Mix interior, edge-straddling, clustered (overlapping), and out-of-tile parents. */
        double sf = (i % 5 == 0) ? 1.05 : ((i % 5 == 1) ? 0.02 : 0.95);
        double sfd = (i % 3 == 0) ? 1.15 : 0.85;
        double sfdd = (i % 2 == 0) ? 1.2 : 0.7;
        P.t.lam[0][i] = urand(&st, -half_f * sf, half_f * sf);
        P.t.lam[1][i] = urand(&st, -half_fd * sfd, half_fd * sfd);
        P.t.lam[2][i] = urand(&st, -half_fdd * sfdd, half_fdd * sfdd);
        if (i > 0 && (i % 4 == 0)) {
            /* Tight cluster around previous parent to exercise heavy dedup + first-parent-wins. */
            P.t.lam[0][i] = P.t.lam[0][i - 1] + urand(&st, -cb.gen[0][0] * 1.5, cb.gen[0][0] * 1.5);
            P.t.lam[1][i] = P.t.lam[1][i - 1] + urand(&st, -cb.gen[1][1] * 1.5, cb.gen[1][1] * 1.5);
            P.t.lam[2][i] = P.t.lam[2][i - 1] + urand(&st, -cb.gen[2][2] * 1.5, cb.gen[2][2] * 1.5);
        }
        P.flags[i] = (i % 37 == 0) ? VN_SF_CAP_DECLARED : ((i % 53 == 0) ? VN_SF_FOLLOWUP : 0u);
    }

    compare_exact(label, &cs, &cb, &ps, &P, 0, n_par, &box, &tile);
    compare_exact(label, &cs, &cb, &ps, &P, 7, n_par - 5, &box, &tile);
    compare_exact(label, &cs, &cb, &ps, &P, 0, n_par, NULL, NULL);

    /* m_max conformance check */
    vn_stage_spec cs_low = cs;
    cs_low.bank.m_max = 1;
    vn_templates t_err;
    int64_t mx_err = 0;
    CHECK(vn_children_box(&cs_low, &cb, &ps, &P, 0, n_par, &box, &tile, a, &t_err, NULL, &mx_err) == VN_ECONFORM);
    CHECK(mx_err > 1);

    vn_arena_destroy(a);
}

int main(void) {
    /* Narrow fdd cell (cl_hp65/80 regime), wide cell, braking polytope, curved region, exact_cell, orient 111 */
    run_case("ellip_pertile_thin_fdd", 1, 0, 0, VN_ENCL_MINKOWSKI_ELLIPSOID, 0, 0.002, 5.6e-10, 2.16e-18, 400, 101);
    run_case("ellip_pertile_wide", 1, 0, 0, VN_ENCL_MINKOWSKI_ELLIPSOID, 0, 0.01, 2.0e-9, 2.0e-17, 300, 202);
    run_case("ellip_braking", 1, 1, 0, VN_ENCL_MINKOWSKI_ELLIPSOID, 0, 0.003, 5.6e-10, 5.0e-18, 300, 303);
    run_case("ellip_curved", 1, 1, 1, VN_ENCL_MINKOWSKI_ELLIPSOID, 0, 0.003, 5.6e-10, 5.0e-18, 300, 404);
    run_case("ellip_orient111", 1, 0, 0, VN_ENCL_MINKOWSKI_ELLIPSOID, 1, 0.002, 5.6e-10, 2.16e-18, 300, 505);
    run_case("ellip_global_box", 0, 0, 0, VN_ENCL_MINKOWSKI_ELLIPSOID, 0, 0.002, 5.6e-10, 2.16e-18, 250, 606);
    run_case("exact_pertile_thin_fdd", 1, 0, 0, VN_ENCL_EXACT_CELL, 0, 0.002, 5.6e-10, 2.16e-18, 300, 707);
    run_case("exact_braking", 1, 1, 0, VN_ENCL_EXACT_CELL, 0, 0.003, 5.6e-10, 5.0e-18, 250, 808);
    run_case("exact_curved", 1, 1, 1, VN_ENCL_EXACT_CELL, 0, 0.003, 5.6e-10, 5.0e-18, 250, 909);
    printf("test_a3_children_fast: %d failures\n", fails);
    return fails ? 1 : 0;
}
