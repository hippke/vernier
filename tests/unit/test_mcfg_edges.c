/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Multi-column FFT-grid list path, edge-case unit tests: INCOH_DIRECT/child_batch lists on MULTI-COLUMN power spectra (ss_chain's sc_a
 * layout) through the FFT-grid list path (fg_mcol_list -> fg_incoh_direct_list per column + residual list on the
 * class strips), bit for bit against an in-test copy of the reference formula (split/carry bin, nearest column
 * ci = lookup(fd + fdd t, fdd) per segment, ascending-segment fp32 sum), AVX2 and scalar backends.
 * Cases: n_col 2/3/11/20; column spacing > 0 and < 0; sub-bin shifts; k0 offsets; inactive (gapped) segments and
 * N < n_seg; class lengths for Path A (>= 8, common fraction) and Path B (1..5, mixed fractions); classes whose column
 * changes inside the segment run (residual), clamped beyond both grid ends, exactly on half-column boundaries;
 * bin / carry edges and out-of-bounds fringes; mostly-changing lists (whole-list fallback); descending t_mid
 * (fallback); tiny lists (n = 8..12); a single-column control. */
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "vernier.h"

static int n_fail = 0, n_check = 0;
#define CHECK(cond)                                                                    \
    do {                                                                               \
        n_check++;                                                                     \
        if (!(cond)) {                                                                 \
            n_fail++;                                                                  \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);            \
        }                                                                              \
    } while (0)

/* ---- reference (copies of the library's exact scalar formulas) ---------------------------------------------- */
#define R_FRAC_MAX   (1 << 30)
#define R_FRAC_SCALE 1073741824.0

static void r_split_f(double fb, int64_t *fi_out, int32_t *fq_out) {
    double fi = floor(fb);
    double ff = fb - fi;
    if (ff < 0.0) ff = 0.0;
    if (ff >= 1.0) {
        fi += 1.0;
        ff = 0.0;
    }
    int32_t q = (int32_t)floor(ff * R_FRAC_SCALE);
    if (q >= R_FRAC_MAX) q = R_FRAC_MAX - 1;
    if (q < 0) q = 0;
    *fi_out = (int64_t)fi;
    *fq_out = q;
}

typedef struct {
    int32_t n_col, uniform_1d;
    double fd0, inv_dfd;
    const double *col_fd, *col_fdd;
    double inv_scale_fd, inv_scale_fdd;
} r_lk;

static void r_lk_init(r_lk *lk, const vn_segspectra *sp) {
    memset(lk, 0, sizeof *lk);
    lk->n_col = sp->n_col;
    lk->col_fd = sp->col_fd;
    lk->col_fdd = sp->col_fdd;
    if (sp->n_col <= 1 || !sp->col_fd) {
        lk->uniform_1d = 1;
        return;
    }
    int has_fdd = 0;
    if (sp->col_fdd) {
        for (int32_t c = 1; c < sp->n_col; c++) has_fdd |= (sp->col_fdd[c] != sp->col_fdd[0]);
    }
    if (!has_fdd) {
        double d0 = sp->col_fd[1] - sp->col_fd[0];
        if (d0 != 0.0) {
            int ok = 1;
            double tol = fabs(d0) * 1.0e-6 + 1.0e-30;
            for (int32_t c = 2; c < sp->n_col; c++) {
                if (fabs(sp->col_fd[c] - (sp->col_fd[0] + (double)c * d0)) > tol) ok = 0;
            }
            if (ok) {
                lk->uniform_1d = 1;
                lk->fd0 = sp->col_fd[0];
                lk->inv_dfd = 1.0 / d0;
                return;
            }
        }
    }
    double fd_lo = sp->col_fd[0], fd_hi = sp->col_fd[0];
    double fdd_lo = sp->col_fdd ? sp->col_fdd[0] : 0.0, fdd_hi = fdd_lo;
    for (int32_t c = 1; c < sp->n_col; c++) {
        if (sp->col_fd[c] < fd_lo) fd_lo = sp->col_fd[c];
        if (sp->col_fd[c] > fd_hi) fd_hi = sp->col_fd[c];
        if (sp->col_fdd) {
            if (sp->col_fdd[c] < fdd_lo) fdd_lo = sp->col_fdd[c];
            if (sp->col_fdd[c] > fdd_hi) fdd_hi = sp->col_fdd[c];
        }
    }
    lk->inv_scale_fd = (fd_hi - fd_lo > 0.0) ? 1.0 / (fd_hi - fd_lo) : 1.0;
    lk->inv_scale_fdd = (fdd_hi - fdd_lo > 0.0) ? 1.0 / (fdd_hi - fdd_lo) : 1.0;
}

static int32_t r_lk_find(const r_lk *lk, double fd_loc, double fdd) {
    if (lk->n_col <= 1 || !lk->col_fd) return 0;
    if (lk->uniform_1d) {
        int32_t ci = (int32_t)floor((fd_loc - lk->fd0) * lk->inv_dfd + 0.5);
        if (ci < 0) ci = 0;
        if (ci >= lk->n_col) ci = lk->n_col - 1;
        return ci;
    }
    int32_t best = 0;
    double best_d2 = DBL_MAX;
    for (int32_t c = 0; c < lk->n_col; c++) {
        double d1 = (fd_loc - lk->col_fd[c]) * lk->inv_scale_fd;
        double d2 = lk->col_fdd ? (fdd - lk->col_fdd[c]) * lk->inv_scale_fdd : 0.0;
        double dist2 = d1 * d1 + d2 * d2;
        if (dist2 < best_d2) {
            best_d2 = dist2;
            best = c;
        }
    }
    return best;
}

static float r_stat(const vn_segspectra *sp, int32_t N, double f, double fd, double fdd) {
    const int32_t s_start = (sp->n_seg - N) / 2;
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const double df = 1.0 / ((double)sp->P * sp->T_seg);
    const double inv_df = 1.0 / df;
    r_lk lk;
    r_lk_init(&lk, sp);
    int64_t fi;
    int32_t fq;
    r_split_f(f * inv_df, &fi, &fq);
    float sum = 0.0f;
    for (int32_t g = 0; g < N; g++) {
        int32_t s = s_start + g;
        if (sp->seg_active && !sp->seg_active[s]) continue;
        double t = sp->t_mid[s];
        int32_t ci = r_lk_find(&lk, fd + fdd * t, fdd);
        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
        int64_t k0s = sp->k0 ? sp->k0[s] : 0;
        double db = (fd * t + 0.5 * fdd * t * t) * inv_df - u_s + 0.5;
        double di = floor(db);
        double df_m = db - di;
        if (df_m < 0.0) df_m = 0.0;
        if (df_m >= 1.0) {
            di += 1.0;
            df_m = 0.0;
        }
        int32_t tq = (int32_t)ceil((1.0 - df_m) * R_FRAC_SCALE);
        if (tq < 1) tq = 1;
        if (tq > R_FRAC_MAX) tq = R_FRAC_MAX;
        int64_t idx = fi + (int64_t)di - k0s + (int64_t)sp->pad_bins + (fq > (tq - 1) ? 1 : 0);
        if (idx >= 0 && idx < row_len) {
            sum += sp->data[((size_t)s * (size_t)sp->n_col + (size_t)ci) * (size_t)sp->stride + (size_t)idx];
        }
    }
    return sum;
}

/* ---- fixtures ---------------------------------------------------------------------------------------------- */
static float rng_chi2_4(const vn_rng_stream *rng, uint64_t idx) {
    double u1 = vn_rng_u01(rng, 2 * idx) + 1.0e-12;
    double u2 = vn_rng_u01(rng, 2 * idx + 1) + 1.0e-12;
    return (float)(-2.0 * (log(u1) + log(u2)));
}

typedef struct {
    int32_t n_col;
    double cdfd;       /* column spacing (sign matters) */
    int use_subbin, use_k0, gapped, t_desc;
} sp_cfg;

static vn_segspectra make_sp(vn_arena *a, int32_t n_seg, int32_t n_bins, int32_t pad_bins, int32_t P, double T_seg,
                             const sp_cfg *cf, uint64_t seed) {
    vn_segspectra sp;
    memset(&sp, 0, sizeof sp);
    sp.emit = VN_EMIT_POWER;
    sp.n_seg = n_seg;
    sp.n_col = cf->n_col;
    sp.n_bins = n_bins;
    sp.pad_bins = pad_bins;
    sp.P = P;
    sp.n_det_out = 1;
    sp.stride = VN_ROUND_UP((int64_t)n_bins + 2 * (int64_t)pad_bins, VN_ROW_PAD_FLOATS);
    sp.T_seg = T_seg;
    sp.f_het = 200.0;
    sp.t_mid = (double *)vn_arena_alloc(a, (size_t)n_seg * sizeof(double), 0);
    sp.col_fd = (double *)vn_arena_alloc(a, (size_t)cf->n_col * sizeof(double), 0);
    sp.col_fdd = (double *)vn_arena_alloc(a, (size_t)cf->n_col * sizeof(double), 0);
    sp.subbin_u = (double *)vn_arena_alloc(a, (size_t)n_seg * sizeof(double), 0);
    sp.k0 = (int64_t *)vn_arena_alloc(a, (size_t)n_seg * sizeof(int64_t), 0);
    sp.seg_active = (uint8_t *)vn_arena_alloc(a, (size_t)n_seg * sizeof(uint8_t), 0);
    size_t ntot = (size_t)n_seg * (size_t)cf->n_col * (size_t)sp.stride;
    /* exactly sized heap block (not the arena): ASan sees any read past the last column of the last segment */
    sp.data = (float *)malloc(ntot * sizeof(float));
    vn_rng_stream rng = vn_rng_stream_make(seed, 0, 0, VN_RNG_TEST, 0);
    for (int32_t s = 0; s < n_seg; s++) {
        double t = ((double)s - 0.5 * (double)(n_seg - 1)) * T_seg;
        sp.t_mid[s] = cf->t_desc ? -t : t;
        sp.subbin_u[s] = cf->use_subbin ? vn_rng_u01(&rng, (uint64_t)s + 1000000ull) - 0.5 : 0.0;
        sp.k0[s] = cf->use_k0 ? (int64_t)(s % 5) - 2 : 0;
        sp.seg_active[s] = cf->gapped ? (uint8_t)((s % 7) != 3 && s != 11 && s != 12) : 1;
    }
    /* column grid centred on 0 (the tile's track); exact binary spacing keeps half-column boundaries exact */
    double c0 = -0.5 * (double)(cf->n_col - 1) * cf->cdfd;
    for (int32_t c = 0; c < cf->n_col; c++) {
        sp.col_fd[c] = c0 + (double)c * cf->cdfd;
        sp.col_fdd[c] = 0.0;
    }
    /* every (segment, column) row differs, so a wrong column is always seen */
    for (size_t i = 0; i < ntot; i++) sp.data[i] = rng_chi2_4(&rng, (uint64_t)i);
    return sp;
}

typedef struct {
    double *f, *fd, *fdd;
    int64_t n, cap;
} tlist;

static void tl_push(tlist *L, double f, double fd, double fdd) {
    if (L->n >= L->cap) {
        L->cap = L->cap ? 2 * L->cap : 1024;
        L->f = (double *)realloc(L->f, (size_t)L->cap * sizeof(double));
        L->fd = (double *)realloc(L->fd, (size_t)L->cap * sizeof(double));
        L->fdd = (double *)realloc(L->fdd, (size_t)L->cap * sizeof(double));
    }
    L->f[L->n] = f;
    L->fd[L->n] = fd;
    L->fdd[L->n] = fdd;
    L->n++;
}

/* kind 0: Path A (class length 8..33, common fraction); 1: Path B (1..5, mixed fractions);
 * 2: mostly-changing columns (whole-list fallback); 3: tiny list (n = 8..12) */
static void build_list(tlist *L, const vn_segspectra *sp, int kind, uint64_t seed) {
    const double df = 1.0 / ((double)sp->P * sp->T_seg);
    const double cdfd = sp->col_fd[1] - sp->col_fd[0];
    const double acd = fabs(cdfd);
    double tmax = 0.0;
    for (int32_t s = 0; s < sp->n_seg; s++) tmax = fmax(tmax, fabs(sp->t_mid[s]));
    const double fdd_chg = 1.7 * acd / tmax;        /* crosses >= 1 column boundary inside the run */
    const double fdd_small = 0.01 * acd / tmax;     /* stays inside its column unless near a boundary */
    vn_rng_stream rng = vn_rng_stream_make(seed, 0, 0, VN_RNG_TEST, 0);
    uint64_t ri = 0;
    L->n = 0;
    const int32_t n_cls = (kind == 3) ? 2 : 160;
    for (int32_t c = 0; c < n_cls; c++) {
        int32_t col = (int32_t)(vn_rng_u01(&rng, ri++) * (double)sp->n_col);
        double off = vn_rng_u01(&rng, ri++) - 0.5;             /* position inside the column, [-0.5, 0.5) */
        double fd = sp->col_fd[col] + 0.8 * off * cdfd;
        double fdd = ((c % 3) - 1) * fdd_small;
        int sel = c % 16;
        if (kind == 2) {
            if (sel < 12) fdd = (c & 1 ? 1.0 : -1.0) * fdd_chg;
        } else if (sel == 5) {
            fdd = fdd_chg;                                      /* column changes inside the run: residual */
        } else if (sel == 6) {
            fdd = -2.3 * fdd_chg;                               /* changes twice or more */
        } else if (sel == 7) {
            fd = sp->col_fd[0] - 3.0 * cdfd;                    /* beyond the first column: clamped */
        } else if (sel == 8) {
            fd = sp->col_fd[sp->n_col - 1] + 7.5 * cdfd;        /* beyond the last column: clamped */
            fdd = fdd_chg;                                      /* still clamped at both ends */
        } else if (sel == 9 && col + 1 < sp->n_col) {
            fd = 0.5 * (sp->col_fd[col] + sp->col_fd[col + 1]); /* exactly on a half-column boundary */
            fdd = 0.0;
        } else if (sel == 10) {
            fd = 0.0;
            fdd = 0.0;
        } else if (sel == 11) {
            fd = -0.0;                                          /* signed zero: same column as +0 */
            fdd = 0.0;
        }
        int32_t len;
        if (kind == 0) len = 8 + (c % 26);
        else if (kind == 3) len = 4 + (int32_t)(seed % 3);
        else len = 1 + (c % 5);
        double fq = (kind == 0) ? 0.25 : 0.1 * (double)(c % 7);
        int32_t k_base = 10 + (int32_t)(vn_rng_u01(&rng, ri++) * (double)(sp->n_bins - 40));
        for (int32_t j = 0; j < len; j++) {
            double f = ((double)(k_base + j) + fq) * df;
            if (kind != 0) {
                if (c == 0 && j == 0) f = 40.0 * df;                     /* integer bin */
                if (c == 1 && j == 0) f = 40.5 * df;                     /* half-bin tie */
                if (c == 2 && j == 0) f = (40.5 - 1.0e-14) * df;         /* just below the carry */
                if (c == 2 && j == 1) f = (40.5 + 1.0e-14) * df;         /* just above */
                if (c == 3 && j == 0) f = -(double)(sp->pad_bins + 3) * df;   /* left fringe (out of row) */
                if (c == 4 && j == 0) f = (double)(sp->n_bins + sp->pad_bins + 2) * df;  /* right fringe */
            }
            tl_push(L, f, fd, fdd);
        }
    }
    /* deterministic shuffle: same-class templates non-contiguous */
    for (int64_t i = L->n - 1; i > 0; i--) {
        int64_t j = (int64_t)(vn_rng_u01(&rng, ri++) * (double)(i + 1));
        if (j > i) j = i;
        double t;
        t = L->f[i]; L->f[i] = L->f[j]; L->f[j] = t;
        t = L->fd[i]; L->fd[i] = L->fd[j]; L->fd[j] = t;
        t = L->fdd[i]; L->fdd[i] = L->fdd[j]; L->fdd[j] = t;
    }
}

static int run_case(const vn_segspectra *sp, int32_t N, const tlist *L, const char *tag) {
    vn_templates tpl;
    memset(&tpl, 0, sizeof tpl);
    tpl.n = L->n;
    tpl.cap = L->n;
    int32_t *cz = (int32_t *)calloc((size_t)L->n, sizeof(int32_t));
    for (int d = 0; d < VN_NDIM; d++) tpl.c[d] = cz;
    tpl.lam[0] = L->f;
    tpl.lam[1] = L->fd;
    tpl.lam[2] = L->fdd;
    float *st_a = (float *)malloc((size_t)L->n * sizeof(float));
    float *st_s = (float *)malloc((size_t)L->n * sizeof(float));
    vn_combine_spec csp_a;
    memset(&csp_a, 0, sizeof csp_a);
    csp_a.kind = VN_COMB_INCOH_DIRECT;
    csp_a.variant = VN_VAR_CHILD_BATCH;
    csp_a.backend = VN_BACKEND_AUTO;
    csp_a.N = N;
    csp_a.G = 1;
    vn_combine_spec csp_s = csp_a;
    csp_s.backend = VN_BACKEND_SCALAR;
    vn_status ra = vn_combine_list(&csp_a, sp, &tpl, st_a, NULL);
    vn_status rs = vn_combine_list(&csp_s, sp, &tpl, st_s, NULL);
    CHECK(ra == VN_OK);
    CHECK(rs == VN_OK);
    int64_t bad_a = 0, bad_s = 0;
    for (int64_t i = 0; i < L->n; i++) {
        float r = r_stat(sp, N, L->f[i], L->fd[i], L->fdd[i]);
        if (memcmp(&r, st_a + i, 4) != 0) bad_a++;
        if (memcmp(&r, st_s + i, 4) != 0) bad_s++;
        n_check += 2;
    }
    if (bad_a || bad_s) {
        n_fail++;
        fprintf(stderr, "FAIL %s: n=%lld bit diffs avx2/auto=%lld scalar=%lld\n", tag, (long long)L->n,
                (long long)bad_a, (long long)bad_s);
    }
    free(cz);
    free(st_a);
    free(st_s);
    return (bad_a || bad_s) ? 1 : 0;
}

static void test_mcfg_lists(void) {
    vn_arena *a = NULL;
    CHECK(vn_arena_create(64u << 20, &a) == VN_OK);
    const int32_t n_seg = 41, n_bins = 192, pad = 12, P = 2;
    const double T_seg = 200.0;
    const int32_t ncols[4] = {2, 3, 11, 20};
    tlist L;
    memset(&L, 0, sizeof L);
    int n_cases = 0;
    for (int ic = 0; ic < 4; ic++) {
        for (int v = 0; v < 8; v++) {
            sp_cfg cf;
            memset(&cf, 0, sizeof cf);
            cf.n_col = ncols[ic];
            cf.cdfd = ((v & 1) ? -1.0 : 1.0) * 0x1p-23;   /* ~1.2e-7 Hz/s, exactly representable */
            cf.use_subbin = (v >> 1) & 1;
            cf.use_k0 = cf.gapped = (v >> 2) & 1;
            cf.t_desc = (ic == 1 && v == 7);              /* descending t_mid: fallback branch */
            size_t mk = vn_arena_mark(a);
            vn_segspectra sp = make_sp(a, n_seg, n_bins, pad, P, T_seg, &cf, 7000u + 37u * (uint64_t)(ic * 8 + v));
            for (int kind = 0; kind < 4; kind++) {
                for (int nsel = 0; nsel < 2; nsel++) {
                    int32_t N = nsel ? n_seg - 6 : n_seg;     /* N < n_seg: centred sub-window */
                    build_list(&L, &sp, kind, 100u * (uint64_t)(ic * 8 + v) + 10u * (uint64_t)kind + (uint64_t)nsel);
                    char tag[96];
                    snprintf(tag, sizeof tag, "n_col=%d v=%d kind=%d N=%d", cf.n_col, v, kind, N);
                    run_case(&sp, N, &L, tag);
                    n_cases++;
                }
            }
            free(sp.data);
            vn_arena_release(a, mk);
        }
    }
    /* large n_col edge cases (fused multi-column path): n_col = 35 (e1550_smooth), 64, and 600 (> 512 dynamic bucket cap) */
    {
        const int32_t big_cols[3] = {35, 64, 600};
        for (int ic = 0; ic < 3; ic++) {
            for (int gapped = 0; gapped < 2; gapped++) {
                sp_cfg cf;
                memset(&cf, 0, sizeof cf);
                cf.n_col = big_cols[ic];
                cf.cdfd = (gapped ? -1.0 : 1.0) * 0x1p-23;
                cf.use_subbin = 1;
                cf.use_k0 = gapped;
                cf.gapped = gapped;
                int32_t ns_big = (cf.n_col > 100) ? 17 : n_seg;
                int32_t nb_big = (cf.n_col > 100) ? 64 : n_bins;
                size_t mk = vn_arena_mark(a);
                vn_segspectra sp = make_sp(a, ns_big, nb_big, pad, P, T_seg, &cf, 9000u + 19u * (uint64_t)(ic * 2 + gapped));
                for (int kind = 0; kind < 4; kind++) {
                    build_list(&L, &sp, kind, 9100u + 31u * (uint64_t)(ic * 8 + gapped * 4 + kind));
                    char tag[96];
                    snprintf(tag, sizeof tag, "large_ncol=%d gap=%d kind=%d", cf.n_col, gapped, kind);
                    run_case(&sp, ns_big, &L, tag);
                    n_cases++;
                }
                free(sp.data);
                vn_arena_release(a, mk);
            }
        }
    }
    /* single-column control (the n_col == 1 FFT-grid path is unchanged) */
    {
        sp_cfg cf;
        memset(&cf, 0, sizeof cf);
        cf.n_col = 1;
        cf.cdfd = 0x1p-23;
        size_t mk = vn_arena_mark(a);
        vn_segspectra sp = make_sp(a, n_seg, n_bins, pad, P, T_seg, &cf, 99u);
        sp.col_fd[0] = 0.0;
        /* build_list needs two columns for its spacing: use a 2-column twin for the fd values */
        sp_cfg cf2 = cf;
        cf2.n_col = 2;
        vn_segspectra sp2 = make_sp(a, n_seg, n_bins, pad, P, T_seg, &cf2, 98u);
        for (int kind = 0; kind < 2; kind++) {
            build_list(&L, &sp2, kind, 555u + (uint64_t)kind);
            run_case(&sp, n_seg, &L, "n_col=1 control");
            n_cases++;
        }
        free(sp.data);
        free(sp2.data);
        vn_arena_release(a, mk);
    }
    /* Clustered early-bail test: n >= 512 with >50% changing templates clustered after constant templates
     * (exercises Pass 0+1 early-bail ht[touched] cleanup, followed immediately by a constant-column call). */
    {
        sp_cfg cf;
        memset(&cf, 0, sizeof cf);
        cf.n_col = 128;
        cf.cdfd = 0x1p-23;
        cf.use_subbin = 1;
        size_t mk = vn_arena_mark(a);
        vn_segspectra sp = make_sp(a, 17, 64, pad, P, T_seg, &cf, 12345u);
        double span_t = fabs(sp.t_mid[sp.n_seg - 1] - sp.t_mid[0]);
        double d_col = fabs(sp.col_fd[1] - sp.col_fd[0]);
        int64_t nn = 640;
        L.n = nn;
        if (L.cap < nn) {
            L.cap = nn;
            L.f = (double *)realloc(L.f, (size_t)nn * sizeof(double));
            L.fd = (double *)realloc(L.fd, (size_t)nn * sizeof(double));
            L.fdd = (double *)realloc(L.fdd, (size_t)nn * sizeof(double));
        }
        double df = 1.0 / (sp.T_seg * (double)sp.P);
        for (int64_t i = 0; i < nn; i++) {
            L.f[i] = sp.f_het + (double)(16 + (i % 8)) * df + 0.25 * df;
            L.fd[i] = sp.col_fd[(int)(i % 64)];
            /* 100% of odd i + 40% of even i change column: pre-screen (step=2, even i) sees 40%<=50% and enters
             * Pass 0+1, then total 70%>50% triggers mid-loop early-bail ht[touched] cleanup! */
            int chg = (i & 1) || ((i % 10) < 4);
            L.fdd[i] = chg ? ((5.0 * d_col / span_t) * ((i & 2) ? 1.0 : -1.0)) : 0.0;
        }
        run_case(&sp, 17, &L, "clustered_early_bail_ht_cleanup");
        n_cases++;
        /* Immediately run an all-constant call on the same thread to verify ht[touched] was cleanly reset */
        for (int64_t i = 0; i < nn; i++) L.fdd[i] = 0.0;
        run_case(&sp, 17, &L, "post_early_bail_const_col");
        n_cases++;
        free(sp.data);
        vn_arena_release(a, mk);
    }
    printf("test_mcfg_edges: %d lists\n", n_cases);
    free(L.f);
    free(L.fd);
    free(L.fdd);
    vn_arena_destroy(a);
}

int main(void) {
    test_mcfg_lists();
    printf("test_mcfg_edges: %d checks, %d failed\n", n_check, n_fail);
    return n_fail ? 1 : 0;
}
