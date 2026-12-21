/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Synthetic mock primitives for executor tests, selected with vn_x_exec_mock(1, ...). They follow the calling
 * conventions the executor assumes and produce a small, deterministic search:
 *  - prep: a 1024-sample band series of zeros; counts pass_sample;
 *  - spectra: power spectra [n_seg][n_col][stride] of chi2_2 noise (Philox, keyed by plan seed, provider, tile);
 *  - stage-0 bank: VN_X_MOCK_NB0 x VN_X_MOCK_NC0 cells over the tile (f x fd); full bank = row sums over segments;
 *  - children: the 2 x 2 refinement of each parent (m = 4), lattice step halved per stage;
 *  - combine_list: sum over N_k segments at hashed spectrum positions;
 *  - a synthetic signal at stage-0 cell (J0, C0) of every tile whose (2p0, 2p1) descendants carry it (tag bit in
 *    shift_id), so the lineage, chains and candidates can be checked;
 *  - select: per-tile cap with declare / drop_lowest / error; sort by coordinates. */
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "exec_internal.h"

#define MOCK_NSAMP 1024
#define MOCK_NBINS 64

static float chi2_2(const vn_rng_stream *rs, uint64_t idx) {
    double u = vn_rng_u01(rs, idx);
    return (float)(-2.0 * log1p(-u));
}

static vn_status m_data_sha(const vn_data *d, char *out) {
    (void)d;
    if (!out) return VN_EINVAL;
    static const char tag[] = "vernier-mock-data/1";
    vn_sha256_hex(tag, sizeof tag - 1, out);
    return VN_OK;
}

static vn_status m_prep(const vn_data *d, const vn_prep_spec *spec, const vn_box *box, const vn_tile_geom *tile,
                        vn_arena *a, vn_bandseries *out, vn_counters *cnt) {
    (void)d;
    if (!spec || !box || !tile || !a || !out) return VN_EINVAL;
    if (vn_x_mock_crash_tile >= 0 && tile->id == vn_x_mock_crash_tile) _exit(77); /* killed-tile tests */
    memset(out, 0, sizeof *out);
    out->n_det = 1;
    out->n_chan = 1;
    out->merged = 1;
    out->n_samp = MOCK_NSAMP;
    out->stride = MOCK_NSAMP;
    out->dt = 1.0 / (spec->fs_over_band * (tile->band_hz > 0 ? tile->band_hz : 1.0));
    out->f_het = tile->f_c;
    out->ref_time_gps = box->ref_time_gps;
    out->scale[0] = 1.0;
    out->re = vn_arena_alloc(a, MOCK_NSAMP * sizeof(float), 0);
    out->im = vn_arena_alloc(a, MOCK_NSAMP * sizeof(float), 0);
    out->weight = vn_arena_alloc(a, 2 * MOCK_NSAMP * sizeof(float), 0);
    out->valid = vn_arena_alloc(a, MOCK_NSAMP / 64 * sizeof(uint64_t), 0);
    if (!out->re || !out->im || !out->weight || !out->valid) return VN_ENOMEM;
    memset(out->re, 0, MOCK_NSAMP * sizeof(float));
    memset(out->im, 0, MOCK_NSAMP * sizeof(float));
    for (int i = 0; i < 2 * MOCK_NSAMP; i++) out->weight[i] = 1.0f;
    memset(out->valid, 0xff, MOCK_NSAMP / 64 * sizeof(uint64_t));
    vn_count(cnt, VN_U_PASS_SAMPLE, MOCK_NSAMP);
    vn_count(cnt, VN_U_SERIES_IN, MOCK_NSAMP);
    return VN_OK;
}

static vn_status fill_spectra(const vn_spectra_spec *spec, const vn_tile_geom *tile, const vn_rng_stream *rng,
                              vn_arena *a, vn_segspectra *out, vn_counters *cnt, int lazy) {
    memset(out, 0, sizeof *out);
    out->emit = VN_EMIT_POWER;
    out->n_seg = spec->n_seg > 0 ? spec->n_seg : 1;
    out->n_col = spec->n_col_fd * spec->n_col_fdd;
    out->n_bins = MOCK_NBINS;
    out->pad_bins = spec->pad_bins;
    out->P = spec->P;
    out->n_det_out = 1;
    out->stride = VN_ROUND_UP(MOCK_NBINS + 2 * spec->pad_bins, VN_ROW_PAD_FLOATS);
    out->T_seg = spec->T_seg;
    out->f_het = tile->f_c;
    size_t nrow = (size_t)out->n_seg * (size_t)out->n_col;
    out->data = vn_arena_alloc(a, nrow * (size_t)out->stride * sizeof(float), 0);
    out->seg_active = vn_arena_alloc(a, (size_t)out->n_seg, 0);
    out->t_mid = vn_arena_alloc(a, (size_t)out->n_seg * sizeof(double), 0);
    if (!out->data || !out->seg_active || !out->t_mid) return VN_ENOMEM;
    memset(out->seg_active, 1, (size_t)out->n_seg);
    /* segment midpoints: n_seg contiguous segments centred on refTime (segment-subset views use them) */
    for (int32_t s = 0; s < out->n_seg; s++) out->t_mid[s] = ((double)s + 0.5 - 0.5 * (double)out->n_seg) * spec->T_seg;
    vn_rng_stream rs = rng ? *rng : vn_rng_stream_make(0, (uint32_t)spec->index, VN_RNG_TILE_BOX, VN_RNG_TEST, 0);
    uint64_t tbase = (uint64_t)tile->id << 40;
#pragma omp parallel for schedule(static)
    for (int64_t row = 0; row < (int64_t)nrow; row++) {
        float *r = out->data + row * out->stride;
        for (int64_t j = 0; j < out->stride; j++) r[j] = chi2_2(&rs, tbase + (uint64_t)(row * out->stride + j));
    }
    int64_t nfft = 2 * MOCK_NBINS * spec->P;
    vn_count_fft(cnt, nfft, nrow);
    vn_count(cnt, lazy ? VN_U_ZOOM_SAMPLE : VN_U_DEMOD_SAMPLE, (uint64_t)nrow * (uint64_t)nfft);
    return VN_OK;
}

static vn_status m_spectra(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                           const vn_rng_stream *rng, vn_arena *a, vn_segspectra *out, vn_counters *cnt) {
    if (!spec || !bs || !tile || !a || !out) return VN_EINVAL;
    return fill_spectra(spec, tile, rng, a, out, cnt, 0);
}

static vn_status m_spectra_lazy(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                                const vn_spectra_request *req, int64_t n_req, vn_arena *a, vn_segspectra *out,
                                vn_counters *cnt) {
    if (!spec || !bs || !tile || (!req && n_req) || !a || !out) return VN_EINVAL;
    for (int64_t i = 0; i < n_req; i++)
        if (req[i].bin_hi < req[i].bin_lo || req[i].seg < 0 || req[i].seg >= spec->n_seg) return VN_EINVAL;
    vn_rng_stream rs = vn_rng_stream_make(0, (uint32_t)spec->index, VN_RNG_TILE_BOX, VN_RNG_TEST, 1);
    return fill_spectra(spec, tile, &rs, a, out, cnt, 1);
}

static void cell(const vn_bank_tile *b, int64_t i, int64_t c, double lam[VN_NPHYS]) {
    lam[0] = b->origin[0] + b->gen[0][0] * ((double)i + b->shift[0]);
    lam[1] = b->origin[1] + b->gen[1][1] * ((double)c + b->shift[1]);
    lam[2] = 0.0;
}

static vn_status m_bank_realise(const vn_stage_spec *st, const vn_box *box, const vn_tile_geom *tile,
                                const vn_rng_stream *rng, vn_bank_tile *out) {
    if (!st || !box || !tile || !rng || !out) return VN_EINVAL;
    memset(out, 0, sizeof *out);
    out->kind = st->bank.kind;
    out->ndim = 2;
    double scale = ldexp(1.0, -st->k);
    double W = tile->f[1] - tile->f[0], H = tile->fd[1] - tile->fd[0];
    if (!(H > 0)) H = 1e-12;
    out->gen[0][0] = W / VN_X_MOCK_NB0 * scale;
    out->gen[1][1] = H / VN_X_MOCK_NC0 * scale;
    out->gen[2][2] = 1.0;
    out->origin[0] = tile->f[0] - tile->f_c;
    out->origin[1] = tile->fd[0] - tile->fd_c;
    out->shift[0] = out->shift[1] = 0.5; /* cell centres */
    out->lo[0] = out->lo[1] = 0;
    out->hi[0] = VN_X_MOCK_NB0 << st->k;
    out->hi[1] = VN_X_MOCK_NC0 << st->k;
    out->shift_id = (uint32_t)(vn_rng_u01(rng, 0) * 65536.0); /* replayable draw */
    return VN_OK;
}

static vn_status m_bank_count(const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile, int64_t *n) {
    if (!bank || !box || !tile || !n) return VN_EINVAL;
    *n = (int64_t)(bank->hi[0] - bank->lo[0]) * (bank->hi[1] - bank->lo[1]);
    return VN_OK;
}

static float row_sum(const vn_segspectra *sp, int32_t nterm, int64_t bin, int64_t col, uint32_t salt) {
    float acc = 0.0f;
    for (int32_t s = 0; s < nterm; s++) {
        uint64_t h = (uint64_t)bin * 0x9e3779b97f4a7c15ull ^ (uint64_t)col * 0xc2b2ae3d27d4eb4full ^
                     ((uint64_t)s + 1) * 0x165667b19e3779f9ull ^ salt;
        h ^= h >> 29;
        int64_t seg = s % sp->n_seg;
        int64_t c = salt ? (int64_t)((h >> 7) % (uint64_t)sp->n_col) : col % sp->n_col;
        int64_t j = salt ? (int64_t)((h >> 23) % (uint64_t)sp->n_bins) : bin % sp->n_bins;
        acc += sp->data[(seg * sp->n_col + c) * sp->stride + sp->pad_bins + j];
    }
    return acc;
}

static vn_status m_full_bank(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_bank_tile *bank,
                             const vn_box *box, const vn_tile_geom *tile, const vn_select_spec *sel, vn_arena *a,
                             vn_survivors *out, vn_counters *cnt) {
    (void)box;
    (void)tile;
    if (!spec || !sp || !bank || !sel || !a || !out) return VN_EINVAL;
    int64_t nb = bank->hi[0] - bank->lo[0], nc = bank->hi[1] - bank->lo[1];
    int32_t N = spec->N > 0 ? spec->N : 1;
    int64_t *cnt_col = calloc((size_t)nc + 1, sizeof *cnt_col);
    if (!cnt_col) return VN_ENOMEM;
    const float x = sel->x;
#pragma omp parallel for schedule(static)
    for (int64_t c = 0; c < nc; c++) {
        int64_t k = 0;
        for (int64_t i = 0; i < nb; i++) {
            float s = row_sum(sp, N, i, c, 0);
            if (i == VN_X_MOCK_J0 && c == VN_X_MOCK_C0) s += VN_X_MOCK_AMP * (float)N;
            k += VN_PASSES(s, x);
        }
        cnt_col[c + 1] = k;
    }
    for (int64_t c = 0; c < nc; c++) cnt_col[c + 1] += cnt_col[c];
    vn_status st = vn_survivors_alloc(a, cnt_col[nc], 0, out);
    if (st != VN_OK) { free(cnt_col); return st; }
#pragma omp parallel for schedule(static)
    for (int64_t c = 0; c < nc; c++) {
        int64_t w = cnt_col[c];
        for (int64_t i = 0; i < nb; i++) {
            float s = row_sum(sp, N, i, c, 0);
            int inj = i == VN_X_MOCK_J0 && c == VN_X_MOCK_C0;
            if (inj) s += VN_X_MOCK_AMP * (float)N;
            if (!VN_PASSES(s, x)) continue;
            double lam[VN_NPHYS];
            cell(bank, i, c, lam);
            out->t.c[0][w] = (int32_t)i;
            out->t.c[1][w] = (int32_t)c;
            out->t.c[2][w] = out->t.c[3][w] = 0;
            for (int d = 0; d < VN_NPHYS; d++) out->t.lam[d][w] = lam[d];
            out->t.parent[w] = -1;
            out->t.shift_id[w] = bank->shift_id | (inj ? VN_X_MOCK_TAG : 0u);
            out->stat[w] = s;
            out->flags[w] = 0;
            out->cluster[w] = 0;
            out->aux[w] = 0;
            w++;
        }
    }
    out->t.n = cnt_col[nc];
    free(cnt_col);
    vn_count(cnt, VN_U_TEMPLATE, (uint64_t)(nb * nc));
    vn_count(cnt, VN_U_SUM_TERM, (uint64_t)(nb * nc * N));
    return VN_OK;
}

static vn_status m_children(const vn_stage_spec *cs, const vn_bank_tile *cb, const vn_stage_spec *ps,
                            const vn_survivors *par, int64_t i0, int64_t i1, const vn_box *box,
                            const vn_tile_geom *tile, vn_arena *a, vn_templates *out, vn_counters *cnt,
                            int64_t *max_children) {
    (void)box;
    (void)tile;
    if (!cs || !cb || !ps || !par || !a || !out || i0 < 0 || i1 < i0 || i1 > par->t.n) return VN_EINVAL;
    if (max_children) *max_children = i1 > i0 ? 4 : 0;
    if (cs->bank.m_max > 0 && cs->bank.m_max < 4) return VN_ECONFORM;
    int64_t n = 4 * (i1 - i0);
    vn_status st = vn_templates_alloc(a, n, out);
    if (st != VN_OK) return st;
    int64_t w = 0;
    for (int64_t p = i0; p < i1; p++)
        for (int q = 0; q < 4; q++) {
            int64_t c0 = 2 * (int64_t)par->t.c[0][p] + (q & 1), c1 = 2 * (int64_t)par->t.c[1][p] + (q >> 1);
            double lam[VN_NPHYS];
            cell(cb, c0, c1, lam);
            out->c[0][w] = (int32_t)c0;
            out->c[1][w] = (int32_t)c1;
            out->c[2][w] = out->c[3][w] = 0;
            for (int d = 0; d < VN_NPHYS; d++) out->lam[d][w] = lam[d];
            out->parent[w] = p;
            int tag = (par->t.shift_id[p] & VN_X_MOCK_TAG) && q == 0;
            out->shift_id[w] = cb->shift_id | (tag ? VN_X_MOCK_TAG : 0u);
            w++;
        }
    out->n = n;
    vn_count(cnt, VN_U_CHILD, (uint64_t)n);
    return VN_OK;
}

static vn_status m_combine_list(const vn_combine_spec *spec, const vn_segspectra *sp, const vn_templates *tpl,
                                float *stat, vn_counters *cnt) {
    if (!spec || !sp || !tpl || !stat) return VN_EINVAL;
    int32_t N = spec->N > 0 ? spec->N : 1;
    for (int64_t j = 0; j < tpl->n; j++) {
        float s = row_sum(sp, N, tpl->c[0][j], tpl->c[1][j], 0x5bd1e995u);
        if (tpl->shift_id[j] & VN_X_MOCK_TAG) s += VN_X_MOCK_AMP * (float)N;
        stat[j] = s;
    }
    vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
    vn_count(cnt, VN_U_CHILD_TERM, (uint64_t)tpl->n * (uint64_t)N);
    return VN_OK;
}

static const float *g_by_stat;
static int cmp_stat_desc(const void *a, const void *b) {
    int64_t i = *(const int64_t *)a, j = *(const int64_t *)b;
    if (g_by_stat[i] != g_by_stat[j]) return g_by_stat[i] > g_by_stat[j] ? -1 : 1;
    return i < j ? -1 : (i > j);
}

static vn_status m_select(const vn_select_spec *spec, vn_survivors *s, vn_arena *a, vn_select_stats *st,
                          vn_counters *cnt) {
    if (!spec || !s || !a || !st) return VN_EINVAL;
    memset(st, 0, sizeof *st);
    st->n_in = s->t.n;
    vn_count(cnt, VN_U_SURVIVOR, (uint64_t)s->t.n);
    if (spec->cap_per_tile > 0 && s->t.n > spec->cap_per_tile) {
        if (spec->overflow == VN_OVF_ERROR) return VN_ECAP;
        st->n_overflows = 1;
        vn_count(cnt, VN_U_CAP_OVERFLOW, 1);
        if (spec->overflow == VN_OVF_DECLARE) {
            for (int64_t i = 0; i < s->t.n; i++) {
                s->flags[i] |= VN_SF_CAP_DECLARED;
                s->cluster[i] = 1;
            }
            st->n_clusters = 1;
            st->n_declared = 1;
        } else { /* drop_lowest: keep the cap loudest (uncertified runs only) */
            int64_t *perm = malloc((size_t)s->t.n * sizeof *perm);
            if (!perm) return VN_ENOMEM;
            for (int64_t i = 0; i < s->t.n; i++) perm[i] = i;
#pragma omp critical(vn_x_mock_sort)
            {
                g_by_stat = s->stat;
                qsort(perm, (size_t)s->t.n, sizeof *perm, cmp_stat_desc);
            }
            vn_status r = vn_x_survivors_permute(s, perm, spec->cap_per_tile);
            free(perm);
            if (r != VN_OK) return r;
        }
    }
    st->n_out = s->t.n;
    return VN_OK;
}

static vn_status m_sort(vn_survivors *s, vn_arena *scratch) {
    (void)scratch;
    return vn_x_survivors_sort_coords(s);
}

static int m_contains(const vn_bank_tile *b, const vn_box *box, const vn_tile_geom *tile, const int32_t *c, int tf) {
    (void)b, (void)box, (void)tile, (void)c, (void)tf;
    return 1; /* the mock bank is a rectangle inside the tile */
}

const vn_x_prims vn_x_prims_mock = {
    "mock", m_data_sha, m_prep, m_spectra, m_spectra_lazy, m_full_bank, m_combine_list,
    m_bank_realise, m_bank_count, m_children, m_contains, m_select, m_sort,
};
