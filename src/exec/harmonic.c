/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Multi-harmonic MAXPLUS_TRACK tile executor. Internal entry point (prefix vn_x_).
 *
 * plans[h], datas[h] (h = 0..n_h-1) describe the same search at harmonic harm[h] (harm[0] = 1): plans[h] has the box
 * of plans[0] scaled by harm[h] in f (and fd, fdd), one spectra provider (power) and stage 0 = MAXPLUS_TRACK; the
 * bins of provider h must be harm[h]-times the fundamental bins (vn_segspectra_harmonic_sum). Per harmonic: the
 * executor's prep rule (I10 tile rate), the provider, then the harmonic sum, the bank and the MAXPLUS_TRACK full-bank
 * combine of plans[0] stage 0 on the sum, and the traceback of the best survivor. With n_h = 1 this is the ordinary
 * single-harmonic stage 0 (same kernels as vn_execute_tile). Outputs: best track statistic, its end frequency, its
 * path (physical frequency per block, [N]), the survivor count and the time per phase (ns: prep, spectra, sum,
 * combine + traceback). */
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <omp.h>

#include "exec_internal.h"

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return 1e9 * (double)ts.tv_sec + (double)ts.tv_nsec;
}

vn_status vn_x_track_harmonics(const vn_plan *const *plans, const vn_data *const *datas, const int32_t *harm,
                               int32_t n_h, int64_t tile, int32_t nthreads, float *best_stat, double *best_f,
                               double *path_f, int64_t *n_surv, double *ns_phase) {
    if (!plans || !datas || !harm || n_h < 1 || n_h > 8 || harm[0] != 1) return VN_EINVAL;
    if (nthreads > 0) omp_set_num_threads(nthreads);
    const vn_plan *p0 = plans[0];
    if (p0->n_stages < 1 || p0->stages[0].combine.kind != VN_COMB_MAXPLUS_TRACK) return VN_EINVAL;
    vn_status st = VN_OK;
    vn_arena *A[8] = {0}, *Asum = NULL;
    vn_segspectra sp[8];
    const vn_segspectra *spp[8];
    vn_tile_geom g[8];
    vn_counters C;
    vn_counters_zero(&C);
    double t_prep = 0, t_spec = 0, t_sum = 0, t_comb = 0, t0;
    memset(sp, 0, sizeof sp);
    for (int32_t h = 0; h < n_h; h++) {
        const vn_plan *p = plans[h];
        if ((st = vn_plan_tile(p, datas[h], tile, &g[h])) != VN_OK) { vn_x_set_error("harmonic %d: tile", h); goto done; }
        vn_prep_spec prep = p->prep;
        double fs = vn_x_tile_fs(p, &g[h]);
        if (fs < 0.0) { st = VN_ECONFORM; goto done; }
        if (g[h].band_hz > 0.0) prep.fs_over_band = fs / g[h].band_hz;
        if ((st = vn_arena_create(0, &A[h])) != VN_OK) goto done;
        vn_bandseries bs;
        memset(&bs, 0, sizeof bs);
        t0 = now_ns();
        st = vn_prep_bandseries(datas[h], &prep, &p->box, &g[h], A[h], &bs, &C);
        t_prep += now_ns() - t0;
        if (st != VN_OK) { vn_x_set_error("harmonic %d: prep", h); goto done; }
        vn_rng_stream rs = vn_rng_stream_make(p->seed, 0u, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, p->spectra[0].rng_stream);
        t0 = now_ns();
        st = vn_spectra(&p->spectra[0], &bs, &g[h], &rs, A[h], &sp[h], &C);
        t_spec += now_ns() - t0;
        if (st != VN_OK) { vn_x_set_error("harmonic %d: spectra", h); goto done; }
        spp[h] = &sp[h];
    }
    vn_segspectra sum;
    if ((st = vn_arena_create(0, &Asum)) != VN_OK) goto done;
    t0 = now_ns();
    if (n_h > 1) {
        int64_t unc = 0;
        st = vn_segspectra_harmonic_sum(spp, harm, n_h, Asum, &sum, &unc, &C);
        if (st != VN_OK) { vn_x_set_error("harmonic sum"); goto done; }
        if (unc > 0) { vn_x_set_error("harmonic sum: %lld uncovered bins", (long long)unc); st = VN_ERANGE; goto done; }
    } else {
        sum = sp[0];
    }
    t_sum = now_ns() - t0;
    {
        const vn_stage_spec *S = &p0->stages[0];
        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        vn_rng_stream rb = vn_rng_stream_make(p0->seed, 0u, VN_RNG_TILE_BOX, VN_RNG_BANK_SHIFT, S->bank.rng_stream);
        if ((st = vn_bank_realise(S, &p0->box, &g[0], &rb, &bank)) != VN_OK) { vn_x_set_error("bank"); goto done; }
        vn_survivors surv;
        memset(&surv, 0, sizeof surv);
        t0 = now_ns();
        st = vn_combine_full_bank_x(&S->combine, &sum, &bank, &p0->box, &g[0], &S->select, Asum, &surv, &C);
        if (st != VN_OK) { vn_x_set_error("combine"); goto done; }
        if (n_surv) *n_surv = surv.t.n;
        if (surv.t.n > 0) {
            int64_t ib = 0;
            for (int64_t i = 1; i < surv.t.n; i++) if (surv.stat[i] > surv.stat[ib]) ib = i;
            if (best_stat) *best_stat = surv.stat[ib];
            if (best_f) *best_f = g[0].f_c + surv.t.lam[0][ib];
            if (path_f) {
                int32_t N = S->combine.N;
                int32_t *path = (int32_t *)malloc(sizeof(int32_t) * (size_t)N);
                if (!path) { st = VN_ENOMEM; goto done; }
                st = vn_maxplus_traceback(&S->combine, &sum, &surv, ib, path, &C);
                if (st == VN_OK) {
                    double dfc = 1.0 / ((double)sum.P * sum.T_seg) / (double)(S->combine.G > 0 ? S->combine.G : 1);
                    double f_base = surv.t.lam[0][ib] - (double)surv.aux[ib] * dfc;
                    for (int32_t k = 0; k < N; k++) path_f[k] = g[0].f_c + f_base + (double)path[k] * dfc;
                }
                free(path);
                if (st != VN_OK) goto done;
            }
        } else {
            if (best_stat) *best_stat = -INFINITY;
            if (best_f) *best_f = NAN;
        }
        t_comb = now_ns() - t0;
    }
done:
    if (ns_phase) { ns_phase[0] = t_prep; ns_phase[1] = t_spec; ns_phase[2] = t_sum; ns_phase[3] = t_comb; }
    for (int32_t h = 0; h < 8; h++) if (A[h]) vn_arena_destroy(A[h]);
    if (Asum) vn_arena_destroy(Asum);
    return st;
}
