/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * data.c -- the data set: SFT files (scanned, bins read per tile) or caller arrays, timing tables, noise floors,
 * line masks; and its layout hash (python twin: vernier.ephem.data_layout_sha256).
 */
#include <inttypes.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>
#if defined(__AVX2__) && !defined(VN_SCALAR)
#include <immintrin.h>
#endif

#include "prep_internal.h"
#include "../core/vn_fftw_lock.h"

static int cmp_entry_time(const void *a, const void *b) {
    double x = ((const vn_sft_entry *)a)->t_start, y = ((const vn_sft_entry *)b)->t_start;
    return (x > y) - (x < y);
}

static vn_status check_times(const vn_gps_t *t, int64_t n, double T) {
    for (int64_t i = 0; i < n; i++) {
        if (!isfinite(t[i])) {
            vn_x_set_error("vn_data_open: SFT %lld has non-finite timestamp", (long long)i);
            return VN_EINVAL;
        }
        if (i > 0 && !(t[i] >= t[i - 1] + T - 1e-6)) {
            vn_x_set_error("vn_data_open: SFT %lld timestamp %.6f overlaps or precedes previous %.6f + %.6f",
                           (long long)i, t[i], t[i - 1], T);
            return VN_EINVAL;  /* sorted, non-overlapping */
        }
    }
    return VN_OK;
}

vn_status vn_data_open(const vn_data_desc *desc, vn_data **out) {
    vn_x_clear_error();
    if (out) *out = NULL;
    if (!desc || !out || desc->n_det < 1 || desc->n_det > VN_MAX_DET) {
        vn_x_set_error("vn_data_open: invalid descriptor or detector count");
        return VN_EINVAL;
    }
    if (desc->source != VN_DATA_SFT_FILES && desc->source != VN_DATA_ARRAYS) {
        vn_x_set_error("vn_data_open: unknown data source %d", (int)desc->source);
        return VN_EINVAL;
    }
    if (desc->noise != VN_NOISE_KNOWN && desc->noise != VN_NOISE_RUNNING_MEDIAN) {
        vn_x_set_error("vn_data_open: unknown noise mode %d", (int)desc->noise);
        return VN_EINVAL;
    }
    if (desc->n_masks < 0 || (desc->n_masks > 0 && !desc->masks)) {
        vn_x_set_error("vn_data_open: invalid line mask specification");
        return VN_EINVAL;
    }
    vn_data *d = (vn_data *)calloc(1, sizeof *d);
    if (!d) return VN_ENOMEM;
    d->source = desc->source;
    d->n_det = desc->n_det;
    d->noise = desc->noise;
    vn_status st = VN_OK;
    for (int X = 0; X < d->n_det; X++) {
        d->sqrt_sn_known[X] = desc->sqrt_sn_known[X];
        d->det[X].timing = desc->timing[X];
    }
    if (desc->source == VN_DATA_ARRAYS) {
        for (int X = 0; X < d->n_det && st == VN_OK; X++) {
            const vn_sft_block *b = &desc->arrays[X];
            vn_data_det *dd = &d->det[X];
            if (b->n_sft < 1 || !(b->T_sft > 0) || !isfinite(b->T_sft) || b->n_bins < 1 || !b->t_start || !b->bins ||
                b->k0 < 0 || fabs(b->df * b->T_sft - 1.0) > 1e-9) {
                vn_x_set_error("vn_data_open: detector %d has invalid SFT array geometry or NULL buffers", X);
                st = VN_EINVAL;
                break;
            }
            if ((uint64_t)b->n_sft > (uint64_t)(SIZE_MAX / (size_t)b->n_bins)) {
                vn_x_set_error("vn_data_open: detector %d bin count overflows size_t", X);
                st = VN_ENOMEM;
                break;
            }
            for (int64_t s = 0; s < b->n_sft && st == VN_OK; s++) {
                const vn_cf32 *row = b->bins + (size_t)s * (size_t)b->n_bins;
                int32_t j = 0;
#if defined(__AVX2__) && !defined(VN_SCALAR)
                {
                    const float *fp = (const float *)row;
                    const int64_t nf = (int64_t)b->n_bins * 2;
                    const __m256i exp_mask = _mm256_set1_epi32(0x7F800000);
                    int64_t k = 0;
                    for (; k + 32 <= nf; k += 32) {
                        __m256i v0 = _mm256_loadu_si256((const __m256i *)(fp + k));
                        __m256i v1 = _mm256_loadu_si256((const __m256i *)(fp + k + 8));
                        __m256i v2 = _mm256_loadu_si256((const __m256i *)(fp + k + 16));
                        __m256i v3 = _mm256_loadu_si256((const __m256i *)(fp + k + 24));
                        __m256i b0 = _mm256_cmpeq_epi32(_mm256_and_si256(v0, exp_mask), exp_mask);
                        __m256i b1 = _mm256_cmpeq_epi32(_mm256_and_si256(v1, exp_mask), exp_mask);
                        __m256i b2 = _mm256_cmpeq_epi32(_mm256_and_si256(v2, exp_mask), exp_mask);
                        __m256i b3 = _mm256_cmpeq_epi32(_mm256_and_si256(v3, exp_mask), exp_mask);
                        __m256i any = _mm256_or_si256(_mm256_or_si256(b0, b1), _mm256_or_si256(b2, b3));
                        if (_mm256_movemask_epi8(any) != 0) break;
                    }
                    for (; k + 8 <= nf; k += 8) {
                        __m256i v = _mm256_loadu_si256((const __m256i *)(fp + k));
                        __m256i bad = _mm256_cmpeq_epi32(_mm256_and_si256(v, exp_mask), exp_mask);
                        if (_mm256_movemask_epi8(bad) != 0) break;
                    }
                    j = (int32_t)(k >> 1);
                }
#endif
                for (; j < b->n_bins; j++) {
                    if (!isfinite(row[j].re) || !isfinite(row[j].im)) {
                        vn_x_set_error("vn_data_open: non-finite SFT bin at detector %.2s sft=%lld bin=%d (k=%lld)",
                                       b->detector, (long long)s, (int)j, (long long)(b->k0 + j));
                        st = VN_EINVAL;
                        break;
                    }
                }
            }
            if (st != VN_OK) break;
            memcpy(dd->name, b->detector, 2);
            dd->n_sft = b->n_sft;
            dd->T_sft = b->T_sft;
            dd->k0 = b->k0;
            dd->n_bins = b->n_bins;
            dd->bins = b->bins;
            dd->t_start = (vn_gps_t *)malloc(sizeof(vn_gps_t) * (size_t)b->n_sft);
            if (!dd->t_start) { st = VN_ENOMEM; break; }
            memcpy(dd->t_start, b->t_start, sizeof(vn_gps_t) * (size_t)b->n_sft);
            st = check_times(dd->t_start, dd->n_sft, dd->T_sft);
            if (st == VN_OK && b->sqrt_sn) {
                dd->sqrt_sn = (double *)malloc(sizeof(double) * (size_t)b->n_sft);
                if (!dd->sqrt_sn) { st = VN_ENOMEM; break; }
                memcpy(dd->sqrt_sn, b->sqrt_sn, sizeof(double) * (size_t)b->n_sft);
                for (int64_t i = 0; i < b->n_sft; i++)
                    if (!(dd->sqrt_sn[i] > 0) || !isfinite(dd->sqrt_sn[i])) {
                        vn_x_set_error("vn_data_open: detector %d SFT %lld has non-positive or non-finite sqrt_sn",
                                       X, (long long)i);
                        st = VN_EINVAL;
                        break;
                    }
            }
        }
    } else {
        if (!desc->sft_paths || desc->n_paths < 1) {
            vn_x_set_error("vn_data_open: missing SFT paths");
            st = VN_EINVAL;
        }
        vn_sft_entry *all = NULL;
        int64_t n_all = 0;
        if (st == VN_OK) st = vn__sft_scan(desc->sft_paths, desc->n_paths, &all, &n_all);
        if (st == VN_OK) {
            d->n_paths = desc->n_paths;
            d->paths = (char **)calloc((size_t)desc->n_paths, sizeof(char *));
            if (!d->paths) st = VN_ENOMEM;
            for (int64_t p = 0; p < desc->n_paths && st == VN_OK; p++) {
                d->paths[p] = strdup(desc->sft_paths[p]);
                if (!d->paths[p]) st = VN_ENOMEM;
            }
        }
        /* detector names: desc->arrays[X].detector if given, else order of first appearance in the files */
        int n_named = 0;
        for (int X = 0; X < d->n_det && st == VN_OK; X++)
            if (desc->arrays[X].detector[0]) { memcpy(d->det[X].name, desc->arrays[X].detector, 2); n_named++; }
        if (st == VN_OK && n_named == 0) {
            int k = 0;
            for (int64_t i = 0; i < n_all && k < d->n_det; i++) {
                int seen = 0;
                for (int X = 0; X < k; X++) seen |= strncmp(d->det[X].name, all[i].detector, 2) == 0;
                if (!seen) memcpy(d->det[k++].name, all[i].detector, 2);
            }
            if (k != d->n_det) {
                vn_x_set_error("vn_data_open: found %d detectors in SFT files, expected %d", k, d->n_det);
                st = VN_EINVAL;
            }
        } else if (st == VN_OK && n_named != d->n_det) {
            vn_x_set_error("vn_data_open: %d detector names given, expected 0 or %d", n_named, d->n_det);
            st = VN_EINVAL;
        }
        for (int X = 0; X < d->n_det && st == VN_OK; X++) {
            vn_data_det *dd = &d->det[X];
            int64_t n = 0;
            for (int64_t i = 0; i < n_all; i++) n += strncmp(all[i].detector, dd->name, 2) == 0;
            if (n == 0) {
                vn_x_set_error("vn_data_open: no SFTs found for detector %.2s", dd->name);
                st = VN_EINVAL;
                break;
            }
            dd->ent = (vn_sft_entry *)malloc(sizeof(vn_sft_entry) * (size_t)n);
            dd->t_start = (vn_gps_t *)malloc(sizeof(vn_gps_t) * (size_t)n);
            if (!dd->ent || !dd->t_start) { st = VN_ENOMEM; break; }
            n = 0;
            for (int64_t i = 0; i < n_all; i++)
                if (strncmp(all[i].detector, dd->name, 2) == 0) dd->ent[n++] = all[i];
            qsort(dd->ent, (size_t)n, sizeof *dd->ent, cmp_entry_time);
            dd->n_sft = n;
            dd->T_sft = dd->ent[0].T_sft;
            dd->k0 = dd->ent[0].k0;
            dd->n_bins = dd->ent[0].n_bins;
            for (int64_t i = 0; i < n; i++) {
                dd->t_start[i] = dd->ent[i].t_start;
                if (dd->ent[i].T_sft != dd->T_sft) st = VN_EFORMAT;
                /* common bin range of all SFTs of the detector */
                int64_t k0 = dd->ent[i].k0 > dd->k0 ? dd->ent[i].k0 : dd->k0;
                int64_t k1a = dd->k0 + dd->n_bins, k1b = dd->ent[i].k0 + dd->ent[i].n_bins;
                int64_t k1 = k1a < k1b ? k1a : k1b;
                if (k1 <= k0) st = VN_EFORMAT;
                dd->k0 = k0;
                dd->n_bins = (int32_t)(k1 - k0);
            }
            if (st == VN_OK) st = check_times(dd->t_start, n, dd->T_sft);
        }
        free(all);
    }
    if (st == VN_OK && d->noise == VN_NOISE_KNOWN)
        for (int X = 0; X < d->n_det; X++)
            if (!d->det[X].sqrt_sn && !(d->sqrt_sn_known[X] > 0 && isfinite(d->sqrt_sn_known[X]))) {
                vn_x_set_error("vn_data_open: detector %d requires positive finite sqrt_sn_known", X);
                st = VN_EINVAL;
                break;
            }
    if (st == VN_OK && desc->n_masks > 0) {
        d->masks = (vn_line_mask *)malloc(sizeof(vn_line_mask) * (size_t)desc->n_masks);
        if (!d->masks) st = VN_ENOMEM;
        else {
            memcpy(d->masks, desc->masks, sizeof(vn_line_mask) * (size_t)desc->n_masks);
            d->n_masks = desc->n_masks;
            for (int64_t m = 0; m < d->n_masks; m++)
                if (d->masks[m].det < 0 || d->masks[m].det >= d->n_det || !(d->masks[m].f_hi >= d->masks[m].f_lo)) {
                    vn_x_set_error("vn_data_open: invalid line mask %lld", (long long)m);
                    st = VN_EINVAL;
                    break;
                }
        }
    }
    if (st != VN_OK) { vn_data_free(d); return st; }
    *out = d;
    return VN_OK;
}

void vn_data_free(vn_data *d) {
    if (!d) return;
    for (int X = 0; X < VN_MAX_DET; X++) {
        free(d->det[X].t_start);
        free(d->det[X].sqrt_sn);
        free(d->det[X].ent);
    }
    if (d->paths)
        for (int64_t p = 0; p < d->n_paths; p++) free(d->paths[p]);
    free(d->paths);
    free(d->masks);
    free(d);
}

/* Canonical bytes (vernier-data-layout/1), identical to python/vernier/ephem.py data_layout_sha256:
 *   "vernier-data-layout/1\n"
 *   per detector X: "det <name> tsft <%.17g> nsft <n> noise <known|running_median>\n",
 *                   t_start as little-endian int64 GPS nanoseconds [n],
 *                   noise floors: per-SFT sqrt_sn as LE fp64 [n] if given, else for "known" sqrt_sn_known[X] (fp64)
 *   per mask: "mask <det> <f_lo> <f_hi> <t_lo> <t_hi>\n" (%.17g) */
vn_status vn_data_layout_sha256(const vn_data *d, char out[VN_SHA256_HEX]) {
    if (out) out[0] = '\0';
    if (!d || !out) return VN_EINVAL;
    vn_data *dm = (vn_data *)d;
    if (__atomic_load_n(&dm->layout_sha_valid, __ATOMIC_ACQUIRE)) {
        memcpy(out, dm->layout_sha, VN_SHA256_HEX);
        return VN_OK;
    }
    vn_sha256_ctx c;
    vn__sha256_init(&c);
    const char *magic = "vernier-data-layout/1\n";
    vn__sha256_update(&c, magic, strlen(magic));
    char line[256];
    for (int X = 0; X < d->n_det; X++) {
        const vn_data_det *dd = &d->det[X];
        int n = snprintf(line, sizeof line, "det %.2s tsft %.17g nsft %" PRId64 " noise %s\n", dd->name, dd->T_sft,
                         dd->n_sft, d->noise == VN_NOISE_KNOWN ? "known" : "running_median");
        vn__sha256_update(&c, line, (size_t)n);
        uint8_t buf[512];
        size_t pos = 0;
        for (int64_t i = 0; i < dd->n_sft; i++) {
            uint64_t ns = (uint64_t)(int64_t)llround(dd->t_start[i] * 1e9);
            for (int k = 0; k < 8; k++) buf[pos++] = (uint8_t)(ns >> (8 * k));
            if (pos == sizeof buf) {
                vn__sha256_update(&c, buf, pos);
                pos = 0;
            }
        }
        if (pos > 0) vn__sha256_update(&c, buf, pos);
        if (dd->sqrt_sn) vn__sha256_update(&c, dd->sqrt_sn, sizeof(double) * (size_t)dd->n_sft);
        else if (d->noise == VN_NOISE_KNOWN) vn__sha256_update(&c, &d->sqrt_sn_known[X], sizeof(double));
    }
    for (int64_t m = 0; m < d->n_masks; m++) {
        const vn_line_mask *k = &d->masks[m];
        int n = snprintf(line, sizeof line, "mask %d %.17g %.17g %.17g %.17g\n", (int)k->det, k->f_lo, k->f_hi,
                         k->t_lo, k->t_hi);
        vn__sha256_update(&c, line, (size_t)n);
    }
    char tmp[VN_SHA256_HEX];
    vn__sha256_hex(&c, tmp);
    vn_x_fftw_lock();
    if (!__atomic_load_n(&dm->layout_sha_valid, __ATOMIC_RELAXED)) {
        memcpy(dm->layout_sha, tmp, VN_SHA256_HEX);
        __atomic_store_n(&dm->layout_sha_valid, 1, __ATOMIC_RELEASE);
    }
    vn_x_fftw_unlock();
    memcpy(out, tmp, VN_SHA256_HEX);
    return VN_OK;
}

vn_status vn_x_data_span(const vn_data *d, double *t_lo, double *t_hi) {
    if (!d || d->n_det < 1) return VN_EINVAL;
    double lo = INFINITY, hi = -INFINITY;
    for (int X = 0; X < d->n_det; X++) {
        const vn_data_det *dd = &d->det[X];
        if (dd->n_sft < 1 || !dd->t_start) return VN_EINVAL;
        double a = dd->t_start[0];
        double b = dd->t_start[dd->n_sft - 1] + dd->T_sft;
        if (a < lo) lo = a;
        if (b > hi) hi = b;
    }
    if (t_lo) *t_lo = lo;
    if (t_hi) *t_hi = hi;
    return VN_OK;
}
