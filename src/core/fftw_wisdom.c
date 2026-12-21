/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Process-wide FFTW wisdom, see vn_fftw_wisdom.h. */
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "vn_fftw_lock.h"
#include "vn_fftw_wisdom.h"

#ifdef VN_HAVE_FFTW
#include <fftw3.h>

static int g_w_inited = 0;
static int g_w_loaded = 0;
static int g_w_policy = 0;
static int g_w_strict = 0;
static long g_w_hits = 0, g_w_misses = 0;
static char g_w_path[1024] = "";
static const char *g_w_record = NULL;

/* append s reduced to [A-Za-z0-9.] runs joined by '-' */
static void fp_append(char *dst, size_t cap, const char *s) {
    size_t k = strlen(dst);
    int sep = 0;
    for (; *s && k + 2 < cap; s++) {
        unsigned char c = (unsigned char)*s;
        if (isalnum(c) || c == '.') {
            if (sep && k > 0 && dst[k - 1] != '_') dst[k++] = '-';
            dst[k++] = (char)c;
            sep = 0;
        } else {
            sep = 1;
        }
    }
    dst[k] = '\0';
}

static void cpu_model(char *buf, size_t cap) {
    buf[0] = '\0';
    FILE *f = fopen("/proc/cpuinfo", "r");
    if (!f) return;
    char line[512];
    while (fgets(line, sizeof line, f)) {
        if (strncmp(line, "model name", 10) == 0) {
            char *p = strchr(line, ':');
            if (p) {
                p++;
                while (*p == ' ' || *p == '\t') p++;
                size_t l = strcspn(p, "\n");
                if (l >= cap) l = cap - 1;
                memcpy(buf, p, l);
                buf[l] = '\0';
            }
            break;
        }
    }
    fclose(f);
}

static int default_path(char *out, size_t cap) {
    const char *dir = getenv("VERNIER_FFTW_WISDOM_DIR");
    char d[768];
    if (dir && dir[0]) {
        snprintf(d, sizeof d, "%s", dir);
    } else {
        const char *xdg = getenv("XDG_CACHE_HOME");
        const char *home = getenv("HOME");
        if (xdg && xdg[0]) snprintf(d, sizeof d, "%s/vernier/fftw", xdg);
        else if (home && home[0]) snprintf(d, sizeof d, "%s/.cache/vernier/fftw", home);
        else return 0;
    }
    char model[256], fp[400] = "";
    cpu_model(model, sizeof model);
    fp_append(fp, sizeof fp, model[0] ? model : "unknown-cpu");
    size_t k = strlen(fp);
    if (k + 3 < sizeof fp) { fp[k] = '_'; fp[k + 1] = '_'; fp[k + 2] = '\0'; }
    fp_append(fp, sizeof fp, fftwf_version);
    int r = snprintf(out, cap, "%s/%s.wisdom", d, fp);
    return r > 0 && (size_t)r < cap;
}

int vn_x_fftw_wisdom_init_locked(void) {
    if (g_w_inited) return g_w_loaded;
    g_w_inited = 1;
    g_w_record = getenv("VERNIER_FFTW_RECORD");
    if (g_w_record && !g_w_record[0]) g_w_record = NULL;
    const char *mode = getenv("VERNIER_FFTW_MODE");
    const int mode_default = !mode || !mode[0] || strcmp(mode, "auto") == 0 || strcmp(mode, "adaptive") == 0 ||
                             strcmp(mode, "wisdom") == 0;
    const char *wp = getenv("VERNIER_FFTW_WISDOM");
    if (wp && (strcmp(wp, "none") == 0 || strcmp(wp, "0") == 0)) return 0;
    if (wp && wp[0]) {
        snprintf(g_w_path, sizeof g_w_path, "%s", wp);
    } else if (mode_default) {
        if (!default_path(g_w_path, sizeof g_w_path)) g_w_path[0] = '\0';
    }
    if (g_w_path[0]) g_w_loaded = fftwf_import_wisdom_from_filename(g_w_path) ? 1 : 0;
    g_w_policy = g_w_loaded && mode_default;
    g_w_strict = g_w_policy && mode && strcmp(mode, "wisdom") == 0;
    return g_w_loaded;
}

int vn_x_fftw_wisdom_init(void) {
    vn_x_fftw_lock();
    int r = vn_x_fftw_wisdom_init_locked();
    vn_x_fftw_unlock();
    return r;
}

int vn_x_fftw_wisdom_loaded(void) { return g_w_loaded; }
int vn_x_fftw_wisdom_policy(void) { return g_w_policy; }
int vn_x_fftw_wisdom_strict(void) { return g_w_strict; }
const char *vn_x_fftw_wisdom_path(void) { return g_w_loaded ? g_w_path : ""; }

void vn_x_fftw_wisdom_stats(long *hits, long *misses) {
    if (hits) *hits = g_w_hits;
    if (misses) *misses = g_w_misses;
}

int vn_x_fftw_wisdom_has_locked(int n, int sign, int inplace, unsigned uflags) {
    vn_x_fftw_wisdom_init_locked();
    uflags &= (unsigned)(FFTW_PRESERVE_INPUT | FFTW_DESTROY_INPUT | FFTW_UNALIGNED);
    int hit = 0;
    if (g_w_loaded && n > 0) {
        fftwf_complex *a = fftwf_alloc_complex((size_t)n);
        fftwf_complex *b = inplace ? a : fftwf_alloc_complex((size_t)n);
        if (a && b) {
            fftwf_plan p = fftwf_plan_dft_1d(n, a, b, sign, uflags | FFTW_PATIENT | FFTW_WISDOM_ONLY);
            if (p) {
                hit = 1;
                fftwf_destroy_plan(p);
            }
        }
        if (a) fftwf_free(a);
        if (!inplace && b) fftwf_free(b);
    }
    if (hit) g_w_hits++;
    else g_w_misses++;
    if (g_w_record) {
        FILE *f = fopen(g_w_record, "a");
        if (f) {
            fprintf(f, "%d %d %d %u %d\n", n, sign, inplace ? 1 : 0, uflags, hit);
            fclose(f);
        }
    }
    return hit;
}

#else

int vn_x_fftw_wisdom_init_locked(void) { return 0; }
int vn_x_fftw_wisdom_init(void) { return 0; }
int vn_x_fftw_wisdom_loaded(void) { return 0; }
int vn_x_fftw_wisdom_policy(void) { return 0; }
int vn_x_fftw_wisdom_strict(void) { return 0; }
int vn_x_fftw_wisdom_has_locked(int n, int sign, int inplace, unsigned uflags) {
    (void)n; (void)sign; (void)inplace; (void)uflags;
    return 0;
}
void vn_x_fftw_wisdom_stats(long *hits, long *misses) {
    if (hits) *hits = 0;
    if (misses) *misses = 0;
}
const char *vn_x_fftw_wisdom_path(void) { return ""; }

#endif
