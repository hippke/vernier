/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Plan decoder: vernier-plan/1 JSON -> the public spec structs of vernier.h.
 *
 * Enforces the JSON Schema (python/vernier/schemas/plan-1.schema.json: types, required fields, no unknown fields,
 * enums, ranges, patterns) and the semantic rules of python/vernier/plan.py check_semantics, plus two rules of the
 * C side: FFT sizes must fall into a size class (vn_fft_class) and the age rules of fd and fdd share one tau_s
 * (vn_box has one). Violations give VN_ESCHEMA, malformed JSON VN_EFORMAT; vn_x_last_error() has the messages.
 * The plan hash is the SHA-256 of the exact bytes passed (Python passes plan.canonical_bytes). */
#include <math.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "exec_internal.h"
#include "../prep/mask_fill.h"

/* 5-smooth P: a provider oversampling P is valid when it is r 2^k <= 64 with r in {1, 3, 5, 9}, i.e. an FFT
 * size class of fft_cache.c (powers of 2 as before); the segment FFT length n P then stays in a size class. */
static inline int vn__spec_P_ok(int64_t P) { return P >= 1 && P <= 64 && vn_fft_class(P) >= 0; }

/* ---- error messages ---------------------------------------------------------------------------------------------- */
static _Thread_local char g_err[4096];

const char *vn_x_last_error(void) { return g_err; }

void vn_x_clear_error(void) { g_err[0] = '\0'; }

void vn_x_set_error(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(g_err, sizeof g_err, fmt, ap);
    va_end(ap);
}

typedef struct {
    char msg[4096];
    size_t len;
    int n;
} perr;

static void E(perr *e, const char *fmt, ...) {
    e->n++;
    if (e->len + 8 >= sizeof e->msg) return;
    if (e->len) e->msg[e->len++] = '\n';
    va_list ap;
    va_start(ap, fmt);
    int w = vsnprintf(e->msg + e->len, sizeof e->msg - e->len, fmt, ap);
    va_end(ap);
    if (w > 0) e->len += (size_t)w < sizeof e->msg - e->len ? (size_t)w : sizeof e->msg - e->len - 1;
}

/* ---- typed accessors with schema checks ------------------------------------------------------------------------ */
static const char *TYPE_NAMES[] = {"null", "boolean", "number", "string", "array", "object"};

static int is_obj(perr *e, const vj_node *v, const char *path) {
    if (!v || v->type != VJ_OBJ) {
        E(e, "%s: expected object, got %s", path, v ? TYPE_NAMES[v->type] : "nothing");
        return 0;
    }
    return 1;
}

static int keys_ok(perr *e, const vj_node *o, const char *path, const char *const *allowed) {
    int ok = 1;
    for (int i = 0; i < o->n; i++) {
        int found = 0;
        for (const char *const *a = allowed; *a; a++)
            if (strcmp(o->keys[i], *a) == 0) { found = 1; break; }
        if (!found) {
            E(e, "%s: additional property '%s' is not allowed", path, o->keys[i]);
            ok = 0;
        }
    }
    return ok;
}

static const vj_node *req(perr *e, const vj_node *o, const char *key, const char *path) {
    const vj_node *v = vj_get(o, key);
    if (!v) E(e, "%s: '%s' is a required property", path, key);
    return v;
}

static int num(perr *e, const vj_node *v, const char *path, double *out) {
    if (!v || v->type != VJ_NUM) {
        E(e, "%s: expected number", path);
        return 0;
    }
    *out = v->num;
    return 1;
}

static int integer(perr *e, const vj_node *v, const char *path, int64_t lo, int64_t hi, int64_t *out) {
    if (!v || v->type != VJ_NUM) { E(e, "%s: expected integer", path); return 0; }
    int64_t x;
    if (v->is_int) {
        if (v->mag > (uint64_t)INT64_MAX) { E(e, "%s: integer out of range", path); return 0; }
        x = v->neg ? -(int64_t)v->mag : (int64_t)v->mag;
    } else {
        if (!(v->num == floor(v->num)) || fabs(v->num) > 9.0e15) { E(e, "%s: expected integer", path); return 0; }
        x = (int64_t)v->num;
    }
    if (x < lo || x > hi) {
        E(e, "%s: %lld out of range [%lld, %lld]", path, (long long)x, (long long)lo, (long long)hi);
        return 0;
    }
    *out = x;
    return 1;
}

static int boolean(perr *e, const vj_node *v, const char *path, int32_t *out) {
    if (!v || v->type != VJ_BOOL) { E(e, "%s: expected boolean", path); return 0; }
    *out = v->b;
    return 1;
}

static int str_enum(perr *e, const vj_node *v, const char *path, const char *const *names, int *idx) {
    if (!v || v->type != VJ_STR) { E(e, "%s: expected string", path); return 0; }
    for (int i = 0; names[i]; i++)
        if (strcmp(v->str, names[i]) == 0 && strlen(names[i]) == v->len) { *idx = i; return 1; }
    E(e, "%s: '%s' is not one of the allowed values", path, v->str);
    return 0;
}

static int interval(perr *e, const vj_node *v, const char *path, double out[2]) {
    if (!v || v->type != VJ_ARR || v->n != 2) { E(e, "%s: expected [lo, hi]", path); return 0; }
    char p[160];
    int ok = 1;
    for (int i = 0; i < 2; i++) {
        snprintf(p, sizeof p, "%s/%d", path, i);
        ok &= num(e, &v->kids[i], p, &out[i]);
    }
    return ok;
}

static int sha_or_null(perr *e, const vj_node *v, const char *path, char out[VN_SHA256_HEX]) {
    out[0] = '\0';
    if (!v || v->type == VJ_NULL) return 1;
    if (v->type != VJ_STR || v->len != 64) { E(e, "%s: expected a SHA-256 hex digest or null", path); return 0; }
    for (size_t i = 0; i < 64; i++) {
        char c = v->str[i];
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) {
            E(e, "%s: expected a SHA-256 hex digest or null", path);
            return 0;
        }
    }
    memcpy(out, v->str, 65);
    return 1;
}

/* optional number with bounds: kind 0 = inclusive lo, 1 = exclusive lo; hi inclusive (NAN = none) */
static int opt_num(perr *e, const vj_node *o, const char *key, const char *path, double lo, int lo_excl, double hi,
                   double dflt, double *out) {
    const vj_node *v = vj_get(o, key);
    *out = dflt;
    if (!v) return 0;
    char p[256];
    snprintf(p, sizeof p, "%.180s/%.64s", path, key);
    double x;
    if (!num(e, v, p, &x)) return 0;
    if (!isnan(lo) && (lo_excl ? !(x > lo) : !(x >= lo))) { E(e, "%s: %g below the minimum %g", p, x, lo); return 0; }
    if (!isnan(hi) && !(x <= hi)) { E(e, "%s: %g above the maximum %g", p, x, hi); return 0; }
    *out = x;
    return 1;
}

static int opt_int(perr *e, const vj_node *o, const char *key, const char *path, int64_t lo, int64_t hi, int64_t dflt,
                   int64_t *out) {
    const vj_node *v = vj_get(o, key);
    *out = dflt;
    if (!v) return 0;
    char p[256];
    snprintf(p, sizeof p, "%.180s/%.64s", path, key);
    return integer(e, v, p, lo, hi, out);
}

static int int_array(perr *e, const vj_node *v, const char *path, int minn, int maxn, int32_t *out) {
    if (!v || v->type != VJ_ARR || v->n < minn || v->n > maxn) {
        E(e, "%s: expected an array of %d..%d integers", path, minn, maxn);
        return 0;
    }
    char p[200];
    for (int i = 0; i < v->n; i++) {
        int64_t x;
        snprintf(p, sizeof p, "%s/%d", path, i);
        if (!integer(e, &v->kids[i], p, 0, INT32_MAX, &x)) return 0;
        out[i] = (int32_t)x;
    }
    return 1;
}

/* ---- enum name tables (order = enum values) ------------------------------------------------------------------- */
static const char *const SPEC_KINDS[] = {"fft_seg", "dib", "h4", "sc_a", "fstat_seg", "zoom", "coh_span", NULL};
static const char *const EMITS[] = {"power", "complex", NULL};
static const char *const STORAGES[] = {"f32", "f16c", NULL};
static const char *const COMB_KINDS[] = {"INCOH_DIRECT", "INCOH_TREE", "COH_SEGCOMB", "COH_DIRECT", "MAXPLUS_TRACK",
                                         NULL};
static const char *const BACKENDS[] = {"auto", "scalar", "avx2", NULL};
static const char *const BANK_KINDS[] = {"fftgrid", "a3star", "a2star", "rect_fmean", "children", NULL};
static const char *const METRICS[] = {"none", "coh", "semi", NULL};
static const char *const SHIFTS[] = {"none", "uniform_cell", "nested", "per_segment", "strip", NULL};
static const char *const ENCLS[] = {"none", "minkowski_ellipsoid", "rect_window", "path_tube", "exact_cell", "pattern",
                                    NULL};
static const char *const SELS[] = {"chi2_tail", "fixed", "union_final", "empirical", NULL};
static const char *const OVFS[] = {"declare", "drop_lowest", "error", NULL};
static const char *const RESAMPS[] = {"wls", "sinc_ref", NULL};
static const char *const NOISES[] = {"known", "running_median", NULL};
static const char *const DECHIRPS[] = {"none", "tile_centre", NULL};
static const char *const SEGSELS[] = {"central", "all", "list", NULL};
static const char *const OBJECTIVES[] = {"b_incl", "b_excl", "wall_s", NULL};

typedef struct {
    const char *name;
    vn_combiner_kind kind; /* VN_COMB_NKINDS: any combiner (auto) */
    vn_combiner_variant var;
} variant_def;

static const variant_def VARIANTS[] = {
    {"auto", VN_COMB_NKINDS, VN_VAR_AUTO},
    {"row", VN_COMB_INCOH_DIRECT, VN_VAR_ROW},
    {"blk64", VN_COMB_INCOH_DIRECT, VN_VAR_BLK64},
    {"bcc", VN_COMB_INCOH_DIRECT, VN_VAR_BCC},
    {"child_batch", VN_COMB_INCOH_DIRECT, VN_VAR_CHILD_BATCH},
    {"shared", VN_COMB_INCOH_DIRECT, VN_VAR_SHARED},
    {"fdmt", VN_COMB_INCOH_TREE, VN_VAR_FDMT},
    {"mc_fdmt", VN_COMB_INCOH_TREE, VN_VAR_MC_FDMT},
    {"cs_fdmt", VN_COMB_INCOH_TREE, VN_VAR_CS_FDMT},
    {"rec", VN_COMB_COH_SEGCOMB, VN_VAR_SEG_REC},
    {"sincos", VN_COMB_COH_SEGCOMB, VN_VAR_SEG_SINCOS},
    {"d4", VN_COMB_COH_SEGCOMB, VN_VAR_SEG_D4},
    {"xfft", VN_COMB_COH_SEGCOMB, VN_VAR_XFFT},
    {"span_fft", VN_COMB_COH_DIRECT, VN_VAR_SPAN_FFT},
    {"zoom", VN_COMB_COH_DIRECT, VN_VAR_ZOOM},
    {"dft", VN_COMB_COH_DIRECT, VN_VAR_SPAN_DFT},
    {"vanherk", VN_COMB_MAXPLUS_TRACK, VN_VAR_VANHERK},
    {"naive", VN_COMB_MAXPLUS_TRACK, VN_VAR_MAXPLUS_NAIVE},
};
#define N_VARIANTS ((int)(sizeof VARIANTS / sizeof VARIANTS[0]))

#define REL_TOL 1e-9
static int close_rel(double a, double b) { return fabs(a - b) <= REL_TOL * fmax(fabs(a), fabs(b)); }

/* presence flags recorded while decoding, used by the semantic rules */
typedef struct {
    int seg_given, seg_count_given;
    int has_G, has_lattice, has_enclosure, has_m_max, has_win, has_mu, metric_given;
    int has_q, has_dof, has_alpha, has_q_t;
    int variant_ok;
    int delta_any, J, J_cells;
    int has_blocktab;
    int spectra_ok;
    char spectra_id[64];
} stage_flags;

typedef struct {
    int list_given, count_given, min_valid_given;
    int64_t count;
} spec_flags;

/* ---- kernel implementations (ABI 3, P1) -------------------------------------------------------------------------- */
/* Resolve an optional "impl" name of (kernel, variant) against the registry (src/core/impl.c); unknown names are a
 * schema error. Returns the id (0 = default) and the device (0 cpu, 1 cuda) in *device. */
static int32_t decode_impl(perr *e, const vj_node *obj, const char *path, const char *kernel, const char *variant,
                           int32_t *device) {
    *device = 0;
    const vj_node *iv = vj_get(obj, "impl");
    if (!iv) return 0;
    if (iv->type != VJ_STR) {
        E(e, "%s/impl: expected a string", path);
        return 0;
    }
    int32_t id = vn_impl_id(kernel, variant, iv->str);
    if (id < 0) {
        E(e, "%s/impl: '%s' is not a registered implementation of %s/%s", path, iv->str, kernel, variant);
        return 0;
    }
    *device = vn_impl_device(kernel, variant, id);
    return id;
}

/* ---- section decoders ------------------------------------------------------------------------------------------ */
static void decode_segments(perr *e, const vj_node *v, const char *path, vn_seg_sel *out, int *count_given,
                            int *list_given, int32_t **lists, int64_t *n_lists_used, int64_t *n_lists_cap) {
    static const char *const K[] = {"select", "count", "list", NULL};
    memset(out, 0, sizeof *out);
    *count_given = *list_given = 0;
    if (!is_obj(e, v, path)) return;
    keys_ok(e, v, path, K);
    char p[200];
    int idx;
    snprintf(p, sizeof p, "%s/select", path);
    if (str_enum(e, req(e, v, "select", path), p, SEGSELS, &idx)) out->kind = (vn_segsel_kind)idx;
    int64_t c;
    if (vj_get(v, "count")) {
        if (opt_int(e, v, "count", path, 1, INT32_MAX, 0, &c)) { out->count = (int32_t)c; *count_given = 1; }
    }
    const vj_node *l = vj_get(v, "list");
    if (l) {
        snprintf(p, sizeof p, "%s/list", path);
        if (l->type != VJ_ARR || l->n < 1) {
            E(e, "%s: expected a non-empty array of integers", p);
            return;
        }
        if (*n_lists_used + l->n > *n_lists_cap) {
            int64_t nc = (*n_lists_cap + l->n) * 2;
            int32_t *nl = realloc(*lists, (size_t)nc * sizeof(int32_t));
            if (!nl) { E(e, "%s: out of memory", p); return; }
            *lists = nl;
            *n_lists_cap = nc;
        }
        int32_t *dst = *lists + *n_lists_used;
        if (!int_array(e, l, p, 1, INT32_MAX, dst)) return;
        /* the pointer is fixed up after all reallocs (offset stored in the list field) */
        out->list = (const int32_t *)(intptr_t)(*n_lists_used + 1);
        *n_lists_used += l->n;
        *list_given = 1;
        if (!*count_given) out->count = l->n;
    }
}

static void decode_box(perr *e, const vj_node *v, vn_box *b) {
    static const char *const K[] = {"sky", "ref_time_gps", "f", "fd", "fdd", "rect_at_fmax", "pad", "source", "orbit",
                                    NULL};
    static const char *const SK[] = {"ra", "dec", NULL};
    memset(b, 0, sizeof *b);
    b->pad_r2 = 1;
    if (!is_obj(e, v, "box")) return;
    keys_ok(e, v, "box", K);
    const vj_node *sky = req(e, v, "sky", "box");
    if (sky && is_obj(e, sky, "box/sky")) {
        keys_ok(e, sky, "box/sky", SK);
        if (num(e, req(e, sky, "ra", "box/sky"), "box/sky/ra", &b->sky[0]) &&
            !(b->sky[0] >= 0 && b->sky[0] <= 6.283185307179587))
            E(e, "box/sky/ra: out of [0, 2 pi]");
        if (num(e, req(e, sky, "dec", "box/sky"), "box/sky/dec", &b->sky[1]) &&
            !(b->sky[1] >= -1.5707963267948967 && b->sky[1] <= 1.5707963267948967))
            E(e, "box/sky/dec: out of [-pi/2, pi/2]");
    }
    num(e, req(e, v, "ref_time_gps", "box"), "box/ref_time_gps", &b->ref_time_gps);
    const vj_node *f = req(e, v, "f", "box");
    if (f) interval(e, f, "box/f", b->f);
    double tau_fd = 0, tau_fdd = 0;
    const vj_node *fd = req(e, v, "fd", "box");
    if (fd && is_obj(e, fd, "box/fd")) {
        static const char *const R[] = {"rule", "lo", "hi", NULL}, *const A[] = {"rule", "tau_s", NULL};
        static const char *const RULES[] = {"range", "age", NULL};
        int r;
        if (str_enum(e, req(e, fd, "rule", "box/fd"), "box/fd/rule", RULES, &r)) {
            b->fd_rule = (vn_fd_rule)r;
            if (r == 0) {
                keys_ok(e, fd, "box/fd", R);
                num(e, req(e, fd, "lo", "box/fd"), "box/fd/lo", &b->fd[0]);
                num(e, req(e, fd, "hi", "box/fd"), "box/fd/hi", &b->fd[1]);
            } else {
                keys_ok(e, fd, "box/fd", A);
                if (num(e, req(e, fd, "tau_s", "box/fd"), "box/fd/tau_s", &tau_fd) && !(tau_fd > 0))
                    E(e, "box/fd/tau_s: must be > 0");
            }
        }
    }
    const vj_node *fdd = req(e, v, "fdd", "box");
    if (fdd && is_obj(e, fdd, "box/fdd")) {
        static const char *const R[] = {"rule", "lo", "hi", NULL}, *const A[] = {"rule", "k_hi", "tau_s", NULL},
                                 *const B[] = {"rule", "n_lo", "n_hi", "k_hi", "tau_s", "region", "age_tau_s", NULL};
        static const char *const RULES[] = {"range", "age", "braking", NULL};
        int r;
        if (str_enum(e, req(e, fdd, "rule", "box/fdd"), "box/fdd/rule", RULES, &r)) {
            b->fdd_rule = (vn_fdd_rule)r;
            if (r == 0) {
                keys_ok(e, fdd, "box/fdd", R);
                num(e, req(e, fdd, "lo", "box/fdd"), "box/fdd/lo", &b->fdd[0]);
                num(e, req(e, fdd, "hi", "box/fdd"), "box/fdd/hi", &b->fdd[1]);
            } else if (r == 1) {
                keys_ok(e, fdd, "box/fdd", A);
                if (num(e, req(e, fdd, "k_hi", "box/fdd"), "box/fdd/k_hi", &b->fdd_k_hi) && !(b->fdd_k_hi > 0))
                    E(e, "box/fdd/k_hi: must be > 0");
                if (num(e, req(e, fdd, "tau_s", "box/fdd"), "box/fdd/tau_s", &tau_fdd) && !(tau_fdd > 0))
                    E(e, "box/fdd/tau_s: must be > 0");
            } else {
                keys_ok(e, fdd, "box/fdd", B);
                num(e, req(e, fdd, "n_lo", "box/fdd"), "box/fdd/n_lo", &b->fdd_n[0]);
                num(e, req(e, fdd, "n_hi", "box/fdd"), "box/fdd/n_hi", &b->fdd_n[1]);
                /* Optional age cap of the wedge, fdd <= k_hi f / tau_s^2 (wedge AND age box); fdd_k_hi = 0:
                 * no cap (plans without the keys decode as before) */
                const vj_node *kc = vj_get(fdd, "k_hi"), *tc = vj_get(fdd, "tau_s");
                if (kc && num(e, kc, "box/fdd/k_hi", &b->fdd_k_hi) && !(b->fdd_k_hi > 0))
                    E(e, "box/fdd/k_hi: must be > 0");
                if (tc && num(e, tc, "box/fdd/tau_s", &tau_fdd) && !(tau_fdd > 0)) E(e, "box/fdd/tau_s: must be > 0");
                if (tc && !kc) E(e, "box/fdd/tau_s: braking rule needs k_hi with tau_s");
                /* region: "polytope" (default, braking polytope) or "curved" (exact curved region, per-tile boxes only) */
                const vj_node *rg = vj_get(fdd, "region");
                static const char *const REGIONS[] = {"polytope", "curved", NULL};
                int ri;
                if (rg && str_enum(e, rg, "box/fdd/region", REGIONS, &ri)) b->fdd_curved = ri == 1;
                /* Optional age-consistent cap fdd <= |fd| / age_tau_s + fd^2 / f (0 / absent: off) */
                const vj_node *ta = vj_get(fdd, "age_tau_s");
                if (ta && num(e, ta, "box/fdd/age_tau_s", &b->fdd_age_tau_s) && !(b->fdd_age_tau_s > 0))
                    E(e, "box/fdd/age_tau_s: must be > 0");
            }
        }
    }
    /* B3 (ABI 2): separate ages; tau_s is fd's age (or fdd's when fd is a range), tau_fdd_s fdd's age */
    b->tau_s = tau_fd > 0 ? tau_fd : tau_fdd;
    b->tau_fdd_s = tau_fdd;
    const vj_node *r = vj_get(v, "rect_at_fmax");
    if (r && r->type == VJ_STR) { /* "per_tile" (the only string value) */
        if (strcmp(r->str, "per_tile") == 0) b->rect_at_fmax = VN_BOX_PER_TILE;
        else E(e, "box/rect_at_fmax: expected boolean or \"per_tile\"");
    } else if (r) {
        boolean(e, r, "box/rect_at_fmax", &b->rect_at_fmax);
    }
    const vj_node *pad = vj_get(v, "pad");
    static const char *const PADS[] = {"R2", "none", NULL};
    int pi;
    if (pad && str_enum(e, pad, "box/pad", PADS, &pi)) b->pad_r2 = pi == 0;
    /* ABI 5: source model; "isolated" (default) leaves every orbit field 0 */
    static const char *const SOURCES[] = {"isolated", "binary_circ", NULL};
    const vj_node *src = vj_get(v, "source");
    int si = 0;
    if (src && str_enum(e, src, "box/source", SOURCES, &si)) b->source = (vn_source_kind)si;
    const vj_node *orb = vj_get(v, "orbit");
    if (b->source == VN_SOURCE_BINARY_CIRC) {
        static const char *const OK[] = {"a_lts", "tasc_gps", "porb_s", NULL};
        orb = req(e, v, "orbit", "box");
        if (orb && is_obj(e, orb, "box/orbit")) {
            keys_ok(e, orb, "box/orbit", OK);
            const vj_node *x;
            if ((x = req(e, orb, "a_lts", "box/orbit")) && interval(e, x, "box/orbit/a_lts", b->orb_a) &&
                !(b->orb_a[0] > 0 && b->orb_a[1] >= b->orb_a[0]))
                E(e, "box/orbit/a_lts: expected 0 < lo <= hi");
            if ((x = req(e, orb, "tasc_gps", "box/orbit")) && interval(e, x, "box/orbit/tasc_gps", b->orb_tasc) &&
                !(b->orb_tasc[1] >= b->orb_tasc[0]))
                E(e, "box/orbit/tasc_gps: expected lo <= hi");
            if ((x = req(e, orb, "porb_s", "box/orbit")) && interval(e, x, "box/orbit/porb_s", b->orb_porb) &&
                !(b->orb_porb[0] > 0 && b->orb_porb[1] >= b->orb_porb[0]))
                E(e, "box/orbit/porb_s: expected 0 < lo <= hi");
        }
        /* v1: no spin-down for binary sources */
        if (!(b->fd_rule == VN_FD_RANGE && b->fd[0] == 0 && b->fd[1] == 0 && b->fdd_rule == VN_FDD_RANGE &&
              b->fdd[0] == 0 && b->fdd[1] == 0))
            E(e, "box: binary_circ boxes need fd and fdd ranges [0, 0] (no spin-down in v1)");
    } else if (orb) {
        E(e, "box/orbit: only allowed with source 'binary_circ'");
    }
}

static void decode_data(perr *e, const vj_node *v, vn_plan *p) {
    static const char *const K[] = {"detectors", "window_gps", "T_read", "T_sft", "layout_sha256", "noise",
                                    "line_mask_sha256", NULL};
    if (!is_obj(e, v, "data")) return;
    keys_ok(e, v, "data", K);
    const vj_node *d = req(e, v, "detectors", "data");
    if (d) {
        if (d->type != VJ_ARR || d->n < 1 || d->n > VN_MAX_DET) {
            E(e, "data/detectors: expected 1..8 detector names");
        } else {
            p->n_det = d->n;
            for (int i = 0; i < d->n; i++) {
                const vj_node *s = &d->kids[i];
                if (s->type != VJ_STR || s->len != 2 || !(s->str[0] >= 'A' && s->str[0] <= 'Z') ||
                    !(s->str[1] >= '0' && s->str[1] <= '9')) {
                    E(e, "data/detectors/%d: does not match ^[A-Z][0-9]$", i);
                    continue;
                }
                memcpy(p->detectors[i], s->str, 3);
                for (int j = 0; j < i; j++)
                    if (strcmp(p->detectors[j], p->detectors[i]) == 0) E(e, "data/detectors: has non-unique elements");
            }
        }
    }
    const vj_node *w = req(e, v, "window_gps", "data");
    if (w) interval(e, w, "data/window_gps", p->window_gps);
    if (num(e, req(e, v, "T_read", "data"), "data/T_read", &p->T_read) && !(p->T_read > 0))
        E(e, "data/T_read: must be > 0");
    if (num(e, req(e, v, "T_sft", "data"), "data/T_sft", &p->T_sft) && !(p->T_sft > 0))
        E(e, "data/T_sft: must be > 0");
    sha_or_null(e, vj_get(v, "layout_sha256"), "data/layout_sha256", p->layout_sha256);
    sha_or_null(e, vj_get(v, "line_mask_sha256"), "data/line_mask_sha256", p->line_mask_sha256);
    int n;
    if (str_enum(e, req(e, v, "noise", "data"), "data/noise", NOISES, &n)) p->prep.noise = (vn_noise_kind)n;
}

static void decode_prep(perr *e, const vj_node *v, vn_prep_spec *s) {
    static const char *const K[] = {"resampler", "fs_over_band", "dechirp", "merge_detectors", "median_bins", "tile",
                                    "median_bias", "mask_fill", NULL};
    static const char *const RK[] = {"kind", "taps", "impl", NULL};
    static const char *const TK[] = {"df_hz", "dfd", "dfdd", "halo_hz", "da_lts", "dtasc_s", NULL};
    s->taps = 12;
    s->halo_hz = -1;
    if (!is_obj(e, v, "prep")) return;
    keys_ok(e, v, "prep", K);
    const vj_node *r = req(e, v, "resampler", "prep");
    int i;
    if (r && is_obj(e, r, "prep/resampler")) {
        keys_ok(e, r, "prep/resampler", RK);
        if (str_enum(e, req(e, r, "kind", "prep/resampler"), "prep/resampler/kind", RESAMPS, &i))
            s->resampler = (vn_resampler_kind)i;
        int32_t dev;
        s->resampler_impl = decode_impl(e, r, "prep/resampler", "pass", RESAMPS[s->resampler], &dev);
        int64_t t;
        if (opt_int(e, r, "taps", "prep/resampler", 0, 64, 12, &t)) {
            if (t != 12 && t != 16) E(e, "prep/resampler/taps: %lld is not one of [12, 16]", (long long)t);
            s->taps = (int32_t)t;
        }
    }
    if (num(e, req(e, v, "fs_over_band", "prep"), "prep/fs_over_band", &s->fs_over_band) && !(s->fs_over_band >= 1.25))
        E(e, "prep/fs_over_band: %g is less than the minimum of 1.25", s->fs_over_band);
    if (str_enum(e, req(e, v, "dechirp", "prep"), "prep/dechirp", DECHIRPS, &i)) s->dechirp = (vn_dechirp_kind)i;
    const vj_node *m = req(e, v, "merge_detectors", "prep");
    if (m) boolean(e, m, "prep/merge_detectors", &s->merge_detectors);
    int64_t mb;
    if (opt_int(e, v, "median_bins", "prep", 3, INT32_MAX, 0, &mb)) s->median_bins = (int32_t)mb;
    {   /* Running-median floor estimator, "lal" (legacy) or "unbiased". Absent key: -1 here, resolved
           after decode_data from data.noise ("unbiased" for running_median, 0 for known noise). */
        static const char *const MBIAS[] = {"lal", "unbiased", NULL};
        const vj_node *mbn = vj_get(v, "median_bias");
        int mbi;
        s->median_bias = -1;
        if (mbn && str_enum(e, mbn, "prep/median_bias", MBIAS, &mbi)) s->median_bias = (int32_t)mbi;
    }
    {   /* Fill of masked SFT bins, "zero" (default) or "noise" */
        static const char *const MFILL[] = {"zero", "noise", NULL};
        const vj_node *mfn = vj_get(v, "mask_fill");
        int mfi;
        if (mfn && str_enum(e, mfn, "prep/mask_fill", MFILL, &mfi)) s->mask_fill = (int32_t)mfi;
    }
    const vj_node *t = req(e, v, "tile", "prep");
    if (t && is_obj(e, t, "prep/tile")) {
        keys_ok(e, t, "prep/tile", TK);
        if (num(e, req(e, t, "df_hz", "prep/tile"), "prep/tile/df_hz", &s->tile_df_hz) && !(s->tile_df_hz > 0))
            E(e, "prep/tile/df_hz: must be > 0");
        opt_num(e, t, "dfd", "prep/tile", NAN, 0, NAN, 0.0, &s->tile_dfd);
        opt_num(e, t, "dfdd", "prep/tile", NAN, 0, NAN, 0.0, &s->tile_dfdd);
        opt_num(e, t, "da_lts", "prep/tile", NAN, 0, NAN, 0.0, &s->tile_da_lts);     /* ABI 5 (binary boxes) */
        opt_num(e, t, "dtasc_s", "prep/tile", NAN, 0, NAN, 0.0, &s->tile_dtasc_s);  /* ABI 5 (binary boxes) */
        const vj_node *h = vj_get(t, "halo_hz");
        if (h) {
            if (h->type == VJ_STR && strcmp(h->str, "auto") == 0) s->halo_hz = -1;
            else if (h->type == VJ_NUM && h->num >= 0) s->halo_hz = h->num;
            else E(e, "prep/tile/halo_hz: expected \"auto\" or a number >= 0");
        }
    }
}

static void decode_spectra(perr *e, const vj_node *v, int idx, vn_spectra_spec *s, vn_x_spectra_info *info,
                           spec_flags *fl, int32_t **lists, int64_t *nl_used, int64_t *nl_cap) {
    static const char *const K[] = {"id", "kind", "emit", "T_seg", "segments", "P", "cols", "pad_bins", "sc_R",
                                    "storage", "subbin_shift", "col_shift", "rng_stream", "lazy", "read_factor", "impl",
                                    "min_valid_frac", "antenna", "keep_mask", "term_weight", NULL};
    char path[64], p[128];
    snprintf(path, sizeof path, "spectra/%d", idx);
    memset(s, 0, sizeof *s);
    s->index = idx;
    s->n_col_fd = s->n_col_fdd = 1;
    s->read_factor = 1.0;
    info->first_stage = info->last_stage = -1;
    if (!is_obj(e, v, path)) return;
    keys_ok(e, v, path, K);
    const vj_node *id = req(e, v, "id", path);
    if (id) {
        int ok = id->type == VJ_STR && id->len >= 1 && id->len < sizeof info->id && id->str[0] >= 'a' &&
                 id->str[0] <= 'z';
        for (size_t i = 1; ok && i < id->len; i++) {
            char c = id->str[i];
            ok = (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_';
        }
        if (!ok) E(e, "%s/id: does not match ^[a-z][a-z0-9_]*$", path);
        else memcpy(info->id, id->str, id->len + 1);
    }
    int i;
    snprintf(p, sizeof p, "%s/kind", path);
    if (str_enum(e, req(e, v, "kind", path), p, SPEC_KINDS, &i)) s->kind = (vn_spectra_kind)i;
    {
        int32_t dev;
        s->impl = decode_impl(e, v, path, "spectra", SPEC_KINDS[s->kind], &dev);
    }
    snprintf(p, sizeof p, "%s/emit", path);
    if (str_enum(e, req(e, v, "emit", path), p, EMITS, &i)) s->emit = (vn_emission)i;
    snprintf(p, sizeof p, "%s/T_seg", path);
    if (num(e, req(e, v, "T_seg", path), p, &s->T_seg) && !(s->T_seg > 0)) E(e, "%s: must be > 0", p);
    const vj_node *seg = req(e, v, "segments", path);
    if (seg) {
        snprintf(p, sizeof p, "%s/segments", path);
        decode_segments(e, seg, p, &s->segments, &fl->count_given, &fl->list_given, lists, nl_used, nl_cap);
    }
    int64_t P = 0;
    snprintf(p, sizeof p, "%s/P", path);
    if (integer(e, req(e, v, "P", path), p, 0, 64, &P)) {
        /* P_s up to 64 for fine coherent spectra */
        /* P = r 2^k with r in {1, 3, 5, 9} (the FFT size classes of fft_cache.c); powers of 2 unchanged */
        if (!vn__spec_P_ok(P)) E(e, "%s: %lld is not r 2^k <= 64 with r in {1, 3, 5, 9}", p, (long long)P);
        s->P = (int32_t)P;
    }
    const vj_node *cols = vj_get(v, "cols");
    if (cols) {
        static const char *const CK[] = {"fd", "fdd", NULL};
        snprintf(p, sizeof p, "%s/cols", path);
        if (is_obj(e, cols, p)) {
            keys_ok(e, cols, p, CK);
            int64_t c;
            if (opt_int(e, cols, "fd", p, 1, INT32_MAX, 1, &c)) s->n_col_fd = (int32_t)c;
            if (opt_int(e, cols, "fdd", p, 1, INT32_MAX, 1, &c)) s->n_col_fdd = (int32_t)c;
        }
    }
    int64_t x;
    if (opt_int(e, v, "pad_bins", path, 0, INT32_MAX, 0, &x)) s->pad_bins = (int32_t)x;
    if (opt_int(e, v, "sc_R", path, 0, INT32_MAX, 0, &x)) s->sc_R = (int32_t)x;
    const vj_node *st = vj_get(v, "storage");
    snprintf(p, sizeof p, "%s/storage", path);
    if (st && str_enum(e, st, p, STORAGES, &i)) s->storage = (vn_storage)i;
    const vj_node *sb = vj_get(v, "subbin_shift");
    snprintf(p, sizeof p, "%s/subbin_shift", path);
    static const char *const SB[] = {"none", "per_segment", NULL};
    if (sb && str_enum(e, sb, p, SB, &i)) s->subbin_shift = i ? VN_SHIFT_PER_SEGMENT : VN_SHIFT_NONE;
    const vj_node *cs = vj_get(v, "col_shift");
    snprintf(p, sizeof p, "%s/col_shift", path);
    if (cs && str_enum(e, cs, p, SB, &i)) s->col_shift = i ? VN_SHIFT_PER_SEGMENT : VN_SHIFT_NONE;
    if (opt_int(e, v, "rng_stream", path, 0, 65535, 0, &x)) s->rng_stream = (uint32_t)x;
    const vj_node *lz = vj_get(v, "lazy");
    snprintf(p, sizeof p, "%s/lazy", path);
    if (lz) boolean(e, lz, p, &s->lazy);
    if (s->col_shift == VN_SHIFT_PER_SEGMENT &&
        (s->kind != VN_SPEC_FSTAT_SEG || s->n_col_fd < 2 || s->n_col_fdd != 1 || s->lazy)) {
        snprintf(p, sizeof p, "%s/col_shift", path);
        E(e, "%s: requires kind=fstat_seg, cols.fd >= 2, cols.fdd == 1, lazy=false", p);
    }
    opt_num(e, v, "read_factor", path, 1.0, 0, NAN, 1.0, &s->read_factor);
    if (opt_num(e, v, "min_valid_frac", path, 0.0, 0, 1.0, 0.0, &s->min_valid_frac)) fl->min_valid_given = 1;
    const vj_node *an = vj_get(v, "antenna");
    snprintf(p, sizeof p, "%s/antenna", path);
    static const char *const AN[] = {"per_detector", "ab", "f", NULL};
    if (an && str_enum(e, an, p, AN, &i)) s->antenna = (i == 2) ? VN_ANT_F : (i ? VN_ANT_AB : VN_ANT_PER_DETECTOR);
    /* Keep mask: array of 0/1 (one per resolved segment x detector), stored in the plan's int32 list pool */
    const vj_node *km = vj_get(v, "keep_mask");
    if (km) {
        snprintf(p, sizeof p, "%s/keep_mask", path);
        if (km->type != VJ_ARR || km->n < 1) {
            E(e, "%s: expected a non-empty array of 0/1", p);
            return;
        }
        if (*nl_used + km->n > *nl_cap) {
            int64_t nc = (*nl_cap + km->n) * 2;
            int32_t *nl = realloc(*lists, (size_t)nc * sizeof(int32_t));
            if (!nl) { E(e, "%s: out of memory", p); return; }
            *lists = nl;
            *nl_cap = nc;
        }
        int32_t *dst = *lists + *nl_used;
        if (!int_array(e, km, p, 1, INT32_MAX, dst)) return;
        for (int j = 0; j < km->n; j++)
            if (dst[j] > 1) { E(e, "%s/%d: expected 0 or 1", p, j); return; }
        s->keep_mask = (const int32_t *)(intptr_t)(*nl_used + 1);   /* fixed up with the segment lists */
        s->keep_n = (int32_t)km->n;
        *nl_used += km->n;
    }
    /* Per-term weights: array of numbers in (0, 1], float bits stored in the plan's int32 list pool */
    const vj_node *tw = vj_get(v, "term_weight");
    if (tw) {
        snprintf(p, sizeof p, "%s/term_weight", path);
        if (tw->type != VJ_ARR || tw->n < 1) {
            E(e, "%s: expected a non-empty array of numbers in (0, 1]", p);
            return;
        }
        if (*nl_used + tw->n > *nl_cap) {
            int64_t nc = (*nl_cap + tw->n) * 2;
            int32_t *nl = realloc(*lists, (size_t)nc * sizeof(int32_t));
            if (!nl) { E(e, "%s: out of memory", p); return; }
            *lists = nl;
            *nl_cap = nc;
        }
        int32_t *dst = *lists + *nl_used;
        for (int j = 0; j < tw->n; j++) {
            const vj_node *x = &tw->kids[j];
            if (x->type != VJ_NUM || !(x->num > 0.0) || !(x->num <= 1.0)) {
                E(e, "%s/%d: expected a number in (0, 1]", p, j);
                return;
            }
            float f = (float)x->num;
            memcpy(&dst[j], &f, sizeof f);
        }
        s->term_weight = (const float *)(intptr_t)(*nl_used + 1);   /* fixed up with the segment lists */
        s->weight_n = (int32_t)tw->n;
        *nl_used += tw->n;
    }
}

static void decode_stage(perr *e, const vj_node *v, int idx, vn_stage_spec *st, stage_flags *fl, int32_t **lists,
                         int64_t *nl_used, int64_t *nl_cap) {
    static const char *const K[] = {"k", "T", "L", "N", "spectra", "segments", "combine", "wander", "bank", "select",
                                    NULL};
    char path[64], p[160];
    snprintf(path, sizeof path, "stages/%d", idx);
    memset(st, 0, sizeof *st);
    memset(fl, 0, sizeof *fl);
    st->spectra = -1;
    if (!is_obj(e, v, path)) return;
    keys_ok(e, v, path, K);
    int64_t x;
    snprintf(p, sizeof p, "%s/k", path);
    if (integer(e, req(e, v, "k", path), p, 0, 15, &x)) st->k = (int32_t)x;
    snprintf(p, sizeof p, "%s/T", path);
    if (num(e, req(e, v, "T", path), p, &st->T) && !(st->T > 0)) E(e, "%s: must be > 0", p);
    snprintf(p, sizeof p, "%s/L", path);
    if (num(e, req(e, v, "L", path), p, &st->L) && !(st->L > 0)) E(e, "%s: must be > 0", p);
    snprintf(p, sizeof p, "%s/N", path);
    if (integer(e, req(e, v, "N", path), p, 1, INT32_MAX, &x)) st->N = (int32_t)x;
    const vj_node *sp = req(e, v, "spectra", path);
    if (sp) {
        if (sp->type != VJ_STR || sp->len >= sizeof fl->spectra_id) E(e, "%s/spectra: expected string", path);
        else { memcpy(fl->spectra_id, sp->str, sp->len + 1); fl->spectra_ok = 1; }
    }
    const vj_node *seg = vj_get(v, "segments");
    if (seg) {
        int lg;
        snprintf(p, sizeof p, "%s/segments", path);
        decode_segments(e, seg, p, &st->segments, &fl->seg_count_given, &lg, lists, nl_used, nl_cap);
        fl->seg_given = 1;
    } else {
        st->segments.kind = VN_SEGSEL_CENTRAL;
        st->segments.count = st->N;
    }
    /* combine */
    vn_combine_spec *c = &st->combine;
    c->G = 1;
    c->tree_G_inc = 1;
    const vj_node *cv = req(e, v, "combine", path);
    int i;
    snprintf(p, sizeof p, "%s/combine", path);
    if (cv && is_obj(e, cv, p)) {
        static const char *const CK[] = {"kind", "variant", "backend", "G", "tree", "impl", "blocktab", "stat", NULL};
        keys_ok(e, cv, p, CK);
        char q[200];
        snprintf(q, sizeof q, "%s/kind", p);
        if (str_enum(e, req(e, cv, "kind", p), q, COMB_KINDS, &i)) c->kind = (vn_combiner_kind)i;
        const vj_node *var = vj_get(cv, "variant");
        fl->variant_ok = 1;
        if (var) {
            snprintf(q, sizeof q, "%s/variant", p);
            int found = 0;
            if (var->type == VJ_STR)
                for (int j = 0; j < N_VARIANTS; j++)
                    if (strcmp(var->str, VARIANTS[j].name) == 0) {
                        found = 1;
                        c->variant = VARIANTS[j].var;
                        if (VARIANTS[j].kind != VN_COMB_NKINDS && VARIANTS[j].kind != c->kind) fl->variant_ok = 0;
                    }
            if (!found) E(e, "%s: '%s' is not one of the allowed values", q, var->type == VJ_STR ? var->str : "?");
            if (!fl->variant_ok)
                E(e, "%s: variant '%s' is not a variant of %s", path, var->str, COMB_KINDS[c->kind]);
        }
        const vj_node *be = vj_get(cv, "backend");
        snprintf(q, sizeof q, "%s/backend", p);
        if (be && str_enum(e, be, q, BACKENDS, &i)) c->backend = (vn_backend)i;
        {
            const char *vname = (var && var->type == VJ_STR) ? var->str : "auto";
            int32_t dev;
            c->impl = decode_impl(e, cv, p, COMB_KINDS[c->kind], vname, &dev);
            if (dev == 1) c->backend = VN_BACKEND_GPU; /* cuda_* impls run on the GPU */
        }
        {
            static const char *const STATS[] = {"2f", "lmax2", NULL};
            const vj_node *sv = vj_get(cv, "stat");
            if (sv) {
                snprintf(q, sizeof q, "%s/stat", p);
                if (str_enum(e, sv, q, STATS, &i)) c->stat = (int32_t)i;
            }
        }
        if (vj_get(cv, "G")) {
            fl->has_G = 1;
            if (opt_int(e, cv, "G", p, 1, INT32_MAX, 1, &x)) c->G = (int32_t)x;
        }
        const vj_node *btv = vj_get(cv, "blocktab");
        if (btv) {
            /* ABI 5: shared block table of COH_SEGCOMB rec (vernier.h vn_combine_spec bt_*) */
            static const char *const BTK[] = {"P", "shift", "hr_fd", "hr_fdd", NULL};
            static const char *const BT_SHIFTS[] = {"none", "per_block", NULL};
            snprintf(q, sizeof q, "%s/blocktab", p);
            if (is_obj(e, btv, q)) {
                keys_ok(e, btv, q, BTK);
                fl->has_blocktab = 1;
                if (opt_int(e, btv, "P", q, 1, 64, 16, &x)) c->bt_P = (int32_t)x;
                else c->bt_P = 16;   /* default 16: same wall time as 8, half the certificate cost */
                const vj_node *bs = vj_get(btv, "shift");
                char q2[220];
                snprintf(q2, sizeof q2, "%s/shift", q);
                c->bt_shift = 1;
                if (bs && str_enum(e, bs, q2, BT_SHIFTS, &i)) c->bt_shift = i;
                double hv;
                if (opt_num(e, btv, "hr_fd", q, 0.0, 0, NAN, 0.0, &hv)) c->bt_hr_fd = hv;
                if (opt_num(e, btv, "hr_fdd", q, 0.0, 0, NAN, 0.0, &hv)) c->bt_hr_fdd = hv;
            }
        }
        const vj_node *tr = vj_get(cv, "tree");
        if (tr) {
            static const char *const TK[] = {"L", "G_inc", "Ms", "TF", NULL};
            snprintf(q, sizeof q, "%s/tree", p);
            if (is_obj(e, tr, q)) {
                keys_ok(e, tr, q, TK);
                if (opt_int(e, tr, "L", q, 0, 30, 0, &x)) c->tree_L = (int32_t)x;
                if (opt_int(e, tr, "G_inc", q, 1, 3, 1, &x)) c->tree_G_inc = (int32_t)x;
                if (opt_int(e, tr, "Ms", q, 0, 3, 0, &x)) c->tree_Ms = (int32_t)x;
                if (opt_int(e, tr, "TF", q, 64, INT32_MAX, 0, &x)) c->tree_TF = (int32_t)x;
            }
        }
    }
    c->N = st->N;
    const vj_node *wv = vj_get(v, "wander");
    if (wv) {
        static const char *const WK[] = {"delta", "J", "J_cells", NULL};
        snprintf(p, sizeof p, "%s/wander", path);
        if (is_obj(e, wv, p)) {
            keys_ok(e, wv, p, WK);
            const vj_node *dl = vj_get(wv, "delta");
            if (dl) {
                int32_t d2[2] = {0, 0};
                char q[200];
                snprintf(q, sizeof q, "%s/delta", p);
                if (int_array(e, dl, q, 2, 2, d2)) {
                    c->delta_minus = d2[0];
                    c->delta_plus = d2[1];
                    fl->delta_any = d2[0] || d2[1];
                }
            }
            if (opt_int(e, wv, "J", p, 0, 1, 0, &x)) { c->J = (int32_t)x; fl->J = (int)x; }
            if (opt_int(e, wv, "J_cells", p, 0, INT32_MAX, 0, &x)) { c->J_cells = (int32_t)x; fl->J_cells = (int)x; }
        }
    }
    /* bank */
    vn_bank_spec *b = &st->bank;
    const vj_node *bv = req(e, v, "bank", path);
    snprintf(p, sizeof p, "%s/bank", path);
    if (bv && is_obj(e, bv, p)) {
        static const char *const BK[] = {"kind", "lattice", "metric", "mu", "shift", "enclosure", "win", "step",
                                         "f_stride_q0", "contraction", "m_max", "K_max", "rng_stream", "orient",
                                         "pattern", NULL};
        keys_ok(e, bv, p, BK);
        char q[200];
        snprintf(q, sizeof q, "%s/kind", p);
        if (str_enum(e, req(e, bv, "kind", p), q, BANK_KINDS, &i)) b->kind = (vn_bank_kind)i;
        b->lattice = b->kind;
        const vj_node *lt = vj_get(bv, "lattice");
        snprintf(q, sizeof q, "%s/lattice", p);
        if (lt) {
            fl->has_lattice = 1;
            if (str_enum(e, lt, q, BANK_KINDS, &i)) {
                if (i == VN_BANK_CHILDREN) E(e, "%s: 'children' is not one of the allowed values", q);
                b->lattice = (vn_bank_kind)i;
            }
        }
        const vj_node *mt = vj_get(bv, "metric");
        snprintf(q, sizeof q, "%s/metric", p);
        if (mt && str_enum(e, mt, q, METRICS, &i)) { b->metric = (vn_metric_kind)i; fl->metric_given = i != 0; }
        if (vj_get(bv, "mu")) fl->has_mu = 1;
        opt_num(e, bv, "mu", p, 0.0, 1, NAN, 0.0, &b->mu);
        const vj_node *sh = vj_get(bv, "shift");
        snprintf(q, sizeof q, "%s/shift", p);
        if (sh && str_enum(e, sh, q, SHIFTS, &i)) b->shift = (vn_shift_kind)i;
        const vj_node *en = vj_get(bv, "enclosure");
        snprintf(q, sizeof q, "%s/enclosure", p);
        if (en) {
            fl->has_enclosure = 1;
            if (str_enum(e, en, q, ENCLS, &i)) {
                if (i == 0) E(e, "%s: 'none' is not one of the allowed values", q);
                b->enclosure = (vn_enclosure_kind)i;
            }
        }
        const vj_node *wn = vj_get(bv, "win");
        if (wn) {
            fl->has_win = 1;
            snprintf(q, sizeof q, "%s/win", p);
            /* I7b: per dimension a half-width w (offsets [-w, w]) or an explicit pair [lo, hi] of offsets in steps */
            if (wn->type != VJ_ARR || wn->n < 1 || wn->n > VN_NDIM) {
                E(e, "%s: expected 1..%d entries", q, VN_NDIM);
            } else {
                for (int d = 0; d < wn->n; d++) {
                    char r[220];
                    snprintf(r, sizeof r, "%s/%d", q, d);
                    const vj_node *w = &wn->kids[d];
                    int64_t a, c;
                    if (w->type == VJ_ARR) {
                        if (w->n != 2) { E(e, "%s: expected [lo, hi]", r); continue; }
                        char r0[240], r1[240];
                        snprintf(r0, sizeof r0, "%s/0", r);
                        snprintf(r1, sizeof r1, "%s/1", r);
                        if (!integer(e, &w->kids[0], r0, -((int64_t)1 << 30), (int64_t)1 << 30, &a) ||
                            !integer(e, &w->kids[1], r1, -((int64_t)1 << 30), (int64_t)1 << 30, &c))
                            continue;
                        if (a > c) { E(e, "%s: need lo <= hi", r); continue; }
                    } else {
                        if (!integer(e, w, r, 0, (int64_t)1 << 30, &c)) continue;
                        a = -c;
                    }
                    b->win_lo[d] = (int32_t)a;
                    b->win_hi[d] = (int32_t)c;
                    b->win[d] = (int32_t)(-a > c ? -a : c);
                }
            }
        }
        const vj_node *sv = vj_get(bv, "step");
        if (sv) {
            /* I7a: explicit grid steps (f, fd, fdd) override the decoder's rule; 0 = dimension unused */
            snprintf(q, sizeof q, "%s/step", p);
            if (sv->type != VJ_ARR || sv->n < 1 || sv->n > VN_NPHYS) E(e, "%s: expected 1..3 numbers", q);
            else
                for (int d = 0; d < sv->n; d++) {
                    char r[220];
                    snprintf(r, sizeof r, "%s/%d", q, d);
                    if (num(e, &sv->kids[d], r, &b->step[d]) && !(b->step[d] >= 0)) E(e, "%s: must be >= 0", r);
                }
        }
        if (opt_int(e, bv, "f_stride_q0", p, 0, INT32_MAX, 0, &x)) b->f_stride_q0 = (int32_t)x;
        opt_num(e, bv, "contraction", p, 0.0, 1, 1.0, 0.0, &b->contraction);
        {   /* "orient": "100" (default) | "111" (a3star stage-0 banks only, checked below) */
            static const char *const ORIENTS[] = {"100", "111", NULL};
            const vj_node *ov = vj_get(bv, "orient");
            char q2[200];
            snprintf(q2, sizeof q2, "%s/orient", p);
            if (ov && str_enum(e, ov, q2, ORIENTS, &i)) b->orient = (int32_t)i;
        }
        if (vj_get(bv, "m_max")) fl->has_m_max = 1;
        opt_int(e, bv, "m_max", p, 1, INT64_MAX, 0, &b->m_max);
        opt_int(e, bv, "K_max", p, 1, INT64_MAX, 0, &b->K_max);
        if (opt_int(e, bv, "rng_stream", p, 0, 65535, 0, &x)) b->rng_stream = (uint32_t)x;
        const vj_node *pv = vj_get(bv, "pattern");
        if (pv) {
            /* Pattern children: fixed parent-frame offsets o_j (child c space), fine factor M, certified t_max */
            snprintf(q, sizeof q, "%s/pattern", p);
            if (is_obj(e, pv, q)) {
                static const char *const PK[] = {"M", "offsets", "t_max", NULL};
                keys_ok(e, pv, q, PK);
                int64_t pm = 0;
                char r[220];
                snprintf(r, sizeof r, "%s/M", q);
                if (integer(e, req(e, pv, "M", q), r, 1, 4096, &pm)) b->pattern_M = (int32_t)pm;
                snprintf(r, sizeof r, "%s/t_max", q);
                if (num(e, req(e, pv, "t_max", q), r, &b->pattern_tmax) && !(b->pattern_tmax > 0))
                    E(e, "%s: must be > 0", r);
                const vj_node *ov = req(e, pv, "offsets", q);
                snprintf(r, sizeof r, "%s/offsets", q);
                if (ov) {
                    if (ov->type != VJ_ARR || ov->n < 1 || ov->n > 4096)
                        E(e, "%s: expected array of 1..4096 3-vectors", r);
                    else {
                        double *buf = (double *)malloc((size_t)ov->n * 3 * sizeof(double));
                        if (!buf) {
                            E(e, "%s: out of memory", r);
                        } else {
                            for (int j = 0; j < ov->n; j++) {
                                const vj_node *o = &ov->kids[j];
                                char r1[240];
                                snprintf(r1, sizeof r1, "%s/%d", r, j);
                                if (o->type != VJ_ARR || o->n != 3) {
                                    E(e, "%s: expected 3 numbers", r1);
                                    continue;
                                }
                                for (int d = 0; d < 3; d++) {
                                    char r2[256];
                                    snprintf(r2, sizeof r2, "%s/%d", r1, d);
                                    num(e, &o->kids[d], r2, &buf[3 * j + d]);
                                }
                            }
                            b->pattern = buf;
                            b->pattern_k = (int32_t)ov->n;
                        }
                    }
                }
            }
        }
    }
    /* select */
    vn_select_spec *s = &st->select;
    const vj_node *sv = req(e, v, "select", path);
    snprintf(p, sizeof p, "%s/select", path);
    if (sv && is_obj(e, sv, p)) {
        static const char *const SK[] = {"kind", "x", "q", "dof", "alpha", "cap", "adapt_dof", "q_t", NULL};
        keys_ok(e, sv, p, SK);
        char q[200];
        snprintf(q, sizeof q, "%s/kind", p);
        if (str_enum(e, req(e, sv, "kind", p), q, SELS, &i)) s->kind = (vn_select_kind)i;
        double xx;
        snprintf(q, sizeof q, "%s/x", p);
        if (num(e, req(e, sv, "x", p), q, &xx)) s->x = (float)xx;
        fl->has_q = vj_get(sv, "q") != NULL;
        fl->has_dof = vj_get(sv, "dof") != NULL;
        fl->has_alpha = vj_get(sv, "alpha") != NULL;
        opt_num(e, sv, "q", p, 0.0, 1, 1.0, 0.0, &s->q);
        if (opt_int(e, sv, "dof", p, 1, INT32_MAX, 0, &x)) s->dof = (int32_t)x;
        opt_num(e, sv, "alpha", p, 0.0, 1, 1.0, 0.0, &s->alpha);
        const vj_node *ad = vj_get(sv, "adapt_dof");
        snprintf(q, sizeof q, "%s/adapt_dof", p);
        if (ad) boolean(e, ad, q, &s->adapt_dof);
        fl->has_q_t = opt_num(e, sv, "q_t", p, 0.0, 1, 1.0, 0.0, &s->q_t);
        const vj_node *cap = vj_get(sv, "cap");
        if (cap) {
            static const char *const CK[] = {"per_tile", "per_cluster", "overflow", "cluster_radius", NULL};
            snprintf(q, sizeof q, "%s/cap", p);
            if (is_obj(e, cap, q)) {
                keys_ok(e, cap, q, CK);
                opt_int(e, cap, "per_tile", q, 1, INT64_MAX, 0, &s->cap_per_tile);
                opt_int(e, cap, "per_cluster", q, 1, INT64_MAX, 0, &s->cap_per_cluster);
                char r[220];
                snprintf(r, sizeof r, "%s/overflow", q);
                if (str_enum(e, req(e, cap, "overflow", q), r, OVFS, &i)) s->overflow = (vn_overflow_policy)i;
                const vj_node *cr = vj_get(cap, "cluster_radius");
                snprintf(r, sizeof r, "%s/cluster_radius", q);
                if (cr) int_array(e, cr, r, 1, VN_NDIM, s->cluster_radius);
            }
        }
    }
}

/* ---- semantic rules (python/vernier/plan.py check_semantics) ---------------------------------------------------- */
static void semantics(perr *e, vn_plan *p, const spec_flags *sfl, const stage_flags *fl) {
    const vn_box *b = &p->box;
    if (!(b->f[0] < b->f[1])) E(e, "box/f: need f_lo < f_hi");
    /* Per-tile boxes (fd / fdd cells are cut from each f tile's own ranges, tiles.c) */
    if (b->rect_at_fmax == VN_BOX_PER_TILE) {
        if (b->source != VN_SOURCE_ISOLATED) E(e, "box/rect_at_fmax: \"per_tile\" needs an isolated source");
    }
    if (b->fdd_curved && b->rect_at_fmax != VN_BOX_PER_TILE)
        E(e, "box/fdd/region: \"curved\" needs a per-tile box (rect_at_fmax \"per_tile\")");
    if (b->fdd_curved && !(b->fdd_n[0] >= 0.0 && b->fdd_n[1] >= b->fdd_n[0]))
        E(e, "box/fdd/region: \"curved\" needs 0 <= n_lo <= n_hi");
    if (b->fdd_age_tau_s > 0 && b->rect_at_fmax != VN_BOX_PER_TILE)
        E(e, "box/fdd/age_tau_s: the age-consistent region needs a per-tile box (rect_at_fmax \"per_tile\")");
    if (b->fdd_age_tau_s > 0 && b->fd_rule != VN_FD_AGE)
        E(e, "box/fdd/age_tau_s: the age-consistent region needs the fd age rule (spin-down, fd <= 0)");
    if (b->fdd_age_tau_s > 0 && !(b->fdd_n[0] >= 0.0 && b->fdd_n[1] > b->fdd_n[0]))
        E(e, "box/fdd/age_tau_s: the age-consistent region needs 0 <= n_lo < n_hi");
    if (b->fd_rule == VN_FD_RANGE && !(b->fd[0] <= b->fd[1])) E(e, "box/fd: need lo <= hi");
    if (b->fdd_rule == VN_FDD_RANGE && !(b->fdd[0] <= b->fdd[1])) E(e, "box/fdd: need lo <= hi");
    if (!(p->window_gps[0] < p->window_gps[1])) E(e, "data/window_gps: need start < end");
    else if (p->window_gps[1] - p->window_gps[0] < p->T_read * (1 - REL_TOL)) E(e, "data: window shorter than T_read");
    for (int i = 0; i < p->n_spectra; i++)
        for (int j = 0; j < i; j++)
            if (strcmp(p->spectra_info[i].id, p->spectra_info[j].id) == 0) E(e, "spectra: ids are not unique");
    for (int i = 0; i < p->n_spectra; i++) {
        vn_spectra_spec *s = &p->spectra[i];
        const char *sid = p->spectra_info[i].id;
        if (s->segments.kind == VN_SEGSEL_LIST && !sfl[i].list_given) E(e, "spectra/%s: select 'list' needs 'list'", sid);
        if (sfl[i].min_valid_given && s->min_valid_frac > 0.0 && ((s->kind != VN_SPEC_FFT_SEG && s->kind != VN_SPEC_SC_A) || s->emit != VN_EMIT_POWER))
            E(e, "spectra/%s: min_valid_frac needs an fft_seg / sc_a power provider", sid);
        if (s->keep_n > 0) {   /* keep mask: per-detector power providers only (CPU) */
            if ((s->kind != VN_SPEC_FFT_SEG && s->kind != VN_SPEC_SC_A) || s->emit != VN_EMIT_POWER)
                E(e, "spectra/%s: keep_mask needs an fft_seg / sc_a power provider", sid);
            if (s->antenna == VN_ANT_AB) E(e, "spectra/%s: keep_mask needs antenna 'per_detector' or 'f'", sid);
            if (s->lazy) E(e, "spectra/%s: keep_mask is not available for lazy spectra", sid);
        }
        if (s->weight_n > 0) {   /* per-term weights: per-detector / antenna 'f' power providers (CPU) */
            if ((s->kind != VN_SPEC_FFT_SEG && s->kind != VN_SPEC_SC_A) || s->emit != VN_EMIT_POWER)
                E(e, "spectra/%s: term_weight needs an fft_seg / sc_a power provider", sid);
            if (s->antenna == VN_ANT_AB) E(e, "spectra/%s: term_weight needs antenna 'per_detector' or 'f'", sid);
            if (s->lazy) E(e, "spectra/%s: term_weight is not available for lazy spectra", sid);
        }
        if (s->antenna == VN_ANT_AB) {
            if ((s->kind != VN_SPEC_FFT_SEG && s->kind != VN_SPEC_SC_A) || s->emit != VN_EMIT_POWER)
                E(e, "spectra/%s: antenna 'ab' needs an fft_seg / sc_a power provider", sid);
            if (s->min_valid_frac > 0.0) E(e, "spectra/%s: antenna 'ab' excludes min_valid_frac", sid);
            if (s->lazy) E(e, "spectra/%s: antenna 'ab' is not available for lazy spectra", sid);
        }
        if (s->antenna == VN_ANT_F) {   /* antenna "f": sc_a power only */
            if (s->kind != VN_SPEC_SC_A || s->emit != VN_EMIT_POWER)
                E(e, "spectra/%s: antenna 'f' needs an sc_a power provider", sid);
            if (s->min_valid_frac > 0.0) E(e, "spectra/%s: antenna 'f' excludes min_valid_frac", sid);
            if (s->lazy) E(e, "spectra/%s: antenna 'f' is not available for lazy spectra", sid);
            if (s->storage != VN_STORE_F32) E(e, "spectra/%s: antenna 'f' needs storage f32", sid);
        }
        int64_t n = sfl[i].count_given ? s->segments.count : (sfl[i].list_given ? s->segments.count : 0);
        double read = p->T_read * s->read_factor;
        if (n && n * s->T_seg > read * (1 + REL_TOL) && s->segments.kind != VN_SEGSEL_LIST)
            E(e, "spectra/%s: count x T_seg = %g exceeds the data read (%g)", sid, n * s->T_seg, read);
        if (s->kind == VN_SPEC_ZOOM && !s->lazy) E(e, "spectra/%s: zoom spectra are computed on survivors: set lazy = true", sid);
        if ((s->kind == VN_SPEC_DIB || s->kind == VN_SPEC_H4 || s->kind == VN_SPEC_SC_A) && /* fft_seg: complex allowed (W3) */
            s->emit != VN_EMIT_POWER)
            E(e, "spectra/%s: kind %s emits power", sid, SPEC_KINDS[s->kind]);
        if (p->prep.merge_detectors &&
            (s->kind == VN_SPEC_FFT_SEG || s->kind == VN_SPEC_DIB || s->kind == VN_SPEC_H4 || s->kind == VN_SPEC_SC_A))
            E(e, "spectra/%s: kind %s requires prep.merge_detectors = false (per-detector band series)",
              sid, SPEC_KINDS[s->kind]);
        /* n_seg: the selected count, else as many segments as fit into the data read */
        s->n_seg = n ? (int32_t)n : (int32_t)floor(read / s->T_seg + 1e-9);
    }
    int K = p->n_stages;
    for (int i = 0; i < K; i++) {
        vn_stage_spec *st = &p->stages[i];
        const stage_flags *f = &fl[i];
        if (st->k != i) E(e, "stages/%d: k = %d, expected %d (stages are 0..K in order)", i, st->k, i);
        if (!close_rel(st->N * st->T, st->L)) E(e, "stages/%d: N T = %g != L = %g", i, st->N * st->T, st->L);
        st->spectra = -1;
        if (f->spectra_ok)
            for (int j = 0; j < p->n_spectra; j++)
                if (strcmp(p->spectra_info[j].id, f->spectra_id) == 0) st->spectra = j;
        if (st->spectra < 0) E(e, "stages/%d: unknown spectra id '%s'", i, f->spectra_id);
        const vn_spectra_spec *sp = st->spectra >= 0 ? &p->spectra[st->spectra] : NULL;
        if (i > 0) {
            const vn_stage_spec *pv = &p->stages[i - 1];
            /* Only T is monotone (some designs shorten the span at a later stage) */
            if (st->T < pv->T * (1 - REL_TOL)) E(e, "stages/%d: need T_k <= T_k+1", i);
        }
        int lazy_read = sp && sp->lazy && sp->read_factor > 1.0;
        if (st->L > p->T_read * (1 + REL_TOL) && !lazy_read)
            E(e, "stages/%d: L > T_read needs lazy spectra with read_factor > 1 (zoom)", i);
        if (f->seg_given && f->seg_count_given && st->segments.count != st->N) E(e, "stages/%d: segments.count != N", i);
        const vn_combine_spec *c = &st->combine;
        if (sp) {
            int incoh = c->kind == VN_COMB_INCOH_DIRECT || c->kind == VN_COMB_INCOH_TREE || c->kind == VN_COMB_MAXPLUS_TRACK;
            if (c->kind == VN_COMB_MAXPLUS_TRACK && sp->emit == VN_EMIT_COMPLEX) {
                /* Fused coherent-HMM blocks (G fine complex segments per block, T = G T_seg) */
                if (!f->has_G) E(e, "stages/%d: MAXPLUS_TRACK on complex spectra needs G (fine segments per block)", i);
                else if (!close_rel(st->T, c->G * sp->T_seg))
                    E(e, "stages/%d: T = %g != G T_seg = %g", i, st->T, c->G * sp->T_seg);
            } else if (incoh) {
                if (sp->emit != VN_EMIT_POWER) E(e, "stages/%d: %s needs power spectra", i, COMB_KINDS[c->kind]);
                if (!close_rel(st->T, sp->T_seg)) E(e, "stages/%d: %s needs T = spectra T_seg", i, COMB_KINDS[c->kind]);
            }
            if (c->stat != 0 && (c->kind != VN_COMB_COH_SEGCOMB || (c->variant != VN_VAR_SEG_REC && c->variant != VN_VAR_AUTO)))
                E(e, "stages/%d: combine.stat 'lmax2' needs COH_SEGCOMB with variant rec", i);
            /* stack2 review: only INCOH_DIRECT and COH_SEGCOMB read columns per segment (vn_col_lookup_find_seg /
               fd0_act / cu_act); INCOH_TREE, MAXPLUS_TRACK and COH_DIRECT use vn_col_lookup_find and would read the
               unshifted column of spectra demodulated at col_fd + u_s dfd. */
            if (sp->col_shift == VN_SHIFT_PER_SEGMENT && c->kind != VN_COMB_INCOH_DIRECT && c->kind != VN_COMB_COH_SEGCOMB)
                E(e, "stages/%d: spectra col_shift 'per_segment' needs combine.kind INCOH_DIRECT or COH_SEGCOMB", i);
            if (c->kind == VN_COMB_COH_SEGCOMB) {
                if (sp->emit != VN_EMIT_COMPLEX) E(e, "stages/%d: COH_SEGCOMB needs complex spectra", i);
                if (!f->has_G) E(e, "stages/%d: COH_SEGCOMB needs G (fine segments per block)", i);
                else if (!close_rel(st->T, c->G * sp->T_seg))
                    E(e, "stages/%d: T = %g != G T_seg = %g", i, st->T, c->G * sp->T_seg);
            }
        }
        if (c->variant == VN_VAR_XFFT && vn_fft_class(c->G) < 0)
            E(e, "stages/%d: xfft needs G in an FFT size class (r 2^m, r in {1, 3, 5, 9}), got %d", i, c->G);
        int tolerant = f->delta_any || f->J > 0;
        if (tolerant && c->kind != VN_COMB_MAXPLUS_TRACK)
            E(e, "stages/%d: delta > 0 or J > 0 requires combine.kind MAXPLUS_TRACK", i);
        if (f->J > 0 && f->J_cells < 1) E(e, "stages/%d: J = 1 needs J_cells >= 1", i);
        if (f->has_blocktab) {
            if (c->kind != VN_COMB_COH_SEGCOMB || c->variant != VN_VAR_SEG_REC)
                E(e, "stages/%d: combine.blocktab needs COH_SEGCOMB variant 'rec'", i);
            if (i == 0) E(e, "stages/%d: combine.blocktab needs a children stage (k >= 1)", i);
            if (c->stat != 0) E(e, "stages/%d: combine.blocktab and combine.stat lmax2 are exclusive", i);
            /* per-stage stream: plan seed mixed with the stage index (u_g draws, vernier.h VN_RNG_BLOCKTAB) */
            p->stages[i].combine.bt_seed = p->seed ^ (0x9E3779B97F4A7C15ull * (uint64_t)(i + 1));
        }
        const vn_bank_spec *bk = &st->bank;
        if (i == 0 && bk->kind == VN_BANK_CHILDREN) E(e, "stages/%d: stage 0 has a full bank, not children", i);
        if (c->variant == VN_VAR_SHARED && (i == 0 || bk->kind != VN_BANK_CHILDREN))
            E(e, "stages/%d: variant 'shared' needs a children bank (stage k >= 1)", i);
        if (i > 0) {
            if (bk->kind != VN_BANK_CHILDREN) E(e, "stages/%d: stages k >= 1 use bank kind 'children'", i);
            if (!f->has_lattice) E(e, "stages/%d: children bank needs 'lattice'", i);
            if (!f->has_enclosure) E(e, "stages/%d: children bank needs 'enclosure'", i);
            if (!f->has_m_max) E(e, "stages/%d: children bank needs 'm_max'", i);
            if (bk->enclosure == VN_ENCL_RECT_WINDOW && !f->has_win) E(e, "stages/%d: rect_window needs win", i);
            if (bk->enclosure == VN_ENCL_PATH_TUBE && p->stages[i - 1].combine.kind != VN_COMB_MAXPLUS_TRACK)
                E(e, "stages/%d: path_tube children need a MAXPLUS_TRACK parent stage", i);
            const vn_bank_spec *pb = &p->stages[i - 1].bank;
            vn_bank_kind plk = pb->kind == VN_BANK_CHILDREN ? pb->lattice : pb->kind;
            if (bk->enclosure == VN_ENCL_EXACT_CELL) {
                if (bk->lattice != VN_BANK_A3STAR || plk != VN_BANK_A3STAR)
                    E(e, "stages/%d: exact_cell children need a3star child and parent lattices", i);
                if (pb->enclosure == VN_ENCL_PATTERN)
                    E(e, "stages/%d: exact_cell children of a pattern stage are not supported (minkowski_ellipsoid)", i);
            }
            if (bk->enclosure == VN_ENCL_PATTERN) {
                if (bk->lattice != VN_BANK_A3STAR || plk != VN_BANK_A3STAR)
                    E(e, "stages/%d: pattern children need a3star child and parent lattices", i);
                if (!bk->pattern || bk->pattern_k < 1 || bk->pattern_M < 1 || !(bk->pattern_tmax > 0))
                    E(e, "stages/%d: pattern children need bank.pattern {M, offsets, t_max}", i);
                else if (bk->m_max < bk->pattern_k)
                    E(e, "stages/%d: m_max %lld < pattern size %d", i, (long long)bk->m_max, bk->pattern_k);
            } else if (bk->pattern) {
                E(e, "stages/%d: bank.pattern needs enclosure 'pattern'", i);
            }
            /* stack2 review: a pattern parent's rule cell is the nearest-pattern-child region (radius mu t_max), not an
               A3* Voronoi cell; only minkowski_ellipsoid (children.c parent_Q: mu t_max G^-1) encloses it. pattern_law
               would certify a pattern child of a pattern parent on the A3* cell gen_p / M (t_max ~ 1e-3: unsound),
               and conform_windows sizes rect_window children from the decoded steps, not from mu t_max. */
            if (pb->kind == VN_BANK_CHILDREN && pb->enclosure == VN_ENCL_PATTERN &&
                bk->enclosure != VN_ENCL_MINKOWSKI_ELLIPSOID)
                E(e, "stages/%d: children of a pattern stage need enclosure minkowski_ellipsoid", i);
        }
        if (bk->orient != 0 && (bk->kind != VN_BANK_A3STAR || i != 0))
            E(e, "stages/%d: bank orient '111' is only defined for the stage-0 a3star bank", i);
        if (i > 0 && p->stages[i - 1].bank.orient != 0 &&
            bk->enclosure != VN_ENCL_MINKOWSKI_ELLIPSOID && bk->enclosure != VN_ENCL_EXACT_CELL &&
            bk->enclosure != VN_ENCL_PATTERN)
            E(e, "stages/%d: children of an oriented (orient '111') a3star parent need enclosure minkowski_ellipsoid, exact_cell or pattern", i);
        if ((bk->lattice == VN_BANK_A3STAR || bk->lattice == VN_BANK_A2STAR) && (!f->metric_given || !f->has_mu))
            E(e, "stages/%d: lattice %s needs metric and mu", i, BANK_KINDS[bk->lattice]);
        const vn_select_spec *s = &st->select;
        int final = i == K - 1;
        if (s->kind == VN_SEL_CHI2_TAIL && (!f->has_q || !f->has_dof)) E(e, "stages/%d: chi2_tail needs q and dof", i);
        if (s->kind == VN_SEL_UNION_FINAL && !final) E(e, "stages/%d: union_final only at the final stage", i);
        if (s->kind == VN_SEL_UNION_FINAL && !f->has_alpha) E(e, "stages/%d: union_final needs alpha", i);
        if (final && s->kind != VN_SEL_UNION_FINAL && s->kind != VN_SEL_EMPIRICAL)
            E(e, "stages/%d: final stage selector must be union_final (certified) or empirical", i);
        if (s->kind == VN_SEL_EMPIRICAL || s->overflow == VN_OVF_DROP_LOWEST) p->uncertifiable = 1;
        if (s->adapt_dof) {
            const vn_spectra_spec *as = (st->spectra >= 0 && st->spectra < p->n_spectra)
                                            ? &p->spectra[st->spectra] : NULL;
            if (!f->has_q_t) E(e, "stages/%d: adapt_dof needs q_t", i);
            if (!as || (as->kind != VN_SPEC_FFT_SEG && as->kind != VN_SPEC_SC_A) || as->emit != VN_EMIT_POWER)
                E(e, "stages/%d: adapt_dof needs an fft_seg / sc_a power provider", i);
            if (st->combine.G > 1) E(e, "stages/%d: adapt_dof needs G = 1", i);
            if (p->prep.merge_detectors) E(e, "stages/%d: adapt_dof needs per-detector band series (merge_detectors false)", i);
        }
        if (st->spectra >= 0) {
            vn_x_spectra_info *in = &p->spectra_info[st->spectra];
            if (in->first_stage < 0) in->first_stage = i;
            in->last_stage = i;
        }
    }
}

static int spec_is_halfbin(vn_spectra_kind kind) {
    return kind == VN_SPEC_DIB || kind == VN_SPEC_H4 || kind == VN_SPEC_SC_A;
}

static int spec_constrains_fs(const vn_plan *p, int32_t i) {
    if (p->spectra_info[i].first_stage < 0) return 0;
    const vn_spectra_spec *s = &p->spectra[i];
    if (s->kind == VN_SPEC_ZOOM) return 0;
    if (s->lazy && p->spectra_info[i].first_stage > 0) return 0;
    return 1;
}

/* I10: derive the tile band-series sample rate fs >= fs_over_band * band_hz so every eager FFT provider lands on an
 * exact FFT size class N_i = P_fft_i * T_seg_i * fs with N_i % P_fft_i == 0 (bins stay exactly on 1/(P T_seg)). */
double vn_x_tile_fs(const vn_plan *p, const vn_tile_geom *tile) {
    if (!p || !tile || !(tile->band_hz > 0.0) || !(p->prep.fs_over_band > 0.0)) return -1.0;
    double fs_min = p->prep.fs_over_band * tile->band_hz;

    int32_t idx[VN_MAX_SPECTRA];
    double D[VN_MAX_SPECTRA];
    int64_t Pfft[VN_MAX_SPECTRA];
    int64_t minN[VN_MAX_SPECTRA];
    int32_t n_act = 0;
    for (int32_t i = 0; i < p->n_spectra; i++) {
        if (!spec_constrains_fs(p, i)) continue;
        const vn_spectra_spec *s = &p->spectra[i];
        int hb = spec_is_halfbin(s->kind);
        idx[n_act] = i;
        Pfft[n_act] = hb ? 1 : (int64_t)s->P;
        D[n_act] = (double)Pfft[n_act] * s->T_seg;
        minN[n_act] = hb ? 2 : 1;
        n_act++;
    }
    if (n_act == 0) return fs_min;

    int32_t ref = 0;
    for (int32_t k = 1; k < n_act; k++)
        if (D[k] > D[ref]) ref = k;

    double best_fs = INFINITY;
    for (int32_t cls = 0; cls < VN_FFT_NCLASS; cls++) {
        int64_t N0 = vn_fft_class_size(cls);
        if (N0 < minN[ref] || (N0 % Pfft[ref]) != 0) continue;
        double fs = (double)N0 / D[ref];
        if (fs < fs_min * (1.0 - 1e-12) || fs >= best_fs) continue;
        int ok = 1;
        for (int32_t k = 0; k < n_act; k++) {
            double Nd = (double)N0 * (D[k] / D[ref]);
            int64_t Ni = (int64_t)llround(Nd);
            if (Ni < minN[k] || fabs(Nd - (double)Ni) > 1e-9 * (double)Ni ||
                vn_fft_class(Ni) < 0 || (Ni % Pfft[k]) != 0) {
                ok = 0;
                break;
            }
            if (vn_spectra_fft_size(&p->spectra[idx[k]], tile, fs) != Ni) {
                ok = 0;
                break;
            }
        }
        if (ok) best_fs = fs;
    }
    return isfinite(best_fs) ? best_fs : -1.0;
}

/* FFT size classes and I10 compatibility: every provider must fit below 2^VN_FFT_MAXLOG2 (VN_ESCHEMA), and all eager
 * FFT providers sharing the band series must admit a common class-aligned rate fs (VN_ECONFORM). */
static vn_status fft_sizes(perr *e, const vn_plan *p) {
    int64_t nt = 0;
    if (vn_plan_n_tiles(p, NULL, &nt) != VN_OK || nt < 1) {
        E(e, "prep/tile: the box cannot be tiled");
        return VN_ESCHEMA;
    }
    vn_tile_geom g;
    if (vn_plan_tile(p, NULL, 0, &g) != VN_OK) return VN_ESCHEMA;
    double fs_min = p->prep.fs_over_band * g.band_hz;
    for (int i = 0; i < p->n_spectra; i++) {
        if (p->spectra_info[i].first_stage < 0) continue;
        int64_t n = vn_spectra_fft_size(&p->spectra[i], &g, fs_min);
        if (n <= 0 || vn_fft_class(n) < 0)
            E(e, "spectra/%s: the segment FFT (P T_seg fs) has no size class below 2^%d", p->spectra_info[i].id,
              VN_FFT_MAXLOG2);
    }
    if (e->n > 0) return VN_ESCHEMA;
    if (vn_x_tile_fs(p, &g) < 0.0) {
        E(e, "spectra: providers sharing one band series have no compatible FFT size class rate fs (I10)");
        return VN_ECONFORM;
    }
    return VN_OK;
}

/* The provider's own rule (vn_spectra_fft_size) at the derived tile rate vn_x_tile_fs; -1 if none fits. */
int64_t vn_x_fft_size(const vn_plan *p, int32_t spectra, const vn_tile_geom *tile) {
    if (!p || !tile || spectra < 0 || spectra >= p->n_spectra) return -1;
    double fs = vn_x_tile_fs(p, tile);
    if (!(fs > 0.0)) fs = p->prep.fs_over_band * tile->band_hz;
    int64_t n = vn_spectra_fft_size(&p->spectra[spectra], tile, fs);
    return (n > 0 && vn_fft_class(n) >= 0) ? n : -1;
}

/* ---- derived fields (decoder-filled, not in the JSON) ------------------------------------------------------------ */
/* Central run of the N_sel segments closest to refTime in a partition of n_tot segments of length T starting at x0
 * (relative to refTime): index of its first segment. The rule of spectra.c resolve_segments (rank |2 g + 1 - gc2|, refTime
 * snapped to the nearest half segment within max(1e-3 T, 10 s), ties to the lower index); the N_sel best ranks of a
 * uniform partition form one contiguous run. */
static int64_t central_run(double x0, double T, int64_t n_tot, int64_t n_sel) {
    if (n_sel >= n_tot) return 0;
    const double x2 = -2.0 * x0, m2 = nearbyint(x2 / T), snap = 2.0 * fmax(1.0e-3 * T, 10.0);
    const double gc2 = fabs(x2 - m2 * T) < snap ? m2 : x2 / T;
    int64_t a = (int64_t)floor(0.5 * (gc2 - (double)n_sel)) - 1;
    if (a > n_tot - n_sel) a = n_tot - n_sel;
    if (a < 0) a = 0;
    /* move the run up while its first segment ranks behind the one after its last */
    while (a + n_sel < n_tot && fabs(2.0 * (double)a + 1.0 - gc2) > fabs(2.0 * (double)(a + n_sel) + 1.0 - gc2)) a++;
    return a;
}

/* Partition and segment selection of a provider as planned (exec_internal.h vn_x_partition). The provider partitions the
 * band series of length T_bs = min(window, T_read read_factor) around refTime, clamped to the window
 * (vn_x_compute_span_window), into floor(T_bs / T_seg) centred segments and keeps its own selection (spectra.c
 * resolve_segments). Python counterpart: gap_law.provider_partition. */
int vn_x_provider_partition(const vn_plan *p, const vn_spectra_spec *sp, vn_x_partition *q) {
    const double w0 = p->window_gps[0], w1 = p->window_gps[1], W = w1 - w0, Ts = sp->T_seg, ref = p->box.ref_time_gps;
    memset(q, 0, sizeof *q);
    if (!(Ts > 0.0) || !(W > 0.0)) return 0;
    const double rf = sp->read_factor > 0.0 ? sp->read_factor : 1.0;
    double T_bs = p->T_read > 0.0 ? p->T_read * rf : W;
    if (T_bs > W) T_bs = W;
    double t0 = ref - 0.5 * T_bs;
    if (t0 < w0) t0 = w0;
    if (t0 > w1 - T_bs) t0 = w1 - T_bs;
    int64_t n_tot = (int64_t)floor(T_bs / Ts + 1e-9);
    if (n_tot < 1) n_tot = 1;
    int64_t n_sel = sp->segments.count > 0 ? sp->segments.count : (sp->n_seg > 0 ? sp->n_seg : n_tot);
    if (n_sel > n_tot) n_sel = n_tot;
    q->T_bs = T_bs;
    q->t0 = t0;
    q->x0 = (T_bs >= (double)n_tot * Ts ? t0 + 0.5 * (T_bs - (double)n_tot * Ts) : t0) - ref;
    q->n_total = n_tot;
    q->n_sel = n_sel;
    q->list = sp->segments.kind == VN_SEGSEL_LIST ? sp->segments.list : NULL;
    q->g0 = q->list ? 0 : central_run(q->x0, Ts, n_tot, n_sel);
    /* one segment over the whole series (spectra.c segment_bounds_and_tmid; the power kinds keep T_seg) */
    q->full = n_tot == 1 && T_bs <= 1.25 * Ts &&
              (sp->kind == VN_SPEC_COH_SPAN || sp->kind == VN_SPEC_FSTAT_SEG || sp->kind == VN_SPEC_ZOOM);
    return 1;
}

/* Centre (relative to refTime) of the segments stage st combines, as the executor selects them: the combiners take the
 * central N G segments of the provider, s_start = (n_seg - N G) / 2; a stage "list" the provider segments whose midpoints
 * lie in the listed window blocks of length T (exec.c stage_view).
 * The stage's metric lattice is built about this epoch: a lattice centred elsewhere (e.g. on the blocks of a partition
 * of the whole window into lengths T, T / 2 away for a single block and an even block count) does not cover its cell at
 * the designed mismatch. Certificate side and twin: gap_law.stage_centre (same arithmetic), gap_law.stage_segments;
 * agreement with the segments the executor resolves: tests/unit/test_stage_centre.py. Snapped to 0 below 1e-9 T. */
static double stage_centre(const vn_plan *p, const vn_stage_spec *st) {
    const vn_spectra_spec *sp = &p->spectra[st->spectra];
    const double Ts = sp->T_seg, T = st->T, ref = p->box.ref_time_gps;
    vn_x_partition q;
    if (!(T > 0.0) || !vn_x_provider_partition(p, sp, &q)) return 0.0;
    double c, sum = 0.0;
    int64_t m = 0;
    if (q.full) {
        c = (q.t0 - ref) + 0.5 * q.T_bs;
    } else if (st->segments.kind == VN_SEGSEL_LIST && st->segments.list) {
        const double W = p->window_gps[1] - p->window_gps[0];
        const double b0 = p->window_gps[0] + 0.5 * (W - floor(W / T + 1e-9) * T) - ref;
        for (int64_t s = 0; s < q.n_sel; s++) {
            const double tm = q.x0 + ((double)(q.list ? q.list[s] : q.g0 + s) + 0.5) * Ts, b = floor((tm - b0) / T);
            for (int32_t i = 0; i < st->segments.count; i++)
                if ((double)st->segments.list[i] == b) { sum += tm; m++; break; }
        }
        c = m ? sum / (double)m : 0.0;
    } else {
        int64_t G = (int64_t)floor(T / Ts + 0.5);
        if (G < 1 || q.n_sel == 1) G = 1;
        const int64_t need = (int64_t)st->N * G < q.n_sel ? (int64_t)st->N * G : q.n_sel, s0 = (q.n_sel - need) / 2;
        if (q.list) {
            for (int64_t s = s0; s < s0 + need; s++, m++) sum += q.x0 + ((double)q.list[s] + 0.5) * Ts;
            c = m ? sum / (double)m : 0.0;
        } else {
            c = q.x0 + ((double)(q.g0 + s0) + 0.5 * (double)need) * Ts;
        }
    }
    return fabs(c) < 1e-9 * T ? 0.0 : c;
}

static int rect_kind(vn_bank_kind k) { return k == VN_BANK_FFTGRID || k == VN_BANK_RECT_FMEAN; }
static int coherent_comb(vn_combiner_kind k) { return k == VN_COMB_COH_SEGCOMB || k == VN_COMB_COH_DIRECT; }

/* R1 (ABI 3) bank geometry and B2 phase64, from the spectra providers, segments and the tiling:
 *  - f_bin_hz = 1 / (P T_seg) of the stage's provider;
 *  - fftgrid / rect_fmean: step[0] = 0 (f step = f_bin_hz); step[1], step[2] = tile extent / provider columns for a
 *    dimension with more than one column, else 0 (unresolved); fd gets one column per tile when fdd is resolved;
 *  - t_centre = centre of the segments the stage combines minus refTime (stage_centre);
 *  - nest_cell (shift "nested", rectangular grid under a rectangular parent grid) = the parent stage's grid cell;
 *  - phase64 = 1 when a segment-centred phase can exceed VN_FP32_PHASE_MAX_CYCLES: fs T_seg / 4 cycles at the band
 *    series rate fs = fs_over_band band_hz (tile 0). */
static void derive(vn_plan *p) {
    double tsz[3];
    vn_x_plan_tile_size(p, tsz);
    vn_tile_geom g0;
    int have_g0 = vn_plan_tile(p, NULL, 0, &g0) == VN_OK;
    double fs0 = 0.0;
    if (have_g0) {
        fs0 = vn_x_tile_fs(p, &g0);
        if (!(fs0 > 0.0)) fs0 = p->prep.fs_over_band * g0.band_hz;
    }
    for (int i = 0; i < p->n_spectra; i++) {
        vn_spectra_spec *s = &p->spectra[i];
        s->phase64 = 0.25 * fs0 * s->T_seg > VN_FP32_PHASE_MAX_CYCLES;
    }
    for (int k = 0; k < p->n_stages; k++) {
        vn_stage_spec *st = &p->stages[k];
        vn_bank_spec *b = &st->bank;
        const vn_spectra_spec *sp = &p->spectra[st->spectra];
        vn_bank_kind lk = b->kind == VN_BANK_CHILDREN ? b->lattice : b->kind;
        int32_t eff_P = (sp->kind == VN_SPEC_DIB || sp->kind == VN_SPEC_H4 || sp->kind == VN_SPEC_SC_A) ? 2 : sp->P;
        b->f_bin_hz = 1.0 / ((double)eff_P * sp->T_seg);
        b->t_centre = stage_centre(p, st);
        int explicit_step = b->step[0] > 0 || b->step[1] > 0 || b->step[2] > 0; /* I7a: plan's bank.step */
        double given[VN_NPHYS] = {b->step[0], b->step[1], b->step[2]};
        for (int d = 0; d < VN_NPHYS; d++) b->step[d] = b->nest_cell[d] = 0.0;
        b->anchored = 0;
        if (rect_kind(lk) && explicit_step) {
            for (int d = 0; d < VN_NPHYS; d++) b->step[d] = given[d];
        } else if (rect_kind(lk) && coherent_comb(st->combine.kind)) {
            /* I7a: coherent stages (COH_SEGCOMB, COH_DIRECT): f step 1/(P T_k); fd (fdd) steps from the diagonal of
             * the coherent metric of T_k, g_fdfd = pi^2 T^4 / 180, g_fddfdd = pi^2 T^6 / 4032, at the per-dimension
             * mismatch m = bank.mu if given, else the f step's own mismatch pi^2 / (12 P^2): step = 2 sqrt(m / g).
             * fdd is resolved when the box has an fdd extent. */
            double T = st->T, P = (double)sp->P, pi2 = 9.869604401089358;
            double m = b->mu > 0 ? b->mu : pi2 / (12.0 * P * P);
            b->step[0] = 1.0 / (P * T);
            /* A full-bank COH_SEGCOMB over G > 1 segments resolves 1/(2 T) in frequency */
            if (st->combine.kind == VN_COMB_COH_SEGCOMB && st->combine.G > 1 && b->kind != VN_BANK_CHILDREN)
                b->step[0] = 1.0 / (2.0 * T);
            b->step[1] = 2.0 * sqrt(m / (pi2 * T * T * T * T / 180.0));
            double lo[3], hi[3];
            vn_x_plan_box_bounds(p, lo, hi);
            if (hi[2] > lo[2]) b->step[2] = 2.0 * sqrt(m / (pi2 * T * T * T * T * T * T / 4032.0));
        } else if (rect_kind(lk) &&
                   (st->combine.kind == VN_COMB_INCOH_TREE ||
                    (st->combine.kind == VN_COMB_INCOH_DIRECT && st->N > 1 &&
                     ((sp->n_col_fd <= 1 && sp->n_col_fdd <= 1) ||
                      (k > 0 && b->kind == VN_BANK_CHILDREN &&
                       p->stages[k - 1].combine.kind == VN_COMB_INCOH_TREE))))) {
            /* Inter-segment drift lattice for INCOH_TREE (FDMT / MC-FDMT / CS-FDMT) and multi-segment INCOH_DIRECT
             * without provider columns (or child_batch of INCOH_TREE):
             *   step[1] = f_bin / dt_span          (1-bin linear drift across tree / stage span),
             *   step[2] = 16 f_bin / dt_span^2     (2-bin parabolic sagitta, CS-FDMT m_int = 1). */
            double lo[3], hi[3];
            vn_x_plan_box_bounds(p, lo, hi);
            double fd_span = hi[1] - lo[1], fdd_span = hi[2] - lo[2];
            double dt_span = 0.0;
            int32_t n_leaves = st->N;
            if (st->combine.kind == VN_COMB_INCOH_TREE) {
                int32_t G_inc = st->combine.tree_G_inc > 0 ? st->combine.tree_G_inc : 1;
                int32_t L_tree = st->combine.tree_L;
                if (L_tree == 0) {
                    int32_t leaves = (st->N + G_inc - 1) / G_inc;
                    while ((1 << L_tree) < leaves && L_tree < 15) L_tree++;
                }
                if (L_tree >= 0 && L_tree <= 30) {
                    n_leaves = 1 << L_tree;
                    if (n_leaves > 1) dt_span = (double)(n_leaves - 1) * (double)G_inc * sp->T_seg;
                } else {
                    n_leaves = 0;
                }
            } else {
                dt_span = (double)(st->N - 1) * sp->T_seg;
            }
            if (dt_span > 0.0 && fd_span > 0.0) {
                double s_fd = b->f_bin_hz / dt_span;
                if (s_fd < fd_span) b->step[1] = s_fd;
            }
            if (n_leaves >= 4 && b->step[1] > 0.0 && dt_span > 0.0 && fdd_span > 0.0) {
                double s_fdd = 16.0 * b->f_bin_hz / (dt_span * dt_span);
                if (s_fdd < fdd_span) b->step[2] = s_fdd;
            }
        } else if (rect_kind(lk)) {
            b->anchored = 1; /* I4: nodes on the provider's bins and columns */
            int32_t ncol[3] = {1, sp->n_col_fd, sp->n_col_fdd};
            for (int d = 1; d < 3; d++)
                if (ncol[d] > 1 && tsz[d] > 0) b->step[d] = tsz[d] / (double)ncol[d];
            if (b->step[2] > 0 && !(b->step[1] > 0) && tsz[1] > 0) b->step[1] = tsz[1];
            /* MAXPLUS_TRACK on complex spectra (fused coherent blocks of G segments): its cells are the blocks' bins,
             * 1 / (P T_k) = f_bin / G (Nf = n_bins G) */
            if (st->combine.kind == VN_COMB_MAXPLUS_TRACK && sp->emit == VN_EMIT_COMPLEX && st->combine.G > 1)
                b->step[0] = b->f_bin_hz / (double)st->combine.G;
        }
        if (rect_kind(lk) && b->shift == VN_SHIFT_NESTED && k > 0) {
            const vn_bank_spec *pb = &p->stages[k - 1].bank;
            vn_bank_kind plk = pb->kind == VN_BANK_CHILDREN ? pb->lattice : pb->kind;
            if (rect_kind(plk)) {
                b->nest_cell[0] = pb->step[0] > 0 ? pb->step[0] : pb->f_bin_hz;
                b->nest_cell[1] = pb->step[1];
                b->nest_cell[2] = pb->step[2];
            }
        }
    }
}

/* I4 checks after derive: anchored stages' f steps divide stage 0's (one global bin grid for all tiles), and
 * MAXPLUS_TRACK stages run on anchored rectangular banks (their cells are the provider's bins). */
static void anchor_rules(perr *e, const vn_plan *p) {
    const vn_bank_spec *b0 = &p->stages[0].bank;
    double f0 = b0->step[0] > 0 ? b0->step[0] : b0->f_bin_hz;
    for (int k = 0; k < p->n_stages; k++) {
        const vn_stage_spec *st = &p->stages[k];
        const vn_bank_spec *b = &st->bank;
        if (b->anchored && p->box.rect_at_fmax == VN_BOX_PER_TILE)
            E(e, "stages/%d: anchored banks (provider columns) are not supported with a \"per_tile\" box", k);
        if (st->combine.kind == VN_COMB_MAXPLUS_TRACK && !b->anchored)
            E(e, "stages/%d: MAXPLUS_TRACK needs a rectangular bank (fftgrid / rect_fmean) on its provider's bins", k);
        /* Random strip offset (shift "strip"): defined for the INCOH_TREE stage bank only (box-centred rectangular
         * drift lattice, its own fd steps); anywhere else "strip" has no meaning. */
        if (b->shift == VN_SHIFT_STRIP &&
            (st->combine.kind != VN_COMB_INCOH_TREE || b->kind == VN_BANK_CHILDREN || b->anchored ||
             !(b->kind == VN_BANK_FFTGRID || b->kind == VN_BANK_RECT_FMEAN)))
            E(e, "stages/%d: bank shift 'strip' needs an INCOH_TREE stage with an fftgrid / rect_fmean bank", k);
        if (!b->anchored || k == 0 || !b0->anchored) continue;
        double fk = b->step[0] > 0 ? b->step[0] : b->f_bin_hz, r = f0 / fk;
        if (!(fabs(r - floor(r + 0.5)) <= 1e-9 * r && r >= 1.0 - 1e-9))
            E(e, "stages/%d: anchored f step %g does not divide stage 0's %g (one bin grid for all tiles)", k, fk, f0);
    }
}

/* ---- public API -------------------------------------------------------------------------------------------------- */
vn_status vn_plan_load_json(const char *json, size_t n, vn_plan **out) {
    if (out) *out = NULL;
    if (!json || !out) return VN_EINVAL;
    g_err[0] = '\0';
    vj_pool *pool = NULL;
    const vj_node *root = NULL;
    char jerr[256];
    vn_status st = vj_parse(json, n, &pool, &root, jerr, sizeof jerr);
    if (st != VN_OK) {
        vn_x_set_error("%s", jerr);
        return st;
    }
    vn_plan *p = calloc(1, sizeof *p);
    if (!p) { vj_free(pool); return VN_ENOMEM; }
    perr *e = calloc(1, sizeof *e);
    spec_flags sfl[VN_MAX_SPECTRA];
    stage_flags *fl = calloc(VN_MAX_STAGES, sizeof *fl);
    if (!e || !fl) { free(e); free(fl); free(p); vj_free(pool); return VN_ENOMEM; }
    memset(sfl, 0, sizeof sfl);
    int32_t *lists = NULL;
    int64_t nl_used = 0, nl_cap = 0;

    /* "model": hashed, ignored by the decoder (Python validates it against the schema) */
    /* "binary": ABI 5, optional orbital extension of the spectra and stages of a binary_circ plan; hashed,
       ignored by the decoder, read by the binary module (docs/IFACE_binary.md) */
    static const char *const TOP[] = {"schema", "meta", "model", "box", "data", "prep", "spectra", "stages", "rng",
                                      "cost", "binary", NULL};
    if (is_obj(e, root, "(root)")) {
        keys_ok(e, root, "(root)", TOP);
        const vj_node *sc = req(e, root, "schema", "(root)");
        if (sc && !(sc->type == VJ_STR && strcmp(sc->str, VN_PLAN_SCHEMA) == 0))
            E(e, "schema: must be '%s'", VN_PLAN_SCHEMA);
        const vj_node *meta = vj_get(root, "meta");
        if (meta) is_obj(e, meta, "meta");
        decode_box(e, req(e, root, "box", "(root)"), &p->box);
        const vj_node *bin = vj_get(root, "binary");
        if (bin && is_obj(e, bin, "binary") && p->box.source != VN_SOURCE_BINARY_CIRC)
            E(e, "binary: only allowed with box.source 'binary_circ'");
        decode_prep(e, req(e, root, "prep", "(root)"), &p->prep);
        decode_data(e, req(e, root, "data", "(root)"), p); /* after prep: sets prep.noise */
        if (p->prep.median_bias < 0) /* default floor estimator by noise kind */
            p->prep.median_bias = p->prep.noise == VN_NOISE_RUNNING_MEDIAN ? 1 : 0;
        const vj_node *sa = req(e, root, "spectra", "(root)");
        if (sa) {
            if (sa->type != VJ_ARR || sa->n < 1 || sa->n > VN_MAX_SPECTRA) E(e, "spectra: expected 1..8 providers");
            else {
                p->n_spectra = sa->n;
                for (int i = 0; i < sa->n; i++)
                    decode_spectra(e, &sa->kids[i], i, &p->spectra[i], &p->spectra_info[i], &sfl[i], &lists, &nl_used,
                                   &nl_cap);
            }
        }
        const vj_node *ka = req(e, root, "stages", "(root)");
        if (ka) {
            if (ka->type != VJ_ARR || ka->n < 1 || ka->n > VN_MAX_STAGES) E(e, "stages: expected 1..16 stages");
            else {
                p->n_stages = ka->n;
                for (int i = 0; i < ka->n; i++)
                    decode_stage(e, &ka->kids[i], i, &p->stages[i], &fl[i], &lists, &nl_used, &nl_cap);
            }
        }
        const vj_node *rng = req(e, root, "rng", "(root)");
        if (rng && is_obj(e, rng, "rng")) {
            static const char *const RK[] = {"seed", "generator", NULL};
            keys_ok(e, rng, "rng", RK);
            const vj_node *sd = req(e, rng, "seed", "rng");
            if (sd) {
                if (sd->type != VJ_NUM || !sd->is_int || (sd->neg && sd->mag))
                    E(e, "rng/seed: expected an integer in [0, 2^64 - 1]");
                else p->seed = sd->mag;
            }
            const vj_node *gen = req(e, rng, "generator", "rng");
            if (gen && !(gen->type == VJ_STR && strcmp(gen->str, "philox4x32-10") == 0))
                E(e, "rng/generator: must be 'philox4x32-10'");
        }
        const vj_node *cost = vj_get(root, "cost");
        if (cost && is_obj(e, cost, "cost")) {
            static const char *const CK[] = {"price_set", "objective", "budget", "max_ram_bytes", NULL};
            keys_ok(e, cost, "cost", CK);
            const vj_node *ps = req(e, cost, "price_set", "cost");
            if (ps && ps->type != VJ_STR) E(e, "cost/price_set: expected string");
            const vj_node *ob = vj_get(cost, "objective");
            int oi;
            if (ob) str_enum(e, ob, "cost/objective", OBJECTIVES, &oi);
            double bud;
            opt_num(e, cost, "budget", "cost", 0.0, 1, NAN, 0.0, &bud);
            opt_int(e, cost, "max_ram_bytes", "cost", 0, INT64_MAX, 0, &p->max_ram_bytes);
        }
    }
    if (p->prep.mask_fill) p->prep.mask_fill_seed = vn_mf_seed_from_rng(p->seed); /* mask-fill seed from the plan rng */
    /* fix up segment list pointers (stored as offset + 1 while the storage could move) */
    p->seglists = lists;
    for (int i = 0; i < p->n_spectra; i++) {
        if (p->spectra[i].segments.list)
            p->spectra[i].segments.list = lists + ((intptr_t)p->spectra[i].segments.list - 1);
        if (p->spectra[i].keep_mask)
            p->spectra[i].keep_mask = lists + ((intptr_t)p->spectra[i].keep_mask - 1);
        if (p->spectra[i].term_weight)
            p->spectra[i].term_weight = (const float *)(lists + ((intptr_t)p->spectra[i].term_weight - 1));
    }
    for (int i = 0; i < p->n_stages; i++)
        if (p->stages[i].segments.list)
            p->stages[i].segments.list = lists + ((intptr_t)p->stages[i].segments.list - 1);
    vn_status err_st = VN_ESCHEMA;
    if (e->n == 0) semantics(e, p, sfl, fl);
    if (e->n == 0) err_st = fft_sizes(e, p);
    if (e->n == 0) derive(p);
    if (e->n == 0) anchor_rules(e, p);
    if (e->n == 0 && vn_x_per_tile_offsets(p) != VN_OK) E(e, "box: per-tile fd tiling has too many f tiles");
    vj_free(pool);
    free(fl);
    if (e->n) {
        vn_x_set_error("plan: %d error(s):\n%s", e->n, e->msg);
        free(e);
        vn_plan_free(p);
        /* fft_sizes may report VN_ECONFORM (I10); every other decoder error (also later ones) is VN_ESCHEMA */
        return err_st != VN_OK ? err_st : VN_ESCHEMA;
    }
    free(e);
    vn_sha256_hex(json, n, p->sha256);
    *out = p;
    return VN_OK;
}

void vn_plan_free(vn_plan *p) {
    if (!p) return;
    for (int i = 0; i < VN_MAX_STAGES; i++) free((void *)p->stages[i].bank.pattern);
    free(p->pt_off);
    free(p->seglists);
    free(p);
}

vn_status vn_plan_sha256(const vn_plan *p, char out[VN_SHA256_HEX]) {
    if (!p || !out) return VN_EINVAL;
    memcpy(out, p->sha256, VN_SHA256_HEX);
    return VN_OK;
}

int32_t vn_plan_n_stages(const vn_plan *p) { return p ? p->n_stages : -1; }
int32_t vn_plan_n_spectra(const vn_plan *p) { return p ? p->n_spectra : -1; }

vn_status vn_plan_box(const vn_plan *p, vn_box *out) {
    if (!p || !out) return VN_EINVAL;
    *out = p->box;
    return VN_OK;
}

vn_status vn_plan_prep(const vn_plan *p, vn_prep_spec *out) {
    if (!p || !out) return VN_EINVAL;
    *out = p->prep;
    return VN_OK;
}

vn_status vn_plan_spectra(const vn_plan *p, int32_t i, vn_spectra_spec *out) {
    if (!p || !out || i < 0 || i >= p->n_spectra) return VN_EINVAL;
    *out = p->spectra[i];
    return VN_OK;
}

vn_status vn_plan_stage(const vn_plan *p, int32_t k, vn_stage_spec *out) {
    if (!p || !out || k < 0 || k >= p->n_stages) return VN_EINVAL;
    *out = p->stages[k];
    return VN_OK;
}

vn_status vn_plan_seed(const vn_plan *p, uint64_t *seed) {
    if (!p || !seed) return VN_EINVAL;
    *seed = p->seed;
    return VN_OK;
}
