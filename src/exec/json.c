/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Minimal JSON reader (RFC 8259) for plans: strict grammar, duplicate keys rejected, depth <= 64, numbers converted
 * with strtod in the C locale (correctly rounded, so Python's shortest repr round-trips exactly). */
#include <errno.h>
#include <locale.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "exec_internal.h"

#define VJ_MAX_DEPTH 64

typedef struct vj_block {
    struct vj_block *next;
    size_t size, used;
    unsigned char mem[];
} vj_block;

struct vj_pool {
    vj_block *head;
};

static void *pool_alloc(vj_pool *p, size_t n) {
    n = VN_ROUND_UP(n ? n : 1, 16);
    if (!p->head || p->head->size - p->head->used < n) {
        size_t sz = n > 65536 ? n : 65536;
        vj_block *b = malloc(sizeof *b + sz);
        if (!b) return NULL;
        b->next = p->head;
        b->size = sz;
        b->used = 0;
        p->head = b;
    }
    void *r = p->head->mem + p->head->used;
    p->head->used += n;
    return r;
}

void vj_free(vj_pool *p) {
    if (!p) return;
    vj_block *b = p->head;
    while (b) {
        vj_block *n = b->next;
        free(b);
        b = n;
    }
    free(p);
}

typedef struct {
    const char *s, *end, *base;
    vj_pool *pool;
    char *err;
    size_t errlen;
    int failed;
} vj_ctx;

static void fail(vj_ctx *c, const char *msg) {
    if (!c->failed && c->err && c->errlen)
        snprintf(c->err, c->errlen, "JSON: %s at byte %td", msg, c->s - c->base);
    c->failed = 1;
}

static void failat(vj_ctx *c, const char *msg, const char *at) {
    if (!c->failed && c->err && c->errlen) snprintf(c->err, c->errlen, "JSON: %s at byte %td", msg, at - c->base);
    c->failed = 1;
}

static void ws(vj_ctx *c) {
    while (c->s < c->end && (*c->s == ' ' || *c->s == '\t' || *c->s == '\n' || *c->s == '\r')) c->s++;
}

static int hexval(char h) {
    if (h >= '0' && h <= '9') return h - '0';
    if (h >= 'a' && h <= 'f') return h - 'a' + 10;
    if (h >= 'A' && h <= 'F') return h - 'A' + 10;
    return -1;
}

static int read_u4(vj_ctx *c, unsigned *u) {
    if (c->end - c->s < 4) return 0;
    unsigned v = 0;
    for (int i = 0; i < 4; i++) {
        int h = hexval(c->s[i]);
        if (h < 0) return 0;
        v = v * 16 + (unsigned)h;
    }
    c->s += 4;
    *u = v;
    return 1;
}

static int put_utf8(char *o, unsigned cp) {
    if (cp < 0x80) { o[0] = (char)cp; return 1; }
    if (cp < 0x800) { o[0] = (char)(0xc0 | (cp >> 6)); o[1] = (char)(0x80 | (cp & 0x3f)); return 2; }
    if (cp < 0x10000) {
        o[0] = (char)(0xe0 | (cp >> 12)); o[1] = (char)(0x80 | ((cp >> 6) & 0x3f)); o[2] = (char)(0x80 | (cp & 0x3f));
        return 3;
    }
    o[0] = (char)(0xf0 | (cp >> 18)); o[1] = (char)(0x80 | ((cp >> 12) & 0x3f));
    o[2] = (char)(0x80 | ((cp >> 6) & 0x3f)); o[3] = (char)(0x80 | (cp & 0x3f));
    return 4;
}

static int parse_string(vj_ctx *c, const char **out, size_t *outlen) {
    /* c->s at the opening quote */
    c->s++;
    const char *p = c->s;
    size_t cap = 0;
    while (p < c->end && *p != '"') {
        if (*p == '\\') p++;
        p++;
        cap++;
    }
    if (p >= c->end) { failat(c, "unterminated string", c->s); return 0; }
    char *o = pool_alloc(c->pool, 4 * cap + 1);
    if (!o) { fail(c, "out of memory"); return 0; }
    size_t n = 0;
    while (c->s < c->end && *c->s != '"') {
        unsigned char ch = (unsigned char)*c->s;
        if (ch < 0x20) { failat(c, "control character in string", c->s); return 0; }
        if (ch != '\\') { o[n++] = (char)ch; c->s++; continue; }
        c->s++;
        if (c->s >= c->end) { failat(c, "bad escape", c->s); return 0; }
        char e = *c->s++;
        switch (e) {
        case '"': o[n++] = '"'; break;
        case '\\': o[n++] = '\\'; break;
        case '/': o[n++] = '/'; break;
        case 'b': o[n++] = '\b'; break;
        case 'f': o[n++] = '\f'; break;
        case 'n': o[n++] = '\n'; break;
        case 'r': o[n++] = '\r'; break;
        case 't': o[n++] = '\t'; break;
        case 'u': {
            unsigned u;
            if (!read_u4(c, &u)) { failat(c, "bad \\u escape", c->s); return 0; }
            if (u >= 0xd800 && u < 0xdc00) {
                unsigned lo;
                if (c->end - c->s < 6 || c->s[0] != '\\' || c->s[1] != 'u') {
                    failat(c, "lone surrogate", c->s);
                    return 0;
                }
                c->s += 2;
                if (!read_u4(c, &lo) || lo < 0xdc00 || lo >= 0xe000) {
                    failat(c, "bad surrogate pair", c->s);
                    return 0;
                }
                u = 0x10000 + ((u - 0xd800) << 10) + (lo - 0xdc00);
            } else if (u >= 0xdc00 && u < 0xe000) {
                failat(c, "lone surrogate", c->s);
                return 0;
            }
            n += (size_t)put_utf8(o + n, u);
            break;
        }
        default: failat(c, "bad escape", c->s - 1); return 0;
        }
    }
    c->s++; /* closing quote */
    o[n] = '\0';
    *out = o;
    *outlen = n;
    return 1;
}

static int parse_number(vj_ctx *c, vj_node *v) {
    const char *st = c->s, *p = c->s;
    int neg = 0, is_int = 1;
    if (p < c->end && *p == '-') { neg = 1; p++; }
    if (p >= c->end) { failat(c, "bad number", st); return 0; }
    if (*p == '0') p++;
    else if (*p >= '1' && *p <= '9') while (p < c->end && *p >= '0' && *p <= '9') p++;
    else { failat(c, "bad number", st); return 0; }
    if (p < c->end && *p == '.') {
        is_int = 0;
        p++;
        if (p >= c->end || *p < '0' || *p > '9') { failat(c, "bad fraction", st); return 0; }
        while (p < c->end && *p >= '0' && *p <= '9') p++;
    }
    if (p < c->end && (*p == 'e' || *p == 'E')) {
        is_int = 0;
        p++;
        if (p < c->end && (*p == '+' || *p == '-')) p++;
        if (p >= c->end || *p < '0' || *p > '9') { failat(c, "bad exponent", st); return 0; }
        while (p < c->end && *p >= '0' && *p <= '9') p++;
    }
    size_t len = (size_t)(p - st);
    char tmp[128];
    char *buf = len < sizeof tmp ? tmp : malloc(len + 1);
    if (!buf) { fail(c, "out of memory"); return 0; }
    memcpy(buf, st, len);
    buf[len] = '\0';
    errno = 0;
    double d = strtod(buf, NULL); /* the caller switched the thread to the C locale */
    v->type = VJ_NUM;
    v->num = d;
    v->neg = neg;
    v->is_int = 0;
    if (is_int) {
        uint64_t m = 0;
        int ovf = 0;
        for (const char *q = buf + neg; *q; q++) {
            uint64_t dgt = (uint64_t)(*q - '0');
            if (m > (UINT64_MAX - dgt) / 10) { ovf = 1; break; }
            m = m * 10 + dgt;
        }
        if (!ovf) { v->is_int = 1; v->mag = m; }
    }
    if (buf != tmp) free(buf);
    c->s = p;
    return 1;
}

static int parse_value(vj_ctx *c, vj_node *v, int depth);

typedef struct {
    vj_node *v;
    const char **k;
    int n, cap;
} vj_vec;

static int vec_push(vj_vec *a, int with_keys) {
    if (a->n == a->cap) {
        int nc = a->cap ? 2 * a->cap : 8;
        vj_node *nv = realloc(a->v, (size_t)nc * sizeof *nv);
        if (!nv) return 0;
        a->v = nv;
        if (with_keys) {
            const char **nk = realloc((void *)a->k, (size_t)nc * sizeof *nk);
            if (!nk) return 0;
            a->k = nk;
        }
        a->cap = nc;
    }
    memset(&a->v[a->n], 0, sizeof a->v[0]);
    a->n++;
    return 1;
}

static int finish_vec(vj_ctx *c, vj_vec *a, vj_node *v, int with_keys) {
    v->n = a->n;
    v->kids = pool_alloc(c->pool, (size_t)(a->n ? a->n : 1) * sizeof(vj_node));
    if (!v->kids) { fail(c, "out of memory"); return 0; }
    if (a->n) memcpy(v->kids, a->v, (size_t)a->n * sizeof(vj_node));
    if (with_keys) {
        v->keys = pool_alloc(c->pool, (size_t)(a->n ? a->n : 1) * sizeof(char *));
        if (!v->keys) { fail(c, "out of memory"); return 0; }
        if (a->n) memcpy((void *)v->keys, a->k, (size_t)a->n * sizeof(char *));
    }
    return 1;
}

static int parse_value(vj_ctx *c, vj_node *v, int depth) {
    if (depth > VJ_MAX_DEPTH) { failat(c, "nesting too deep", c->s); return 0; }
    ws(c);
    if (c->s >= c->end) { failat(c, "unexpected end", c->s); return 0; }
    char ch = *c->s;
    memset(v, 0, sizeof *v);
    if (ch == '{' || ch == '[') {
        int obj = ch == '{';
        char close = obj ? '}' : ']';
        c->s++;
        vj_vec a = {0};
        ws(c);
        int ok = 1;
        if (c->s < c->end && *c->s == close) {
            c->s++;
        } else {
            for (;;) {
                ws(c);
                const char *key = NULL;
                size_t klen = 0;
                if (obj) {
                    if (c->s >= c->end || *c->s != '"') { failat(c, "expected key", c->s); ok = 0; break; }
                    if (!parse_string(c, &key, &klen)) { ok = 0; break; }
                    if (strlen(key) != klen) { failat(c, "NUL in key", c->s); ok = 0; break; }
                    for (int i = 0; i < a.n; i++)
                        if (strcmp(a.k[i], key) == 0) { failat(c, "duplicate key", c->s); ok = 0; break; }
                    if (!ok) break;
                    ws(c);
                    if (c->s >= c->end || *c->s != ':') { failat(c, "expected ':'", c->s); ok = 0; break; }
                    c->s++;
                }
                if (!vec_push(&a, obj)) { fail(c, "out of memory"); ok = 0; break; }
                if (obj) a.k[a.n - 1] = key;
                if (!parse_value(c, &a.v[a.n - 1], depth + 1)) { ok = 0; break; }
                ws(c);
                if (c->s < c->end && *c->s == ',') { c->s++; continue; }
                if (c->s < c->end && *c->s == close) { c->s++; break; }
                failat(c, obj ? "expected ',' or '}'" : "expected ',' or ']'", c->s);
                ok = 0;
                break;
            }
        }
        if (ok) {
            v->type = obj ? VJ_OBJ : VJ_ARR;
            ok = finish_vec(c, &a, v, obj);
        }
        free(a.v);
        free((void *)a.k);
        return ok;
    }
    if (ch == '"') {
        v->type = VJ_STR;
        return parse_string(c, &v->str, &v->len);
    }
    if (ch == '-' || (ch >= '0' && ch <= '9')) return parse_number(c, v);
    if (c->end - c->s >= 4 && memcmp(c->s, "true", 4) == 0) { v->type = VJ_BOOL; v->b = 1; c->s += 4; return 1; }
    if (c->end - c->s >= 5 && memcmp(c->s, "false", 5) == 0) { v->type = VJ_BOOL; v->b = 0; c->s += 5; return 1; }
    if (c->end - c->s >= 4 && memcmp(c->s, "null", 4) == 0) { v->type = VJ_NULL; c->s += 4; return 1; }
    failat(c, "unexpected character", c->s);
    return 0;
}

vn_status vj_parse(const char *json, size_t n, vj_pool **pool, const vj_node **root, char *err, size_t errlen) {
    if (!json || !pool || !root) return VN_EINVAL;
    *pool = NULL;
    *root = NULL;
    if (err && errlen) err[0] = '\0';
    vj_pool *p = calloc(1, sizeof *p);
    if (!p) return VN_ENOMEM;
    vj_node *r = pool_alloc(p, sizeof *r);
    if (!r) { vj_free(p); return VN_ENOMEM; }
    locale_t cloc = newlocale(LC_NUMERIC_MASK, "C", (locale_t)0);
    locale_t old = cloc ? uselocale(cloc) : (locale_t)0;
    vj_ctx c = {json, json + n, json, p, err, errlen, 0};
    int ok = parse_value(&c, r, 0);
    if (ok) {
        ws(&c);
        if (c.s != c.end) { failat(&c, "trailing characters", c.s); ok = 0; }
    }
    if (cloc) {
        uselocale(old);
        freelocale(cloc);
    }
    if (!ok) {
        vj_free(p);
        return VN_EFORMAT;
    }
    *pool = p;
    *root = r;
    return VN_OK;
}

const vj_node *vj_get(const vj_node *obj, const char *key) {
    if (!obj || obj->type != VJ_OBJ) return NULL;
    for (int i = 0; i < obj->n; i++)
        if (strcmp(obj->keys[i], key) == 0) return &obj->kids[i];
    return NULL;
}
