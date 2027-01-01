/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * wls.c -- filter design for the pass: the weighted-least-squares fractional-delay filter of I10N `bary_avx2_wls`
 * (2 W taps, passband |f| <= fmax cycles per sample, solved per fractional delay in fp64) and Kaiser-windowed sinc
 * low-pass filters for the decimation after the de-chirp.
 */
#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "prep_internal.h"
#include "../core/vn_fftw_lock.h"

static double sinc_pi(double x) { return fabs(x) < 1e-12 ? 1.0 : sin(M_PI * x) / (M_PI * x); }

/* Gaussian elimination with partial pivoting, split into a factorisation of the (rhs-independent) matrix and a
 * replay on each right-hand side: the table builders solve 256-513 systems with the same Gram matrix G,
 * and the pivots, multipliers and upper triangle of the augmented elimination never depend on the rhs column. The
 * replay applies exactly the operations of the former per-rhs elimination, in the same order (row swap of b at step
 * c, b[r] -= f_rc b[c] for r > c, then back substitution), so every table entry is bit-identical (n <= MAXTAP). */
typedef struct {
    int n;
    int piv[VN_WLS_MAXTAP];
    double U[VN_WLS_MAXTAP][VN_WLS_MAXTAP];   /* upper triangle after elimination */
    double f[VN_WLS_MAXTAP][VN_WLS_MAXTAP];   /* f[c][r]: multiplier of step c for row r > c */
} wls_lu;

static int lu_factor(int n, const double *A, wls_lu *L) {
    double (*M)[VN_WLS_MAXTAP] = L->U;
    L->n = n;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) M[i][j] = A[i * n + j];
    for (int c = 0; c < n; c++) {
        int p = c;
        for (int r = c + 1; r < n; r++)
            if (fabs(M[r][c]) > fabs(M[p][c])) p = r;
        if (M[p][c] == 0.0) return -1;
        L->piv[c] = p;
        if (p != c)
            for (int k = c; k < n; k++) { double t = M[c][k]; M[c][k] = M[p][k]; M[p][k] = t; }
        for (int r = c + 1; r < n; r++) {
            double f = M[r][c] / M[c][c];
            L->f[c][r] = f;
            for (int k = c; k < n; k++) M[r][k] -= f * M[c][k];
        }
    }
    return 0;
}

static void lu_solve(const wls_lu *L, const double *b_in, double *x) {
    const int n = L->n;
    double b[VN_WLS_MAXTAP];
    for (int i = 0; i < n; i++) b[i] = b_in[i];
    for (int c = 0; c < n; c++) {
        const int p = L->piv[c];
        if (p != c) { double t = b[c]; b[c] = b[p]; b[p] = t; }
        for (int r = c + 1; r < n; r++) b[r] -= L->f[c][r] * b[c];
    }
    for (int i = n - 1; i >= 0; i--) {
        double s = b[i];
        for (int j = i + 1; j < n; j++) s -= L->U[i][j] * x[j];
        x[i] = s / L->U[i][i];
    }
}

vn_status vn__wls_table(int32_t ntap, double fmax, float *tab) {
    if (ntap < 2 || ntap > VN_WLS_MAXTAP || (ntap & 1) || !(fmax > 0 && fmax < 0.5) || !tab) return VN_EINVAL;
    const int W = ntap / 2;
    double G[VN_WLS_MAXTAP * VN_WLS_MAXTAP], rhs[VN_WLS_MAXTAP], sol[VN_WLS_MAXTAP];
    /* min over h of int_{-fmax}^{fmax} |sum_m h_m e^{-2 pi i f m} - e^{-2 pi i f u}|^2 df (+ 1e-9 ridge) */
    for (int a = 0; a < ntap; a++)
        for (int b = 0; b < ntap; b++)
            G[a * ntap + b] = 2.0 * fmax * sinc_pi(2.0 * fmax * (double)(a - b)) + (a == b ? 1e-9 : 0.0);
    wls_lu lu;
    if (lu_factor(ntap, G, &lu) != 0) return VN_EINTERNAL;
    for (int q = 0; q <= VN_WLS_QT; q++) {
        const double u = (double)q / VN_WLS_QT;
        for (int a = 0; a < ntap; a++) rhs[a] = 2.0 * fmax * sinc_pi(2.0 * fmax * ((double)(a - W + 1) - u));
        lu_solve(&lu, rhs, sol);
        float *row = tab + (size_t)q * VN_WLS_MAXTAP;
        for (int a = 0; a < VN_WLS_MAXTAP; a++) row[a] = a < ntap ? (float)sol[a] : 0.0f;
    }
    return VN_OK;
}

typedef struct {
    int32_t ntap;
    double fmax;
    vn_wls_row *rows;
    vn_wls_row512 *rows512;
} wls_fast_cache_entry;

static wls_fast_cache_entry *g_wls_fast_cache = NULL;
static int g_wls_fast_n = 0;
static int g_wls_fast_cap = 0;

static void __attribute__((destructor)) wls_fast_cache_cleanup(void) {
    for (int i = 0; i < g_wls_fast_n; i++) {
        free(g_wls_fast_cache[i].rows);
        free(g_wls_fast_cache[i].rows512);
    }
    free(g_wls_fast_cache);
    g_wls_fast_cache = NULL;
    g_wls_fast_n = 0;
    g_wls_fast_cap = 0;
}

vn_status vn__wls_fast_table(int32_t ntap, double fmax, const vn_wls_row **rows_out) {
    if (ntap < 2 || ntap > VN_WLS_MAXTAP || (ntap & 1) || !(fmax > 0 && fmax < 0.5) || !rows_out) return VN_EINVAL;
    vn_x_fftw_lock();
    for (int i = 0; i < g_wls_fast_n; i++) {
        if (g_wls_fast_cache[i].ntap == ntap && fabs(g_wls_fast_cache[i].fmax - fmax) < 1e-12) {
            *rows_out = g_wls_fast_cache[i].rows;
            vn_x_fftw_unlock();
            return VN_OK;
        }
    }
    void *mem = NULL;
    if (posix_memalign(&mem, VN_ALIGN, sizeof(vn_wls_row) * VN_WLS_FAST_QT) != 0 || !mem) {
        vn_x_fftw_unlock();
        return VN_ENOMEM;
    }
    vn_wls_row *rows = (vn_wls_row *)mem;
    const int W = ntap / 2;
    double G[VN_WLS_MAXTAP * VN_WLS_MAXTAP], rhs[VN_WLS_MAXTAP], sol_a[VN_WLS_MAXTAP], sol_b[VN_WLS_MAXTAP];
    for (int a = 0; a < ntap; a++)
        for (int b = 0; b < ntap; b++)
            G[a * ntap + b] = 2.0 * fmax * sinc_pi(2.0 * fmax * (double)(a - b)) + (a == b ? 1e-9 : 0.0);
    /* 2-point Gauss-Legendre L2-optimal linear fit per sub-interval [q/QT, (q+1)/QT]: cuts RMS interpolation
     * error by sqrt(6) = 2.45x vs endpoint linear interpolation at zero runtime cost, allowing QT=128 (24 KB L1D). */
    const double inv_sqrt3 = 0.57735026918962576451;
    const double sqrt3 = 1.73205080756887729353;
    const double gl_lo = 0.5 * (1.0 - inv_sqrt3);
    const double gl_hi = 0.5 * (1.0 + inv_sqrt3);
    wls_lu lu;
    if (lu_factor(ntap, G, &lu) != 0) {
        free(rows);
        vn_x_fftw_unlock();
        return VN_EINTERNAL;
    }
    for (int q = 0; q < VN_WLS_FAST_QT; q++) {
        const double ua = ((double)q + gl_lo) / (double)VN_WLS_FAST_QT;
        const double ub = ((double)q + gl_hi) / (double)VN_WLS_FAST_QT;
        for (int a = 0; a < ntap; a++) rhs[a] = 2.0 * fmax * sinc_pi(2.0 * fmax * ((double)(a - W + 1) - ua));
        lu_solve(&lu, rhs, sol_a);
        for (int a = 0; a < ntap; a++) rhs[a] = 2.0 * fmax * sinc_pi(2.0 * fmax * ((double)(a - W + 1) - ub));
        lu_solve(&lu, rhs, sol_b);
        double k0d[VN_WLS_MAXTAP], dkd[VN_WLS_MAXTAP];
        for (int a = 0; a < VN_WLS_MAXTAP; a++) {
            if (a < ntap) {
                double d = sqrt3 * (sol_b[a] - sol_a[a]);
                k0d[a] = 0.5 * (sol_a[a] + sol_b[a]) - 0.5 * d;
                dkd[a] = d;
            } else {
                k0d[a] = 0.0;
                dkd[a] = 0.0;
            }
        }
        /* Hybrid cache-line-paired layout (192 B/row * 128 = 24 KB contiguous L1D):
         * - c[0..1]: taps 0..3 and 4..7 pre-duplicated [t0,t0,t1,t1,t2,t2,t3,t3] (zero P5 unpacks)
         * - c[2]: for 12-tap, taps 8..11 pre-duplicated; for 16-tap, taps 8..15 in AVX2 unpacklo/unpackhi
         *   involution order {0,1,4,5,2,3,6,7} to balance load ports (10 loads) and Port 5 (2 unpacks). */
        for (int a = 0; a < 8; a++) {
            float v0 = (float)k0d[a], dv = (float)dkd[a];
            int g = a >> 2, j = (a & 3) << 1;
            rows[q].c[g].k0[j] = v0;
            rows[q].c[g].k0[j + 1] = v0;
            rows[q].c[g].dk[j] = dv;
            rows[q].c[g].dk[j + 1] = dv;
        }
        if (ntap <= 12) {
            for (int a = 8; a < 12; a++) {
                float v0 = (float)k0d[a], dv = (float)dkd[a];
                int j = (a - 8) << 1;
                rows[q].c[2].k0[j] = v0;
                rows[q].c[2].k0[j + 1] = v0;
                rows[q].c[2].dk[j] = dv;
                rows[q].c[2].dk[j + 1] = dv;
            }
        } else {
            static const int p8[8] = {0, 1, 4, 5, 2, 3, 6, 7};
            for (int i = 0; i < 8; i++) {
                int pi = p8[i];
                rows[q].c[2].k0[pi] = (float)k0d[8 + i];
                rows[q].c[2].dk[pi] = (float)dkd[8 + i];
            }
        }
    }
    if (g_wls_fast_n == g_wls_fast_cap) {
        int new_cap = g_wls_fast_cap ? g_wls_fast_cap * 2 : 16;
        wls_fast_cache_entry *nc = (wls_fast_cache_entry *)realloc(g_wls_fast_cache,
                                                                   (size_t)new_cap * sizeof *nc);
        if (!nc) {
            free(rows);
            vn_x_fftw_unlock();
            return VN_ENOMEM;
        }
        g_wls_fast_cache = nc;
        g_wls_fast_cap = new_cap;
    }
    g_wls_fast_cache[g_wls_fast_n].ntap = ntap;
    g_wls_fast_cache[g_wls_fast_n].fmax = fmax;
    g_wls_fast_cache[g_wls_fast_n].rows = rows;
    g_wls_fast_cache[g_wls_fast_n].rows512 = NULL;
    g_wls_fast_n++;
    *rows_out = rows;
    vn_x_fftw_unlock();
    return VN_OK;
}

vn_status vn__wls_fast_table_512(int32_t ntap, double fmax, const vn_wls_row512 **rows_out) {
    if (!rows_out) return VN_EINVAL;
    const vn_wls_row *base = NULL;
    vn_status st = vn__wls_fast_table(ntap, fmax, &base);
    if (st != VN_OK) return st;
    vn_x_fftw_lock();
    int idx = -1;
    for (int i = 0; i < g_wls_fast_n; i++) {
        if (g_wls_fast_cache[i].ntap == ntap && fabs(g_wls_fast_cache[i].fmax - fmax) < 1e-12) {
            idx = i;
            break;
        }
    }
    if (idx < 0) { vn_x_fftw_unlock(); return VN_EINTERNAL; }
    if (g_wls_fast_cache[idx].rows512) {
        *rows_out = g_wls_fast_cache[idx].rows512;
        vn_x_fftw_unlock();
        return VN_OK;
    }
    void *mem = NULL;
    if (posix_memalign(&mem, VN_ALIGN, sizeof(vn_wls_row512) * VN_WLS_FAST_QT) != 0 || !mem) {
        vn_x_fftw_unlock();
        return VN_ENOMEM;
    }
    vn_wls_row512 *r5 = (vn_wls_row512 *)mem;
    memset(r5, 0, sizeof(vn_wls_row512) * VN_WLS_FAST_QT);
    static const int p8[8] = {0, 1, 4, 5, 2, 3, 6, 7};
    for (int q = 0; q < VN_WLS_FAST_QT; q++) {
        const vn_wls_row *rw = &base[q];
        for (int t = 0; t < 8; t++) {
            int g = t >> 2, j = (t & 3) << 1;
            r5[q].k0[2 * t] = rw->c[g].k0[j];
            r5[q].dk[2 * t] = rw->c[g].dk[j];
        }
        if (ntap <= 12) {
            for (int t = 0; t < 4; t++) {
                r5[q].k0[2 * t + 1] = rw->c[2].k0[2 * t];
                r5[q].dk[2 * t + 1] = rw->c[2].dk[2 * t];
            }
        } else {
            for (int t = 0; t < 8; t++) {
                int pi = p8[t];
                r5[q].k0[2 * t + 1] = rw->c[2].k0[pi];
                r5[q].dk[2 * t + 1] = rw->c[2].dk[pi];
            }
        }
    }
    g_wls_fast_cache[idx].rows512 = r5;
    *rows_out = r5;
    vn_x_fftw_unlock();
    return VN_OK;
}

static double bessel_i0(double x) {
    double s = 1.0, t = 1.0;
    for (int k = 1; k < 200; k++) {
        t *= (x / (2.0 * k)) * (x / (2.0 * k));
        s += t;
        if (t < 1e-17 * s) break;
    }
    return s;
}

double vn__kaiser_beta(double A) {
    if (A > 50) return 0.1102 * (A - 8.7);
    if (A >= 21) return 0.5842 * pow(A - 21, 0.4) + 0.07886 * (A - 21);
    return 0.0;
}

int32_t vn__kaiser_halflen(double A, double transition) {
    double N = (A - 7.95) / (2.285 * 2.0 * M_PI * transition);   /* filter order, Kaiser's formula */
    int32_t h = (int32_t)ceil(0.5 * N);
    return h < 1 ? 1 : h;
}

void vn__kaiser_lowpass(int32_t h, double fc, double beta, double *taps) {
    const double i0b = bessel_i0(beta);
    double s = 0.0;
    for (int32_t m = -h; m <= h; m++) {
        double r = (double)m / (double)(h + 1);
        double w = bessel_i0(beta * sqrt(fmax(0.0, 1.0 - r * r))) / i0b;
        double v = 2.0 * fc * sinc_pi(2.0 * fc * (double)m) * w;
        taps[m + h] = v;
        s += v;
    }
    for (int32_t m = 0; m <= 2 * h; m++) taps[m] /= s;
}
