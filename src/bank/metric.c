/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Stage metrics in (f, fd, fdd) at refTime and small triangular linear algebra.
 * G_semi(L, G): N4 scbcc.py G_semi (exact semicoherent metric of G equal contiguous groups of length L / G centred on
 * the reference epoch; R5/N4), ported with the same operation order as python/vernier/twins_bank.py. */
#include <math.h>
#include <string.h>
#include <time.h>

#include "bank_internal.h"

double vn__now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

void vn__gsemi(double L, int32_t N, double G[3][3]) {
    double Tg = L / (double)N;
    double g2 = (double)N * (double)N;
    double Tg2 = Tg * Tg, Tg4 = Tg2 * Tg2, Tg6 = Tg4 * Tg2;
    double m2 = Tg2 * (g2 - 1.0) / 12.0;
    double m4 = Tg4 * (g2 - 1.0) * (3.0 * g2 - 7.0) / 240.0;
    double v1 = Tg2 / 12.0, v2 = Tg4 / 720.0, v3 = Tg6 / (36.0 * 448.0), c13 = Tg4 / 480.0;
    double s = (2.0 * VN_PI) * (2.0 * VN_PI);
    memset(G, 0, 9 * sizeof(double));
    G[0][0] = v1 * s;
    G[0][2] = G[2][0] = (0.5 * v1 * m2 + c13) * s;
    G[1][1] = (v1 * m2 + v2) * s;
    G[2][2] = (0.25 * v1 * m4 + v2 * m2 + v3 + c13 * m2) * s;
}

vn_status vn__stage_metric(const vn_stage_spec *st, vn_metric_kind m, double t_centre, double G[3][3]) {
    double G0[3][3];
    if (m == VN_METRIC_SEMI) {
        if (!(st->L > 0) || st->N < 1) return VN_EINVAL;
        vn__gsemi(st->L, st->N, G0);
    } else if (m == VN_METRIC_COH) {
        if (!(st->T > 0)) return VN_EINVAL;
        vn__gsemi(st->T, 1, G0);
    } else {
        return VN_EINVAL;
    }
    if (t_centre == 0.0) {
        memcpy(G, G0, sizeof G0);
        return VN_OK;
    }
    /* theta(t_c) = A theta(ref): metric at ref = A^T G0 A */
    double t = t_centre;
    double A[3][3] = {{1.0, t, 0.5 * t * t}, {0.0, 1.0, t}, {0.0, 0.0, 1.0}};
    double GA[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) GA[i][j] = G0[i][0] * A[0][j] + G0[i][1] * A[1][j] + G0[i][2] * A[2][j];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) G[i][j] = A[0][i] * GA[0][j] + A[1][i] * GA[1][j] + A[2][i] * GA[2][j];
    return VN_OK;
}

vn_status vn__chol_upper(const double G[3][3], int n, double U[3][3]) {
    memset(U, 0, 9 * sizeof(double));
    if (!(G[0][0] > 0)) return VN_EINVAL;
    U[0][0] = sqrt(G[0][0]);
    U[0][1] = G[0][1] / U[0][0];
    double d1 = G[1][1] - U[0][1] * U[0][1];
    if (!(d1 > 0)) return VN_EINVAL;
    U[1][1] = sqrt(d1);
    if (n == 2) return VN_OK;
    U[0][2] = G[0][2] / U[0][0];
    U[1][2] = (G[1][2] - U[0][1] * U[0][2]) / U[1][1];
    double d2 = G[2][2] - U[0][2] * U[0][2] - U[1][2] * U[1][2];
    if (!(d2 > 0)) return VN_EINVAL;
    U[2][2] = sqrt(d2);
    return VN_OK;
}

void vn__inv_upper(const double U[3][3], int n, double Ui[3][3]) {
    memset(Ui, 0, 9 * sizeof(double));
    Ui[0][0] = 1.0 / U[0][0];
    Ui[1][1] = 1.0 / U[1][1];
    Ui[0][1] = -(U[0][1] * Ui[1][1]) / U[0][0];
    if (n == 2) return;
    Ui[2][2] = 1.0 / U[2][2];
    Ui[1][2] = -(U[1][2] * Ui[2][2]) / U[1][1];
    Ui[0][2] = -(U[0][1] * Ui[1][2] + U[0][2] * Ui[2][2]) / U[0][0];
}
