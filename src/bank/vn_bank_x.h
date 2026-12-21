/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * vn_bank_x.h -- internal bank helpers for twins and tests that are not part of the public ABI.
 *
 * Bank geometry fields in vernier.h are public since ABI 3 (vn_bank_spec geometry fields,
 * vn_bank_column, vn_bank_contains, vn_children_box, vn_survivors_sort_arena). What remains here is exported from
 * libvernier for the twin tests (ctypes) only; other packages must not include this file.
 */
#ifndef VN_BANK_X_H
#define VN_BANK_X_H

#include "vernier.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Covering and enclosure geometry for twins and tests: Q = covering ellipsoid of the bank (physical units),
 * E = outer ellipsoid of parent ball (+) child covering set used by minkowski_ellipsoid children (physical units). */
vn_status vn_bank_cover_Q(const vn_bank_tile *bank, double Q[3][3]);
vn_status vn_children_enclosure(const vn_stage_spec *child_stage, const vn_bank_tile *child_bank,
                                const vn_stage_spec *parent_stage, double E[3][3]);

#ifdef __cplusplus
}
#endif

#endif
