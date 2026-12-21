/* SPDX-License-Identifier: GPL-3.0-or-later */
/* vernier.h must compile alone (C11, C17, C++17) with all warnings as errors. */
#include "vernier.h"
#include "vernier.h" /* include guard */
int vn_headercheck(void);
int vn_headercheck(void) { return VN_ABI_VERSION; }
