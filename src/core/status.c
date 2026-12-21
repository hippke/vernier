/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Status strings and build information. */
#include "vernier.h"

#ifdef VN_HAVE_FFTW
#include <fftw3.h>
#endif

#ifndef VN_CFLAGS
#define VN_CFLAGS "unknown"
#endif

static const char *const vn_status_names[VN_NSTATUS] = {
    "VN_OK: success",
    "VN_ENOTIMPL: not implemented yet",
    "VN_EINVAL: invalid argument",
    "VN_ENOMEM: out of memory or arena limit reached",
    "VN_EIO: input/output error",
    "VN_EFORMAT: malformed input",
    "VN_ESCHEMA: plan violates vernier-plan/1",
    "VN_EHASH: plan or data-layout hash differs from the certificate",
    "VN_ECONFORM: run conformance violated (bank or child bound exceeded)",
    "VN_ECAP: cap exceeded with overflow policy 'error'",
    "VN_ERANGE: precision rule cannot be met",
    "VN_EBACKEND: requested backend unavailable",
    "VN_ESTATE: call out of order",
    "VN_EINTERNAL: internal error",
};

const char *vn_strerror(vn_status s) {
    if ((int)s < 0 || s >= VN_NSTATUS) return "VN_?: unknown status";
    return vn_status_names[s];
}

vn_build_info vn_build(void) {
    vn_build_info b;
    b.abi = VN_ABI_VERSION;
    b.version = VN_VERSION_STRING;
#if defined(VN_SCALAR)
    b.avx2 = 0;
#elif defined(__AVX2__) && defined(__FMA__)
    b.avx2 = 1;
#else
    b.avx2 = 0;
#endif
#ifdef _OPENMP
    b.openmp = 1;
#else
    b.openmp = 0;
#endif
#ifdef VN_HAVE_FFTW
    b.fftw = 1;
    b.fftw_version = fftwf_version;
#else
    b.fftw = 0;
    b.fftw_version = "";
#endif
#ifdef VN_CG
    b.callgrind = 1;
#else
    b.callgrind = 0;
#endif
    b.cflags = VN_CFLAGS;
    return b;
}

/* ABI 2 (B1): thread-local last-error message, backed by the executor/plan error buffer (vn_x_last_error). */
const char *vn_x_last_error(void);
const char *vn_last_error(void) { return vn_x_last_error(); }
