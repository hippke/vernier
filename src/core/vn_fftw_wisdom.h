/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * vn_fftw_wisdom.h -- process-wide FFTW wisdom. Internal (src/core).
 *
 * One wisdom file per machine fingerprint holds FFTW_PATIENT plans for the transforms Vernier uses. FFTW applies
 * imported wisdom to EVERY later plan request of a problem it covers, whatever the requested rigor (an
 * FFTW_ESTIMATE request returns the PATIENT plan), so loading the file once, before the first plan, is all it
 * takes; plans of problems the file does not cover are planned as before.
 *
 * Which file (first match; resolved once per process, at the first FFT plan request):
 *   VERNIER_FFTW_WISDOM=path      that file (also with an explicit VERNIER_FFTW_MODE, as before);
 *                                 "none" or "0": no wisdom at all
 *   VERNIER_FFTW_MODE unset, "", "auto", "adaptive" or "wisdom" ("wisdom" = strict, see vn_x_fftw_wisdom_strict):
 *                                 the default per-machine file
 *                                 ${VERNIER_FFTW_WISDOM_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/vernier/fftw}/<fingerprint>.wisdom
 *   any other VERNIER_FFTW_MODE (estimate, measure, patient, eager): no default file (today's behaviour; the
 *                                 bit-identity tests keep VERNIER_FFTW_MODE=estimate)
 * <fingerprint> = CPU "model name" of /proc/cpuinfo and fftwf_version, each reduced to [A-Za-z0-9.] runs joined
 * by '-', the two joined by "__" (scripts/fftwisdom.py computes the same name).
 * A file that is missing or does not import (other FFTW build or version) leaves the process without wisdom:
 * the plan caches then run today's policy (adaptive ESTIMATE -> MEASURE).
 *
 * VERNIER_FFTW_RECORD=path appends one line per planned problem, "n sign inplace uflags hit", for the wisdom
 * generator (scripts/fftwisdom.py); hit = 1 when the loaded wisdom covers the problem.
 */
#ifndef VN_FFTW_WISDOM_H
#define VN_FFTW_WISDOM_H

/* Resolve and import the wisdom file once; the caller holds vn_x_fftw_lock. Returns 1 if wisdom is loaded. */
int vn_x_fftw_wisdom_init_locked(void);
/* Same, taking the lock itself. */
int vn_x_fftw_wisdom_init(void);
/* 1 if a wisdom file was imported (after init). */
int vn_x_fftw_wisdom_loaded(void);
/* 1 if the wisdom policy is active: wisdom loaded and no explicit VERNIER_FFTW_MODE other than auto/adaptive/wisdom.
 * The plan caches then plan every size first with FFTW_ESTIMATE. A problem the file covers gets its wisdom plan and
 * is never replanned (same wisdom file -> same plan). In the spectra plan cache a size the
 * file does not cover keeps main's adaptive policy (ESTIMATE, then a MEASURE replan after the break-even execution
 * count, n <= 131072): as fast as main, but timing-dependent like main. The prep and xfft plans are ESTIMATE on main
 * and stay so (deterministic). */
int vn_x_fftw_wisdom_policy(void);
/* 1 if VERNIER_FFTW_MODE=wisdom (strict policy, wisdom loaded): uncovered spectra sizes stay at their deterministic
 * ESTIMATE plan (no MEASURE upgrade), so every plan of the run is a function of the wisdom file alone. */
int vn_x_fftw_wisdom_strict(void);
/* 1 if the loaded wisdom covers the 1-D complex problem (n, sign, in-place or not, uflags = FFTW_PRESERVE_INPUT /
 * FFTW_DESTROY_INPUT / FFTW_UNALIGNED bits of the request); records the problem when VERNIER_FFTW_RECORD is set.
 * The caller holds vn_x_fftw_lock. */
int vn_x_fftw_wisdom_has_locked(int n, int sign, int inplace, unsigned uflags);
/* Counters of this process: problems planned that the wisdom covered / did not cover. */
void vn_x_fftw_wisdom_stats(long *hits, long *misses);
/* The resolved wisdom path ("" if none); valid after init. */
const char *vn_x_fftw_wisdom_path(void);

#endif
