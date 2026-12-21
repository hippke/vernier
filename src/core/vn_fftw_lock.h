/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * vn_fftw_lock.h -- the one FFTW planner lock of the library (decision I6): FFTW's planner (plan creation and
 * destruction, wisdom import / export) is not thread-safe, so prep (src/prep) and the spectra plan cache
 * (src/spectra) serialise it with this process-wide mutex. Executing a plan needs no lock. Internal (src/core).
 */
#ifndef VN_FFTW_LOCK_H
#define VN_FFTW_LOCK_H

void vn_x_fftw_lock(void);
void vn_x_fftw_unlock(void);

#endif
