/* SPDX-License-Identifier: GPL-3.0-or-later */
/* The one FFTW planner lock (decision I6), see vn_fftw_lock.h. */
#include <pthread.h>

#include "vn_fftw_lock.h"

static pthread_mutex_t g_fftw_planner = PTHREAD_MUTEX_INITIALIZER;

void vn_x_fftw_lock(void) { pthread_mutex_lock(&g_fftw_planner); }
void vn_x_fftw_unlock(void) { pthread_mutex_unlock(&g_fftw_planner); }
