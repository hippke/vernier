# SPDX-License-Identifier: GPL-3.0-or-later
"""Astrophysics conversion formulas for examples/upper_limits.ipynb."""
from __future__ import annotations

import math
import numpy as np

# CODATA / IAU constants (SI)
G_SI = 6.67430e-11          # m^3 kg^-1 s^-2
C_SI = 299792458.0          # m s^-1
KPC_M = 3.085677581491367e19  # m per kpc
YR_S = 365.25 * 86400.0     # Julian year in s
M_SUN_KG = 1.98847e30       # kg

# Canonical neutron-star parameters (Wette et al. 2008; Owen 2010)
DEFAULT_IZZ = 1.0e38        # kg m^2
DEFAULT_M_NS = 1.4 * M_SUN_KG
DEFAULT_R_NS = 11.7e3       # m (canonical 11.7 km radius in Owen 2010)
DEFAULT_JTILDE = 0.01635    # dimensionless r-mode current-quadrupole moment


def strain_from_depth(sqrt_sn: np.ndarray | float, depth: np.ndarray | float) -> np.ndarray | float:
    """Convert noise ASD ``sqrt(S_n)`` and sensitivity depth ``D`` to strain ``h_0 = sqrt(S_n) / D``."""
    return np.asarray(sqrt_sn, dtype=np.float64) / np.asarray(depth, dtype=np.float64)


def ellipticity_from_h0(
    h0: np.ndarray | float,
    freq_hz: np.ndarray | float,
    distance_kpc: float,
    *,
    I_zz: float = DEFAULT_IZZ,
) -> np.ndarray | float:
    """Equatorial ellipticity ``epsilon`` for a triaxial neutron star (Wette et al. 2008, Eq. 5).

    ``epsilon = (c^4 / (4 pi^2 G)) * (h0 * d) / (I_zz * f^2)``.
    """
    pref = (C_SI ** 4) / (4.0 * math.pi ** 2 * G_SI)
    d_m = float(distance_kpc) * KPC_M
    return pref * np.asarray(h0, dtype=np.float64) * d_m / (float(I_zz) * np.asarray(freq_hz, dtype=np.float64) ** 2)


def rmode_alpha_from_h0(
    h0: np.ndarray | float,
    freq_hz: np.ndarray | float,
    distance_kpc: float,
    *,
    M_ns: float = DEFAULT_M_NS,
    R_ns: float = DEFAULT_R_NS,
    J_tilde: float = DEFAULT_JTILDE,
) -> np.ndarray | float:
    """Dimensionless r-mode amplitude ``alpha`` (Owen 2010, PRD 82, 104002, Eq. 24).

    ``alpha = sqrt(5 / (8 pi)) * (c^5 / G) * (h0 * d) / ((2 pi f)^3 * M * R^3 * J_tilde)``.
    """
    pref = math.sqrt(5.0 / (8.0 * math.pi)) * (C_SI ** 5) / G_SI
    d_m = float(distance_kpc) * KPC_M
    omega_gw = 2.0 * math.pi * np.asarray(freq_hz, dtype=np.float64)
    return pref * np.asarray(h0, dtype=np.float64) * d_m / ((omega_gw ** 3) * float(M_ns) * (float(R_ns) ** 3) * float(J_tilde))


def age_limit_h0_quadrupole(
    distance_kpc: float,
    age_yr: float,
    *,
    I_zz: float = DEFAULT_IZZ,
) -> float:
    """Indirect age-based strain limit for quadrupolar GW spin-down (n = 5; Wette et al. 2008, Eq. 11).

    ``h0_age = (1 / d) * sqrt(5 G I_zz / (8 c^3 tau))``.
    """
    d_m = float(distance_kpc) * KPC_M
    tau_s = float(age_yr) * YR_S
    return math.sqrt(5.0 * G_SI * float(I_zz) / (8.0 * (C_SI ** 3) * tau_s)) / d_m


def age_limit_h0_rmode(
    distance_kpc: float,
    age_yr: float,
    *,
    I_zz: float = DEFAULT_IZZ,
) -> float:
    """Indirect age-based strain limit for r-mode GW spin-down (n = 7; Owen 2010, Eq. 25).

    ``h0_age_r = (1 / d) * sqrt(15 G I_zz / (16 c^3 tau)) = sqrt(3/2) * h0_age``.
    """
    d_m = float(distance_kpc) * KPC_M
    tau_s = float(age_yr) * YR_S
    return math.sqrt(15.0 * G_SI * float(I_zz) / (16.0 * (C_SI ** 3) * tau_s)) / d_m


def representative_o4_asd(freq_hz: np.ndarray | float) -> np.ndarray:
    """Smooth analytic approximation to a LIGO O4a single-detector ASD sqrt(S_n) [Hz^-1/2].

    Used for illustrating broad-band astrophysical reach (50-1000 Hz) alongside the
    narrow-band synthetic sub-band measurements.
    """
    f = np.asarray(freq_hz, dtype=np.float64)
    # Seismic/thermal low-f wall + mid-band bucket (~5e-24 at 120-200 Hz) + high-f shot noise
    return 4.8e-24 * np.sqrt((65.0 / f) ** 4.0 + 1.0 + (f / 320.0) ** 2.0)
