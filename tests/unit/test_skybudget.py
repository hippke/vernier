# SPDX-License-Identifier: GPL-3.0-or-later
"""Sky-position error budget (vernier.skybudget)."""
import math

from vernier import skybudget as sb

DAY = 86400.0


def test_zero_offset_and_short_segments():
    assert abs(sb.retained_power(0.0, 1500.0, 365 * DAY) - 1.0) < 1e-12
    # 1-day semicoherent segments absorb a 1 arcsec error almost fully (Doppler drift << 1/T_seg)
    assert sb.worst_retained(1.0, 1500.0, DAY, 30, n_psi=4, n_tc=2) > 0.99


def test_full_year_coherent_needs_mas_positions():
    # Roemer amplitude ~22.8 rad/arcsec at 1500 Hz (the (f, fd, fdd) cubic absorbs part of it): 0.3 arcsec is fatal
    # for a full-year coherent stage, 10 mas is not
    assert sb.worst_retained(0.3, 1500.0, 365 * DAY, n_psi=6, n_tc=3) < 0.3
    assert sb.worst_retained(0.01, 1500.0, 365 * DAY, n_psi=6, n_tc=3) > 0.99
    r = sb.cell_radius(1500.0, 365 * DAY, target=0.9, n_psi=6, n_tc=3)
    assert 0.03 < r < 0.15
    # radius scales ~ 1/f
    r2 = sb.cell_radius(150.0, 365 * DAY, target=0.9, n_psi=6, n_tc=3)
    assert 7.0 < r2 / r < 13.0


def test_position_propagation():
    gps_o4a_mid = 1.379e9
    ra, dec, sig = sb.position_at(sb.CAS_A_CCO, gps_o4a_mid)
    d_dec = (dec - sb.CAS_A_CCO["dec"]) / (math.pi / 180 / 3600)
    d_ra = (ra - sb.CAS_A_CCO["ra"]) * math.cos(sb.CAS_A_CCO["dec"]) / (math.pi / 180 / 3600)
    yr = sb.gps_to_year(gps_o4a_mid) - 2000.0
    assert 23.0 < yr < 24.0
    assert abs(d_dec - (-25.6e-3 * yr)) < 1e-6 and abs(d_ra - 10.4e-3 * yr) < 1e-6
    assert abs(math.hypot(d_ra, d_dec) - 0.65) < 0.05
    assert sig > 0.5
