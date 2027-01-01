# SPDX-License-Identifier: GPL-3.0-or-later
"""Test helper: add a CW signal with spin-down (f, fd, fdd) directly to the SFT bins of an array-backed Data."""
from __future__ import annotations

import math
from typing import Sequence

import numpy as np

import vernier

CASA_RA = (23.0 + 23.0 / 60.0 + 27.9 / 3600.0) * 15.0 * math.pi / 180.0
CASA_DEC = (58.0 + 48.0 / 60.0 + 42.0 / 3600.0) * math.pi / 180.0


def add_cw(
    data: vernier.Data,
    *,
    f: float,
    h0: float,
    ref_time_gps: float,
    fd: float = 0.0,
    fdd: float = 0.0,
    detectors: Sequence[str] | None = None,
    ra: float = CASA_RA,
    dec: float = CASA_DEC,
    cosi: float = 0.6,
    psi: float = 0.3,
    phi0: float = 0.7,
) -> vernier.Data:
    """Return a copy of ``data`` with a CW signal added (phase/frequency at each SFT mid-time, sinc leakage).

    Bin kernel of a sinusoid in a LAL SFT (phase reference at the SFT start): ``T/2 A e^{i phi_mid} sinc(x) (-1)^k``.
    The earlier ``sinc(x) e^{-i pi x}`` carried an extra phase ``pi f_det T_sft`` that drifts with the Doppler shift:
    -5 % 2F at 6 d, signal lost at 60 d (analytic timing), half the power at 23 d of O4a timing (checked
    against vernier.sftinject, now within 0.5 %)."""
    from vernier import ephem

    dets = tuple(data.detectors) if detectors is None else tuple(detectors)
    tabs = {det: tab for det, tab in zip(data.detectors, data._resolve_timing((ra, dec)))}
    ap = 0.5 * h0 * (1.0 + cosi * cosi)
    ax = h0 * cosi
    c2p, s2p = math.cos(2.0 * psi), math.sin(2.0 * psi)
    c0, s0 = math.cos(phi0), math.sin(phi0)
    a1 = ap * c0 * c2p - ax * s0 * s2p
    a2 = ap * c0 * s2p + ax * s0 * c2p
    a3 = -ap * s0 * c2p - ax * c0 * s2p
    a4 = -ap * s0 * s2p + ax * c0 * c2p
    t_sft = float(data.T_sft)
    blocks = []
    for det in data.detectors:
        arr = data._arrays_by_det[det]
        bins = np.asarray(arr["bins"], dtype=np.complex64).copy()
        if det in dets:
            ts = np.asarray(arr["t_start"], dtype=np.float64)
            k0 = int(arr["k0"])
            n_bins = int(bins.shape[1])
            freqs = (k0 + np.arange(n_bins, dtype=np.float64)) / t_sft
            t_mid = ts + 0.5 * t_sft
            delay, ddelay, a_t, b_t = ephem.evaluate(tabs[det], t_mid)
            dt = (t_mid + delay) - ref_time_gps
            phi_mid = 2.0 * math.pi * (f * dt + 0.5 * fd * dt * dt + fdd * dt ** 3 / 6.0)
            f_det = (f + fd * dt + 0.5 * fdd * dt * dt) * (1.0 + ddelay)
            re_h = a1 * a_t + a2 * b_t
            im_h = -(a3 * a_t + a4 * b_t)
            amp_c = 0.5 * t_sft * (re_h + 1j * im_h) * np.exp(1j * np.mod(phi_mid, 2.0 * math.pi))
            k_ctr = np.round(f_det * t_sft).astype(np.int64) - k0
            offs = np.arange(-8, 9, dtype=np.int64)
            for i in range(ts.size):
                ks = k_ctr[i] + offs
                v = (ks >= 0) & (ks < n_bins)
                kv = ks[v]
                x = (freqs[kv] - f_det[i]) * t_sft
                bins[i, kv] += (amp_c[i] * np.sinc(x) * (1.0 - 2.0 * ((k0 + kv) % 2))).astype(np.complex64)
        blocks.append({"detector": det, "T_sft": t_sft, "k0": int(arr["k0"]),
                       "t_start": np.asarray(arr["t_start"], dtype=np.float64), "bins": bins})
    return vernier.Data.from_arrays(blocks, noise=data.noise, sqrt_sn=data.sqrt_sn, masks=data.masks,
                                    timing=data._timing, band=data.band, window_gps=data.window_gps)
