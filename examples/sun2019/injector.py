# SPDX-License-Identifier: GPL-3.0-or-later
"""Dual-harmonic spin-wandering signal injector for the Sun, Melatos & Lasky (2019) benchmark.

Implements the nonperpendicular biaxial-rotor continuous-wave signal model of
Sun, Melatos & Lasky (2019), Phys. Rev. D 99, 123010 (arXiv:1903.03866), Table I
and Eqs. (5)-(8), directly in the SFT frequency domain using Vernier's
``vernier-timing/1`` barycentring and antenna-pattern tables.
"""
from __future__ import annotations

import math
from pathlib import Path
from typing import Any

import numpy as np

from vernier import ephem

# ---------------------------------------------------------------------------
# Benchmark constants (Sun, Melatos & Lasky 2019, Table I & Sec. IV)
# ---------------------------------------------------------------------------
ALPHA = (23.0 + 23.0 / 60.0 + 26.0 / 3600.0) * 15.0 * math.pi / 180.0  # 23h 23m 26.0s
DELTA = (58.0 + 48.0 / 60.0) * math.pi / 180.0                         # +58d 48' 00"
DETS: tuple[str, ...] = ("H1", "L1")
SQRT_SN = 4.0e-24               # Amplitude spectral density [Hz^{-1/2}]
T0_GPS = 1238166018.0           # Nominal GPS start of the 50-day span
T_SFT = 1800.0                  # SFT duration [s]
T_COH = 432000.0                # Coherent step duration (5 days) [s]
N_SEG = 10                      # Number of coherent steps (50 days total)
T_OBS = N_SEG * T_COH           # Total observation span [s]
N_SFT = int(T_OBS / T_SFT) + 2  # 2402 SFTs covering [T0 - T_SFT, T0 + T_OBS + T_SFT)
SFT_T0 = T0_GPS - T_SFT
DF_STAR = 1.0 / (4.0 * T_COH)   # 5.787037e-7 Hz: f* frequency-bin spacing (P = 4)
DF_2STAR = 1.0 / (2.0 * T_COH)  # 1.157407e-6 Hz: 2f* frequency-bin spacing (P = 2)
F_STAR_0 = 100.1                # Initial spin frequency [Hz]

FULL_BAND: tuple[float, float] = (100.0, 100.5)        # 864,000 states
NARROW_BAND: tuple[float, float] = (100.075, 100.125)  # 86,400 states
THETAS_DEG: tuple[int, ...] = (0, 15, 30, 45, 60, 75, 90)
COSIS: tuple[float, ...] = (0.0, 0.25, 0.5, 0.75, 1.0)
H0_GRID = 1.0e-25

EXAMPLE_PARAMS: dict[str, Any] = {
    "h0": 8.0e-26,
    "theta_deg": 30.0,
    "cosi": 0.75,
    "psi": 0.93,
    "phi0": 1.19,
    "seed": 33,
}

SUN2019_PUBLISHED: dict[str, Any] = {
    "citation": "Sun, Melatos & Lasky (2019), Phys. Rev. D 99, 123010 (arXiv:1903.03866)",
    "thresholds_S": {"f": 7.6663, "2f": 7.8798, "dual": 7.2301},
    "example_rmse_df": 0.28,
    "gain_range": [0.10, 0.70],
    "cell_45_0": {"2f": 0.19, "dual": 0.91, "gain": 0.72},
}

DATA_DIR = Path(__file__).resolve().parent / "data"
DEFAULT_TIMING_PATH = DATA_DIR / "timing_casA.npz"


def load_timing_tables(
    timing: str | Path | None = None,
    *,
    dt: float = 600.0,
) -> dict[str, ephem.TimingTable]:
    """Load barycentring and antenna-pattern tables for H1 and L1.

    Parameters
    ----------
    timing : path, ``"lal"``, or None
        ``None`` (default) loads the bundled ``data/timing_casA.npz`` table
        (``vernier-timing/1`` format, DE405 ephemeris at 600 s cadence, no
        LALSuite installation required). Pass ``"lal"`` to recompute fresh
        tables with ``lalpulsar`` (requires ``pip install -e ".[lal]"``), or
        pass a path to a custom ``vernier-timing/1`` ``.npz`` file.
    dt : float
        Cadence in seconds when ``timing="lal"``.
    """
    if timing is None:
        path = DEFAULT_TIMING_PATH
        return {t.detector: t for t in ephem.load(str(path))}
    if str(timing) == "lal":
        t0 = SFT_T0 - 3600.0
        t1 = SFT_T0 + N_SFT * T_SFT + 3600.0
        return {
            det: ephem.lal_timing_table(det, ALPHA, DELTA, t0, t1, dt=dt)
            for det in DETS
        }
    return {t.detector: t for t in ephem.load(str(timing))}


def ssb_partition(tables: dict[str, ephem.TimingTable]) -> tuple[float, float, float]:
    """Return ``(tau_lo, tau_hi, tau_part0)`` for the centred 10 x 5 d SSB partition.

    Matches Vernier's internal segment partition so that the piecewise-constant
    injected spin-wandering steps align with the search's coherent segments.
    """
    lo, hi = math.inf, -math.inf
    t0 = SFT_T0
    t1 = SFT_T0 + N_SFT * T_SFT
    for det in DETS:
        tab = tables[det]
        d0 = float(ephem.evaluate(tab, np.array([t0]))[0][0])
        d1 = float(ephem.evaluate(tab, np.array([t1]))[0][0])
        lo = min(lo, t0 + d0)
        hi = max(hi, t1 + d1)
    tpart0 = lo + 0.5 * ((hi - lo) - N_SEG * T_COH)
    return lo, hi, tpart0


def rotor_amplitudes(h0: float, theta_rad: float, cosi: float) -> dict[str, float]:
    """Polarisation amplitudes of a wobbling biaxial rotor (Eqs. 5-8 of Sun et al. 2019).

    Returns ``h2p, h2c`` (at ``2 f*``) and ``h1p, h1c`` (at ``f*``) in strain units.
    """
    si = math.sqrt(max(0.0, 1.0 - cosi * cosi))
    s2i = 2.0 * si * cosi
    st = math.sin(theta_rad)
    s2t = math.sin(2.0 * theta_rad)
    return {
        "h2p": 0.5 * h0 * (1.0 + cosi * cosi) * st * st,
        "h2c": h0 * cosi * st * st,
        "h1p": 0.125 * h0 * s2i * s2t,
        "h1c": 0.25 * h0 * si * s2t,
    }


def harmonic_complex_amplitudes(
    h0: float,
    theta_rad: float,
    cosi: float,
    sqrt_sn: float = SQRT_SN,
) -> dict[int, tuple[complex, complex]]:
    """Complex polarisation amplitudes ``(c_plus, c_cross)`` in units of ``sqrt(S_n)``."""
    amps = rotor_amplitudes(h0, theta_rad, cosi)
    scale = 1.0 / sqrt_sn
    return {
        1: (-1j * amps["h1p"] * scale, complex(amps["h1c"] * scale)),
        2: (complex(amps["h2p"] * scale), -1j * amps["h2c"] * scale),
    }


def wander_path(
    rng: np.random.Generator,
    f0: float = F_STAR_0,
    n_seg: int = N_SEG,
    step: float = DF_STAR,
) -> np.ndarray:
    """Unbiased spin-wandering random walk: uniform jump in ``[-step, +step]`` per boundary."""
    f = np.empty(n_seg, dtype=np.float64)
    f[0] = f0
    for k in range(1, n_seg):
        f[k] = f[k - 1] + rng.uniform(-step, step)
    return f


def band_limits(f_lo: float, f_hi: float, halo: float = 0.05) -> tuple[int, int]:
    """Return ``(k_lo, n_bins)`` covering ``[f_lo - halo, f_hi + halo]``."""
    k_lo = int(math.floor((f_lo - halo) * T_SFT))
    k_hi = int(math.ceil((f_hi + halo) * T_SFT))
    return k_lo, k_hi - k_lo


def _phase_cycles(
    tau_rel: np.ndarray,
    fpath: np.ndarray,
    tpart0_rel: float,
    phi0: float,
    harmonic: int,
) -> tuple[np.ndarray, np.ndarray]:
    """Return ``(harmonic * Phi(tau) / (2 pi) mod 1, harmonic * f*(tau))`` in float64."""
    seg = np.clip(np.floor((tau_rel - tpart0_rel) / T_COH).astype(np.int64), 0, N_SEG - 1)
    fp = np.asarray(fpath, dtype=np.float64)
    cum_cycles = np.concatenate([[0.0], np.cumsum(fp[:-1] * T_COH)])
    cum_mod = np.mod(harmonic * cum_cycles, 1.0)
    dt = tau_rel - (tpart0_rel + seg * T_COH)
    lf = harmonic * fp[seg]
    fi = np.floor(lf)
    ff = lf - fi
    cyc = np.mod(fi * dt, 1.0) + np.mod(ff * dt, 1.0) + cum_mod[seg] + harmonic * phi0 / (2.0 * math.pi)
    return np.mod(cyc, 1.0), lf


class DualHarmonicInjector:
    """SFT-level synthetic data generator for a wandering dual-harmonic biaxial rotor.

    Evaluates the baseband waveform on ``ns`` midpoints per SFT (default 512,
    midpoint quadrature error < 2e-4 inside +-4 frequency bins of the carrier)
    and adds stationary Gaussian noise normalised to ``E[|X_k|^2] = T_SFT / 2``
    (data in units of ``sqrt(S_n)``).
    """

    def __init__(
        self,
        tables: dict[str, ephem.TimingTable] | None = None,
        *,
        ns: int = 512,
    ) -> None:
        self.tables = load_timing_tables() if tables is None else tables
        self.ns = int(ns)
        self.dts = T_SFT / self.ns
        self.t_start = SFT_T0 + T_SFT * np.arange(N_SFT, dtype=np.float64)
        self.tau_lo, self.tau_hi, self.tpart0 = ssb_partition(self.tables)
        self.tpart0_rel = self.tpart0 - T0_GPS

        rel = (
            np.arange(N_SFT, dtype=np.float64)[:, None] * T_SFT
            - T_SFT
            + (np.arange(self.ns, dtype=np.float64)[None, :] + 0.5) * self.dts
        )
        self._det_geom: dict[str, dict[str, np.ndarray]] = {}
        for det in DETS:
            delay, ddelay, a, b = ephem.evaluate(self.tables[det], T0_GPS + rel)
            self._det_geom[det] = {
                "tau_rel": rel + delay,
                "ddelay": ddelay,
                "a": a,
                "b": b,
            }

    def _add_signal_bins(
        self,
        det: str,
        k_lo: int,
        n_bins: int,
        fpath: np.ndarray,
        phi0: float,
        psi: float,
        harmonic: int,
        cplus: complex,
        ccross: complex,
        out: np.ndarray,
    ) -> None:
        g = self._det_geom[det]
        ns = self.ns
        c2, s2 = math.cos(2.0 * psi), math.sin(2.0 * psi)
        f_plus = g["a"] * c2 + g["b"] * s2
        f_cross = g["b"] * c2 - g["a"] * s2
        amp = f_plus * cplus + f_cross * ccross

        cyc, lf = _phase_cycles(g["tau_rel"], fpath, self.tpart0_rel, phi0, harmonic)
        f_inst = lf[:, ns // 2] * (1.0 + g["ddelay"][:, ns // 2])
        kc = np.rint(f_inst * T_SFT).astype(np.int64)
        base = np.mod(np.outer(kc, (np.arange(ns, dtype=np.float64) + 0.5) / ns), 1.0)
        z = 0.5 * amp * np.exp(2j * math.pi * (cyc - base))
        spec = np.fft.fft(z, axis=1) * self.dts
        offsets = np.fft.fftfreq(ns, 1.0 / ns).astype(np.int64)
        spec *= np.exp(-1j * math.pi * offsets / ns)[None, :]

        cols = kc[:, None] + offsets[None, :] - k_lo
        valid = (cols >= 0) & (cols < n_bins)
        rows = np.broadcast_to(np.arange(N_SFT)[:, None], cols.shape)
        np.add.at(out, (rows[valid], cols[valid]), spec[valid].astype(out.dtype))

    def make_band(
        self,
        rng: np.random.Generator,
        f_lo: float,
        f_hi: float,
        *,
        signal: dict[str, Any] | None = None,
        harmonic: int = 1,
        noise: bool = True,
        halo: float = 0.05,
    ) -> tuple[dict[str, np.ndarray], int]:
        """Generate SFT arrays ``{det: complex64[N_SFT, n_bins]}`` and ``k_lo``."""
        k_lo, n_bins = band_limits(f_lo, f_hi, halo=halo)
        scale_noise = np.float32(math.sqrt(T_SFT / 4.0))
        out: dict[str, np.ndarray] = {}
        for det in DETS:
            if noise:
                v = rng.standard_normal((N_SFT, n_bins, 2), dtype=np.float32) * scale_noise
                arr = (v[..., 0] + 1j * v[..., 1]).astype(np.complex64)
            else:
                arr = np.zeros((N_SFT, n_bins), dtype=np.complex64)
            if signal is not None:
                cplus, ccross = harmonic_complex_amplitudes(
                    signal["h0"], signal["theta_rad"], signal["cosi"]
                )[harmonic]
                if cplus != 0 or ccross != 0:
                    acc = np.zeros((N_SFT, n_bins), dtype=np.complex128)
                    self._add_signal_bins(
                        det,
                        k_lo,
                        n_bins,
                        signal["fpath"],
                        signal["phi0"],
                        signal["psi"],
                        harmonic,
                        cplus,
                        ccross,
                        acc,
                    )
                    arr += acc.astype(np.complex64)
            out[det] = arr
        return out, k_lo

    def make_dual_bands(
        self,
        rng: np.random.Generator,
        band: tuple[float, float],
        *,
        signal: dict[str, Any] | None = None,
        noise: bool = True,
        halo: float = 0.05,
    ) -> tuple[dict[str, np.ndarray], int, dict[str, np.ndarray], int]:
        """Generate matched fundamental ``[f_lo, f_hi]`` and harmonic ``[2 f_lo, 2 f_hi]`` bands."""
        b1, k1 = self.make_band(
            rng, band[0], band[1], signal=signal, harmonic=1, noise=noise, halo=halo
        )
        b2, k2 = self.make_band(
            rng, 2.0 * band[0], 2.0 * band[1], signal=signal, harmonic=2, noise=noise, halo=halo
        )
        return b1, k1, b2, k2
