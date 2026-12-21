# SPDX-License-Identifier: GPL-3.0-or-later
"""High-level SFT dataset container, line masks, and loaders."""
from __future__ import annotations

from dataclasses import dataclass
import glob as _glob
import hashlib
import json
import math
import os
from pathlib import Path
from typing import Any, Iterable, Mapping, Sequence

import numpy as np

from . import ephem as _ephem
from . import _sft

DEFAULT_START_GPS = 1368975618.0


@dataclass(frozen=True)
class LineMask:
    """Detector-frame frequency line veto (static or time-limited).

    Parameters
    ----------
    detector : str
        Two-character detector code (e.g., ``"H1"``, ``"L1"``).
    f_lo : float
        Lower edge of the masked frequency interval in Hz.
    f_hi : float
        Upper edge of the masked frequency interval in Hz (``f_hi >= f_lo``).
    t_lo : float, default 0.0
        Optional GPS start time of a time-limited mask. ``t_lo = t_hi = 0``
        applies the mask across the entire observation span.
    t_hi : float, default 0.0
        Optional GPS end time of a time-limited mask.
    """

    detector: str
    f_lo: float
    f_hi: float
    t_lo: float = 0.0
    t_hi: float = 0.0

    def __post_init__(self) -> None:
        if not isinstance(self.detector, str) or len(self.detector) != 2:
            raise ValueError(f"detector must be a 2-character code (e.g. 'H1'), got {self.detector!r}")
        if not (math.isfinite(self.f_lo) and math.isfinite(self.f_hi) and self.f_hi >= self.f_lo >= 0.0):
            raise ValueError(f"line mask frequency bounds must satisfy 0 <= f_lo <= f_hi, got ({self.f_lo}, {self.f_hi})")
        if not (math.isfinite(self.t_lo) and math.isfinite(self.t_hi)):
            raise ValueError("line mask time bounds must be finite")
        if (self.t_lo != 0.0 or self.t_hi != 0.0) and not (self.t_hi > self.t_lo):
            raise ValueError(f"time-limited mask must satisfy t_hi > t_lo, got ({self.t_lo}, {self.t_hi})")

    def to_dict(self) -> dict[str, Any]:
        """Serialize to the ``vernier-data/1`` mask dictionary format."""
        return {
            "det": self.detector,
            "f_lo": float(self.f_lo),
            "f_hi": float(self.f_hi),
            "t_lo": float(self.t_lo),
            "t_hi": float(self.t_hi),
        }


def _coerce_mask(mask: LineMask | Mapping[str, Any] | Sequence[Any]) -> LineMask:
    if isinstance(mask, LineMask):
        return mask
    if isinstance(mask, Mapping):
        det = str(mask.get("detector", mask.get("det", "")))
        return LineMask(
            detector=det,
            f_lo=float(mask["f_lo"]),
            f_hi=float(mask["f_hi"]),
            t_lo=float(mask.get("t_lo", 0.0)),
            t_hi=float(mask.get("t_hi", 0.0)),
        )
    if isinstance(mask, (tuple, list)) and len(mask) in (3, 5):
        if len(mask) == 3:
            return LineMask(str(mask[0]), float(mask[1]), float(mask[2]))
        return LineMask(str(mask[0]), float(mask[1]), float(mask[2]), float(mask[3]), float(mask[4]))
    raise TypeError(f"unsupported line mask specification: {mask!r}")


def _expand_paths(specs: Sequence[str | os.PathLike[str] | Sequence[str | os.PathLike[str]]]) -> list[Path]:
    out: list[Path] = []
    seen: set[str] = set()

    def _add(p: Path) -> None:
        key = str(p.resolve())
        if key not in seen:
            seen.add(key)
            out.append(p)

    for item in specs:
        if isinstance(item, (list, tuple)):
            for sub in _expand_paths(item):
                _add(sub)
            continue
        s = os.fspath(item)
        if any(ch in s for ch in ("*", "?", "[")):
            matches = sorted(_glob.glob(s, recursive=True))
            if not matches:
                raise FileNotFoundError(f"no SFT files matched pattern {s!r}")
            for m in matches:
                mp = Path(m)
                if mp.is_file():
                    _add(mp)
        else:
            p = Path(s)
            if p.is_dir():
                matches = sorted(p.glob("*.sft"))
                if not matches:
                    raise FileNotFoundError(f"no .sft files found in directory {p}")
                for mp in matches:
                    _add(mp)
            elif p.is_file():
                _add(p)
            else:
                raise FileNotFoundError(f"SFT path not found: {p}")
    if not out:
        raise FileNotFoundError("no SFT files found")
    return out


def _coerce_sqrt_sn(
    sqrt_sn: float | Mapping[str, float] | Sequence[float] | None,
    detectors: tuple[str, ...],
) -> tuple[float, ...] | None:
    if sqrt_sn is None:
        return None
    if isinstance(sqrt_sn, Mapping):
        vals = []
        for d in detectors:
            if d not in sqrt_sn:
                raise ValueError(f"sqrt_sn mapping is missing detector {d!r}")
            v = float(sqrt_sn[d])
            if not (math.isfinite(v) and v > 0.0):
                raise ValueError(f"sqrt_sn[{d!r}] must be positive and finite, got {v!r}")
            vals.append(v)
        return tuple(vals)
    if isinstance(sqrt_sn, (int, float)) and not isinstance(sqrt_sn, bool):
        v = float(sqrt_sn)
        if not (math.isfinite(v) and v > 0.0):
            raise ValueError(f"sqrt_sn must be positive and finite, got {v!r}")
        return tuple(v for _ in detectors)
    if isinstance(sqrt_sn, (list, tuple, np.ndarray)):
        vals = [float(x) for x in sqrt_sn]
        if len(vals) != len(detectors):
            raise ValueError(f"sqrt_sn length ({len(vals)}) must match number of detectors ({len(detectors)})")
        if any(not (math.isfinite(v) and v > 0.0) for v in vals):
            raise ValueError("all sqrt_sn values must be positive and finite")
        return tuple(vals)
    raise TypeError(f"unsupported sqrt_sn specification: {type(sqrt_sn).__name__}")


# Official LALDetectors.h (WGS84/ITRF) detector geometry: geodetic latitude, longitude [rad],
# elevation [m], and X/Y arm azimuths (clockwise from North) and altitudes [rad].
_ANALYTIC_DETECTORS: dict[str, tuple[float, float, float, float, float, float, float]] = {
    "H1": (0.81079526383, -2.08405676917, 142.554, 5.65487724844, 4.08408092164, -6.195e-4, 1.25e-5),
    "H2": (0.81079526383, -2.08405676917, 142.554, 5.65487724844, 4.08408092164, -6.195e-4, 1.25e-5),
    "L1": (0.53342313506, -1.58430937078, -6.574, 4.40317772346, 2.83238139666, -3.121e-4, -6.107e-4),
    "V1": (0.76151183984, 0.18333805213, 51.884, 0.33916285222, 5.05155183261, 0.0, 0.0),
    "K1": (0.6355068497, 2.396441015, 414.181, 1.054113, 5.766502, 0.0031414, -0.0036270),
    "G1": (0.91184982752, 0.17116780435, 114.425, 1.19360100484, 5.83039279401, 0.0, 0.0),
}
_ANALYTIC_DEFAULT_DETECTOR = (0.0, 0.0, 0.0, 0.0, 1.5 * math.pi, 0.0, 0.0)

# GPS - UTC leap seconds (seconds added since GPS epoch 1980-01-06 00:00:00 UTC).
_GPS_LEAP_EPOCHS: tuple[tuple[float, float], ...] = (
    (46828800.0, 1.0),
    (78364801.0, 2.0),
    (109900802.0, 3.0),
    (173059203.0, 4.0),
    (252028804.0, 5.0),
    (315187205.0, 6.0),
    (346723206.0, 7.0),
    (393984007.0, 8.0),
    (425520008.0, 9.0),
    (457056009.0, 10.0),
    (504489610.0, 11.0),
    (551750411.0, 12.0),
    (599184012.0, 13.0),
    (820108813.0, 14.0),
    (914803214.0, 15.0),
    (1025136015.0, 16.0),
    (1119744016.0, 17.0),
    (1167264017.0, 18.0),
)


def _gps_leap_seconds(t_gps: float) -> float:
    leap = 0.0
    for epoch, ls in _GPS_LEAP_EPOCHS:
        if t_gps >= epoch:
            leap = ls
        else:
            break
    return leap


def _detector_response_tensor(
    lat: float,
    lon: float,
    x_az: float,
    y_az: float,
    x_alt: float,
    y_alt: float,
) -> np.ndarray:
    """Earth-fixed Cartesian detector response tensor d = (u_x u_x^T - u_y u_y^T) / 2."""
    slat, clat = math.sin(lat), math.cos(lat)
    slon, clon = math.sin(lon), math.cos(lon)
    e_east = np.array([-slon, clon, 0.0], dtype=np.float64)
    e_north = np.array([-slat * clon, -slat * slon, clat], dtype=np.float64)
    e_up = np.array([clat * clon, clat * slon, slat], dtype=np.float64)
    ux = math.cos(x_alt) * (math.cos(x_az) * e_north + math.sin(x_az) * e_east) + math.sin(x_alt) * e_up
    uy = math.cos(y_alt) * (math.cos(y_az) * e_north + math.sin(y_az) * e_east) + math.sin(y_alt) * e_up
    return 0.5 * (np.outer(ux, ux) - np.outer(uy, uy))


def _analytic_timing_table(
    detector: str,
    ra: float,
    dec: float,
    t0_gps: float,
    t1_gps: float,
    *,
    dt: float = 60.0,
) -> _ephem.TimingTable:
    """Analytic JKS (1998) antenna patterns and Keplerian Earth-orbit Roemer delay (no LAL required).

    Antenna-pattern functions ``a(t), b(t)`` use the exact 3D Earth-fixed detector tensor contraction
    (Jaranowski, Krolak & Schutz 1998, PRD 58, 063001) with LAL detector geometry and IAU 1982 GMST,
    matching ``lalpulsar.ComputeMultiAMCoeffs`` to ``< 1e-5``. The Roemer delay combines an ecliptic
    Keplerian Earth orbit with WGS84 Earth rotation (accurate to a few seconds of the solar-system
    barycentre offset, suitable for synthetic data; real detector SFTs require ``timing="lal"`` or a
    precomputed DE405/DE440 ``vernier-timing/1`` table).
    """
    margin = 4
    n = int(math.ceil((t1_gps - t0_gps) / dt)) + 1 + 2 * margin
    tstart = float(t0_gps) - margin * dt
    t = tstart + dt * np.arange(n, dtype=np.float64)

    lat, lon, elev, x_az, y_az, x_alt, y_alt = _ANALYTIC_DETECTORS.get(detector, _ANALYTIC_DEFAULT_DETECTOR)

    # Continuous IAU 1982 GMST [rad] and its exact time derivative [rad/s].
    leap = _gps_leap_seconds(0.5 * (float(t0_gps) + float(t1_gps)))
    days_ut = ((t - leap) - 630763200.0) / 86400.0  # days since J2000.0 UTC (JD 2451545.0)
    tu = days_ut / 36525.0
    gmst_deg = 280.46061837 + 360.98564736629 * days_ut + 0.000387933 * tu * tu - (tu * tu * tu) / 38710000.0
    gmst = np.deg2rad(np.mod(gmst_deg, 360.0))
    dgmst_dt = np.deg2rad(
        360.98564736629 + (2.0 * 0.000387933 * tu - 3.0 * tu * tu / 38710000.0) / 36525.0
    ) / 86400.0

    # Exact 3D JKS (1998) / LAL antenna-pattern functions a(t), b(t).
    d_mat = _detector_response_tensor(lat, lon, x_az, y_az, x_alt, y_alt)
    gha = gmst - float(ra)
    cgha, sgha = np.cos(gha), np.sin(gha)
    cdec, sdec = math.cos(dec), math.sin(dec)
    vec_x = np.stack([sgha, cgha, np.zeros_like(gha)], axis=-1)
    vec_y = np.stack([-sdec * cgha, sdec * sgha, np.full_like(gha, cdec)], axis=-1)
    xd = vec_x @ d_mat
    yd = vec_y @ d_mat
    a = np.sum(xd * vec_x, axis=-1) - np.sum(yd * vec_y, axis=-1)
    b = -2.0 * np.sum(xd * vec_y, axis=-1)

    # Keplerian Earth heliocentric orbit (J2000 equatorial) + WGS84 detector rotation [light-seconds].
    # J2000.0 TT = GPS 630763148.816 (since TT = GPS + 51.184 s).
    days_tt = (t - 630763148.816) / 86400.0
    w_m = math.radians(0.98560028) / 86400.0
    w_l = math.radians(0.98564736) / 86400.0
    mean_anom = np.deg2rad(357.5291092 + 0.98560028 * days_tt)
    mean_lon_sun = np.deg2rad(280.46646 + 0.98564736 * days_tt)
    ecc = 0.016708634
    lam_e = (
        mean_lon_sun
        + math.pi
        + (2.0 * ecc - 0.25 * ecc**3) * np.sin(mean_anom)
        + 1.25 * ecc**2 * np.sin(2.0 * mean_anom)
    )
    dlam_dt = w_l + (
        (2.0 * ecc - 0.25 * ecc**3) * np.cos(mean_anom) + 2.5 * ecc**2 * np.cos(2.0 * mean_anom)
    ) * w_m
    a_au = 499.004783836
    rad = a_au * (1.0 - ecc * np.cos(mean_anom) - 0.5 * ecc**2 * (np.cos(2.0 * mean_anom) - 1.0))
    drad_dt = a_au * (ecc * np.sin(mean_anom) + ecc**2 * np.sin(2.0 * mean_anom)) * w_m
    eps_ob = math.radians(23.4392911)
    ce, se = math.cos(eps_ob), math.sin(eps_ob)
    cl, sl = np.cos(lam_e), np.sin(lam_e)
    rx = rad * cl
    ry = rad * sl * ce
    rz = rad * sl * se
    vx = drad_dt * cl - rad * sl * dlam_dt
    vy = (drad_dt * sl + rad * cl * dlam_dt) * ce
    vz = (drad_dt * sl + rad * cl * dlam_dt) * se

    c_light = 299792458.0
    r_eq = 6378137.0 / c_light
    f_wgs = 1.0 / 298.257223563
    e2_wgs = f_wgs * (2.0 - f_wgs)
    slat, clat = math.sin(lat), math.cos(lat)
    n_rad = r_eq / math.sqrt(1.0 - e2_wgs * slat * slat)
    h_ls = elev / c_light
    rho_xy = (n_rad + h_ls) * clat
    z_det = (n_rad * (1.0 - e2_wgs) + h_ls) * slat
    lst = gmst + lon
    clst, slst = np.cos(lst), np.sin(lst)
    dx = rho_xy * clst
    dy = rho_xy * slst
    vdx = -rho_xy * dgmst_dt * slst
    vdy = rho_xy * dgmst_dt * clst

    nx = cdec * math.cos(ra)
    ny = cdec * math.sin(ra)
    nz = sdec
    delay = (rx + dx) * nx + (ry + dy) * ny + (rz + z_det) * nz
    ddelay = (vx + vdx) * nx + (vy + vdy) * ny + vz * nz

    return _ephem.TimingTable(
        detector=detector,
        alpha=float(ra),
        delta=float(dec),
        t0_gps=tstart,
        dt=float(dt),
        delay=delay,
        ddelay=ddelay,
        a=a,
        b=b,
        meta={"source": "analytic_jks1998"},
    )


def _line_mask_sha256(masks: tuple[LineMask, ...]) -> str | None:
    if not masks:
        return None
    h = hashlib.sha256(b"vernier-line-masks/1\n")
    for m in masks:
        h.update(f"{m.detector} {m.f_lo:.17g} {m.f_hi:.17g} {m.t_lo:.17g} {m.t_hi:.17g}\n".encode("ascii"))
    return h.hexdigest()


class Data:
    """Multi-detector SFT dataset ready for planning, certification, and search execution.

    Construct via :func:`load_sfts`, :meth:`from_sfts`, :meth:`from_arrays`,
    :meth:`from_description`, or :meth:`synthetic`.

    Attributes
    ----------
    detectors : tuple of str
        Ordered detector names (e.g., ``("H1", "L1")``).
    T_sft : float
        Duration of each SFT in seconds.
    window_gps : tuple of (float, float)
        Nominal observation window ``(t_start, t_end)`` in GPS seconds.
    f_range : tuple of (float, float)
        Common frequency coverage ``(f_lo, f_hi)`` across all detectors in Hz.
    band : tuple of (float, float) or None
        Optional user-selected frequency sub-band ``(f_lo, f_hi)`` in Hz.
    noise : str
        PSD mode: ``"running_median"`` or ``"known"``.
    sqrt_sn : tuple of float or None
        Known single-sided ASD per detector when ``noise == "known"``.
    masks : tuple of LineMask
        Detector-frame frequency line masks applied during preparation.
    """

    def __init__(
        self,
        *,
        source: str,
        detectors: Sequence[str],
        T_sft: float,
        window_gps: tuple[float, float],
        f_range: tuple[float, float],
        noise: str,
        sqrt_sn: tuple[float, ...] | None,
        masks: tuple[LineMask, ...],
        timing: Any,
        band: tuple[float, float] | None = None,
        sft_paths: tuple[str, ...] = (),
        headers_by_det: dict[str, list[_sft.SFTHeader]] | None = None,
        arrays_by_det: dict[str, dict[str, Any]] | None = None,
        t_start_by_det: dict[str, np.ndarray] | None = None,
        t_read: float | None = None,
        base_dir: Path | None = None,
    ) -> None:
        self._source = source
        self.detectors: tuple[str, ...] = tuple(detectors)
        self.T_sft: float = float(T_sft)
        self.window_gps: tuple[float, float] = (float(window_gps[0]), float(window_gps[1]))
        self._t_read: float = float(t_read if t_read is not None else (self.window_gps[1] - self.window_gps[0]))
        self.f_range: tuple[float, float] = (float(f_range[0]), float(f_range[1]))
        self.band: tuple[float, float] | None = None if band is None else (float(band[0]), float(band[1]))
        self.noise: str = str(noise)
        self.sqrt_sn: tuple[float, ...] | None = sqrt_sn
        self.masks: tuple[LineMask, ...] = tuple(masks)
        self._timing = timing
        self._sft_paths: tuple[str, ...] = tuple(sft_paths)
        self._headers_by_det: dict[str, list[_sft.SFTHeader]] = headers_by_det or {}
        self._arrays_by_det: dict[str, dict[str, Any]] = arrays_by_det or {}
        self._t_start_by_det: dict[str, np.ndarray] = t_start_by_det or {}
        self._base_dir: Path | None = base_dir
        self._layout_sha256_cache: str | None = None

    @classmethod
    def from_sfts(
        cls,
        *paths: str | os.PathLike[str] | Sequence[str | os.PathLike[str]],
        band: tuple[float, float] | None = None,
        detectors: Sequence[str] | None = None,
        noise: str | None = None,
        sqrt_sn: float | Mapping[str, float] | Sequence[float] | None = None,
        masks: Iterable[LineMask | Mapping[str, Any] | Sequence[Any]] = (),
        timing: Any = None,
    ) -> Data:
        """Load LAL SFT v2/v3 files from paths, directories, or glob patterns.

        Parameters
        ----------
        *paths : path-like, str, or sequence of paths
            File paths, directories containing ``*.sft`` files, or glob patterns
            such as ``"H1/*.sft", "L1/*.sft"``.
        band : tuple of (float, float), optional
            Optional frequency band ``(f_lo, f_hi)`` in Hz. Verified against
            the SFT frequency coverage.
        detectors : sequence of str, optional
            Explicit detector order (e.g., ``["H1", "L1"]``). Inferred from SFT
            headers in order of first appearance if omitted.
        noise : {"running_median", "known"}, optional
            Noise estimation mode. Defaults to ``"known"`` if ``sqrt_sn`` is
            given, otherwise ``"running_median"``.
        sqrt_sn : float, mapping, or sequence of float, optional
            Known single-sided ASD per detector (required when ``noise="known"``).
        masks : iterable of LineMask, dict, or tuple, optional
            Detector-frame frequency line masks.
        timing : str, Path, list of TimingTable, dict, or None, optional
            Barycentring timing source: path to a ``vernier-timing/1`` ``.npz``
            file, a list of :class:`vernier.ephem.TimingTable`, ``"lal"``
            (default when ``None``), ``"analytic"`` (synthetic tests only), or
            a ``{"lal": {...}}`` config dict.
        """
        if not paths:
            raise ValueError("load_sfts requires at least one SFT path, directory, or glob pattern")
        resolved = _expand_paths(paths)
        entries = _sft.scan_sft_files(resolved)

        # Group by detector in order of first appearance unless explicitly ordered.
        found_dets: list[str] = []
        by_det: dict[str, list[_sft.SFTHeader]] = {}
        for h in entries:
            if h.detector not in by_det:
                found_dets.append(h.detector)
                by_det[h.detector] = []
            by_det[h.detector].append(h)

        if detectors is not None:
            det_list = tuple(str(d) for d in detectors)
            missing = [d for d in det_list if d not in by_det]
            if missing:
                raise ValueError(f"requested detector(s) {missing} not present in SFT files (found {found_dets})")
        else:
            det_list = tuple(found_dets)

        T_sft = by_det[det_list[0]][0].T_sft
        t_start_by_det: dict[str, np.ndarray] = {}
        f_lo_common = 0.0
        f_hi_common = float("inf")
        t_min = float("inf")
        t_max = float("-inf")

        for det in det_list:
            hdrs = sorted(by_det[det], key=lambda x: x.t_start)
            by_det[det] = hdrs
            ts = np.array([h.t_start for h in hdrs], dtype=np.float64)
            for i, h in enumerate(hdrs):
                if abs(h.T_sft - T_sft) > 1e-9:
                    raise ValueError(f"inconsistent T_sft across SFTs ({h.T_sft} vs {T_sft})")
                if i > 0 and not (ts[i] >= ts[i - 1] + T_sft - 1e-6):
                    raise ValueError(f"overlapping or duplicate SFT timestamps for {det} near GPS {ts[i]}")
            k0_max = max(h.k0 for h in hdrs)
            k1_min = min(h.k0 + h.n_bins for h in hdrs)
            if k1_min <= k0_max:
                raise ValueError(f"SFTs for {det} have no overlapping frequency bins")
            f_lo_common = max(f_lo_common, k0_max / T_sft)
            f_hi_common = min(f_hi_common, k1_min / T_sft)
            t_min = min(t_min, float(ts[0]))
            t_max = max(t_max, float(ts[-1]) + T_sft)
            t_start_by_det[det] = ts

        if not (f_hi_common > f_lo_common):
            raise ValueError(f"detectors {det_list} have no overlapping frequency range")

        band_pair: tuple[float, float] | None = None
        if band is not None:
            if len(band) != 2 or not (0.0 < float(band[0]) < float(band[1])):
                raise ValueError(f"band must be (f_lo, f_hi) with 0 < f_lo < f_hi, got {band!r}")
            b_lo, b_hi = float(band[0]), float(band[1])
            if b_lo < f_lo_common - 1e-6 or b_hi > f_hi_common + 1e-6:
                raise ValueError(
                    f"requested band [{b_lo}, {b_hi}] Hz lies outside SFT coverage "
                    f"[{f_lo_common:.4f}, {f_hi_common:.4f}] Hz"
                )
            band_pair = (b_lo, b_hi)

        sn_tuple = _coerce_sqrt_sn(sqrt_sn, det_list)
        if noise is None:
            noise_mode = "known" if sn_tuple is not None else "running_median"
        else:
            noise_mode = str(noise)
        if noise_mode not in ("known", "running_median"):
            raise ValueError(f"noise must be 'running_median' or 'known', got {noise_mode!r}")
        if noise_mode == "known" and sn_tuple is None:
            raise ValueError("noise='known' requires sqrt_sn to be provided")

        coerced_masks = tuple(_coerce_mask(m) for m in masks)
        for m in coerced_masks:
            if m.detector not in det_list:
                raise ValueError(f"line mask references unknown detector {m.detector!r} (dataset has {det_list})")

        # Trim 1 SFT margin on each end when span > 4 * T_sft so Earth's +-500 s Roemer
        # delay never clips the outermost segments of a plan sized to window_gps.
        if (t_max - t_min) > 4.0 * T_sft:
            win_gps = (t_min + T_sft, t_max - T_sft)
        else:
            win_gps = (t_min, t_max)

        return cls(
            source="sft_files",
            detectors=det_list,
            T_sft=T_sft,
            window_gps=win_gps,
            f_range=(f_lo_common, f_hi_common),
            noise=noise_mode,
            sqrt_sn=sn_tuple,
            masks=coerced_masks,
            timing=timing,
            band=band_pair,
            sft_paths=tuple(str(p) for p in resolved),
            headers_by_det={d: by_det[d] for d in det_list},
            t_start_by_det=t_start_by_det,
        )

    @classmethod
    def from_arrays(
        cls,
        arrays: Mapping[str, Mapping[str, Any]] | Sequence[Mapping[str, Any]],
        *,
        T_sft: float | None = None,
        k0: int | None = None,
        noise: str = "known",
        sqrt_sn: float | Mapping[str, float] | Sequence[float] | None = None,
        masks: Iterable[LineMask | Mapping[str, Any] | Sequence[Any]] = (),
        timing: Any = None,
        band: tuple[float, float] | None = None,
        window_gps: tuple[float, float] | None = None,
    ) -> Data:
        """Create a :class:`Data` object from in-memory complex SFT arrays.

        Parameters
        ----------
        arrays : mapping or sequence of dicts
            Either ``{"H1": {"t_start": ..., "bins": ..., "T_sft": ..., "k0": ...}, ...}``
            or a list of dicts each containing ``"detector"``, ``"t_start"``,
            and ``"bins"`` (complex64, shape ``(n_sft, n_bins)``).
        T_sft : float, optional
            Default SFT duration in seconds when omitted from individual blocks.
        k0 : int, optional
            Default first frequency bin index when omitted from individual blocks.
        noise : {"known", "running_median"}, default "known"
            Noise estimation mode.
        sqrt_sn : float, mapping, or sequence of float, optional
            Known single-sided ASD per detector (defaults to ``1.0`` per detector
            when ``noise="known"`` and per-SFT ``sqrt_sn`` is absent).
        masks : iterable of LineMask, dict, or tuple, optional
            Detector-frame frequency line masks.
        timing : any, optional
            Barycentring timing source (path, ``TimingTable`` list, ``"lal"``,
            or ``"analytic"``).
        band : tuple of (float, float), optional
            Optional frequency band ``(f_lo, f_hi)`` in Hz.
        window_gps : tuple of (float, float), optional
            Optional nominal observation window ``(t0, t1)`` in GPS seconds.
        """
        blocks: list[dict[str, Any]] = []
        if isinstance(arrays, Mapping):
            for det, blk in arrays.items():
                d = dict(blk)
                d.setdefault("detector", str(det))
                blocks.append(d)
        else:
            for blk in arrays:
                blocks.append(dict(blk))
        if not blocks:
            raise ValueError("arrays must contain at least one detector block")

        det_list = tuple(str(b["detector"]) for b in blocks)
        if len(set(det_list)) != len(det_list):
            raise ValueError(f"duplicate detector names in arrays: {det_list}")

        arrays_by_det: dict[str, dict[str, Any]] = {}
        t_start_by_det: dict[str, np.ndarray] = {}
        t_sft_val: float | None = None
        f_lo_common = 0.0
        f_hi_common = float("inf")
        t_min = float("inf")
        t_max = float("-inf")

        for b in blocks:
            det = str(b["detector"])
            tsft = float(b.get("T_sft", T_sft if T_sft is not None else 0.0))
            if not (math.isfinite(tsft) and tsft > 0.0):
                raise ValueError(f"T_sft must be positive and finite for detector {det!r}")
            if t_sft_val is None:
                t_sft_val = tsft
            elif abs(tsft - t_sft_val) > 1e-9:
                raise ValueError(f"all detectors must share T_sft ({tsft} vs {t_sft_val})")
            k0_val = b.get("k0", k0)
            if k0_val is None:
                if "f0" in b:
                    k0_val = int(round(float(b["f0"]) * tsft))
                else:
                    raise ValueError(f"detector {det!r} requires 'k0' or 'f0'")
            k0_int = int(k0_val)
            ts = np.ascontiguousarray(b["t_start"], dtype=np.float64)
            bins = np.ascontiguousarray(b["bins"], dtype=np.complex64)
            if ts.ndim != 1 or bins.ndim != 2 or bins.shape[0] != ts.shape[0] or bins.shape[0] == 0 or bins.shape[1] == 0:
                raise ValueError(f"invalid array shapes for {det!r}: t_start {ts.shape}, bins {bins.shape}")
            if not np.all(np.isfinite(ts)):
                raise ValueError(f"t_start for {det!r} contains non-finite (NaN/Inf) timestamps")
            if not (np.all(np.isfinite(bins.real)) and np.all(np.isfinite(bins.imag))):
                raise ValueError(f"SFT bins for {det!r} contain non-finite (NaN/Inf) values")
            if ts.size > 1 and np.any(np.diff(ts) < tsft - 1e-6):
                raise ValueError(f"t_start for {det!r} must be sorted and non-overlapping (spacing >= T_sft)")
            rec: dict[str, Any] = {
                "detector": det,
                "T_sft": tsft,
                "k0": k0_int,
                "t_start": ts,
                "bins": bins,
            }
            if b.get("sqrt_sn") is not None:
                sn_arr = np.ascontiguousarray(b["sqrt_sn"], dtype=np.float64)
                if not np.all(np.isfinite(sn_arr)) or np.any(sn_arr <= 0.0):
                    raise ValueError(f"sqrt_sn for {det!r} must contain positive finite values")
                rec["sqrt_sn"] = sn_arr
            arrays_by_det[det] = rec
            t_start_by_det[det] = ts
            f_lo_common = max(f_lo_common, k0_int / tsft)
            f_hi_common = min(f_hi_common, (k0_int + bins.shape[1]) / tsft)
            t_min = min(t_min, float(ts[0]))
            t_max = max(t_max, float(ts[-1]) + tsft)

        assert t_sft_val is not None
        if noise not in ("known", "running_median"):
            raise ValueError(f"noise must be 'known' or 'running_median', got {noise!r}")
        sn_tuple = _coerce_sqrt_sn(sqrt_sn, det_list)
        if noise == "known" and sn_tuple is None:
            if not all("sqrt_sn" in arrays_by_det[d] for d in det_list):
                sn_tuple = tuple(1.0 for _ in det_list)
        coerced_masks = tuple(_coerce_mask(m) for m in masks)
        for m in coerced_masks:
            if m.detector not in det_list:
                raise ValueError(f"line mask references unknown detector {m.detector!r} (dataset has {det_list})")

        win = (t_min, t_max) if window_gps is None else (float(window_gps[0]), float(window_gps[1]))
        return cls(
            source="arrays",
            detectors=det_list,
            T_sft=t_sft_val,
            window_gps=win,
            f_range=(f_lo_common, f_hi_common),
            noise=noise,
            sqrt_sn=sn_tuple,
            masks=coerced_masks,
            timing=timing,
            band=band,
            arrays_by_det=arrays_by_det,
            t_start_by_det=t_start_by_det,
        )

    @classmethod
    def from_description(cls, path_or_dict: str | os.PathLike[str] | Mapping[str, Any]) -> Data:
        """Load a dataset from a ``vernier-data/1`` JSON file or dictionary.

        See ``docs/DATA_FORMAT.md`` for the ``vernier-data/1`` specification.
        """
        base_dir: Path | None = None
        if isinstance(path_or_dict, Mapping):
            desc = dict(path_or_dict)
        else:
            p = Path(path_or_dict)
            if not p.is_file():
                raise FileNotFoundError(f"data description file not found: {p}")
            base_dir = p.parent
            desc = json.loads(p.read_text())
        if desc.get("schema") != _ephem.DATA_SCHEMA:
            raise ValueError(f"expected schema {_ephem.DATA_SCHEMA!r}, got {desc.get('schema')!r}")

        dets = list(desc["detectors"])
        noise_cfg = desc.get("noise", {"kind": "known", "sqrt_sn": [1.0] * len(dets)})
        noise_kind = noise_cfg["kind"]
        sqrt_sn = noise_cfg.get("sqrt_sn") if noise_kind == "known" else None
        masks = desc.get("masks", ())
        timing = desc.get("timing")
        if isinstance(timing, dict) and "file" in timing and base_dir is not None:
            tf = Path(timing["file"])
            if not tf.is_absolute():
                timing = {**timing, "file": str(base_dir / tf)}

        def _rel(q: str) -> str:
            qp = Path(q)
            return str(qp if qp.is_absolute() or base_dir is None else base_dir / qp)

        if desc["source"] == "sft_files":
            sft_paths = [_rel(q) for q in desc["sft_paths"]]
            return cls.from_sfts(
                sft_paths,
                detectors=dets,
                noise=noise_kind,
                sqrt_sn=sqrt_sn,
                masks=masks,
                timing=timing,
            )
        if desc["source"] == "npz":
            z = np.load(_rel(desc["npz"]))
            T_sft = float(z["Tsft"]) if "Tsft" in z.files else 1.0 / float(z["df"])
            k0 = int(z["k0"]) if "k0" in z.files else int(round(float(z["f0"]) * T_sft))
            arrs = [
                {
                    "detector": d,
                    "T_sft": T_sft,
                    "k0": k0,
                    "t_start": np.asarray(z["ts_" + d], dtype=np.float64),
                    "bins": np.asarray(z["X_" + d], dtype=np.complex64),
                }
                for d in dets
            ]
            return cls.from_arrays(arrs, noise=noise_kind, sqrt_sn=sqrt_sn, masks=masks, timing=timing)
        raise ValueError(f"unsupported vernier-data/1 source {desc['source']!r}")

    @classmethod
    def synthetic(
        cls,
        band: tuple[float, float],
        duration_days: float = 1.0,
        *,
        detectors: Sequence[str] = ("H1", "L1"),
        T_sft: float = 1800.0,
        sqrt_sn: float | Mapping[str, float] | Sequence[float] = 1.0,
        start_gps: float = DEFAULT_START_GPS,
        duty: float = 1.0,
        seed: int = 0,
        timing: Any = "analytic",
        noise: str = "known",
        pad_hz: float = 0.05,
        masks: Iterable[LineMask | Mapping[str, Any] | Sequence[Any]] = (),
    ) -> Data:
        """Generate synthetic stationary Gaussian SFT noise in memory.

        Bins follow the LAL SFT normalisation ``E[|X_k|^2] = T_sft * S_n / 2``.
        Includes one extra SFT on each end of the observation window and
        frequency padding ``pad_hz`` on each side of ``band`` so Doppler shifts
        and resampling stay strictly inside the SFT support.

        Parameters
        ----------
        band : tuple of (float, float)
            Target frequency band ``(f_lo, f_hi)`` in Hz.
        duration_days : float, default 1.0
            Nominal observation duration in days (must be positive).
        detectors : sequence of str, default ("H1", "L1")
            Detector names.
        T_sft : float, default 1800.0
            SFT duration in seconds.
        sqrt_sn : float, mapping, or sequence of float, default 1.0
            Single-sided noise ASD ``sqrt(S_n)`` per detector.
        start_gps : float, default 1368975618.0
            Start GPS time of the nominal observation window.
        duty : float, default 1.0
            Fraction of SFTs retained per detector in ``(0, 1]``.
        seed : int, default 0
            Random seed for reproducible Gaussian noise.
        timing : str or TimingTable source, default "analytic"
            Timing model. ``"analytic"`` uses an internal Earth-orbit model so
            synthetic runs need no external ephemeris files. Pass ``"lal"`` to
            use ``lalpulsar`` DE405 ephemerides instead.
        noise : {"known", "running_median"}, default "known"
            Noise floor mode declared in the dataset layout.
        pad_hz : float, default 0.05
            Extra frequency margin in Hz generated below ``f_lo`` and above ``f_hi``
            (automatically expanded for Doppler bandwidth ``1.2e-4 * f_hi``).
        masks : iterable of LineMask, dict, or tuple, optional
            Optional line masks.
        """
        if len(band) != 2 or not (0.0 < float(band[0]) < float(band[1])):
            raise ValueError(f"band must be (f_lo, f_hi) with 0 < f_lo < f_hi, got {band!r}")
        if not (math.isfinite(duration_days) and duration_days > 0.0):
            raise ValueError(f"duration_days must be positive and finite, got {duration_days!r}")
        if not (math.isfinite(T_sft) and T_sft > 0.0):
            raise ValueError(f"T_sft must be positive and finite, got {T_sft!r}")
        if not (0.0 < float(duty) <= 1.0):
            raise ValueError(f"duty must be in (0, 1], got {duty!r}")

        f_lo, f_hi = float(band[0]), float(band[1])
        det_list = tuple(str(d) for d in detectors)
        sn_tuple = _coerce_sqrt_sn(sqrt_sn, det_list)
        assert sn_tuple is not None

        t_span = float(duration_days) * 86400.0
        n_core = max(1, int(round(t_span / T_sft)))
        t_end = float(start_gps) + n_core * T_sft
        # Add 1 SFT margin on each side for +-500 s Roemer shift coverage.
        t_all = (float(start_gps) - T_sft) + T_sft * np.arange(n_core + 2, dtype=np.float64)

        doppler_margin = max(float(pad_hz), 1.5e-4 * f_hi + 16.0 / T_sft)
        k0 = max(0, int(math.floor((f_lo - doppler_margin) * T_sft)))
        k1 = int(math.ceil((f_hi + doppler_margin) * T_sft)) + 1
        n_bins = max(16, k1 - k0)

        rng = np.random.default_rng(int(seed))
        blocks = []
        for det, s_asd in zip(det_list, sn_tuple):
            if duty < 1.0:
                keep = rng.random(t_all.size) < float(duty)
                keep[0] = True
                keep[-1] = True
                ts = t_all[keep]
            else:
                ts = t_all.copy()
            # E|X_k|^2 = T_sft * S_n / 2 -> real/imag std = sqrt(T_sft / 4) * sqrt(S_n).
            sigma = math.sqrt(T_sft / 4.0) * s_asd
            re = rng.standard_normal((ts.size, n_bins), dtype=np.float32) * np.float32(sigma)
            im = rng.standard_normal((ts.size, n_bins), dtype=np.float32) * np.float32(sigma)
            bins = (re + 1j * im).astype(np.complex64, copy=False)
            blocks.append({"detector": det, "T_sft": T_sft, "k0": k0, "t_start": ts, "bins": bins})

        return cls.from_arrays(
            blocks,
            noise=noise,
            sqrt_sn=sn_tuple if noise == "known" else None,
            masks=masks,
            timing=timing,
            band=(f_lo, f_hi),
            window_gps=(float(start_gps), t_end),
        )

    @property
    def duration(self) -> float:
        """Observation span ``window_gps[1] - window_gps[0]`` in seconds."""
        return self.window_gps[1] - self.window_gps[0]

    @property
    def n_sfts(self) -> dict[str, int]:
        """Number of SFTs per detector."""
        return {d: int(self._t_start_by_det[d].size) for d in self.detectors}

    @property
    def duty_cycle(self) -> dict[str, float]:
        """Effective SFT duty cycle per detector within ``window_gps``."""
        span = max(self.T_sft, self.duration)
        out: dict[str, float] = {}
        t0, t1 = self.window_gps
        for d in self.detectors:
            ts = self._t_start_by_det[d]
            in_win = np.sum((ts + self.T_sft > t0) & (ts < t1))
            out[d] = min(1.0, float(in_win) * self.T_sft / span)
        return out

    @property
    def layout_sha256(self) -> str:
        """SHA-256 layout hash matching ``vn_data_layout_sha256`` in C."""
        if self._layout_sha256_cache is None:
            dets_info = []
            for idx, d in enumerate(self.detectors):
                rec: dict[str, Any] = {
                    "name": d,
                    "T_sft": self.T_sft,
                    "t_start": self._t_start_by_det[d],
                }
                if self._source == "arrays" and self._arrays_by_det[d].get("sqrt_sn") is not None:
                    rec["sqrt_sn"] = self._arrays_by_det[d]["sqrt_sn"]
                elif self.noise == "known" and self.sqrt_sn is not None:
                    rec["sqrt_sn_known"] = self.sqrt_sn[idx]
                dets_info.append(rec)
            mask_tuples = [
                (self.detectors.index(m.detector), m.f_lo, m.f_hi, m.t_lo, m.t_hi)
                for m in self.masks
            ]
            self._layout_sha256_cache = _ephem.data_layout_sha256(dets_info, self.noise, mask_tuples)
        return self._layout_sha256_cache

    @property
    def layout(self) -> dict[str, Any]:
        """``vernier-plan/1`` ``data`` layout dictionary for planning and certification."""
        return {
            "detectors": list(self.detectors),
            "window_gps": [self.window_gps[0], self.window_gps[1]],
            "T_read": self._t_read,
            "T_sft": self.T_sft,
            "layout_sha256": self.layout_sha256,
            "noise": self.noise,
            "line_mask_sha256": _line_mask_sha256(self.masks),
        }

    def select_band(self, f_lo: float, f_hi: float) -> Data:
        """Return a shallow view of this dataset with its active band set to ``(f_lo, f_hi)`` Hz."""
        lo, hi = float(f_lo), float(f_hi)
        if not (0.0 < lo < hi):
            raise ValueError(f"band must satisfy 0 < f_lo < f_hi, got ({lo}, {hi})")
        if lo < self.f_range[0] - 1e-6 or hi > self.f_range[1] + 1e-6:
            raise ValueError(
                f"band [{lo}, {hi}] Hz lies outside dataset coverage "
                f"[{self.f_range[0]:.4f}, {self.f_range[1]:.4f}] Hz"
            )
        return Data(
            source=self._source,
            detectors=self.detectors,
            T_sft=self.T_sft,
            window_gps=self.window_gps,
            f_range=self.f_range,
            noise=self.noise,
            sqrt_sn=self.sqrt_sn,
            masks=self.masks,
            timing=self._timing,
            band=(lo, hi),
            sft_paths=self._sft_paths,
            headers_by_det=self._headers_by_det,
            arrays_by_det=self._arrays_by_det,
            t_start_by_det=self._t_start_by_det,
            t_read=self._t_read,
            base_dir=self._base_dir,
        )

    def with_masks(self, *masks: LineMask | Mapping[str, Any] | Sequence[Any]) -> Data:
        """Return a new :class:`Data` with additional line masks appended."""
        extra: list[LineMask] = []
        for item in masks:
            if isinstance(item, (list, tuple)) and item and isinstance(item[0], (LineMask, Mapping, list, tuple)):
                extra.extend(_coerce_mask(x) for x in item)
            else:
                extra.append(_coerce_mask(item))
        for m in extra:
            if m.detector not in self.detectors:
                raise ValueError(f"line mask references unknown detector {m.detector!r} (dataset has {self.detectors})")
        return Data(
            source=self._source,
            detectors=self.detectors,
            T_sft=self.T_sft,
            window_gps=self.window_gps,
            f_range=self.f_range,
            noise=self.noise,
            sqrt_sn=self.sqrt_sn,
            masks=self.masks + tuple(extra),
            timing=self._timing,
            band=self.band,
            sft_paths=self._sft_paths,
            headers_by_det=self._headers_by_det,
            arrays_by_det=self._arrays_by_det,
            t_start_by_det=self._t_start_by_det,
            t_read=self._t_read,
            base_dir=self._base_dir,
        )

    def asd(
        self,
        band: tuple[float, float] | None = None,
        *,
        width_hz: float = 1.0,
        max_sfts: int = 160,
    ) -> dict[str, Any]:
        """Estimate the harmonic-mean amplitude spectral density ``sqrt(S_n)`` per sub-band.

        When ``noise == "known"`` and scalar ``sqrt_sn`` floors were supplied,
        returns the exact harmonic mean directly without reading SFT bins.
        Otherwise estimates median SFT power per sub-band with LAL's ``ln(2)``
        median bias correction.

        Returns
        -------
        dict
            Keys: ``"f_lo"``, ``"f_hi"``, ``"f_mid"``, ``"sqrt_sn"`` (1D
            ndarrays), and ``"per_detector"`` (mapping ``det -> ndarray``).
        """
        b = band or self.band or self.f_range
        f_lo, f_hi = float(b[0]), float(b[1])
        lo_arr, hi_arr = _sft._subband_edges(f_lo, f_hi, width_hz)
        if self.noise == "known" and self.sqrt_sn is not None:
            per_det = {
                d: np.full(lo_arr.size, float(s), dtype=np.float64)
                for d, s in zip(self.detectors, self.sqrt_sn)
            }
            inv_sum = sum(1.0 / (s * s) for s in self.sqrt_sn)
            s_harm = math.sqrt(len(self.sqrt_sn) / inv_sum)
            return {
                "f_lo": lo_arr,
                "f_hi": hi_arr,
                "f_mid": 0.5 * (lo_arr + hi_arr),
                "sqrt_sn": np.full(lo_arr.size, s_harm, dtype=np.float64),
                "per_detector": per_det,
            }
        mask_tuples = [(m.detector, m.f_lo, m.f_hi, m.t_lo, m.t_hi) for m in self.masks]
        if self._source == "sft_files":
            lo_arr, hi_arr, sn_h, per_det = _sft.estimate_sft_asd(
                self._headers_by_det,
                self.detectors,
                f_lo,
                f_hi,
                width_hz=width_hz,
                max_sfts=max_sfts,
                masks=mask_tuples,
            )
        else:
            lo_arr, hi_arr, sn_h, per_det = _sft.estimate_array_asd(
                self._arrays_by_det,
                self.detectors,
                f_lo,
                f_hi,
                width_hz=width_hz,
                max_sfts=max_sfts,
                masks=mask_tuples,
            )
        return {
            "f_lo": lo_arr,
            "f_hi": hi_arr,
            "f_mid": 0.5 * (lo_arr + hi_arr),
            "sqrt_sn": sn_h,
            "per_detector": per_det,
        }

    def to_sfts(self, directory: str | os.PathLike[str], *, prefix: str = "") -> list[Path]:
        """Write an in-memory dataset to merged LAL SFT v3 files (one file per detector).

        Parameters
        ----------
        directory : path-like
            Output directory (created if missing).
        prefix : str, optional
            Optional filename prefix.

        Returns
        -------
        list of Path
            Written ``.sft`` file paths.
        """
        if self._source != "arrays":
            raise ValueError("to_sfts() is only supported for in-memory array / synthetic datasets")
        out_dir = Path(directory)
        out_dir.mkdir(parents=True, exist_ok=True)
        written: list[Path] = []
        for det in self.detectors:
            blk = self._arrays_by_det[det]
            name = f"{prefix}{det}_{int(round(blk['T_sft']))}SFT.sft"
            p = _sft.write_sft_v3(
                out_dir / name,
                det,
                blk["t_start"],
                blk["T_sft"],
                blk["k0"],
                blk["bins"],
                comment="generated by vernier",
            )
            written.append(p)
        return written

    def _resolve_timing(self, sky: tuple[float, float]) -> list[_ephem.TimingTable]:
        ra, dec = float(sky[0]), float(sky[1])
        t_min = min(float(ts[0]) for ts in self._t_start_by_det.values())
        t_max = max(float(ts[-1]) + self.T_sft for ts in self._t_start_by_det.values())
        t0, t1 = min(t_min, self.window_gps[0]) - 3600.0, max(t_max, self.window_gps[1]) + 3600.0

        tim = self._timing
        if tim == "analytic":
            return [_analytic_timing_table(d, ra, dec, t0, t1, dt=60.0) for d in self.detectors]
        if isinstance(tim, (list, tuple)) and tim and isinstance(tim[0], _ephem.TimingTable):
            return [_ephem.find(tim, d, ra, dec) for d in self.detectors]
        if isinstance(tim, (str, os.PathLike)) and str(tim) != "lal":
            tabs = _ephem.load(str(tim))
            return [_ephem.find(tabs, d, ra, dec) for d in self.detectors]
        if isinstance(tim, Mapping):
            if "file" in tim:
                tabs = _ephem.load(str(tim["file"]))
                tol = float(tim.get("sky_tol", 1e-9))
                return [_ephem.find(tabs, d, ra, dec, tol=tol) for d in self.detectors]
            if "lal" in tim:
                lcfg = tim["lal"]
                if not _ephem.have_lal():
                    raise RuntimeError(
                        "lalpulsar is not installed; install lalsuite or pass a precomputed "
                        "vernier-timing/1 .npz file via timing='timing.npz'"
                    )
                return [
                    _ephem.lal_timing_table(
                        d,
                        ra,
                        dec,
                        t0,
                        t1,
                        dt=float(lcfg.get("dt", 60.0)),
                        ephem=str(lcfg.get("ephem", "DE405")),
                    )
                    for d in self.detectors
                ]
            raise ValueError(f"unsupported timing dictionary: {tim!r}")
        # Default (None or "lal"): require LAL ephemerides for real data.
        if not _ephem.have_lal():
            raise RuntimeError(
                "timing tables require lalpulsar (lalsuite) or a precomputed timing file "
                "(pass timing='path/to/timing.npz'). For synthetic tests without LAL, use Data.synthetic()."
            )
        return [_ephem.lal_timing_table(d, ra, dec, t0, t1, dt=60.0, ephem="DE405") for d in self.detectors]

    def _to_lowlevel_desc(self, sky: tuple[float, float]) -> dict[str, Any]:
        """Resolve into the dictionary accepted by ``vernier.lowlevel.Data`` and ``vernier.run.run``."""
        tabs = self._resolve_timing(sky)
        out: dict[str, Any] = {
            "detectors": list(self.detectors),
            "n_det": len(self.detectors),
            "noise": self.noise,
            "sqrt_sn_known": list(self.sqrt_sn) if self.sqrt_sn is not None else [0.0] * len(self.detectors),
            "timing": [
                {
                    "t0_gps": t.t0_gps,
                    "dt": t.dt,
                    "delay": t.delay,
                    "ddelay": t.ddelay,
                    "a": t.a,
                    "b": t.b,
                }
                for t in tabs
            ],
            "masks": [
                {
                    "det": self.detectors.index(m.detector),
                    "f_lo": m.f_lo,
                    "f_hi": m.f_hi,
                    "t_lo": m.t_lo,
                    "t_hi": m.t_hi,
                }
                for m in self.masks
            ],
            "layout_sha256": self.layout_sha256,
        }
        if self._source == "sft_files":
            out["source"] = "sft_files"
            out["sft_paths"] = list(self._sft_paths)
        else:
            out["source"] = "arrays"
            out["arrays"] = [self._arrays_by_det[d] for d in self.detectors]
        return out

    def summary(self) -> str:
        """Return a concise human-readable summary of the dataset."""
        dur_d = self.duration / 86400.0
        band_str = (
            f"[{self.band[0]:g}, {self.band[1]:g}] Hz (coverage [{self.f_range[0]:.2f}, {self.f_range[1]:.2f}] Hz)"
            if self.band is not None
            else f"[{self.f_range[0]:.2f}, {self.f_range[1]:.2f}] Hz"
        )
        ns = ", ".join(f"{d}:{self.n_sfts[d]}" for d in self.detectors)
        return (
            f"Data({self._source}): detectors={list(self.detectors)}, SFTs=({ns}), "
            f"T_sft={self.T_sft:g} s, span={dur_d:.2f} d, band={band_str}, "
            f"noise={self.noise}, masks={len(self.masks)}"
        )

    def __repr__(self) -> str:
        return (
            f"Data(detectors={self.detectors!r}, duration_days={self.duration / 86400.0:.2f}, "
            f"band={self.band or self.f_range!r}, noise={self.noise!r})"
        )


def load_sfts(
    *paths: str | os.PathLike[str] | Sequence[str | os.PathLike[str]],
    band: tuple[float, float] | None = None,
    detectors: Sequence[str] | None = None,
    noise: str | None = None,
    sqrt_sn: float | Mapping[str, float] | Sequence[float] | None = None,
    masks: Iterable[LineMask | Mapping[str, Any] | Sequence[Any]] = (),
    timing: Any = None,
) -> Data:
    """Load LAL SFT v2/v3 files into a :class:`Data` object.

    Convenience alias for :meth:`Data.from_sfts`.

    Parameters
    ----------
    *paths : path-like, str, or sequence of paths
        One or more SFT file paths, directories containing ``*.sft`` files, or
        glob patterns (e.g., ``"H1/*.sft", "L1/*.sft"``).
    band : tuple of (float, float), optional
        Frequency band ``(f_lo, f_hi)`` in Hz to select.
    detectors : sequence of str, optional
        Explicit detector order. Auto-detected from SFT headers if omitted.
    noise : {"running_median", "known"}, optional
        Noise PSD estimation mode (defaults to ``"known"`` when ``sqrt_sn`` is
        provided, else ``"running_median"``).
    sqrt_sn : float, mapping, or sequence of float, optional
        Known single-sided noise ASD per detector.
    masks : iterable of LineMask, dict, or tuple, optional
        Frequency line masks to zero out during preparation.
    timing : str, Path, list of TimingTable, dict, or None, optional
        Timing table source (``vernier-timing/1`` ``.npz`` file, ``TimingTable``
        list, or ``"lal"``).

    Returns
    -------
    Data
        Loaded dataset handle.

    Examples
    --------
    >>> data = vernier.load_sfts("H1/*.sft", "L1/*.sft", band=(190, 210))
    """
    return Data.from_sfts(
        *paths,
        band=band,
        detectors=detectors,
        noise=noise,
        sqrt_sn=sqrt_sn,
        masks=masks,
        timing=timing,
    )
