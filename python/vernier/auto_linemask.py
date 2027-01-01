# SPDX-License-Identifier: GPL-3.0-or-later
"""Opt-in data-driven line flagging that writes :class:`vernier.LineMask` lists (no engine change).

Method (``"rowmean"``; after the Kaggle G2Net-2 1st-place pre-processing by J. Koda, MIT code, re-implemented):

1. Per SFT and per frequency block of ``block_hz`` (default 0.2 Hz), divide the bin powers ``|X_k|^2`` by the
   block mean of that SFT (removes the slow time dependence sigma(t) of the noise floor).
2. Per bin, average the normalised power over all SFTs of the detector: in stationary Gaussian noise the mean is
   1 with standard deviation 1/sqrt(N_sft).
3. Flag bins with ``(mean - 1) * sqrt(N_sft) > threshold`` (default 5) and ``guard_bins`` neighbours on each side.
4. By default mask a flagged run only if no other detector flags it (``single_detector_only``): a CW is present in
   every detector, an instrumental line usually in one.

Intended use: a supplement to a curated line list (e.g. GWOSC's) in bands where an off-source background check fails,
and a diagnostic list of strong lines missing from the curated list. It is not a default pre-pass: on O4a data
(237 d, 46-431 Hz), the curated list plus these masks removed all certified false alarms at 270 Hz (curated list
alone: 4 of 10 off-source skies) and cost 4 of 160 paired injections in lined bands; without the single-detector
rule the flags masked parts of injected signals near the detection threshold (a CW at the 95 % upper limit reaches a
significance of up to ~13 at 50 Hz, ~3 above 150 Hz, scaling with h0^2) and cost 23 of 180.

Optional per-SFT glitch flags (``glitch_z``): mean power per SFT and 1-Hz sub-band divided by its running median over
``glitch_window`` SFTs; robust z (median/MAD over time) above ``glitch_z`` gives a time-limited mask of that SFT and
sub-band. Measured on O4a H1/L1 data: z > 6 flags 1-3 % of the time-frequency plane, mostly mild
non-stationarity, with no measured gain; it is off by default.

The masks depend on the data. Certified depths hold only for unmasked bins; a strong signal can flag its own bins
(the flag threshold is reached by a CW of time-averaged power excess threshold/sqrt(N_sft) per bin). Measured, not
certified, like user-supplied masks.
"""
from __future__ import annotations

import math
from typing import Sequence

import numpy as np

from ._data import Data, LineMask


def rowmean_significance(power: np.ndarray, block: int) -> np.ndarray:
    """Per-bin significance ``(mean_t(p / block_mean_t) - 1) * sqrt(N)`` of a power array ``[N_sft, n_bins]``.

    ``n_bins`` must be a multiple of ``block``; blocks are consecutive bins from index 0.
    """
    p = np.asarray(power, dtype=np.float64)
    if p.ndim != 2 or p.shape[1] % block:
        raise ValueError("power must be [N_sft, n_bins] with n_bins a multiple of block")
    n, nb = p.shape
    pb = p.reshape(n, nb // block, block)
    mean_t = pb.mean(axis=2, keepdims=True)
    pn = np.divide(pb, mean_t, out=np.zeros_like(pb), where=mean_t > 0)
    return ((pn.mean(axis=0) - 1.0) * math.sqrt(n)).reshape(-1)


def flag_runs(flags: np.ndarray) -> list[tuple[int, int]]:
    """Inclusive index runs ``(a, b)`` of True values."""
    f = np.asarray(flags, dtype=bool)
    if not f.any():
        return []
    d = np.diff(np.concatenate([[0], f.astype(np.int8), [0]]))
    return list(zip(np.flatnonzero(d == 1).tolist(), (np.flatnonzero(d == -1) - 1).tolist()))


def _glitch_z(submean: np.ndarray, window: int) -> np.ndarray:
    from scipy.ndimage import median_filter

    med = median_filter(submean, size=(window, 1), mode="nearest")
    r = np.divide(submean, med, out=np.ones_like(submean), where=med > 0)
    c = np.median(r, axis=0, keepdims=True)
    mad = 1.4826 * np.median(np.abs(r - c), axis=0, keepdims=True)
    return (r - c) / np.maximum(mad, 1e-12)


def _det_bins(data: Data, det: str, k_lo: int, k_hi: int, chunk: int):
    """Yield (k_a, k_b, power[N_sft, k_b - k_a], t_start) chunks of one detector's SFT bins (power in float64)."""
    T = data.T_sft
    if data._arrays_by_det:
        blk = data._arrays_by_det[det]
        k0 = int(blk["k0"])
        bins = np.asarray(blk["bins"])
        ts = np.asarray(blk["t_start"], dtype=np.float64)
        k_lo, k_hi = max(k_lo, k0), min(k_hi, k0 + bins.shape[1])
        for a in range(k_lo, k_hi, chunk):
            b = min(k_hi, a + chunk)
            x = bins[:, a - k0:b - k0].astype(np.complex128)
            yield a, b, x.real ** 2 + x.imag ** 2, ts
        return
    hdrs = sorted(data._headers_by_det.get(det, []), key=lambda h: h.t_start)
    if not hdrs:
        return
    k_lo = max(k_lo, max(h.k0 for h in hdrs))
    k_hi = min(k_hi, min(h.k0 + h.n_bins for h in hdrs))
    ts = np.array([h.t_start for h in hdrs], dtype=np.float64)
    for a in range(k_lo, k_hi, chunk):
        b = min(k_hi, a + chunk)
        p = np.empty((len(hdrs), b - a), dtype=np.float64)
        for i, h in enumerate(hdrs):
            with open(h.path, "rb") as fh:
                fh.seek(h.data_offset + 8 * (a - h.k0))
                raw = np.frombuffer(fh.read(8 * (b - a)), dtype="<c8").astype(np.complex128)
            p[i] = raw.real ** 2 + raw.imag ** 2
        yield a, b, p, ts
    del T


def auto_linemask(
    data: Data,
    *,
    band: tuple[float, float] | None = None,
    threshold: float = 5.0,
    block_hz: float = 0.2,
    guard_bins: int = 1,
    glitch_z: float | None = None,
    glitch_window: int = 49,
    detectors: Sequence[str] | None = None,
    single_detector_only: bool = True,
    coincidence_bins: int = 3,
) -> list[LineMask]:
    """Data-driven line (and optional glitch) masks for ``data``.

    Parameters
    ----------
    data : Data
        SFT data set (from SFT files or arrays). Existing masks of ``data`` are ignored by the finder.
    band : (f_lo, f_hi), optional
        Frequency range to scan (default: ``data.band`` or the common SFT coverage ``data.f_range``).
        Blocks are aligned to multiples of ``block_hz`` in absolute frequency; partial blocks at the edges are skipped.
    threshold : float, default 5.0
        Flag threshold on ``(mean_t(p / block_mean) - 1) * sqrt(N_sft)``. Stationary Gaussian noise gives
        about 2.9e-7 false bins per bin per detector at 5.
    block_hz : float, default 0.2
        Width of the per-SFT normalisation block.
    guard_bins : int, default 1
        Extra bins masked on each side of every flagged bin.
    glitch_z : float, optional
        Enable per-SFT glitch flags (time-limited masks of one SFT x 1-Hz sub-band) above this robust z. Off by default.
    glitch_window : int, default 49
        Running-median window (SFTs) for the glitch normalisation.
    detectors : sequence of str, optional
        Detectors to scan (default all of ``data.detectors``).
    single_detector_only : bool, default True
        Mask a flagged run only if no other scanned detector has a flag within ``coincidence_bins`` bins of it.
        A continuous wave is present in every detector at nearly the same frequency, so a run seen in two detectors
        is left unmasked (leave such lines to a curated list such as the GWOSC one). Without this rule, the 5-sigma
        flags masked parts of injected signals near the detection threshold on O4a data.
    coincidence_bins : int, default 3
        Half-width (bins) of the cross-detector coincidence window.

    Returns
    -------
    list of LineMask
        Static masks (``t_lo = t_hi = 0``) of flagged bin runs, plus time-limited glitch masks if requested.
        Use ``data.with_masks(*masks)``.
    """
    if not isinstance(data, Data):
        raise TypeError(f"data must be a vernier.Data instance, got {type(data).__name__}")
    if not (threshold > 0 and math.isfinite(threshold)):
        raise ValueError("threshold must be positive and finite")
    T = float(data.T_sft)
    block = int(round(block_hz * T))
    if block < 4:
        raise ValueError("block_hz * T_sft must be at least 4 bins")
    f_lo, f_hi = band if band is not None else (data.band if data.band is not None else data.f_range)
    k_lo = int(math.ceil(f_lo * T / block)) * block
    k_hi = int(math.floor(f_hi * T / block)) * block
    if k_hi <= k_lo:
        return []
    sub = int(round(T))
    chunk = block * max(1, (4 * sub) // block)
    out: list[LineMask] = []
    det_flags: dict[str, tuple[int, np.ndarray]] = {}
    for det in (detectors or data.detectors):
        sig_parts = []
        sub_rows: dict[int, np.ndarray] = {}
        ts_det = None
        for a, b, p, ts in _det_bins(data, det, k_lo, k_hi, chunk):
            a2 = int(math.ceil(a / block)) * block
            b2 = (b // block) * block
            if b2 > a2:
                sig_parts.append((a2, rowmean_significance(p[:, a2 - a:b2 - a], block)))
            if glitch_z is not None:
                ts_det = ts
                for s0 in range((a // sub) * sub, b, sub):
                    lo, hi = max(a, s0), min(b, s0 + sub)
                    if hi > lo:
                        sub_rows.setdefault(s0, np.zeros(p.shape[0]))
                        sub_rows[s0] += p[:, lo - a:hi - a].sum(axis=1) / sub
        if sig_parts:
            # chunks start on block boundaries and are contiguous, so the parts concatenate
            a2 = sig_parts[0][0]
            sig = np.concatenate([s_ for _, s_ in sig_parts])
            fl = sig > threshold
            g = fl.copy()
            for s in range(1, guard_bins + 1):
                g[s:] |= fl[:-s]
                g[:-s] |= fl[s:]
            det_flags[det] = (a2, g)
        if glitch_z is not None and sub_rows and ts_det is not None:
            keys = sorted(k for k in sub_rows if k >= k_lo and k + sub <= k_hi)
            if keys:
                z = _glitch_z(np.stack([sub_rows[k] for k in keys], axis=1), int(glitch_window))
                for jt, jk in zip(*np.nonzero(z > glitch_z)):
                    t0 = float(ts_det[jt])
                    out.append(LineMask(det, keys[jk] / T, (keys[jk] + sub) / T, t0 + 1.0, t0 + T - 1.0))
    for det, (a2, g) in det_flags.items():
        for i, j in flag_runs(g):
            if single_detector_only and _coincident(det_flags, det, a2 + i, a2 + j, coincidence_bins):
                continue
            out.append(LineMask(det, (a2 + i - 0.25) / T, (a2 + j + 0.25) / T))
    return _merge_static(out)


def _coincident(det_flags, det, k_a, k_b, pad):
    for other, (b2, h) in det_flags.items():
        if other == det:
            continue
        lo, hi = max(0, k_a - pad - b2), min(h.size, k_b + pad + 1 - b2)
        if hi > lo and h[lo:hi].any():
            return True
    return False


def _merge_static(masks: list[LineMask]) -> list[LineMask]:
    """Merge touching static masks of the same detector (runs split at chunk edges)."""
    stat = sorted((m for m in masks if m.t_lo == 0 and m.t_hi == 0), key=lambda m: (m.detector, m.f_lo))
    rest = [m for m in masks if not (m.t_lo == 0 and m.t_hi == 0)]
    merged: list[LineMask] = []
    for m in stat:
        if merged and merged[-1].detector == m.detector and m.f_lo <= merged[-1].f_hi + 1e-9:
            last = merged.pop()
            merged.append(LineMask(m.detector, last.f_lo, max(last.f_hi, m.f_hi)))
        else:
            merged.append(m)
    return merged + rest
