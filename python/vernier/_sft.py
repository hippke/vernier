# SPDX-License-Identifier: GPL-3.0-or-later
"""Internal LAL SFT v2/v3 header scanner, writer, and ASD estimator.

Matches the binary layout of ``src/prep/sft_v3.c`` and ``src/prep/hash.c``
(LIGO-T040164 v2 / LALSuite 7 v3, little-endian, 48-byte header).
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import os
from pathlib import Path
import struct
from typing import Iterable, Sequence

import numpy as np

SFT_HEADER_BYTES = 48
_SFT_HDR_STRUCT = struct.Struct("<diidiiQ2sHi")
_LN2 = math.log(2.0)

# Precomputed ISO-3309 / LAL CRC-64 table (polynomial 0xD800000000000000, matching src/prep/hash.c).
_CRC64_TAB: tuple[int, ...] = tuple(
    (lambda i: (
        (lambda part: (
            part := (part >> 1) ^ 0xD800000000000000 if (part & 1) else (part >> 1),
            part := (part >> 1) ^ 0xD800000000000000 if (part & 1) else (part >> 1),
            part := (part >> 1) ^ 0xD800000000000000 if (part & 1) else (part >> 1),
            part := (part >> 1) ^ 0xD800000000000000 if (part & 1) else (part >> 1),
            part := (part >> 1) ^ 0xD800000000000000 if (part & 1) else (part >> 1),
            part := (part >> 1) ^ 0xD800000000000000 if (part & 1) else (part >> 1),
            part := (part >> 1) ^ 0xD800000000000000 if (part & 1) else (part >> 1),
            part := (part >> 1) ^ 0xD800000000000000 if (part & 1) else (part >> 1),
        )[-1])(i)
    ))(idx)
    for idx in range(256)
)


@dataclass(frozen=True)
class SFTHeader:
    """Metadata of a single SFT block inside an SFT v2/v3 file."""

    path: str
    offset: int
    detector: str
    t_start: float
    T_sft: float
    k0: int
    n_bins: int
    comment_len: int
    crc: int
    version: float

    @property
    def data_offset(self) -> int:
        return self.offset + SFT_HEADER_BYTES + self.comment_len

    @property
    def f_lo(self) -> float:
        return self.k0 / self.T_sft

    @property
    def f_hi(self) -> float:
        return (self.k0 + self.n_bins) / self.T_sft


def crc64_sft(data: bytes | bytearray | memoryview, crc: int = 0xFFFFFFFFFFFFFFFF) -> int:
    """Compute LAL SFT CRC-64 matching ``vn__crc64`` in ``src/prep/hash.c``."""
    tab = _CRC64_TAB
    for b in data:
        crc = tab[(crc ^ b) & 0xFF] ^ (crc >> 8)
    return crc


def scan_sft_files(paths: Sequence[str | os.PathLike[str]]) -> list[SFTHeader]:
    """Scan one or more LAL SFT v2/v3 files and return all block headers.

    Validates block headers and file lengths identically to ``vn__sft_scan``.
    """
    if not paths:
        raise ValueError("paths must contain at least one SFT file")
    entries: list[SFTHeader] = []
    for raw_path in paths:
        p = Path(raw_path)
        if not p.is_file():
            raise FileNotFoundError(f"SFT file not found: {p}")
        size = p.stat().st_size
        if size < SFT_HEADER_BYTES:
            raise ValueError(f"SFT file {p} is too small ({size} bytes)")
        off = 0
        p_str = str(p)
        with p.open("rb") as fh:
            while off < size:
                if off + SFT_HEADER_BYTES > size:
                    raise ValueError(f"truncated SFT header in {p} at offset {off}")
                fh.seek(off)
                raw = fh.read(SFT_HEADER_BYTES)
                if len(raw) != SFT_HEADER_BYTES:
                    raise ValueError(f"short read on SFT header in {p} at offset {off}")
                ver, sec, nsec, tb, k0, nbins, crc, det_b, _ws, clen = _SFT_HDR_STRUCT.unpack(raw)
                if ver not in (2.0, 3.0):
                    raise ValueError(f"unsupported SFT version {ver!r} in {p} at offset {off} (expected 2 or 3)")
                if not (tb > 0.0 and math.isfinite(tb)) or nbins <= 0 or k0 < 0 or clen < 0 or not (0 <= nsec < 10**9):
                    raise ValueError(f"invalid SFT header fields in {p} at offset {off}")
                block_end = off + SFT_HEADER_BYTES + clen + 8 * nbins
                if block_end > size:
                    raise ValueError(f"truncated SFT block in {p} at offset {off}")
                try:
                    det = det_b.decode("ascii")
                except UnicodeDecodeError as exc:
                    raise ValueError(f"invalid detector code in {p} at offset {off}") from exc
                entries.append(
                    SFTHeader(
                        path=p_str,
                        offset=off,
                        detector=det,
                        t_start=float(sec) + 1e-9 * float(nsec),
                        T_sft=float(tb),
                        k0=int(k0),
                        n_bins=int(nbins),
                        comment_len=int(clen),
                        crc=int(crc),
                        version=float(ver),
                    )
                )
                off = block_end
    return entries


def write_sft_v3(
    path: str | os.PathLike[str],
    detector: str,
    t_start: Sequence[float] | np.ndarray,
    T_sft: float,
    k0: int,
    bins: np.ndarray,
    comment: str = "",
) -> Path:
    """Write a merged LAL SFT v3 file readable by Vernier's native C reader.

    Parameters
    ----------
    path : path-like
        Output ``.sft`` file path.
    detector : str
        Two-character detector code (e.g., ``"H1"``, ``"L1"``).
    t_start : array_like of float
        Sorted GPS start times of each SFT in seconds, shape ``(n_sft,)``.
    T_sft : float
        Duration of each SFT in seconds.
    k0 : int
        First frequency bin index (``f_lo = k0 / T_sft``).
    bins : ndarray of complex64
        Complex SFT Fourier coefficients, shape ``(n_sft, n_bins)``.
    comment : str, optional
        Optional ASCII comment stored in each block header.
    """
    if len(detector) != 2 or not detector.isascii():
        raise ValueError(f"detector must be a 2-character ASCII code, got {detector!r}")
    ts = np.asarray(t_start, dtype=np.float64)
    arr = np.ascontiguousarray(bins, dtype="<c8")
    if arr.ndim != 2 or ts.ndim != 1 or arr.shape[0] != ts.shape[0]:
        raise ValueError(f"bins shape {arr.shape} does not match t_start shape {ts.shape}")
    if arr.shape[0] == 0 or arr.shape[1] == 0:
        raise ValueError("cannot write an empty SFT file")
    out_path = Path(path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    det_bytes = detector.encode("ascii")
    comment_bytes = comment.encode("ascii")
    if comment_bytes and not comment_bytes.endswith(b"\0"):
        comment_bytes += b"\0"
    # Pad comment to 8-byte boundary per LAL SFT v3 convention.
    pad = (-len(comment_bytes)) % 8
    comment_bytes += b"\0" * pad
    clen = len(comment_bytes)
    nbins = int(arr.shape[1])

    with out_path.open("wb") as fh:
        for i in range(arr.shape[0]):
            t = float(ts[i])
            sec = int(math.floor(t))
            nsec = int(round((t - sec) * 1e9))
            if nsec >= 10**9:
                sec += 1
                nsec -= 10**9
            payload = arr[i].tobytes()
            hdr_zero = _SFT_HDR_STRUCT.pack(3.0, sec, nsec, float(T_sft), int(k0), nbins, 0, det_bytes, 0, clen)
            crc = crc64_sft(hdr_zero)
            if clen:
                crc = crc64_sft(comment_bytes, crc)
            crc = crc64_sft(payload, crc)
            hdr = _SFT_HDR_STRUCT.pack(3.0, sec, nsec, float(T_sft), int(k0), nbins, crc, det_bytes, 0, clen)
            fh.write(hdr)
            if clen:
                fh.write(comment_bytes)
            fh.write(payload)
    return out_path


def _subband_edges(f_lo: float, f_hi: float, width_hz: float) -> tuple[np.ndarray, np.ndarray]:
    if not (width_hz > 0.0 and math.isfinite(width_hz)):
        raise ValueError(f"width_hz must be positive and finite, got {width_hz!r}")
    if not (f_hi > f_lo):
        raise ValueError(f"f_hi ({f_hi}) must exceed f_lo ({f_lo})")
    span = f_hi - f_lo
    n = max(1, int(math.ceil(span / width_hz - 1e-12)))
    lo = f_lo + np.arange(n, dtype=np.float64) * width_hz
    hi = np.minimum(f_hi, lo + width_hz)
    return lo, hi


def _harmonic_mean_psd(per_det_sn: dict[str, np.ndarray], detectors: Sequence[str]) -> np.ndarray:
    """Compute harmonic mean S_n across detectors per sub-band (N / sum(1/S_n_X))."""
    n_sub = len(next(iter(per_det_sn.values())))
    out = np.full(n_sub, np.nan, dtype=np.float64)
    for i in range(n_sub):
        inv_sum = 0.0
        count = 0
        for det in detectors:
            val = float(per_det_sn[det][i])
            if math.isfinite(val) and val > 0.0:
                inv_sum += 1.0 / val
                count += 1
        if count > 0 and inv_sum > 0.0:
            out[i] = count / inv_sum
    return out


def estimate_sft_asd(
    headers_by_det: dict[str, list[SFTHeader]],
    detectors: Sequence[str],
    f_lo: float,
    f_hi: float,
    *,
    width_hz: float = 1.0,
    max_sfts: int = 160,
    masks: Iterable[tuple[str, float, float, float, float]] = (),
) -> tuple[np.ndarray, np.ndarray, np.ndarray, dict[str, np.ndarray]]:
    """Estimate per-sub-band harmonic-mean ASD ``sqrt(S_n)`` from SFT files.

    Uses the LAL median power bias ``median(|X|^2) = ln(2) * T_sft * S_n / 2``.
    """
    lo_arr, hi_arr = _subband_edges(f_lo, f_hi, width_hz)
    n_sub = lo_arr.size
    mask_list = list(masks)
    per_det_sn: dict[str, np.ndarray] = {}

    for det in detectors:
        hdrs = headers_by_det.get(det, [])
        sn_det = np.full(n_sub, np.nan, dtype=np.float64)
        if not hdrs:
            per_det_sn[det] = sn_det
            continue
        step = max(1, len(hdrs) // max(1, int(max_sfts)))
        sel = hdrs[::step][: max(1, int(max_sfts))]
        T_sft = sel[0].T_sft
        sub_pows: list[list[float]] = [[] for _ in range(n_sub)]
        det_masks = [(mlo, mhi, tlo, thi) for (mdet, mlo, mhi, tlo, thi) in mask_list if mdet == det]

        by_path: dict[str, list[SFTHeader]] = {}
        for h in sel:
            by_path.setdefault(h.path, []).append(h)

        for p_str, path_hdrs in by_path.items():
            with open(p_str, "rb") as fh:
                for h in path_hdrs:
                    k_req_lo = max(h.k0, int(math.floor(f_lo * T_sft)))
                    k_req_hi = min(h.k0 + h.n_bins, int(math.ceil(f_hi * T_sft)) + 1)
                    if k_req_hi <= k_req_lo:
                        continue
                    fh.seek(h.data_offset + 8 * (k_req_lo - h.k0))
                    raw = np.frombuffer(fh.read(8 * (k_req_hi - k_req_lo)), dtype="<c8")
                    p2 = raw.real.astype(np.float64) ** 2 + raw.imag.astype(np.float64) ** 2
                    if det_masks:
                        freqs = (k_req_lo + np.arange(raw.size, dtype=np.float64)) / T_sft
                        keep = np.ones(raw.size, dtype=bool)
                        for mlo, mhi, tlo, thi in det_masks:
                            if (tlo == 0.0 and thi == 0.0) or (h.t_start < thi and h.t_start + T_sft > tlo):
                                keep &= ~((freqs >= mlo) & (freqs <= mhi))
                    else:
                        keep = None
                    for i in range(n_sub):
                        ia = max(0, int(round(lo_arr[i] * T_sft)) - k_req_lo)
                        ib = min(raw.size, int(round(hi_arr[i] * T_sft)) - k_req_lo)
                        if ib <= ia:
                            continue
                        seg = p2[ia:ib] if keep is None else p2[ia:ib][keep[ia:ib]]
                        if seg.size > 0:
                            sub_pows[i].append(float(np.median(seg)))
        for i in range(n_sub):
            if sub_pows[i]:
                sn_det[i] = 2.0 * float(np.median(sub_pows[i])) / (T_sft * _LN2)
        per_det_sn[det] = sn_det

    sn_harm = _harmonic_mean_psd(per_det_sn, detectors)
    return lo_arr, hi_arr, np.sqrt(sn_harm), {d: np.sqrt(v) for d, v in per_det_sn.items()}


def estimate_array_asd(
    arrays_by_det: dict[str, dict],
    detectors: Sequence[str],
    f_lo: float,
    f_hi: float,
    *,
    width_hz: float = 1.0,
    max_sfts: int = 160,
    masks: Iterable[tuple[str, float, float, float, float]] = (),
) -> tuple[np.ndarray, np.ndarray, np.ndarray, dict[str, np.ndarray]]:
    """Estimate per-sub-band harmonic-mean ASD ``sqrt(S_n)`` from in-memory SFT arrays."""
    lo_arr, hi_arr = _subband_edges(f_lo, f_hi, width_hz)
    n_sub = lo_arr.size
    mask_list = list(masks)
    per_det_sn: dict[str, np.ndarray] = {}

    for det in detectors:
        blk = arrays_by_det[det]
        T_sft = float(blk["T_sft"])
        k0 = int(blk["k0"])
        bins = np.asarray(blk["bins"])
        ts = np.asarray(blk["t_start"], dtype=np.float64)
        n_sft, n_bins = bins.shape
        step = max(1, n_sft // max(1, int(max_sfts)))
        sel_idx = range(0, n_sft, step)[: max(1, int(max_sfts))]
        det_masks = [(mlo, mhi, tlo, thi) for (mdet, mlo, mhi, tlo, thi) in mask_list if mdet == det]
        freqs = (k0 + np.arange(n_bins, dtype=np.float64)) / T_sft
        sub_pows: list[list[float]] = [[] for _ in range(n_sub)]

        for s_i in sel_idx:
            row = bins[s_i]
            p2 = row.real.astype(np.float64) ** 2 + row.imag.astype(np.float64) ** 2
            if det_masks:
                keep = np.ones(n_bins, dtype=bool)
                t_i = float(ts[s_i])
                for mlo, mhi, tlo, thi in det_masks:
                    if (tlo == 0.0 and thi == 0.0) or (t_i < thi and t_i + T_sft > tlo):
                        keep &= ~((freqs >= mlo) & (freqs <= mhi))
            else:
                keep = None
            for i in range(n_sub):
                ia = max(0, int(round(lo_arr[i] * T_sft)) - k0)
                ib = min(n_bins, int(round(hi_arr[i] * T_sft)) - k0)
                if ib <= ia:
                    continue
                seg = p2[ia:ib] if keep is None else p2[ia:ib][keep[ia:ib]]
                if seg.size > 0:
                    sub_pows[i].append(float(np.median(seg)))
        sn_det = np.full(n_sub, np.nan, dtype=np.float64)
        for i in range(n_sub):
            if sub_pows[i]:
                sn_det[i] = 2.0 * float(np.median(sub_pows[i])) / (T_sft * _LN2)
        per_det_sn[det] = sn_det

    sn_harm = _harmonic_mean_psd(per_det_sn, detectors)
    return lo_arr, hi_arr, np.sqrt(sn_harm), {d: np.sqrt(v) for d, v in per_det_sn.items()}
