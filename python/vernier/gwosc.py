# SPDX-License-Identifier: GPL-3.0-or-later
"""Fetch public gravitational-wave strain data from GWOSC and build Vernier SFT datasets.

Requires the optional ``gwosc`` extra (``pip install "vernier[gwosc]"``, providing
``requests`` and ``h5py``).  Downloads are streamed, resumable, and cached outside
the working repository (default ``~/.cache/vernier/gwosc`` or ``$VERNIER_CACHE/gwosc``).
"""
from __future__ import annotations

import ast
import csv
from html.parser import HTMLParser
import io
import json
import math
import os
from pathlib import Path
import re
from typing import Any, Mapping, Sequence

import numpy as np
from scipy import signal as _scipy_signal

from ._data import Data, LineMask
from ._sft import write_sft_v3

GWOSC_BASE_URL = "https://gwosc.org"

# Default science-segment flag per observing run (falls back to "DATA" if unavailable).
_DEFAULT_DQ_FLAGS: dict[str, tuple[str, ...]] = {
    "O4c": ("CW_CAT1", "DATA"),
    "O4b": ("CW_CAT1", "DATA"),
    "O4a": ("CW_CAT1", "DATA"),
    "O3b": ("CW_CAT1", "DATA"),
    "O3a": ("CW_CAT1", "DATA"),
    "O3GK": ("DATA",),
    "O2": ("CW_CAT1", "DATA"),
    "O1": ("CW_CAT1", "DATA"),
    "S6": ("DATA",),
    "S5": ("DATA",),
}

# Public LVK/DCC instrumental spectral-line CSV URLs per observing run and detector.
PUBLIC_LINE_LIST_URLS: dict[str, dict[str, str]] = {
    "O4a": {
        "H1": "https://dcc.ligo.org/public/0194/T2400204/002/O4aH1lines_v2.csv",
        "L1": "https://dcc.ligo.org/public/0194/T2400204/002/O4aL1lines_v2.csv",
    },
    "O3a": {
        "H1": "https://dcc.ligo.org/public/0176/T2100200/002/O3H1lines_gated_v1_7.csv",
        "L1": "https://dcc.ligo.org/public/0176/T2100200/002/O3L1lines_gated_v1_7.csv",
    },
    "O3b": {
        "H1": "https://dcc.ligo.org/public/0176/T2100200/002/O3H1lines_gated_v1_7.csv",
        "L1": "https://dcc.ligo.org/public/0176/T2100200/002/O3L1lines_gated_v1_7.csv",
    },
}

# Public LVK/DCC CW hardware-injection parameter tables.
PUBLIC_HW_INJECTION_URLS: dict[str, str] = {
    "O4a": "https://dcc.ligo.org/public/0200/T2500198/003/O4_injection_params.html",
    "O4b": "https://dcc.ligo.org/public/0200/T2500198/003/O4_injection_params.html",
    "O4c": "https://dcc.ligo.org/public/0200/T2500198/003/O4_injection_params.html",
}


def _require_requests() -> Any:
    try:
        import requests
    except ImportError as exc:
        raise ImportError(
            "vernier.gwosc requires 'requests'; install the optional extra with: pip install 'vernier[gwosc]'"
        ) from exc
    return requests


def _require_h5py() -> Any:
    try:
        import h5py
    except ImportError as exc:
        raise ImportError(
            "vernier.gwosc requires 'h5py'; install the optional extra with: pip install 'vernier[gwosc]'"
        ) from exc
    return h5py


def default_cache_dir(cache: str | os.PathLike[str] | None = None) -> Path:
    """Resolve the cache directory for GWOSC downloads (outside the repository)."""
    if cache is not None:
        return Path(cache).expanduser()
    env = os.environ.get("VERNIER_CACHE")
    if env:
        return Path(env).expanduser() / "gwosc"
    return Path.home() / ".cache" / "vernier" / "gwosc"


def resolve_dataset_name(run: str, sample_rate: int = 4096) -> str:
    """Map a GWOSC observing run name and sample rate to a GWOSC dataset identifier.

    Parameters
    ----------
    run : str
        Observing run name (e.g., ``"O4a"``, ``"O3a"``, ``"O3b"``, ``"O2"``, ``"O1"``)
        or an explicit GWOSC dataset name (e.g., ``"O4a_4KHZ_R1"``).
    sample_rate : int, default 4096
        Sampling frequency in Hz (``4096`` or ``16384``).

    Returns
    -------
    str
        GWOSC dataset identifier such as ``"O4a_4KHZ_R1"``.
    """
    r = str(run).strip()
    if not r:
        raise ValueError("run must be a non-empty string")
    if "KHZ" in r.upper():
        return r
    if sample_rate not in (4096, 16384):
        raise ValueError(f"sample_rate must be 4096 or 16384 Hz, got {sample_rate!r}")
    khz = sample_rate // 1024
    return f"{r}_{khz}KHZ_R1"


def _run_prefix(run: str) -> str:
    r = str(run).strip()
    if "_" in r and "KHZ" in r.upper():
        return r.split("_", 1)[0]
    return r


def _http_get_text(
    url: str,
    *,
    cache_path: Path | None = None,
    session: Any | None = None,
    timeout: float = 60.0,
) -> str:
    if cache_path is not None and cache_path.is_file():
        return cache_path.read_text(encoding="utf-8")
    sess = session if session is not None else _require_requests()
    resp = sess.get(url, timeout=timeout)
    resp.raise_for_status()
    text = resp.text
    if cache_path is not None:
        cache_path.parent.mkdir(parents=True, exist_ok=True)
        tmp = cache_path.with_suffix(cache_path.suffix + ".part")
        tmp.write_text(text, encoding="utf-8")
        tmp.replace(cache_path)
    return text


def _download_file(
    url: str,
    dest: Path,
    *,
    session: Any | None = None,
    timeout: float = 120.0,
    chunk_size: int = 1 << 20,
) -> Path:
    """Download ``url`` to ``dest`` using streaming I/O with HTTP Range resume."""
    if dest.is_file() and dest.stat().st_size > 0:
        return dest
    dest.parent.mkdir(parents=True, exist_ok=True)
    part = dest.with_suffix(dest.suffix + ".part")
    existing = part.stat().st_size if part.is_file() else 0
    headers: dict[str, str] = {}
    if existing > 0:
        headers["Range"] = f"bytes={existing}-"

    sess = session if session is not None else _require_requests()
    with sess.get(url, headers=headers, stream=True, timeout=timeout) as resp:
        if resp.status_code == 416 and existing > 0:
            # Already fully downloaded on disk as .part
            part.replace(dest)
            return dest
        resp.raise_for_status()
        mode = "ab" if (existing > 0 and resp.status_code == 206) else "wb"
        with part.open(mode) as fh:
            for chunk in resp.iter_content(chunk_size=chunk_size):
                if chunk:
                    fh.write(chunk)
    part.replace(dest)
    return dest


def fetch_segments(
    detector: str,
    gps_start: float,
    gps_end: float,
    *,
    run: str = "O4a",
    sample_rate: int = 4096,
    flag: str | None = None,
    cache: str | os.PathLike[str] | None = None,
    session: Any | None = None,
    timeout: float = 60.0,
) -> list[tuple[int, int]]:
    """Query GWOSC science/data-quality segments overlapping ``[gps_start, gps_end]``.

    Parameters
    ----------
    detector : str
        Two-character detector code (e.g., ``"H1"``, ``"L1"``, ``"V1"``).
    gps_start, gps_end : float
        GPS interval endpoints in seconds (``gps_end > gps_start``).
    run : str, default "O4a"
        GWOSC observing run or dataset identifier.
    sample_rate : int, default 4096
        Sampling frequency in Hz (``4096`` or ``16384``).
    flag : str, optional
        Data-quality flag (e.g., ``"CW_CAT1"``, ``"DATA"``). When ``None``,
        tries the run's default continuous-wave flag (``"CW_CAT1"``) and falls
        back to ``"DATA"``.
    cache : path-like, optional
        Cache directory for segment metadata JSON files.
    session : requests.Session, optional
        Optional HTTP session (also useful for mocking in unit tests).
    timeout : float, default 60.0
        HTTP request timeout in seconds.

    Returns
    -------
    list of (int, int)
        Sorted, merged ``(start_gps, end_gps)`` segments clipped to ``[gps_start, gps_end]``.
    """
    t0 = int(math.floor(float(gps_start)))
    t1 = int(math.ceil(float(gps_end)))
    if t1 <= t0:
        raise ValueError(f"gps_end ({gps_end}) must exceed gps_start ({gps_start})")
    det = str(detector).strip().upper()
    dataset = resolve_dataset_name(run, sample_rate)
    run_key = _run_prefix(run)
    flags = (flag,) if flag is not None else _DEFAULT_DQ_FLAGS.get(run_key, ("CW_CAT1", "DATA"))
    cache_root = default_cache_dir(cache) / "meta"

    last_exc: Exception | None = None
    dur = t1 - t0
    # Check local cache first so a cached fallback flag requires zero network calls.
    ordered_flags = sorted(
        flags,
        key=lambda f: 0 if (cache_root / f"seg_{dataset}_{det}_{f}_{t0}_{t1}.json").is_file() else 1,
    )
    for flg in ordered_flags:
        url = f"{GWOSC_BASE_URL}/timeline/segments/json/{dataset}/{det}_{flg}/{t0}/{dur}/"
        cpath = cache_root / f"seg_{dataset}_{det}_{flg}_{t0}_{t1}.json"
        try:
            raw_text = _http_get_text(url, cache_path=cpath, session=session, timeout=timeout)
            payload = json.loads(raw_text)
        except Exception as exc:
            last_exc = exc
            continue
        segs_raw = payload.get("segments")
        if segs_raw is None:
            continue
        clipped: list[tuple[int, int]] = []
        for s_lo, s_hi in segs_raw:
            a = max(t0, int(s_lo))
            b = min(t1, int(s_hi))
            if b > a:
                clipped.append((a, b))
        clipped.sort()
        # Merge adjacent/overlapping intervals
        merged: list[tuple[int, int]] = []
        for a, b in clipped:
            if merged and a <= merged[-1][1]:
                merged[-1] = (merged[-1][0], max(merged[-1][1], b))
            else:
                merged.append((a, b))
        return merged

    if last_exc is not None:
        raise RuntimeError(
            f"failed to query GWOSC segments for {dataset} {det} flags={flags}: {last_exc}"
        ) from last_exc
    return []


def find_strain_files(
    detector: str,
    gps_start: float,
    gps_end: float,
    *,
    run: str = "O4a",
    sample_rate: int = 4096,
    cache: str | os.PathLike[str] | None = None,
    session: Any | None = None,
    timeout: float = 60.0,
) -> list[dict[str, Any]]:
    """Query GWOSC for public HDF5 strain file URLs overlapping ``[gps_start, gps_end]``.

    Returns
    -------
    list of dict
        Sorted entries with keys ``"gps_start"``, ``"duration"``, ``"sampling_rate"``,
        ``"detector"``, and ``"url"``.
    """
    t0 = int(math.floor(float(gps_start)))
    t1 = int(math.ceil(float(gps_end)))
    if t1 <= t0:
        raise ValueError(f"gps_end ({gps_end}) must exceed gps_start ({gps_start})")
    det = str(detector).strip().upper()
    dataset = resolve_dataset_name(run, sample_rate)
    cache_root = default_cache_dir(cache) / "meta"

    url = f"{GWOSC_BASE_URL}/archive/links/{dataset}/{det}/{t0}/{t1}/json/"
    cpath = cache_root / f"links_{dataset}_{det}_{t0}_{t1}.json"
    raw_text = _http_get_text(url, cache_path=cpath, session=session, timeout=timeout)
    payload = json.loads(raw_text)

    out: list[dict[str, Any]] = []
    seen_urls: set[str] = set()
    for item in payload.get("strain", ()):
        if str(item.get("format", "")).lower() != "hdf5":
            continue
        f_url = str(item["url"])
        if f_url in seen_urls:
            continue
        seen_urls.add(f_url)
        f_start = int(item["GPSstart"])
        f_dur = int(item.get("duration", 4096))
        if f_start + f_dur <= t0 or f_start >= t1:
            continue
        out.append(
            {
                "gps_start": f_start,
                "duration": f_dur,
                "sampling_rate": int(item.get("sampling_rate", sample_rate)),
                "detector": str(item.get("detector", det)),
                "url": f_url,
            }
        )
    out.sort(key=lambda x: x["gps_start"])
    return out


def _parse_segment_list(seg_text: str) -> list[tuple[float, float]]:
    s = seg_text.strip()
    if not s or s in ("*", "[*]", "[]"):
        return []
    try:
        parsed = ast.literal_eval(s)
    except Exception:
        return []
    out: list[tuple[float, float]] = []
    if isinstance(parsed, (list, tuple)):
        for elem in parsed:
            if isinstance(elem, (list, tuple)) and len(elem) == 2:
                try:
                    a, b = float(elem[0]), float(elem[1])
                except (TypeError, ValueError):
                    continue
                if b > a:
                    out.append((a, b))
    return out


def parse_line_list_csv(
    text: str,
    detector: str,
    *,
    band: tuple[float, float] | None = None,
    gps_range: tuple[float, float] | None = None,
) -> list[LineMask]:
    """Parse an LVK/GWOSC instrumental lines-and-combs CSV into :class:`LineMask` objects.

    Supports the standard LVK format with line types ``0`` (single line), ``1`` (comb with
    constant tooth width), ``2`` (comb with harmonic-scaling width), and ``3`` (frequency band),
    including optional time-segment lists.

    Parameters
    ----------
    text : str
        Raw CSV text (comment lines starting with ``#`` and header row are skipped).
    detector : str
        Two-character detector code (e.g., ``"H1"``, ``"L1"``).
    band : tuple of (float, float), optional
        Keep only masks overlapping ``[f_lo, f_hi]`` Hz.
    gps_range : tuple of (float, float), optional
        Keep only masks active during ``[gps_start, gps_end]``.

    Returns
    -------
    list of LineMask
        Parsed static and time-limited :class:`LineMask` instances.
    """
    det = str(detector).strip().upper()
    lines_clean = [ln for ln in text.splitlines() if ln.strip() and not ln.lstrip().startswith("#")]
    if not lines_clean:
        return []

    reader = csv.reader(io.StringIO("\n".join(lines_clean)))
    masks: list[LineMask] = []
    for row in reader:
        if len(row) < 7:
            continue
        try:
            freq_or_sp = float(row[0].strip())
            ltype = int(float(row[1].strip()))
            offset = float(row[2].strip())
            h_first = int(float(row[3].strip()))
            h_last = int(float(row[4].strip()))
            w_left = float(row[5].strip())
            w_right = float(row[6].strip())
        except ValueError:
            # Skip header row
            continue

        segs = _parse_segment_list(row[8]) if len(row) >= 9 else []
        if gps_range is not None and segs:
            g0, g1 = float(gps_range[0]), float(gps_range[1])
            segs = [(a, b) for (a, b) in segs if b > g0 and a < g1]
            if not segs:
                continue

        intervals: list[tuple[float, float]] = []
        if ltype in (0, 3):
            f_c = freq_or_sp + offset
            f_lo = max(0.0, f_c - abs(w_left))
            f_hi = max(f_lo, f_c + abs(w_right))
            intervals.append((f_lo, f_hi))
        elif ltype in (1, 2):
            if h_last < h_first or freq_or_sp <= 0.0:
                continue
            # Restrict harmonic iteration if band is provided to avoid huge loops
            k_lo, k_hi = h_first, h_last
            if band is not None:
                b_lo, b_hi = float(band[0]), float(band[1])
                pad_w = max(abs(w_left), abs(w_right)) * (h_last if ltype == 2 else 1)
                k_lo = max(h_first, int(math.floor((b_lo - offset - pad_w) / freq_or_sp)))
                k_hi = min(h_last, int(math.ceil((b_hi - offset + pad_w) / freq_or_sp)))
            for k in range(k_lo, k_hi + 1):
                f_c = offset + k * freq_or_sp
                scale = float(k) if ltype == 2 else 1.0
                f_lo = max(0.0, f_c - abs(w_left) * scale)
                f_hi = max(f_lo, f_c + abs(w_right) * scale)
                intervals.append((f_lo, f_hi))
        else:
            continue

        for f_lo, f_hi in intervals:
            if band is not None and (f_hi < float(band[0]) or f_lo > float(band[1])):
                continue
            if segs:
                for t_lo, t_hi in segs:
                    masks.append(LineMask(det, f_lo, f_hi, t_lo=t_lo, t_hi=t_hi))
            else:
                masks.append(LineMask(det, f_lo, f_hi))

    # Merge overlapping static masks per detector for compactness
    static = sorted((m for m in masks if m.t_lo == 0.0 and m.t_hi == 0.0), key=lambda m: (m.f_lo, m.f_hi))
    timelim = [m for m in masks if not (m.t_lo == 0.0 and m.t_hi == 0.0)]
    merged_static: list[LineMask] = []
    for m in static:
        if merged_static and m.f_lo <= merged_static[-1].f_hi:
            prev = merged_static[-1]
            merged_static[-1] = LineMask(det, prev.f_lo, max(prev.f_hi, m.f_hi))
        else:
            merged_static.append(m)
    return merged_static + timelim


def fetch_line_masks(
    detectors: Sequence[str] | str,
    *,
    run: str = "O4a",
    band: tuple[float, float] | None = None,
    gps_range: tuple[float, float] | None = None,
    cache: str | os.PathLike[str] | None = None,
    session: Any | None = None,
    timeout: float = 60.0,
) -> list[LineMask]:
    """Download and parse public LVK instrumental line lists into :class:`LineMask` objects.

    Returns an empty list for runs or detectors that do not publish a public CSV line list.
    """
    det_list = [detectors] if isinstance(detectors, str) else list(detectors)
    run_key = _run_prefix(run)
    url_map = PUBLIC_LINE_LIST_URLS.get(run_key, {})
    cache_root = default_cache_dir(cache) / "lines"

    all_masks: list[LineMask] = []
    for det in det_list:
        d = str(det).strip().upper()
        url = url_map.get(d)
        if not url:
            continue
        fname = url.rsplit("/", 1)[-1]
        cpath = cache_root / f"{run_key}_{d}_{fname}"
        text = _http_get_text(url, cache_path=cpath, session=session, timeout=timeout)
        all_masks.extend(parse_line_list_csv(text, d, band=band, gps_range=gps_range))
    return all_masks


class _HTMLTableParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__()
        self.rows: list[list[str]] = []
        self._cur_row: list[str] | None = None
        self._cur_cell: list[str] | None = None

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        t = tag.lower()
        if t == "tr":
            self._cur_row = []
        elif t in ("td", "th") and self._cur_row is not None:
            self._cur_cell = []

    def handle_endtag(self, tag: str) -> None:
        t = tag.lower()
        if t in ("td", "th") and self._cur_cell is not None and self._cur_row is not None:
            self._cur_row.append("".join(self._cur_cell).strip())
            self._cur_cell = None
        elif t == "tr" and self._cur_row is not None:
            if self._cur_row:
                self.rows.append(self._cur_row)
            self._cur_row = None

    def handle_data(self, data: str) -> None:
        if self._cur_cell is not None:
            self._cur_cell.append(data)


def parse_hardware_injections_html(html_text: str) -> list[dict[str, Any]]:
    """Parse the public LIGO DCC CW hardware-injection HTML parameter table."""
    parser = _HTMLTableParser()
    parser.feed(html_text)
    out: list[dict[str, Any]] = []
    for row in parser.rows:
        if len(row) < 18:
            continue
        try:
            pid = int(row[0])
            ref_gps = float(row[1])
            f0_ref = float(row[2])
            fdot = float(row[3])
            f0_start = float(row[4])
            f0_stop = float(row[5])
            h0 = float(row[8])
            iota = float(row[11])
            psi = float(row[12])
            phi0_gw = float(row[13])
            dec = float(row[15])
            ra = float(row[16])
            binary = str(row[17]).strip().upper() == "YES"
        except (ValueError, IndexError):
            continue
        out.append(
            {
                "id": pid,
                "name": f"Pulsar {pid}",
                "ref_gps": ref_gps,
                "f0_ref": f0_ref,
                "fd": fdot,
                "f0_start": f0_start,
                "f0_stop": f0_stop,
                "h0": h0,
                "iota": iota,
                "cosi": math.cos(iota),
                "psi": psi,
                "phi0": phi0_gw,
                "ra": ra,
                "dec": dec,
                "binary": binary,
            }
        )
    return out


def fetch_hardware_injections(
    run: str = "O4a",
    *,
    cache: str | os.PathLike[str] | None = None,
    session: Any | None = None,
    timeout: float = 60.0,
) -> list[dict[str, Any]]:
    """Fetch and parse the public LVK continuous-wave hardware-injection parameter list."""
    run_key = _run_prefix(run)
    url = PUBLIC_HW_INJECTION_URLS.get(run_key)
    if not url:
        return []
    cpath = default_cache_dir(cache) / "meta" / f"{run_key}_hw_injections.html"
    text = _http_get_text(url, cache_path=cpath, session=session, timeout=timeout)
    return parse_hardware_injections_html(text)


def _compute_gate_weights(
    strain: np.ndarray,
    fs: float,
    *,
    gate_sigma: float = 10.0,
    pad_s: float = 0.5,
    taper_s: float = 0.5,
) -> tuple[np.ndarray, float]:
    """Compute smooth inverse-Tukey self-gating weights suppressing loud transient glitches.

    Uses coarse frequency-domain whitening (median spectral normalisation across
    2 Hz blocks with narrow-line clipping) so seismic noise, power mains, and
    calibration lines do not mask short broadband detector glitches.
    """
    n = strain.size
    if n == 0:
        return np.zeros(0, dtype=np.float64), 1.0
    bad = ~np.isfinite(strain)
    if np.all(bad):
        return np.zeros(n, dtype=np.float64), 1.0
    x = np.where(bad, 0.0, strain)

    # Whiten in frequency domain over [f_lo, f_hi] to reveal short broadband glitches.
    if n >= 256 and fs >= 64.0:
        win = _scipy_signal.windows.tukey(n, alpha=0.001, sym=False)
        spec = np.fft.rfft(x * win)
        df = float(fs) / float(n)
        f_lo = min(25.0, 0.1 * float(fs))
        f_hi = min(1800.0, 0.45 * float(fs))
        k_lo = max(1, int(math.floor(f_lo / df)))
        k_hi = min(spec.size, int(math.ceil(f_hi / df)))
        step = max(16, int(round(2.0 / df)))
        spec_w = np.zeros_like(spec)
        if k_hi - k_lo >= step:
            mags = np.abs(spec[k_lo:k_hi])
            n_chunks = mags.size // step
            meds = np.median(mags[: n_chunks * step].reshape(n_chunks, step), axis=1)
            meds = np.maximum(meds, 1e-35)
            seg_end = k_lo + n_chunks * step
            spec_w[k_lo:seg_end] = spec[k_lo:seg_end] / np.repeat(meds, step)
            # Suppress narrow stationary lines before inverting back to the time domain.
            spec_w[np.abs(spec_w) > 10.0] = 0.0
            x_white = np.fft.irfft(spec_w, n=n)
        else:
            x_white = x - float(np.median(x))
    else:
        x_white = x - float(np.median(x))

    mad_x = float(np.median(np.abs(x_white))) * 1.4826
    z = np.abs(x_white) / max(mad_x, 1e-35)

    blk = max(1, int(round(0.25 * fs)))
    n_blk = n // blk
    flagged = bad.copy()
    if n_blk >= 16:
        rms = np.sqrt(np.mean(z[: n_blk * blk].reshape(n_blk, blk) ** 2, axis=1))
        med_r = float(np.median(rms))
        mad_r = float(np.median(np.abs(rms - med_r))) * 1.4826
        thresh = max(3.0, med_r + float(gate_sigma) * max(mad_r, 0.02))
        bad_blk = rms > thresh
        # Avoid false edge triggers from the 0.001 Tukey taper at the SFT boundaries.
        edge_blk = min(4, n_blk // 8)
        if edge_blk > 0:
            bad_blk[:edge_blk] = False
            bad_blk[-edge_blk:] = False
        if np.any(bad_blk):
            flagged[: n_blk * blk] |= np.repeat(bad_blk, blk)
    else:
        flagged |= z > float(gate_sigma)

    if not np.any(flagged):
        return np.ones(n, dtype=np.float64), 0.0

    # Dilate flagged mask by pad_s and apply cosine taper of width taper_s on each edge.
    pad_n = max(1, int(round(pad_s * fs)))
    taper_n = max(1, int(round(taper_s * fs)))

    idx = np.flatnonzero(flagged)
    splits = np.flatnonzero(np.diff(idx) > (2 * pad_n + 2 * taper_n + 1)) + 1
    runs = np.split(idx, splits)

    weights = np.ones(n, dtype=np.float64)
    half_cos = 0.5 * (1.0 + np.cos(np.pi * np.linspace(0.0, 1.0, taper_n, endpoint=False)))
    for run in runs:
        a = max(0, int(run[0]) - pad_n)
        b = min(n, int(run[-1]) + 1 + pad_n)
        weights[a:b] = 0.0
        la = max(0, a - taper_n)
        if a > la:
            t_slice = half_cos[taper_n - (a - la) :]
            weights[la:a] = np.minimum(weights[la:a], t_slice)
        rb = min(n, b + taper_n)
        if rb > b:
            t_slice = half_cos[: rb - b][::-1]
            weights[b:rb] = np.minimum(weights[b:rb], t_slice)

    gated_frac = float(np.mean(weights < 0.999))
    return weights, gated_frac


def make_sft_from_strain(
    strain: np.ndarray,
    fs: float,
    k0: int,
    n_bins: int,
    *,
    tukey_alpha: float = 0.001,
    gate: bool = True,
    gate_sigma: float = 10.0,
) -> tuple[np.ndarray, float]:
    """Compute one LAL-normalised narrow-band SFT block from a real strain time series.

    Applies a Tukey window (``alpha = 0.001`` by default, matching LAL ``MakeSFTs``) and
    optional time-domain glitch self-gating, then transforms with LAL SFT normalisation
    ``E[|X_k|^2] = T_sft * S_n / 2``.

    Parameters
    ----------
    strain : ndarray of float
        1D time-domain strain samples of length ``M = round(T_sft * fs)``.
    fs : float
        Sampling frequency in Hz.
    k0 : int
        First frequency bin index (``f_lo = k0 / T_sft``).
    n_bins : int
        Number of contiguous frequency bins to extract.
    tukey_alpha : float, default 0.001
        Tukey window taper fraction (standard LAL value ``0.001``).
    gate : bool, default True
        Enable smooth inverse-Tukey self-gating of loud short glitches.
    gate_sigma : float, default 10.0
        Robust RMS threshold in MAD units for glitch gating.

    Returns
    -------
    bins : ndarray of complex64
        Narrow-band SFT Fourier coefficients of shape ``(n_bins,)``.
    gated_frac : float
        Fraction of samples attenuated by glitch gating (``0.0`` if none).
    """
    x = np.asarray(strain, dtype=np.float64)
    n = x.size
    if n < 2:
        raise ValueError("strain segment must contain at least 2 samples")
    if k0 < 0 or n_bins <= 0 or k0 + n_bins > (n // 2) + 1:
        raise ValueError(
            f"requested bins [{k0}, {k0 + n_bins}) lie outside rfft range [0, {n // 2 + 1})"
        )

    win = _scipy_signal.windows.tukey(n, alpha=float(tukey_alpha), sym=False).astype(np.float64)
    gated_frac = 0.0
    if gate:
        gw, gated_frac = _compute_gate_weights(x, float(fs), gate_sigma=float(gate_sigma))
        eff_win = win * gw
    else:
        eff_win = win

    rms_w = math.sqrt(float(np.mean(eff_win * eff_win)))
    if rms_w <= 0.0:
        return np.zeros(n_bins, dtype=np.complex64), 1.0

    # Replace any non-finite samples (already zero-weighted by eff_win) before multiplication.
    x_clean = np.where(np.isfinite(x), x, 0.0)
    spec = np.fft.rfft(x_clean * eff_win)[k0 : k0 + n_bins]
    dt = 1.0 / float(fs)
    norm = dt / rms_w
    return (spec * norm).astype(np.complex64, copy=False), gated_frac


def _sft_starts_in_segments(
    segments: Sequence[tuple[int, int]],
    T_sft: float,
) -> list[int]:
    """Pack non-overlapping ``T_sft``-second SFT start timestamps inside science segments."""
    tsft_i = int(round(float(T_sft)))
    if abs(tsft_i - float(T_sft)) > 1e-6 or tsft_i <= 0:
        raise ValueError(f"T_sft must be a positive integer number of seconds, got {T_sft!r}")
    starts: list[int] = []
    for s_lo, s_hi in segments:
        t = int(s_lo)
        while t + tsft_i <= int(s_hi):
            starts.append(t)
            t += tsft_i
    return starts


def _read_strain_window(
    h5_files: Sequence[tuple[int, int, Path]],
    t_start: int,
    duration: int,
    fs: int,
    dq_flag: str | None,
) -> np.ndarray | None:
    """Stitch ``[t_start, t_start + duration)`` from cached GWOSC HDF5 files, checking DQ bits."""
    h5py = _require_h5py()
    t_end = t_start + duration
    n_samples = duration * fs
    out = np.empty(n_samples, dtype=np.float64)
    filled = np.zeros(n_samples, dtype=bool)

    for f_start, f_dur, f_path in h5_files:
        f_end = f_start + f_dur
        if f_end <= t_start or f_start >= t_end:
            continue
        ov_lo = max(t_start, f_start)
        ov_hi = min(t_end, f_end)
        with h5py.File(f_path, "r") as hf:
            # Verify 1 Hz DQ mask inside HDF5 if available
            if "quality/simple/DQmask" in hf and "quality/simple/DQShortnames" in hf:
                dq_arr = hf["quality/simple/DQmask"][ov_lo - f_start : ov_hi - f_start]
                names = [
                    s.decode("ascii", errors="ignore") if isinstance(s, (bytes, np.bytes_)) else str(s)
                    for s in hf["quality/simple/DQShortnames"][:]
                ]
                req_bits = 0
                if "DATA" in names:
                    req_bits |= 1 << names.index("DATA")
                if dq_flag and dq_flag in names:
                    req_bits |= 1 << names.index(dq_flag)
                if req_bits and not np.all((dq_arr & req_bits) == req_bits):
                    return None

            ds = hf["strain/Strain"]
            s0 = (ov_lo - f_start) * fs
            s1 = (ov_hi - f_start) * fs
            d0 = (ov_lo - t_start) * fs
            d1 = (ov_hi - t_start) * fs
            chunk = np.asarray(ds[s0:s1], dtype=np.float64)
            if chunk.size != (d1 - d0):
                return None
            out[d0:d1] = chunk
            filled[d0:d1] = True

    if not np.all(filled):
        return None
    if not np.all(np.isfinite(out)):
        return None
    return out


def fetch(
    detectors: Sequence[str] | str,
    gps_start: float,
    gps_end: float,
    band: tuple[float, float],
    *,
    run: str = "O4a",
    sample_rate: int = 4096,
    dq_flag: str | None = None,
    T_sft: float = 1800.0,
    pad_hz: float | None = None,
    tukey_alpha: float = 0.001,
    gate: bool = True,
    gate_sigma: float = 10.0,
    max_gated_frac: float = 0.10,
    line_masks: bool | Sequence[LineMask | Mapping[str, Any]] = True,
    timing: Any = None,
    cache: str | os.PathLike[str] | None = None,
    out_sfts: str | os.PathLike[str] | None = None,
    timeout: float = 120.0,
    session: Any | None = None,
) -> Data:
    """Fetch public GWOSC strain data, build narrow-band SFTs, and return a :class:`vernier.Data`.

    Queries the GWOSC API for the requested observing run, detectors, and GPS span,
    downloads only the HDF5 strain files needed to cover passing science segments
    (streaming, resumable, and cached outside the repository), applies Tukey windowing
    and optional glitch self-gating, packs narrow-band 1800-s SFTs with LAL normalisation
    (``E[|X_k|^2] = T_sft * S_n / 2``), and attaches public instrumental line masks.

    Parameters
    ----------
    detectors : sequence of str or str
        Detector code(s), e.g. ``("H1", "L1")`` or ``"H1"``.
    gps_start, gps_end : float
        Observation GPS interval ``[gps_start, gps_end]`` in seconds.
    band : tuple of (float, float)
        Target frequency band ``(f_lo, f_hi)`` in Hz.
    run : str, default "O4a"
        GWOSC observing run (e.g., ``"O4a"``, ``"O3a"``, ``"O3b"``, ``"O2"``, ``"O1"``)
        or explicit dataset name (e.g., ``"O4a_4KHZ_R1"``).
    sample_rate : int, default 4096
        Strain sampling rate in Hz (``4096`` or ``16384``).
    dq_flag : str, optional
        Science/data-quality flag (defaults to ``"CW_CAT1"`` with ``"DATA"`` fallback).
    T_sft : float, default 1800.0
        SFT duration in seconds.
    pad_hz : float, optional
        Extra frequency padding on each side of ``band`` for Doppler shifts and resampling.
        Defaults to ``max(0.1, 1.5e-4 * f_hi + 16.0 / T_sft)``.
    tukey_alpha : float, default 0.001
        Tukey window taper fraction (standard LAL ``MakeSFTs`` value).
    gate : bool, default True
        Enable smooth time-domain self-gating of loud short glitches.
    gate_sigma : float, default 10.0
        Glitch-gating threshold in robust MAD units.
    max_gated_frac : float, default 0.10
        Discard any SFT with more than this fraction of samples gated.
    line_masks : bool or sequence of LineMask, default True
        ``True`` fetches the run's public LVK line lists into :class:`LineMask` objects;
        ``False`` attaches no masks; a sequence attaches those explicit masks.
    timing : any, optional
        Timing source passed through to :class:`vernier.Data` (e.g., ``"lal"``,
        path to a ``vernier-timing/1`` ``.npz`` file, or ``"analytic"``).
    cache : path-like, optional
        Cache directory for downloaded HDF5 files and metadata (defaults to
        ``$VERNIER_CACHE/gwosc`` or ``~/.cache/vernier/gwosc``).
    out_sfts : path-like, optional
        If provided, writes merged LAL SFT v3 files to this directory and loads the
        returned :class:`Data` via :meth:`Data.from_sfts`.
    timeout : float, default 120.0
        HTTP timeout in seconds.
    session : requests.Session, optional
        Optional HTTP session (for custom proxies/auth or unit-test mocking).

    Returns
    -------
    vernier.Data
        Multi-detector dataset configured with ``noise="running_median"``, active
        ``band``, and attached :class:`LineMask` objects.
    """
    det_list = [detectors] if isinstance(detectors, str) else [str(d).strip().upper() for d in detectors]
    if not det_list:
        raise ValueError("detectors must contain at least one detector code")
    for d in det_list:
        if len(d) != 2 or not d.isascii():
            raise ValueError(f"detector must be a 2-character ASCII code, got {d!r}")

    t0 = float(gps_start)
    t1 = float(gps_end)
    if not (math.isfinite(t0) and math.isfinite(t1) and t1 > t0):
        raise ValueError(f"gps_start/gps_end must satisfy gps_end > gps_start, got ({gps_start}, {gps_end})")

    if len(band) != 2 or not (0.0 < float(band[0]) < float(band[1])):
        raise ValueError(f"band must be (f_lo, f_hi) with 0 < f_lo < f_hi, got {band!r}")
    f_lo, f_hi = float(band[0]), float(band[1])
    if f_hi >= 0.5 * float(sample_rate):
        raise ValueError(
            f"band upper edge {f_hi} Hz must be below Nyquist ({0.5 * sample_rate} Hz); "
            "pass sample_rate=16384 for higher frequencies"
        )

    tsft_f = float(T_sft)
    tsft_i = int(round(tsft_f))
    if abs(tsft_i - tsft_f) > 1e-6 or tsft_i <= 0:
        raise ValueError(f"T_sft must be a positive integer number of seconds, got {T_sft!r}")

    margin = float(pad_hz) if pad_hz is not None else max(0.1, 1.5e-4 * f_hi + 16.0 / tsft_f)
    k0 = max(0, int(math.floor((f_lo - margin) * tsft_f)))
    k1 = min(int(sample_rate * tsft_i // 2), int(math.ceil((f_hi + margin) * tsft_f)) + 1)
    n_bins = k1 - k0
    if n_bins <= 0:
        raise ValueError(f"empty frequency bin range [{k0}, {k1}) for band {band!r}")

    cache_root = default_cache_dir(cache)
    hdf5_cache = cache_root / "hdf5"
    dataset = resolve_dataset_name(run, sample_rate)

    blocks: list[dict[str, Any]] = []
    sft_paths_written: list[Path] = []

    for det in det_list:
        segs = fetch_segments(
            det,
            t0,
            t1,
            run=run,
            sample_rate=sample_rate,
            flag=dq_flag,
            cache=cache_root,
            session=session,
            timeout=timeout,
        )
        sft_starts = _sft_starts_in_segments(segs, tsft_f)
        if not sft_starts:
            raise RuntimeError(
                f"no complete {tsft_i}-s science segments found for {det} in {dataset} [{t0:.0f}, {t1:.0f}]"
            )

        file_entries = find_strain_files(
            det,
            sft_starts[0],
            sft_starts[-1] + tsft_i,
            run=run,
            sample_rate=sample_rate,
            cache=cache_root,
            session=session,
            timeout=timeout,
        )
        if not file_entries:
            raise RuntimeError(
                f"no public GWOSC HDF5 strain files found for {det} in {dataset} [{t0:.0f}, {t1:.0f}]"
            )

        # Download only the HDF5 files that actually overlap at least one SFT start interval.
        needed_files: list[tuple[int, int, Path]] = []
        for fe in file_entries:
            f_start = int(fe["gps_start"])
            f_dur = int(fe["duration"])
            f_end = f_start + f_dur
            overlaps_any = any((s < f_end and s + tsft_i > f_start) for s in sft_starts)
            if not overlaps_any:
                continue
            fname = fe["url"].rsplit("/", 1)[-1]
            # Sanitise filename for safe caching
            safe_name = re.sub(r"[^A-Za-z0-9._-]", "_", fname)
            dest = hdf5_cache / dataset / safe_name
            _download_file(fe["url"], dest, session=session, timeout=timeout)
            needed_files.append((f_start, f_dur, dest))

        eff_flag = dq_flag
        good_ts: list[float] = []
        good_bins: list[np.ndarray] = []
        for s_t in sft_starts:
            arr = _read_strain_window(needed_files, s_t, tsft_i, int(sample_rate), eff_flag)
            if arr is None:
                continue
            bins, g_frac = make_sft_from_strain(
                arr,
                float(sample_rate),
                k0,
                n_bins,
                tukey_alpha=tukey_alpha,
                gate=gate,
                gate_sigma=gate_sigma,
            )
            if g_frac > float(max_gated_frac):
                continue
            if not (np.all(np.isfinite(bins.real)) and np.all(np.isfinite(bins.imag))):
                continue
            good_ts.append(float(s_t))
            good_bins.append(bins)

        if not good_ts:
            raise RuntimeError(
                f"all candidate SFTs for {det} in {dataset} [{t0:.0f}, {t1:.0f}] failed DQ or gating checks"
            )

        ts_arr = np.asarray(good_ts, dtype=np.float64)
        bins_arr = np.stack(good_bins, axis=0).astype(np.complex64, copy=False)

        if out_sfts is not None:
            out_dir = Path(out_sfts)
            out_dir.mkdir(parents=True, exist_ok=True)
            sft_file = out_dir / f"{det}_{dataset}_{int(t0)}_{int(t1)}.sft"
            write_sft_v3(
                sft_file,
                detector=det,
                t_start=ts_arr,
                T_sft=tsft_f,
                k0=k0,
                bins=bins_arr,
                comment=f"GWOSC {dataset} {det}",
            )
            sft_paths_written.append(sft_file)
        else:
            blocks.append(
                {
                    "detector": det,
                    "T_sft": tsft_f,
                    "k0": k0,
                    "t_start": ts_arr,
                    "bins": bins_arr,
                }
            )

    masks_out: list[Any] = []
    if line_masks is True:
        masks_out = fetch_line_masks(
            det_list,
            run=run,
            band=(f_lo - margin, f_hi + margin),
            gps_range=(t0, t1),
            cache=cache_root,
            session=session,
            timeout=timeout,
        )
    elif line_masks not in (False, None):
        masks_out = list(line_masks)

    if out_sfts is not None:
        return Data.from_sfts(
            sft_paths_written,
            band=(f_lo, f_hi),
            detectors=det_list,
            noise="running_median",
            masks=masks_out,
            timing=timing,
        )

    return Data.from_arrays(
        blocks,
        noise="running_median",
        masks=masks_out,
        timing=timing,
        band=(f_lo, f_hi),
        window_gps=(t0, t1),
    )


__all__ = [
    "GWOSC_BASE_URL",
    "PUBLIC_HW_INJECTION_URLS",
    "PUBLIC_LINE_LIST_URLS",
    "default_cache_dir",
    "fetch",
    "fetch_hardware_injections",
    "fetch_line_masks",
    "fetch_segments",
    "find_strain_files",
    "make_sft_from_strain",
    "parse_hardware_injections_html",
    "parse_line_list_csv",
    "resolve_dataset_name",
]
