# SPDX-License-Identifier: GPL-3.0-or-later
"""Candidate clustering, instrumental/injection vetoes, and zoomed follow-up re-search."""
from __future__ import annotations

from dataclasses import dataclass, field
import math
from typing import Any, Iterable, Mapping, Sequence

import numpy as np

from ._data import Data, LineMask, _coerce_mask
from ._design import Design
from ._results import Candidates, SearchResult
from ._target import Target


@dataclass(frozen=True)
class FollowUpCandidate:
    """Follow-up summary and verdict for a single clustered search candidate.

    Attributes
    ----------
    cluster_id : int
        Zero-based rank of the cluster (ordered by descending initial statistic).
    n_members : int
        Number of raw candidates merged into this cluster.
    f : float
        Candidate frequency at ``ref_time_gps`` in Hz.
    fd : float
        Candidate first frequency derivative in Hz/s.
    fdd : float
        Candidate second frequency derivative in Hz/s^2.
    stat_initial : float
        Initial multi-detector search statistic ``2F``.
    verdict : str
        Outcome label: ``"SURVIVED"``, ``"VETO_LINE"``, ``"VETO_HW_INJ"``,
        ``"VETO_SINGLE_DET"``, ``"REJECTED_ZOOM"``, ``"VETO_PEAK_WIDTH"``, or ``"CAPPED"`` (passed the cheap vetoes but beyond
        ``max_clusters``; not followed up).
    veto_reason : str
        Human-readable explanation of the verdict.
    line_hit : str or None
        Matched detector-frame line mask description, if vetoed by a known line.
    hw_inj_hit : str or None
        Matched hardware-injection name, if vetoed by a hardware-injection catalog.
    single_det_stats : dict of str -> float
        Per-detector ``2F`` statistics evaluated around the candidate when
        ``check_single_detector=True`` and at least two detectors are present.
    single_det_consistent : bool or None
        ``True`` if multi-detector consistency passed, ``False`` if vetoed,
        or ``None`` if not evaluated.
    stat_zoom : float or None
        Maximum ``2F`` recovered in the zoomed longer-``T_seg`` re-search.
    f_zoom : float or None
        Refined frequency in Hz from the zoomed re-search.
    T_seg_initial : float or None
        Initial search final-stage segment coherence time in seconds.
    T_seg_zoom : float or None
        Zoomed re-search segment coherence time in seconds.
    N_initial : int
        Initial search final-stage segment count ``N``.
    N_zoom : int or None
        Zoomed re-search segment count ``N``.
    sigma_initial : float
        Initial excess significance ``(2F - 4 N) / sqrt(8 N)``.
    sigma_zoom : float or None
        Zoomed excess significance ``(2F_zoom - 4 N_zoom) / sqrt(8 N_zoom)``.
    growth_ratio : float or None
        Observed significance growth ratio ``sigma_zoom / sigma_initial``.
    expected_growth : float or None
        Expected significance growth factor relative to ``sigma_initial``: ``(W_zoom / W_initial)
        sqrt(N_initial / N_zoom)`` for the metric zoom (``W`` = expected signal weight of the SFTs inside the
        segments the engine uses), times ``sigma_initial_lower / sigma_initial`` when ``growth_confidence`` is set
        (default); ``sqrt(N_initial / N_zoom)`` for the legacy zoom. The zoom check requires
        ``growth_ratio >= min_growth_fraction * expected_growth``.
    sigma_initial_lower : float or None
        Metric zoom with ``growth_confidence``: lower confidence bound of the initial significance,
        ``lambda_lo / sqrt(8 N)`` with ``lambda_lo`` the ``growth_confidence`` lower bound of the noncentrality of
        ``chi^2_{4N}`` given the observed ``2F`` (0 if ``2F`` is consistent with noise at that level).
    fd_zoom, fdd_zoom : float or None
        Refined spin-down parameters from the (last step of the) metric zoom.
    zoom_steps : int or None
        Number of hierarchical zoom steps run (1 for the legacy zoom).
    zoom_trials : int or None
        Number of templates of the final zoom step (trials factor of the zoom threshold).
    line_fraction : float or None
        Track-aware line veto: masked fraction of the expected multi-detector signal power
        (``None`` when the Doppler-range form ran or no masks were given).
    line_fraction_by_det : dict of str -> float
        Track-aware line veto: weighted masked fraction of each detector's SFTs.
    peak_volume_ratio : float or None
        Peak-width probe (``peak_width != "off"``): posterior volume of the candidate's peak over the volume
        expected for a CW signal of the same excess, ``R = V_post / (2 pi / rho^2)^(d / 2)`` (metric units;
        ~1 for signals and for Gaussian-noise peaks, larger for lines and other disturbances).
    peak_edge_fraction : float or None
        Peak-width probe: posterior mass on the faces of the probe box.
    peak_log_evidence : float or None
        Peak-width probe: ``rho^2 / 2 + ln V_post`` (Martins et al. 2025 ``ln Z`` without the prior volume).
    peak_rho2 : float or None
        Peak-width probe: ``2F_max - 4 N`` of the probe grid.
    peak_dims : str or None
        Peak-width probe: the probed dimensions (e.g. ``"f,fd"`` when fdd is unresolved or fixed).
    peak_resolved : bool or None
        Peak-width probe: False when the probe's f grid could not resolve the peak (``rho^2`` beyond ~8e4 even with
        interleaved grids); the veto does not act on such candidates.
    single_det_lr : float or None
        Single-detector consistency test (``single_detector="consistency"`` or ``"measure"``): likelihood ratio of the
        per-detector ``2F_X`` at the common template against the antenna-pattern expectation (max over detector
        pairs; 0 when consistent with a signal).
    single_det_detail : dict
        Single-detector consistency details: geometry (``T_seg``, ``N``, ``f``), ``multi`` and per-detector ``stats``
        at the common template, antenna matrices ``K``, the worst ``pair``, its observed signal ``share`` and the
        allowed ``share_lo`` / ``share_hi``. ``single_detector="measure"`` stores ``{"legacy", "initial", "zoom"}``.
    """

    cluster_id: int
    n_members: int
    f: float
    fd: float
    fdd: float
    stat_initial: float
    verdict: str
    veto_reason: str
    line_hit: str | None = None
    hw_inj_hit: str | None = None
    single_det_stats: dict[str, float] = field(default_factory=dict)
    single_det_consistent: bool | None = None
    stat_zoom: float | None = None
    f_zoom: float | None = None
    T_seg_initial: float | None = None
    T_seg_zoom: float | None = None
    N_initial: int = 1
    N_zoom: int | None = None
    sigma_initial: float = 0.0
    sigma_zoom: float | None = None
    growth_ratio: float | None = None
    expected_growth: float | None = None
    sigma_initial_lower: float | None = None
    fd_zoom: float | None = None
    fdd_zoom: float | None = None
    zoom_steps: int | None = None
    zoom_trials: int | None = None
    line_fraction: float | None = None
    line_fraction_by_det: dict[str, float] = field(default_factory=dict)
    peak_volume_ratio: float | None = None
    peak_edge_fraction: float | None = None
    peak_log_evidence: float | None = None
    peak_rho2: float | None = None
    peak_dims: str | None = None
    peak_resolved: bool | None = None
    single_det_lr: float | None = None
    single_det_detail: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        """Return a JSON-serialisable dictionary representation."""
        return {
            "cluster_id": self.cluster_id,
            "n_members": self.n_members,
            "f": self.f,
            "fd": self.fd,
            "fdd": self.fdd,
            "stat_initial": self.stat_initial,
            "verdict": self.verdict,
            "veto_reason": self.veto_reason,
            "line_hit": self.line_hit,
            "hw_inj_hit": self.hw_inj_hit,
            "single_det_stats": dict(self.single_det_stats),
            "single_det_consistent": self.single_det_consistent,
            "stat_zoom": self.stat_zoom,
            "f_zoom": self.f_zoom,
            "T_seg_initial": self.T_seg_initial,
            "T_seg_zoom": self.T_seg_zoom,
            "N_initial": self.N_initial,
            "N_zoom": self.N_zoom,
            "sigma_initial": self.sigma_initial,
            "sigma_zoom": self.sigma_zoom,
            "growth_ratio": self.growth_ratio,
            "expected_growth": self.expected_growth,
            "sigma_initial_lower": self.sigma_initial_lower,
            "fd_zoom": self.fd_zoom,
            "fdd_zoom": self.fdd_zoom,
            "zoom_steps": self.zoom_steps,
            "zoom_trials": self.zoom_trials,
            "line_fraction": self.line_fraction,
            "line_fraction_by_det": dict(self.line_fraction_by_det),
            "peak_volume_ratio": self.peak_volume_ratio,
            "peak_edge_fraction": self.peak_edge_fraction,
            "peak_log_evidence": self.peak_log_evidence,
            "peak_rho2": self.peak_rho2,
            "peak_dims": self.peak_dims,
            "peak_resolved": self.peak_resolved,
            "single_det_lr": self.single_det_lr,
            "single_det_detail": dict(self.single_det_detail),
        }


@dataclass(frozen=True)
class FollowUpResult:
    """Structured table of candidate follow-up outcomes and verdicts.

    Attributes
    ----------
    candidates : list of FollowUpCandidate
        Clustered candidates ordered by descending initial statistic.
    n_raw : int
        Total number of raw input candidates before clustering.
    n_clusters : int
        Number of clustered candidates evaluated.
    ref_time_gps : float
        Reference GPS epoch used for candidate frequencies and spin-downs.
    n_capped : int
        Number of clusters that passed the cheap vetoes but were not followed up (verdict ``"CAPPED"``).
    """

    candidates: list[FollowUpCandidate]
    n_raw: int
    n_clusters: int
    ref_time_gps: float
    n_capped: int = 0

    @property
    def survivors(self) -> list[FollowUpCandidate]:
        """Clusters that passed all vetoes and the zoomed follow-up check."""
        return [c for c in self.candidates if c.verdict == "SURVIVED"]

    @property
    def vetoed(self) -> list[FollowUpCandidate]:
        """Clusters rejected by known-line, hardware-injection, or single-detector vetoes."""
        return [c for c in self.candidates if c.verdict.startswith("VETO_")]

    @property
    def rejected(self) -> list[FollowUpCandidate]:
        """Clusters that passed vetoes but failed the zoomed re-search growth check."""
        return [c for c in self.candidates if c.verdict == "REJECTED_ZOOM"]

    @property
    def capped(self) -> list[FollowUpCandidate]:
        """Clusters that passed the cheap vetoes but were beyond ``max_clusters`` (not followed up)."""
        return [c for c in self.candidates if c.verdict == "CAPPED"]

    def to_dicts(self) -> list[dict[str, Any]]:
        """Return a list of JSON-serialisable dictionaries (one per cluster)."""
        return [c.to_dict() for c in self.candidates]

    def summary(self) -> str:
        """Return a formatted ASCII table summarising all follow-up verdicts."""
        lines = [
            f"FollowUpResult: {self.n_raw} raw -> {self.n_clusters} clusters "
            f"({len(self.survivors)} SURVIVED, {len(self.vetoed)} VETOED, {len(self.rejected)} REJECTED_ZOOM, "
            f"{self.n_capped} CAPPED)",
            f"{'ID':>2s}  {'N':>3s}  {'f [Hz]':>13s}  {'2F_init':>8s}  {'Single-det':>17s}  {'2F_zoom':>8s}  {'Grow':>6s}  {'Verdict':15s}  Reason",
            "-" * 106,
        ]
        for c in self.candidates:
            if c.single_det_stats:
                sd = "/".join(f"{k}:{v:.0f}" for k, v in c.single_det_stats.items())
            else:
                sd = "-"
            z_str = f"{c.stat_zoom:8.2f}" if c.stat_zoom is not None else "       -"
            g_str = f"{c.growth_ratio:5.2f}x" if c.growth_ratio is not None else "     -"
            lines.append(
                f"{c.cluster_id:2d}  {c.n_members:3d}  {c.f:13.6f}  {c.stat_initial:8.2f}  "
                f"{sd:>17s}  {z_str}  {g_str}  {c.verdict:15s}  {c.veto_reason}"
            )
        return "\n".join(lines)

    def __len__(self) -> int:
        return len(self.candidates)

    def __iter__(self):
        return iter(self.candidates)

    def __repr__(self) -> str:
        return (
            f"FollowUpResult(n_raw={self.n_raw}, n_clusters={self.n_clusters}, "
            f"survived={len(self.survivors)}, vetoed={len(self.vetoed)}, rejected={len(self.rejected)}, "
            f"capped={self.n_capped})"
        )


# Per-candidate confidence of the lower bound of the initial signal used by the metric zoom's growth check
GROWTH_CONFIDENCE = 0.99


def _ncx2_lower(stat: float, dof: int, conf: float) -> float:
    """``conf`` lower confidence bound of the noncentrality ``lambda`` of ``chi^2_dof(lambda)`` given an observed value
    ``stat``: the ``lambda`` with ``P(X >= stat | lambda) = 1 - conf`` (0 if noise alone reaches ``stat`` that often)."""
    from scipy.optimize import brentq
    from scipy.stats import chi2 as _c2, ncx2 as _nc2

    a = 1.0 - float(conf)
    x = float(stat)
    if not math.isfinite(x) or _c2.sf(x, dof) >= a:
        return 0.0
    hi = max(10.0, 4.0 * x)
    while _nc2.sf(x, dof, hi) < a:
        hi *= 2.0
    return float(brentq(lambda lam: _nc2.sf(x, dof, lam) - a, 0.0, hi, xtol=1e-6))


def _chi2_sigma(stat: float, n_seg: int) -> float:
    dof = 4.0 * max(1, int(n_seg))
    return (float(stat) - dof) / math.sqrt(2.0 * dof)


def _cluster_candidates(
    cands: Candidates,
    *,
    df_hz: float,
    dfd: float | None,
    max_clusters: int | None,
) -> list[dict[str, Any]]:
    """Greedy descending-statistic clustering in (f, fd).

    ``max_clusters`` stops clustering after that many clusters (the legacy behaviour: the cap is applied before any
    veto); ``None`` clusters every candidate. Members are found on the frequency-sorted table (``searchsorted``
    windows), so the uncapped pass costs O(n log n + sum of window sizes).
    """
    n = len(cands)
    if n == 0:
        return []
    f_arr = np.asarray(cands.f, dtype=np.float64)
    fd_arr = np.asarray(cands.fd, dtype=np.float64)
    fdd_arr = np.asarray(cands.fdd, dtype=np.float64)
    st_arr = np.asarray(cands.stat, dtype=np.float64)

    fo = np.argsort(f_arr, kind="stable")
    f_sorted = f_arr[fo]
    order = np.argsort(-st_arr, kind="stable")
    used = np.zeros(n, dtype=bool)
    clusters: list[dict[str, Any]] = []
    for idx in order:
        if used[idx]:
            continue
        f0 = float(f_arr[idx])
        fd0 = float(fd_arr[idx])
        fdd0 = float(fdd_arr[idx])
        i0 = int(np.searchsorted(f_sorted, f0 - float(df_hz), side="left"))
        i1 = int(np.searchsorted(f_sorted, f0 + float(df_hz), side="right"))
        win = fo[i0:i1]
        sel = ~used[win]
        if dfd is not None and dfd > 0.0:
            sel &= np.abs(fd_arr[win] - fd0) <= float(dfd)
        members = win[sel]  # always contains idx (|f - f0| = 0, |fd - fd0| = 0)
        used[members] = True
        clusters.append(
            {
                "cluster_id": len(clusters),
                "n_members": int(members.size),
                "f": f0,
                "fd": fd0,
                "fdd": fdd0,
                "stat": float(st_arr[idx]),
            }
        )
        if max_clusters is not None and len(clusters) >= int(max_clusters):
            break
    return clusters


def _detector_doppler_bounds(data: Data, ra_rad: float, dec_rad: float) -> dict[str, tuple[float, float]]:
    """Return per-detector ``(min_ddelay, max_ddelay)`` across ``data.window_gps``."""
    from . import ephem as _ephem

    w0, w1 = data.window_gps
    t_grid = np.linspace(w0, w1, max(16, min(200, int((w1 - w0) / 3600.0) + 2)))
    out: dict[str, tuple[float, float]] = {}
    try:
        tabs = data._resolve_timing((ra_rad, dec_rad))
        for det, tab in zip(data.detectors, tabs):
            _, dd, _, _ = _ephem.evaluate(tab, t_grid)
            out[det] = (float(np.min(dd)), float(np.max(dd)))
    except Exception:
        for det in data.detectors:
            out[det] = (-1.05e-4, 1.05e-4)
    return out


def _single_det_data_view(data: Data, det: str) -> Data:
    """Create a single-detector :class:`Data` view reusing existing arrays or SFT paths."""
    idx = data.detectors.index(det)
    det_masks = [m for m in data.masks if m.detector == det]
    sn = (data.sqrt_sn[idx],) if data.sqrt_sn is not None else None
    if data._source == "arrays":
        arr = data._arrays_by_det[det]
        block = {
            "detector": det,
            "T_sft": data.T_sft,
            "k0": int(arr["k0"]),
            "t_start": np.asarray(arr["t_start"], dtype=np.float64),
            "bins": np.asarray(arr["bins"], dtype=np.complex64),
        }
        return Data.from_arrays(
            [block],
            noise=data.noise,
            sqrt_sn=sn,
            masks=det_masks,
            timing=data._timing,
            band=data.band,
            window_gps=data.window_gps,
        )
    return Data.from_sfts(
        data._sft_paths,
        detectors=(det,),
        band=data.band,
        noise=data.noise,
        sqrt_sn=sn,
        masks=det_masks,
        timing=data._timing,
    )


def _eval_directed_box(
    data: Data,
    *,
    ra_rad: float,
    dec_rad: float,
    ref_time_gps: float,
    f_center: float,
    fd_center: float,
    fdd_center: float,
    half_f_hz: float,
    half_fd: float,
    n_seg: int,
    t_seg: float,
    threads: int = 1,
    device: str | None = None,
    prep_extra: Mapping[str, Any] | None = None,
) -> tuple[float, float]:
    """Run a tiny directed single-stage F-statistic search around one candidate and return ``(max_2F, best_f)``."""
    from . import plan as _plan

    w0, w1 = data.window_gps
    t_span = float(w1 - w0)
    # Clamp frequency box inside dataset coverage with safety margin
    f_lo_cov, f_hi_cov = data.f_range
    f_lo = max(f_lo_cov + 1e-4, f_center - half_f_hz)
    f_hi = min(f_hi_cov - 1e-4, f_center + half_f_hz)
    if f_hi <= f_lo:
        return 0.0, f_center

    df_box = f_hi - f_lo
    # Choose number of fd columns (odd, small) covering [fd_center - half_fd, fd_center + half_fd]
    dfd_step = 1.0 / (2.0 * max(t_seg, 1.0) ** 2)
    n_fd_cols = 1 if half_fd <= 0.0 else min(9, max(1, int(math.ceil(2.0 * half_fd / max(dfd_step, 1e-18))) | 1))
    fd_lo = fd_center - half_fd if n_fd_cols > 1 else fd_center
    fd_hi = fd_center + half_fd if n_fd_cols > 1 else fd_center

    plan_doc = {
        "schema": "vernier-plan/1",
        "meta": {"name": "followup_zoom"},
        "box": {
            "sky": {"ra": float(ra_rad), "dec": float(dec_rad)},
            "ref_time_gps": float(ref_time_gps),
            "f": [float(f_lo), float(f_hi)],
            "fd": {"rule": "range", "lo": float(fd_lo), "hi": float(fd_hi)},
            "fdd": {"rule": "range", "lo": float(fdd_center), "hi": float(fdd_center)},
            "pad": "R2",
        },
        "data": {
            "detectors": list(data.detectors),
            "window_gps": [float(w0), float(w1)],
            "T_read": t_span,
            "T_sft": float(data.T_sft),
            "layout_sha256": data.layout_sha256,
            "noise": data.noise,
            "line_mask_sha256": data.layout["line_mask_sha256"],
        },
        "prep": {
            "resampler": {"kind": "wls", "taps": 12},
            "fs_over_band": 1.25,
            "dechirp": "tile_centre",
            "merge_detectors": True,
            "tile": {"df_hz": float(df_box), "halo_hz": "auto"},
            **dict(prep_extra or {}),  # the search's median_bias / mask_fill
        },
        "spectra": [
            {
                "id": "s0",
                "kind": "fstat_seg",
                "emit": "power",
                "T_seg": float(t_seg),
                "segments": {"select": "central", "count": int(n_seg)},
                "P": 2,
                "cols": {"fd": int(n_fd_cols), "fdd": 1},
            }
        ],
        "stages": [
            {
                "k": 0,
                "T": float(t_seg),
                "L": float(n_seg) * float(t_seg),
                "N": int(n_seg),
                "spectra": "s0",
                "combine": {"kind": "MAXPLUS_TRACK", "variant": "vanherk"},
                "wander": {"delta": [0, 0], "J": 0},
                "bank": {"kind": "fftgrid", "shift": "none", "rng_stream": 0},
                "select": {"kind": "union_final", "x": 1.0, "alpha": 0.01},
            }
        ],
        "rng": {"seed": 2026, "generator": "philox4x32-10"},
    }
    _plan.validate(plan_doc)
    des = Design(plan_doc, certificate=None, device=device or "cpu", validate=False)
    res = des.run(data, threads=threads, device=device)
    if len(res.candidates) == 0:
        return 0.0, f_center
    top = res.candidates.top(1)[0]
    return float(top["stat"]), float(top["f"])


# ---------------------------------------------------------------------------------------------------------------
# Track-aware line veto
# ---------------------------------------------------------------------------------------------------------------


def _sft_track_inputs(data: Data, tabs: Sequence[Any]) -> dict[str, dict[str, np.ndarray]]:
    """Per detector: SFT mid-times inside ``data.window_gps``, SSB delay, Doppler factor and signal weight.

    The weight of an SFT is its share of the expected F-statistic signal power, ``(a^2 + b^2) / S_n`` (antenna
    patterns at the SFT mid-time; ``S_n`` from ``data.sqrt_sn`` or the per-SFT ``sqrt_sn`` of array data, else 1).
    """
    from . import ephem as _ephem

    w0, w1 = data.window_gps
    t_sft = float(data.T_sft)
    out: dict[str, dict[str, np.ndarray]] = {}
    for i, (det, tab) in enumerate(zip(data.detectors, tabs)):
        ts = np.asarray(data._t_start_by_det[det], dtype=np.float64)
        keep = (ts + t_sft > w0) & (ts < w1)
        sn2 = np.ones(ts.size, dtype=np.float64)
        arr = data._arrays_by_det.get(det) if data._source == "arrays" else None
        if arr is not None and arr.get("sqrt_sn") is not None and np.ndim(arr["sqrt_sn"]) == 1:
            sn2 = np.asarray(arr["sqrt_sn"], dtype=np.float64) ** 2
        elif data.sqrt_sn is not None:
            sn2 = np.full(ts.size, float(data.sqrt_sn[i]) ** 2)
        ts = ts[keep]
        sn2 = sn2[keep] if sn2.size == keep.size else np.ones(ts.size)
        tm = ts + 0.5 * t_sft
        if tm.size == 0:
            out[det] = {"t_start": ts, "t_mid": tm, "delay": tm, "ddelay": tm, "w": tm}
            continue
        delay, ddelay, a_t, b_t = _ephem.evaluate(tab, tm)
        w = (np.asarray(a_t) ** 2 + np.asarray(b_t) ** 2) / np.maximum(sn2, 1e-300)
        out[det] = {
            "t_start": ts,
            "t_mid": tm,
            "delay": np.asarray(delay, dtype=np.float64),
            "ddelay": np.asarray(ddelay, dtype=np.float64),
            "w": np.asarray(w, dtype=np.float64),
        }
    return out


def _line_track_fractions(
    track_inputs: Mapping[str, Mapping[str, np.ndarray]],
    *,
    t_sft: float,
    ref_time_gps: float,
    f0: float,
    fd0: float,
    fdd0: float,
    masks: Sequence[LineMask],
    pad_hz: float,
) -> tuple[float, dict[str, float], dict[str, float], str | None]:
    """Fraction of the candidate's expected signal power whose detector-frame track lies inside a padded line mask.

    For each detector the track is ``f_det(t) = f_ssb(t) (1 + Doppler_X(t))`` with
    ``f_ssb(t) = f0 + fd0 dt + fdd0 dt^2 / 2``, ``dt = t + delay_X(t) - ref_time_gps``, evaluated at the mid-time
    of every SFT the detector actually has in the window. An SFT counts as masked when ``f_det`` lies within
    ``[f_lo - pad, f_hi + pad]`` of a mask of that detector that is active during the SFT (static masks
    ``t_lo = t_hi = 0`` always; time-limited masks when ``[t_lo, t_hi]`` overlaps the SFT).

    Returns ``(phi, frac_by_det, weight_share_by_det, first_hit)``: ``frac_by_det[X]`` is the weighted masked
    fraction of detector X's SFTs, ``weight_share_by_det[X]`` its share of the multi-detector signal weight and
    ``phi = sum_X share_X frac_X`` the masked fraction of the expected multi-detector signal power.
    """
    fracs: dict[str, float] = {}
    wsum: dict[str, float] = {}
    first_hit: str | None = None
    for det, ti in track_inputs.items():
        tm = ti["t_mid"]
        w = ti["w"]
        if tm.size == 0 or not np.any(w > 0):
            fracs[det] = 0.0
            wsum[det] = 0.0
            continue
        dt = tm + ti["delay"] - float(ref_time_gps)
        f_det = (f0 + fd0 * dt + 0.5 * fdd0 * dt * dt) * (1.0 + ti["ddelay"])
        lo_t, hi_t = float(np.min(f_det)) - pad_hz, float(np.max(f_det)) + pad_hz
        inside = np.zeros(tm.size, dtype=bool)
        ts = ti["t_start"]
        for m in masks:
            if m.detector != det or m.f_lo > hi_t or m.f_hi < lo_t:
                continue
            hit = (f_det >= m.f_lo - pad_hz) & (f_det <= m.f_hi + pad_hz)
            if m.t_lo != 0.0 or m.t_hi != 0.0:
                hit &= (ts + float(t_sft) > m.t_lo) & (ts < m.t_hi)
            if np.any(hit) and first_hit is None:
                first_hit = f"{m.detector}[{m.f_lo:.4f},{m.f_hi:.4f}] Hz"
            inside |= hit
        wsum[det] = float(np.sum(w))
        fracs[det] = float(np.sum(w[inside]) / wsum[det])
    w_tot = sum(wsum.values())
    shares = {d: (wsum[d] / w_tot if w_tot > 0 else 0.0) for d in wsum}
    phi = float(sum(shares[d] * fracs[d] for d in fracs))
    return phi, fracs, shares, first_hit


# ---------------------------------------------------------------------------------------------------------------
# Metric-derived hierarchical zoom
# ---------------------------------------------------------------------------------------------------------------

_PI2 = math.pi * math.pi
# 99 % quantile of chi^2_3: the ML template lies within mismatch 11.34 / rho^2 of the true parameters (Fisher limit).
_CHI2_3_Q99 = 11.345


def _segment_layout(data: Data, ref_time_gps: float, t_seg: float, n_seg: int) -> np.ndarray:
    """``(n_seg, 2)`` GPS segment edges as the engine's ``select: central`` picks them (spectra.c resolve_segments),
    predicted from the window: the engine partitions its band series (the data's SSB span on the tile's dt grid), so
    the edges can be off by that offset; the ranking is the executor's (``gap_law.central_segments``). Use
    :func:`_engine_layout` for the exact segments of one engine call."""
    w0, w1 = data.window_gps
    t_bs = float(w1 - w0)
    n_total = max(1, int(math.floor(t_bs / t_seg + 1e-9)))
    n_seg = max(1, min(int(n_seg), n_total))
    t_part0 = w0 + 0.5 * (t_bs - n_total * t_seg) if t_bs >= n_total * t_seg else w0
    mids = t_part0 + (np.arange(n_total) + 0.5) * t_seg
    from . import gap_law as _gap_law

    pick = np.asarray(_gap_law.central_segments(t_part0, t_seg, ref_time_gps, n_total, n_seg), dtype=np.int64)
    return np.stack([mids[pick] - 0.5 * t_seg, mids[pick] + 0.5 * t_seg], axis=1)


def _engine_layout(
    plan_doc: Mapping[str, Any], data: Data, ra_rad: float, dec_rad: float, *, tile: int = 0, stage: int = -1
) -> np.ndarray | None:
    """``(n_seg, 2)`` GPS edges of the segments that the engine resolves for ``stage``'s spectra provider of
    ``plan_doc`` on ``data`` (base band series of ``tile``; exec.c ``vn_x_plan_segments``: the executor's own band
    series grid, without running anything). None if the library lacks the hook or the geometry is refused (zoom /
    read_factor providers)."""
    from . import lowlevel, plan as _plan

    try:
        st = plan_doc["stages"][stage]
        sid = st["spectra"]
        idx = [sp["id"] for sp in plan_doc["spectra"]].index(sid)
        ll = lowlevel.load()
        cp = lowlevel.Plan(ll, _plan.canonical_bytes(plan_doc))
        dd = lowlevel.Data(ll, data._to_lowlevel_desc((float(ra_rad), float(dec_rad))))
        segs = lowlevel.plan_segments(ll, cp, dd, int(tile), int(idx))
        return None if not segs else np.asarray(segs, dtype=np.float64).reshape(-1, 2)
    except Exception:
        return None


def _phase_metric(layout: np.ndarray, ref_time_gps: float, n_u: int = 65) -> np.ndarray:
    """Semicoherent phase metric in (f, fd, fdd) for ``layout`` (average of per-segment coherent metrics).

    Phase derivatives at time t (SSB, relative to ``ref_time_gps``): ``2 pi t``, ``pi t^2``, ``pi t^3 / 3``; each
    segment's metric is their covariance over the segment (its phase offset is free), so ``N = 1`` gives the
    coherent metric (``pi^2 T^2 / 3``, ``pi^2 T^4 / 180``, ``pi^2 T^6 / 4032`` on the diagonal for a centred segment).
    """
    g = np.zeros((3, 3))
    u = (np.arange(n_u) + 0.5) / n_u
    for a, b in layout:
        t = a + (b - a) * u - ref_time_gps
        dphi = np.stack([2.0 * math.pi * t, math.pi * t * t, math.pi * t ** 3 / 3.0])
        dphi -= dphi.mean(axis=1, keepdims=True)
        g += dphi @ dphi.T / n_u
    return g / max(1, len(layout))


def _weighted_phase_metric(
    layout: np.ndarray, ref_time_gps: float, track_inputs: Mapping[str, Mapping[str, np.ndarray]]
) -> np.ndarray | None:
    """Semicoherent phase metric with the data's SFT signal weights (``(a^2 + b^2) / S_n`` per SFT, zero in gaps):
    each segment's metric is the weighted covariance of the phase derivatives at the SFT mid-times (SSB time not
    applied: the Roemer delay changes the metric by ~1e-3), segments averaged with their total weight (their share of
    rho^2). ``None`` when a segment has fewer than 3 SFTs."""
    t_all = np.concatenate([np.asarray(ti["t_mid"], np.float64) for ti in track_inputs.values()])
    w_all = np.concatenate([np.asarray(ti["w"], np.float64) for ti in track_inputs.values()])
    g = np.zeros((3, 3))
    w_tot = 0.0
    for a, b in layout:
        m = (t_all >= a) & (t_all < b)
        if np.count_nonzero(m) < 3:
            return None
        t = t_all[m] - ref_time_gps
        w = w_all[m]
        ws = float(np.sum(w))
        if not ws > 0.0:
            return None
        dphi = np.stack([2.0 * math.pi * t, math.pi * t * t, math.pi * t ** 3 / 3.0])
        dphi -= (dphi @ w / ws)[:, None]
        g += (dphi * w) @ dphi.T  # = ws x the segment's weighted covariance
        w_tot += ws
    return g / w_tot


def _profiled_metric(g: np.ndarray) -> np.ndarray:
    """2x2 (fd, fdd) metric with f maximised over (Schur complement of the f block)."""
    return g[1:, 1:] - np.outer(g[1:, 0], g[0, 1:]) / g[0, 0]


def _layout_weight(track_inputs: Mapping[str, Mapping[str, np.ndarray]], layout: np.ndarray) -> float:
    """Expected-signal weight (sum of SFT weights) of the SFTs whose mid-times fall inside ``layout``."""
    tot = 0.0
    for ti in track_inputs.values():
        tm = ti["t_mid"]
        if tm.size == 0:
            continue
        inside = np.zeros(tm.size, dtype=bool)
        for a, b in layout:
            inside |= (tm >= a) & (tm < b)
        tot += float(np.sum(ti["w"][inside]))
    return tot


@dataclass
class _ZoomStep:
    t_seg: float
    n_seg: int
    n_f: int
    n_fd: int
    n_fdd: int
    stat: float
    f: float
    fd: float
    fdd: float


def _zoom_grid(
    centre: tuple[float, float, float],
    half: np.ndarray,
    g_next: np.ndarray,
    *,
    mismatch: float,
    bounds: Sequence[tuple[float, float] | None],
) -> tuple[list[tuple[float, float, int]], float]:
    """Columns for the next zoom step: per dimension (lo, hi, n) for fd and fdd, and the f half-width.

    Steps follow the profiled (f-maximised) metric of the next step at ``mismatch`` per dimension; the region is
    ``centre +- half`` clipped to ``bounds`` (the original search box, where it is a plain range). Column counts are
    odd so that the centre is a column.
    """
    gp = _profiled_metric(g_next)
    out: list[tuple[float, float, int]] = []
    for k, d in enumerate((1, 2)):
        c = float(centre[d])
        h = float(half[d])
        lo, hi = c - h, c + h
        b = bounds[d]
        if b is not None:
            lo, hi = max(lo, b[0]), min(hi, b[1])
            if hi < lo:  # centre outside the box (should not happen): stay on the box edge nearest the centre
                lo = hi = min(max(c, b[0]), b[1])
        span = hi - lo
        gdd = float(gp[k, k])
        if span <= 0.0 or gdd <= 0.0:
            out.append((0.5 * (lo + hi), 0.5 * (lo + hi), 1))
            continue
        step = 2.0 * math.sqrt(mismatch / gdd)
        n = max(1, int(math.ceil(span / step)))
        if n % 2 == 0:
            n += 1
        if n == 1:
            out.append((0.5 * (lo + hi), 0.5 * (lo + hi), 1))
            continue
        mid = 0.5 * (lo + hi)
        out.append((mid - 0.5 * n * step, mid + 0.5 * n * step, n))
    return out, float(half[0])


def _half_widths(g_cur: np.ndarray, radius2: float, f_bins: float, t_cur: float) -> np.ndarray:
    """Bounding box of the mismatch ellipsoid ``x^T g x <= radius2`` (+ ``f_bins`` bins of ``1/t_cur`` in f)."""
    try:
        gi = np.linalg.inv(g_cur)
        diag = np.clip(np.diag(gi), 0.0, None)
    except np.linalg.LinAlgError:
        diag = 1.0 / np.clip(np.diag(g_cur), 1e-300, None)
    h = np.sqrt(radius2 * diag)
    h[0] += f_bins / max(t_cur, 1.0)
    return h


def _stage_lattice_mismatch(design: Design | None, g0: np.ndarray, p_default: int = 2) -> float:
    """Worst-case nearest-template mismatch of the final stage (rectangular corner, diagonal metric).

    Uses the final stage's explicit ``bank.step`` where present; a dimension without a step (unresolved) or no
    design counts the engine's default per-dimension mismatch ``pi^2 / (12 P^2)`` (plan.c ``derive``).
    """
    p = p_default
    steps: Sequence[float] = (0.0, 0.0, 0.0)
    if design is not None:
        st = design.raw_plan["stages"][-1]
        steps = list(st.get("bank", {}).get("step", (0.0, 0.0, 0.0))) + [0.0, 0.0, 0.0]
        sp_id = st.get("spectra")
        for sp in design.raw_plan.get("spectra", []):
            if isinstance(sp_id, str) and sp.get("id") == sp_id:
                p = int(sp.get("P", p_default))
    m_def = _PI2 / (12.0 * p * p)
    tot = 0.0
    for d in range(3):
        s = float(steps[d]) if d < len(steps) else 0.0
        tot += g0[d, d] * (0.5 * s) ** 2 if s > 0.0 else m_def
    return float(tot)


def _box_bounds(design: Design | None) -> list[tuple[float, float] | None]:
    """Per-dimension (lo, hi) bounding rectangle of the original search box in fd and fdd, else ``None``.

    ``range`` rules give their range; the ``age`` rules give ``fd in [-f_hi / tau, 0]`` and
    ``fdd in [0, k_hi f_hi / tau^2]``; other fdd rules (braking) give ``[0, span]`` from
    :func:`planner_shapes.box_fdd_span`. Measured: at r = T_win / T0 = 32 an unbounded fdd region of an unresolved
    final stage (+-2e-13 Hz/s at T0 = 0.75 d) drifts the zoom template out of the data band (engine prep EINVAL).
    """
    out: list[tuple[float, float] | None] = [None, None, None]
    if design is None:
        return out
    from . import planner_shapes as _shapes

    box = design.raw_plan["box"]
    f_hi = float(box["f"][1])
    fd = box.get("fd")
    if isinstance(fd, Mapping):
        if fd.get("rule") == "range":
            out[1] = (float(fd["lo"]), float(fd["hi"]))
        elif "tau_s" in fd:
            out[1] = (-f_hi / float(fd["tau_s"]), 0.0)
    fdd = box.get("fdd")
    if isinstance(fdd, Mapping):
        if fdd.get("rule") == "range":
            out[2] = (float(fdd["lo"]), float(fdd["hi"]))
        else:
            try:
                out[2] = (0.0, float(_shapes.box_fdd_span(box)))
            except Exception:
                out[2] = None
    return out


def _drift_bounds(
    centre: tuple[float, float, float], t_span: float, max_drift_hz: float
) -> list[tuple[float, float] | None]:
    """Fallback bounds without a design: fd / fdd offsets whose frequency drift over the window stays below
    ``max_drift_hz`` (``|dfd| T / 2 <= max_drift_hz``, ``|dfdd| T^2 / 8 <= max_drift_hz``)."""
    h1 = 2.0 * max_drift_hz / max(t_span, 1.0)
    h2 = 8.0 * max_drift_hz / max(t_span, 1.0) ** 2
    return [None, (centre[1] - h1, centre[1] + h1), (centre[2] - h2, centre[2] + h2)]


def _local_maxima(
    f: np.ndarray, fd: np.ndarray, fdd: np.ndarray, st: np.ndarray, half: np.ndarray, k: int
) -> list[tuple[float, float, float, float]]:
    """Up to ``k`` loudest templates, each excluding the templates within ``+-half`` of a louder one."""
    out: list[tuple[float, float, float, float]] = []
    alive = np.ones(st.size, dtype=bool)
    hz = np.where(half > 0.0, half, np.inf)
    while len(out) < k and np.any(alive):
        i = int(np.flatnonzero(alive)[np.argmax(st[alive])])
        out.append((float(st[i]), float(f[i]), float(fd[i]), float(fdd[i])))
        near = (np.abs(f - f[i]) <= hz[0]) & (np.abs(fd - fd[i]) <= hz[1]) & (np.abs(fdd - fdd[i]) <= hz[2])
        alive &= ~near
    return out


def _inherited_prep(design: Design | None) -> dict[str, Any]:
    """Prep keys a follow-up sub-plan takes from the search plan: the running-median floor estimator and
    the masked-bin fill, so the follow-up statistic has the same noise normalisation as the search."""
    prep = ((getattr(design, "raw_plan", None) or {}).get("prep") or {}) if design is not None else {}
    return {k: prep[k] for k in ("median_bias", "mask_fill") if k in prep}


def _metric_zoom(
    data: Data,
    *,
    ra_rad: float,
    dec_rad: float,
    ref_time_gps: float,
    cand: tuple[float, float, float],
    stat0: float,
    t0: float,
    n0: int,
    t_final: float,
    n_final: int,
    design: Design | None,
    mismatch: float,
    radius2: float | None,
    max_cols: int,
    max_steps: int,
    beam: int,
    p_fft: int,
    threads: int,
    device: str | None,
) -> tuple[list[_ZoomStep], int]:
    """Hierarchical zoom from the final stage (t0, n0) to (t_final, n_final) with a beam of ``beam`` seeds.

    Each step searches, around every seed, the seed's uncertainty region (bounding box of the mismatch ellipsoid
    ``R^2 = lattice term + chi2_3(0.99) / rho_hat^2`` in the previous step's (semi)coherent metric; step 0: the
    final stage's cell and the observed initial ``2F``; later steps: the zoom grid's own corner mismatch and the
    seed's ``2F``) on f (P = ``p_fft`` FFT), fd and fdd columns at the next step's profiled-metric spacing. The
    next seeds are the ``beam`` loudest distinct local maxima of the step (templates within a seed's quadratic
    box of a louder one are merged). The beam is needed because the quadratic metric fails along the f-fd-fdd
    ridge: noise can make a ridge template 25 % down (noise-free) the loudest of an intermediate step, and a
    region around it alone misses the truth. The next step's coherence time is the longest whose column count
    stays within ``max_cols`` (soft budget; at least 1.25x the current one for coherent steps, one segment fewer
    for semicoherent ones). Returns the steps (loudest template of each) and the final trial count (sum over
    the last step's seeds, or the initial region counted at the final resolution if larger).
    """
    prep_extra = _inherited_prep(design)
    bounds = _box_bounds(design)
    w0, w1 = data.window_gps
    drift = _drift_bounds(cand, float(w1 - w0), 0.02)
    bounds = [bounds[d] if bounds[d] is not None else drift[d] for d in range(3)]
    t_cur, n_cur = float(t0), int(n0)
    g_cur = _phase_metric(_segment_layout(data, ref_time_gps, t_cur, n_cur), ref_time_gps)
    rho2 = max(float(stat0) - 4.0 * n_cur, 4.0)
    r2_0 = float(radius2) if radius2 is not None else _stage_lattice_mismatch(design, g_cur) + _CHI2_3_Q99 / rho2
    seeds: list[tuple[tuple[float, float, float], float]] = [((float(cand[0]), float(cand[1]), float(cand[2])), r2_0)]
    h0 = _half_widths(g_cur, r2_0, 2.0, t_cur)
    span = float(n0) * float(t0)
    steps: list[_ZoomStep] = []
    n_trials = 1
    m_f = _PI2 / (12.0 * p_fft * p_fft)

    def _plan_step(t_next: float, n_next: int):
        g_next = _phase_metric(_segment_layout(data, ref_time_gps, t_next, n_next), ref_time_gps)
        last = t_next >= t_final * (1.0 - 1e-9) and n_next <= n_final
        m_step = 0.5 * mismatch if last else mismatch  # final step: finer fd/fdd spacing (mean loss ~ m/3 per dim)
        grids = []
        tot = 0
        for c, r2 in seeds:
            half = _half_widths(g_cur, r2, 2.0, t_cur)
            cols, hf = _zoom_grid(c, half, g_next, mismatch=m_step, bounds=bounds)
            grids.append((c, cols, hf))
            tot = max(tot, cols[0][2] * cols[1][2])
        return g_next, grids, tot

    for _ in range(max(1, int(max_steps))):
        if t_cur >= t_final * (1.0 - 1e-9) and n_cur <= n_final:
            break
        if n_final == 1 and n_cur == 1:
            q_max = t_final / t_cur
            ratios = np.geomspace(q_max, 1.25, 24) if q_max > 1.25 else np.array([q_max])
            options = [(min(t_final, t_cur * float(q)), 1) for q in ratios]
        elif n_final == 1:
            options = [(t_final, 1)] + [(span / n, n) for n in range(2, n_cur)]
        else:
            options = [(span / n, n) for n in range(n_final, n_cur)]
        if not options:
            break
        chosen = None
        for t_next, n_next in options:
            g_next, grids, tot = _plan_step(t_next, n_next)
            if tot <= max_cols:
                chosen = (t_next, n_next, g_next, grids)
                break
        if chosen is None:  # smallest step still over budget: take it anyway (soft budget)
            t_next, n_next = options[-1]
            g_next, grids, _ = _plan_step(t_next, n_next)
            chosen = (t_next, n_next, g_next, grids)
        t_next, n_next, g_next, grids = chosen
        pool: list[tuple[float, float, float, float]] = []
        best: _ZoomStep | None = None
        n_trials = 0
        m_grid = m_f + mismatch * 2.0
        r2_hint = m_grid + _CHI2_3_Q99 / max(rho2, 4.0)
        half_next = _half_widths(g_next, r2_hint, 0.5, t_next)
        for c, cols, hf in grids:
            (fd_lo, fd_hi, n_fd), (fdd_lo, fdd_hi, n_fdd) = cols
            arrs = _eval_zoom_box(
                data,
                ra_rad=ra_rad,
                dec_rad=dec_rad,
                ref_time_gps=ref_time_gps,
                f_lo=c[0] - hf,
                f_hi=c[0] + hf,
                fd_lo=fd_lo,
                fd_hi=fd_hi,
                n_fd=n_fd,
                fdd_lo=fdd_lo,
                fdd_hi=fdd_hi,
                n_fdd=n_fdd,
                n_seg=n_next,
                t_seg=t_next,
                threads=threads,
                device=device,
                prep_extra=prep_extra,
                p_fft=p_fft,
                return_all=True,
            )
            n_f = max(1, int(math.ceil(2.0 * hf * p_fft * t_next)))
            n_trials += n_f * n_fd * n_fdd
            fa, fda, fdda, sa = arrs
            if sa.size == 0:
                continue
            pool.extend(_local_maxima(fa, fda, fdda, sa, half_next, max(1, int(beam))))
            i = int(np.argmax(sa))
            if best is None or sa[i] > best.stat:
                best = _ZoomStep(
                    t_next, n_next, n_f, n_fd, n_fdd, float(sa[i]), float(fa[i]), float(fda[i]), float(fdda[i])
                )
        if best is None:
            break
        steps.append(best)
        # Next seeds: the beam loudest distinct maxima over all seeds' boxes
        pool.sort(key=lambda x: -x[0])
        uniq: list[tuple[float, float, float, float]] = []
        for s in pool:
            if all(
                not (abs(s[1] - u[1]) <= half_next[0] and abs(s[2] - u[2]) <= max(half_next[1], 0.0)
                     and abs(s[3] - u[3]) <= max(half_next[2], 0.0))
                for u in uniq
            ):
                uniq.append(s)
            if len(uniq) >= max(1, int(beam)):
                break
        t_cur, n_cur, g_cur = float(t_next), int(n_next), g_next
        rho2 = max(uniq[0][0] - 4.0 * n_cur, 4.0)
        seeds = [((s[1], s[2], s[3]), m_grid + _CHI2_3_Q99 / max(s[0] - 4.0 * n_cur, 4.0)) for s in uniq]
    # Look-elsewhere: the beam follows the loudest templates through all steps, so the final step's own box
    # undercounts the trials (measured: 21 % noise false survival at alpha = 1 % with the last box alone). Count
    # the initial uncertainty region at the final step's resolution instead (f: P-bins; fd, fdd: profiled spacing).
    if steps:
        lay_f = _segment_layout(data, ref_time_gps, steps[-1].t_seg, steps[-1].n_seg)
        gp_f = _profiled_metric(_phase_metric(lay_f, ref_time_gps))
        m_last = 0.5 * mismatch
        n_eff = 2.0 * h0[0] * p_fft * steps[-1].t_seg
        for k, d in enumerate((1, 2)):
            width = 2.0 * h0[d]
            b = bounds[d]
            if b is not None:
                width = min(width, b[1] - b[0])
            sp = 2.0 * math.sqrt(m_last / gp_f[k, k]) if gp_f[k, k] > 0 else float("inf")
            n_eff *= max(1.0, width / sp)
        n_trials = max(n_trials, int(math.ceil(n_eff)))
    return steps, max(1, n_trials)


def _eval_zoom_box(
    data: Data,
    *,
    ra_rad: float,
    dec_rad: float,
    ref_time_gps: float,
    f_lo: float,
    f_hi: float,
    fd_lo: float,
    fd_hi: float,
    n_fd: int,
    fdd_lo: float,
    fdd_hi: float,
    n_fdd: int,
    n_seg: int,
    t_seg: float,
    threads: int = 1,
    device: str | None = None,
    prep_extra: Mapping[str, Any] | None = None,
    min_half_hz: float = 4.0e-4,
    p_fft: int = 2,
    return_all: bool = False,
    select_x: float = 1.0,
    layout_only: bool = False,
) -> Any:
    """Directed single-stage search on an explicit (f, fd, fdd) box with ``n_fd x n_fdd`` provider columns.

    Columns are cell-centred in ``[fd_lo, fd_hi] x [fdd_lo, fdd_hi]`` (spectra ``fill_columns``); a dimension with
    one column is evaluated at its range centre. Returns ``(max_2F, f, fd, fdd)`` of the loudest template with
    ``f_lo <= f <= f_hi``. The engine box is widened to at least ``+-min_half_hz`` around the centre: the band
    series is sampled at 1.25x the tile width, and boxes below ~2e-4 Hz half-width leave too few samples per
    segment (measured: a +-1e-5 Hz box returns 2F 37 instead of 490 on a noise-free signal); the maximum is
    still taken over the requested f range only, so the trials count of the caller stays exact.
    ``return_all=True`` returns the arrays ``(f, fd, fdd, 2F)`` of all templates in the requested f range instead.
    ``select_x`` is the stage threshold: only templates with ``2F >= select_x`` are returned (the default 1.0 keeps
    all; the peak-width probe raises it to bound the output at long coherence times and large ``P``).
    ``layout_only=True`` runs nothing and returns the ``(n_seg, 2)`` GPS edges of the segments this call's engine
    run uses (:func:`_engine_layout`), or None.
    """
    from . import plan as _plan

    w0, w1 = data.window_gps
    t_span = float(w1 - w0)
    f_lo_cov, f_hi_cov = data.f_range
    keep_lo, keep_hi = float(f_lo), float(f_hi)
    f_mid = 0.5 * (keep_lo + keep_hi)
    half = max(0.5 * (keep_hi - keep_lo), float(min_half_hz))
    f_lo = max(f_lo_cov + 1e-4, f_mid - half)
    f_hi = min(f_hi_cov - 1e-4, f_mid + half)
    fd_c = 0.5 * (fd_lo + fd_hi)
    fdd_c = 0.5 * (fdd_lo + fdd_hi)
    if f_hi <= f_lo:
        return None if layout_only else (0.0, 0.5 * (f_lo + f_hi), fd_c, fdd_c)
    n_fd = max(1, int(n_fd))
    n_fdd = max(1, int(n_fdd))
    if n_fd == 1:
        fd_lo = fd_hi = fd_c
    if n_fdd == 1:
        fdd_lo = fdd_hi = fdd_c
    if n_fd == 1 and n_fdd > 1 and fdd_hi > fdd_lo:
        # the engine's bank needs an fd step when it steps in fdd (bank.c bank_gen: dimensions are a prefix f, fd,
        # fdd; a degenerate fd range gives VN_EINVAL): one cell-centred fd column of width 1e-6 / T^2 (a millionth of
        # an fd resolution cell) keeps the column exactly at fd_c
        eps = 0.5e-6 / max(float(t_seg), 1.0) ** 2
        fd_lo, fd_hi = fd_c - eps, fd_c + eps
    plan_doc = {
        "schema": "vernier-plan/1",
        "meta": {"name": "followup_zoom_metric"},
        "box": {
            "sky": {"ra": float(ra_rad), "dec": float(dec_rad)},
            "ref_time_gps": float(ref_time_gps),
            "f": [float(f_lo), float(f_hi)],
            "fd": {"rule": "range", "lo": float(fd_lo), "hi": float(fd_hi)},
            "fdd": {"rule": "range", "lo": float(fdd_lo), "hi": float(fdd_hi)},
            "pad": "R2",
        },
        "data": {
            "detectors": list(data.detectors),
            "window_gps": [float(w0), float(w1)],
            "T_read": t_span,
            "T_sft": float(data.T_sft),
            "layout_sha256": data.layout_sha256,
            "noise": data.noise,
            "line_mask_sha256": data.layout["line_mask_sha256"],
        },
        "prep": {
            "resampler": {"kind": "wls", "taps": 12},
            "fs_over_band": 1.25,
            "dechirp": "tile_centre",
            "merge_detectors": True,
            "tile": {"df_hz": float(f_hi - f_lo), "halo_hz": "auto"},
            **dict(prep_extra or {}),  # the search's median_bias / mask_fill
        },
        "spectra": [
            {
                "id": "s0",
                "kind": "fstat_seg",
                "emit": "power",
                "T_seg": float(t_seg),
                "segments": {"select": "central", "count": int(n_seg)},
                "P": int(p_fft),
                "cols": {"fd": int(n_fd), "fdd": int(n_fdd)},
            }
        ],
        "stages": [
            {
                "k": 0,
                "T": float(t_seg),
                "L": float(n_seg) * float(t_seg),
                "N": int(n_seg),
                "spectra": "s0",
                "combine": {"kind": "MAXPLUS_TRACK", "variant": "vanherk"},
                "wander": {"delta": [0, 0], "J": 0},
                "bank": {"kind": "fftgrid", "shift": "none", "rng_stream": 0},
                "select": {"kind": "union_final", "x": float(select_x), "alpha": 0.01},
            }
        ],
        "rng": {"seed": 2026, "generator": "philox4x32-10"},
    }
    _plan.validate(plan_doc)
    if layout_only:
        return _engine_layout(plan_doc, data, ra_rad, dec_rad)
    des = Design(plan_doc, certificate=None, device=device or "cpu", validate=False)
    res = des.run(data, threads=threads, device=device)
    cands = res.candidates
    empty = np.zeros(0)
    if len(cands) == 0:
        return (empty, empty, empty, empty) if return_all else (0.0, f_mid, fd_c, fdd_c)
    fa = np.asarray(cands.f, dtype=np.float64)
    sa = np.asarray(cands.stat, dtype=np.float64)
    sel = np.flatnonzero((fa >= keep_lo) & (fa <= keep_hi))
    if return_all:
        fd_all = np.asarray(cands.fd, dtype=np.float64)
        fdd_all = np.asarray(cands.fdd, dtype=np.float64)
        return fa[sel], fd_all[sel], fdd_all[sel], sa[sel]
    if sel.size == 0:
        return 0.0, f_mid, fd_c, fdd_c
    i = int(sel[np.argmax(sa[sel])])
    return float(sa[i]), float(fa[i]), float(np.asarray(cands.fd)[i]), float(np.asarray(cands.fdd)[i])


# ---------------------------------------------------------------------------------------------------------------
# Single-detector consistency test: per-detector 2F_X at a common template against the antenna-pattern cone
# ---------------------------------------------------------------------------------------------------------------

# Calibration (2509 synthetic signals + real O4a injections): antenna-pattern cone test,
# veto when the likelihood ratio of the per-detector 2F_X against the cone exceeds SD_LR_THRESHOLD (asymptotically
# chi^2_1 for a signal on the boundary of a degenerate cone: ~2e-3); the cone is widened by SD_TOLERANCE (relative
# per-detector loss a signal may show beyond the antenna / noise-weight prediction: template offset on differently
# gapped data, noise-floor estimates; signals needed < 0.25: largest LR 7.3 at 0.25, 12.9 at 0).
SD_LR_THRESHOLD = 9.5
SD_TOLERANCE = 0.25
# Amplitude consistency: D = sum_X 2F_X - 2F (same template, same segments) is chi^2_{4N(n_det - 1)} for a signal at the
# exact template; veto when D exceeds the SD_ALPHA upper quantile of chi^2 with noncentrality SD_MISMATCH x rho_hat^2
# (differential template loss between detectors with different gaps / antenna weighting over the coherence time;
# the signals needed at most 0.008, loud ones (2F up to 3e4) at most 0.002).
SD_ALPHA = 1.0e-3
SD_MISMATCH = 0.03
SD_MIN_OVERLAP = 0.98


def _sft_inv_noise(data: Data, det: str, f_hz: float, half_bins: int = 64) -> np.ndarray:
    """Per-SFT inverse noise floor ``1 / S_n`` of detector ``det`` around ``f_hz`` (order of ``data._t_start_by_det``).

    ``noise="known"``: from the per-SFT ``sqrt_sn`` of array data or the detector's ``sqrt_sn``. Running median: the
    median SFT power over ``+-half_bins`` bins around ``f_hz`` (LAL median bias ``ln 2``; the common factor cancels in
    the ratios this is used for), so detectors and SFTs are weighted as the engine's noise weights weight them."""
    ts = np.asarray(data._t_start_by_det[det], dtype=np.float64)
    i_det = list(data.detectors).index(det)
    arr = data._arrays_by_det.get(det) if data._source == "arrays" else None
    if data.noise == "known":
        if arr is not None and arr.get("sqrt_sn") is not None and np.ndim(arr["sqrt_sn"]) == 1:
            sn = np.asarray(arr["sqrt_sn"], dtype=np.float64)
            return 1.0 / np.maximum(sn * sn, 1e-300)
        if data.sqrt_sn is not None:
            return np.full(ts.size, 1.0 / max(float(data.sqrt_sn[i_det]) ** 2, 1e-300))
        return np.ones(ts.size)
    t_sft = float(data.T_sft)
    kc = int(round(float(f_hz) * t_sft))
    out = np.ones(ts.size)
    if arr is not None:
        bins = np.asarray(arr["bins"])
        k0 = int(arr["k0"])
        a = max(0, kc - int(half_bins) - k0)
        b = min(bins.shape[1], kc + int(half_bins) + 1 - k0)
        if b - a >= 8:
            p = np.abs(bins[:, a:b].astype(np.complex128)) ** 2
            med = np.median(p, axis=1)
            out = np.where(med > 0, math.log(2.0) / np.maximum(med, 1e-300), 0.0)
        return out
    hdrs = sorted(data._headers_by_det.get(det, []), key=lambda h: h.t_start)
    pos = {float(t): i for i, t in enumerate(ts)}
    for h in hdrs:
        i = pos.get(float(h.t_start))
        if i is None:
            continue
        ka = max(h.k0, kc - int(half_bins))
        kb = min(h.k0 + h.n_bins, kc + int(half_bins) + 1)
        if kb - ka < 8:
            continue
        with open(h.path, "rb") as fh:
            fh.seek(h.data_offset + 8 * (ka - h.k0))
            raw = np.frombuffer(fh.read(8 * (kb - ka)), dtype="<c8")
        med = float(np.median(raw.real.astype(np.float64) ** 2 + raw.imag.astype(np.float64) ** 2))
        out[i] = math.log(2.0) / med if med > 0 else 0.0
    return out


def _antenna_matrix(tab: Any, t_start: np.ndarray, inv_sn: np.ndarray, t_sft: float, segs: np.ndarray | None) -> np.ndarray:
    """Noise-weighted antenna-pattern matrix ``K = sum_alpha f_alpha w_alpha [[a^2, a b], [a b, b^2]]`` of one detector
    over the SFTs inside the segments ``segs`` (GPS edges; ``f_alpha`` = overlap fraction of SFT alpha, ``w = 1/S_n``,
    ``a, b`` at the SFT mid-time). A signal with amplitude matrix ``P`` (PSD 2x2: ``h0``, ``cos iota``, ``psi`` folded
    together) gives this detector the noncentrality ``rho_X^2 = tr(K_X P)`` (JKS; the same ``P`` for all detectors)."""
    from . import ephem as _ephem

    ts = np.asarray(t_start, dtype=np.float64)
    if segs is None or ts.size == 0:
        frac = np.ones(ts.size)
    else:
        frac = np.zeros(ts.size)
        for s0, s1 in np.asarray(segs, dtype=np.float64).reshape(-1, 2):
            frac += np.clip(np.minimum(ts + t_sft, s1) - np.maximum(ts, s0), 0.0, t_sft) / t_sft
    sel = frac > 0
    if not np.any(sel):
        return np.zeros((2, 2))
    _, _, a_t, b_t = _ephem.evaluate(tab, ts[sel] + 0.5 * t_sft)
    a_t = np.asarray(a_t, dtype=np.float64)
    b_t = np.asarray(b_t, dtype=np.float64)
    w = frac[sel] * np.asarray(inv_sn, dtype=np.float64)[sel]
    return np.array([[np.sum(w * a_t * a_t), np.sum(w * a_t * b_t)], [np.sum(w * a_t * b_t), np.sum(w * b_t * b_t)]])


def _ncx2_logpdf(x: float, k: int, lam: np.ndarray) -> np.ndarray:
    """``log`` density of ``chi^2_k(lam)`` at ``x`` for an array of noncentralities (stable for large ``lam x``)."""
    from scipy.special import ive
    from scipy.stats import chi2 as _c2

    lam = np.asarray(lam, dtype=np.float64)
    xx = max(float(x), 1e-12)
    lp = np.maximum(lam, 1e-300)
    z = np.sqrt(lp * xx)
    nu = 0.5 * k - 1.0
    val = math.log(0.5) - 0.5 * (xx + lp) + 0.5 * nu * np.log(xx / lp) + np.log(np.maximum(ive(nu, z), 1e-300)) + z
    return np.where(lam <= 1e-9, float(_c2.logpdf(xx, k)), val)


def _max_over_nc(fun: Any, hi: float) -> tuple[float, float]:
    """Maximum of ``fun(t)`` over ``t >= 0`` (``t = 0`` included): log grid to ``hi`` plus a refinement around the best
    grid point. Returns ``(max, argmax)``."""
    g = np.concatenate([[0.0], np.geomspace(1e-3, max(hi, 1.0), 240)])
    v = fun(g)
    j = int(np.argmax(v))
    a, b = g[max(j - 1, 0)], g[min(j + 1, g.size - 1)]
    g2 = np.linspace(a, b, 81)
    v2 = fun(g2)
    j2 = int(np.argmax(v2))
    return (float(v2[j2]), float(g2[j2])) if v2[j2] >= v[j] else (float(v[j]), float(g[j]))


@dataclass
class _SdPair:
    """Likelihood-ratio test of one detector pair (see :func:`_sd_pair_lr`)."""

    det_x: str
    det_y: str
    lr: float
    share_x: float
    share_lo: float
    share_hi: float


def _sd_pair_lr(x_x: float, x_y: float, k_x: np.ndarray, k_y: np.ndarray, dof: int, tol: float) -> tuple[float, float, float, float]:
    """Likelihood ratio of the pair ``(2F_X, 2F_Y)`` against the signal model.

    Model: ``2F_X ~ chi^2_dof(rho_X^2)`` independently (separate detector noise, common template), and for a signal
    ``rho_X^2 / rho_Y^2 = tr(K_X P) / tr(K_Y P)`` for some PSD ``P``, i.e. inside ``[r_lo, r_hi]``, the generalised
    eigenvalues of ``(K_X, K_Y)``, widened to ``[r_lo (1 - tol), r_hi / (1 - tol)]``. Returns ``(LR, share_x,
    share_lo, share_hi)``: ``LR = 2 [max_free ln L - max_cone ln L]`` (0 inside the cone), the observed share
    ``rho_X^2 / (rho_X^2 + rho_Y^2)`` of the unconstrained fit, and the share range the widened cone allows."""
    try:
        ev = np.linalg.eigvals(np.linalg.solve(k_y, k_x)).real
    except np.linalg.LinAlgError:
        return 0.0, float("nan"), 0.0, 1.0
    if not np.all(np.isfinite(ev)) or np.min(ev) <= 0.0:
        return 0.0, float("nan"), 0.0, 1.0
    r_lo = float(np.min(ev)) * (1.0 - float(tol))
    r_hi = float(np.max(ev)) / (1.0 - float(tol))
    hi = 4.0 * (max(x_x, x_y) + 10.0 * dof)
    lx, tx = _max_over_nc(lambda t: _ncx2_logpdf(x_x, dof, t), hi)
    ly, ty = _max_over_nc(lambda t: _ncx2_logpdf(x_y, dof, t), hi)
    share = tx / (tx + ty) if tx + ty > 0 else 0.5
    s_lo, s_hi = r_lo / (1.0 + r_lo), r_hi / (1.0 + r_hi)
    if tx + ty <= 0.0 or (r_lo * ty <= tx <= r_hi * ty):
        return 0.0, share, s_lo, s_hi
    r = r_lo if tx < r_lo * ty else r_hi
    lc, _ = _max_over_nc(lambda t: _ncx2_logpdf(x_x, dof, r * t) + _ncx2_logpdf(x_y, dof, t), hi)
    return max(0.0, 2.0 * (lx + ly - lc)), share, s_lo, s_hi


def _sd_consistency(
    data: Data,
    sd_views: Mapping[str, Data],
    tabs: Sequence[Any],
    *,
    ra_rad: float,
    dec_rad: float,
    ref_time_gps: float,
    peak: tuple[float, float, float],
    t_seg: float,
    n_seg: int,
    p_fft: int,
    tol: float,
    alpha: float = SD_ALPHA,
    mismatch: float = SD_MISMATCH,
    threads: int = 1,
    device: str | None = None,
    prep_extra: Mapping[str, Any] | None = None,
) -> dict[str, Any] | None:
    """Per-detector ``2F_X`` at the multi-detector template, the amplitude-consistency statistic and the
    antenna-pattern likelihood-ratio test.

    Amplitude consistency: with ``x_X`` the detectors' matched-filter 4-vectors (covariance ``M_X``) and
    ``A_X = M_X^-1 x_X`` their amplitude estimates, ``sum_X 2F_X - 2F = sum_X x_X^T M_X^-1 x_X - x^T M^-1 x`` (``x =
    sum x_X``, ``M = sum M_X``) is the chi^2 of the scatter of the ``A_X`` about their weighted mean, i.e.
    ``chi^2_{4 N (n_det - 1)}`` (central) for a signal at the exact template, whatever its amplitude and the antenna
    patterns; an artefact in one detector, or lines with unrelated phases in several, inflate it. A template offset
    makes the detectors' estimates differ in proportion to the signal (different gaps / antenna weighting over the
    coherence time), so the threshold is the ``alpha`` upper quantile of ``chi^2`` with noncentrality
    ``mismatch x max(0, 2F - 4N)``. Needs the same segments in the multi- and single-detector calls (``D`` is
    reported but not used when the detectors' segment overlap with the multi-detector call is below
    SD_MIN_OVERLAP).

    The multi-detector statistic is evaluated on a small f strip (``+-2 / T_seg``) at the candidate's (fd, fdd); its
    loudest template within half a bin of ``peak`` is the common template, and every detector's ``2F_X`` is read at
    that template from the same strip on the single-detector data (no per-detector maximisation, so a noise-level
    detector stays at noise level). ``K_X`` is computed on the segments each single-detector engine call uses.
    Returns a dict with ``stage`` geometry, ``multi``, ``stats`` (per detector), ``lr`` (max over detector pairs),
    ``pair``, ``share`` / ``share_lo`` / ``share_hi`` of the first detector of the worst pair, or None when not
    evaluable (fewer than two detectors with data)."""
    f0, fd0, fdd0 = (float(v) for v in peak)
    t_seg = float(t_seg)
    half = 2.0 / max(t_seg, 1.0)
    kw = dict(ra_rad=ra_rad, dec_rad=dec_rad, ref_time_gps=ref_time_gps, f_lo=f0 - half, f_hi=f0 + half,
              fd_lo=fd0, fd_hi=fd0, n_fd=1, fdd_lo=fdd0, fdd_hi=fdd0, n_fdd=1, n_seg=int(n_seg), t_seg=t_seg,
              threads=threads, device=device, prep_extra=prep_extra, p_fft=int(p_fft), return_all=True,
              select_x=0.0)
    fm, _, _, sm = _eval_zoom_box(data, **kw)
    if fm.size == 0:
        return None
    near = np.flatnonzero(np.abs(fm - f0) <= 0.5 / t_seg)
    if near.size == 0:
        near = np.array([int(np.argmin(np.abs(fm - f0)))])
    i = int(near[np.argmax(sm[near])])
    f_c = float(fm[i])
    df_grid = 1.0 / (max(int(p_fft), 1) * t_seg)
    stats: dict[str, float] = {}
    kmat: dict[str, np.ndarray] = {}
    overlap: dict[str, float] = {}
    grid_ok = True
    by_tab = dict(zip(data.detectors, tabs))
    segs_m = _eval_zoom_box(data, **{**kw, "return_all": False}, layout_only=True)
    for det, view in sd_views.items():
        fx, _, _, sx = _eval_zoom_box(view, **kw)
        if fx.size == 0:
            continue
        j = int(np.argmin(np.abs(fx - f_c)))
        if abs(float(fx[j]) - f_c) > 0.01 * df_grid:
            grid_ok = False
        stats[det] = float(sx[j])
        segs = _eval_zoom_box(view, **{**kw, "return_all": False}, layout_only=True)
        if segs is not None and segs_m is not None:
            # share of the detector's segment time inside the multi-detector call's segments: a single-detector band
            # series spans that detector's SFTs only, so the engine may partition it differently (short segments
            # can then select another block). The test stays valid (K_X is taken on the detector's own segments
            # and a CW's rho_X^2 = tr(K_X P) holds on any segment set); only its power against time-limited
            # artefacts can drop.
            tot = float(np.sum(segs[:, 1] - segs[:, 0]))
            ov = sum(max(0.0, min(a1, b1) - max(a0, b0)) for a0, a1 in segs for b0, b1 in segs_m)
            overlap[det] = round(ov / tot, 4) if tot > 0 else 0.0
        inv = _sft_inv_noise(view, det, f_c)
        kmat[det] = _antenna_matrix(by_tab[det], np.asarray(view._t_start_by_det[det], np.float64), inv,
                                    float(data.T_sft), segs)
    dets = [d for d in data.detectors if d in stats and np.trace(kmat[d]) > 0.0]
    if len(dets) < 2:
        return None
    from scipy.stats import chi2 as _c2, ncx2 as _nc2

    dof = 4 * int(n_seg)
    d_stat = float(sum(stats[d] for d in dets) - float(sm[i])) if len(dets) == len(stats) else float("nan")
    d_dof = dof * (len(dets) - 1)
    nc = float(mismatch) * max(0.0, float(sm[i]) - dof)
    d_thr = float(_nc2.isf(float(alpha), d_dof, nc)) if nc > 0.0 else float(_c2.isf(float(alpha), d_dof))
    d_usable = bool(math.isfinite(d_stat) and (not overlap or min(overlap.values()) >= SD_MIN_OVERLAP))
    worst: _SdPair | None = None
    for a in range(len(dets)):
        for b in range(a + 1, len(dets)):
            dx, dy = dets[a], dets[b]
            lr, sh, slo, shi = _sd_pair_lr(stats[dx], stats[dy], kmat[dx], kmat[dy], dof, tol)
            if worst is None or lr > worst.lr:
                worst = _SdPair(dx, dy, lr, sh, slo, shi)
    assert worst is not None
    return {
        "T_seg": t_seg, "N": int(n_seg), "f": f_c, "multi": float(sm[i]),
        "stats": {d: round(v, 3) for d, v in stats.items()},
        "K": {d: [round(float(kmat[d][0, 0]), 6), round(float(kmat[d][0, 1]), 6), round(float(kmat[d][1, 1]), 6)]
              for d in dets},
        "lr": round(worst.lr, 3), "pair": [worst.det_x, worst.det_y], "share": round(worst.share_x, 4),
        "share_lo": round(worst.share_lo, 4), "share_hi": round(worst.share_hi, 4), "grid_ok": grid_ok,
        "overlap": overlap, "D": round(d_stat, 3), "D_thr": round(d_thr, 3), "D_dof": int(d_dof),
        "D_usable": d_usable,
    }


# Peak-width test calibration (1407 injected signals surviving the zoom: Gaussian + gapped O3, N0 = 1 at r = 2-16,
# N0 = 4 -> 2 and -> 1, loud signals to rho^2 ~ 3e4): R max 2.10, edge fraction max 0.19; R > 2.5 or edge > 0.5
# dismisses 0 / 1407 (95 % upper bound 0.26 %, 0 in every case).
PEAK_WIDTH_MAX = 2.5
PEAK_WIDTH_EDGE_MAX = 0.5
_PROBE_SAMPLES = 1.5e7  # probe: spectral samples per engine call (~0.25 GB)
_PROBE_KEEP = 60.0  # probe output: templates with 2F >= 2F_ref - 60 (dropped posterior weights < e^-30)
_PROBE_P = (4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24, 32, 36, 40, 48, 64)


@dataclass
class _PeakWidth:
    """Result of :func:`_peak_width_probe` (see there)."""

    volume_ratio: float
    log_volume_ratio: float
    edge_fraction: float
    stat_peak: float
    rho2: float
    dims: str
    n_templates: int
    p_fft: int
    log_evidence: float
    f_shifts: int = 1
    resolved: bool = True


def _peak_width_probe(
    data: Data,
    *,
    ra_rad: float,
    dec_rad: float,
    ref_time_gps: float,
    peak: tuple[float, float, float],
    stat: float,
    t_seg: float,
    n_seg: int,
    bounds: Sequence[tuple[float, float] | None],
    k2: float = 25.0,
    spacing_sigma: float = 1.0,
    max_cols: int = 256,
    max_recentre: int = 3,
    max_fshift: int = 4,
    start_mismatch: float = 0.1,
    track_inputs: Mapping[str, Mapping[str, np.ndarray]] | None = None,
    threads: int = 1,
    device: str | None = None,
    prep_extra: Mapping[str, Any] | None = None,
) -> _PeakWidth | None:
    """Posterior-volume ("peak width") probe of a candidate at coherence time ``t_seg`` with ``n_seg`` segments.

    After Martins et al. 2025 (arXiv 2508.18204, sect. "Search volume compression"): with the posterior
    ``p(theta) ~ exp(2F(theta) / 2)``, an astrophysical signal of observed excess ``rho^2 = 2F_max - 4 N`` has a
    Gaussian peak of covariance ``(rho^2 G)^-1`` (``G`` = (semi)coherent phase metric of the segment layout), so its
    posterior volume in metric units is ``V_exp = (2 pi / rho^2)^(d / 2)``; disturbances that do not follow the
    CW phase model (lines, time-limited artefacts) have wider, flatter peaks (Martins et al.: "lack of pronounced
    peaks"). The probe evaluates a fine grid on the bounding box of ``rho^2 x^T G x <= k2`` around ``peak`` (f on an
    FFT grid with ``P`` chosen for a spacing of ``spacing_sigma`` conditional sigmas, fd / fdd columns likewise) and
    returns ``R = V_post / V_exp`` with ``V_post = sum_i exp((2F_i - 2F_max) / 2) dV`` (Riemann sum, exact to < 1e-3
    for spacings <= 1.5 sigma). The grid is axis-aligned at ``ref_time_gps``; a
    dimension whose probe range would exceed half the search box's width in that dimension (unresolved, e.g. fdd
    at short ``t_seg``) or that the box fixes is held at the peak value and the conditional sub-metric of the other
    dimensions is used. ``edge_fraction`` is the posterior mass on the faces of the probe box (~1e-5 for a
    signal; large for ridges and plateaus). ``log_evidence`` = ``(2F_max - 4 N) / 2 + ln V_post`` (Martins et al.'s
    ``ln Z`` with the noise expectation subtracted, prior volume omitted; recorded, not used by the veto).
    Beyond ``P = 64`` (``rho^2`` above ~5000) up to ``max_fshift`` f grids shifted by a fraction of a bin are
    interleaved; ``resolved`` is False when the f spacing still exceeds 2 conditional sigmas (the Riemann sum then
    overstates the volume, so the veto must not act). The engine output is thresholded at ``2F_ref - 60``.
    With ``track_inputs`` (the follow-up's per-SFT signal weights) the metric is :func:`_weighted_phase_metric`
    (gaps and noise weights of real data; the unweighted metric overstated R by ~20 % on O4a injections).
    Returns ``None`` when the probe cannot run (non-positive metric, empty grid).
    """
    layout = _segment_layout(data, ref_time_gps, t_seg, n_seg)
    # the grid and the metric use the follow-up's reference epoch (the engine refuses some off-centre epochs,
    # VN_EINVAL; the metric volume is epoch-invariant, only the box's axis alignment changes)
    c = np.array([float(x) for x in peak])
    g = _weighted_phase_metric(layout, ref_time_gps, track_inputs) if track_inputs else None
    if g is None:
        g = _phase_metric(layout, ref_time_gps)
    n_seg = int(n_seg)

    def _geometry(rho2: float, k2: float):
        # bounds are given at ref_time_gps; their widths are epoch-invariant for fdd and nearly so for fd
        free = [0]
        for d in (1, 2):
            b = bounds[d]
            width = (b[1] - b[0]) if b is not None else math.inf
            if width <= 0.0:
                continue
            sub = free + [d]
            try:
                gi = np.linalg.inv(g[np.ix_(sub, sub)])
            except np.linalg.LinAlgError:
                continue
            if 2.0 * math.sqrt(max(k2 * gi[-1, -1] / rho2, 0.0)) <= 0.5 * width:
                free.append(d)
        gs = g[np.ix_(free, free)]
        try:
            gsi = np.linalg.inv(gs)
            det = float(np.linalg.det(gs))
        except np.linalg.LinAlgError:
            return None
        if not (det > 0.0) or np.any(np.diag(gsi) <= 0.0):
            return None
        half = {d: math.sqrt(k2 * gsi[i, i] / rho2) for i, d in enumerate(free)}
        sig_c = {d: 1.0 / math.sqrt(rho2 * gs[i, i]) for i, d in enumerate(free)}
        ncol = {}
        for d in (1, 2):
            ncol[d] = max(5, (int(math.ceil(2.0 * half[d] / (spacing_sigma * sig_c[d]))) + 1) | 1) if d in half else 1
        while ncol[1] * ncol[2] > max(25, int(max_cols)):  # column budget: shrink the longer side (stays odd, >= 5)
            k = 1 if ncol[1] >= ncol[2] else 2
            ncol[k] -= 2
        p_need = 1.0 / (spacing_sigma * sig_c[0] * t_seg)
        p_fft = next((p for p in _PROBE_P if p >= p_need), _PROBE_P[-1])  # schema: 2-3-5 smooth P <= 64
        # beyond P = 64 (rho^2 >~ 5000): interleave up to max_fshift f grids shifted by 1 / n_sh of a bin
        n_sh = int(min(max(1, int(max_fshift)), max(1, math.ceil(p_need / p_fft - 1e-9))))
        resolved = p_need / (p_fft * n_sh) <= 2.0  # f spacing <= 2 conditional sigmas (Riemann sum error < 2 %)
        return free, det, half, ncol, p_fft, n_sh, resolved

    rho2_grid = max(float(stat) - 4.0 * n_seg, 4.0)
    s_ref = float(stat)
    # locating pass: the zoom's best template can sit sqrt(m rho^2) sigma from the peak (m ~ 0.1, its last grid),
    # beyond the +-5 sigma box at rho^2 >~ 250; a first box of k2 = start_mismatch rho^2 finds the peak, the
    # following passes measure it (the locating pass never gives the result)
    k2_first = max(float(k2), float(start_mismatch) * rho2_grid)
    coarse = k2_first > float(k2)
    n_pass = max(1, int(max_recentre)) + 1 + int(coarse)
    sa = np.zeros(0)
    for _pass in range(n_pass):
        k2_pass = k2_first if (coarse and _pass == 0) else float(k2)
        geo = _geometry(rho2_grid, k2_pass)
        if geo is None:
            return None
        free, det, half, ncol, p_fft, n_sh, resolved = geo
        rng = {}
        for d in (1, 2):
            if ncol[d] > 1:
                s = 2.0 * half[d] / (ncol[d] - 1)
                rng[d] = (c[d] - half[d] - 0.5 * s, c[d] + half[d] + 0.5 * s, s)
            else:
                rng[d] = (c[d], c[d], 0.0)
        df = 1.0 / (p_fft * float(t_seg))
        # engine memory: every column's spectrum is held at once (n_seg x 1.25 x tile width x T x P samples per
        # column; 15 MB per column at T = 236 d, P = 64), so the columns go in chunks of <= _PROBE_SAMPLES
        per_col = n_seg * 1.25 * max(2.0 * half[0], 2.0 * 4.0e-4) * float(t_seg) * p_fft
        per_call = max(2, int(_PROBE_SAMPLES // max(per_col, 1.0)))
        # the engine refuses one fd column (lo = hi) with several fdd columns (VN_EINVAL): fd chunks hold >= 2
        # columns (balanced sizes), and with fd held fixed the fdd columns go one per call
        if ncol[1] == 1:
            fd_chunks = [(0, 1)]
            k_fdd = 1
        else:
            k_fdd = min(ncol[2], max(1, per_call // 2))
            k_fd = max(2, min(ncol[1], per_call // k_fdd))
            m = max(1, -(-ncol[1] // k_fd))
            m = min(m, ncol[1] // 2)
            edges = [round(i * ncol[1] / m) for i in range(m + 1)]
            fd_chunks = [(edges[i], edges[i + 1] - edges[i]) for i in range(m)]
        parts = []
        for j in range(n_sh):
            sh = j * df / n_sh
            for a, nb in fd_chunks:
                for b in range(0, ncol[2], k_fdd):
                    nc = min(k_fdd, ncol[2] - b)
                    s1, s2 = rng[1][2], rng[2][2]
                    parts.append(_eval_zoom_box(
                        data,
                        ra_rad=ra_rad,
                        dec_rad=dec_rad,
                        ref_time_gps=ref_time_gps,
                        f_lo=c[0] - half[0] + sh,
                        f_hi=c[0] + half[0] + sh,
                        fd_lo=rng[1][0] + a * s1,
                        fd_hi=rng[1][0] + (a + nb) * s1,
                        n_fd=nb,
                        fdd_lo=rng[2][0] + b * s2,
                        fdd_hi=rng[2][0] + (b + nc) * s2,
                        n_fdd=nc,
                        n_seg=n_seg,
                        t_seg=float(t_seg),
                        threads=threads,
                        device=device,
                        prep_extra=prep_extra,
                        p_fft=p_fft,
                        return_all=True,
                        select_x=max(1.0, s_ref - _PROBE_KEEP),
                    ))
        fa, fda, fdda, sa = (np.concatenate([q[i] for q in parts]) for i in range(4))
        if sa.size < 3:
            # stat overstated the peak: keep every template (unless that output would be too large)
            n_out = max(2.0 * half[0], 2.0 * 4.0e-4) * p_fft * float(t_seg) * ncol[1] * ncol[2] * n_sh
            if s_ref - _PROBE_KEEP > 1.0 and _pass + 1 < n_pass and n_out <= 2.0e7:
                s_ref = 0.0
                continue
            return None
        i_max = int(np.argmax(sa))
        s_ref = float(sa[i_max])
        rho2_hat = max(s_ref - 4.0 * n_seg, 4.0)
        new_c = np.array([float(fa[i_max]), float(fda[i_max]), float(fdda[i_max])])
        # another pass while the grid was sized for a different rho^2 (> 30 % off) or the maximum sits in the outer
        # 40 % of the box in a probed dimension (the zoom's last grid is coarser than the peak of a loud candidate:
        # offsets of ~10 sigma at rho^2 ~ 1000)
        off = max(abs(new_c[d] - c[d]) / half[d] for d in half)
        resize = abs(rho2_hat / rho2_grid - 1.0) > 0.3
        if ((off <= 0.6 and not resize) and not (coarse and _pass == 0)) or _pass + 1 == n_pass:
            break
        rho2_grid = rho2_hat
        c = np.array([new_c[0], new_c[1] if 1 in half else c[1], new_c[2] if 2 in half else c[2]])
    smax = float(np.max(sa))
    rho2_hat = max(smax - 4.0 * int(n_seg), 4.0)
    w = np.exp(0.5 * (sa.astype(np.float64) - smax))
    dvol = df / n_sh * math.sqrt(det)
    for d in (1, 2):
        if ncol[d] > 1:
            dvol *= rng[d][2]
    v_post = float(np.sum(w)) * dvol
    v_exp = (2.0 * math.pi / rho2_hat) ** (0.5 * len(free))
    # faces of the requested box (the thresholded output need not reach them)
    df_fine = df / n_sh
    edge = (fa <= c[0] - half[0] + df_fine) | (fa >= c[0] + half[0] - df_fine)
    for d, arr in ((1, fda), (2, fdda)):
        if ncol[d] > 1:
            s = rng[d][2]
            edge |= (np.abs(arr - (c[d] - half[d])) < 0.5 * s) | (np.abs(arr - (c[d] + half[d])) < 0.5 * s)
    ratio = v_post / v_exp
    return _PeakWidth(
        volume_ratio=float(ratio),
        log_volume_ratio=float(math.log(max(ratio, 1e-300))),
        edge_fraction=float(np.sum(w[edge]) / max(float(np.sum(w)), 1e-300)),
        stat_peak=smax,
        rho2=float(rho2_hat),
        dims="".join(("f", "fd", "fdd")[d] + ("," if i + 1 < len(free) else "") for i, d in enumerate(free)),
        n_templates=int(sa.size),
        p_fft=p_fft,
        log_evidence=float(0.5 * rho2_hat + math.log(max(v_post, 1e-300))),
        f_shifts=n_sh,
        resolved=bool(resolved),
    )


def followup(
    result_or_candidates: SearchResult | Candidates,
    data: Data | None = None,
    *,
    design: Design | None = None,
    target: Target | None = None,
    line_masks: Iterable[LineMask | Mapping[str, Any] | Sequence[Any]] | None = None,
    hw_injections: Sequence[Mapping[str, Any]] | None = None,
    cluster_df_hz: float | None = None,
    cluster_dfd: float | None = None,
    max_clusters: int = 20,
    cap_band_hz: float | None = None,
    cap_before_vetoes: bool = False,
    line_pad_hz: float = 1.0e-3,
    doppler_veto: bool = True,
    line_veto: str = "track",
    line_veto_cut: float = 0.3,
    hw_match_hz: float = 1.0e-3,
    check_single_detector: bool = True,
    single_detector: str = "consistency",
    single_det_threshold: float = SD_LR_THRESHOLD,
    single_det_tolerance: float = SD_TOLERANCE,
    single_det_alpha: float = SD_ALPHA,
    single_det_mismatch: float = SD_MISMATCH,
    zoom: bool = True,
    zoom_mode: str = "metric",
    zoom_factor: float = 2.0,
    zoom_mismatch: float = 0.1,
    zoom_radius2: float | None = None,
    zoom_max_cols: int = 256,
    zoom_max_steps: int = 12,
    zoom_beam: int = 3,
    zoom_p: int = 4,
    zoom_trials_factor: float = 100.0,
    min_growth_fraction: float | None = None,
    growth_confidence: float | None = GROWTH_CONFIDENCE,
    zoom_alpha: float = 0.01,
    peak_width: str = "off",
    peak_width_max: float = PEAK_WIDTH_MAX,
    peak_width_edge_max: float = PEAK_WIDTH_EDGE_MAX,
    peak_width_k2: float = 25.0,
    threads: int = 1,
    device: str | None = None,
) -> FollowUpResult:
    """Cluster search candidates, apply instrumental/injection vetoes, and run zoomed follow-up.

    Executes a standard continuous-wave post-search follow-up pipeline, cheap steps first:

    1. **Clustering**: groups nearby candidates in ``(f, fd)`` around the loudest
       member in descending statistic order (all candidates; no cap at this point).
    2. **Known-line veto** (cheap): with ``data`` and a sky position, the candidate's
       detector-frame track ``f_det(t) = f_ssb(t) (1 + Doppler_X(t))`` is evaluated at the
       mid-time of every SFT each detector has in the window (time-limited masks honoured), and
       the cluster is vetoed when the masked fraction ``phi`` of its expected multi-detector
       signal power (SFTs weighted by ``(a^2 + b^2) / S_n``) is ``>= line_veto_cut``. Without
       ``data`` (or with ``line_veto="doppler"``) the old Doppler-range overlap test of ``f0``
       is used (any overlap vetoes).
    3. **Hardware-injection veto** (cheap): clusters coinciding with known hardware
       injections (e.g. from :func:`vernier.gwosc.fetch_hardware_injections`).
    4. **Cap**: of the clusters that passed the cheap vetoes, only the ``max_clusters`` loudest
       (per ``cap_band_hz`` frequency band if given) go to the expensive steps; the others get the
       verdict ``"CAPPED"`` and are counted in :attr:`FollowUpResult.n_capped` (a warning is issued).
    5. **Single-detector consistency veto** (expensive; ``data`` with ``>= 2`` detectors).
       ``single_detector="consistency"`` (default): on zoom survivors (on every followed-up cluster when
       the zoom is off), each detector's ``2F_X`` is read at the multi-detector template of the zoom's final
       coherence time (no per-detector maximisation) and tested against the signal model; either test vetoes
       (``"VETO_SINGLE_DET"``). (a) Amplitude consistency: ``D = sum_X 2F_X - 2F`` is ``chi^2_{4N(n_det - 1)}`` for a
       signal at the exact template (the chi^2 of the detectors' amplitude estimates about their weighted mean);
       veto when ``D`` exceeds the ``single_det_alpha`` quantile of chi^2 with noncentrality
       ``single_det_mismatch x (2F - 4N)`` (template offsets). (b) Antenna-pattern cone: ``2F_X`` independent
       ``chi^2_{4N}(rho_X^2)`` with ``rho_X^2 = tr(K_X P)``, where ``K_X`` is the detector's noise-weighted
       antenna-pattern matrix over the segments used and ``P`` the (unknown) amplitude matrix shared by all
       detectors. The ratio ``rho_X^2 / rho_Y^2`` of a signal therefore lies in the generalised-eigenvalue range of
       ``(K_X, K_Y)``, widened by ``single_det_tolerance``; veto when the likelihood ratio of the free fit against
       this cone exceeds ``single_det_threshold`` for any detector pair. Neither test fires by chance on
       noise-level candidates more often than ~1e-3 (the legacy rule ``2F_X > 2F`` is test (a) with the weaker
       detector's ``2F`` as threshold, which noise reaches often). ``"legacy"``: the
       earlier rule before the zoom (per-detector box maxima at the final stage; veto when one exceeds 1.02 x the
       multi-detector statistic; Keitel et al. 2014 F-statistic consistency veto). ``"measure"``: no single-detector
       veto; records the legacy values and the consistency test at the initial and zoom templates in
       ``single_det_detail``.
    6. **Zoomed longer-``T_seg`` re-search** (expensive). ``zoom_mode="metric"`` (default):
       hierarchical zoom from the final stage to ``T_win - 1 h`` (coherent final stage, ``N = 1``)
       or to ``N_z = round(N / zoom_factor)`` segments over the same span (``N > 1``). Each step
       searches the candidate's uncertainty region (bounding box of the mismatch ellipsoid of the
       previous step's metric: lattice cell + Fisher term ``chi2_3(0.99) / rho_hat^2``) on f, fd and fdd
       columns at the next step's metric spacing, re-centred on a beam of ``zoom_beam`` distinct loudest
       templates; coherence time
       grows per step as far as ``zoom_max_cols`` columns allow. Survival requires ``2F_z`` above the
       trials-corrected threshold (``zoom_alpha / (zoom_trials_factor x trials)``) and the significance
       growth ``sigma_z / sigma_0`` to reach
       ``min_growth_fraction`` of the expected growth ``(W_z / W_0) sqrt(N / N_z)`` (``W`` = expected
       signal weight of the SFTs inside the segments the engine uses), scaled by default to the
       ``growth_confidence`` lower bound of the initial signal (``sigma_initial_lower / sigma_initial``). ``zoom_mode="legacy"`` reproduces the earlier
       single-step zoom (fixed ``fdd``, at most 9 ``fd`` columns over ``+-2 / T_seg^2``).
    7. **Peak-width vetting** (opt-in, ``peak_width``; Martins et al. 2025): posterior volume of the zoom
       survivor's peak relative to a CW of the same ``rho^2`` and the probe-box edge mass
       (:func:`_peak_width_probe`); real-data triage only.

    Parameters
    ----------
    result_or_candidates : SearchResult or Candidates
        Search output or raw candidate table to follow up.
    data : Data, optional
        Dataset used for the track-aware line veto, single-detector consistency and zoomed re-search.
        When omitted, only clustering, line-mask (Doppler-range form), and hardware-injection vetoes run.
    design : Design, optional
        Search design that produced the candidates (supplies sky position,
        reference epoch, the final stage's ``T_seg`` / ``N`` and grid steps, and the box's fd / fdd bounding
        rectangle, which bounds the metric zoom's region). Without it the zoom region is bounded by a
        frequency drift of 0.02 Hz over the window in fd and fdd.
    target : Target, optional
        Target sky position if ``design`` is omitted.
    line_masks : iterable of LineMask, dict, or tuple, optional
        Known detector-frame instrumental line masks. Combined with ``data.masks``
        if ``data`` is provided.
    hw_injections : sequence of dict, optional
        Hardware-injection catalog entries (as returned by
        :func:`vernier.gwosc.fetch_hardware_injections`).
    cluster_df_hz : float, optional
        Frequency clustering radius in Hz. Defaults to ``max(5e-4, 5 / T_seg_init)``.
    cluster_dfd : float, optional
        Optional spin-down clustering radius in Hz/s.
    max_clusters : int, default 20
        Maximum number of clusters (per ``cap_band_hz`` band) sent to the expensive vetoes, counted
        after the cheap (line, hardware-injection) vetoes.
    cap_band_hz : float, optional
        Width of the frequency bands in which ``max_clusters`` applies; ``None``: one band (the whole call).
    cap_before_vetoes : bool, default False
        Legacy order: stop clustering after ``max_clusters`` clusters, before any veto (capped clusters
        are then not reported).
    line_pad_hz : float, default 1e-3
        Extra frequency half-width in Hz around each line mask during veto checks.
    doppler_veto : bool, default True
        Doppler-range form only: project ``f0`` to each detector's Earth-Doppler frequency range
        during ``data.window_gps`` when testing line-mask overlap.
    line_veto : {"track", "doppler"}, default "track"
        ``"track"``: graded track-aware veto (needs ``data`` and a sky position; falls back to
        ``"doppler"`` otherwise). ``"doppler"``: the earlier binary Doppler-range overlap test.
    line_veto_cut : float, default 0.3
        Track veto threshold on the masked fraction ``phi`` of the expected signal power.
    hw_match_hz : float, default 1e-3
        Frequency tolerance in Hz for hardware-injection coincidence.
    check_single_detector : bool, default True
        Run the single-detector consistency check (step 5) when ``data`` has ``>= 2`` detectors.
    single_detector : {"consistency", "legacy", "measure"}, default "consistency"
        Single-detector rule (step 5). ``"consistency"``: amplitude-consistency and antenna-pattern tests at the zoom
        template (calibration: 0 / 2509 synthetic signals dismissed, legacy 5; synthetic artefacts surviving
        zoom + veto 48 / 238, legacy 87; noise controls fired on 1 / 480, legacy 138). ``"legacy"``: the earlier
        ``2F_X > 1.02 x 2F`` box-maximum rule before the zoom (fires by chance on noise-level candidates and misses
        L1-dominated features such as a 28.466 Hz feature in real detector data). ``"measure"``: record both, veto with neither.
    single_det_threshold : float, default SD_LR_THRESHOLD
        Consistency rule: veto threshold on the likelihood ratio (asymptotically ``chi^2_1`` for a signal on the
        boundary of a degenerate cone, i.e. at most ~1e-3 per candidate at the default).
    single_det_alpha : float, default SD_ALPHA (1e-3)
        Consistency rule: per-candidate false-dismissal level of the amplitude-consistency test (a).
    single_det_mismatch : float, default SD_MISMATCH (0.03)
        Consistency rule: noncentrality of test (a)'s threshold per unit ``2F - 4N`` (differential template loss
        between detectors; signals needed at most ~0.01 in the calibration campaigns).
    single_det_tolerance : float, default SD_TOLERANCE
        Consistency rule: relative per-detector loss a signal may show beyond the antenna / noise-weight prediction
        (template offset on differently gapped data, noise-floor estimates); widens the cone to
        ``[r_lo (1 - tol), r_hi / (1 - tol)]``.
    zoom : bool, default True
        Run a zoomed longer-coherence-time re-search on clusters passing all vetoes.
    zoom_mode : {"metric", "legacy"}, default "metric"
        Zoom search region and steps (see step 6).
    zoom_factor : float, default 2.0
        ``N > 1``: target reduction of the segment count, ``N_z = round(N / zoom_factor)``. A factor 2 adds
        little discrimination against threshold-level noise candidates of a semicoherent final stage
        (their growth matches a signal's within the spread, measured in the follow-up calibration); ``zoom_factor >= N``
        (one coherent segment over the span) separates them better and costs little with the metric zoom.
    zoom_mismatch : float, default 0.1
        Metric zoom: per-dimension mismatch of the fd / fdd column spacing (f-profiled metric).
    zoom_radius2 : float, optional
        Metric zoom: mismatch radius of the initial uncertainty region (default: final-stage lattice
        corner mismatch + ``chi2_3(0.99) / (2F - 4 N)``).
    zoom_max_cols : int, default 256
        Metric zoom: soft budget of fd x fdd columns per zoom step.
    zoom_max_steps : int, default 12
        Metric zoom: maximum number of zoom steps.
    zoom_beam : int, default 3
        Metric zoom: number of distinct local maxima carried from one zoom step to the next.
    zoom_p : int, default 4
        Metric zoom: FFT oversampling ``P`` of the zoom's f grid (max f-grid loss 5 % at P = 4, 19 % at P = 2).
    zoom_trials_factor : float, default 100
        Metric zoom: safety factor on the trials count of the zoom threshold. A noise candidate keeps part
        of its excess in the zoom templates next to it and the beam follows the loudest templates, so the
        candidate-conditional false-survival rate exceeds ``zoom_alpha`` with the plain count (measured 7.5-10 %
        for a semicoherent N = 4 final stage at ``zoom_alpha = 0.01``); 100 brings it to 0/1000 noise controls
        at no measured signal loss (0/860 injections).
    min_growth_fraction : float, optional
        Minimum fraction of the expected significance growth required to survive the zoom check.
        Default 0.70 (``zoom_mode="legacy"``; metric zoom with ``growth_confidence``, calibrated) or
        0.50 (metric zoom with ``growth_confidence=None``, calibrated).
    growth_confidence : float or None, default GROWTH_CONFIDENCE (0.99)
        Metric zoom: the expected growth is scaled to a lower confidence bound of the initial signal, the
        ``growth_confidence`` lower bound ``lambda_lo`` of the noncentrality of ``chi^2_{4N}`` given the observed
        initial ``2F`` (``sigma_initial_lower = lambda_lo / sqrt(8 N)``), instead of the point estimate
        ``2F - 4 N``. A candidate selected by a ``2F`` threshold carries an upward noise excursion; on gapped data
        (segments of low weight) the point estimate made signals fail the growth check (Cg: 2 / 181 at 0.5). With
        0.99 / 0.70: 0 / 1670 signal dismissals in calibration (smallest ratio 0.87 of the expected growth), fewer
        zoom survivors among synthetic line artefacts than the point estimate at 0.5. Candidates
        consistent with noise at that level (``lambda_lo = 0``) are judged by the zoom threshold alone. ``None``:
        point estimate (the earlier rule).
    zoom_alpha : float, default 0.01
        False-alarm probability used for the trials-corrected ``chi^2_{4 N_zoom}``
        threshold across the (final step of the) zoomed re-search box.
    peak_width : {"off", "measure", "veto"}, default "off"
        Peak-width / volume-compression vetting after Martins et al. 2025 (arXiv 2508.18204), real-data triage
        only (no effect on certificates). ``"measure"`` runs :func:`_peak_width_probe` at the zoom's final
        coherence time around its best template (at the final search stage if the zoom is skipped) for every
        followed-up cluster and records ``peak_volume_ratio`` etc.; ``"veto"`` runs it on zoom survivors and gives
        the verdict ``"VETO_PEAK_WIDTH"`` when the peak is resolved and ``peak_volume_ratio > peak_width_max`` or
        ``peak_edge_fraction > peak_width_edge_max`` (ridges of time-limited artefacts leave the probe box: small
        R, edge mass ~1). Cost: one extra re-search of at most 256 columns per candidate (1-5 passes; loud
        candidates and long coherence times split it into several engine calls). Effective against time-limited
        artefacts (6 / 8 that pass the zoom and the single-detector veto); none against Gaussian-noise peaks or
        stationary detector-frame lines (their peaks are as narrow as a CW's). Real-data triage only.
    peak_width_max : float, default PEAK_WIDTH_MAX (2.5)
        Veto threshold on the posterior-volume ratio ``R`` (signals: max 2.10 in 1407 injections).
    peak_width_edge_max : float, default PEAK_WIDTH_EDGE_MAX (0.5)
        Veto threshold on the probe-box edge mass (signals: max 0.19).
    peak_width_k2 : float, default 25
        Probe box: bounding box of ``rho^2 x^T G x <= k2`` (``k2 = 25``: +-5 sigma).
    threads : int, default 1
        OpenMP threads for single-detector and zoomed re-searches.
    device : {"cpu", "gpu", "auto"}, optional
        Execution device for single-detector and zoomed re-searches.

    Returns
    -------
    FollowUpResult
        Structured table of :class:`FollowUpCandidate` objects with verdicts and summary.
    """
    prep_extra = _inherited_prep(design)
    if isinstance(result_or_candidates, SearchResult):
        cands = result_or_candidates.candidates
    elif isinstance(result_or_candidates, Candidates):
        cands = result_or_candidates
    else:
        raise TypeError(
            f"result_or_candidates must be SearchResult or Candidates, got {type(result_or_candidates).__name__}"
        )
    if zoom_mode not in ("metric", "legacy"):
        raise ValueError(f"zoom_mode must be 'metric' or 'legacy', got {zoom_mode!r}")
    if line_veto not in ("track", "doppler"):
        raise ValueError(f"line_veto must be 'track' or 'doppler', got {line_veto!r}")
    if peak_width not in ("off", "measure", "veto"):
        raise ValueError(f"peak_width must be 'off', 'measure' or 'veto', got {peak_width!r}")
    if single_detector not in ("consistency", "legacy", "measure"):
        raise ValueError(f"single_detector must be 'consistency', 'legacy' or 'measure', got {single_detector!r}")
    if not (0.0 <= float(single_det_tolerance) < 1.0):
        raise ValueError(f"single_det_tolerance must be in [0, 1), got {single_det_tolerance!r}")
    if growth_confidence is not None and not (0.0 < float(growth_confidence) < 1.0):
        raise ValueError(f"growth_confidence must be in (0, 1) or None, got {growth_confidence!r}")
    if min_growth_fraction is None:
        min_growth_fraction = 0.70 if (zoom_mode == "legacy" or growth_confidence is not None) else 0.50

    # Extract sky position, reference epoch, and initial stage geometry
    ra_rad: float | None = None
    dec_rad: float | None = None
    ref_time_gps: float = 0.0
    t_seg_init: float | None = None
    n_init: int = 1
    if design is not None:
        box = design.raw_plan["box"]
        ra_rad = float(box["sky"]["ra"])
        dec_rad = float(box["sky"]["dec"])
        ref_time_gps = float(box["ref_time_gps"])
        fin = design.stages[-1]
        t_seg_init = float(fin["T_s"])
        n_init = int(fin["N"])
    elif target is not None:
        ra_rad = float(target.ra)
        dec_rad = float(target.dec)
        if target.ref_time is not None:
            ref_time_gps = float(target.ref_time)
    if ref_time_gps == 0.0 and data is not None:
        ref_time_gps = 0.5 * (float(data.window_gps[0]) + float(data.window_gps[1]))

    df_clust = float(cluster_df_hz) if cluster_df_hz is not None else max(5.0e-4, 5.0 / max(t_seg_init or 1800.0, 1.0))
    clusters = _cluster_candidates(
        cands, df_hz=df_clust, dfd=cluster_dfd, max_clusters=(max_clusters if cap_before_vetoes else None)
    )

    # Combine explicit line_masks and data.masks
    all_masks: list[LineMask] = []
    if data is not None:
        all_masks.extend(data.masks)
    if line_masks is not None:
        all_masks.extend(_coerce_mask(m) for m in line_masks)

    can_run_data = data is not None and ra_rad is not None and dec_rad is not None
    tabs: list[Any] | None = None
    track_inputs: dict[str, dict[str, np.ndarray]] | None = None
    if can_run_data:
        try:
            tabs = data._resolve_timing((ra_rad, dec_rad))
            track_inputs = _sft_track_inputs(data, tabs)
        except Exception:
            tabs, track_inputs = None, None
    use_track = line_veto == "track" and track_inputs is not None

    def _engine_layouts(t_s: float, n_s: int, c: tuple[float, float, float], final_stage: bool) -> list[np.ndarray]:
        """Segment layouts (GPS edges) the engine uses at coherence time ``t_s`` with ``n_s`` segments around ``c``:
        the design's final stage (if this is its geometry) and a re-search box at ``c``; the window prediction only
        if the engine cannot report them."""
        out: list[np.ndarray] = []
        if final_stage and design is not None and t_seg_init is not None:
            lay = _engine_layout(design.raw_plan, data, ra_rad, dec_rad)
            if lay is not None and lay.shape[0] == int(n_s) and abs(float(lay[0, 1] - lay[0, 0]) - float(t_s)) <= (
                    1e-6 * float(t_s) + 1.0e3):
                out.append(lay)
        hf = max(1.0 / max(float(t_s), 1.0), 4.0e-4)
        lay = _eval_zoom_box(data, ra_rad=ra_rad, dec_rad=dec_rad, ref_time_gps=ref_time_gps, f_lo=c[0] - hf,
                             f_hi=c[0] + hf, fd_lo=c[1], fd_hi=c[1], n_fd=1, fdd_lo=c[2], fdd_hi=c[2], n_fdd=1,
                             n_seg=int(n_s), t_seg=float(t_s), prep_extra=prep_extra, layout_only=True)
        if lay is not None:
            out.append(lay)
        if not out:
            out.append(_segment_layout(data, ref_time_gps, t_s, n_s))
        return out

    doppler_bounds: dict[str, tuple[float, float]] = {}
    if not use_track and data is not None and doppler_veto and ra_rad is not None and dec_rad is not None:
        doppler_bounds = _detector_doppler_bounds(data, ra_rad, dec_rad)

    def _base(cl: Mapping[str, Any], **kw: Any) -> FollowUpCandidate:
        return FollowUpCandidate(
            cluster_id=cl["cluster_id"],
            n_members=cl["n_members"],
            f=float(cl["f"]),
            fd=float(cl["fd"]),
            fdd=float(cl["fdd"]),
            stat_initial=float(cl["stat"]),
            T_seg_initial=kw.pop("T_seg_initial", t_seg_init),
            N_initial=n_init,
            sigma_initial=kw.pop("sigma_initial", round(_chi2_sigma(float(cl["stat"]), n_init), 2)),
            **kw,
        )

    # ---- cheap vetoes on every cluster ----
    results: dict[int, FollowUpCandidate] = {}
    line_info: dict[int, tuple[float | None, dict[str, float]]] = {}
    passed: list[dict[str, Any]] = []
    for cl in clusters:
        f0, fd0, fdd0 = float(cl["f"]), float(cl["fd"]), float(cl["fdd"])
        # 1. Known detector-frame line veto
        line_hit: str | None = None
        reason = ""
        phi: float | None = None
        fr_det: dict[str, float] = {}
        if all_masks:
            if use_track:
                phi, fr_det, _, first = _line_track_fractions(
                    track_inputs,
                    t_sft=float(data.T_sft),
                    ref_time_gps=ref_time_gps,
                    f0=f0,
                    fd0=fd0,
                    fdd0=fdd0,
                    masks=all_masks,
                    pad_hz=float(line_pad_hz),
                )
                if phi >= float(line_veto_cut):
                    line_hit = first
                    per = ", ".join(f"{k} {v:.2f}" for k, v in fr_det.items())
                    reason = f"track {phi:.2f} >= {line_veto_cut:.2f} of signal power in line masks ({per}; {first})"
            else:
                for m in all_masks:
                    if doppler_veto and m.detector in doppler_bounds:
                        dd_lo, dd_hi = doppler_bounds[m.detector]
                        c_lo = f0 * (1.0 + dd_lo) - float(line_pad_hz)
                        c_hi = f0 * (1.0 + dd_hi) + float(line_pad_hz)
                    else:
                        c_lo = f0 - float(line_pad_hz)
                        c_hi = f0 + float(line_pad_hz)
                    if c_lo <= m.f_hi and c_hi >= m.f_lo:
                        line_hit = f"{m.detector}[{m.f_lo:.4f},{m.f_hi:.4f}] Hz"
                        reason = f"overlaps known line mask {line_hit}"
                        break
        line_info[cl["cluster_id"]] = (
            None if phi is None else round(phi, 4),
            {k: round(v, 4) for k, v in fr_det.items()},
        )
        if line_hit is not None:
            results[cl["cluster_id"]] = _base(
                cl, verdict="VETO_LINE", veto_reason=reason, line_hit=line_hit,
                line_fraction=line_info[cl["cluster_id"]][0], line_fraction_by_det=line_info[cl["cluster_id"]][1],
            )
            continue

        # 2. Hardware-injection coincidence veto
        hw_hit: str | None = None
        if hw_injections:
            for inj in hw_injections:
                f_ref = float(inj.get("f0_ref", inj.get("f_at_ref_hz", 0.0)))
                fd_i = float(inj.get("fd", inj.get("fd_hz_s", 0.0)))
                t_cat = float(inj.get("ref_gps", inj.get("ref_gps_catalog", ref_time_gps)))
                f_at_t = f_ref + fd_i * (ref_time_gps - t_cat)
                if abs(f0 - f_at_t) <= float(hw_match_hz):
                    hw_hit = f"{inj.get('name', 'HW_INJ')} ({f_at_t:.6f} Hz)"
                    break
        if hw_hit is not None:
            results[cl["cluster_id"]] = _base(
                cl, verdict="VETO_HW_INJ", veto_reason=f"matches hardware injection {hw_hit}", hw_inj_hit=hw_hit,
                line_fraction=line_info[cl["cluster_id"]][0], line_fraction_by_det=line_info[cl["cluster_id"]][1],
            )
            continue
        passed.append(cl)

    # ---- per-band cap (after the cheap vetoes; never silent) ----
    kept: list[dict[str, Any]] = []
    n_capped = 0
    if cap_before_vetoes:
        kept = passed
    else:
        per_band: dict[int, int] = {}
        for cl in passed:  # passed is in descending statistic order
            key = int(math.floor(float(cl["f"]) / float(cap_band_hz))) if cap_band_hz else 0
            if per_band.get(key, 0) >= int(max_clusters):
                n_capped += 1
                band_txt = (
                    f" in band [{key * cap_band_hz:.3f}, {(key + 1) * cap_band_hz:.3f}) Hz" if cap_band_hz else ""
                )
                results[cl["cluster_id"]] = _base(
                    cl, verdict="CAPPED",
                    veto_reason=f"not followed up: beyond max_clusters={max_clusters}{band_txt} after cheap vetoes",
                    line_fraction=line_info[cl["cluster_id"]][0], line_fraction_by_det=line_info[cl["cluster_id"]][1],
                )
                continue
            per_band[key] = per_band.get(key, 0) + 1
            kept.append(cl)
        if n_capped:
            import warnings

            warnings.warn(
                f"followup: {n_capped} cluster(s) passed the cheap vetoes but were not followed up "
                f"(max_clusters={max_clusters}{', per ' + str(cap_band_hz) + ' Hz' if cap_band_hz else ''}); "
                "they are listed with verdict 'CAPPED'",
                RuntimeWarning,
                stacklevel=2,
            )

    # Pre-build single-detector data views once if needed
    sd_views: dict[str, Data] = {}
    if kept and can_run_data and check_single_detector and len(data.detectors) >= 2:
        for det in data.detectors:
            sd_views[det] = _single_det_data_view(data, det)

    def _probe(peak: tuple[float, float, float], stat: float, t_seg: float, n_seg: int) -> dict[str, Any]:
        """Peak-width probe fields for a FollowUpCandidate (empty when off or not runnable)."""
        if peak_width == "off" or not can_run_data:
            return {}
        bnd = _box_bounds(design)
        w0_, w1_ = data.window_gps
        drift = _drift_bounds(peak, float(w1_ - w0_), 0.02)
        bnd = [bnd[d] if bnd[d] is not None else drift[d] for d in range(3)]
        pw = _peak_width_probe(
            data, ra_rad=ra_rad, dec_rad=dec_rad, ref_time_gps=ref_time_gps, peak=peak, stat=stat,
            t_seg=float(t_seg), n_seg=int(n_seg), bounds=bnd, k2=float(peak_width_k2),
            threads=threads, device=device, prep_extra=prep_extra, track_inputs=track_inputs,
        )
        if pw is None:
            return {}
        return {
            "peak_volume_ratio": round(pw.volume_ratio, 4),
            "peak_edge_fraction": round(pw.edge_fraction, 5),
            "peak_log_evidence": round(pw.log_evidence, 3),
            "peak_rho2": round(pw.rho2, 3),
            "peak_dims": pw.dims,
            "peak_resolved": pw.resolved,
        }

    for cl in kept:
        f0 = float(cl["f"])
        fd0 = float(cl["fd"])
        fdd0 = float(cl["fdd"])
        st0 = float(cl["stat"])
        sig0 = _chi2_sigma(st0, n_init)
        lf, lfd = line_info[cl["cluster_id"]]

        # 3. Single-detector consistency veto (Keitel et al. 2014 F-statistic line veto)
        sd_stats: dict[str, float] = {}
        sd_ok: bool | None = None
        sd_detail: dict[str, Any] = {}
        sd_lr: float | None = None
        if (sd_views and data is not None and ra_rad is not None and dec_rad is not None
                and single_detector in ("legacy", "measure")):
            w0, w1 = data.window_gps
            t_span = float(w1 - w0)
            t_eval = float(t_seg_init) if t_seg_init is not None else max(3600.0, (t_span - 3600.0) / max(1, n_init))
            t_eval = min(t_eval, max(3600.0, (t_span - 3600.0) / max(1, n_init)))
            half_f = max(4.0 / max(t_eval, 1.0), 2.5e-4)
            half_fd_sd = 0.0
            # Re-evaluate multi-detector on the exact same local box so comparison is apples-to-apples
            st_multi_local, _ = _eval_directed_box(
                data,
                ra_rad=ra_rad,
                dec_rad=dec_rad,
                ref_time_gps=ref_time_gps,
                f_center=f0,
                fd_center=fd0,
                fdd_center=fdd0,
                half_f_hz=half_f,
                half_fd=half_fd_sd,
                n_seg=n_init,
                t_seg=t_eval,
                threads=threads,
                device=device,
                prep_extra=prep_extra,
            )
            for det, dview in sd_views.items():
                st_d, _ = _eval_directed_box(
                    dview,
                    ra_rad=ra_rad,
                    dec_rad=dec_rad,
                    ref_time_gps=ref_time_gps,
                    f_center=f0,
                    fd_center=fd0,
                    fdd_center=fdd0,
                    half_f_hz=half_f,
                    half_fd=half_fd_sd,
                    n_seg=n_init,
                    t_seg=t_eval,
                    threads=threads,
                    device=device,
                    prep_extra=prep_extra,
                )
                sd_stats[det] = round(st_d, 3)

            max_sd_det = max(sd_stats, key=lambda k: sd_stats[k])
            max_sd_val = sd_stats[max_sd_det]
            ref_multi = max(st0, st_multi_local)
            if single_detector == "measure":
                sd_detail["legacy"] = {"stats": dict(sd_stats), "multi": round(ref_multi, 3),
                                       "veto": bool(max_sd_val > ref_multi * 1.02)}
                sd_stats = {}
            # Single-detector veto: any individual detector exceeds the multi-detector 2F
            elif max_sd_val > ref_multi * 1.02:
                results[cl["cluster_id"]] = _base(
                    cl, verdict="VETO_SINGLE_DET",
                    veto_reason=f"single-detector dominance ({max_sd_det} 2F={max_sd_val:.1f} > multi {ref_multi:.1f})",
                    single_det_stats=sd_stats, single_det_consistent=False, line_fraction=lf, line_fraction_by_det=lfd,
                    sigma_initial=sig0,
                )
                continue
            else:
                sd_ok = True

        def _sd_eval(peak: tuple[float, float, float], t_s: float, n_s: int) -> dict[str, Any] | None:
            if not (sd_views and tabs is not None and data is not None and ra_rad is not None and dec_rad is not None):
                return None
            return _sd_consistency(
                data, sd_views, tabs, ra_rad=ra_rad, dec_rad=dec_rad, ref_time_gps=ref_time_gps, peak=peak,
                t_seg=float(t_s), n_seg=int(n_s), p_fft=int(zoom_p), tol=float(single_det_tolerance),
                alpha=float(single_det_alpha), mismatch=float(single_det_mismatch), threads=threads, device=device, prep_extra=prep_extra,
            )

        def _sd_verdict(res: dict[str, Any] | None) -> tuple[bool, str]:
            """(vetoed, reason) of the consistency test; fills sd_detail / sd_lr / sd_stats / sd_ok."""
            nonlocal sd_lr, sd_ok, sd_stats, sd_detail
            if res is None:
                return False, ""
            sd_detail = res
            sd_lr = float(res["lr"])
            sd_stats = dict(res["stats"])
            bad_lr = sd_lr > float(single_det_threshold)
            bad_d = bool(res["D_usable"]) and res["D"] > res["D_thr"]
            bad = bad_lr or bad_d
            sd_ok = not bad
            dx = res["pair"][0]
            parts = []
            if bad_d:
                parts.append(f"amplitude consistency D = sum 2F_X - 2F = {res['D']:.1f} > {res['D_thr']:.1f} "
                             f"(chi^2_{res['D_dof']})")
            if bad_lr:
                parts.append(f"{dx} share {res['share']:.2f} of the signal outside [{res['share_lo']:.2f}, "
                             f"{res['share_hi']:.2f}] allowed by the antenna patterns (LR {sd_lr:.1f} > "
                             f"{float(single_det_threshold):.1f})")
            why = (
                "single-detector inconsistency (" + "; ".join(parts) + "; 2F "
                + "/".join(f"{k} {v:.1f}" for k, v in res["stats"].items())
                + f", multi {res['multi']:.1f} at T_seg {res['T_seg']:.0f} s)"
            )
            return bad, why

        if single_detector == "measure" and sd_views and t_seg_init is not None:
            r_init = _sd_eval((f0, fd0, fdd0), float(t_seg_init), n_init)
            if r_init is not None:
                sd_detail["initial"] = r_init

        # 4. Zoomed longer-T_seg re-search
        if zoom and can_run_data and data is not None and ra_rad is not None and dec_rad is not None:
            w0, w1 = data.window_gps
            t_avail = max(3600.0, float(w1 - w0) - 3600.0)
            t0_seg = float(t_seg_init) if t_seg_init is not None else t_avail / max(1, n_init)
            if n_init > 1:
                n_zoom = max(1, int(round(n_init / max(float(zoom_factor), 1.0))))
                if n_zoom == n_init:
                    n_zoom = max(1, n_init - 1)
                t_zoom = min(t_avail / n_zoom, t0_seg * (n_init / n_zoom))
            else:
                n_zoom = 1
                t_zoom = min(t_avail, max(t0_seg, t_avail))

            fd_z, fdd_z, n_steps = fd0, fdd0, 1
            sig0_lo: float | None = None
            if zoom_mode == "legacy":
                half_f_z = max(6.0 / max(t0_seg, 1.0), 4.0e-4)
                half_fd_z = 2.0 / (max(t0_seg, 1.0) ** 2) if t_zoom > t0_seg * 1.1 else 0.0
                st_z, f_z = _eval_directed_box(
                    data,
                    ra_rad=ra_rad,
                    dec_rad=dec_rad,
                    ref_time_gps=ref_time_gps,
                    f_center=f0,
                    fd_center=fd0,
                    fdd_center=fdd0,
                    half_f_hz=half_f_z,
                    half_fd=half_fd_z,
                    n_seg=n_zoom,
                    t_seg=t_zoom,
                    threads=threads,
                    device=device,
                    prep_extra=prep_extra,
                )
                exp_grow = math.sqrt(float(n_init) / float(n_zoom))
                n_f_zoom = max(1, int(math.ceil(2.0 * half_f_z * 2.0 * t_zoom)))
                dfd_step_z = 1.0 / (2.0 * max(t_zoom, 1.0) ** 2)
                n_fd_zoom = (
                    1 if half_fd_z <= 0.0 else min(9, max(1, int(math.ceil(2.0 * half_fd_z / max(dfd_step_z, 1e-18))) | 1))
                )
                n_trials_zoom = max(1, n_f_zoom * n_fd_zoom)
            else:
                steps, n_trials_zoom = _metric_zoom(
                    data,
                    ra_rad=ra_rad,
                    dec_rad=dec_rad,
                    ref_time_gps=ref_time_gps,
                    cand=(f0, fd0, fdd0),
                    stat0=st0,
                    t0=t0_seg,
                    n0=n_init,
                    t_final=t_zoom,
                    n_final=n_zoom,
                    design=design,
                    mismatch=float(zoom_mismatch),
                    radius2=zoom_radius2,
                    max_cols=int(zoom_max_cols),
                    max_steps=int(zoom_max_steps),
                    beam=int(zoom_beam),
                    p_fft=int(zoom_p),
                    threads=threads,
                    device=device,
                )
                if steps:
                    last = steps[-1]
                    st_z, f_z, fd_z, fdd_z = last.stat, last.f, last.fd, last.fdd
                    t_zoom, n_zoom, n_steps = last.t_seg, last.n_seg, len(steps)
                else:
                    st_z, f_z, n_steps = st0, f0, 0
                # Expected-growth weights on the segments the engine uses (W_0 guard). The engine partitions
                # its band series, not the window, so the window prediction (_segment_layout) can name a different
                # segment (gapped data: W_0 1.8 instead of ~30, 5 / 584 signals falsely rejected). W_0 is the largest
                # weight over the engine layouts that can have produced 2F0 (the design's final stage, a re-search
                # box at the candidate), W_z the smallest over those of the zoom geometry: never smaller expected
                # weight than the engine's own segment, so the guard can only lower the expected growth.
                lays0 = _engine_layouts(t0_seg, n_init, (f0, fd0, fdd0), final_stage=True)
                laysz = _engine_layouts(t_zoom, n_zoom, (f_z, fd_z, fdd_z), final_stage=False)
                w_0 = max(_layout_weight(track_inputs, x) for x in lays0) if track_inputs else 0.0
                w_z = min(_layout_weight(track_inputs, x) for x in laysz) if track_inputs else 0.0
                w_ratio = (w_z / w_0) if (w_0 > 0.0 and w_z > 0.0) else (n_zoom * t_zoom) / (n_init * t0_seg)
                exp_grow = w_ratio * math.sqrt(float(n_init) / float(n_zoom))
                if growth_confidence is not None:
                    # expected zoom significance from the lower confidence bound of the initial signal
                    sig0_lo = _ncx2_lower(st0, 4 * int(n_init), float(growth_confidence)) / math.sqrt(8.0 * n_init)
                    exp_grow *= (sig0_lo / sig0) if sig0 > 0.0 else 0.0
            sig_z = _chi2_sigma(st_z, n_zoom)
            obs_grow = sig_z / max(sig0, 1.0e-6)
            from scipy.stats import chi2 as _chi2

            t_fac = 1.0 if zoom_mode == "legacy" else max(1.0, float(zoom_trials_factor))
            thr_zoom = float(_chi2.isf(float(zoom_alpha) / (t_fac * float(max(1, n_trials_zoom))), df=4 * int(n_zoom)))
            survived = (st_z >= thr_zoom) and (obs_grow >= float(min_growth_fraction) * exp_grow)
            verdict = "SURVIVED" if survived else "REJECTED_ZOOM"
            reason = (
                f"zoom N={n_init}->{n_zoom} sigma {sig0:.1f}->{sig_z:.1f} ({obs_grow:.2f}x vs exp {exp_grow:.2f}x)"
                if survived
                else f"zoom rejected (2F={st_z:.1f} vs thr {thr_zoom:.1f}, growth {obs_grow:.2f}x vs exp {exp_grow:.2f}x)"
            )
            if check_single_detector and single_detector == "consistency" and survived:
                # Single-detector test: per-detector consistency at the zoom's final template and coherence time
                bad, why = _sd_verdict(_sd_eval((f_z, fd_z, fdd_z), t_zoom, n_zoom))
                if bad:
                    survived = False
                    verdict = "VETO_SINGLE_DET"
                    reason = f"{why}; {reason}"
            elif single_detector == "measure" and sd_views:
                r_z = _sd_eval((f_z, fd_z, fdd_z), t_zoom, n_zoom)
                if r_z is not None:
                    sd_detail["zoom"] = r_z
                    sd_lr = float(r_z["lr"])
            pw_kw: dict[str, Any] = {}
            if peak_width == "measure" or (peak_width == "veto" and survived):
                pw_kw = _probe((f_z, fd_z, fdd_z), st_z, t_zoom, n_zoom)
            r_pw = pw_kw.get("peak_volume_ratio")
            if (peak_width == "veto" and survived and r_pw is not None and pw_kw.get("peak_resolved", True)
                    and (r_pw > float(peak_width_max) or pw_kw["peak_edge_fraction"] > float(peak_width_edge_max))):
                verdict = "VETO_PEAK_WIDTH"
                reason = (
                    f"peak width: posterior volume {r_pw:.2f}x the CW expectation (max {float(peak_width_max):.2f}), "
                    f"edge mass {pw_kw['peak_edge_fraction']:.2f} (max {float(peak_width_edge_max):.2f}) "
                    f"(rho^2 {pw_kw['peak_rho2']:.0f}, dims {pw_kw['peak_dims']}; {reason})"
                )
            results[cl["cluster_id"]] = _base(
                cl,
                verdict=verdict,
                veto_reason=reason,
                **pw_kw,
                single_det_stats=sd_stats,
                single_det_consistent=sd_ok,
                single_det_lr=sd_lr,
                single_det_detail=sd_detail,
                stat_zoom=round(st_z, 3),
                f_zoom=f_z,
                fd_zoom=fd_z,
                fdd_zoom=fdd_z,
                zoom_steps=n_steps,
                zoom_trials=int(n_trials_zoom),
                T_seg_initial=t0_seg,
                T_seg_zoom=t_zoom,
                N_zoom=n_zoom,
                sigma_initial=round(sig0, 2),
                sigma_zoom=round(sig_z, 2),
                growth_ratio=round(obs_grow, 3),
                expected_growth=round(exp_grow, 3),
                sigma_initial_lower=(round(sig0_lo, 3) if sig0_lo is not None else None),
                line_fraction=lf,
                line_fraction_by_det=lfd,
            )
        else:
            verdict, reason = "SURVIVED", "passed all active vetoes (zoom skipped)"
            if check_single_detector and single_detector == "consistency" and t_seg_init is not None:
                bad, why = _sd_verdict(_sd_eval((f0, fd0, fdd0), float(t_seg_init), n_init))
                if bad:
                    results[cl["cluster_id"]] = _base(
                        cl, verdict="VETO_SINGLE_DET", veto_reason=why, single_det_stats=sd_stats,
                        single_det_consistent=False, single_det_lr=sd_lr, single_det_detail=sd_detail,
                        line_fraction=lf, line_fraction_by_det=lfd, sigma_initial=sig0,
                    )
                    continue
            pw_kw = {}
            if peak_width != "off" and t_seg_init is not None:
                pw_kw = _probe((f0, fd0, fdd0), st0, float(t_seg_init), n_init)
            r_pw = pw_kw.get("peak_volume_ratio")
            if (peak_width == "veto" and r_pw is not None and pw_kw.get("peak_resolved", True)
                    and (r_pw > float(peak_width_max) or pw_kw["peak_edge_fraction"] > float(peak_width_edge_max))):
                verdict = "VETO_PEAK_WIDTH"
                reason = (
                    f"peak width: posterior volume {r_pw:.2f}x the CW expectation (max {float(peak_width_max):.2f}), "
                    f"edge mass {pw_kw['peak_edge_fraction']:.2f} (max {float(peak_width_edge_max):.2f}) "
                    f"(rho^2 {pw_kw['peak_rho2']:.0f}, dims {pw_kw['peak_dims']}; zoom skipped)"
                )
            results[cl["cluster_id"]] = _base(
                cl,
                verdict=verdict,
                veto_reason=reason,
                single_det_stats=sd_stats,
                single_det_consistent=sd_ok,
                single_det_lr=sd_lr,
                single_det_detail=sd_detail,
                line_fraction=lf,
                line_fraction_by_det=lfd,
                **pw_kw,
            )

    out_cands = [results[k] for k in sorted(results)]
    return FollowUpResult(
        candidates=out_cands,
        n_raw=len(cands),
        n_clusters=len(out_cands),
        ref_time_gps=ref_time_gps,
        n_capped=n_capped,
    )
