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
        ``"VETO_SINGLE_DET"``, or ``"REJECTED_ZOOM"``.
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
        Expected coherent significance growth factor ``sqrt(N_initial / N_zoom)``.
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
    """

    candidates: list[FollowUpCandidate]
    n_raw: int
    n_clusters: int
    ref_time_gps: float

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

    def to_dicts(self) -> list[dict[str, Any]]:
        """Return a list of JSON-serialisable dictionaries (one per cluster)."""
        return [c.to_dict() for c in self.candidates]

    def summary(self) -> str:
        """Return a formatted ASCII table summarising all follow-up verdicts."""
        lines = [
            f"FollowUpResult: {self.n_raw} raw -> {self.n_clusters} clusters "
            f"({len(self.survivors)} SURVIVED, {len(self.vetoed)} VETOED, {len(self.rejected)} REJECTED_ZOOM)",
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
            f"survived={len(self.survivors)}, vetoed={len(self.vetoed)}, rejected={len(self.rejected)})"
        )


def _chi2_sigma(stat: float, n_seg: int) -> float:
    dof = 4.0 * max(1, int(n_seg))
    return (float(stat) - dof) / math.sqrt(2.0 * dof)


def _cluster_candidates(
    cands: Candidates,
    *,
    df_hz: float,
    dfd: float | None,
    max_clusters: int,
) -> list[dict[str, Any]]:
    """Greedy descending-statistic clustering in (f, fd)."""
    n = len(cands)
    if n == 0:
        return []
    f_arr = np.asarray(cands.f, dtype=np.float64)
    fd_arr = np.asarray(cands.fd, dtype=np.float64)
    fdd_arr = np.asarray(cands.fdd, dtype=np.float64)
    st_arr = np.asarray(cands.stat, dtype=np.float64)

    order = np.argsort(-st_arr)
    used = np.zeros(n, dtype=bool)
    clusters: list[dict[str, Any]] = []
    for idx in order:
        if used[idx]:
            continue
        f0 = float(f_arr[idx])
        fd0 = float(fd_arr[idx])
        fdd0 = float(fdd_arr[idx])
        mask = (~used) & (np.abs(f_arr - f0) <= float(df_hz))
        if dfd is not None and dfd > 0.0:
            mask &= np.abs(fd_arr - fd0) <= float(dfd)
        used |= mask
        clusters.append(
            {
                "cluster_id": len(clusters),
                "n_members": int(np.sum(mask)),
                "f": f0,
                "fd": fd0,
                "fdd": fdd0,
                "stat": float(st_arr[idx]),
            }
        )
        if len(clusters) >= int(max_clusters):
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
        data.sft_paths,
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
    line_pad_hz: float = 1.0e-3,
    doppler_veto: bool = True,
    hw_match_hz: float = 1.0e-3,
    check_single_detector: bool = True,
    zoom: bool = True,
    zoom_factor: float = 2.0,
    min_growth_fraction: float = 0.70,
    zoom_alpha: float = 0.01,
    threads: int = 1,
    device: str | None = None,
) -> FollowUpResult:
    """Cluster search candidates, apply instrumental/injection vetoes, and run zoomed follow-up.

    Executes a standard continuous-wave post-search follow-up pipeline:

    1. **Clustering**: groups nearby candidates in ``(f, fd)`` around the loudest
       member in descending statistic order.
    2. **Known-line veto**: flags clusters whose Doppler-shifted detector-frame
       frequency overlaps any :class:`LineMask` (from ``line_masks`` or ``data.masks``).
    3. **Hardware-injection veto**: flags clusters coinciding with known hardware
       injections (e.g. from :func:`vernier.gwosc.fetch_hardware_injections`).
    4. **Single-detector consistency veto**: when ``data`` has ``>= 2`` detectors,
       evaluates per-detector ``2F`` around each cluster and vetoes candidates
       whose single-detector statistic exceeds the multi-detector statistic
       (Keitel et al. 2014 F-statistic line veto).
    5. **Zoomed longer-``T_seg`` re-search**: re-evaluates surviving clusters with
       longer coherent segments (``T_seg_zoom = min(T_obs, zoom_factor * T_seg_init)``)
       and verifies that the excess significance grows consistently with a real
       astrophysical signal rather than stationary noise.

    Parameters
    ----------
    result_or_candidates : SearchResult or Candidates
        Search output or raw candidate table to follow up.
    data : Data, optional
        Dataset used for single-detector consistency and zoomed re-search. When
        omitted, only clustering, line-mask, and hardware-injection vetoes run.
    design : Design, optional
        Search design that produced the candidates (supplies sky position,
        reference epoch, and initial ``T_seg`` / ``N``).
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
        Maximum number of top clusters to evaluate.
    line_pad_hz : float, default 1e-3
        Extra frequency half-width in Hz around each line mask during veto checks.
    doppler_veto : bool, default True
        If ``True``, project candidate SSB frequency to each detector's Earth-Doppler
        frequency range during ``data.window_gps`` when testing line-mask overlap.
    hw_match_hz : float, default 1e-3
        Frequency tolerance in Hz for hardware-injection coincidence.
    check_single_detector : bool, default True
        Run single-detector H1 vs. L1 consistency check when ``data`` has ``>= 2`` detectors.
    zoom : bool, default True
        Run a zoomed longer-coherence-time re-search on clusters passing all vetoes.
    zoom_factor : float, default 2.0
        Target multiplier on segment coherence time ``T_seg`` for the zoomed re-search.
    min_growth_fraction : float, default 0.70
        Minimum fraction of the expected coherent significance growth required to
        survive the zoom check (or minimum fraction of ``stat_initial`` when already
        fully coherent ``N_initial == 1``).
    zoom_alpha : float, default 0.01
        False-alarm probability used for the trials-corrected ``chi^2_{4 N_zoom}``
        threshold across the zoomed re-search box.
    threads : int, default 1
        OpenMP threads for single-detector and zoomed re-searches.
    device : {"cpu", "gpu", "auto"}, optional
        Execution device for single-detector and zoomed re-searches.

    Returns
    -------
    FollowUpResult
        Structured table of :class:`FollowUpCandidate` objects with verdicts and summary.
    """
    if isinstance(result_or_candidates, SearchResult):
        cands = result_or_candidates.candidates
    elif isinstance(result_or_candidates, Candidates):
        cands = result_or_candidates
    else:
        raise TypeError(
            f"result_or_candidates must be SearchResult or Candidates, got {type(result_or_candidates).__name__}"
        )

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
    clusters = _cluster_candidates(cands, df_hz=df_clust, dfd=cluster_dfd, max_clusters=max_clusters)

    # Combine explicit line_masks and data.masks
    all_masks: list[LineMask] = []
    if data is not None:
        all_masks.extend(data.masks)
    if line_masks is not None:
        all_masks.extend(_coerce_mask(m) for m in line_masks)

    doppler_bounds: dict[str, tuple[float, float]] = {}
    if data is not None and doppler_veto and ra_rad is not None and dec_rad is not None:
        doppler_bounds = _detector_doppler_bounds(data, ra_rad, dec_rad)

    # Pre-build single-detector data views once if needed
    sd_views: dict[str, Data] = {}
    can_run_data = data is not None and ra_rad is not None and dec_rad is not None
    if can_run_data and check_single_detector and len(data.detectors) >= 2:
        for det in data.detectors:
            sd_views[det] = _single_det_data_view(data, det)

    out_cands: list[FollowUpCandidate] = []
    for cl in clusters:
        f0 = float(cl["f"])
        fd0 = float(cl["fd"])
        fdd0 = float(cl["fdd"])
        st0 = float(cl["stat"])
        sig0 = _chi2_sigma(st0, n_init)

        # 1. Known detector-frame line veto
        line_hit: str | None = None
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
                break
        if line_hit is not None:
            out_cands.append(
                FollowUpCandidate(
                    cluster_id=cl["cluster_id"],
                    n_members=cl["n_members"],
                    f=f0,
                    fd=fd0,
                    fdd=fdd0,
                    stat_initial=st0,
                    verdict="VETO_LINE",
                    veto_reason=f"overlaps known line mask {line_hit}",
                    line_hit=line_hit,
                    T_seg_initial=t_seg_init,
                    N_initial=n_init,
                    sigma_initial=sig0,
                )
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
            out_cands.append(
                FollowUpCandidate(
                    cluster_id=cl["cluster_id"],
                    n_members=cl["n_members"],
                    f=f0,
                    fd=fd0,
                    fdd=fdd0,
                    stat_initial=st0,
                    verdict="VETO_HW_INJ",
                    veto_reason=f"matches hardware injection {hw_hit}",
                    hw_inj_hit=hw_hit,
                    T_seg_initial=t_seg_init,
                    N_initial=n_init,
                    sigma_initial=sig0,
                )
            )
            continue

        # 3. Single-detector consistency veto (Keitel et al. 2014 F-statistic line veto)
        sd_stats: dict[str, float] = {}
        sd_ok: bool | None = None
        if sd_views and data is not None and ra_rad is not None and dec_rad is not None:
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
                )
                sd_stats[det] = round(st_d, 3)

            max_sd_det = max(sd_stats, key=lambda k: sd_stats[k])
            max_sd_val = sd_stats[max_sd_det]
            ref_multi = max(st0, st_multi_local)
            # Single-detector veto: any individual detector exceeds the multi-detector 2F
            if max_sd_val > ref_multi * 1.02:
                sd_ok = False
                out_cands.append(
                    FollowUpCandidate(
                        cluster_id=cl["cluster_id"],
                        n_members=cl["n_members"],
                        f=f0,
                        fd=fd0,
                        fdd=fdd0,
                        stat_initial=st0,
                        verdict="VETO_SINGLE_DET",
                        veto_reason=f"single-detector dominance ({max_sd_det} 2F={max_sd_val:.1f} > multi {ref_multi:.1f})",
                        single_det_stats=sd_stats,
                        single_det_consistent=False,
                        T_seg_initial=t_seg_init,
                        N_initial=n_init,
                        sigma_initial=sig0,
                    )
                )
                continue
            sd_ok = True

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
            )
            sig_z = _chi2_sigma(st_z, n_zoom)
            exp_grow = math.sqrt(float(n_init) / float(n_zoom))
            obs_grow = sig_z / max(sig0, 1.0e-6)
            # Trials-corrected chi^2 threshold across the zoomed (f, fd) box
            n_f_zoom = max(1, int(math.ceil(2.0 * half_f_z * 2.0 * t_zoom)))
            dfd_step_z = 1.0 / (2.0 * max(t_zoom, 1.0) ** 2)
            n_fd_zoom = 1 if half_fd_z <= 0.0 else min(9, max(1, int(math.ceil(2.0 * half_fd_z / max(dfd_step_z, 1e-18))) | 1))
            n_trials_zoom = max(1, n_f_zoom * n_fd_zoom)
            from scipy.stats import chi2 as _chi2
            thr_zoom = float(_chi2.isf(float(zoom_alpha) / float(n_trials_zoom), df=4 * int(n_zoom)))
            survived = (st_z >= thr_zoom) and (obs_grow >= float(min_growth_fraction) * exp_grow)
            out_cands.append(
                FollowUpCandidate(
                    cluster_id=cl["cluster_id"],
                    n_members=cl["n_members"],
                    f=f0,
                    fd=fd0,
                    fdd=fdd0,
                    stat_initial=st0,
                    verdict="SURVIVED" if survived else "REJECTED_ZOOM",
                    veto_reason=(
                        f"zoom N={n_init}->{n_zoom} sigma {sig0:.1f}->{sig_z:.1f} ({obs_grow:.2f}x vs exp {exp_grow:.2f}x)"
                        if survived
                        else f"zoom rejected (2F={st_z:.1f} vs thr {thr_zoom:.1f}, growth {obs_grow:.2f}x vs exp {exp_grow:.2f}x)"
                    ),
                    single_det_stats=sd_stats,
                    single_det_consistent=sd_ok,
                    stat_zoom=round(st_z, 3),
                    f_zoom=f_z,
                    T_seg_initial=t0_seg,
                    T_seg_zoom=t_zoom,
                    N_initial=n_init,
                    N_zoom=n_zoom,
                    sigma_initial=round(sig0, 2),
                    sigma_zoom=round(sig_z, 2),
                    growth_ratio=round(obs_grow, 3),
                    expected_growth=round(exp_grow, 3),
                )
            )
        else:
            out_cands.append(
                FollowUpCandidate(
                    cluster_id=cl["cluster_id"],
                    n_members=cl["n_members"],
                    f=f0,
                    fd=fd0,
                    fdd=fdd0,
                    stat_initial=st0,
                    verdict="SURVIVED",
                    veto_reason="passed all active vetoes (zoom skipped)",
                    single_det_stats=sd_stats,
                    single_det_consistent=sd_ok,
                    T_seg_initial=t_seg_init,
                    N_initial=n_init,
                    sigma_initial=round(sig0, 2),
                )
            )

    return FollowUpResult(
        candidates=out_cands,
        n_raw=len(cands),
        n_clusters=len(out_cands),
        ref_time_gps=ref_time_gps,
    )
