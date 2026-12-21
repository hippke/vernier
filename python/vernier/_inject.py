# SPDX-License-Identifier: GPL-3.0-or-later
"""Strain sensitivity, signal injection, and measured upper-limit helpers."""
from __future__ import annotations

import copy
from dataclasses import dataclass, field
import math
import os
from pathlib import Path
import tempfile
from typing import Any, Mapping, Sequence

import numpy as np

from ._data import Data
from ._design import Design
from ._results import Candidates, SearchResult
from ._target import Target


@dataclass(frozen=True)
class Injection:
    """Simulated continuous gravitational-wave signal in the SSB frame.

    Parameters
    ----------
    f : float
        Signal frequency at ``ref_time`` in Hz.
    h0 : float
        Gravitational-wave strain amplitude ``h_0 > 0``.
    fd : float, default 0.0
        First frequency derivative in Hz/s.
    fdd : float, default 0.0
        Second frequency derivative in Hz/s^2.
    cosi : float, default 0.0
        Cosine of inclination angle ``cos(iota)`` in ``[-1, 1]``.
    psi : float, default 0.0
        Polarisation angle in radians.
    phi0 : float, default 0.0
        Initial phase at ``ref_time`` in radians.
    ref_time : float, optional
        Reference GPS epoch in seconds. Defaults to the plan's ``ref_time_gps``.
    """

    f: float
    h0: float
    fd: float = 0.0
    fdd: float = 0.0
    cosi: float = 0.0
    psi: float = 0.0
    phi0: float = 0.0
    ref_time: float | None = None

    def __post_init__(self) -> None:
        if not (math.isfinite(self.f) and self.f > 0.0):
            raise ValueError(f"f must be positive and finite, got {self.f!r}")
        if not (math.isfinite(self.h0) and self.h0 > 0.0):
            raise ValueError(f"h0 must be positive and finite, got {self.h0!r}")
        if not (math.isfinite(self.fd) and math.isfinite(self.fdd)):
            raise ValueError("fd and fdd must be finite")
        if not (-1.0 <= float(self.cosi) <= 1.0):
            raise ValueError(f"cosi must be in [-1, 1], got {self.cosi!r}")
        if not (math.isfinite(self.psi) and math.isfinite(self.phi0)):
            raise ValueError("psi and phi0 must be finite")
        if self.ref_time is not None and not math.isfinite(self.ref_time):
            raise ValueError(f"ref_time must be finite, got {self.ref_time!r}")

    @classmethod
    def from_depth(
        cls,
        depth: float,
        sqrt_sn: float,
        f: float,
        *,
        fd: float = 0.0,
        fdd: float = 0.0,
        cosi: float = 0.0,
        psi: float = 0.0,
        phi0: float = 0.0,
        ref_time: float | None = None,
    ) -> Injection:
        """Create an :class:`Injection` from sensitivity depth ``D = sqrt(S_n) / h0``."""
        if not (math.isfinite(depth) and depth > 0.0):
            raise ValueError(f"depth must be positive and finite, got {depth!r}")
        if not (math.isfinite(sqrt_sn) and sqrt_sn > 0.0):
            raise ValueError(f"sqrt_sn must be positive and finite, got {sqrt_sn!r}")
        return cls(
            f=float(f),
            h0=float(sqrt_sn) / float(depth),
            fd=float(fd),
            fdd=float(fdd),
            cosi=float(cosi),
            psi=float(psi),
            phi0=float(phi0),
            ref_time=ref_time,
        )

    @classmethod
    def random(
        cls,
        target: Target,
        *,
        h0: float | None = None,
        depth: float | None = None,
        sqrt_sn: float | None = None,
        n: int = 1,
        seed: int = 0,
        ref_time: float | None = None,
        margin_hz: float = 0.0,
    ) -> list[Injection]:
        """Draw ``n`` isotropic CW injections uniformly inside ``target``.

        Draws ``cos(iota) ~ U[-1, 1]``, ``psi ~ U[-pi/4, pi/4]``,
        ``phi0 ~ U[0, 2*pi]``, stratified uniform frequencies in ``target.f``,
        and uniform ``(fd, fdd)`` in ``target.fd_range`` / ``target.fdd_range``.
        Specify either ``h0`` or ``(depth, sqrt_sn)``.
        """
        if n < 1:
            raise ValueError(f"n must be >= 1, got {n!r}")
        if h0 is None:
            if depth is None or sqrt_sn is None:
                raise ValueError("specify either h0=... or both depth=... and sqrt_sn=...")
            amp = float(sqrt_sn) / float(depth)
        else:
            if depth is not None:
                raise ValueError("specify either h0 or depth, not both")
            amp = float(h0)

        f_lo, f_hi = target.f
        m = min(float(margin_hz), 0.25 * (f_hi - f_lo))
        lo, hi = f_lo + m, f_hi - m
        slot = (hi - lo) / n
        fd_lo, fd_hi = target.fd_range
        fdd_lo, fdd_hi = target.fdd_range
        rng = np.random.default_rng(int(seed))
        out: list[Injection] = []
        for i in range(n):
            fa = lo + i * slot + 0.1 * slot
            fb = lo + (i + 1) * slot - 0.1 * slot
            f_val = float(rng.uniform(fa, fb)) if fb > fa else float(0.5 * (fa + fb))
            fd_val = float(rng.uniform(fd_lo, fd_hi)) if fd_hi > fd_lo else float(fd_lo)
            fdd_val = float(rng.uniform(fdd_lo, fdd_hi)) if fdd_hi > fdd_lo else float(fdd_lo)
            out.append(
                cls(
                    f=f_val,
                    h0=amp,
                    fd=fd_val,
                    fdd=fdd_val,
                    cosi=float(rng.uniform(-1.0, 1.0)),
                    psi=float(rng.uniform(-0.25 * math.pi, 0.25 * math.pi)),
                    phi0=float(rng.uniform(0.0, 2.0 * math.pi)),
                    ref_time=ref_time if ref_time is not None else target.ref_time,
                )
            )
        return out

    def to_dict(self) -> dict[str, Any]:
        """Serialize to the dictionary format expected by ``vernier.run.run(..., inject=...)``."""
        d: dict[str, Any] = {
            "f": float(self.f),
            "fd": float(self.fd),
            "fdd": float(self.fdd),
            "h0": float(self.h0),
            "cosi": float(self.cosi),
            "psi": float(self.psi),
            "phi0": float(self.phi0),
        }
        if self.ref_time is not None:
            d["ref_time_gps"] = float(self.ref_time)
        return d


@dataclass(frozen=True)
class Sensitivity:
    """Certified gravitational-wave strain sensitivity ``h_0(f) = sqrt(S_n(f)) / D``.

    Attributes
    ----------
    depth : float
        Certified sensitivity depth ``D`` at ``p_det``.
    p_det : float
        Detection probability level (e.g., ``0.9``).
    f_lo : ndarray
        Lower edges of frequency sub-bands in Hz.
    f_hi : ndarray
        Upper edges of frequency sub-bands in Hz.
    f_mid : ndarray
        Sub-band midpoints in Hz.
    sqrt_sn : ndarray
        Harmonic-mean detector ASD ``sqrt(S_n)`` per sub-band (Hz^-1/2).
    h0 : ndarray
        Certified strain amplitude sensitivity ``h_0`` per sub-band.
    """

    depth: float
    p_det: float
    f_lo: np.ndarray
    f_hi: np.ndarray
    f_mid: np.ndarray
    sqrt_sn: np.ndarray
    h0: np.ndarray

    def at(self, f: float) -> float:
        """Return the strain sensitivity ``h_0`` for the sub-band containing ``f`` Hz."""
        fv = float(f)
        idx = int(np.searchsorted(self.f_hi, fv, side="left"))
        if idx >= self.h0.size:
            idx = self.h0.size - 1
        if fv < float(self.f_lo[0]) - 1e-9 or fv > float(self.f_hi[-1]) + 1e-9:
            raise ValueError(f"frequency {fv} Hz lies outside [{self.f_lo[0]}, {self.f_hi[-1]}] Hz")
        return float(self.h0[idx])

    def to_dict(self) -> dict[str, Any]:
        """Serialize sensitivity arrays to a plain dictionary."""
        return {
            "depth": float(self.depth),
            "p_det": float(self.p_det),
            "f_lo": self.f_lo.tolist(),
            "f_hi": self.f_hi.tolist(),
            "f_mid": self.f_mid.tolist(),
            "sqrt_sn": self.sqrt_sn.tolist(),
            "h0": self.h0.tolist(),
        }

    def to_dataframe(self) -> Any:
        """Convert per-sub-band sensitivity to a :class:`pandas.DataFrame`."""
        try:
            import pandas as pd
        except ImportError as exc:
            raise ImportError("pandas is required for to_dataframe()") from exc
        return pd.DataFrame(
            {
                "f_lo": self.f_lo,
                "f_hi": self.f_hi,
                "f_mid": self.f_mid,
                "sqrt_sn": self.sqrt_sn,
                "h0": self.h0,
            }
        )

    def summary(self) -> str:
        """Return a concise summary of the certified strain sensitivity."""
        fin = self.h0[np.isfinite(self.h0)]
        med = float(np.median(fin)) if fin.size else float("nan")
        lo = float(np.min(fin)) if fin.size else float("nan")
        hi = float(np.max(fin)) if fin.size else float("nan")
        return (
            f"Sensitivity(D{round(self.p_det * 100)}={self.depth:.2f}, "
            f"band=[{self.f_lo[0]:g}, {self.f_hi[-1]:g}] Hz, {self.h0.size} sub-band(s)): "
            f"median h0={med:.3e} (range {lo:.3e} .. {hi:.3e})"
        )


def sensitivity(
    design: Design,
    data: Data,
    *,
    band_width: float = 1.0,
    p_det: float | None = None,
) -> Sensitivity:
    """Compute certified strain sensitivity ``h_0(f) = sqrt(S_n(f)) / D`` across a design's band.

    Parameters
    ----------
    design : Design
        Certified search design.
    data : Data
        Dataset used to obtain per-sub-band harmonic-mean ASD ``sqrt(S_n)``.
    band_width : float, default 1.0
        Width of each frequency sub-band in Hz.
    p_det : float, optional
        Detection probability level. If specified and different from
        ``design.p_det``, re-certifies the design at ``p_det``.

    Returns
    -------
    Sensitivity
        Certified strain sensitivity per sub-band.
    """
    if not isinstance(design, Design):
        raise TypeError(f"design must be a vernier.Design instance, got {type(design).__name__}")
    if not isinstance(data, Data):
        raise TypeError(f"data must be a vernier.Data instance, got {type(data).__name__}")

    d_obj = design
    if p_det is not None and (design.certificate is None or abs(float(p_det) - design.p_det) > 1e-9):
        d_obj = design.certify(data, p_det=float(p_det))
    if d_obj.depth is None:
        raise ValueError("design is not certified; call design.certify(data) first")

    asd = data.asd(band=d_obj.band, width_hz=band_width)
    sn = np.asarray(asd["sqrt_sn"], dtype=np.float64)
    h0 = sn / float(d_obj.depth)
    return Sensitivity(
        depth=float(d_obj.depth),
        p_det=float(d_obj.p_det),
        f_lo=asd["f_lo"],
        f_hi=asd["f_hi"],
        f_mid=asd["f_mid"],
        sqrt_sn=sn,
        h0=h0,
    )


@dataclass(frozen=True)
class InjectionResult:
    """Outcome of injecting one or more simulated CW signals into a search.

    Attributes
    ----------
    injections : list of Injection
        Injected signals.
    detected : ndarray of bool
        Whether each injection was recovered within ``match_df``.
    recovered : list of dict or None
        Loudest matching candidate dictionary for each injection, or ``None``.
    search_result : SearchResult
        Full search result of the injected run.
    match_df : float
        Frequency matching half-width in Hz used to decide detection.
    """

    injections: list[Injection]
    detected: np.ndarray
    recovered: list[dict[str, Any] | None]
    search_result: SearchResult
    match_df: float

    @property
    def n_detected(self) -> int:
        """Number of recovered injections."""
        return int(np.sum(self.detected))

    @property
    def detection_fraction(self) -> float:
        """Fraction of injections recovered."""
        return float(np.mean(self.detected)) if self.detected.size else 0.0

    def summary(self) -> str:
        """Return a concise summary of injection recovery."""
        return (
            f"InjectionResult: {self.n_detected}/{len(self.injections)} detected "
            f"({100.0 * self.detection_fraction:.1f}%, match_df={self.match_df:.3g} Hz, "
            f"candidates={len(self.search_result.candidates)})"
        )


def _default_match_df(design: Design) -> float:
    """Conservative default frequency recovery half-width in Hz."""
    st_fin = design.raw_plan["stages"][-1]
    T_fin = float(st_fin["T"])
    L_fin = float(st_fin["L"])
    # Cover final bin width + modest spin-down/parameter correlation radius, capped cleanly.
    return max(20.0 / max(1.0, T_fin), 5.0 / max(1.0, L_fin), 1e-3)


def _match_injections(
    cands: Candidates,
    injs: Sequence[Injection],
    match_df: float,
    tref_plan: float,
) -> tuple[np.ndarray, list[dict[str, Any] | None]]:
    det = np.zeros(len(injs), dtype=bool)
    rec: list[dict[str, Any] | None] = []
    for i, inj in enumerate(injs):
        dt = tref_plan - float(inj.ref_time if inj.ref_time is not None else tref_plan)
        f_at_ref = inj.f + inj.fd * dt + 0.5 * inj.fdd * dt * dt
        near = cands.near(f_at_ref, df=match_df)
        if len(near) > 0:
            det[i] = True
            rec.append(near.top(1)[0])
        else:
            rec.append(None)
    return det, rec


def inject(
    design: Design,
    data: Data,
    injections: Injection | Mapping[str, Any] | Sequence[Injection | Mapping[str, Any]],
    *,
    match_df: float | None = None,
    threads: int = 1,
    device: str | None = None,
    prep_cache: str | os.PathLike[str] | None = None,
    checkpoint: str | os.PathLike[str] | None = None,
) -> InjectionResult:
    """Inject one or more simulated CW signals into ``data`` and run ``design``.

    Uses Vernier's exact SSB time-domain/band-series injection path. Pass
    ``prep_cache`` to reuse the prepared noise band-series across repeated
    injection calls without redoing barycentring.

    Parameters
    ----------
    design : Design
        Search design to run on the injected data.
    data : Data
        Background SFT dataset.
    injections : Injection, dict, or sequence thereof
        One or more simulated signals to inject.
    match_df : float, optional
        Frequency matching half-width in Hz for declaring recovery.
    threads : int, default 1
        OpenMP threads per tile.
    device : {"cpu", "gpu", "auto"}, optional
        Execution device (defaults to ``design.device``).
    prep_cache : path-like, optional
        Band-series cache directory shared across injections on the same data.
    checkpoint : path-like, optional
        Optional output directory for the injected search run.

    Returns
    -------
    InjectionResult
        Per-injection detection flags, loudest matching candidates, and full run result.
    """
    if not isinstance(design, Design):
        raise TypeError(f"design must be a vernier.Design instance, got {type(design).__name__}")
    if not isinstance(data, Data):
        raise TypeError(f"data must be a vernier.Data instance, got {type(data).__name__}")

    if isinstance(injections, (Injection, Mapping)):
        raw_list: list[Any] = [injections]
    else:
        raw_list = list(injections)
    if not raw_list:
        raise ValueError("injections must contain at least one Injection")

    inj_objs: list[Injection] = []
    for item in raw_list:
        if isinstance(item, Injection):
            inj_objs.append(item)
        elif isinstance(item, Mapping):
            inj_objs.append(
                Injection(
                    f=float(item.get("f", item.get("f0", item.get("Freq", 0.0)))),
                    h0=float(item["h0"]),
                    fd=float(item.get("fd", item.get("f1dot", 0.0))),
                    fdd=float(item.get("fdd", item.get("f2dot", 0.0))),
                    cosi=float(item.get("cosi", 0.0)),
                    psi=float(item.get("psi", 0.0)),
                    phi0=float(item.get("phi0", 0.0)),
                    ref_time=item.get("ref_time", item.get("ref_time_gps", item.get("refTime"))),
                )
            )
        else:
            raise TypeError(f"unsupported injection entry: {type(item).__name__}")

    df_tol = float(match_df) if match_df is not None else _default_match_df(design)
    if not (math.isfinite(df_tol) and df_tol > 0.0):
        raise ValueError(f"match_df must be positive and finite, got {df_tol!r}")

    sr = design.run(
        data,
        threads=threads,
        device=device,
        checkpoint=checkpoint,
        certified=False,
        inject=inj_objs,
        prep_cache=prep_cache,
    )
    tref = float(design.raw_plan["box"]["ref_time_gps"])
    det, rec = _match_injections(sr.candidates, inj_objs, df_tol, tref)
    return InjectionResult(
        injections=inj_objs,
        detected=det,
        recovered=rec,
        search_result=sr,
        match_df=df_tol,
    )


@dataclass(frozen=True)
class UpperLimit:
    """Measured sensitivity depth and strain upper limit from synthetic injections.

    Attributes
    ----------
    level : float
        Detection efficiency level (e.g., ``0.90`` for ``D90`` / ``h0^90%``).
    depth : float
        Fitted sensitivity depth ``D_level``.
    depth_sd : float
        Bootstrap standard deviation of ``depth`` (``nan`` if ``nboot == 0``).
    depth_ci : tuple of (float, float)
        68 % bootstrap confidence interval ``(lo, hi)`` for ``depth``.
    h0 : float
        Strain upper limit ``sqrt(S_n) / depth``.
    h0_ci : tuple of (float, float)
        68 % confidence interval for ``h0`` (``(sqrt_sn / ci_hi, sqrt_sn / ci_lo)``).
    sqrt_sn : float
        Harmonic-mean detector ASD ``sqrt(S_n)`` in the band.
    band : tuple of (float, float)
        Frequency band ``(f_lo, f_hi)`` in Hz.
    table : list of tuple
        Empirical efficiency table ``[(D, n_detected, n_injected, fraction), ...]``.
    model : str
        Efficiency curve model (``"logistic"`` or ``"mixture"``).
    n_injections : int
        Total number of injections evaluated.
    per_band : list of UpperLimit
        Per-sub-band upper limits when ``band_width`` was requested.
    """

    level: float
    depth: float
    depth_sd: float
    depth_ci: tuple[float, float]
    h0: float
    h0_ci: tuple[float, float]
    sqrt_sn: float
    band: tuple[float, float]
    table: list[tuple[float, int, int, float]]
    model: str
    n_injections: int
    per_band: list[UpperLimit] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        """Serialize the upper limit to a JSON-friendly dictionary."""
        return {
            "level": self.level,
            "depth": self.depth,
            "depth_sd": self.depth_sd,
            "depth_ci": list(self.depth_ci),
            "h0": self.h0,
            "h0_ci": list(self.h0_ci),
            "sqrt_sn": self.sqrt_sn,
            "band": list(self.band),
            "table": [list(r) for r in self.table],
            "model": self.model,
            "n_injections": self.n_injections,
            "per_band": [b.to_dict() for b in self.per_band],
        }

    def to_dataframe(self) -> Any:
        """Convert per-band upper limits (or this single band) to a :class:`pandas.DataFrame`."""
        try:
            import pandas as pd
        except ImportError as exc:
            raise ImportError("pandas is required for to_dataframe()") from exc
        rows = self.per_band if self.per_band else [self]
        return pd.DataFrame(
            [
                {
                    "f_lo": r.band[0],
                    "f_hi": r.band[1],
                    "level": r.level,
                    "depth": r.depth,
                    "depth_sd": r.depth_sd,
                    "h0": r.h0,
                    "h0_lo": r.h0_ci[0],
                    "h0_hi": r.h0_ci[1],
                    "sqrt_sn": r.sqrt_sn,
                    "n_injections": r.n_injections,
                }
                for r in rows
            ]
        )

    def summary(self) -> str:
        """Return a concise summary of the measured upper limit."""
        pct = round(self.level * 100)
        sd_str = f" +/- {self.depth_sd:.2f}" if math.isfinite(self.depth_sd) else ""
        lines = [
            f"UpperLimit [{self.band[0]:g}, {self.band[1]:g}] Hz ({self.model}, n={self.n_injections}):",
            f"  D{pct}   = {self.depth:.2f}{sd_str} (68% CI [{self.depth_ci[0]:.2f}, {self.depth_ci[1]:.2f}])",
            f"  h0^{pct}% = {self.h0:.3e} (sqrt_sn={self.sqrt_sn:.3e})",
        ]
        if self.per_band:
            lines.append(f"  sub-bands: {len(self.per_band)}")
        return "\n".join(lines)


def _measure_single_band_ul(
    design: Design,
    data: Data,
    *,
    level: float,
    depths: Sequence[float],
    n_per_depth: int,
    batch_size: int,
    model: str,
    nboot: int,
    seed: int,
    threads: int,
    device: str | None,
    prep_cache: Path,
    match_df: float,
) -> UpperLimit:
    band = design.band
    asd_info = data.asd(band=band, width_hz=band[1] - band[0])
    sqrt_sn = float(np.nanmedian(asd_info["sqrt_sn"]))
    if not (math.isfinite(sqrt_sn) and sqrt_sn > 0.0):
        raise ValueError(f"could not determine positive finite ASD sqrt(S_n) in band {band}")

    # Lift intermediate caps slightly if needed during batched multi-injection runs
    # without altering thresholds or stage structure.
    p_run = copy.deepcopy(design.raw_plan)
    for st in p_run["stages"]:
        cap = st["select"].get("cap")
        if cap is not None and "per_tile" in cap:
            cap["per_tile"] = max(int(cap["per_tile"]), 100000)
    run_design = Design(p_run, certificate=None, report=design.report, device=design.device, validate=False)
    target = design.target
    tref = float(p_run["box"]["ref_time_gps"])

    all_D: list[float] = []
    all_det: list[bool] = []
    bsize = max(1, int(batch_size))

    for d_idx, D_val in enumerate(depths):
        injs = Injection.random(
            target,
            depth=float(D_val),
            sqrt_sn=sqrt_sn,
            n=int(n_per_depth),
            seed=int(seed) + 1009 * d_idx,
            ref_time=tref,
            margin_hz=min(0.02, 0.05 * target.bandwidth),
        )
        for off in range(0, len(injs), bsize):
            batch = injs[off : off + bsize]
            ir = inject(
                run_design,
                data,
                batch,
                match_df=match_df,
                threads=threads,
                device=device,
                prep_cache=prep_cache,
            )
            all_D.extend([float(D_val)] * len(batch))
            all_det.extend(bool(x) for x in ir.detected)

    from . import efficiency as _eff
    D_arr = np.asarray(all_D, dtype=np.float64)
    det_arr = np.asarray(all_det, dtype=bool)
    tbl = _eff.efficiency_table(D_arr, det_arr)

    key = f"D{round(level * 100)}"
    if det_arr.all() or not det_arr.any():
        # Degenerate all-detected or none-detected bracket: return boundary estimate cleanly.
        d_est = float(np.max(D_arr)) if det_arr.all() else float(np.min(D_arr))
        d_sd = float("nan")
        d_ci = (float("nan"), float("nan"))
    else:
        res = _eff.analyse(D_arr, det_arr, model=model, levels=(level,), nboot=nboot, seed=seed)
        d_est = float(res[key])
        d_sd = float(res.get(key + "_sd", float("nan")))
        ci_raw = res.get(key + "_ci68", [float("nan"), float("nan")])
        d_ci = (float(ci_raw[0]), float(ci_raw[1]))

    h0 = sqrt_sn / d_est if (math.isfinite(d_est) and d_est > 0.0) else float("nan")
    h0_lo = sqrt_sn / d_ci[1] if (math.isfinite(d_ci[1]) and d_ci[1] > 0.0) else float("nan")
    h0_hi = sqrt_sn / d_ci[0] if (math.isfinite(d_ci[0]) and d_ci[0] > 0.0) else float("nan")
    return UpperLimit(
        level=float(level),
        depth=d_est,
        depth_sd=d_sd,
        depth_ci=d_ci,
        h0=h0,
        h0_ci=(h0_lo, h0_hi),
        sqrt_sn=sqrt_sn,
        band=band,
        table=tbl,
        model=model,
        n_injections=int(D_arr.size),
    )


def upper_limit(
    design: Design,
    data: Data,
    *,
    level: float = 0.90,
    depths: Sequence[float] | None = None,
    n_per_depth: int = 16,
    batch_size: int = 4,
    band_width: float | None = None,
    model: str = "logistic",
    nboot: int = 200,
    seed: int = 0,
    threads: int = 1,
    device: str | None = None,
    prep_cache: str | os.PathLike[str] | None = None,
    match_df: float | None = None,
) -> UpperLimit:
    """Measure the empirical sensitivity depth and strain upper limit via injections.

    Injects isotropic continuous-wave signals at multiple depths, reuses the
    prepared noise band-series via ``prep_cache``, fits the detection efficiency
    curve with :func:`vernier.efficiency.analyse`, and converts to strain ``h_0``.

    Parameters
    ----------
    design : Design
        Search design whose thresholds and stages are evaluated.
    data : Data
        Dataset into which simulated signals are injected.
    level : float, default 0.90
        Target detection efficiency in ``(0, 1)`` (e.g., ``0.90`` or ``0.95``).
    depths : sequence of float, optional
        Sensitivity depths ``D = sqrt(S_n) / h0`` to probe. Defaults to 5
        depths bracketing ``design.depth`` (or ``[5, 10, 15, 25, 40]`` if uncertified).
    n_per_depth : int, default 16
        Number of isotropic injections per depth level.
    batch_size : int, default 4
        Injections placed simultaneously per search evaluation (kept separated in frequency).
    band_width : float, optional
        If provided, splits ``design.band`` into sub-bands of width ``band_width``
        Hz and measures an upper limit per sub-band (stored in ``result.per_band``).
    model : {"logistic", "mixture"}, default "logistic"
        Efficiency curve model fitted by maximum likelihood.
    nboot : int, default 200
        Number of nonparametric bootstrap resamples for uncertainty estimation.
    seed : int, default 0
        Random seed for injection sampling and bootstrap resampling.
    threads : int, default 1
        OpenMP threads per tile.
    device : {"cpu", "gpu", "auto"}, optional
        Execution device (defaults to ``design.device``).
    prep_cache : path-like, optional
        Directory for caching the prepared noise band-series across injections.
        Uses a temporary directory if omitted.
    match_df : float, optional
        Frequency matching half-width in Hz for declaring recovery.

    Returns
    -------
    UpperLimit
        Measured depth ``D_level``, bootstrap CI, strain ``h0``, and efficiency table.
    """
    from . import efficiency as _eff
    if not isinstance(design, Design):
        raise TypeError(f"design must be a vernier.Design instance, got {type(design).__name__}")
    if not isinstance(data, Data):
        raise TypeError(f"data must be a vernier.Data instance, got {type(data).__name__}")
    if not (0.0 < float(level) < 1.0):
        raise ValueError(f"level must be in (0, 1), got {level!r}")
    if model not in _eff.MODELS:
        raise ValueError(f"model must be one of {tuple(_eff.MODELS)}, got {model!r}")
    if n_per_depth < 1:
        raise ValueError(f"n_per_depth must be >= 1, got {n_per_depth!r}")

    if depths is None:
        d_ref = float(design.depth) if design.depth is not None and design.depth > 0 else 15.0
        depth_list = [round(d_ref * m, 4) for m in (0.6, 0.85, 1.05, 1.3, 1.65)]
    else:
        depth_list = [float(x) for x in depths]
        if not depth_list or any(not (math.isfinite(x) and x > 0.0) for x in depth_list):
            raise ValueError("depths must be a non-empty sequence of positive finite numbers")

    df_tol = float(match_df) if match_df is not None else _default_match_df(design)
    tmp_ctx = tempfile.TemporaryDirectory(prefix="vernier_ul_cache_") if prep_cache is None else None
    cache_dir = Path(tmp_ctx.name) if tmp_ctx is not None else Path(prep_cache)
    cache_dir.mkdir(parents=True, exist_ok=True)
    try:
        if band_width is None:
            return _measure_single_band_ul(
                design,
                data,
                level=float(level),
                depths=depth_list,
                n_per_depth=int(n_per_depth),
                batch_size=int(batch_size),
                model=model,
                nboot=int(nboot),
                seed=int(seed),
                threads=int(threads),
                device=device,
                prep_cache=cache_dir,
                match_df=df_tol,
            )

        if not (math.isfinite(band_width) and band_width > 0.0):
            raise ValueError(f"band_width must be positive and finite, got {band_width!r}")
        f_lo, f_hi = design.band
        sub_uls: list[UpperLimit] = []
        cur = f_lo
        idx = 0
        while cur < f_hi - 1e-12:
            nxt = min(f_hi, cur + float(band_width))
            sub_plan = copy.deepcopy(design.raw_plan)
            sub_plan["box"]["f"] = [float(cur), float(nxt)]
            sub_plan["prep"]["tile"]["df_hz"] = min(float(sub_plan["prep"]["tile"]["df_hz"]), float(nxt - cur))
            sub_design = Design(sub_plan, certificate=design.certificate, report=design.report, device=design.device, validate=False)
            sub_uls.append(
                _measure_single_band_ul(
                    sub_design,
                    data,
                    level=float(level),
                    depths=depth_list,
                    n_per_depth=int(n_per_depth),
                    batch_size=int(batch_size),
                    model=model,
                    nboot=int(nboot),
                    seed=int(seed) + 100003 * idx,
                    threads=int(threads),
                    device=device,
                    prep_cache=cache_dir,
                    match_df=df_tol,
                )
            )
            cur = nxt
            idx += 1

        # Aggregate summary over sub-bands (median depth and h0).
        depths_med = float(np.nanmedian([u.depth for u in sub_uls]))
        h0_med = float(np.nanmedian([u.h0 for u in sub_uls]))
        sn_med = float(np.nanmedian([u.sqrt_sn for u in sub_uls]))
        return UpperLimit(
            level=float(level),
            depth=depths_med,
            depth_sd=float(np.nanstd([u.depth for u in sub_uls])),
            depth_ci=(float(np.nanmin([u.depth for u in sub_uls])), float(np.nanmax([u.depth for u in sub_uls]))),
            h0=h0_med,
            h0_ci=(float(np.nanmin([u.h0 for u in sub_uls])), float(np.nanmax([u.h0 for u in sub_uls]))),
            sqrt_sn=sn_med,
            band=(f_lo, f_hi),
            table=[],
            model=model,
            n_injections=sum(u.n_injections for u in sub_uls),
            per_band=sub_uls,
        )
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()
