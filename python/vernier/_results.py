# SPDX-License-Identifier: GPL-3.0-or-later
"""Search candidates and run-result containers with save/load I/O."""
from __future__ import annotations

import csv
import json
import os
from pathlib import Path
from typing import Any, Iterator, Mapping

import numpy as np

CAND_FIELDS = ("tile", "f", "fd", "fdd", "stat", "chain", "cluster", "flags", "cluster_size", "shift_id")

_SCALAR_FIELDS: tuple[str, ...] = (
    "f",
    "fd",
    "fdd",
    "stat",
    "tile",
    "cluster",
    "flags",
    "cluster_size",
    "shift_id",
)

_FIELD_DTYPES: dict[str, Any] = {
    "tile": np.int64,
    "f": np.float64,
    "fd": np.float64,
    "fdd": np.float64,
    "stat": np.float32,
    "cluster": np.uint32,
    "flags": np.uint32,
    "cluster_size": np.int64,
    "shift_id": np.uint32,
}


def _empty_cand_dict(n_stages: int = 0) -> dict[str, np.ndarray]:
    out: dict[str, np.ndarray] = {k: np.zeros(0, dtype=dt) for k, dt in _FIELD_DTYPES.items()}
    out["chain"] = np.zeros((0, max(0, int(n_stages))), dtype=np.float32)
    return out


class Candidates:
    """Structured table of continuous-wave search candidates.

    Provides column attribute access (``.f``, ``.fd``, ``.fdd``, ``.stat``,
    ``.chain``, ...), indexing/slicing, filtering, conversion to a NumPy
    structured array or :class:`pandas.DataFrame`, and ``.npz``/``.csv`` I/O.

    Parameters
    ----------
    arrays : mapping of str to ndarray
        Candidate column arrays matching Vernier's ``candidates.npz`` schema
        (at minimum ``f``, ``fd``, ``fdd``, ``stat``).
    """

    def __init__(self, arrays: Mapping[str, np.ndarray]) -> None:
        if "f" not in arrays or "stat" not in arrays:
            raise ValueError("Candidates requires at least 'f' and 'stat' arrays")
        f_arr = np.asarray(arrays["f"], dtype=np.float64).ravel()
        n = int(f_arr.size)
        data: dict[str, np.ndarray] = {}
        for k, dt in _FIELD_DTYPES.items():
            if k in arrays:
                arr = np.asarray(arrays[k], dtype=dt).ravel()
                if arr.size != n:
                    raise ValueError(f"candidate column {k!r} has length {arr.size}, expected {n}")
                data[k] = arr
            else:
                data[k] = np.zeros(n, dtype=dt)
        if "chain" in arrays:
            ch = np.asarray(arrays["chain"], dtype=np.float32)
            if ch.ndim == 1 and n == 0:
                ch = ch.reshape(0, 0)
            elif ch.ndim != 2 or ch.shape[0] != n:
                raise ValueError(f"candidate 'chain' has shape {ch.shape}, expected ({n}, n_stages)")
            data["chain"] = ch
        else:
            data["chain"] = np.zeros((n, 0), dtype=np.float32)
        self._data = data

    @classmethod
    def empty(cls, n_stages: int = 0) -> Candidates:
        """Create an empty :class:`Candidates` table."""
        return cls(_empty_cand_dict(n_stages))

    @classmethod
    def concat(cls, parts: list[Candidates]) -> Candidates:
        """Concatenate multiple :class:`Candidates` tables in order."""
        if not parts:
            return cls.empty()
        max_k = max((p.chain.shape[1] for p in parts), default=0)
        merged: dict[str, np.ndarray] = {}
        for k in _FIELD_DTYPES:
            merged[k] = np.concatenate([p._data[k] for p in parts])
        chains = []
        for p in parts:
            ch = p.chain
            if ch.shape[1] < max_k:
                pad = np.full((len(p), max_k - ch.shape[1]), np.nan, dtype=np.float32)
                ch = np.hstack([ch, pad]) if len(p) else np.zeros((0, max_k), dtype=np.float32)
            chains.append(ch)
        merged["chain"] = np.concatenate(chains, axis=0) if chains else np.zeros((0, max_k), dtype=np.float32)
        return cls(merged)

    @property
    def columns(self) -> tuple[str, ...]:
        """Names of the scalar candidate columns."""
        return _SCALAR_FIELDS

    @property
    def f(self) -> np.ndarray:
        """Candidate frequencies in Hz (float64)."""
        return self._data["f"]

    @property
    def fd(self) -> np.ndarray:
        """Candidate first spin-downs in Hz/s (float64)."""
        return self._data["fd"]

    @property
    def fdd(self) -> np.ndarray:
        """Candidate second spin-downs in Hz/s^2 (float64)."""
        return self._data["fdd"]

    @property
    def stat(self) -> np.ndarray:
        """Final detection statistic values (float32)."""
        return self._data["stat"]

    @property
    def tile(self) -> np.ndarray:
        """Originating tile identifiers (int64)."""
        return self._data["tile"]

    @property
    def cluster(self) -> np.ndarray:
        """Cluster identifier per candidate (uint32)."""
        return self._data["cluster"]

    @property
    def flags(self) -> np.ndarray:
        """Candidate bitmask flags (uint32; bit 0 = cap-declared; bit 8 = kept from a template reported by several
        fd / fdd cells of a per-tile box, run.CELL_DUP)."""
        return self._data["flags"]

    @property
    def cluster_size(self) -> np.ndarray:
        """Number of templates in each candidate's cluster (int64)."""
        return self._data["cluster_size"]

    @property
    def shift_id(self) -> np.ndarray:
        """Random-shift identifier (uint32)."""
        return self._data["shift_id"]

    @property
    def chain(self) -> np.ndarray:
        """Per-stage detection statistics, shape ``(n_candidates, n_stages)``."""
        return self._data["chain"]

    def __len__(self) -> int:
        return int(self._data["f"].size)

    def __bool__(self) -> bool:
        return len(self) > 0

    def _row_dict(self, idx: int) -> dict[str, Any]:
        row: dict[str, Any] = {
            "f": float(self._data["f"][idx]),
            "fd": float(self._data["fd"][idx]),
            "fdd": float(self._data["fdd"][idx]),
            "stat": float(self._data["stat"][idx]),
            "tile": int(self._data["tile"][idx]),
            "cluster": int(self._data["cluster"][idx]),
            "flags": int(self._data["flags"][idx]),
            "cluster_size": int(self._data["cluster_size"][idx]),
            "shift_id": int(self._data["shift_id"][idx]),
        }
        if self._data["chain"].shape[1] > 0:
            row["chain"] = [float(x) for x in self._data["chain"][idx]]
        return row

    def __getitem__(self, key: int | slice | np.ndarray | list[int] | str) -> Any:
        if isinstance(key, str):
            if key not in self._data:
                raise KeyError(f"unknown candidate column {key!r}; expected one of {tuple(self._data)}")
            return self._data[key]
        if isinstance(key, (int, np.integer)):
            idx = int(key)
            n = len(self)
            if idx < 0:
                idx += n
            if not (0 <= idx < n):
                raise IndexError(f"candidate index {key} out of range for length {n}")
            return self._row_dict(idx)
        sliced = {k: v[key] for k, v in self._data.items()}
        return Candidates(sliced)

    def __iter__(self) -> Iterator[dict[str, Any]]:
        for i in range(len(self)):
            yield self._row_dict(i)

    def top(self, n: int = 10) -> Candidates:
        """Return the ``n`` loudest candidates sorted by descending ``stat``."""
        if n <= 0 or len(self) == 0:
            return Candidates.empty(self.chain.shape[1])
        order = np.argsort(-self.stat, kind="stable")[: int(n)]
        return self[order]

    def filter(
        self,
        *,
        f: tuple[float, float] | None = None,
        min_stat: float | None = None,
        max_stat: float | None = None,
    ) -> Candidates:
        """Return candidates matching frequency and/or statistic cuts."""
        mask = np.ones(len(self), dtype=bool)
        if f is not None:
            mask &= (self.f >= float(f[0])) & (self.f <= float(f[1]))
        if min_stat is not None:
            mask &= self.stat >= float(min_stat)
        if max_stat is not None:
            mask &= self.stat <= float(max_stat)
        return self[mask]

    def near(
        self,
        f: float,
        *,
        df: float,
        fd: float | None = None,
        dfd: float | None = None,
    ) -> Candidates:
        """Return candidates within ``|cand.f - f| <= df`` (and optional ``|cand.fd - fd| <= dfd``)."""
        if df < 0.0:
            raise ValueError(f"df must be non-negative, got {df!r}")
        mask = np.abs(self.f - float(f)) <= float(df)
        if fd is not None and dfd is not None:
            if dfd < 0.0:
                raise ValueError(f"dfd must be non-negative, got {dfd!r}")
            mask &= np.abs(self.fd - float(fd)) <= float(dfd)
        return self[mask]

    def to_structured_array(self) -> np.ndarray:
        """Convert scalar candidate fields to a 1D NumPy structured array."""
        dtype = [(k, _FIELD_DTYPES[k]) for k in _SCALAR_FIELDS]
        out = np.empty(len(self), dtype=dtype)
        for k in _SCALAR_FIELDS:
            out[k] = self._data[k]
        return out

    def to_dataframe(self) -> Any:
        """Convert candidates to a :class:`pandas.DataFrame` (requires ``pandas``)."""
        try:
            import pandas as pd
        except ImportError as exc:
            raise ImportError("pandas is required for to_dataframe(); install pandas or use to_structured_array()") from exc
        cols: dict[str, Any] = {k: self._data[k] for k in _SCALAR_FIELDS}
        for s in range(self.chain.shape[1]):
            cols[f"stage_{s}_stat"] = self.chain[:, s]
        return pd.DataFrame(cols)

    def to_dict(self) -> dict[str, np.ndarray]:
        """Return a copy of the underlying column arrays (``candidates.npz`` layout)."""
        return {k: v.copy() for k, v in self._data.items()}

    def save(self, path: str | os.PathLike[str]) -> Path:
        """Save candidates to ``.npz`` (full precision, including ``chain``) or ``.csv``."""
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        if p.suffix.lower() == ".csv":
            n_st = self.chain.shape[1]
            header = list(_SCALAR_FIELDS) + [f"stage_{s}_stat" for s in range(n_st)]
            with p.open("w", newline="") as fh:
                w = csv.writer(fh)
                w.writerow(header)
                for i in range(len(self)):
                    row = [self._data[k][i].item() for k in _SCALAR_FIELDS]
                    if n_st:
                        row.extend(float(x) for x in self.chain[i])
                    w.writerow(row)
        else:
            if p.suffix.lower() != ".npz":
                p = p.with_suffix(".npz")
            np.savez(p, **self._data)
        return p

    @classmethod
    def load(cls, path: str | os.PathLike[str]) -> Candidates:
        """Load candidates from a ``.npz`` or ``.csv`` file."""
        p = Path(path)
        if not p.is_file():
            raise FileNotFoundError(f"candidates file not found: {p}")
        if p.suffix.lower() == ".csv":
            with p.open("r", newline="") as fh:
                rows = list(csv.DictReader(fh))
            if not rows:
                return cls.empty()
            stage_cols = [c for c in rows[0].keys() if c.startswith("stage_") and c.endswith("_stat")]
            arrs: dict[str, np.ndarray] = {}
            for k, dt in _FIELD_DTYPES.items():
                if k in rows[0]:
                    arrs[k] = np.array([dt(float(r[k])) if np.issubdtype(dt, np.floating) else dt(int(float(r[k]))) for r in rows], dtype=dt)
            if stage_cols:
                arrs["chain"] = np.array([[float(r[c]) for c in stage_cols] for r in rows], dtype=np.float32)
            return cls(arrs)
        with np.load(p) as z:
            return cls({k: z[k] for k in z.files if k in CAND_FIELDS})

    def followup(self, data: Any = None, **kwargs: Any) -> Any:
        """Run candidate clustering, vetoes, and zoomed follow-up via :func:`vernier.followup`."""
        from ._followup import followup as _followup
        return _followup(self, data, **kwargs)

    def __repr__(self) -> str:
        if len(self) == 0:
            return "Candidates(n=0)"
        return f"Candidates(n={len(self)}, max_stat={float(np.max(self.stat)):.3f})"


class SearchResult:
    """Result of executing a :class:`Design` on a :class:`Data` dataset.

    Attributes
    ----------
    candidates : Candidates
        Merged surviving candidates across all tiles (and sub-bands).
    report : dict
        Validated ``vernier-run-report/1`` run report dictionary (or aggregated
        multi-band report).
    out_dir : Path or None
        Directory containing run outputs if persisted, else ``None``.
    """

    def __init__(
        self,
        candidates: Candidates,
        report: dict[str, Any],
        out_dir: Path | None = None,
        *,
        band_reports: list[dict[str, Any]] | None = None,
    ) -> None:
        self.candidates = candidates
        self.report = report
        self.out_dir = Path(out_dir) if out_dir is not None else None
        self.band_reports: list[dict[str, Any]] = list(band_reports or [])

    @classmethod
    def from_run_result(cls, raw: Any, *, persisted_dir: Path | None = None) -> SearchResult:
        """Wrap a low-level :class:`vernier.run.RunResult`."""
        return cls(Candidates(raw.candidates), raw.report, persisted_dir)

    @property
    def status(self) -> str:
        """Run status: ``"certified"`` or ``"measured only"``."""
        return str(self.report.get("status", "measured only"))

    @property
    def certified(self) -> bool:
        """``True`` iff the run passed all certificate conformance checks."""
        return self.status == "certified"

    @property
    def conformance(self) -> dict[str, Any]:
        """Conformance block from the run report."""
        return dict(self.report.get("conformance", {}))

    @property
    def cost(self) -> dict[str, Any]:
        """Measured cost block from the run report."""
        return dict(self.report.get("cost", {}))

    @property
    def wall_s(self) -> float:
        """Wall-clock runtime in seconds."""
        return float(self.report.get("cost", {}).get("wall_s", 0.0))

    @property
    def cpu_s(self) -> float:
        """Measured CPU core-seconds."""
        return float(self.report.get("cost", {}).get("cpu_s", 0.0))

    @property
    def n_tiles(self) -> int:
        """Total number of tiles executed."""
        return int(self.report.get("tiles", {}).get("done", 0))

    @property
    def n_resumed(self) -> int:
        """Number of tiles resumed from existing checkpoints."""
        return int(self.report.get("tiles", {}).get("resumed", 0))

    @property
    def plan_sha256(self) -> str | None:
        """SHA-256 hash of the executed plan."""
        return self.report.get("plan_sha256")

    @property
    def cert_sha256(self) -> str | None:
        """SHA-256 hash of the certificate, if any."""
        return self.report.get("cert_sha256")

    def summary(self) -> str:
        """Return a concise multi-line summary of the search run."""
        n = len(self.candidates)
        if n > 0:
            loud = self.candidates.top(1)[0]
            loud_str = f"stat={loud['stat']:.2f} at f={loud['f']:.6f} Hz, fd={loud['fd']:.3e} Hz/s"
        else:
            loud_str = "none"
        peak_mb = float(self.cost.get("peak_rss_bytes", 0)) / (1024.0 * 1024.0)
        lines = [
            f"SearchResult [{self.status}]",
            f"  candidates : {n} (loudest: {loud_str})",
            f"  tiles      : {self.n_tiles} done ({self.n_resumed} resumed)",
            f"  runtime    : wall {self.wall_s:.2f} s, cpu {self.cpu_s:.2f} s, peak RSS {peak_mb:.1f} MiB",
        ]
        if self.band_reports:
            lines.append(f"  bands      : {len(self.band_reports)} sub-bands")
        return "\n".join(lines)

    def save(self, path: str | os.PathLike[str]) -> Path:
        """Save the result (``run.report.json`` and ``candidates.npz``) to a directory."""
        out = Path(path)
        out.mkdir(parents=True, exist_ok=True)
        self.candidates.save(out / "candidates.npz")
        (out / "run.report.json").write_text(json.dumps(self.report, indent=2) + "\n")
        if self.band_reports:
            (out / "band_reports.json").write_text(json.dumps(self.band_reports, indent=2) + "\n")
        self.out_dir = out
        return out

    @classmethod
    def load(cls, path: str | os.PathLike[str]) -> SearchResult:
        """Load a previously saved :class:`SearchResult` from a run directory."""
        p = Path(path)
        rep_path = p / "run.report.json"
        cand_path = p / "candidates.npz"
        if not rep_path.is_file():
            raise FileNotFoundError(f"run report not found: {rep_path}")
        if not cand_path.is_file():
            raise FileNotFoundError(f"candidates file not found: {cand_path}")
        from . import report as _report
        rep = json.loads(rep_path.read_text())
        if rep.get("schema") == "vernier-run-report/1":
            _report.validate(rep)
        cands = Candidates.load(cand_path)
        bands_path = p / "band_reports.json"
        band_reports = json.loads(bands_path.read_text()) if bands_path.is_file() else None
        return cls(cands, rep, p, band_reports=band_reports)

    def followup(self, data: Any = None, **kwargs: Any) -> Any:
        """Run candidate clustering, vetoes, and zoomed follow-up via :func:`vernier.followup`."""
        from ._followup import followup as _followup
        return _followup(self, data, **kwargs)

    def __repr__(self) -> str:
        return (
            f"SearchResult(status={self.status!r}, n_candidates={len(self.candidates)}, "
            f"wall_s={self.wall_s:.2f})"
        )
