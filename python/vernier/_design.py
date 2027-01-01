# SPDX-License-Identifier: GPL-3.0-or-later
"""High-level planning, certification, and search execution wrappers."""
from __future__ import annotations

import copy
import json
import math
import os
from pathlib import Path
import re
import shutil
import tempfile
import time
from typing import Any, Mapping, Sequence

from ._data import Data
from ._results import Candidates, SearchResult
from ._target import Target

# Reference GPU-to-single-core throughput factor used ONLY when device="gpu" is requested
# without a host-calibrated CUDA price table. Calibrated tables use measured CUDA prices directly.
DEFAULT_GPU_CORE_EQUIV = 25.0

_BUDGET_RE = re.compile(
    r"^\s*([0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)\s*([a-zA-Z0-9_\-\s]*?)\s*$"
)

_UNIT_TABLE: dict[str, tuple[float, str, str | None]] = {
    # CPU / generic wall-clock units -> (multiplier to seconds, objective, implied_device)
    "s": (1.0, "core_s", None),
    "sec": (1.0, "core_s", None),
    "secs": (1.0, "core_s", None),
    "second": (1.0, "core_s", None),
    "seconds": (1.0, "core_s", None),
    "m": (60.0, "core_s", None),
    "min": (60.0, "core_s", None),
    "mins": (60.0, "core_s", None),
    "minute": (60.0, "core_s", None),
    "minutes": (60.0, "core_s", None),
    "h": (3600.0, "core_s", None),
    "hr": (3600.0, "core_s", None),
    "hrs": (3600.0, "core_s", None),
    "hour": (3600.0, "core_s", None),
    "hours": (3600.0, "core_s", None),
    "d": (86400.0, "core_s", None),
    "day": (86400.0, "core_s", None),
    "days": (86400.0, "core_s", None),
    "core-s": (1.0, "core_s", "cpu"),
    "core-sec": (1.0, "core_s", "cpu"),
    "core-seconds": (1.0, "core_s", "cpu"),
    "core-min": (60.0, "core_s", "cpu"),
    "core-minutes": (60.0, "core_s", "cpu"),
    "core-h": (3600.0, "core_s", "cpu"),
    "core-hr": (3600.0, "core_s", "cpu"),
    "core-hour": (3600.0, "core_s", "cpu"),
    "core-hours": (3600.0, "core_s", "cpu"),
    "core-d": (86400.0, "core_s", "cpu"),
    "core-day": (86400.0, "core_s", "cpu"),
    "core-days": (86400.0, "core_s", "cpu"),
    "cpu-s": (1.0, "core_s", "cpu"),
    "cpu-min": (60.0, "core_s", "cpu"),
    "cpu-h": (3600.0, "core_s", "cpu"),
    "cpu-hour": (3600.0, "core_s", "cpu"),
    "cpu-hours": (3600.0, "core_s", "cpu"),
    # GPU units
    "gpu-s": (1.0, "core_s", "gpu"),
    "gpu-sec": (1.0, "core_s", "gpu"),
    "gpu-seconds": (1.0, "core_s", "gpu"),
    "gpu-min": (60.0, "core_s", "gpu"),
    "gpu-minutes": (60.0, "core_s", "gpu"),
    "gpu-h": (3600.0, "core_s", "gpu"),
    "gpu-hr": (3600.0, "core_s", "gpu"),
    "gpu-hour": (3600.0, "core_s", "gpu"),
    "gpu-hours": (3600.0, "core_s", "gpu"),
    "gpu-d": (86400.0, "core_s", "gpu"),
    "gpu-days": (86400.0, "core_s", "gpu"),
    # RAM-model operation units
    "ops": (1.0, "b_incl", None),
    "b": (1.0, "b_incl", None),
    "b_incl": (1.0, "b_incl", None),
    "b-incl": (1.0, "b_incl", None),
    "b_excl": (1.0, "b_excl", None),
    "b-excl": (1.0, "b_excl", None),
}


def _parse_budget(budget: float | int | str, device: str) -> tuple[float, str, str]:
    """Parse a budget specification into ``(numeric_value, objective, resolved_device)``."""
    dev = _normalize_device(device)
    if isinstance(budget, bool):
        raise TypeError("budget must be a positive number or budget string, not bool")
    if isinstance(budget, (int, float)):
        val = float(budget)
        if not (math.isfinite(val) and val > 0.0):
            raise ValueError(f"budget must be positive and finite, got {budget!r}")
        return val, "core_s", dev
    if not isinstance(budget, str):
        raise TypeError(f"budget must be a positive number or string (e.g. '10 core-hours'), got {type(budget).__name__}")

    m = _BUDGET_RE.match(budget)
    if not m:
        raise ValueError(
            f"cannot parse budget {budget!r}; expected e.g. '10 core-hours', '30 min', '2 gpu-hours', or '1e13 ops'"
        )
    val = float(m.group(1))
    if not (math.isfinite(val) and val > 0.0):
        raise ValueError(f"budget must be positive and finite, got {budget!r}")
    unit_raw = re.sub(r"[\s_]+", "-", m.group(2).strip().lower())
    if not unit_raw:
        return val, "core_s", dev
    if unit_raw not in _UNIT_TABLE:
        raise ValueError(
            f"unknown budget unit {m.group(2).strip()!r}; supported units include "
            "'core-hours', 'core-s', 'min', 'gpu-hours', 'gpu-s', 'ops', 'b_incl', 'b_excl'"
        )
    mult, obj, implied_dev = _UNIT_TABLE[unit_raw]
    if implied_dev is not None and device == "auto":
        dev = implied_dev
    elif implied_dev == "gpu" and dev == "cpu":
        raise ValueError(f"budget {budget!r} specifies GPU time, which conflicts with device='cpu'")
    elif implied_dev == "cpu" and dev == "gpu":
        raise ValueError(f"budget {budget!r} specifies CPU core time, which conflicts with device='gpu'")
    return val * mult, obj, dev


def _normalize_device(device: str | None) -> str:
    if device is None:
        return "auto"
    d = str(device).strip().lower()
    if d == "cuda":
        return "gpu"
    if d not in ("cpu", "gpu", "auto"):
        raise ValueError(f"device must be 'cpu', 'gpu', or 'auto', got {device!r}")
    return d


def _gpu_available() -> bool:
    try:
        from . import lowlevel as _lowlevel
        ll = _lowlevel.load()
        return bool(hasattr(ll.lib, "vn_gpu_available") and ll.lib.vn_gpu_available() == 1)
    except Exception:
        return False


class Certificate:
    """Validated pre-run sensitivity and false-alarm certificate (``vernier-cert/1``).

    Wraps a ``vernier-cert/1`` JSON document produced by Vernier's interval-arithmetic
    (arb) certifier and exposes its bounds, model assumptions, and verification helpers.

    Attributes
    ----------
    raw : dict
        Underlying validated ``vernier-cert/1`` document.
    """

    def __init__(self, cert_doc: Mapping[str, Any], *, validate: bool = True) -> None:
        from . import cert as _cert
        doc = copy.deepcopy(dict(cert_doc))
        if validate:
            _cert.validate(doc)
        self.raw: dict[str, Any] = doc

    @property
    def depth(self) -> float:
        """Certified sensitivity depth ``D_P = sqrt(S_n) / h0`` at ``p_det``."""
        return float(self.raw["power"]["D_P"])

    @property
    def alpha(self) -> float:
        """Target false-alarm probability bound ``alpha``."""
        return float(self.raw["alpha"])

    @property
    def p_det(self) -> float:
        """Target detection probability ``p_det`` (e.g., ``0.9``)."""
        return float(self.raw["p_det"])

    @property
    def false_alarm_bound(self) -> float:
        """Certified upper bound on the box false-alarm probability (``<= alpha``; arb, under ``assumptions``)."""
        return float(self.raw["size"]["total"]["hi"])

    @property
    def p_det_lower(self) -> float:
        """Certified lower bound on detection probability at ``depth`` (``>= p_det``; arb, under ``assumptions``)."""
        return float(self.raw["power"]["P_det_lower"])

    @property
    def assumptions(self) -> dict[str, Any]:
        """Model assumptions under which the certificate holds."""
        return copy.deepcopy(self.raw["model"])

    @property
    def cost_b_incl(self) -> float:
        """Certified expected inclusive cost in abstract operations ``b``."""
        return float(self.raw["cost"]["E0_b_incl"])

    @property
    def cost_b_excl(self) -> float:
        """Certified expected exclusive cost in abstract operations ``b``."""
        return float(self.raw["cost"]["E0_b_excl"])

    @property
    def price_set(self) -> str:
        """Name of the price table used for the certificate's cost bound."""
        return str(self.raw["cost"]["price_set"])

    @property
    def plan_sha256(self) -> str:
        """SHA-256 hash of the certified plan."""
        return str(self.raw["plan_sha256"])

    @property
    def data_layout_sha256(self) -> str:
        """SHA-256 hash of the data layout the certificate applies to."""
        return str(self.raw["data_layout_sha256"])

    @property
    def numerics(self) -> dict[str, Any]:
        """Arithmetic engine and precision metadata (e.g., ``arb``, 192 bits)."""
        return dict(self.raw["numerics"])

    @property
    def stages(self) -> list[dict[str, Any]]:
        """Per-stage certified bounds (bank size, children, tail, threshold)."""
        q = self.raw["q14"]
        n = len(q["bank"])
        out: list[dict[str, Any]] = []
        for k in range(n):
            out.append(
                {
                    "k": k,
                    "bank_bound": float(q["bank"][k]),
                    "child_bound": float(q["child"][k - 1]) if k > 0 else None,
                    "tail_bound": float(q["tails"][k]),
                    "threshold": float(q["thresholds"][k]),
                    "lineage": str(q["lineage"][k]),
                }
            )
        return out

    def verify(self, design_or_plan: Design | Mapping[str, Any]) -> list[str]:
        """Check consistency between this certificate and a :class:`Design` or plan dict.

        Returns
        -------
        list of str
            List of mismatch messages (empty if consistent).
        """
        from . import cert as _cert
        pdoc = design_or_plan.raw_plan if isinstance(design_or_plan, Design) else dict(design_or_plan)
        return list(_cert.check_against_plan(self.raw, pdoc))

    def to_dict(self) -> dict[str, Any]:
        """Return a deep copy of the underlying ``vernier-cert/1`` JSON dictionary."""
        return copy.deepcopy(self.raw)

    def save(self, path: str | os.PathLike[str]) -> Path:
        """Write the certificate to a JSON file."""
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(self.raw, indent=2) + "\n")
        return p

    @classmethod
    def load(cls, path: str | os.PathLike[str]) -> Certificate:
        """Load and validate a certificate from a JSON file."""
        p = Path(path)
        if not p.is_file():
            raise FileNotFoundError(f"certificate file not found: {p}")
        return cls(json.loads(p.read_text()), validate=True)

    def summary(self) -> str:
        """Return a concise human-readable summary of the certificate."""
        m = self.assumptions
        d_label = f"D{round(self.p_det * 100)}"
        lines = [
            f"Certificate ({len(self.stages)} stage{'s' if len(self.stages) != 1 else ''})",
            f"  certified depth : {d_label} >= {self.depth:.2f} (P_det >= {self.p_det_lower:.4f}, target {self.p_det:g})",
            f"  false alarm     : P_FA <= {self.false_alarm_bound:.4g} (alpha = {self.alpha:g})",
            f"  assumptions     : noise={m.get('noise')}, timing={m.get('timing')}, "
            f"guarantee={m.get('guarantee', 'per_source')}",
            f"  numerics        : {self.numerics.get('engine')} ({self.numerics.get('prec_bits')} bits)",
            f"  plan sha256     : {self.plan_sha256[:16]}...",
        ]
        if "fp16_storage" in m:
            lines.append("  storage         : centred fp16 (worst-case quantization bound included)")
        return "\n".join(lines)

    def __repr__(self) -> str:
        return (
            f"Certificate(depth={self.depth:.2f}, p_det={self.p_det:g}, "
            f"false_alarm_bound={self.false_alarm_bound:.4g})"
        )


class Design:
    """A planned (and optionally certified) multi-stage Vernier search design.

    Returned by :func:`plan_search`, :meth:`from_plan`, :meth:`load`, or
    :meth:`AtlasEntry.to_design`. Call :meth:`run` to execute the search on a
    :class:`Data` dataset.
    """

    def __init__(
        self,
        plan_doc: Mapping[str, Any],
        certificate: Certificate | Mapping[str, Any] | None = None,
        report: Mapping[str, Any] | None = None,
        *,
        device: str = "cpu",
        validate: bool = True,
    ) -> None:
        from . import plan as _plan
        pdoc = copy.deepcopy(dict(plan_doc))
        if validate:
            _plan.validate(pdoc)
        self.raw_plan: dict[str, Any] = pdoc
        if certificate is None:
            self.certificate: Certificate | None = None
        elif isinstance(certificate, Certificate):
            self.certificate = certificate
        else:
            self.certificate = Certificate(certificate, validate=validate)
        self.report: dict[str, Any] = copy.deepcopy(dict(report or {}))
        self.device: str = _normalize_device(device)
        if self.device == "auto":
            self.device = "cpu"
        self._plan_sha256: str = _plan.sha256(self.raw_plan)

    @classmethod
    def from_plan(
        cls,
        plan: str | os.PathLike[str] | Mapping[str, Any],
        certificate: str | os.PathLike[str] | Certificate | Mapping[str, Any] | None = None,
        *,
        device: str = "cpu",
    ) -> Design:
        """Build a :class:`Design` from a ``vernier-plan/1`` file or dict (and optional certificate)."""
        from . import plan as _plan
        pdoc = dict(plan) if isinstance(plan, Mapping) else _plan.load(str(plan))
        cert_obj: Certificate | None = None
        if isinstance(certificate, Certificate):
            cert_obj = certificate
        elif isinstance(certificate, Mapping):
            cert_obj = Certificate(certificate)
        elif certificate is not None:
            cert_obj = Certificate.load(certificate)
        return cls(pdoc, cert_obj, device=device)

    @property
    def certified(self) -> bool:
        """``True`` if this design carries a validated certificate matching its plan."""
        return self.certificate is not None and not self.certificate.verify(self)

    @property
    def predicted_d90(self) -> float | None:
        """Predicted injection-measured depth ``D90_pred`` if planned with ``rank="measured"`` (else ``None``)."""
        md = self.report.get("measured_depth") or (self.raw_plan.get("meta") or {}).get("measured_depth")
        return float(md["D90_pred"]) if md else None

    @property
    def depth(self) -> float | None:
        """Certified sensitivity depth ``D_P`` (or ``None`` if uncertified)."""
        return self.certificate.depth if self.certificate is not None else None

    @property
    def alpha(self) -> float:
        """Final-stage false-alarm target ``alpha``."""
        if self.certificate is not None:
            return self.certificate.alpha
        return float(self.raw_plan["stages"][-1]["select"].get("alpha", 0.01))

    @property
    def p_det(self) -> float:
        """Certified target detection probability (defaults to ``0.9`` if uncertified)."""
        return self.certificate.p_det if self.certificate is not None else 0.9

    @property
    def shape(self) -> str:
        """Planner ladder shape name (e.g., ``"sc_bcc"``, ``"mtf"``, ``"fdmt_subcoh_zoom"``)."""
        if "shape" in self.report:
            return str(self.report["shape"])
        meta = self.raw_plan.get("meta") or {}
        if "shape" in meta:
            return str(meta["shape"])
        return str(self.raw_plan["stages"][0]["combine"]["kind"])

    @property
    def plan_sha256(self) -> str:
        """SHA-256 hash of the canonical plan bytes."""
        return self._plan_sha256

    @property
    def raw_cert(self) -> dict[str, Any] | None:
        """Underlying ``vernier-cert/1`` dictionary, or ``None`` if uncertified."""
        return self.certificate.raw if self.certificate is not None else None

    @property
    def band(self) -> tuple[float, float]:
        """Frequency band ``(f_lo, f_hi)`` in Hz."""
        f = self.raw_plan["box"]["f"]
        return (float(f[0]), float(f[1]))

    @property
    def target(self) -> Target:
        """Reconstructed :class:`Target` from the plan's search box."""
        w = self.raw_plan["stages"][0].get("wander", {}).get("delta", [0, 0])
        wander = int(w[0]) if int(w[0]) == int(w[1]) else (int(w[0]), int(w[1]))
        name = (self.raw_plan.get("meta") or {}).get("name")
        return Target.from_box(self.raw_plan["box"], wander=wander, name=name)

    @property
    def n_stages(self) -> int:
        """Number of hierarchical stages."""
        return len(self.raw_plan["stages"])

    @property
    def stages(self) -> list[dict[str, Any]]:
        """Readable summary dictionary for each stage in the search ladder."""
        out: list[dict[str, Any]] = []
        for st in self.raw_plan["stages"]:
            bank = st["bank"]
            out.append(
                {
                    "k": int(st["k"]),
                    "T_s": float(st["T"]),
                    "L_s": float(st["L"]),
                    "N": int(st["N"]),
                    "combine": str(st["combine"]["kind"]),
                    "variant": str(st["combine"].get("variant", "auto")),
                    "lattice": str(bank.get("lattice", bank["kind"])),
                    "threshold": float(st["select"]["x"]),
                    "spectra": str(st["spectra"]),
                }
            )
        return out

    @property
    def n_tiles(self) -> int:
        """Number of execution tiles in the plan."""
        from . import planner_shapes as _shapes
        tc = _shapes._tile_band_components(self.raw_plan)
        return int(tc["n_tiles"])

    @property
    def ram_bytes(self) -> int:
        """Estimated peak working-set RAM per tile in bytes."""
        if "ram_bytes" in self.report:
            return int(self.report["ram_bytes"])
        from . import planner_shapes as _shapes
        return int(_shapes.estimate_ram_bytes(self.raw_plan))

    @property
    def cost(self) -> dict[str, Any]:
        """Predicted computational cost summary (core-s, 8-thread wall-s, ops, RAM)."""
        out: dict[str, Any] = {
            "core_s": float(self.report.get("cost_core_s", 0.0)),
            "wall_8t_s": float(self.report.get("cost_wall_8t_s", 0.0)),
            "b_incl": float(
                self.report.get(
                    "cost_incl_b",
                    self.certificate.cost_b_incl if self.certificate is not None else 0.0,
                )
            ),
            "b_excl": float(
                self.report.get(
                    "cost_excl_b",
                    self.certificate.cost_b_excl if self.certificate is not None else 0.0,
                )
            ),
            "ram_bytes": self.ram_bytes,
            "device": self.device,
        }
        if "budget" in self.report:
            out["budget"] = float(self.report["budget"])
        if "gpu_core_equiv" in self.report:
            out["gpu_s_est"] = out["core_s"] / float(self.report["gpu_core_equiv"])
        return out

    @property
    def cost_core_s(self) -> float:
        """Predicted single-core wall-clock cost in seconds."""
        return float(self.cost["core_s"])

    def certify(
        self,
        data: Data | None = None,
        *,
        alpha: float | None = None,
        p_det: float | None = None,
        prices: str | Mapping[str, Any] = "paper-M2",
    ) -> Design:
        """Certify this design with Vernier's arb certifier and return a new certified :class:`Design`."""
        from . import cert as _cert
        from . import prices as _prices
        pdoc = copy.deepcopy(self.raw_plan)
        layout_arg: Any = None
        if data is not None:
            pdoc["data"]["layout_sha256"] = data.layout_sha256
            layout_arg = data.layout_sha256
        elif pdoc["data"].get("layout_sha256"):
            layout_arg = pdoc["data"]["layout_sha256"]
        a_val = float(self.alpha if alpha is None else alpha)
        p_val = float(self.p_det if p_det is None else p_det)
        table = _prices.resolve_table(prices)
        cdoc = _cert.certify(
            pdoc,
            data_layout=layout_arg,
            alpha=a_val,
            p_det=p_val,
            price_set=table["name"],
            price_table=table,
        )
        return Design(pdoc, Certificate(cdoc), self.report, device=self.device)

    def _resolve_backend(self, device: str | None) -> int:
        dev = _normalize_device(device if device is not None else self.device)
        if dev == "gpu":
            if not _gpu_available():
                raise RuntimeError(
                    "device='gpu' requested, but libvernier has no CUDA GPU available "
                    "(rebuild with `make GPU=1` on a CUDA-capable host, or pass device='cpu')"
                )
            return 3
        if dev == "auto":
            return 3 if _gpu_available() else 0
        return 0

    def run(
        self,
        data: Data,
        *,
        threads: int = 1,
        processes: int = 1,
        device: str | None = None,
        checkpoint: str | os.PathLike[str] | None = None,
        resume: bool = True,
        tiles: Sequence[int] | None = None,
        certified: bool | None = None,
        arena_gb: float | None = None,
        inject: Sequence[Any] | None = None,
        prep_cache: str | os.PathLike[str] | None = None,
        band_width: float | None = None,
    ) -> SearchResult:
        """Execute this search design on ``data``.

        Parameters
        ----------
        data : Data
            Input SFT dataset covering the design's frequency band and detectors.
        threads : int, default 1
            OpenMP threads per worker process.
        processes : int, default 1
            Worker processes over tiles (``1`` runs in-process with C/OpenMP tile parallelism).
        device : {"cpu", "gpu", "auto"}, optional
            Execution backend. Defaults to ``self.device``.
        checkpoint : path-like, optional
            Directory for tile (and optional per-band) checkpoints and saved outputs.
            Re-running with the same ``checkpoint`` resumes finished tiles automatically.
            When ``None``, runs in a temporary directory that is cleaned up afterwards.
        resume : bool, default True
            When ``False`` and ``checkpoint`` already exists, clears previous checkpoints
            before starting.
        tiles : sequence of int, optional
            Optional subset of tile indices to execute.
        certified : bool, optional
            Require certified execution (``True``) or allow measured-only execution
            (``False``). Defaults to ``True`` when ``self.certificate`` is present
            and no ``inject`` or ``band_width`` slicing is active.
        arena_gb : float, optional
            Optional per-tile memory arena limit in GiB.
        inject : sequence of Injection or dict, optional
            Optional synthetic SSB CW signals injected on the fly during execution.
        prep_cache : path-like, optional
            Directory for reusing prepared barycentred band-series across runs or
            injection campaigns on the same data.
        band_width : float, optional
            If set, partitions the design's frequency band into sub-bands of width
            ``band_width`` Hz and checkpoints/resumes each completed sub-band under
            ``checkpoint/bands/``.

        Returns
        -------
        SearchResult
            Merged candidates, conformance report, and runtime statistics.
        """
        if not isinstance(data, Data):
            raise TypeError(f"data must be a vernier.Data instance, got {type(data).__name__}")
        if threads < 1 or processes < 1:
            raise ValueError(f"threads ({threads}) and processes ({processes}) must be >= 1")
        if arena_gb is not None and not (math.isfinite(arena_gb) and arena_gb > 0.0):
            raise ValueError(f"arena_gb must be positive and finite, got {arena_gb!r}")

        backend = self._resolve_backend(device)
        arena_bytes = int(arena_gb * (1 << 30)) if arena_gb is not None else 0
        norm_inj = [x.to_dict() if hasattr(x, "to_dict") else dict(x) for x in inject] if inject else None
        ll_data = data._to_lowlevel_desc(self.target.sky)

        if band_width is not None:
            return self._run_banded(
                ll_data=ll_data,
                band_width=float(band_width),
                threads=int(threads),
                processes=int(processes),
                backend=backend,
                checkpoint=checkpoint,
                resume=resume,
                arena_bytes=arena_bytes,
                inject=norm_inj,
                prep_cache=prep_cache,
            )

        want_cert = (self.certificate is not None and norm_inj is None) if certified is None else bool(certified)
        if want_cert and self.certificate is None:
            raise ValueError("certified=True requested, but this Design has no certificate (call design.certify() first)")
        cert_doc = self.certificate.raw if want_cert and self.certificate is not None else None
        if want_cert and cert_doc is not None and cert_doc.get("data_layout_sha256") != data.layout_sha256:
            raise ValueError(
                "data layout hash does not match the design's certificate "
                "(re-plan or re-certify for this dataset, or pass certified=False for a measured-only run)"
            )

        if checkpoint is not None:
            from . import run as _run
            out_dir = Path(checkpoint)
            if not resume and (out_dir / "tiles").exists():
                shutil.rmtree(out_dir / "tiles")
            raw = _run.run(
                self.raw_plan,
                data=ll_data,
                certificate=cert_doc,
                nthreads=int(threads),
                processes=int(processes),
                out_dir=str(out_dir),
                uncertified=not want_cert,
                tiles=list(tiles) if tiles is not None else None,
                arena_bytes=arena_bytes,
                prep_cache_dir=str(prep_cache) if prep_cache is not None else None,
                inject=norm_inj,
                backend=backend,
            )
            return SearchResult.from_run_result(raw, persisted_dir=out_dir)

        from . import run as _run
        raw = _run.run(
            self.raw_plan,
            data=ll_data,
            certificate=cert_doc,
            nthreads=int(threads),
            processes=int(processes),
            out_dir=None,
            uncertified=not want_cert,
            tiles=list(tiles) if tiles is not None else None,
            arena_bytes=arena_bytes,
            prep_cache_dir=str(prep_cache) if prep_cache is not None else None,
            inject=norm_inj,
            backend=backend,
            persist=False,
        )
        return SearchResult.from_run_result(raw, persisted_dir=None)

    def _run_banded(
        self,
        *,
        ll_data: dict[str, Any],
        band_width: float,
        threads: int,
        processes: int,
        backend: int,
        checkpoint: str | os.PathLike[str] | None,
        resume: bool,
        arena_bytes: int,
        inject: list[dict[str, Any]] | None,
        prep_cache: str | os.PathLike[str] | None,
    ) -> SearchResult:
        from . import run as _run
        if not (math.isfinite(band_width) and band_width > 0.0):
            raise ValueError(f"band_width must be positive and finite, got {band_width!r}")
        f_lo, f_hi = self.band
        edges: list[tuple[float, float]] = []
        cur = f_lo
        while cur < f_hi - 1e-12:
            nxt = min(f_hi, cur + band_width)
            edges.append((cur, nxt))
            cur = nxt

        t0 = time.monotonic()
        tmp_ctx = tempfile.TemporaryDirectory(prefix="vernier_bands_") if checkpoint is None else None
        root_dir = Path(tmp_ctx.name) if tmp_ctx is not None else Path(checkpoint)
        try:
            bands_dir = root_dir / "bands"
            if checkpoint is not None and not resume and bands_dir.exists():
                shutil.rmtree(bands_dir)
            bands_dir.mkdir(parents=True, exist_ok=True)

            cand_parts: list[Candidates] = []
            band_reports: list[dict[str, Any]] = []
            tot_tiles = 0
            tot_done = 0
            tot_resumed = 0
            tot_cpu = 0.0
            peak_rss = 0
            last_rep: dict[str, Any] | None = None

            for idx, (b_lo, b_hi) in enumerate(edges):
                bdir = bands_dir / f"band_{idx:04d}"
                rep_file = bdir / "run.report.json"
                cand_file = bdir / "candidates.npz"
                if resume and rep_file.is_file() and cand_file.is_file():
                    rep = json.loads(rep_file.read_text())
                    cands = Candidates.load(cand_file)
                    n_t = int(rep.get("tiles", {}).get("done", 0))
                    tot_tiles += int(rep.get("tiles", {}).get("n", n_t))
                    tot_done += n_t
                    tot_resumed += n_t
                    tot_cpu += float(rep.get("cost", {}).get("cpu_s", 0.0))
                    peak_rss = max(peak_rss, int(rep.get("cost", {}).get("peak_rss_bytes", 0)))
                    cand_parts.append(cands)
                    band_reports.append({"band": idx, "f": [b_lo, b_hi], "resumed_band": True, "report": rep})
                    last_rep = rep
                    continue

                sub_plan = copy.deepcopy(self.raw_plan)
                sub_plan["box"]["f"] = [float(b_lo), float(b_hi)]
                sub_plan["prep"]["tile"]["df_hz"] = min(float(sub_plan["prep"]["tile"]["df_hz"]), float(b_hi - b_lo))
                sub_inj = (
                    [j for j in inject if b_lo - 1e-6 <= float(j["f"]) <= b_hi + 1e-6]
                    if inject is not None
                    else None
                )
                raw = _run.run(
                    sub_plan,
                    data=ll_data,
                    certificate=None,
                    nthreads=threads,
                    processes=processes,
                    out_dir=str(bdir),
                    uncertified=True,
                    arena_bytes=arena_bytes,
                    prep_cache_dir=str(prep_cache) if prep_cache is not None else None,
                    inject=sub_inj or None,
                    backend=backend,
                )
                rep = raw.report
                tot_tiles += int(rep.get("tiles", {}).get("n", 0))
                tot_done += int(rep.get("tiles", {}).get("done", 0))
                tot_resumed += int(rep.get("tiles", {}).get("resumed", 0))
                tot_cpu += float(rep.get("cost", {}).get("cpu_s", 0.0))
                peak_rss = max(peak_rss, int(rep.get("cost", {}).get("peak_rss_bytes", 0)))
                cand_parts.append(Candidates(raw.candidates))
                band_reports.append({"band": idx, "f": [b_lo, b_hi], "resumed_band": False, "report": rep})
                last_rep = rep

            merged = Candidates.concat(cand_parts)
            wall_s = time.monotonic() - t0
            agg_rep = copy.deepcopy(last_rep) if last_rep is not None else {}
            agg_rep["status"] = "measured only"
            agg_rep["plan_sha256"] = self.plan_sha256
            agg_rep["cert_sha256"] = None
            agg_rep["tiles"] = {"n": tot_tiles, "done": tot_done, "resumed": tot_resumed}
            agg_rep.setdefault("cost", {})
            agg_rep["cost"]["wall_s"] = float(wall_s)
            agg_rep["cost"]["cpu_s"] = float(tot_cpu)
            agg_rep["cost"]["core_s"] = float(tot_cpu)
            agg_rep["cost"]["peak_rss_bytes"] = int(peak_rss)
            agg_rep.setdefault("candidates", {})
            agg_rep["candidates"]["n"] = len(merged)

            persisted = None if tmp_ctx is not None else root_dir
            res = SearchResult(merged, agg_rep, persisted, band_reports=band_reports)
            if persisted is not None:
                res.save(persisted)
            return res
        finally:
            if tmp_ctx is not None:
                tmp_ctx.cleanup()

    def save(self, path: str | os.PathLike[str]) -> Path:
        """Save the design (plan, certificate, and metadata) to a directory or ``.json`` bundle."""
        p = Path(path)
        if p.suffix.lower() == ".json":
            p.parent.mkdir(parents=True, exist_ok=True)
            bundle = {
                "schema": "vernier-design/1",
                "device": self.device,
                "plan": self.raw_plan,
                "certificate": self.certificate.raw if self.certificate is not None else None,
                "report": self.report,
            }
            p.write_text(json.dumps(bundle, indent=2) + "\n")
            return p
        from . import plan as _plan
        p.mkdir(parents=True, exist_ok=True)
        _plan.dump(self.raw_plan, p / "plan.json")
        if self.certificate is not None:
            self.certificate.save(p / "cert.json")
        meta = {"schema": "vernier-design/1", "device": self.device, "report": self.report}
        (p / "design.json").write_text(json.dumps(meta, indent=2) + "\n")
        return p

    @classmethod
    def load(cls, path: str | os.PathLike[str]) -> Design:
        """Load a :class:`Design` previously written by :meth:`save` (or a plain ``plan.json``)."""
        p = Path(path)
        if p.is_file():
            doc = json.loads(p.read_text())
            if doc.get("schema") == "vernier-design/1":
                cert_obj = Certificate(doc["certificate"]) if doc.get("certificate") else None
                return cls(doc["plan"], cert_obj, doc.get("report"), device=doc.get("device", "cpu"))
            if doc.get("schema") == "vernier-plan/1":
                return cls(doc)
            raise ValueError(f"unrecognized design file schema in {p}: {doc.get('schema')!r}")
        if p.is_dir():
            from . import plan as _plan
            plan_path = p / "plan.json"
            if not plan_path.is_file():
                raise FileNotFoundError(f"plan.json not found in {p}")
            pdoc = _plan.load(str(plan_path))
            cert_path = p / "cert.json"
            cert_obj = Certificate.load(cert_path) if cert_path.is_file() else None
            meta_path = p / "design.json"
            meta = json.loads(meta_path.read_text()) if meta_path.is_file() else {}
            return cls(pdoc, cert_obj, meta.get("report"), device=meta.get("device", "cpu"))
        raise FileNotFoundError(f"design path not found: {p}")

    def summary(self) -> str:
        """Return a concise human-readable summary of the search design."""
        depth_str = f"D{round(self.p_det * 100)} >= {self.depth:.2f} (certified)" if self.certified else "uncertified"
        cs = self.cost_core_s
        if cs >= 3600.0:
            cost_str = f"{cs / 3600.0:.2f} core-hours"
        elif cs >= 10.0:
            cost_str = f"{cs:.1f} core-s"
        elif cs > 0.0:
            cost_str = f"{cs:.3g} core-s"
        else:
            cost_str = f"{self.cost['b_incl']:.3e} ops"
        ram_mb = self.ram_bytes / (1024.0 * 1024.0)
        stage_desc = " -> ".join(
            f"{s['combine']}(N={s['N']}, T={s['T_s'] / 3600.0:.2f}h)" for s in self.stages
        )
        lines = [
            f"Design({self.shape}, device={self.device}): {depth_str}",
            f"  band   : [{self.band[0]:g}, {self.band[1]:g}] Hz, {self.n_tiles} tile(s)",
            f"  stages : {stage_desc}",
            f"  cost   : {cost_str}, est. RAM {ram_mb:.1f} MiB",
        ]
        if self.certificate is not None:
            lines.append(f"  P_FA   : <= {self.certificate.false_alarm_bound:.4g} (alpha = {self.alpha:g})")
        return "\n".join(lines)

    def __repr__(self) -> str:
        d = f"{self.depth:.2f}" if self.depth is not None else "None"
        return f"Design(shape={self.shape!r}, depth={d}, stages={self.n_stages}, device={self.device!r})"


def plan_search(
    target: Target,
    data: Data,
    budget: float | int | str,
    *,
    device: str = "cpu",
    alpha: float = 0.01,
    p_det: float = 0.9,
    max_ram_gb: float | None = None,
    shapes: str | Sequence[str] = "auto",
    prices: str | Mapping[str, Any] | None = None,
    time_limit_s: float = 120.0,
    workers: int = 1,
    seed: int = 4711,
    allow_approximate: bool | None = None,
    rank: str = "certified",
    rebalance: bool | str | None = None,
    median_bias: str | None = None,
    mask_fill: str = "zero",
) -> Design:
    """Plan and certify an optimal multi-stage Vernier search for a compute budget.

    Selects the highest certified sensitivity depth achievable within ``budget``
    and memory constraints across Vernier's search ladder families, returning a
    certified :class:`Design` ready for :meth:`Design.run`.

    Parameters
    ----------
    target : Target
        Directed continuous-wave search target (sky position, frequency band,
        spin-down range or age, optional spin-wandering tolerance).
    data : Data
        Dataset defining detectors, observation span, SFT length, noise mode,
        and layout hash.
    budget : float, int, or str
        Compute budget. Accepts human-readable strings such as
        ``"10 core-hours"``, ``"30 min"``, ``"600 core-s"``, ``"2 gpu-hours"``,
        or ``"1e13 ops"``, or a numeric budget in seconds.
    device : {"cpu", "gpu", "auto"} or a GPU model key, default "cpu"
        Target execution device. A GPU model key (``"a100"``, ``"l4"``,
        ``"rtx5060"``; see ``vernier.gpu_price.devices()``) plans with that
        device's measured whole-tile GPU prices: designs and tilings are ranked
        by predicted GPU wall time and the budget is in device seconds
        (``"20 gpu-hours"``); the report carries the prediction under ``"gpu"``.
        Plain ``device="gpu"`` without a calibrated CUDA price table maps the
        GPU time budget via the reference throughput factor
        ``DEFAULT_GPU_CORE_EQUIV``.
    alpha : float, default 0.01
        Target box false-alarm probability in ``(0, 1)``.
    p_det : float, default 0.9
        Target detection probability in ``(0, 1)`` (e.g., ``0.9`` for ``D90``,
        ``0.95`` for ``D95``).
    max_ram_gb : float, optional
        Peak working-set RAM cap per process in GiB. Defaults to Vernier's
        reference cap (59 GiB or ``$VERNIER_PLAN_MAX_RAM_GB``). Pass ``0`` or
        ``float("inf")`` to disable the cap.
    shapes : str or sequence of str, default "auto"
        Restrict the planner to specific ladder shapes (e.g., ``["sc_bcc"]`` or
        ``["fdmt_subcoh_zoom", "mtf"]``), or ``"auto"``.
    prices : str, Path, or dict, optional
        Price table name (default ``"paper-M2"``), calibrated JSON path, or
        ``vernier-prices/1`` dict.
    time_limit_s : float, default 120.0
        Wall-clock time limit in seconds for the planner search.
    workers : int, default 1
        Number of parallel planner workers across ladder shapes.
    seed : int, default 4711
        Random seed for deterministic planner optimisation and lattice shifts.
    allow_approximate : bool, optional
        Allow certified approximate implementations (e.g., centred fp16 GPU
        storage). Defaults to ``True`` for CUDA price tables and ``False`` on CPU.
    rank : {"certified", "measured"}, default "certified"
        How candidate designs are compared. ``"certified"`` picks the highest
        certified depth ``D_cert``. ``"measured"`` picks the highest predicted
        injection-measured depth ``D90_pred = D_cert * exp(a_f + b ln D_cert)``
        from the bundled per-family calibration (``vernier.depth_model``). The
        certificate still states ``D_cert``; ``Design.predicted_d90`` and
        ``Design.report["measured_depth"]`` give ``D90_pred`` and the
        calibration version. Extrapolated or missing calibrations issue a
        ``vernier.depth_model.MeasuredDepthWarning``.
    rebalance : {None, "joint", "q01", False}, default None
        Re-balancing of SC-BCC winners under wall-clock budgets (it never applies to operation-count budgets): the
        planner keeps the certified depth and the false-alarm bound and moves stage thresholds and bank mismatches to
        the cheapest wall-clock balance. ``None`` uses the default, ``"joint"`` (all stages; adds about 2-9 min of
        planning per SC-BCC plan); ``"q01"`` searches only the first two thresholds and the stage-0 mismatch (15-45 s);
        ``False`` keeps the atlas thresholds.
    median_bias : {None, "unbiased", "lal"}, default None
        Running-median noise floor estimator (``prep.median_bias``; only used when ``data.noise`` is
        ``"running_median"``). ``None`` = ``"unbiased"``: leave-self-out median with an exact bias correction, statistic
        scale 1 within ~1e-3 in Gaussian and O4a noise. ``"lal"`` is the conventional LAL-biased running median, whose
        statistic is ~1.1 % high (false alarms of a fixed threshold 1.3-3x the design rate). Running-median plans
        carry the key explicitly; known-noise plans are unchanged.
    mask_fill : {"zero", "noise"}, default "zero"
        Masked SFT bins (``prep.mask_fill``): zeros, or unit-variance Gaussian noise seeded from the plan's
        ``rng.seed``. ``"noise"`` keeps the unit-noise normalisation of templates whose track crosses a line mask
        (zero fill lowers their noise, so they need more signal to pass the thresholds); use it for search and upper
        limits alike on masked data. Without masks both settings give the same result.

    Returns
    -------
    Design
        Certified search design with ``.depth``, ``.cost``, ``.stages``, and
        ``.certificate``.

    Examples
    --------
    >>> design = vernier.plan_search(target, data, budget="10 core-hours", device="cpu")
    >>> print(design.certificate.summary())
    """
    from . import plan as _plan
    from . import planner as _planner
    from . import prices as _prices
    if not isinstance(target, Target):
        raise TypeError(f"target must be a vernier.Target instance, got {type(target).__name__}")
    if not isinstance(data, Data):
        raise TypeError(f"data must be a vernier.Data instance, got {type(data).__name__}")
    if not (0.0 < float(alpha) < 1.0):
        raise ValueError(f"alpha must be in (0, 1), got {alpha!r}")
    if not (0.0 < float(p_det) < 1.0):
        raise ValueError(f"p_det must be in (0, 1), got {p_det!r}")
    if not (math.isfinite(time_limit_s) and time_limit_s > 0.0):
        raise ValueError(f"time_limit_s must be positive and finite, got {time_limit_s!r}")
    if median_bias not in (None, "unbiased", "lal"):
        raise ValueError(f"median_bias must be None, 'unbiased' or 'lal', got {median_bias!r}")
    if mask_fill not in ("zero", "noise"):
        raise ValueError(f"mask_fill must be 'zero' or 'noise', got {mask_fill!r}")

    f_lo, f_hi = target.f
    if f_lo < data.f_range[0] - 1e-6 or f_hi > data.f_range[1] + 1e-6:
        raise ValueError(
            f"target band [{f_lo}, {f_hi}] Hz lies outside dataset coverage "
            f"[{data.f_range[0]:.4f}, {data.f_range[1]:.4f}] Hz"
        )

    gpu_model: str | None = None
    if isinstance(device, str) and device.strip().lower() not in ("cpu", "gpu", "auto", "cuda"):
        from . import gpu_price as _gpu_price
        gpu_model = _gpu_price.resolve_device(device)["key"]   # device-aware planning
        device = "gpu"
    bud_val, objective, resolved_dev = _parse_budget(budget, device)
    if gpu_model is not None and objective not in ("core_s", "wall_8t"):
        raise ValueError(f"a GPU model device ({gpu_model!r}) needs a time budget, got {budget!r}")
    if resolved_dev == "auto":
        resolved_dev = "gpu" if _gpu_available() else "cpu"

    price_spec: Any = "paper-M2" if prices is None else prices
    table = _prices.resolve_table(price_spec)

    gpu_equiv: float | None = None
    if gpu_model is None and resolved_dev == "gpu" and objective == "core_s" and not _prices.table_has_cuda(table):
        bud_val *= DEFAULT_GPU_CORE_EQUIV
        gpu_equiv = DEFAULT_GPU_CORE_EQUIV

    t_mid = 0.5 * (data.window_gps[0] + data.window_gps[1])
    box = target.to_box(ref_time=t_mid)
    layout = data.layout

    knobs: dict[str, Any] | None = None
    if target.wander_delta > 0:
        knobs = {"delta": target.wander_delta}
    # rebalance (wall-clock objectives, SC-BCC winners): None = planner default ("joint"); "q01" or False to limit it
    plan_knobs = knobs if rebalance is None else dict(knobs or {}, rebalance=rebalance)
    if gpu_model is not None:
        plan_knobs = dict(plan_knobs or {}, gpu_device=gpu_model)

    if max_ram_gb is None:
        max_ram_bytes = _planner.default_max_ram_bytes()
    elif max_ram_gb == 0 or math.isinf(float(max_ram_gb)):
        max_ram_bytes = None
    elif max_ram_gb > 0:
        max_ram_bytes = int(float(max_ram_gb) * (1 << 30))
    else:
        raise ValueError(f"max_ram_gb must be >= 0 or None, got {max_ram_gb!r}")

    from . import planner_shapes as _shapes
    from .schema import SchemaError

    def _run_planner(sel_shapes: Any, t_lim: float) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
        return _planner.plan(
            box,
            layout,
            bud_val,
            alpha=float(alpha),
            p_det=float(p_det),
            prices=table,
            objective=objective,
            shapes=sel_shapes,
            knobs=plan_knobs,
            max_ram_bytes=max_ram_bytes,
            time_limit_s=t_lim,
            n_workers=int(workers),
            allow_approximate=allow_approximate,
            seed=int(seed),
            rank=rank,
        )

    def _stage0_conforms(pdoc: dict[str, Any], cdoc: dict[str, Any]) -> bool:
        try:
            return float(_shapes.stage0_exact_count(pdoc)) <= float(cdoc["q14"]["bank"][0])
        except Exception:
            return True

    is_ref = _shapes.is_reference_box(box, layout)
    plan_doc: dict[str, Any] | None = None
    cert_doc: dict[str, Any] | None = None
    report_doc: dict[str, Any] | None = None
    try:
        plan_doc, cert_doc, report_doc = _run_planner(shapes, float(time_limit_s))
    except SchemaError:
        if not (shapes == "auto" and knobs is None and not is_ref):
            raise

    # On small non-reference boxes, scaled atlas rows from some shapes (e.g. 3D a3star when
    # fdd_span < 1 cell, or deep H-family ladders with >8 spectra) may fail schema validation
    # or undercount the discrete stage-0 bank (causing VN_ECONFORM in C). When shapes="auto",
    # fall back cleanly to discrete-bank shapes whose exact stage-0 count conforms.
    if shapes == "auto" and knobs is None and not is_ref:
        span_s = float(layout.get("T_read") or (layout["window_gps"][1] - layout["window_gps"][0]))
        too_many_h_tiles = (
            plan_doc is not None
            and (plan_doc.get("meta") or {}).get("shape") == "h"
            and int(_shapes._tile_band_components(plan_doc)["n_tiles"]) > 64
            and span_s < 30.0 * 86400.0
        )
        need_fallback = plan_doc is None or too_many_h_tiles or (cert_doc is not None and not _stage0_conforms(plan_doc, cert_doc))
        if need_fallback:
            for alt_shapes in (["mtf", "fdmt_subcoh_zoom"], ["fdmt_subcoh_zoom"], ["ss_chain"]):
                try:
                    p2, c2, r2 = _run_planner(alt_shapes, min(float(time_limit_s), 20.0))
                    if _stage0_conforms(p2, c2):
                        plan_doc, cert_doc, report_doc = p2, c2, r2
                        break
                except Exception:
                    continue
    if plan_doc is None or cert_doc is None or report_doc is None:
        raise RuntimeError(f"no feasible certified plan found for budget={budget!r} ({objective})")

    # Preserve dataset noise mode and exact data_layout_sha256 in the plan/certificate
    # so design.run(data) passes C's vn_data_layout_sha256 conformance check.
    if plan_doc["data"].get("layout_sha256") != data.layout_sha256 or plan_doc["data"].get("noise") != data.noise:
        plan_doc = copy.deepcopy(plan_doc)
        plan_doc["data"]["layout_sha256"] = data.layout_sha256
        plan_doc["data"]["noise"] = data.noise
        plan_doc["data"]["line_mask_sha256"] = layout["line_mask_sha256"]
        cert_doc = copy.deepcopy(cert_doc)
        cert_doc["plan_sha256"] = _plan.sha256(plan_doc)
        cert_doc["data_layout_sha256"] = data.layout_sha256

    # Noise-floor estimator and masked-bin fill. Running-median plans state the estimator explicitly (the
    # decoder default for an absent key is the same "unbiased"); known-noise plans stay byte-identical.
    prep_keys: dict[str, str] = {}
    if data.noise == "running_median":
        prep_keys["median_bias"] = median_bias or "unbiased"
    if mask_fill != "zero":
        prep_keys["mask_fill"] = mask_fill
    if any(plan_doc["prep"].get(k) != v for k, v in prep_keys.items()):
        plan_doc = copy.deepcopy(plan_doc)
        plan_doc["prep"].update(prep_keys)
        cert_doc = copy.deepcopy(cert_doc)
        cert_doc["plan_sha256"] = _plan.sha256(plan_doc)

    if target.name:
        plan_doc = copy.deepcopy(plan_doc)
        plan_doc.setdefault("meta", {})["target_name"] = target.name
        cert_doc = copy.deepcopy(cert_doc)
        cert_doc["plan_sha256"] = _plan.sha256(plan_doc)

    report_out = dict(report_doc)
    if gpu_equiv is not None:
        report_out["gpu_core_equiv"] = gpu_equiv
    if gpu_model is not None:
        report_out["gpu_device"] = gpu_model

    return Design(plan_doc, Certificate(cert_doc), report_out, device=resolved_dev)
