# SPDX-License-Identifier: GPL-3.0-or-later
"""Browsing and inspecting Vernier's certified design atlas (``atlas/frontier.jsonl``)."""
from __future__ import annotations

import copy
from dataclasses import dataclass
import os
from typing import Any, Iterator, Sequence

from ._data import Data
from ._design import Design


@dataclass(frozen=True)
class AtlasEntry:
    """One design row from Vernier's certified design atlas.

    Attributes
    ----------
    id : str
        Unique atlas row identifier (e.g., ``"n3-cert-005"``).
    shape : str
        Canonical ladder shape (e.g., ``"sc_bcc"``, ``"mtf"``, ``"fdmt_subcoh_zoom"``).
    family : str
        Original family label.
    certified : bool
        ``True`` if certified on current Vernier ``main``.
    depth : float
        Sensitivity depth ``D90`` on the Cas A reference box: for certified rows the certified depth of the row's
        certificate (``cert.power.D_P``, the depth :meth:`to_design` returns); for uncertified rows the design
        estimate ``D``. ``raw["D"]`` keeps the design-family value before the certification-time caps.
    cost_incl : float
        Inclusive cost ``C_incl`` in abstract operations ``b`` (including barycentring pass).
    cost_excl : float
        Exclusive cost ``C_excl`` in abstract operations ``b``.
    T_read : float
        Total observation span read in seconds.
    T_0 : float
        Stage-0 coherence time in seconds.
    T_K : float
        Final-stage coherence time in seconds.
    delta : int
        Spin-wandering tolerance in bins per segment (``0`` for rigid searches).
    ladder : tuple of (float, float)
        Per-stage ``(T_k, L_k)`` pairs in seconds.
    label : str
        Human-readable design label.
    ram_gib : float or None
        Estimated working-set RAM in GiB (when recorded in the atlas).
    raw : dict
        Full underlying atlas row dictionary.
    """

    id: str
    shape: str
    family: str
    certified: bool
    depth: float
    cost_incl: float
    cost_excl: float
    T_read: float
    T_0: float
    T_K: float
    delta: int
    ladder: tuple[tuple[float, float], ...]
    label: str
    ram_gib: float | None
    raw: dict[str, Any]

    @classmethod
    def from_row(cls, row: dict[str, Any]) -> AtlasEntry:
        """Construct an :class:`AtlasEntry` from a raw ``atlas/frontier.jsonl`` row dictionary."""
        rec = row.get("recert") or row.get("atlas2") or {}
        ram = rec.get("ram_GiB")
        lad = tuple((float(a), float(b)) for a, b in (row.get("ladder") or ()))
        c = row.get("cert")
        certified = bool(row.get("certified", False))
        if certified and isinstance(c, dict) and isinstance(c.get("power"), dict) and c["power"].get("D_P") is not None:
            depth = float(c["power"]["D_P"])
        else:
            depth = float(row.get("D", 0.0))
        return cls(
            id=str(row["id"]),
            shape=str(row.get("shape", "")),
            family=str(row.get("family", "")),
            certified=certified,
            depth=depth,
            cost_incl=float(row.get("C_incl", 0.0)),
            cost_excl=float(row.get("C_excl", 0.0)),
            T_read=float(row.get("T_read", 0.0)),
            T_0=float(row.get("T_0", 0.0)),
            T_K=float(row.get("T_K", 0.0)),
            delta=int(row.get("delta", 0)),
            ladder=lad,
            label=str(row.get("label", "")),
            ram_gib=None if ram is None else float(ram),
            raw=row,
        )

    @property
    def executable(self) -> bool:
        """``False`` for rows flagged certified-but-not-executable: the conformed reference plan exceeds the
        executor's int32 children-bank index range, so :meth:`to_design` raises and the planner skips the row. Their
        ``depth`` and certificate stay valid as design points."""
        return self.raw.get("executable", True) is not False

    @property
    def n_stages(self) -> int:
        """Number of hierarchical stages in this atlas design."""
        return len(self.ladder) or len((self.raw.get("plan") or {}).get("stages", ()))

    def to_design(
        self,
        data: Data | None = None,
        *,
        alpha: float = 0.01,
        p_det: float = 0.9,
        certify: bool = False,
        device: str = "cpu",
    ) -> Design:
        """Return the certified reference-box design of this atlas entry as a :class:`Design`.

        The row's embedded ``plan`` is a design template: the planner conforms it (child windows, final threshold,
        caps, tile fit to the 59 GiB reference RAM) before certifying, and the row's certificate and depth belong
        to that conformed plan, not to the template. This method rebuilds the conformed plan with the planner's own
        path (reference box, paper-V2 prices) and attaches the stored certificate when its plan hash matches.

        Parameters
        ----------
        data : Data, optional
            Dataset used when ``certify=True`` (certifies against its layout instead of the reference layout).
        alpha : float, default 0.01
            False-alarm probability the plan is conformed to.
        p_det : float, default 0.9
            Detection probability of the certified depth.
        certify : bool, default False
            If ``True`` and the stored certificate does not apply (other ``alpha`` / ``p_det``), certify the
            conformed plan (with :meth:`Design.certify` when ``data`` is given, else with the planner's certifier).
        device : {"cpu", "gpu"}, default "cpu"
            Target execution device for the returned :class:`Design`.
        """
        from . import plan as _plan
        from . import planner_adapters as _pa
        from . import planner_shapes as _shapes
        from . import prices as _prices
        if not isinstance(self.raw.get("plan"), dict):
            raise ValueError(f"atlas entry {self.id!r} does not carry an embedded plan")
        if self.raw.get("executable", True) is False:
            raise ValueError(
                f"atlas entry {self.id!r} is certified but not executable: {self.raw.get('executable_note', '')} "
                "Its depth and certificate stay valid as a design point; the executor cannot run it (int32 "
                "children-bank index range, see docs/atlas.md). Use vernier.plan() for an executable design.")
        row = {k: v for k, v in self.raw.items() if k not in ("cert", "cert_linear", "cert_v010")}
        tab = _prices.resolve_table("paper-V2")
        ad = _pa.AtlasShapeAdapter(row["shape"])
        ev = ad.evaluate({"atlas_row": row}, 1e40, _shapes.ATLAS_BOX, _shapes.REF_DATA_LAYOUT, tab, objective="b_incl",
                         alpha=alpha, p_det=p_det, max_ram_bytes=int(59.0 * (1 << 30)))
        if not ev or not ev.get("feas"):
            raise ValueError(f"atlas entry {self.id!r}: the planner cannot conform its plan at the reference box")
        plan_doc = ev["plan"]
        stored = self.raw.get("cert")
        cert = None
        # only certified rows carry a valid stored certificate (withdrawn rows keep their old one as a record)
        if (self.certified and isinstance(stored, dict) and stored.get("plan_sha256") == _plan.sha256(plan_doc)
                and float(stored.get("alpha", -1)) == float(alpha) and float(stored.get("p_det", -1)) == float(p_det)):
            cert = stored
        elif certify and data is None:
            _, _, cert = ad.certify({"atlas_row": row}, plan_doc, _shapes.ATLAS_BOX, _shapes.REF_DATA_LAYOUT, tab,
                                    objective="b_incl", alpha=alpha, p_det=p_det)
        report = {
            "shape": self.shape,
            "D_cert": float(cert["power"]["D_P"]) if cert else None,
            "cost_incl_b": self.cost_incl,
            "cost_excl_b": self.cost_excl,
            "ram_bytes": int(ev.get("ram_bytes") or _shapes.estimate_ram_bytes(plan_doc)),
            "atlas_id": self.id,
        }
        d = Design(plan_doc, certificate=cert, report=report, device=device)
        if certify and cert is None and data is not None:
            d = d.certify(data, alpha=alpha, p_det=p_det)
        return d

    def summary(self) -> str:
        """Return a concise one-line description of the atlas entry."""
        tag = "certified" if self.certified else "uncertified"
        ram_s = f", RAM={self.ram_gib:.2f} GiB" if self.ram_gib is not None else ""
        return (
            f"{self.id} [{self.shape}, {tag}]: D90={self.depth:.2f}, "
            f"C_incl={self.cost_incl:.3e}, {self.n_stages} stages, "
            f"T_read={self.T_read / 86400.0:.1f} d{ram_s}"
        )


class Atlas:
    """Browsable collection of designs from Vernier's certified atlas (``atlas/frontier.jsonl``).

    Supports ``len(a)``, iteration, indexing by integer/slice or entry ID string,
    filtering, Pareto frontier queries, and conversion to a :class:`pandas.DataFrame`.
    """

    def __init__(self, entries: Sequence[AtlasEntry]) -> None:
        self._entries: tuple[AtlasEntry, ...] = tuple(entries)
        self._by_id: dict[str, AtlasEntry] = {e.id: e for e in self._entries}

    @property
    def shapes(self) -> tuple[str, ...]:
        """Sorted distinct ladder shapes present in this atlas view."""
        return tuple(sorted({e.shape for e in self._entries if e.shape}))

    @property
    def n_certified(self) -> int:
        """Number of certified entries in this atlas view."""
        return sum(1 for e in self._entries if e.certified)

    def __len__(self) -> int:
        return len(self._entries)

    def __bool__(self) -> bool:
        return bool(self._entries)

    def __iter__(self) -> Iterator[AtlasEntry]:
        return iter(self._entries)

    def __contains__(self, item: object) -> bool:
        if isinstance(item, str):
            return item in self._by_id
        return item in self._entries

    def __getitem__(self, key: int | slice | str) -> Any:
        if isinstance(key, str):
            if key not in self._by_id:
                raise KeyError(f"atlas entry {key!r} not found")
            return self._by_id[key]
        if isinstance(key, slice):
            return Atlas(self._entries[key])
        return self._entries[key]

    def get(self, entry_id: str, default: AtlasEntry | None = None) -> AtlasEntry | None:
        """Return the :class:`AtlasEntry` with identifier ``entry_id``, or ``default``."""
        return self._by_id.get(entry_id, default)

    def filter(
        self,
        *,
        shape: str | Sequence[str] | None = None,
        family: str | None = None,
        min_depth: float | None = None,
        max_depth: float | None = None,
        min_cost: float | None = None,
        max_cost: float | None = None,
        certified_only: bool = True,
        max_ram_gib: float | None = None,
    ) -> Atlas:
        """Return a filtered :class:`Atlas` view matching all specified criteria."""
        from . import planner_shapes as _shapes
        shapes_set: set[str] | None = None
        if shape is not None:
            if isinstance(shape, str):
                shapes_set = {_shapes.canonical_shape(shape)}
            else:
                shapes_set = {_shapes.canonical_shape(s) for s in shape}

        out: list[AtlasEntry] = []
        for e in self._entries:
            if certified_only and not e.certified:
                continue
            if shapes_set is not None and e.shape not in shapes_set:
                continue
            if family is not None and e.family != family:
                continue
            if min_depth is not None and e.depth < float(min_depth):
                continue
            if max_depth is not None and e.depth > float(max_depth):
                continue
            if min_cost is not None and e.cost_incl < float(min_cost):
                continue
            if max_cost is not None and e.cost_incl > float(max_cost):
                continue
            if max_ram_gib is not None and e.ram_gib is not None and e.ram_gib > float(max_ram_gib):
                continue
            out.append(e)
        return Atlas(out)

    def best(
        self,
        *,
        max_cost: float | None = None,
        shape: str | Sequence[str] | None = None,
        certified_only: bool = True,
        max_ram_gib: float | None = None,
        executable_only: bool = True,
    ) -> AtlasEntry:
        """Return the deepest entry matching the given constraints.

        ``executable_only`` (default) skips rows flagged certified-but-not-executable (:attr:`AtlasEntry.executable`),
        whose :meth:`AtlasEntry.to_design` raises.

        Raises
        ------
        ValueError
            If no atlas entry satisfies the constraints.
        """
        sub = self.filter(shape=shape, max_cost=max_cost, certified_only=certified_only, max_ram_gib=max_ram_gib)
        if executable_only:
            sub = [e for e in sub if e.executable]
        if not sub:
            raise ValueError(
                f"no atlas entry matches shape={shape!r}, max_cost={max_cost!r}, "
                f"certified_only={certified_only!r}, max_ram_gib={max_ram_gib!r}"
            )
        return max(sub, key=lambda e: (e.depth, -e.cost_incl))

    def frontier(
        self,
        budgets: Sequence[float] | None = None,
        *,
        objective: str = "b_incl",
        certified_only: bool = True,
    ) -> list[dict[str, Any]]:
        """Compute the Pareto frontier ``D90(budget)`` over this atlas view.

        Parameters
        ----------
        budgets : sequence of float, optional
            Operation budgets ``C_incl`` (or ``C_excl``). Defaults to one point
            per decade from ``1e9`` to ``1e22``.
        objective : {"b_incl", "b_excl"}, default "b_incl"
            Cost metric used for the frontier.
        certified_only : bool, default True
            Restrict to certified entries.
        """
        from . import planner_atlas as _pa
        if objective not in ("b_incl", "b_excl"):
            raise ValueError(f"objective must be 'b_incl' or 'b_excl', got {objective!r}")
        if budgets is None:
            budgets = [10.0**k for k in range(9, 23)]
        raw_rows = [dict(e.raw, D=e.depth) for e in self._entries]   # rank by the certified depth
        return list(_pa.frontier_curve(raw_rows, [float(b) for b in budgets], objective=objective, certified_only=certified_only))

    def to_dataframe(self) -> Any:
        """Convert atlas entries to a :class:`pandas.DataFrame` (requires ``pandas``)."""
        try:
            import pandas as pd
        except ImportError as exc:
            raise ImportError("pandas is required for to_dataframe()") from exc
        return pd.DataFrame(
            [
                {
                    "id": e.id,
                    "shape": e.shape,
                    "family": e.family,
                    "certified": e.certified,
                    "depth": e.depth,
                    "cost_incl": e.cost_incl,
                    "cost_excl": e.cost_excl,
                    "n_stages": e.n_stages,
                    "T_read_d": e.T_read / 86400.0,
                    "T_0_h": e.T_0 / 3600.0,
                    "T_K_d": e.T_K / 86400.0,
                    "delta": e.delta,
                    "ram_gib": e.ram_gib,
                }
                for e in self._entries
            ]
        )

    def summary(self) -> str:
        """Return a concise overview of this atlas view."""
        if not self._entries:
            return "Atlas(0 entries)"
        depths = [e.depth for e in self._entries]
        costs = [e.cost_incl for e in self._entries if e.cost_incl > 0]
        c_lo = min(costs) if costs else 0.0
        c_hi = max(costs) if costs else 0.0
        return (
            f"Atlas({len(self._entries)} entries, {self.n_certified} certified): "
            f"shapes={list(self.shapes)}, D90=[{min(depths):.2f}, {max(depths):.2f}], "
            f"C_incl=[{c_lo:.2e}, {c_hi:.2e}]"
        )

    def __repr__(self) -> str:
        return f"Atlas(n={len(self._entries)}, certified={self.n_certified})"


def atlas(path: str | os.PathLike[str] | None = None, *, certified_only: bool = True) -> Atlas:
    """Load Vernier's certified design atlas (``atlas/frontier.jsonl``).

    Parameters
    ----------
    path : path-like, optional
        Optional path to a custom ``frontier.jsonl`` file. Defaults to the
        shipped certified atlas.
    certified_only : bool, default True
        When ``True``, returns only entries certified on current Vernier.

    Returns
    -------
    Atlas
        Browsable atlas collection.

    Examples
    --------
    >>> a = vernier.atlas()
    >>> print(a.summary())
    >>> top = a.best(max_cost=1e15)
    """
    from . import planner_atlas as _pa
    rows = _pa.load_atlas(path)
    entries = [AtlasEntry.from_row(r) for r in rows]
    obj = Atlas(entries)
    return obj.filter(certified_only=True) if certified_only else obj
