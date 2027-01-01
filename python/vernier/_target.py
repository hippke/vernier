# SPDX-License-Identifier: GPL-3.0-or-later
"""Target specification for directed continuous gravitational-wave searches."""
from __future__ import annotations

from dataclasses import dataclass
import math
import re
from typing import Any, ClassVar

YEAR_SECONDS = 365.25 * 86400.0
_TWO_PI = 2.0 * math.pi
_HALF_PI = 0.5 * math.pi

_HMS_RE = re.compile(r"^\s*([+-]?\d+(?:\.\d+)?)\s*[hH:]\s*(\d+(?:\.\d+)?)\s*[mM:]\s*(\d+(?:\.\d+)?)\s*[sS]?\s*$")
_DMS_RE = re.compile(r"^\s*([+-]?)\s*(\d+(?:\.\d+)?)\s*[dD°:]\s*(\d+(?:\.\d+)?)\s*[mM':]\s*(\d+(?:\.\d+)?)\s*[sS\"]?\s*$")


def _parse_ra(value: float | str) -> float:
    """Parse right ascension in radians (float) or sexagesimal hours string (``HHhMMmSSs`` / ``HH:MM:SS``)."""
    if isinstance(value, str):
        m = _HMS_RE.match(value)
        if not m:
            raise ValueError(f"cannot parse right ascension {value!r}; expected radians or 'HHhMMmSSs' / 'HH:MM:SS'")
        h, mins, secs = float(m.group(1)), float(m.group(2)), float(m.group(3))
        if h < 0 or h >= 24 or mins < 0 or mins >= 60 or secs < 0 or secs >= 60:
            raise ValueError(f"right ascension out of range: {value!r}")
        rad = (h + mins / 60.0 + secs / 3600.0) * (math.pi / 12.0)
    else:
        if isinstance(value, bool):
            raise TypeError("ra must be a float in radians or sexagesimal string, not bool")
        rad = float(value)
    if not math.isfinite(rad) or rad < 0.0 or rad > _TWO_PI + 1e-12:
        raise ValueError(f"ra must be in [0, 2*pi] radians, got {rad!r}")
    return min(rad, _TWO_PI)


def _parse_dec(value: float | str) -> float:
    """Parse declination in radians (float) or sexagesimal degrees string (``+DDdMMmSSs`` / ``-DD:MM:SS``)."""
    if isinstance(value, str):
        m = _DMS_RE.match(value)
        if not m:
            raise ValueError(f"cannot parse declination {value!r}; expected radians or '+DDdMMmSSs' / '-DD:MM:SS'")
        sign = -1.0 if m.group(1) == "-" else 1.0
        deg, mins, secs = float(m.group(2)), float(m.group(3)), float(m.group(4))
        if deg > 90 or mins < 0 or mins >= 60 or secs < 0 or secs >= 60:
            raise ValueError(f"declination out of range: {value!r}")
        rad = sign * (deg + mins / 60.0 + secs / 3600.0) * (math.pi / 180.0)
    else:
        if isinstance(value, bool):
            raise TypeError("dec must be a float in radians or sexagesimal string, not bool")
        rad = float(value)
    if not math.isfinite(rad) or abs(rad) > _HALF_PI + 1e-12:
        raise ValueError(f"dec must be in [-pi/2, pi/2] radians, got {rad!r}")
    return max(-_HALF_PI, min(_HALF_PI, rad))


BOX_MODES = ("rect", "per_tile")

# Default braking-index wedge, used for ``braking_index="default"``. n_hi = 7 is the
# r-mode value and LVK's upper end (the wedge then contains Weave's / LVK's n in [2, 7] region); n_lo = 0 keeps the
# measured long-term braking indices of young pulsars below 2 (Vela 1.4, J1734-3333 0.9, J1833-1034 1.86, B0540-69
# 0.03 after 2011), which LVK's n_lo = 2 excludes.
DEFAULT_BRAKING_INDEX = (0.0, 7.0)

# Braking-index range of the age-consistent region when none is given: every constant n >= 0. The plan
# needs a finite n_hi; 1e6 binds only where |fd| < 1e-6 f / tau (n_hi fd^2 / f < |fd| / tau + fd^2 / f).
AGE_CONSISTENT_BRAKING_INDEX = (0.0, 1.0e6)
REGIONS = ("age_consistent",)


@dataclass(frozen=True)
class Target:
    """Directed continuous-wave search target (sky position and frequency/spin-down box).

    Parameters
    ----------
    ra : float or str
        Right ascension in radians ``[0, 2*pi]``, or sexagesimal hours string
        such as ``"23h23m27.9s"`` or ``"23:23:27.9"``.
    dec : float or str
        Declination in radians ``[-pi/2, pi/2]``, or sexagesimal degrees string
        such as ``"+58d48m42s"`` or ``"-46:17:53"``.
    f : tuple of (float, float)
        Frequency band ``(f_lo, f_hi)`` in Hz with ``0 < f_lo < f_hi``.
    age_yr : float, optional
        Characteristic age in years for an age-based spin-down box:
        ``fd in [-f / tau, 0]`` and ``fdd in [0, k_hi * f / tau^2]`` (or braking
        index bounds if ``braking_index`` is given). Mutually exclusive with
        explicit ``fd``.
    fd : tuple of (float, float), optional
        Explicit first frequency derivative bounds ``(fd_lo, fd_hi)`` in Hz/s.
    fdd : tuple of (float, float), optional
        Explicit second frequency derivative bounds ``(fdd_lo, fdd_hi)`` in
        Hz/s^2. When ``fd`` is given and ``fdd`` is omitted, defaults to
        ``(0.0, 0.0)`` unless ``braking_index`` is given.
    braking_index : tuple of (float, float) or "default", optional
        Braking-index bounds ``(n_lo, n_hi)`` for ``fdd = n * fd^2 / f`` (e.g.,
        ``(2.0, 7.0)``): the search region is the wedge ``n_lo fd^2 / f <= fdd <=
        n_hi fd^2 / f`` inside the ``fd`` range. ``"default"`` selects
        ``Target.DEFAULT_BRAKING_INDEX = (0.0, 7.0)``, which contains LVK's / Weave's
        ``n in [2, 7]`` region and every source of an Einstein@Home-type age box whose
        braking index lies in ``[0, 7]``; sources with ``n > 7`` or ``n < n_lo`` are not
        searched (see docs/method.md, "Braking-index wedge"). Overrides the default
        ``k_hi = 5.0`` age rule when paired with ``age_yr``; use ``box_mode="per_tile"``
        (the wedge is clipped per frequency tile; with ``"rect"`` it is searched as its
        bounding rectangle). ``None`` (default): the full age box.
    braking_k_hi : float, optional
        Age cap of a braking wedge, ``fdd <= braking_k_hi * f / tau^2`` (the wedge
        intersected with the age box of that ``k_hi``; needs ``age_yr``). Useful with
        large ``n_hi``, where the uncapped wedge extends beyond the age box.
    k_hi : float, default 5.0
        Upper dimensionless factor ``k_hi`` for the age-based ``fdd`` rule
        ``[0, k_hi * f / tau^2]``.
    ref_time : float, optional
        Reference GPS epoch in seconds. When ``None``, defaults to the midpoint
        of the dataset's observation window during planning.
    wander : int or tuple of (int, int), default 0
        Spin-wandering tolerance ``delta`` in frequency bins per segment
        (``0`` for rigid phase evolution; positive integer or ``(down, up)``
        for Viterbi / max-plus track searches).
    name : str, optional
        Optional human-readable target name (e.g., ``"Cas A"``, ``"Vela Jr."``).
    box_mode : {"rect", "per_tile"}, default "per_tile"
        How the age / braking rules are tiled: ``"rect"`` searches the rectangle at ``f_hi`` in every frequency
        tile; ``"per_tile"`` evaluates them at each tile's own upper frequency (the same physical sources, about
        3x fewer templates on a 20-1500 Hz band).
    braking_region : {"polytope", "curved"}, default "polytope"
        With ``braking_index`` and ``box_mode="per_tile"``: the braking region inside each tile, either the convex
        polytope of chord / tangent halfspaces or the exact curved region ``n_lo fd^2 / f <= fdd <=
        n_hi fd^2 / f`` tested per lattice column (fewer templates on fdd-resolved banks; CPU only).
    region : {None, "age_consistent"}, default None
        ``"age_consistent"`` (opt-in, not a default): search only sources that spin down with a constant braking
        index ``n >= 0`` and are at least ``min_age_yr`` old, i.e. ``0 <= fdd <= |fd| / tau_a + fd^2 / f``
        (``tau_a = min_age_yr``) inside the age box's ``fd in [-f / tau, 0]``. About 12 % of an Einstein@Home-type
        age box (``k_hi = 7``); it excludes sources whose second derivative is not explained by a constant braking
        index at that age (glitch recovery, timing noise, variable ``n``, ``n < 0``, or younger than ``tau_a``), see
        docs/method.md "Age-consistent region". Needs ``age_yr``; implies ``box_mode="per_tile"``; ``braking_index``
        defaults to ``(0, 1e6)`` (all ``n >= 0``) and may narrow it (the region is then the wedge AND the age cap).
        With ``braking_k_hi=k`` the lattice (anchor and tiling) is that of the ``k`` age box, so a design planned for
        that age box searches a subset of its templates and keeps its certificate.
    min_age_yr : float, optional
        Minimum true age ``tau_a`` of the age-consistent region in years; default ``age_yr`` (the remnant age).

    Examples
    --------
    >>> target = vernier.Target(
    ...     ra="23h23m27.9s", dec="+58d48m42s", f=(190.0, 210.0), age_yr=330, name="Cas A"
    ... )
    """

    ra: float
    dec: float
    f: tuple[float, float]
    age_yr: float | None = None
    fd: tuple[float, float] | None = None
    fdd: tuple[float, float] | None = None
    braking_index: tuple[float, float] | None = None
    k_hi: float = 5.0
    braking_k_hi: float | None = None
    ref_time: float | None = None
    wander: int | tuple[int, int] = 0
    name: str | None = None
    box_mode: str = "per_tile"
    braking_region: str = "polytope"
    region: str | None = None
    min_age_yr: float | None = None

    DEFAULT_BRAKING_INDEX: ClassVar[tuple[float, float]] = DEFAULT_BRAKING_INDEX

    def __init__(
        self,
        ra: float | str,
        dec: float | str,
        f: tuple[float, float],
        *,
        age_yr: float | None = None,
        fd: tuple[float, float] | None = None,
        fdd: tuple[float, float] | None = None,
        braking_index: tuple[float, float] | str | None = None,
        k_hi: float = 5.0,
        braking_k_hi: float | None = None,
        ref_time: float | None = None,
        wander: int | tuple[int, int] = 0,
        name: str | None = None,
        box_mode: str | None = None,
        braking_region: str = "polytope",
        region: str | None = None,
        min_age_yr: float | None = None,
    ) -> None:
        if region is not None and region not in REGIONS:
            raise ValueError(f"region must be None or one of {REGIONS}, got {region!r}")
        if region == "age_consistent":
            if age_yr is None:
                raise ValueError("region='age_consistent' needs age_yr (the fd range and the default min_age_yr)")
            if fdd is not None:
                raise ValueError("region='age_consistent' sets the fdd region: do not give fdd")
            if box_mode not in (None, "per_tile"):
                raise ValueError("region='age_consistent' needs box_mode='per_tile'")
            box_mode = "per_tile"
            if braking_index is None:
                braking_index = AGE_CONSISTENT_BRAKING_INDEX
        elif min_age_yr is not None:
            raise ValueError("min_age_yr belongs to region='age_consistent'")
        if box_mode is None:
            box_mode = "per_tile"
        if box_mode not in BOX_MODES:
            raise ValueError(f"box_mode must be one of {BOX_MODES}, got {box_mode!r}")
        if braking_region not in ("polytope", "curved"):
            raise ValueError(f"braking_region must be 'polytope' or 'curved', got {braking_region!r}")
        if braking_region == "curved" and (braking_index is None or box_mode != "per_tile"):
            raise ValueError("braking_region='curved' needs braking_index and box_mode='per_tile'")
        ra_rad = _parse_ra(ra)
        dec_rad = _parse_dec(dec)
        if not isinstance(f, (tuple, list)) or len(f) != 2:
            raise ValueError(f"f must be a (f_lo, f_hi) pair in Hz, got {f!r}")
        f_lo, f_hi = float(f[0]), float(f[1])
        if not (math.isfinite(f_lo) and math.isfinite(f_hi) and 0.0 < f_lo < f_hi):
            raise ValueError(f"f must satisfy 0 < f_lo < f_hi, got ({f_lo}, {f_hi})")

        if age_yr is not None and fd is not None:
            raise ValueError("specify either age_yr or explicit fd, not both")
        if age_yr is None and fd is None:
            raise ValueError("specify a spin-down range via age_yr=... or fd=(fd_lo, fd_hi)")

        if age_yr is not None:
            age_val = float(age_yr)
            if not (math.isfinite(age_val) and age_val > 0.0):
                raise ValueError(f"age_yr must be positive and finite, got {age_yr!r}")
        else:
            age_val = None

        fd_pair: tuple[float, float] | None = None
        if fd is not None:
            if not isinstance(fd, (tuple, list)) or len(fd) != 2:
                raise ValueError(f"fd must be a (fd_lo, fd_hi) pair in Hz/s, got {fd!r}")
            fd_lo, fd_hi = float(fd[0]), float(fd[1])
            if not (math.isfinite(fd_lo) and math.isfinite(fd_hi) and fd_lo <= fd_hi):
                raise ValueError(f"fd must satisfy fd_lo <= fd_hi, got ({fd_lo}, {fd_hi})")
            fd_pair = (fd_lo, fd_hi)

        fdd_pair: tuple[float, float] | None = None
        if fdd is not None:
            if not isinstance(fdd, (tuple, list)) or len(fdd) != 2:
                raise ValueError(f"fdd must be a (fdd_lo, fdd_hi) pair in Hz/s^2, got {fdd!r}")
            fdd_lo, fdd_hi = float(fdd[0]), float(fdd[1])
            if not (math.isfinite(fdd_lo) and math.isfinite(fdd_hi) and fdd_lo <= fdd_hi):
                raise ValueError(f"fdd must satisfy fdd_lo <= fdd_hi, got ({fdd_lo}, {fdd_hi})")
            fdd_pair = (fdd_lo, fdd_hi)

        bi_pair: tuple[float, float] | None = None
        if braking_index is not None:
            if fdd_pair is not None:
                raise ValueError("specify either fdd or braking_index, not both")
            if isinstance(braking_index, str):
                if braking_index != "default":
                    raise ValueError(f"braking_index must be a (n_lo, n_hi) pair or 'default', got {braking_index!r}")
                braking_index = DEFAULT_BRAKING_INDEX
            if not isinstance(braking_index, (tuple, list)) or len(braking_index) != 2:
                raise ValueError(f"braking_index must be a (n_lo, n_hi) pair, got {braking_index!r}")
            n_lo, n_hi = float(braking_index[0]), float(braking_index[1])
            if not (math.isfinite(n_lo) and math.isfinite(n_hi) and n_lo <= n_hi):
                raise ValueError(f"braking_index must satisfy n_lo <= n_hi, got ({n_lo}, {n_hi})")
            bi_pair = (n_lo, n_hi)

        k_hi_val = float(k_hi)
        if not (math.isfinite(k_hi_val) and k_hi_val > 0.0):
            raise ValueError(f"k_hi must be positive and finite, got {k_hi!r}")

        bk_val: float | None = None
        if braking_k_hi is not None:
            if bi_pair is None or age_val is None:
                raise ValueError("braking_k_hi caps a braking wedge: it needs braking_index and age_yr")
            bk_val = float(braking_k_hi)
            if not (math.isfinite(bk_val) and bk_val > 0.0):
                raise ValueError(f"braking_k_hi must be positive and finite, got {braking_k_hi!r}")

        ref_val: float | None = None
        if ref_time is not None:
            ref_val = float(ref_time)
            if not math.isfinite(ref_val):
                raise ValueError(f"ref_time must be finite, got {ref_time!r}")

        if isinstance(wander, bool):
            raise TypeError("wander must be a non-negative int or (down, up) tuple, not bool")
        if isinstance(wander, (tuple, list)):
            if len(wander) != 2:
                raise ValueError(f"wander tuple must have length 2, got {wander!r}")
            w_val: int | tuple[int, int] = (int(wander[0]), int(wander[1]))
            if w_val[0] < 0 or w_val[1] < 0:
                raise ValueError(f"wander steps must be >= 0, got {w_val!r}")
        else:
            w_int = int(wander)
            if w_int < 0:
                raise ValueError(f"wander must be >= 0, got {wander!r}")
            w_val = w_int

        object.__setattr__(self, "ra", ra_rad)
        object.__setattr__(self, "dec", dec_rad)
        object.__setattr__(self, "f", (f_lo, f_hi))
        object.__setattr__(self, "age_yr", age_val)
        object.__setattr__(self, "fd", fd_pair)
        object.__setattr__(self, "fdd", fdd_pair)
        object.__setattr__(self, "braking_index", bi_pair)
        object.__setattr__(self, "k_hi", k_hi_val)
        object.__setattr__(self, "braking_k_hi", bk_val)
        object.__setattr__(self, "ref_time", ref_val)
        object.__setattr__(self, "wander", w_val)
        object.__setattr__(self, "name", None if name is None else str(name))
        object.__setattr__(self, "box_mode", box_mode)
        object.__setattr__(self, "braking_region", braking_region)
        ma_val: float | None = None
        if region == "age_consistent":
            if bi_pair is None or not (bi_pair[0] >= 0.0 and bi_pair[1] > bi_pair[0]):
                raise ValueError("region='age_consistent' needs a braking_index with 0 <= n_lo < n_hi")
            ma_val = float(min_age_yr) if min_age_yr is not None else age_val
            if not (ma_val is not None and math.isfinite(ma_val) and ma_val > 0.0):
                raise ValueError(f"min_age_yr must be positive and finite, got {min_age_yr!r}")
        object.__setattr__(self, "region", region)
        object.__setattr__(self, "min_age_yr", ma_val)

    @classmethod
    def from_degrees(
        cls,
        ra_deg: float,
        dec_deg: float,
        f: tuple[float, float],
        **kwargs: Any,
    ) -> Target:
        """Construct a :class:`Target` from right ascension and declination in degrees.

        Parameters
        ----------
        ra_deg : float
            Right ascension in degrees ``[0, 360]``.
        dec_deg : float
            Declination in degrees ``[-90, 90]``.
        f : tuple of (float, float)
            Frequency band ``(f_lo, f_hi)`` in Hz.
        **kwargs
            Forwarded to :class:`Target`.
        """
        if not (0.0 <= float(ra_deg) <= 360.0):
            raise ValueError(f"ra_deg must be in [0, 360], got {ra_deg!r}")
        if not (-90.0 <= float(dec_deg) <= 90.0):
            raise ValueError(f"dec_deg must be in [-90, 90], got {dec_deg!r}")
        return cls(math.radians(float(ra_deg)), math.radians(float(dec_deg)), f, **kwargs)

    @classmethod
    def from_box(cls, box: dict[str, Any], *, wander: int | tuple[int, int] = 0, name: str | None = None) -> Target:
        """Construct a :class:`Target` from a ``vernier-plan/1`` ``box`` dictionary."""
        sky = box["sky"]
        f_pair = (float(box["f"][0]), float(box["f"][1]))
        fd_spec = box["fd"]
        fdd_spec = box["fdd"]
        kw: dict[str, Any] = {"ref_time": float(box["ref_time_gps"]), "wander": wander, "name": name}
        kw["box_mode"] = "per_tile" if box.get("rect_at_fmax") == "per_tile" else "rect"
        if fd_spec["rule"] == "age":
            kw["age_yr"] = float(fd_spec["tau_s"]) / YEAR_SECONDS
        else:
            kw["fd"] = (float(fd_spec["lo"]), float(fd_spec["hi"]))
        if fdd_spec["rule"] == "range":
            kw["fdd"] = (float(fdd_spec["lo"]), float(fdd_spec["hi"]))
        elif fdd_spec["rule"] == "braking":
            kw["braking_index"] = (float(fdd_spec["n_lo"]), float(fdd_spec["n_hi"]))
            if fdd_spec.get("k_hi"):
                if fd_spec["rule"] != "age":
                    raise ValueError("a capped braking rule needs an age fd rule")
                tc = float(fdd_spec.get("tau_s", fd_spec["tau_s"]))
                # Target caps at its own age: k' = k (tau_fd / tau_cap)^2 gives the same cap k' f / tau_fd^2
                kw["braking_k_hi"] = float(fdd_spec["k_hi"]) * (float(fd_spec["tau_s"]) / tc) ** 2
            if fdd_spec.get("region", "polytope") == "curved":
                kw["braking_region"] = "curved"
            if fdd_spec.get("age_tau_s"):   # age-consistent region
                kw["region"] = "age_consistent"
                kw["min_age_yr"] = float(fdd_spec["age_tau_s"]) / YEAR_SECONDS
        elif fdd_spec["rule"] == "age":
            kw["k_hi"] = float(fdd_spec["k_hi"])
        return cls(float(sky["ra"]), float(sky["dec"]), f_pair, **kw)

    @property
    def sky(self) -> tuple[float, float]:
        """Sky position ``(ra, dec)`` in radians."""
        return (self.ra, self.dec)

    @property
    def bandwidth(self) -> float:
        """Frequency bandwidth ``f_hi - f_lo`` in Hz."""
        return self.f[1] - self.f[0]

    @property
    def fd_range(self) -> tuple[float, float]:
        """Effective first spin-down interval ``(fd_lo, fd_hi)`` in Hz/s at ``f_hi``."""
        if self.fd is not None:
            return self.fd
        assert self.age_yr is not None
        tau_s = self.age_yr * YEAR_SECONDS
        return (-self.f[1] / tau_s, 0.0)

    @property
    def fdd_range(self) -> tuple[float, float]:
        """Effective second spin-down interval ``(fdd_lo, fdd_hi)`` in Hz/s^2 at ``f_hi``."""
        if self.fdd is not None:
            return self.fdd
        if self.braking_index is not None:
            fd_lo, fd_hi = self.fd_range
            fd_max = max(abs(fd_lo), abs(fd_hi))
            n_lo, n_hi = self.braking_index
            lo, hi = n_lo * fd_max * fd_max / self.f[1], n_hi * fd_max * fd_max / self.f[1]
            if self.braking_k_hi is not None and self.age_yr is not None:
                tau_s = self.age_yr * YEAR_SECONDS
                cap = self.braking_k_hi * self.f[1] / (tau_s * tau_s)
                lo, hi = min(lo, cap), min(hi, cap)
            if self.min_age_yr is not None:   # age-consistent region: |fd| / tau_a + fd^2 / f at f_hi
                ta = self.min_age_yr * YEAR_SECONDS
                cap = fd_max / ta + fd_max * fd_max / self.f[1]
                lo, hi = min(lo, cap), min(hi, cap)
            return (lo, hi)
        if self.age_yr is not None:
            tau_s = self.age_yr * YEAR_SECONDS
            return (0.0, self.k_hi * self.f[1] / (tau_s * tau_s))
        return (0.0, 0.0)

    @property
    def wander_delta(self) -> int:
        """Maximum spin-wandering step in bins per segment."""
        if isinstance(self.wander, tuple):
            return max(self.wander)
        return int(self.wander)

    def with_band(self, f_lo: float, f_hi: float) -> Target:
        """Return a copy of this target restricted to a different frequency band ``(f_lo, f_hi)``."""
        return Target(
            self.ra,
            self.dec,
            (float(f_lo), float(f_hi)),
            age_yr=self.age_yr,
            fd=self.fd,
            fdd=self.fdd,
            braking_index=self.braking_index,
            k_hi=self.k_hi,
            braking_k_hi=self.braking_k_hi,
            ref_time=self.ref_time,
            wander=self.wander,
            name=self.name,
            box_mode=self.box_mode,
            braking_region=self.braking_region,
            region=self.region,
            min_age_yr=self.min_age_yr if self.region is not None else None,
        )

    def to_box(self, ref_time: float | None = None) -> dict[str, Any]:
        """Convert to a ``vernier-plan/1`` ``box`` dictionary.

        Parameters
        ----------
        ref_time : float, optional
            Fallback GPS reference epoch used when ``self.ref_time`` is ``None``.
        """
        tref = self.ref_time if self.ref_time is not None else ref_time
        if tref is None:
            raise ValueError("ref_time is required when Target.ref_time is None")
        if self.age_yr is not None:
            tau_s = self.age_yr * YEAR_SECONDS
            fd_spec: dict[str, Any] = {"rule": "age", "tau_s": tau_s}
            if self.fdd is not None:
                fdd_spec: dict[str, Any] = {"rule": "range", "lo": self.fdd[0], "hi": self.fdd[1]}
            elif self.braking_index is not None:
                fdd_spec = {"rule": "braking", "n_lo": self.braking_index[0], "n_hi": self.braking_index[1]}
                if self.braking_k_hi is not None:
                    fdd_spec["k_hi"] = self.braking_k_hi
                if self.braking_region == "curved":
                    fdd_spec["region"] = "curved"
                if self.min_age_yr is not None:   # age-consistent region
                    fdd_spec["age_tau_s"] = self.min_age_yr * YEAR_SECONDS
            else:
                fdd_spec = {"rule": "age", "k_hi": self.k_hi, "tau_s": tau_s}
        else:
            assert self.fd is not None
            fd_spec = {"rule": "range", "lo": self.fd[0], "hi": self.fd[1]}
            if self.fdd is not None:
                fdd_spec = {"rule": "range", "lo": self.fdd[0], "hi": self.fdd[1]}
            elif self.braking_index is not None:
                fdd_spec = {"rule": "braking", "n_lo": self.braking_index[0], "n_hi": self.braking_index[1]}
                if self.braking_region == "curved":
                    fdd_spec["region"] = "curved"
            else:
                fdd_spec = {"rule": "range", "lo": 0.0, "hi": 0.0}
        return {
            "sky": {"ra": self.ra, "dec": self.dec},
            "ref_time_gps": float(tref),
            "f": [self.f[0], self.f[1]],
            "fd": fd_spec,
            "fdd": fdd_spec,
            "rect_at_fmax": "per_tile" if self.box_mode == "per_tile" else True,
            "pad": "R2",
        }

    def summary(self) -> str:
        """Return a concise human-readable description of the target."""
        title = f"Target({self.name})" if self.name else "Target"
        fd_lo, fd_hi = self.fd_range
        fdd_lo, fdd_hi = self.fdd_range
        age_str = f", age={self.age_yr:g} yr" if self.age_yr is not None else ""
        w_str = f", wander={self.wander}" if self.wander_delta > 0 else ""
        return (
            f"{title}: ra={self.ra:.4f} rad ({math.degrees(self.ra):.2f} deg), "
            f"dec={self.dec:.4f} rad ({math.degrees(self.dec):.2f} deg), "
            f"f=[{self.f[0]:g}, {self.f[1]:g}] Hz{age_str}, "
            f"fd=[{fd_lo:.3e}, {fd_hi:.3e}] Hz/s, "
            f"fdd=[{fdd_lo:.3e}, {fdd_hi:.3e}] Hz/s^2{w_str}"
        )
