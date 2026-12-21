# SPDX-License-Identifier: GPL-3.0-or-later
"""Timing tables for the barycentring pass.

A timing table maps detector time to the solar-system barycentre (SSB) for one detector and one sky position, on a
regular grid of detector times (default 60 s), all fp64 (prec.h R1):

    delay[i]  = t_SSB(t_i) - t_i          [s]      (Roemer + Shapiro + Einstein, LAL SSBPREC_RELATIVISTICOPT)
    ddelay[i] = d delay / dt at t_i               (= LAL Tdot - 1)
    a[i], b[i] = antenna pattern functions at t_i (LAL ComputeAMCoeffs, unweighted)
    t_i = t0_gps + i dt

It is the C struct `vn_timing_table` (include/vernier.h). The engine never calls LAL: tables are made here with
lalpulsar when it is installed, or loaded from a stored file (`vernier-timing/1` npz, written by `save`).

Interpolation (identical in C, src/prep/timing.c, and here, `evaluate`): cubic Hermite for the delay (values and
derivatives at the nodes; error ~ h^4/384 max|delay''''|, about 1e-14 s at h = 60 s and 1e-10 s at h = 600 s),
Catmull-Rom cubics for a and b, and the derivative of the Hermite cubic for ddelay.
Checked against LAL at off-grid times by `check_against_lal` (requirement: < 1 us; measured ~1e-9 s, see
See docs/data.md for the timing table format.
"""
from __future__ import annotations

import os
from dataclasses import dataclass, field

import numpy as np

SCHEMA = "vernier-timing/1"


@dataclass
class TimingTable:
    detector: str
    alpha: float            # right ascension [rad]
    delta: float            # declination [rad]
    t0_gps: float
    dt: float
    delay: np.ndarray       # fp64 [n]
    ddelay: np.ndarray      # fp64 [n]
    a: np.ndarray           # fp64 [n]
    b: np.ndarray           # fp64 [n]
    meta: dict = field(default_factory=dict)

    @property
    def n(self) -> int:
        return int(self.delay.size)

    @property
    def t_end(self) -> float:
        return self.t0_gps + (self.n - 1) * self.dt

    def as_arrays(self):
        """Contiguous fp64 arrays in C order (for ctypes / cffi)."""
        return tuple(np.ascontiguousarray(x, dtype=np.float64) for x in (self.delay, self.ddelay, self.a, self.b))


# ---------------------------------------------------------------------------------------------------------------------
# LAL (optional)
# ---------------------------------------------------------------------------------------------------------------------
def have_lal() -> bool:
    import importlib.util
    try:
        return (
            importlib.util.find_spec("lal") is not None
            and importlib.util.find_spec("lalpulsar") is not None
        )
    except Exception:
        return False


def _ephem_dir():
    try:
        import solar_system_ephemerides as sse
        return os.path.join(os.path.dirname(sse.__file__), "ephemerides")
    except Exception:
        return None


_EDAT = {}


def _edat(ephem="DE405"):
    import lalpulsar
    if ephem not in _EDAT:
        d = _ephem_dir()
        if d is None:
            raise RuntimeError("solar_system_ephemerides not found (needed by lalpulsar.InitBarycenter)")
        _EDAT[ephem] = lalpulsar.InitBarycenter(os.path.join(d, "earth", f"earth00-40-{ephem}.dat.gz"),
                                                os.path.join(d, "sun", f"sun00-40-{ephem}.dat.gz"))
    return _EDAT[ephem]


def _gps(t):
    import lal
    s = int(np.floor(t))
    ns = int(round((t - s) * 1e9))
    if ns >= 1000000000:
        s, ns = s + 1, ns - 1000000000
    return lal.LIGOTimeGPS(s, ns)


def lal_at(detector, alpha, delta, times, ephem="DE405", ssbprec="RELATIVISTICOPT"):
    """LAL's delay, ddelay, a, b at arbitrary detector times (fp64 GPS, ns resolution). Reference for the tables."""
    import lal
    import lalpulsar
    times = np.asarray(times, dtype=np.float64)
    n = times.size
    edat = _edat(ephem)
    ifo = lalpulsar.MultiLALDetector()
    lalpulsar.ParseMultiLALDetector(ifo, [detector])
    mts = lalpulsar.MakeMultiTimestamps(_gps(float(np.floor(times.min()))), float(n), 1.0, 0, 1)
    for i in range(n):
        mts.data[0].data[i] = _gps(float(times[i]))
    mds = lalpulsar.GetMultiDetectorStates(mts, ifo, edat, 0)
    sky = lal.SkyPosition()
    sky.longitude, sky.latitude, sky.system = float(alpha), float(delta), lal.COORDINATESYSTEM_EQUATORIAL
    tref = float(np.floor(times.min()))
    prec = getattr(lalpulsar, "SSBPREC_" + ssbprec)
    ssb = lalpulsar.GetMultiSSBtimes(mds, sky, _gps(tref), prec)
    DT = np.array(ssb.data[0].DeltaT.data, dtype=np.float64)
    Tdot = np.array(ssb.data[0].Tdot.data, dtype=np.float64)
    am = lalpulsar.ComputeMultiAMCoeffs(mds, None, sky)
    a = np.array(am.data[0].a.data, dtype=np.float64)
    b = np.array(am.data[0].b.data, dtype=np.float64)
    delay = DT - (times - tref)
    return delay, Tdot - 1.0, a, b


def lal_timing_table(detector, alpha, delta, t0_gps, t1_gps, dt=60.0, ephem="DE405", ssbprec="RELATIVISTICOPT",
                     margin=None):
    """Timing table covering [t0_gps, t1_gps] (plus `margin` nodes each side, default 2) made with lalpulsar."""
    margin = 2 if margin is None else int(margin)
    n = int(np.ceil((t1_gps - t0_gps) / dt)) + 1 + 2 * margin
    tstart = float(t0_gps) - margin * dt
    times = tstart + dt * np.arange(n)
    delay, ddelay, a, b = lal_at(detector, alpha, delta, times, ephem, ssbprec)
    import lalpulsar
    meta = dict(source="lalpulsar", lalpulsar_version=getattr(lalpulsar, "__version__", "?"), ephem=ephem,
                ssbprec=ssbprec)
    return TimingTable(detector, float(alpha), float(delta), tstart, float(dt), delay, ddelay, a, b, meta)


# ---------------------------------------------------------------------------------------------------------------------
# Interpolation (bit-for-bit the formulas of src/prep/timing.c)
# ---------------------------------------------------------------------------------------------------------------------
def evaluate(tab: TimingTable, t):
    """(delay, ddelay, a, b) at detector times t by the engine's interpolation rules."""
    t = np.asarray(t, dtype=np.float64)
    x = (t - tab.t0_gps) / tab.dt
    i = np.clip(np.floor(x).astype(np.int64), 0, tab.n - 2)
    u = x - i
    h = tab.dt
    d0, d1 = tab.delay[i], tab.delay[i + 1]
    m0, m1 = tab.ddelay[i] * h, tab.ddelay[i + 1] * h
    u2, u3 = u * u, u * u * u
    delay = (2 * u3 - 3 * u2 + 1) * d0 + (u3 - 2 * u2 + u) * m0 + (-2 * u3 + 3 * u2) * d1 + (u3 - u2) * m1
    ddelay = ((6 * u2 - 6 * u) * d0 + (3 * u2 - 4 * u + 1) * m0 + (-6 * u2 + 6 * u) * d1 + (3 * u2 - 2 * u) * m1) / h

    def cr(y):
        im1 = np.clip(i - 1, 0, tab.n - 1)
        ip2 = np.clip(i + 2, 0, tab.n - 1)
        p0, p1, p2, p3 = y[im1], y[i], y[i + 1], y[ip2]
        return p1 + 0.5 * u * (p2 - p0 + u * (2 * p0 - 5 * p1 + 4 * p2 - p3 + u * (3 * (p1 - p2) + p3 - p0)))
    return delay, ddelay, cr(tab.a), cr(tab.b)


def check_against_lal(tab: TimingTable, n=2000, seed=1):
    """Max errors of `evaluate` against LAL at random off-grid times inside the table (needs lalpulsar)."""
    rng = np.random.default_rng(seed)
    t = tab.t0_gps + tab.dt + rng.uniform(0, (tab.n - 3) * tab.dt, n)
    t = np.floor(t) + np.round((t - np.floor(t)) * 8) / 8   # exact in binary fp64 and in GPS ns
    ref = lal_at(tab.detector, tab.alpha, tab.delta, t, tab.meta.get("ephem", "DE405"),
                 tab.meta.get("ssbprec", "RELATIVISTICOPT"))
    got = evaluate(tab, t)
    names = ("delay_s", "ddelay", "a", "b")
    return {k: float(np.max(np.abs(g - r))) for k, g, r in zip(names, got, ref)}


# ---------------------------------------------------------------------------------------------------------------------
# Storage
# ---------------------------------------------------------------------------------------------------------------------
def save(path, tables):
    """Write tables to one npz file (schema vernier-timing/1); keys <i>_<field>."""
    out = {"schema": np.array(SCHEMA), "n_tables": np.array(len(tables))}
    for k, t in enumerate(tables):
        out[f"{k}_detector"] = np.array(t.detector)
        for f in ("alpha", "delta", "t0_gps", "dt"):
            out[f"{k}_{f}"] = np.array(getattr(t, f), dtype=np.float64)
        for f in ("delay", "ddelay", "a", "b"):
            out[f"{k}_{f}"] = np.asarray(getattr(t, f), dtype=np.float64)
        out[f"{k}_meta"] = np.array(repr(sorted(t.meta.items())))
    np.savez_compressed(path, **out)


def load(path):
    z = np.load(path, allow_pickle=False)
    if str(z["schema"]) != SCHEMA:
        raise ValueError(f"{path}: not a {SCHEMA} file")
    tabs = []
    for k in range(int(z["n_tables"])):
        import ast
        meta = dict(ast.literal_eval(str(z[f"{k}_meta"])))
        tabs.append(TimingTable(str(z[f"{k}_detector"]), float(z[f"{k}_alpha"]), float(z[f"{k}_delta"]),
                                float(z[f"{k}_t0_gps"]), float(z[f"{k}_dt"]), z[f"{k}_delay"], z[f"{k}_ddelay"],
                                z[f"{k}_a"], z[f"{k}_b"], meta))
    return tabs


def find(tables, detector, alpha, delta, tol=1e-9):
    for t in tables:
        if t.detector == detector and abs(t.alpha - alpha) < tol and abs(t.delta - delta) < tol:
            return t
    raise KeyError(f"no timing table for {detector} at ({alpha}, {delta})")


# ---------------------------------------------------------------------------------------------------------------------
# Data-layout hash (twin of vn_data_layout_sha256, src/prep/data.c)
# ---------------------------------------------------------------------------------------------------------------------
def data_layout_sha256(detectors, noise="known", masks=()):
    """SHA-256 of the data layout the certificate is for (vernier-data-layout/1), equal to the C library's.

    detectors: list of dicts with keys name ("H1"), T_sft, t_start (GPS seconds, array), and either sqrt_sn (per-SFT
    floors, array) or sqrt_sn_known (float, used when noise == "known"). masks: tuples (det, f_lo, f_hi, t_lo, t_hi).
    """
    import hashlib
    import struct
    h = hashlib.sha256(b"vernier-data-layout/1\n")
    for d in detectors:
        ts = np.asarray(d["t_start"], dtype=np.float64)
        h.update(("det %.2s tsft %.17g nsft %d noise %s\n" % (d["name"], float(d["T_sft"]), ts.size, noise)).encode())
        h.update(np.floor(ts * 1e9 + 0.5).astype("<i8").tobytes())   # C llround (times are positive)
        if d.get("sqrt_sn") is not None:
            h.update(np.asarray(d["sqrt_sn"], dtype="<f8").tobytes())
        elif noise == "known":
            h.update(struct.pack("<d", float(d["sqrt_sn_known"])))
    for m in masks:
        h.update(("mask %d %.17g %.17g %.17g %.17g\n" % (int(m[0]), *map(float, m[1:]))).encode())
    return h.hexdigest()


# ---------------------------------------------------------------------------------------------------------------------
# Data-set description (vernier-data/1, docs/DATA_FORMAT.md) -> dict for vernier.lowlevel.Data
# ---------------------------------------------------------------------------------------------------------------------
DATA_SCHEMA = "vernier-data/1"


def load_data_description(desc, sky, base_dir=None):
    """Resolve a vernier-data/1 description (dict or path to JSON) for the plan's sky (alpha, delta) [rad].

    Returns the dict accepted by vernier.lowlevel.Data, plus "detectors" (order = detector index X) and
    "layout_sha256" (= vn_data_layout_sha256 of the opened data set). Timing tables come from the description's
    vernier-timing/1 file (matched by detector and sky) or from lalpulsar ("timing": {"lal": {...}}).
    """
    import json
    from pathlib import Path
    if not isinstance(desc, dict):
        p = Path(desc)
        base_dir = base_dir or p.parent
        desc = json.loads(p.read_text())
    base = Path(base_dir or ".")
    if desc.get("schema") != DATA_SCHEMA:
        raise ValueError(f"data description: schema must be {DATA_SCHEMA}")
    dets = list(desc["detectors"])
    rel = lambda q: str(q if Path(q).is_absolute() else base / q)  # noqa: E731
    out = {"detectors": dets, "n_det": len(dets)}
    noise = desc.get("noise", {"kind": "known", "sqrt_sn": [1.0] * len(dets)})
    out["noise"] = noise["kind"]
    out["sqrt_sn_known"] = [float(x) for x in noise.get("sqrt_sn", [0.0] * len(dets))]
    alpha, delta = float(sky[0]), float(sky[1])
    layout = []
    if desc["source"] == "sft_files":
        out["source"] = "sft_files"
        out["sft_paths"] = [rel(q) for q in desc["sft_paths"]]
        t_span = None
        layout = None   # needs the SFT headers: computed by the C library (vn_data_layout_sha256)
    elif desc["source"] == "npz":
        z = np.load(rel(desc["npz"]))
        T = float(z["Tsft"]) if "Tsft" in z.files else 1.0 / float(z["df"])
        k0 = int(z["k0"]) if "k0" in z.files else int(round(float(z["f0"]) * T))
        out["source"] = "arrays"
        out["arrays"] = [dict(detector=d, T_sft=T, k0=k0, t_start=np.asarray(z["ts_" + d], dtype=np.float64),
                              bins=np.asarray(z["X_" + d], dtype=np.complex64)) for d in dets]
        ts_all = np.concatenate([a["t_start"] for a in out["arrays"]])
        t_span = (float(ts_all.min()), float(ts_all.max()) + T)
        for a, s in zip(out["arrays"], out["sqrt_sn_known"]):
            layout.append(dict(name=a["detector"], T_sft=T, t_start=a["t_start"], sqrt_sn_known=s))
    else:
        raise ValueError("data description: source must be 'sft_files' or 'npz'")
    tim = desc.get("timing", {})
    if "file" in tim:
        tabs = load(rel(tim["file"]))
        chosen = [find(tabs, d, alpha, delta, tol=float(tim.get("sky_tol", 1e-9))) for d in dets]
    elif "lal" in tim:
        if t_span is None:
            t_span = tuple(tim["lal"]["span_gps"])
        chosen = [lal_timing_table(d, alpha, delta, t_span[0] - 1000.0, t_span[1] + 1000.0,
                                   dt=float(tim["lal"].get("dt", 60.0)), ephem=tim["lal"].get("ephem", "DE405"))
                  for d in dets]
    else:
        raise ValueError("data description: timing needs 'file' or 'lal'")
    out["timing"] = [dict(t0_gps=t.t0_gps, dt=t.dt, delay=t.delay, ddelay=t.ddelay, a=t.a, b=t.b) for t in chosen]
    masks = []
    for m in desc.get("masks", []):
        X = dets.index(m["det"]) if isinstance(m["det"], str) else int(m["det"])
        masks.append(dict(det=X, f_lo=float(m["f_lo"]), f_hi=float(m["f_hi"]), t_lo=float(m.get("t_lo", 0.0)),
                          t_hi=float(m.get("t_hi", 0.0))))
    out["masks"] = masks
    out["layout_sha256"] = None if layout is None else data_layout_sha256(
        layout, out["noise"], [(m["det"], m["f_lo"], m["f_hi"], m["t_lo"], m["t_hi"]) for m in masks])
    return out
