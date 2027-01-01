# SPDX-License-Identifier: GPL-3.0-or-later
"""SFT-level CW signal injection (inject BEFORE whitening and line masking).

Vernier's default injector (``vn_x_inject_bandseries_host``, exec.c) adds the signal to the already whitened,
line-masked and resampled band series with a band-averaged amplitude. That is exact for ``noise="known"`` without line
masks (the Gaussian benchmark), but on real data it ignores the part of the signal that falls into zeroed (masked)
bins and the per-bin running-median whitening. This module instead adds the signal to the complex SFT bins themselves,
so the engine's prep (running median, masks, weights) treats it exactly like a real signal or a hardware injection.

Convention (checked against lalpulsar makefakedata SFTs of the T0 benchmark, tests/unit/test_sftinject.py):
    h_X(t) = Re[(C_a a_X(t) + C_b b_X(t)) exp(i Phi(tau_X(t)))],  tau_X(t) = t + delay_X(t)
    Phi(tau) = 2 pi [f dtau + fd dtau^2 / 2 + fdd dtau^3 / 6],  dtau = tau - ref_time
    C_a = (A_+ cos 2psi + i A_x sin 2psi) e^{i phi0},  C_b = (A_+ sin 2psi - i A_x cos 2psi) e^{i phi0}
    SFT bins: X_k = Delta t sum_j x(t_j) exp(-2 pi i j k / N)   (LAL normalisation, E|X_k|^2 = T S_n / 2)
The positive-frequency part (1/2) Z e^{i Phi} is sampled at N points per SFT (N >= 2 x the SFT band), heterodyned
and transformed with one FFT per SFT; the result is the periodic (Dirichlet) DFT of the band-limited signal, i.e. the
bins an SFT of the continuous signal has, to O((pi d / N)^2) in the near bins (d = distance in bins).
"""
from __future__ import annotations

import math
import os
from typing import Any, Mapping, Sequence

import numpy as np

from . import ephem as _ephem


def _coeffs(inj: Mapping[str, Any]) -> tuple[complex, complex]:
    h0 = float(inj["h0"])
    ci = float(inj.get("cosi", 0.0))
    psi = float(inj.get("psi", 0.0))
    phi0 = float(inj.get("phi0", 0.0))
    ap, ax = 0.5 * h0 * (1.0 + ci * ci), h0 * ci
    c2, s2 = math.cos(2.0 * psi), math.sin(2.0 * psi)
    e = complex(math.cos(phi0), math.sin(phi0))
    return complex(ap * c2, ax * s2) * e, complex(ap * s2, -ax * c2) * e


def _get(inj: Any, *names: str, default: float = 0.0) -> float:
    for n in names:
        if isinstance(inj, Mapping):
            if n in inj and inj[n] is not None:
                return float(inj[n])
        elif hasattr(inj, n) and getattr(inj, n) is not None:
            return float(getattr(inj, n))
    return float(default)


def _as_dict(inj: Any) -> dict[str, float]:
    return {
        "f": _get(inj, "f", "f0", "Freq"), "fd": _get(inj, "fd", "f1dot"), "fdd": _get(inj, "fdd", "f2dot"),
        "h0": _get(inj, "h0"), "cosi": _get(inj, "cosi"), "psi": _get(inj, "psi"), "phi0": _get(inj, "phi0"),
    }


def signal_sft_bins(
    t_start: np.ndarray,
    T_sft: float,
    k0: int,
    n_bins: int,
    timing: _ephem.TimingTable,
    injections: Sequence[Any],
    ref_time: float,
    *,
    oversample: float = 2.0,
    chunk: int = 256,
) -> np.ndarray:
    """Complex SFT bins ``k0 .. k0 + n_bins - 1`` (shape ``(n_sft, n_bins)``, complex128) of the sum of CW signals.

    ``timing`` is the detector's Vernier timing table (the same one the engine uses), ``injections`` a sequence of
    Injection objects or dicts with f, fd, fdd (at ``ref_time``), h0, cosi, psi, phi0.
    """
    ts = np.asarray(t_start, dtype=np.float64)
    n_sft = ts.size
    T = float(T_sft)
    out = np.zeros((n_sft, int(n_bins)), dtype=np.complex128)
    if n_sft == 0 or not injections:
        return out
    N = 1 << int(math.ceil(math.log2(max(16.0, oversample * (n_bins + 16)))))
    k_het = int(k0) + int(n_bins) // 2
    m_idx = (np.arange(int(n_bins)) + int(k0) - k_het) % N      # FFT index of each requested bin
    jj = np.arange(N, dtype=np.float64)
    het = np.exp(-2j * np.pi * (float(k_het % N) * jj / N))     # e^{-2 pi i k_het j / N}
    injs = [_as_dict(q) for q in injections]
    cf = [_coeffs(q) for q in injs]
    for c0 in range(0, n_sft, chunk):
        c1 = min(n_sft, c0 + chunk)
        t = ts[c0:c1, None] + jj[None, :] * (T / N)               # detector-frame sample times
        dl, _, a, b = _ephem.evaluate(timing, t.ravel())
        dl, a, b = dl.reshape(t.shape), a.reshape(t.shape), b.reshape(t.shape)
        dtau = (t - float(ref_time)) + dl
        g = np.zeros(t.shape, dtype=np.complex128)
        for q, (ca, cb) in zip(injs, cf):
            cyc = q["f"] * dtau + (0.5 * q["fd"]) * dtau * dtau + (q["fdd"] / 6.0) * dtau * dtau * dtau
            ph = 2.0 * np.pi * (cyc - np.floor(cyc))
            g += 0.5 * (ca * a + cb * b) * np.exp(1j * ph)
        g *= het[None, :]
        G = np.fft.fft(g, axis=1) * (T / N)
        out[c0:c1] = G[:, m_idx]
    return out


def inject_arrays(
    arrays: Mapping[str, Mapping[str, Any]],
    timings: Mapping[str, _ephem.TimingTable],
    injections: Sequence[Any],
    ref_time: float,
    **kw: Any,
) -> dict[str, dict[str, Any]]:
    """Copy of an ``{"H1": {"t_start", "bins", "T_sft", "k0"}, ...}`` array set with the signals added to the bins
    (complex64 out, as the engine reads them). The input arrays are not modified."""
    out: dict[str, dict[str, Any]] = {}
    for det, blk in arrays.items():
        b = dict(blk)
        bins = np.asarray(blk["bins"])
        sig = signal_sft_bins(np.asarray(blk["t_start"], np.float64), float(blk["T_sft"]), int(blk["k0"]),
                              bins.shape[1], timings[det], injections, ref_time, **kw)
        b["bins"] = (bins.astype(np.complex128) + sig).astype(np.complex64)
        out[det] = b
    return out


def read_band_arrays(
    sft_paths: Sequence[str],
    f_lo: float,
    f_hi: float,
    *,
    detectors: Sequence[str] | None = None,
    clip: bool = False,
) -> dict[str, dict[str, Any]]:
    """Raw complex64 SFT bins covering ``[f_lo, f_hi]`` (all SFTs, every detector) from LAL SFT v2/v3 files, as the
    ``{"H1": {"t_start", "bins", "T_sft", "k0"}, ...}`` array set that :func:`inject_arrays` and ``Data.from_arrays`` /
    ``lowlevel.Data`` (``source: arrays``) take. The bins are the stored values (no rescaling)."""
    from ._sft import scan_sft_files

    hdrs = scan_sft_files(list(sft_paths))
    by_det: dict[str, list] = {}
    for h in hdrs:
        by_det.setdefault(h.detector, []).append(h)
    out: dict[str, dict[str, Any]] = {}
    for det in (detectors or sorted(by_det)):
        hs = sorted(by_det[det], key=lambda h: h.t_start)
        T = hs[0].T_sft
        ka = int(math.floor(f_lo * T))
        kb = int(math.ceil(f_hi * T)) + 1
        if clip:   # restrict to the bins every SFT of this detector holds
            ka = max(ka, max(h.k0 for h in hs))
            kb = min(kb, min(h.k0 + h.n_bins for h in hs))
        bins = np.empty((len(hs), kb - ka), dtype=np.complex64)
        fhs: dict[str, Any] = {}
        try:
            for i, h in enumerate(hs):
                if h.k0 > ka or h.k0 + h.n_bins < kb or abs(h.T_sft - T) > 1e-9:
                    raise ValueError(f"SFT at {h.t_start} ({h.path}) does not cover [{f_lo}, {f_hi}] Hz")
                fh = fhs.get(h.path) or fhs.setdefault(h.path, open(h.path, "rb"))
                fh.seek(h.data_offset + 8 * (ka - h.k0))
                bins[i] = np.frombuffer(fh.read(8 * (kb - ka)), dtype="<c8")
        finally:
            for fh in fhs.values():
                fh.close()
        out[det] = {"t_start": np.array([h.t_start for h in hs]), "bins": bins, "T_sft": T, "k0": ka}
    return out


INJECT_METHODS = ("block", "sparse", "cupy")


def _default_method() -> str:
    m = os.environ.get("VERNIER_SFTINJECT_METHOD", "block").strip().lower() or "block"
    if m not in INJECT_METHODS:
        raise ValueError(f"VERNIER_SFTINJECT_METHOD must be one of {INJECT_METHODS}, got {m!r}")
    return m


class SFTInjector:
    """Fast SFT-level injector for many injections into one fixed array set (e.g. a real-data band).

    The detector timing (delay, a, b) is evaluated once on an N-point grid per SFT and reused. Each injection is then
    computed in a local window of +-``half`` bins around its own detector-frame track (heterodyned per SFT), so the cost
    does not grow with the band width. Power outside the window (sinc^2 tails beyond ``half`` bins) is
    ~2 / (pi^2 half) of the signal (5e-4 at half = 400) and is dropped; ``N`` must exceed 2 half + the track's
    in-SFT drift (checked).

    :meth:`inject` methods (keyword ``method`` or env ``VERNIER_SFTINJECT_METHOD``; all three give bit-identical bins):
      ``"block"`` (default): the per-injection formulas evaluated over blocks of ``rows_per_block`` SFTs, so the
          temporaries stay in cache, and added in place into one fp64 buffer, injection by injection. ~3-8x faster than
          ``"sparse"`` and about half its peak memory (no per-injection (rows, cols, values) lists).
      ``"sparse"``: the original path (:meth:`sparse` lists for all injections, then one fancy-indexed add each).
      ``"cupy"`` (optional, needs cupy + CUDA): the same arithmetic on the GPU, one detector at a time; every device
          array is released before :meth:`inject` returns (peak ~ 2.5 x the detector's bins in fp64 + 4 n_sft N fp64).
    """

    def __init__(self, arrays: Mapping[str, Mapping[str, Any]], timings: Mapping[str, _ephem.TimingTable],
                 ref_time: float, *, half: int = 400, N: int = 1024, rows_per_block: int = 64):
        if N < 2 * half + 16:
            raise ValueError("N must be >= 2 * half + 16")
        if int(rows_per_block) < 1:
            raise ValueError("rows_per_block must be >= 1")
        self.arrays, self.ref, self.half, self.N = arrays, float(ref_time), int(half), int(N)
        self.rows_per_block = int(rows_per_block)
        self.grid = {}
        jj = np.arange(self.N, dtype=np.float64)
        for det, blk in arrays.items():
            ts = np.asarray(blk["t_start"], np.float64)
            T = float(blk["T_sft"])
            t = ts[:, None] + jj[None, :] * (T / self.N)
            dl, _, a, b = _ephem.evaluate(timings[det], t.ravel())
            dtau = (t - self.ref) + dl.reshape(t.shape)
            mid = ts + 0.5 * T
            _, ddl_mid, _, _ = _ephem.evaluate(timings[det], mid)
            self.grid[det] = (dtau, a.reshape(t.shape), b.reshape(t.shape), mid + _ephem.evaluate(timings[det], mid)[0]
                              - self.ref, 1.0 + ddl_mid, T)

    def signal(self, det: str, injections: Sequence[Any]) -> np.ndarray:
        """Signal bins (complex128, same shape as the detector's array block) of the summed injections."""
        blk = self.arrays[det]
        out = np.zeros((np.asarray(blk["bins"]).shape[0], np.asarray(blk["bins"]).shape[1]), dtype=np.complex128)
        for r, c, v in self.sparse(det, injections):
            np.add.at(out, (r, c), v)
        return out

    def sparse(self, det: str, injections: Sequence[Any]):
        """Per injection (rows, cols, values): the signal bins inside the detector's array block."""
        blk = self.arrays[det]
        k0, nb = int(blk["k0"]), int(np.asarray(blk["bins"]).shape[1])
        dtau, a, b, dtau_mid, tdot, T = self.grid[det]
        n_sft, N, W = dtau.shape[0], self.N, self.half
        res = []
        jj = np.arange(N, dtype=np.float64)
        m = np.arange(-W, W + 1)
        rows = np.arange(n_sft)[:, None]
        for q in injections:
            q = _as_dict(q)
            ca, cb = _coeffs(q)
            f_mid = (q["f"] + q["fd"] * dtau_mid + 0.5 * q["fdd"] * dtau_mid ** 2) * tdot
            k_het = np.rint(f_mid * T).astype(np.int64)
            cyc = q["f"] * dtau + (0.5 * q["fd"]) * dtau * dtau + (q["fdd"] / 6.0) * dtau * dtau * dtau
            cyc -= (k_het % N)[:, None] * jj[None, :] / N
            g = 0.5 * (ca * a + cb * b) * np.exp(2j * np.pi * (cyc - np.floor(cyc)))
            G = np.fft.fft(g, axis=1) * (T / N)
            cols = (k_het[:, None] + m[None, :]) - k0
            ok = (cols >= 0) & (cols < nb)
            vals = G[:, m % N]
            res.append((np.broadcast_to(rows, cols.shape)[ok], cols[ok], vals[ok]))
        return res

    def inject(self, injections: Sequence[Any], sparse: dict | None = None, *,
               method: str | None = None) -> dict[str, dict[str, Any]]:
        """Copy of the array set with the injections added (complex64 bins; the sum is formed in fp64 per touched bin,
        in injection order). ``sparse`` = {det: self.sparse(det, injections)} reuses signals already computed (implies
        ``method="sparse"``). ``method``: ``"block"`` (default), ``"sparse"`` or ``"cupy"``; default from env
        ``VERNIER_SFTINJECT_METHOD``. All methods give bit-identical bins."""
        m = "sparse" if sparse is not None else (method.lower() if method else _default_method())
        if m == "block":
            return self._inject_block(injections)
        if m == "sparse":
            return self._inject_sparse(injections, sparse)
        if m == "cupy":
            return self._inject_cupy(injections)
        raise ValueError(f"method must be one of {INJECT_METHODS}, got {method!r}")

    def _inject_sparse(self, injections, sparse=None):
        out = {}
        for det, blk in self.arrays.items():
            b = dict(blk)
            bins = np.array(blk["bins"], dtype=np.complex64, copy=True)
            parts = sparse[det] if sparse is not None else self.sparse(det, injections)
            parts = [q for q in parts if q[1].size]
            if parts:
                # (row, col) pairs are unique within one injection, so a fancy-indexed += per injection is exact;
                # the sum is formed in fp64 over the touched column range and rounded to complex64 once
                c0 = min(int(c.min()) for _, c, _ in parts)
                c1 = max(int(c.max()) for _, c, _ in parts) + 1
                buf = bins[:, c0:c1].astype(np.complex128)
                for r, c, v in parts:
                    buf[r, c - c0] += v
                bins[:, c0:c1] = buf.astype(np.complex64)
            b["bins"] = bins
            out[det] = b
        return out

    def _tracks(self, det, injections):
        """Per injection: (q, ca, cb, k_het per SFT, first and last touched column) - cheap (mid-SFT values only)."""
        blk = self.arrays[det]
        k0, nb = int(blk["k0"]), int(np.asarray(blk["bins"]).shape[1])
        _, _, _, dtau_mid, tdot, T = self.grid[det]
        W = self.half
        tr = []
        for q in injections:
            q = _as_dict(q)
            ca, cb = _coeffs(q)
            f_mid = (q["f"] + q["fd"] * dtau_mid + 0.5 * q["fdd"] * dtau_mid ** 2) * tdot
            k_het = np.rint(f_mid * T).astype(np.int64)
            if k_het.size == 0:
                continue
            lo, hi = int(k_het.min()) - W - k0, int(k_het.max()) + W - k0
            if hi < 0 or lo >= nb:
                continue                         # window entirely outside the block: no bin touched
            tr.append((q, ca, cb, k_het, max(lo, 0), min(hi, nb - 1)))
        return tr

    def _inject_block(self, injections):
        """Same per-element formulas and evaluation order as :meth:`sparse`, evaluated over blocks of SFT rows and added
        in place into the fp64 buffer injection by injection (the order :meth:`_inject_sparse` uses) -> identical bins."""
        out = {}
        N, W, B = self.N, self.half, self.rows_per_block
        jj = np.arange(N, dtype=np.float64)
        m = np.arange(-W, W + 1)
        mN = m % N
        for det, blk in self.arrays.items():
            b = dict(blk)
            bins = np.array(blk["bins"], dtype=np.complex64, copy=True)
            tr = self._tracks(det, injections)
            if tr:
                k0, nb = int(blk["k0"]), bins.shape[1]
                dtau_all, a_all, b_all, _, _, T = self.grid[det]
                n_sft = dtau_all.shape[0]
                c0 = min(t[4] for t in tr)
                c1 = max(t[5] for t in tr) + 1
                buf = bins[:, c0:c1].astype(np.complex128)
                for q, ca, cb, k_het_all, _, _ in tr:
                    for i0 in range(0, n_sft, B):
                        i1 = min(n_sft, i0 + B)
                        k_het = k_het_all[i0:i1]
                        cols = (k_het[:, None] + m[None, :]) - k0
                        ok = (cols >= 0) & (cols < nb)
                        if not ok.any():
                            continue
                        dtau, a, bb = dtau_all[i0:i1], a_all[i0:i1], b_all[i0:i1]
                        cyc = q["f"] * dtau + (0.5 * q["fd"]) * dtau * dtau + (q["fdd"] / 6.0) * dtau * dtau * dtau
                        cyc -= (k_het % N)[:, None] * jj[None, :] / N
                        g = 0.5 * (ca * a + cb * bb) * np.exp(2j * np.pi * (cyc - np.floor(cyc)))
                        G = np.fft.fft(g, axis=1) * (T / N)
                        rows = np.broadcast_to(np.arange(i0, i1)[:, None], cols.shape)
                        buf[rows[ok], cols[ok] - c0] += G[:, mN][ok]
                bins[:, c0:c1] = buf.astype(np.complex64)
            b["bins"] = bins
            out[det] = b
        return out

    def _inject_cupy(self, injections):
        """GPU variant of :meth:`_inject_block` (whole detector at once, cupy fp64). Device memory is transient: the grids
        and the fp64 buffer are uploaded per detector and the cupy memory pool is freed before returning."""
        try:
            import cupy as cp
        except ImportError as e:   # pragma: no cover - environment dependent
            raise RuntimeError("SFTInjector method 'cupy' needs the cupy package and a CUDA device") from e
        try:
            return self._inject_cupy_body(cp, injections)    # every device array is local to the body
        finally:
            try:
                cp.get_default_memory_pool().free_all_blocks()
                cp.get_default_pinned_memory_pool().free_all_blocks()
            except Exception:   # pragma: no cover
                pass

    def _inject_cupy_body(self, cp, injections):
        N, W = self.N, self.half
        out = {}
        m_g = cp.asarray(np.arange(-W, W + 1))
        mN = m_g % N
        jj = cp.arange(N, dtype=cp.float64)
        for det, blk in self.arrays.items():
            b = dict(blk)
            bins = np.array(blk["bins"], dtype=np.complex64, copy=True)
            tr = self._tracks(det, injections)
            if tr:
                k0, nb = int(blk["k0"]), bins.shape[1]
                dtau_h, a_h, b_h, _, _, T = self.grid[det]
                n_sft = dtau_h.shape[0]
                c0 = min(t[4] for t in tr)
                c1 = max(t[5] for t in tr) + 1
                dtau, a, bb = cp.asarray(dtau_h), cp.asarray(a_h), cp.asarray(b_h)
                buf = cp.asarray(bins[:, c0:c1]).astype(cp.complex128)
                rows = cp.broadcast_to(cp.arange(n_sft)[:, None], (n_sft, 2 * W + 1))
                for q, ca, cb, k_het, _, _ in tr:
                    cyc = q["f"] * dtau + (0.5 * q["fd"]) * dtau * dtau + (q["fdd"] / 6.0) * dtau * dtau * dtau
                    cyc -= cp.asarray(k_het % N)[:, None] * jj[None, :] / N
                    g = 0.5 * (ca * a + cb * bb) * cp.exp(2j * cp.pi * (cyc - cp.floor(cyc)))
                    del cyc
                    G = cp.fft.fft(g, axis=1) * (T / N)
                    del g
                    cols = cp.asarray(k_het)[:, None] + m_g[None, :] - k0
                    ok = (cols >= 0) & (cols < nb)
                    buf[rows[ok], cols[ok] - c0] += G[:, mN][ok]
                    del G, cols, ok
                bins[:, c0:c1] = cp.asnumpy(buf.astype(cp.complex64))
                del dtau, a, bb, buf, rows
            b["bins"] = bins
            out[det] = b
        return out
