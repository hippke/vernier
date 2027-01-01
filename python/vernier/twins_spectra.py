# SPDX-License-Identifier: GPL-3.0-or-later
"""Model twins for all seven coherent spectra providers.

Registers twins in `vernier.twins.REGISTRY` for:
    fft_seg, dib, h4, sc_a, fstat_seg, zoom, coh_span

Each twin matches its C kernel (`src/spectra/*.c`) in:
  - exact unit counts (`fft_call` + size classes, `sc_tap`, `demod_sample`, `fstat_bin`, `zoom_sample`),
  - exact null tail (`chi2` with VN_THRESH_GUARD = 1e-6; float and 160-bit arb ball modes),
  - signal capture and per-segment miss law (N1 Lemma FI, N2 Theorem SC-A, N1 Theorem DZ, F-stat demodulation),
  - peak arena memory bytes (`vn_segspectra` allocations).
"""
import math
import numpy as np
from scipy import stats

from .prices import FFT_MAXLOG2, FFT_RADICES, fft_class_size
from .twins import Twin, register

try:
    import flint as _flint
except ImportError:  # pragma: no cover
    _flint = None

VN_THRESH_GUARD = 1.0e-6
VN_ALIGN = 64
VN_ROW_PAD_FLOATS = 16

# Exact Lipschitz constants from N2 Theorem SC-A item 3 (unit-norm time-domain window on [-1/2, 1/2])
SC_A_LX = math.pi / math.sqrt(3.0)
SC_A_LY = math.pi / math.sqrt(180.0)


def _round_up(n, m):
    return ((n + m - 1) // m) * m


def fft_class(n):
    """Exact mirror of C `vn_fft_class(n)` (r * 2^m with r in {1, 3, 5, 9})."""
    n = int(n)
    if n < 1:
        return -1
    m = 0
    while (n & 1) == 0:
        n >>= 1
        m += 1
    if m >= FFT_MAXLOG2:
        return -1
    for r_idx, r in enumerate(FFT_RADICES):
        if n == r:
            return r_idx * FFT_MAXLOG2 + m
    return -1


def fft_next_size(target):
    """Exact mirror of C `vn_fft_next_size(target)`: preserves valid classes, else prefers {1, 3, 5}*2^m."""
    target = int(target)
    if target <= 1:
        return 1
    if fft_class(target) >= 0:
        return target
    best5 = None
    best9 = None
    for cls in range(len(FFT_RADICES) * FFT_MAXLOG2):
        sz = fft_class_size(cls)
        if sz >= target:
            if cls < 3 * FFT_MAXLOG2:
                if best5 is None or sz < best5:
                    best5 = sz
            else:
                if best9 is None or sz < best9:
                    best9 = sz
    if best5 is not None:
        return best5
    if best9 is not None:
        return best9
    raise ValueError(f"FFT target {target} exceeds VN_FFT_MAXLOG2")


def spectra_fft_size(spec, fs):
    """Exact mirror of C `vn_spectra_fft_size(spec, tile, fs)` (ABI 2 B4)."""
    kind = spec["kind"]
    T_seg = float(spec["T_seg"])
    P = int(spec["P"])
    n_seg_samp = max(1, int(round(T_seg * float(fs))))
    if kind in ("dib", "h4", "sc_a"):
        return fft_next_size(max(2, n_seg_samp))
    return fft_next_size(n_seg_samp * P)


def _chi2_sf(x, dof, exact=False):
    """P(chi2_dof >= x * (1 - VN_THRESH_GUARD)). Returns float or flint.arb ball when exact=True."""
    if x <= 0.0:
        return _flint.arb(1) if (exact and _flint is not None) else 1.0
    if exact and _flint is not None:
        with _flint.ctx.workprec(160):
            xg = _flint.arb(x) * (_flint.arb(1) - _flint.arb(VN_THRESH_GUARD))
            z = xg / _flint.arb(2)
            s = _flint.arb(dof) / _flint.arb(2)
            return z.gamma_upper(s, regularized=1)
    xg = float(x) * (1.0 - VN_THRESH_GUARD)
    return float(stats.chi2.sf(xg, dof))


def _ncx2_cdf(x, dof, lam, exact=False):
    """P(ncx2_dof(lam) < x * (1 - VN_THRESH_GUARD)) via scipy (float) or Poisson-series arb (exact)."""
    if x <= 0.0:
        return _flint.arb(0) if (exact and _flint is not None) else 0.0
    if exact and _flint is not None:
        with _flint.ctx.workprec(160):
            xg = _flint.arb(x) * (_flint.arb(1) - _flint.arb(VN_THRESH_GUARD))
            z = xg / _flint.arb(2)
            half_lam = _flint.arb(lam) / _flint.arb(2)
            if lam <= 0.0:
                return _flint.arb(1) - z.gamma_upper(_flint.arb(dof) / _flint.arb(2), regularized=1)
            # Poisson mixture: F(x) = sum_{k=0}^inf e^{-lam/2} (lam/2)^k / k! * P(dof/2 + k, z)
            # Truncate once remaining Poisson tail < 1e-35 and enclose remainder in [0, tail].
            exp_m = (-half_lam).exp()
            w = exp_m
            w_sum = _flint.arb(0)
            cdf = _flint.arb(0)
            k_max = max(80, int(lam + 15.0 * math.sqrt(max(lam, 1.0))) + 40)
            for k in range(k_max):
                s = _flint.arb(dof) / _flint.arb(2) + _flint.arb(k)
                p_k = _flint.arb(1) - z.gamma_upper(s, regularized=1)
                cdf += w * p_k
                w_sum += w
                tail = _flint.arb(1) - w_sum
                if float(tail.upper()) < 1e-35:
                    break
                w = w * half_lam / _flint.arb(k + 1)
            tail = max(_flint.arb(0), _flint.arb(1) - w_sum)
            # True CDF lies in [cdf, cdf + tail]; wrap as an arb ball.
            return cdf + tail * _flint.arb(0.5, 0.5)
    xg = float(x) * (1.0 - VN_THRESH_GUARD)
    return float(stats.ncx2.cdf(xg, dof, lam))


def _pop_g(c):
    """Population orientation factor g(c) = ((1 + c^2)^2 / 4 + c^2) / 0.8."""
    c2 = c * c
    return (0.25 * (1.0 + c2) ** 2 + c2) / 0.8


def sc_a_r_rule(y_c, sc_R=0, w_y=0.0):
    """Half-width R_c matching src/spectra/sc_a.c (spectra_internal.h vn__sc_a_auto_R).

    w_y: column width x T_eff^2. The y_c = 0 column takes its neighbours' R, ceil(w_y / 2) + 1 (it was
    R = 0, 2-tap interbinning half bins, ~4.5 % less power and not covered by the N2 certificate model)."""
    if sc_R > 0:
        return int(sc_R)
    if abs(y_c) < 1e-12:
        return int(math.ceil(0.5 * abs(w_y))) + 1
    return max(1, int(math.ceil(0.5 * abs(y_c))) + 1)


def sc_a_taps(N, fd, R, dt=1.0):
    """Exact discrete symmetric SC-A taps g[0..R], h[0..R] (unit norm, g[0] and h[0] real >= 0)."""
    j = np.arange(N, dtype=np.float64)
    tj = (j - 0.5 * N) * dt
    c = np.exp(-1j * np.pi * fd * tj * tj)
    C = np.fft.fft(c) / N
    g = np.array([(C[m % N] + C[(-m) % N]) * 0.5 for m in range(R + 1)], dtype=np.complex128)
    ng = abs(g[0]) ** 2 + 2.0 * np.sum(np.abs(g[1:]) ** 2)
    g /= math.sqrt(ng)
    if abs(g[0]) > 1e-15:
        g *= np.conj(g[0]) / abs(g[0])
    Hc = np.fft.fft(c * np.exp(-1j * np.pi * j / N)) / N
    h = np.array([(Hc[m % N] - Hc[(-1 - m) % N]) * 0.5 for m in range(R + 1)], dtype=np.complex128)
    nh = 2.0 * np.sum(np.abs(h) ** 2)
    h /= math.sqrt(nh)
    if abs(h[0]) > 1e-15:
        h *= np.conj(h[0]) / abs(h[0])
    return g, h


def sc_a_windows(N, g, h):
    """Time-domain equivalent windows Wb(j), Wh(j) of integer-bin and half-bin SC-A filters."""
    j = np.arange(N, dtype=np.float64)
    R = len(g) - 1
    Wb = np.full(N, g[0], dtype=np.complex128)
    for m in range(1, R + 1):
        Wb += 2.0 * g[m] * np.cos(2.0 * np.pi * m * j / N)
    Wh = np.zeros(N, dtype=np.complex128)
    for m in range(R + 1):
        Wh += h[m] * (np.exp(2j * np.pi * m * j / N) - np.exp(-2j * np.pi * (1 + m) * j / N))
    return Wb, Wh


def sc_a_capture_bounds(N, fd_c, hw_y, R, dt=1.0, nx=81, ny=None):
    """Certified SC-A capture lower bounds and means over x in [-1/4, 1/4], y in [y_c - hw_y, y_c + hw_y]."""
    T = N * dt
    yc = fd_c * T * T
    g, h = sc_a_taps(N, fd_c, R, dt=dt)
    Wb, Wh = sc_a_windows(N, g, h)
    if ny is None:
        ny = max(11, int(math.ceil(2.0 * hw_y / 0.05)) + 1)
    xs = np.linspace(-0.25, 0.25, nx)
    ys = np.linspace(yc - hw_y, yc + hw_y, ny) if hw_y > 0 else np.array([yc])
    hx = xs[1] - xs[0] if nx > 1 else 0.0
    hy = ys[1] - ys[0] if len(ys) > 1 else 0.0
    marg = 0.5 * (SC_A_LX * hx + SC_A_LY * hy)

    j = np.arange(N, dtype=np.float64)
    t_norm = (j - 0.5 * N) / N
    Eb = np.exp(2j * np.pi * np.outer(xs, j / N))
    Eh = np.exp(2j * np.pi * np.outer(xs + 0.5, j / N))

    ab = np.empty((nx, len(ys)), dtype=np.float64)
    ah = np.empty((nx, len(ys)), dtype=np.float64)
    for bi, y in enumerate(ys):
        sig = np.exp(1j * np.pi * y * t_norm * t_norm)
        ab[:, bi] = np.abs(Eb @ (sig * Wb) / N)
        ah[:, bi] = np.abs(Eh @ (sig * Wh) / N)

    # Also relative capture vs exact demodulation at center y_c (I40K bin_ratio_min)
    c_exact = np.exp(-1j * np.pi * yc * t_norm * t_norm)
    ab_ex = np.empty((nx, len(ys)), dtype=np.float64)
    for bi, y in enumerate(ys):
        sig = np.exp(1j * np.pi * y * t_norm * t_norm)
        ab_ex[:, bi] = np.abs(Eb @ (sig * c_exact) / N)

    bin_min = float(ab.min() ** 2)
    bin_lb = float(max(0.0, ab.min() - marg) ** 2)
    half_min = float(ah.min() ** 2)
    half_lb = float(max(0.0, ah.min() - marg) ** 2)
    bin_ratio_min = float(((ab / np.maximum(ab_ex, 1e-12)) ** 2).min())
    return {
        "R": int(R),
        "y_c": float(yc),
        "bin_min": bin_min,
        "bin_lb": bin_lb,
        "bin_mean": float((ab ** 2).mean()),
        "half_min": half_min,
        "half_lb": half_lb,
        "half_mean": float((ah ** 2).mean()),
        "mean_both": float(0.5 * ((ab ** 2).mean() + (ah ** 2).mean())),
        "bin_ratio_min": bin_ratio_min,
        "min_capture": min(bin_lb, half_lb),
    }


def _zero_units():
    return {
        "fft_call": 0,
        "sc_tap": 0,
        "demod_sample": 0,
        "fstat_bin": 0,
        "zoom_sample": 0,
    }


class _SpectraTwinBase(Twin):
    """Shared geometry, arena memory and null/miss helpers matching `src/spectra/spectra.c`."""

    is_halfbin = False

    def _geom(self):
        spec = self.spec
        ctx = self.ctx or {}
        T_seg = float(spec["T_seg"])
        P = int(spec["P"])
        pad_bins = int(spec.get("pad_bins", 0))
        cols = spec.get("cols", {})
        n_col_fd = int(cols.get("fd", spec.get("n_col_fd", 1)))
        n_col_fdd = int(cols.get("fdd", spec.get("n_col_fdd", 1)))
        n_col = n_col_fd * n_col_fdd

        if "dt" in ctx:
            dt = float(ctx["dt"])
        elif "fs" in ctx:
            dt = 1.0 / float(ctx["fs"])
        else:
            dt = 1.0

        n_det = int(ctx.get("n_det", len(ctx.get("detectors", ("H1", "L1")))))
        if spec.get("antenna", "per_detector") == "ab":   # 2-dof dominant response: one projected series, one chi2_2 term per segment
            n_det = 1
        elif spec.get("antenna", "per_detector") == "f":  # antenna 'f': two antenna channels (2 FFTs, chi2_4) per segment
            n_det = 2
        seg_spec = spec.get("segments", {})
        if "n_seg" in spec:
            n_seg = int(spec["n_seg"])
        elif "count" in seg_spec:
            n_seg = int(seg_spec["count"])
        elif "list" in seg_spec:
            n_seg = len(seg_spec["list"])
        else:
            n_samp_tot = int(ctx.get("n_samp", round(float(ctx.get("T_read", T_seg)) / dt)))
            n_seg = max(1, int(math.floor(n_samp_tot * dt / T_seg + 1e-9)))

        n_seg_samp = max(1, int(round(T_seg / dt)))
        n_samp = int(ctx.get("n_samp", n_seg * n_seg_samp))
        T_bs = n_samp * dt
        n_total = max(1, int(math.floor(T_bs / T_seg + 1e-9)))
        t0_gps = float(ctx.get("t0_gps", 0.0))
        ref_time = float(ctx.get("ref_time_gps", t0_gps + 0.5 * T_bs))
        t_part0 = t0_gps + 0.5 * (T_bs - n_total * T_seg) if T_bs >= n_total * T_seg else t0_gps

        # Segment indices
        sel_kind = seg_spec.get("select", "all")
        if sel_kind == "all" and n_seg >= n_total:
            g_idx = list(range(n_seg))
        elif sel_kind in ("all", "central"):     # 'all' with a strict subset is centred like 'central' (spectra.c)
            from .gap_law import central_segments
            g_idx = central_segments(t_part0, T_seg, ref_time, n_total, n_seg)
        elif sel_kind == "list":
            g_idx = list(seg_spec["list"][:n_seg])
        else:
            g_idx = list(range(n_seg))

        j0, j1, t_mid = [], [], []
        for s in range(n_seg):
            if n_total == 1 and n_seg == 1 and self.kind in ("coh_span", "fstat_seg") and T_bs <= 1.25 * T_seg:
                a, b = 0, n_samp
                tm = (t0_gps + 0.5 * T_bs) - ref_time
            else:
                t_lo = t_part0 + g_idx[s] * T_seg
                t_hi = t_lo + T_seg
                tm = 0.5 * (t_lo + t_hi) - ref_time
                a = max(0, min(n_samp, int(round((t_lo - t0_gps) / dt))))
                b = max(a, min(n_samp, int(round((t_hi - t0_gps) / dt))))
            j0.append(a)
            j1.append(b)
            t_mid.append(tm)
        max_len = max((b - a for a, b in zip(j0, j1)), default=n_seg_samp)

        if self.is_halfbin:
            out_P = 2
            Nf = fft_next_size(max(n_seg_samp, max_len))
            df_fft = 1.0 / (Nf * dt)
            df_out = 0.5 * df_fft
        else:
            out_P = P
            Nf = fft_next_size(max(n_seg_samp * P, max_len))
            df_fft = 1.0 / (Nf * dt)
            df_out = df_fft

        tile = ctx.get("tile", {})
        f_range = tile.get("f", [0.0, float(ctx.get("band_hz", 1.0 / dt))])
        fd_range = tile.get("fd", [0.0, 0.0])
        fdd_range = tile.get("fdd", [0.0, 0.0])
        fd_c = float(tile.get("fd_c", 0.0))
        fdd_c = float(tile.get("fdd_c", 0.0))
        f_het = float(tile.get("f_het", ctx.get("f_het", 0.5 * (f_range[0] + f_range[1]))))

        fd_lo, fd_hi = float(fd_range[0]) - fd_c, float(fd_range[1]) - fd_c
        fdd_lo, fdd_hi = float(fdd_range[0]) - fdd_c, float(fdd_range[1]) - fdd_c
        dfd = (fd_hi - fd_lo) / n_col_fd
        dfdd = (fdd_hi - fdd_lo) / n_col_fdd
        col_fd = []
        col_fdd = []
        for j in range(n_col_fdd):
            fdd_v = 0.5 * (fdd_lo + fdd_hi) if n_col_fdd == 1 else fdd_lo + (j + 0.5) * dfdd
            for i in range(n_col_fd):
                fd_v = 0.5 * (fd_lo + fd_hi) if n_col_fd == 1 else fd_lo + (i + 0.5) * dfd
                col_fd.append(fd_v)
                col_fdd.append(fdd_v)

        u_fft = ctx.get("u_fft", [0.0] * n_seg)
        if "n_bins" in ctx:
            n_bins = int(ctx["n_bins"])
        else:
            max_nb = 1
            for s in range(n_seg):
                ts = t_mid[s]
                if self.kind == "coh_span" and n_seg == 1:
                    f_slo, f_shi = float(f_range[0]), float(f_range[1])
                else:
                    d1a, d1b = fd_lo * ts, fd_hi * ts
                    f_slo = float(f_range[0]) + min(d1a, d1b) + 0.5 * fdd_lo * ts * ts
                    f_shi = float(f_range[1]) + max(d1a, d1b) + 0.5 * fdd_hi * ts * ts
                us = float(u_fft[s]) if s < len(u_fft) else 0.0
                if self.is_halfbin:
                    klo = math.floor((f_slo - f_het) / df_fft - us + 1e-9)
                    khi = math.ceil((f_shi - f_het) / df_fft - us - 1e-9) + 1
                    nb = max(2, 2 * (khi - klo))
                else:
                    klo = math.floor((f_slo - f_het) / df_out - us + 1e-9)
                    khi = math.ceil((f_shi - f_het) / df_out - us - 1e-9) + 1
                    nb = max(1, khi - klo)
                if nb > max_nb:
                    max_nb = nb
            n_bins = max_nb

        row_len = n_bins + 2 * pad_bins
        stride = _round_up(row_len, VN_ROW_PAD_FLOATS)
        n_active_seg = int(ctx.get("n_active_seg", n_seg))
        n_active_det_seg = int(ctx.get("n_active_det_seg", n_det * n_active_seg))

        return {
            "T_seg": T_seg,
            "P": P,
            "out_P": out_P,
            "dt": dt,
            "n_det": n_det,
            "n_seg": n_seg,
            "n_col": n_col,
            "n_col_fd": n_col_fd,
            "n_col_fdd": n_col_fdd,
            "col_fd": col_fd,
            "col_fdd": col_fdd,
            "fd_lo": fd_lo,
            "fd_hi": fd_hi,
            "pad_bins": pad_bins,
            "n_bins": n_bins,
            "row_len": row_len,
            "stride": stride,
            "n_seg_samp": n_seg_samp,
            "Nf": Nf,
            "df_fft": df_fft,
            "df_out": df_out,
            "j0": j0,
            "j1": j1,
            "t_mid": t_mid,
            "n_active_seg": n_active_seg,
            "n_active_det_seg": n_active_det_seg,
            "emit": spec.get("emit", "power"),
        }

    def _null_dof(self):
        g = self._geom()
        if self.kind in ("fstat_seg", "coh_span"):
            return 4
        if self.kind == "zoom" and (self.ctx or {}).get("is_fstat", False):
            return 4
        return 2 * g["n_det"]

    def null_tail(self, x, exact=False):
        return _chi2_sf(x, self._null_dof(), exact=exact)

    def _arena_bytes(self, g):
        """Peak arena bytes allocated by `vn_spec_prepare` for `vn_segspectra`."""
        n_seg, n_col, stride = g["n_seg"], g["n_col"], g["stride"]
        b = 0
        b += _round_up(n_seg * 8, VN_ALIGN)          # t_mid
        b += _round_up(n_col * 8, VN_ALIGN)          # col_fd
        b += _round_up(n_col * 8, VN_ALIGN)          # col_fdd
        b += _round_up(n_seg * 8, VN_ALIGN)          # subbin_u
        b += _round_up(n_seg * 3 * 8, VN_ALIGN)      # abc
        b += _round_up(n_seg * 8, VN_ALIGN)          # k0
        b += _round_up(n_seg * 1, VN_ALIGN)          # seg_active
        mult = 4 if g["emit"] == "complex" else 1
        b += _round_up(n_seg * n_col * stride * mult * 4, VN_ALIGN)
        return int(b)

    def memory_bytes(self):
        return self._arena_bytes(self._geom())

    def _miss_from_capture(self, depth, c, cap_dict, exact=False):
        g = self._geom()
        lam0 = 0.24 * g["T_seg"] * _pop_g(float(c)) / (float(depth) ** 2)
        out = dict(cap_dict)
        out["lambda0"] = float(lam0)
        out["dof"] = self._null_dof()
        if self.ctx and "x" in self.ctx:
            x = float(self.ctx["x"])
            out["miss_prob"] = _ncx2_cdf(x, out["dof"], lam0 * cap_dict["min_capture"], exact=exact)
        return out


@register
class FftSegTwin(_SpectraTwinBase):
    kind = "fft_seg"
    is_halfbin = False

    def counts(self):
        g = self._geom()
        cls = fft_class(g["Nf"])
        n_fft = g["n_active_det_seg"]
        u = _zero_units()
        u["fft_call"] = n_fft
        return {"units": u, "fft_calls": {cls: n_fft} if n_fft else {}, "templates": 0, "m_max": 0}

    def capture_bounds(self):
        g = self._geom()
        dx_max = 0.5 / g["out_P"]
        min_cap = (math.sin(math.pi * dx_max) / (math.pi * dx_max)) ** 2 if dx_max > 0 else 1.0
        xs = np.linspace(-dx_max, dx_max, 201)
        mean_cap = float(np.mean(np.sinc(xs) ** 2))
        return {"min_capture": min_cap, "mean_capture": mean_cap}

    def miss_law(self, depth, c, exact=False):
        return self._miss_from_capture(depth, c, self.capture_bounds(), exact=exact)


WORST_M1_GRID = 200001


def _worst_m1_lower(half_fn, lip, n=WORST_M1_GRID):
    """Rigorous lower bound of min_{u in [0, 1/2]} max(sinc^2(u), half_fn(u)) (an earlier version took the minimum on a
    501-point grid, an overestimate near the crossing). Both functions are Lipschitz on [0, 1/2] with constant <= lip
    (|d sinc / du| <= 1.38, |sinc| <= 1: sinc^2 <= 2.8, DIB half-bin 2 sqrt 2 x 1.95 <= 5.6, H4 2 x 1.79 x 2.47 <= 8.9),
    so is their max; the grid minimum minus lip h / 2 (h the grid step) and a float margin is a lower bound."""
    u = np.linspace(0.0, 0.5, int(n))
    g = np.maximum(np.sinc(u) ** 2, half_fn(u))
    h = 0.5 / (int(n) - 1)
    return float(g.min()) - lip * h / 2.0 - 1e-12



@register
class DibTwin(_SpectraTwinBase):
    kind = "dib"
    is_halfbin = True

    def counts(self):
        g = self._geom()
        cls = fft_class(g["Nf"])
        n_fft = g["n_active_det_seg"]
        pad_odd = g["pad_bins"] & 1
        n_pairs = (g["row_len"] + pad_odd + 1) // 2
        u = _zero_units()
        u["fft_call"] = n_fft
        u["sc_tap"] = n_fft * n_pairs * 2
        return {"units": u, "fft_calls": {cls: n_fft} if n_fft else {}, "templates": 0, "m_max": 0}

    def capture_bounds(self):
        # N1 Lemma FI (DIB_DET): bin min sinc^2(1/4) = 0.8106, half-bin peak 8/pi^2 = 0.8106, worst M=1 0.7478
        xs = np.linspace(-0.25, 0.25, 201)
        bin_cap = np.sinc(xs) ** 2
        half_cap = 0.5 * (np.sinc(xs + 0.5) + np.sinc(xs - 0.5)) ** 2
        worst_m1 = _worst_m1_lower(lambda u: 0.5 * (np.sinc(u) + np.sinc(u - 1.0)) ** 2, lip=6.0)
        return {
            "bin_min": float(bin_cap.min()),
            "bin_mean": float(bin_cap.mean()),
            "half_peak": float(half_cap[len(xs) // 2]),
            "half_min": float(half_cap.min()),
            "half_mean": float(half_cap.mean()),
            "worst_m1": worst_m1,
            "min_capture": worst_m1,
            "mean_capture": float(0.5 * (bin_cap.mean() + half_cap.mean())),
        }

    def miss_law(self, depth, c, exact=False):
        return self._miss_from_capture(depth, c, self.capture_bounds(), exact=exact)


@register
class H4Twin(_SpectraTwinBase):
    kind = "h4"
    is_halfbin = True

    def counts(self):
        g = self._geom()
        cls = fft_class(g["Nf"])
        n_fft = g["n_active_det_seg"]
        pad_odd = g["pad_bins"] & 1
        n_pairs = (g["row_len"] + pad_odd + 1) // 2
        u = _zero_units()
        u["fft_call"] = n_fft
        u["sc_tap"] = n_fft * n_pairs * 4
        return {"units": u, "fft_calls": {cls: n_fft} if n_fft else {}, "templates": 0, "m_max": 0}

    def capture_bounds(self):
        # N1 Lemma FI (H4_DET): w = (-1, 3, 3, -1)/sqrt(20) -> half-bin peak 80/(9 pi^2) = 0.9006, worst M=1 0.7833
        xs = np.linspace(-0.25, 0.25, 201)
        bin_cap = np.sinc(xs) ** 2
        amp_h4 = (
            -np.sinc(xs + 1.5) + 3.0 * np.sinc(xs + 0.5) + 3.0 * np.sinc(xs - 0.5) - np.sinc(xs - 1.5)
        ) / math.sqrt(20.0)
        half_cap = amp_h4 ** 2
        worst_m1 = _worst_m1_lower(
            lambda u: ((-np.sinc(u + 1.0) + 3.0 * np.sinc(u) + 3.0 * np.sinc(u - 1.0) - np.sinc(u - 2.0))
                       / math.sqrt(20.0)) ** 2, lip=9.0)
        return {
            "bin_min": float(bin_cap.min()),
            "bin_mean": float(bin_cap.mean()),
            "half_peak": float(half_cap[len(xs) // 2]),
            "half_min": float(half_cap.min()),
            "half_mean": float(half_cap.mean()),
            "worst_m1": worst_m1,
            "min_capture": worst_m1,
            "mean_capture": float(0.5 * (bin_cap.mean() + half_cap.mean())),
        }

    def miss_law(self, depth, c, exact=False):
        return self._miss_from_capture(depth, c, self.capture_bounds(), exact=exact)


@register
class ScATwin(_SpectraTwinBase):
    kind = "sc_a"
    is_halfbin = True

    def _column_Rs(self, g):
        sc_R = int(self.spec.get("sc_R", 0))
        T_eff = g["Nf"] * g["dt"]
        w_y = (g["fd_hi"] - g["fd_lo"]) / max(1, g["n_col_fd"]) * T_eff * T_eff
        return [sc_a_r_rule(fd * T_eff * T_eff, sc_R, w_y) for fd in g["col_fd"]]

    def counts(self):
        g = self._geom()
        cls = fft_class(g["Nf"])
        n_fft = g["n_active_det_seg"]
        pad_odd = g["pad_bins"] & 1
        n_pairs = (g["row_len"] + pad_odd + 1) // 2
        Rs = self._column_Rs(g)
        taps_per_pair = sum(4 * R + 3 for R in Rs)
        u = _zero_units()
        u["fft_call"] = n_fft
        u["sc_tap"] = n_fft * n_pairs * taps_per_pair
        return {"units": u, "fft_calls": {cls: n_fft} if n_fft else {}, "templates": 0, "m_max": 0}

    def capture_bounds(self):
        g = self._geom()
        Rs = self._column_Rs(g)
        T_eff = g["Nf"] * g["dt"]
        Dc = (g["fd_hi"] - g["fd_lo"]) / g["n_col_fd"] if g["n_col_fd"] > 0 else 0.0
        hw_y = 0.5 * abs(Dc) * T_eff * T_eff
        # Use a representative discrete N <= 2048 for fast certified capture evaluation (exact for large N)
        N_eval = min(g["Nf"], 1024)
        dt_eval = T_eff / N_eval
        worst_bin_lb = 1.0
        worst_half_lb = 1.0
        worst_bin_ratio = 1.0
        mean_sum = 0.0
        for fd_c, R in zip(g["col_fd"], Rs):
            b = sc_a_capture_bounds(N_eval, fd_c, hw_y, R, dt=dt_eval, nx=41, ny=11)
            worst_bin_lb = min(worst_bin_lb, b["bin_lb"])
            worst_half_lb = min(worst_half_lb, b["half_lb"])
            worst_bin_ratio = min(worst_bin_ratio, b["bin_ratio_min"])
            mean_sum += b["mean_both"]
        return {
            "Rs": Rs,
            "bin_lb": worst_bin_lb,
            "half_lb": worst_half_lb,
            "bin_ratio_min": worst_bin_ratio,
            "min_capture": min(worst_bin_lb, worst_half_lb),
            "mean_capture": mean_sum / max(len(Rs), 1),
        }

    def miss_law(self, depth, c, exact=False):
        return self._miss_from_capture(depth, c, self.capture_bounds(), exact=exact)


@register
class FstatSegTwin(_SpectraTwinBase):
    kind = "fstat_seg"
    is_halfbin = False

    def counts(self):
        g = self._geom()
        cls = fft_class(g["Nf"])
        n_act = g["n_active_seg"]
        n_col = g["n_col"]
        n_fft = 2 * n_act * n_col

        # Exact match to src/spectra/fstat_seg.c: count demod_sample for (active seg, col) with nonzero chirp/shift
        subbin_on = self.spec.get("subbin_shift", "none") == "per_segment"
        active_segs = list(range(n_act))
        seg_lens = [min(g["j1"][s] - g["j0"][s], g["Nf"]) for s in active_segs]
        n_demod = 0
        for s_len in seg_lens:
            for c in range(n_col):
                if g["col_fd"][c] != 0.0 or g["col_fdd"][c] != 0.0 or subbin_on:
                    n_demod += s_len

        n_fstat = 0 if g["emit"] == "complex" else (n_act * n_col * g["row_len"])
        u = _zero_units()
        u["fft_call"] = n_fft
        u["demod_sample"] = n_demod
        u["fstat_bin"] = n_fstat
        return {"units": u, "fft_calls": {cls: n_fft} if n_fft else {}, "templates": 0, "m_max": 0}

    def capture_bounds(self):
        g = self._geom()
        dx_max = 0.5 / g["out_P"]
        f_cap = (math.sin(math.pi * dx_max) / (math.pi * dx_max)) ** 2 if dx_max > 0 else 1.0
        T_seg = g["T_seg"]
        dfd_col = 0.5 * (g["fd_hi"] - g["fd_lo"]) / g["n_col_fd"] if g["n_col_fd"] > 0 else 0.0
        mu_fd = (math.pi ** 2 / 720.0) * ((dfd_col * T_seg * T_seg) ** 2)
        min_cap = max(0.0, f_cap * (1.0 - mu_fd))
        xs = np.linspace(-dx_max, dx_max, 101)
        mean_cap = float(np.mean(np.sinc(xs) ** 2)) * max(0.0, 1.0 - mu_fd / 3.0)
        return {"min_capture": min_cap, "mean_capture": mean_cap, "freq_cap": f_cap, "mu_fd": mu_fd}

    def miss_law(self, depth, c, exact=False):
        return self._miss_from_capture(depth, c, self.capture_bounds(), exact=exact)


@register
class CohSpanTwin(FstatSegTwin):
    kind = "coh_span"

    def counts(self):
        if self.spec.get("lazy", False) or (self.ctx and "requests" in self.ctx):
            g = self._geom()
            reqs = (self.ctx or {}).get("requests", [])
            n_demod = 0
            n_fstat = 0
            for r in reqs:
                s, _c, blo, bhi = r
                slen = g["j1"][s] - g["j0"][s]
                nb = bhi - blo
                n_demod += slen * nb
                if g["emit"] != "complex":
                    n_fstat += nb
            u = _zero_units()
            u["demod_sample"] = n_demod
            u["fstat_bin"] = n_fstat
            return {"units": u, "fft_calls": {}, "templates": 0, "m_max": 0}
        return super().counts()


@register
class ZoomTwin(_SpectraTwinBase):
    kind = "zoom"
    is_halfbin = False

    @staticmethod
    def _choose_mb(n_bins_req, P, seg_len):
        need = max(8, int(math.ceil(12.0 * n_bins_req / P)))
        mb = 8
        while mb < need and mb < seg_len:
            mb <<= 1
        return min(mb, seg_len)

    def counts(self):
        g = self._geom()
        ctx = self.ctx or {}
        reqs = ctx.get("requests", [])
        is_fstat = bool(ctx.get("is_fstat", g["emit"] == "complex"))
        P = g["P"]
        u = _zero_units()
        fft_calls = {}
        for r in reqs:
            s, _c, blo, bhi = r
            slen = g["j1"][s] - g["j0"][s]
            nb = bhi - blo
            mb = self._choose_mb(nb, P, slen) if slen > 0 else 8
            lfft = max(2, fft_next_size(mb * P))
            cls = fft_class(lfft)
            if is_fstat:
                u["zoom_sample"] += slen
                n_f = 2
                if g["emit"] != "complex":
                    u["fstat_bin"] += nb
            else:
                u["zoom_sample"] += slen * g["n_det"]
                n_f = g["n_det"]
            u["fft_call"] += n_f
            fft_calls[cls] = fft_calls.get(cls, 0) + n_f
        return {"units": u, "fft_calls": fft_calls, "templates": 0, "m_max": 0}

    def capture_bounds(self):
        # N1 Theorem DZ / Lemma Z2: boxcar rolloff at P_b = 12 => sinc^2(1/24) = 0.9943, bin sinc^2(1/(2P))
        g = self._geom()
        dx_max = 0.5 / g["P"]
        f_cap = (math.sin(math.pi * dx_max) / (math.pi * dx_max)) ** 2 if dx_max > 0 else 1.0
        boxcar_cap = (math.sin(math.pi / 24.0) / (math.pi / 24.0)) ** 2
        return {
            "min_capture": f_cap * boxcar_cap,
            "mean_capture": min(1.0, 0.5 * (1.0 + f_cap) * boxcar_cap),
            "boxcar_cap": boxcar_cap,
            "freq_cap": f_cap,
        }

    def miss_law(self, depth, c, exact=False):
        return self._miss_from_capture(depth, c, self.capture_bounds(), exact=exact)
