# SPDX-License-Identifier: GPL-3.0-or-later
"""Offline unit tests for vernier.gwosc (mocked GWOSC API and synthetic HDF5 strain)."""
from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Any

import numpy as np
import pytest

import vernier
from vernier import gwosc

h5py = pytest.importorskip("h5py")


class _MockResponse:
    def __init__(
        self,
        *,
        status_code: int = 200,
        text: str = "",
        content: bytes = b"",
    ) -> None:
        self.status_code = status_code
        self._text = text
        self._content = content if content else text.encode("utf-8")

    @property
    def text(self) -> str:
        return self._text if self._text else self._content.decode("utf-8")

    def raise_for_status(self) -> None:
        if self.status_code >= 400:
            raise RuntimeError(f"HTTP {self.status_code}")

    def iter_content(self, chunk_size: int = 65536):
        data = self._content
        for i in range(0, len(data), chunk_size):
            yield data[i : i + chunk_size]

    def __enter__(self) -> _MockResponse:
        return self

    def __exit__(self, *args: Any) -> None:
        return None


class _MockSession:
    """In-memory HTTP session supporting Range resume and call counting."""

    def __init__(self, routes: dict[str, tuple[int, str | bytes]]) -> None:
        self.routes = routes
        self.calls: list[tuple[str, dict[str, str]]] = []

    def get(
        self,
        url: str,
        *,
        headers: dict[str, str] | None = None,
        stream: bool = False,
        timeout: float = 60.0,
    ) -> _MockResponse:
        hdrs = dict(headers or {})
        self.calls.append((url, hdrs))
        if url not in self.routes:
            return _MockResponse(status_code=404, text="not found")
        status, body = self.routes[url]
        if isinstance(body, bytes):
            if "Range" in hdrs and status == 200:
                # Format: bytes=<offset>-
                off = int(hdrs["Range"].split("=", 1)[1].split("-", 1)[0])
                if off >= len(body):
                    return _MockResponse(status_code=416)
                return _MockResponse(status_code=206, content=body[off:])
            return _MockResponse(status_code=status, content=body)
        return _MockResponse(status_code=status, text=body)


def _make_mock_gwosc_hdf5(
    path: Path,
    *,
    detector: str,
    gps_start: int,
    duration: int,
    fs: int,
    strain: np.ndarray,
    dq_mask: np.ndarray | None = None,
) -> bytes:
    with h5py.File(path, "w") as hf:
        meta = hf.create_group("meta")
        meta.create_dataset("GPSstart", data=np.int64(gps_start))
        meta.create_dataset("Duration", data=np.int64(duration))
        meta.create_dataset("Detector", data=detector.encode("ascii"))

        sgrp = hf.create_group("strain")
        ds = sgrp.create_dataset("Strain", data=strain.astype(np.float64))
        ds.attrs["Xstart"] = np.int64(gps_start)
        ds.attrs["Xspacing"] = np.float64(1.0 / fs)

        qgrp = hf.create_group("quality/simple")
        qgrp.create_dataset("DQShortnames", data=np.array([b"DATA", b"CW_CAT1"]))
        mask = np.full(duration, 3, dtype=np.uint32) if dq_mask is None else dq_mask.astype(np.uint32)
        qgrp.create_dataset("DQmask", data=mask)
    return path.read_bytes()


def test_resolve_dataset_name() -> None:
    assert gwosc.resolve_dataset_name("O4a", 4096) == "O4a_4KHZ_R1"
    assert gwosc.resolve_dataset_name("O3b", 16384) == "O3b_16KHZ_R1"
    assert gwosc.resolve_dataset_name("O4a_4KHZ_R1") == "O4a_4KHZ_R1"
    with pytest.raises(ValueError):
        gwosc.resolve_dataset_name("O4a", 2048)


def test_make_sft_normalisation_and_gating() -> None:
    # White Gaussian noise with known single-sided ASD sqrt_sn -> E[|X_k|^2] = T_sft * S_n / 2.
    fs = 512.0
    T_sft = 64.0
    sqrt_sn = 3.5e-23
    n = int(round(fs * T_sft))
    rng = np.random.default_rng(1234)
    # Var(x[n]) = fs * S_n / 2
    sigma_t = math.sqrt(fs / 2.0) * sqrt_sn
    k0 = int(100.0 * T_sft)
    n_bins = int(40.0 * T_sft)

    powers = []
    for _ in range(12):
        x = rng.normal(0.0, sigma_t, size=n)
        bins, g_frac = gwosc.make_sft_from_strain(x, fs, k0, n_bins, gate=True, gate_sigma=10.0)
        assert g_frac == 0.0
        assert bins.dtype == np.complex64
        powers.append(np.mean(bins.real.astype(np.float64) ** 2 + bins.imag.astype(np.float64) ** 2))

    expected_p2 = 0.5 * T_sft * (sqrt_sn ** 2)
    rel_err = abs(float(np.mean(powers)) - expected_p2) / expected_p2
    assert rel_err < 0.05

    # Inject a huge short glitch and confirm self-gating suppresses its broadband power blow-up.
    x_glitch = rng.normal(0.0, sigma_t, size=n)
    x_glitch[n // 2 : n // 2 + 2] += 1500.0 * sigma_t
    bins_ungated, _ = gwosc.make_sft_from_strain(x_glitch, fs, k0, n_bins, gate=False)
    bins_gated, g_frac = gwosc.make_sft_from_strain(x_glitch, fs, k0, n_bins, gate=True, gate_sigma=8.0)
    assert 0.0 < g_frac < 0.05
    p_ungated = float(np.mean(np.abs(bins_ungated) ** 2))
    p_gated = float(np.mean(np.abs(bins_gated) ** 2))
    assert p_ungated > 10.0 * expected_p2
    assert abs(p_gated - expected_p2) / expected_p2 < 0.15


def test_parse_line_list_csv() -> None:
    sample_csv = """# comment line
Frequency or frequency spacing [Hz],Type,Offset,First,Last,Left,Right,Comments,Segments
102.13,0,0,1,1,0.02,0.02,Cal line,
104.23,0,0,1,1,0.01,0.01,Time-limited line,"[(1375574418, 1376006418)]"
10.0,1,0,9,12,0.005,0.005,10 Hz comb,
60.0,2,0,1,3,0.05,0.05,Power mains,[*]
"""
    masks = gwosc.parse_line_list_csv(sample_csv, "H1", band=(99.0, 121.0), gps_range=(1368975618, 1369100000))
    # 104.23 is outside gps_range, 60 Hz harmonic 2 = 120 Hz with width 2*0.05 = 0.10 Hz IS inside band
    # 10 Hz comb has teeth at 100, 110, 120 Hz (120 Hz merges with 60*2 Hz static mask)
    assert all(m.detector == "H1" for m in masks)
    assert any(m.f_lo <= 102.13 <= m.f_hi for m in masks)
    assert any(m.f_lo <= 110.0 <= m.f_hi for m in masks)
    assert any(abs(m.f_lo - 119.9) < 1e-6 and abs(m.f_hi - 120.1) < 1e-6 for m in masks)
    assert not any(m.f_lo <= 104.23 <= m.f_hi for m in masks)

    # Now include the GPS window of the time-limited line
    masks_tl = gwosc.parse_line_list_csv(sample_csv, "H1", band=(104.0, 105.0), gps_range=(1375600000, 1375700000))
    assert len(masks_tl) == 1
    assert masks_tl[0].t_lo == 1375574418.0
    assert masks_tl[0].t_hi == 1376006418.0


def test_parse_hardware_injections_html() -> None:
    html = """
    <table>
      <tr><td><b>Pulsar</b></td></tr>
      <tr>
        <td>3</td><td>751680013</td><td>108.8571594</td><td>-1.46e-17</td>
        <td>108.85715939</td><td>108.85715939</td><td>1e-25</td><td>1e-25</td>
        <td>1.298e-25</td><td>1e-25</td><td>0.01</td><td>1.6515</td>
        <td>0.4443</td><td>5.53</td><td>2.76</td><td>-0.5836</td><td>3.1132</td><td>NO</td>
      </tr>
    </table>
    """
    injs = gwosc.parse_hardware_injections_html(html)
    assert len(injs) == 1
    assert injs[0]["id"] == 3
    assert math.isclose(injs[0]["f0_ref"], 108.8571594)
    assert injs[0]["binary"] is False


def test_fetch_end_to_end_mocked_and_resumable(tmp_path: Path) -> None:
    # Build tiny 4096-Hz mock HDF5 files (duration = 128 s, T_sft = 32 s -> 4 SFTs per detector).
    fs = 4096
    dur = 128
    T_sft = 32.0
    t0 = 1368980000
    t1 = t0 + dur
    sqrt_sn_h1 = 4.0e-24
    sqrt_sn_l1 = 5.0e-24
    rng = np.random.default_rng(7)

    h5_bytes: dict[str, bytes] = {}
    for det, sn in (("H1", sqrt_sn_h1), ("L1", sqrt_sn_l1)):
        strain = rng.normal(0.0, math.sqrt(fs / 2.0) * sn, size=dur * fs)
        # Add a monochromatic tone at 105.0 Hz in H1 only so we can inspect it
        if det == "H1":
            tt = np.arange(dur * fs, dtype=np.float64) / fs
            strain += 2.0e-23 * np.cos(2.0 * math.pi * 105.0 * tt)
        h5_bytes[det] = _make_mock_gwosc_hdf5(
            tmp_path / f"src_{det}.hdf5",
            detector=det,
            gps_start=t0,
            duration=dur,
            fs=fs,
            strain=strain,
        )

    routes: dict[str, tuple[int, str | bytes]] = {}
    for det in ("H1", "L1"):
        # Mock CW_CAT1 missing (404) on L1 to test fallback to DATA
        if det == "H1":
            routes[f"{gwosc.GWOSC_BASE_URL}/timeline/segments/json/O4a_4KHZ_R1/H1_CW_CAT1/{t0}/{dur}/"] = (
                200,
                json.dumps({"segments": [[t0, t1]]}),
            )
        else:
            routes[f"{gwosc.GWOSC_BASE_URL}/timeline/segments/json/O4a_4KHZ_R1/L1_DATA/{t0}/{dur}/"] = (
                200,
                json.dumps({"segments": [[t0, t1]]}),
            )
        f_url = f"https://gwosc.org/archive/data/O4a_4KHZ_R1/0/{det[0]}-{det}_GWOSC_O4a_4KHZ_R1-{t0}-{dur}.hdf5"
        routes[f"{gwosc.GWOSC_BASE_URL}/archive/links/O4a_4KHZ_R1/{det}/{t0}/{t1}/json/"] = (
            200,
            json.dumps(
                {
                    "strain": [
                        {
                            "GPSstart": t0,
                            "duration": dur,
                            "sampling_rate": fs,
                            "detector": det,
                            "format": "hdf5",
                            "url": f_url,
                        }
                    ]
                }
            ),
        )
        routes[f_url] = (200, h5_bytes[det])
        routes[gwosc.PUBLIC_LINE_LIST_URLS["O4a"][det]] = (
            200,
            "Freq,Type,Off,H1,H2,WL,WR,Comment,Segs\n105.0,0,0,1,1,0.05,0.05,Mock line,\n",
        )

    cache_dir = tmp_path / "cache"
    # Pre-seed a partial .part file for H1 to exercise HTTP 206 resume
    h1_part = cache_dir / "hdf5" / "O4a_4KHZ_R1" / f"H-H1_GWOSC_O4a_4KHZ_R1-{t0}-{dur}.hdf5.part"
    h1_part.parent.mkdir(parents=True, exist_ok=True)
    h1_part.write_bytes(h5_bytes["H1"][:4096])

    sess = _MockSession(routes)
    data = vernier.gwosc.fetch(
        ("H1", "L1"),
        t0,
        t1,
        band=(100.0, 110.0),
        run="O4a",
        T_sft=T_sft,
        cache=cache_dir,
        timing="analytic",
        session=sess,
    )

    assert isinstance(data, vernier.Data)
    assert data.detectors == ("H1", "L1")
    assert data.noise == "running_median"
    assert data.n_sfts == {"H1": 4, "L1": 4}
    assert len(data.masks) == 2  # 105 Hz line in H1 and L1

    # Verify HTTP Range resume was exercised on H1
    h1_url = f"https://gwosc.org/archive/data/O4a_4KHZ_R1/0/H-H1_GWOSC_O4a_4KHZ_R1-{t0}-{dur}.hdf5"
    assert any(u == h1_url and h.get("Range") == "bytes=4096-" for u, h in sess.calls)

    # Check estimated ASD matches injected Gaussian floor
    asd = data.asd(width_hz=5.0)
    h1_med = float(np.median(asd["per_detector"]["H1"]))
    l1_med = float(np.median(asd["per_detector"]["L1"]))
    assert abs(h1_med - sqrt_sn_h1) / sqrt_sn_h1 < 0.15
    assert abs(l1_med - sqrt_sn_l1) / sqrt_sn_l1 < 0.15

    # Second call with out_sfts=... should reuse cached files (0 new HTTP calls) and write valid SFT v3 files
    n_calls_before = len(sess.calls)
    sft_dir = tmp_path / "out_sfts"
    data_disk = vernier.gwosc.fetch(
        ("H1", "L1"),
        t0,
        t1,
        band=(100.0, 110.0),
        run="O4a",
        T_sft=T_sft,
        cache=cache_dir,
        out_sfts=sft_dir,
        timing="analytic",
        session=sess,
    )
    assert len(sess.calls) == n_calls_before
    assert data_disk.n_sfts == {"H1": 4, "L1": 4}
    assert len(list(sft_dir.glob("*.sft"))) == 2
