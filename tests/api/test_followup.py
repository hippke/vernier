# SPDX-License-Identifier: GPL-3.0-or-later
"""Unit tests for vernier.followup (clustering, vetoes, single-detector check, zoomed re-search)."""
from __future__ import annotations

import math
import numpy as np

import vernier
from vernier import plan as planmod


def _make_semicoh_design(data: vernier.Data, f_band: tuple[float, float], n_seg: int = 4, threshold: float = 42.0) -> vernier.Design:
    w0, w1 = data.window_gps
    t_span = float(w1 - w0)
    t_seg = (t_span - 3600.0) / float(n_seg)
    tref = 0.5 * (w0 + w1)
    ra = (23.0 + 23.0 / 60.0 + 27.9 / 3600.0) * 15.0 * math.pi / 180.0
    dec = (58.0 + 48.0 / 60.0 + 42.0 / 3600.0) * math.pi / 180.0
    p = {
        "schema": "vernier-plan/1",
        "meta": {"name": "test_followup_semicoh"},
        "box": {
            "sky": {"ra": ra, "dec": dec},
            "ref_time_gps": tref,
            "f": [float(f_band[0]), float(f_band[1])],
            "fd": {"rule": "range", "lo": 0.0, "hi": 0.0},
            "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0},
            "pad": "R2",
        },
        "data": {
            "detectors": list(data.detectors),
            "window_gps": [w0, w1],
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
            "tile": {"df_hz": float(f_band[1] - f_band[0]), "halo_hz": "auto"},
        },
        "spectra": [
            {
                "id": "s0",
                "kind": "fstat_seg",
                "emit": "power",
                "T_seg": t_seg,
                "segments": {"select": "central", "count": n_seg},
                "P": 2,
                "cols": {"fd": 1, "fdd": 1},
            }
        ],
        "stages": [
            {
                "k": 0,
                "T": t_seg,
                "L": float(n_seg) * t_seg,
                "N": n_seg,
                "spectra": "s0",
                "combine": {"kind": "MAXPLUS_TRACK", "variant": "vanherk"},
                "wander": {"delta": [0, 0], "J": 0},
                "bank": {"kind": "fftgrid", "shift": "none", "rng_stream": 0},
                "select": {"kind": "union_final", "x": float(threshold), "alpha": 0.01},
            }
        ],
        "rng": {"seed": 2026, "generator": "philox4x32-10"},
    }
    planmod.validate(p)
    return vernier.Design.from_plan(p)


def _add_coherent_signal_to_detectors(
    data: vernier.Data,
    detectors: tuple[str, ...],
    f_hz: float,
    h0: float,
    ref_time_gps: float,
    *,
    cosi: float = 0.6,
    psi: float = 0.3,
    phi0: float = 0.7,
) -> vernier.Data:
    """Inject a coherent CW signal into the specified subset of detectors in ``data``."""
    from vernier import ephem

    ra = (23.0 + 23.0 / 60.0 + 27.9 / 3600.0) * 15.0 * math.pi / 180.0
    dec = (58.0 + 48.0 / 60.0 + 42.0 / 3600.0) * math.pi / 180.0
    tabs = {det: tab for det, tab in zip(data.detectors, data._resolve_timing((ra, dec)))}

    ap = 0.5 * h0 * (1.0 + cosi * cosi)
    ax = h0 * cosi
    c2p, s2p = math.cos(2.0 * psi), math.sin(2.0 * psi)
    c0, s0 = math.cos(phi0), math.sin(phi0)
    a1 = ap * c0 * c2p - ax * s0 * s2p
    a2 = ap * c0 * s2p + ax * s0 * c2p
    a3 = -ap * s0 * c2p - ax * c0 * s2p
    a4 = -ap * s0 * s2p + ax * c0 * c2p

    t_sft = float(data.T_sft)
    blocks = []
    for det in data.detectors:
        arr = data._arrays_by_det[det]
        bins = np.asarray(arr["bins"], dtype=np.complex64).copy()
        if det in detectors:
            ts = np.asarray(arr["t_start"], dtype=np.float64)
            k0 = int(arr["k0"])
            n_bins = int(bins.shape[1])
            freqs = (k0 + np.arange(n_bins, dtype=np.float64)) / t_sft
            t_mid = ts + 0.5 * t_sft
            delay, ddelay, a_t, b_t = ephem.evaluate(tabs[det], t_mid)
            dt_ssb = (t_mid + delay) - ref_time_gps
            phi_mid = 2.0 * math.pi * f_hz * dt_ssb
            f_det = f_hz * (1.0 + ddelay)
            re_h = a1 * a_t + a2 * b_t
            im_h = -(a3 * a_t + a4 * b_t)
            amp_c = 0.5 * t_sft * (re_h + 1j * im_h) * np.exp(1j * phi_mid)
            k_ctr = np.round(f_det * t_sft).astype(np.int64) - k0
            offs = np.arange(-8, 9, dtype=np.int64)
            for i in range(ts.size):
                ks = k_ctr[i] + offs
                v = (ks >= 0) & (ks < n_bins)
                kv = ks[v]
                x = (freqs[kv] - f_det[i]) * t_sft
                bins[i, kv] += (amp_c[i] * np.sinc(x) * (1.0 - 2.0 * ((k0 + kv) % 2))).astype(np.complex64)  # LAL SFT kernel (-1)^k sinc(x)
        blocks.append(
            {
                "detector": det,
                "T_sft": t_sft,
                "k0": int(arr["k0"]),
                "t_start": np.asarray(arr["t_start"], dtype=np.float64),
                "bins": bins,
            }
        )
    return vernier.Data.from_arrays(
        blocks,
        noise=data.noise,
        sqrt_sn=data.sqrt_sn,
        masks=data.masks,
        timing=data._timing,
        band=data.band,
        window_gps=data.window_gps,
    )


def test_followup_signal_survives_and_artefacts_vetoed():
    """Real multi-detector CW signal survives zoomed follow-up; line & H1-only artefact are vetoed."""
    band = (200.0, 200.5)
    base = vernier.Data.synthetic(
        band,
        duration_days=4.0,
        detectors=("H1", "L1"),
        T_sft=1800.0,
        sqrt_sn=1.0,
        duty=1.0,
        seed=42,
        timing="analytic",
    )
    tref = 0.5 * (base.window_gps[0] + base.window_gps[1])

    # 1. Real astrophysical signal in BOTH H1 and L1 at 200.12 Hz (D = 12)
    f_sig = 200.12
    data = _add_coherent_signal_to_detectors(base, ("H1", "L1"), f_sig, h0=1.0 / 12.0, ref_time_gps=tref)

    # 2. Fake single-detector disturbance ONLY in H1 at 200.28 Hz (D = 8 -> loud in H1, silent in L1)
    f_h1_only = 200.28
    data = _add_coherent_signal_to_detectors(data, ("H1",), f_h1_only, h0=1.0 / 8.0, ref_time_gps=tref)

    # 3. Loud signal at 200.40 Hz overlapping a known detector-frame line mask
    f_line = 200.40
    data = _add_coherent_signal_to_detectors(data, ("H1", "L1"), f_line, h0=1.0 / 10.0, ref_time_gps=tref)

    design = _make_semicoh_design(data, band, n_seg=4, threshold=48.0)
    res = design.run(data, threads=1)
    assert len(res.candidates) >= 3

    # Known line mask covering f_line (with Doppler projection enabled, map f_line to detector frame)
    known_lines = [vernier.LineMask("H1", f_line - 0.03, f_line + 0.03)]
    fu = res.followup(
        data,
        design=design,
        line_masks=known_lines,
        cluster_df_hz=0.005,
        zoom_factor=4.0,
        threads=1,
    )
    assert isinstance(fu, vernier.FollowUpResult)
    assert fu.n_clusters >= 3
    assert "FollowUpResult:" in fu.summary()

    def _find_near(f_target: float) -> vernier.FollowUpCandidate:
        matches = [c for c in fu.candidates if abs(c.f - f_target) < 0.005]
        assert matches, f"No cluster found near {f_target} Hz in {fu.candidates}"
        return matches[0]

    c_sig = _find_near(f_sig)
    c_h1 = _find_near(f_h1_only)
    c_line = _find_near(f_line)

    assert c_sig.verdict == "SURVIVED", f"Expected signal to survive, got {c_sig}"
    assert c_sig.single_det_consistent is True
    assert c_sig.stat_zoom is not None and c_sig.N_zoom == 1
    assert c_sig.growth_ratio is not None and c_sig.growth_ratio > 1.3

    assert c_h1.verdict == "VETO_SINGLE_DET", f"Expected H1-only artefact vetoed, got {c_h1}"
    assert c_h1.single_det_consistent is False
    assert c_h1.single_det_stats["H1"] > c_h1.single_det_stats["L1"]

    assert c_line.verdict == "VETO_LINE", f"Expected known-line veto, got {c_line}"
    assert c_line.line_hit is not None

    assert len(fu.survivors) == 1
    assert abs(fu.survivors[0].f - f_sig) < 0.005


def test_followup_hw_injection_veto_without_data():
    """Clustering and HW-injection / line vetoes work directly on Candidates without Data."""
    cands = vernier.Candidates(
        {
            "f": np.array([108.857159, 108.857161, 60.0001, 150.25], dtype=np.float64),
            "fd": np.zeros(4, dtype=np.float64),
            "fdd": np.zeros(4, dtype=np.float64),
            "stat": np.array([129.2, 117.0, 95.0, 62.0], dtype=np.float32),
            "tile_id": np.zeros(4, dtype=np.int32),
            "chain": np.zeros((4, 1), dtype=np.float32),
        }
    )
    hw_cat = [{"name": "Pulsar 3", "f0_ref": 108.8571594, "fd": -1.46e-17, "ref_gps": 751680013.0}]
    lines = [vernier.LineMask("H1", 59.94, 60.06)]

    fu = vernier.followup(
        cands,
        data=None,
        line_masks=lines,
        hw_injections=hw_cat,
        cluster_df_hz=0.001,
        doppler_veto=False,
    )
    assert fu.n_raw == 4
    assert fu.n_clusters == 3  # 108.857159 and 108.857161 clustered together
    by_f = {round(c.f, 2): c for c in fu.candidates}
    assert by_f[108.86].verdict == "VETO_HW_INJ"
    assert by_f[108.86].n_members == 2
    assert by_f[60.00].verdict == "VETO_LINE"
    assert by_f[150.25].verdict == "SURVIVED"
    rows = fu.to_dicts()
    assert len(rows) == 3
    assert rows[0]["verdict"] == "VETO_HW_INJ"
