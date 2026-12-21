# SPDX-License-Identifier: GPL-3.0-or-later
"""Fetch and save a compact O4a public GWOSC snapshot for examples/gwosc_data.ipynb."""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import numpy as np
import vernier

DATA_DIR = Path(__file__).resolve().parent / "data"
SNAPSHOT_PATH = DATA_DIR / "o4a_snapshot.json"

# Clean 2-hour O4a stretch (4 x 1800 s SFTs) inside the high-duty May 2023 window
# shared with examples/hardware_injection.ipynb so GWOSC HDF5 files are cached once.
DEFAULT_GPS_START = 1369258218
DEFAULT_GPS_END = 1369265418
DEFAULT_BAND = (50.0, 125.0)


def fetch_o4a_snapshot(
    *,
    gps_start: int = DEFAULT_GPS_START,
    gps_end: int = DEFAULT_GPS_END,
    band: tuple[float, float] = DEFAULT_BAND,
    asd_width_hz: float = 0.25,
    save_path: Path | None = None,
) -> dict[str, Any]:
    """Fetch public O4a H1+L1 strain via ``vernier.gwosc.fetch`` and summarise ASD + line masks."""
    data = vernier.gwosc.fetch(
        detectors=("H1", "L1"),
        gps_start=gps_start,
        gps_end=gps_end,
        band=band,
        run="O4a",
        T_sft=1800.0,
        line_masks=True,
    )
    asd_masked = data.asd(band=band, width_hz=asd_width_hz)

    # Also build an unmasked Data view to show the effect of LVK line masks on narrow spectral lines
    unmasked_blocks = []
    for det in data.detectors:
        arr = data._arrays_by_det[det]
        unmasked_blocks.append(
            {
                "detector": det,
                "T_sft": data.T_sft,
                "k0": int(arr["k0"]),
                "t_start": np.asarray(arr["t_start"], dtype=np.float64),
                "bins": np.asarray(arr["bins"], dtype=np.complex64),
            }
        )
    data_unmasked = vernier.Data.from_arrays(
        unmasked_blocks,
        noise="running_median",
        masks=(),
        band=band,
    )
    asd_raw = data_unmasked.asd(band=band, width_hz=asd_width_hz)

    masks_out = []
    for m in data.masks:
        if m.f_hi >= band[0] and m.f_lo <= band[1]:
            masks_out.append(
                {
                    "detector": m.detector,
                    "f_lo": round(float(m.f_lo), 6),
                    "f_hi": round(float(m.f_hi), 6),
                }
            )

    def _clean(arr: np.ndarray) -> list[float | None]:
        return [round(float(x), 6) if np.isfinite(x) else None for x in arr]

    def _clean_asd(arr: np.ndarray) -> list[float | None]:
        return [float(f"{float(x):.5e}") if np.isfinite(x) else None for x in arr]

    result = {
        "vernier_version": vernier.__version__,
        "run": "O4a",
        "gps_start": int(gps_start),
        "gps_end": int(gps_end),
        "band_hz": [float(band[0]), float(band[1])],
        "T_sft": float(data.T_sft),
        "detectors": list(data.detectors),
        "n_sfts": {det: int(data.n_sfts[det]) for det in data.detectors},
        "window_gps": [float(data.window_gps[0]), float(data.window_gps[1])],
        "noise": data.noise,
        "layout_sha256": data.layout_sha256,
        "n_masks_in_band": len(masks_out),
        "masks": masks_out,
        "asd_width_hz": float(asd_width_hz),
        "asd": {
            "f_mid": _clean(asd_masked["f_mid"]),
            "harm_masked": _clean_asd(asd_masked["sqrt_sn"]),
            "harm_raw": _clean_asd(asd_raw["sqrt_sn"]),
            "per_detector_masked": {d: _clean_asd(v) for d, v in asd_masked["per_detector"].items()},
            "per_detector_raw": {d: _clean_asd(v) for d, v in asd_raw["per_detector"].items()},
        },
    }
    if save_path is not None:
        save_path.parent.mkdir(parents=True, exist_ok=True)
        save_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return result


def load_saved_snapshot() -> dict[str, Any]:
    """Load the precomputed O4a GWOSC snapshot JSON."""
    return json.loads(SNAPSHOT_PATH.read_text(encoding="utf-8"))


if __name__ == "__main__":
    snap = fetch_o4a_snapshot(save_path=SNAPSHOT_PATH)
    print(
        f"Saved O4a snapshot ({snap['n_sfts']}, {snap['n_masks_in_band']} masks in band) to {SNAPSHOT_PATH}"
    )
