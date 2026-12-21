#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Directed continuous-wave search sketch on public LIGO O4a data (Vela Jr.).

This example illustrates a complete real-data workflow using Vernier's high-level
Python API:

1. Load narrow-band H1 and L1 SFT files (e.g., produced from public GWOSC O4a
   strain) and attach instrumental line masks.
2. Define the astrophysical target (supernova remnant Vela Jr. / G266.2-1.2).
3. Plan and certify an optimal multi-stage search for a chosen compute budget
   on GPU or CPU, and print the pre-run certificate and strain sensitivity.
4. Run the search with per-band checkpointing so an interrupted job resumes
   automatically where it left off.
5. Inspect and save the surviving candidates, and measure an empirical 95 %
   strain upper limit via synthetic signal injections.

Note: This script expects real SFT files and either ``lalsuite`` (``lalpulsar``)
or a precomputed ``vernier-timing/1`` timing table (``timing.npz``). It is a
template for real observing runs and is not executed in the fast unit test suite.
"""
from __future__ import annotations

import argparse
from pathlib import Path

import vernier


def load_line_masks(csv_path: Path | None, detector: str) -> list[vernier.LineMask]:
    """Optional helper to load a two-column (f_lo, f_hi) CSV of known detector lines."""
    if csv_path is None or not csv_path.is_file():
        return []
    masks: list[vernier.LineMask] = []
    for line in csv_path.read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(",")
        f_lo, f_hi = float(parts[0]), float(parts[1])
        masks.append(vernier.LineMask(detector=detector, f_lo=f_lo, f_hi=f_hi))
    return masks


def main() -> None:
    ap = argparse.ArgumentParser(description="O4a directed CW search example (Vela Jr.)")
    ap.add_argument("--h1-sfts", required=True, help="Path or glob for H1 SFT files (e.g. 'data/H1/*.sft')")
    ap.add_argument("--l1-sfts", required=True, help="Path or glob for L1 SFT files (e.g. 'data/L1/*.sft')")
    ap.add_argument("--timing", default="lal", help="Path to vernier-timing/1 .npz file or 'lal' (default: lal)")
    ap.add_argument("--h1-lines", type=Path, default=None, help="Optional CSV of H1 line masks (f_lo,f_hi)")
    ap.add_argument("--l1-lines", type=Path, default=None, help="Optional CSV of L1 line masks (f_lo,f_hi)")
    ap.add_argument("--band", type=float, nargs=2, default=(190.0, 210.0), metavar=("F_LO", "F_HI"))
    ap.add_argument("--budget", default="4 gpu-hours", help="Compute budget (e.g. '4 gpu-hours', '50 core-hours')")
    ap.add_argument("--device", default="gpu", choices=("cpu", "gpu", "auto"))
    ap.add_argument("--threads", type=int, default=4, help="CPU threads per worker")
    ap.add_argument("--band-width", type=float, default=2.0, help="Checkpoint sub-band width in Hz")
    ap.add_argument("--out-dir", type=Path, default=Path("runs/velajr_o4a"))
    ap.add_argument("--measure-ul", action="store_true", help="Also run an injection upper-limit campaign")
    args = ap.parse_args()

    f_lo, f_hi = float(args.band[0]), float(args.band[1])

    # 1. Load SFTs and attach known detector line masks (running-median PSD by default).
    masks = [
        vernier.LineMask("H1", 59.9, 60.1),  # 60 Hz power mains example
        vernier.LineMask("L1", 59.9, 60.1),
        *load_line_masks(args.h1_lines, "H1"),
        *load_line_masks(args.l1_lines, "L1"),
    ]
    data = vernier.load_sfts(
        args.h1_sfts,
        args.l1_sfts,
        band=(f_lo, f_hi),
        noise="running_median",
        masks=masks,
        timing=args.timing,
    )
    print(data.summary())

    # 2. Describe the directed target: Vela Jr. (G266.2-1.2, age >= 700 yr).
    target = vernier.Target(
        ra="08h52m01.4s",
        dec="-46d17m53s",
        f=(f_lo, f_hi),
        age_yr=700.0,
        braking_index=(2.0, 7.0),
        name="Vela Jr.",
    )
    print(target.summary())

    # 3. Plan and certify the search for the requested compute budget.
    design = vernier.plan_search(
        target,
        data,
        budget=args.budget,
        device=args.device,
        alpha=0.01,
        p_det=0.95,
    )
    print("\n" + design.summary())
    assert design.certificate is not None
    print("\n" + design.certificate.summary())

    # Persist the design + certificate before starting execution.
    design.save(args.out_dir / "design")

    # Estimate certified strain sensitivity h0(f) = sqrt(S_n(f)) / D95 per 1-Hz band.
    sens = vernier.sensitivity(design, data, band_width=1.0)
    print("\n" + sens.summary())

    # 4. Execute with per-band checkpoint & resume (re-running skips completed bands).
    result = design.run(
        data,
        threads=args.threads,
        device=args.device,
        checkpoint=args.out_dir / "search",
        resume=True,
        band_width=args.band_width,
    )
    print("\n" + result.summary())

    # 5. Inspect loudest candidates and save outputs.
    if result.candidates:
        print("\nTop 10 candidates:")
        for cand in result.candidates.top(10):
            print(
                f"  f={cand['f']:.6f} Hz  fd={cand['fd']:.3e} Hz/s  "
                f"stat={cand['stat']:.2f}  tile={cand['tile']}"
            )
    result.save(args.out_dir / "result")

    # 6. Optional: measure empirical 95 % upper limits via synthetic signal injections.
    if args.measure_ul:
        ul = vernier.upper_limit(
            design,
            data,
            level=0.95,
            n_per_depth=24,
            band_width=1.0,
            threads=args.threads,
            device=args.device,
            prep_cache=args.out_dir / "prep_cache",
        )
        print("\n" + ul.summary())


if __name__ == "__main__":
    main()
