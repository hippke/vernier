#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Vernier quickstart: synthetic SFTs, plan + certify, search, inject & recover.

Runs end-to-end on synthetic stationary Gaussian noise with no external data or
LAL ephemeris files required, finishing in a few seconds on a laptop.
"""
from __future__ import annotations

from pathlib import Path
import tempfile
import time

import vernier


def main() -> None:
    t0 = time.monotonic()

    # 1. Generate 5 days of synthetic H1+L1 SFTs in [200.0, 200.5] Hz, save them
    #    as standard LAL SFT v3 files, and reload via load_sfts().
    with tempfile.TemporaryDirectory(prefix="vernier_quickstart_") as tmp:
        work = Path(tmp)
        synth = vernier.Data.synthetic((200.0, 200.5), duration_days=5.0, sqrt_sn=1.0, seed=42)
        synth.to_sfts(work / "sfts")

        data = vernier.load_sfts(
            work / "sfts" / "*.sft",
            band=(200.0, 200.5),
            sqrt_sn=1.0,
            masks=[vernier.LineMask("H1", 200.45, 200.46)],
            timing="analytic",
        )
        print("1. Data loaded:")
        print("  ", data.summary())

        # 2. Describe a directed isolated neutron-star target.
        target = vernier.Target(
            ra="23h23m27.9s",
            dec="+58d48m42s",
            f=(200.0, 200.5),
            age_yr=330.0,
            name="Synthetic Cas A",
        )
        print("\n2. Target:")
        print("  ", target.summary())

        # 3. Plan and certify an optimal search for the compute budget.
        design = vernier.plan_search(target, data, budget="1 core-s", device="cpu", time_limit_s=10.0)
        print("\n3. Planned & certified design:")
        print(design.summary())
        assert design.certificate is not None
        print("\n" + design.certificate.summary())

        # 4. Run the certified search on noise with checkpointing, then verify resume.
        ckpt = work / "run_noise"
        noise_res = design.run(data, threads=2, checkpoint=ckpt)
        print("\n4. Certified noise search:")
        print(noise_res.summary())

        resumed = design.run(data, threads=2, checkpoint=ckpt)
        print(f"   Resumed run: {resumed.n_resumed}/{resumed.n_tiles} tiles read from checkpoint")

        # 5. Compute certified strain sensitivity h0(f) = sqrt(S_n(f)) / D90.
        sens = vernier.sensitivity(design, data, band_width=0.25)
        print("\n5. Certified strain sensitivity:")
        print("  ", sens.summary())

        # 6. Inject a simulated continuous-wave signal and recover it end to end.
        signal = vernier.Injection.from_depth(
            depth=4.0,
            sqrt_sn=1.0,
            f=200.25,
            fd=-1.0e-10,
            cosi=0.8,
            psi=0.2,
            phi0=1.0,
        )
        cache_dir = work / "prep_cache"
        inj_res = vernier.inject(design, data, signal, threads=2, prep_cache=cache_dir)
        print("\n6. Signal injection & recovery:")
        print("  ", inj_res.summary())
        if inj_res.recovered[0] is not None:
            rec = inj_res.recovered[0]
            print(
                f"   Injected f={signal.f:.6f} Hz -> recovered f={rec['f']:.6f} Hz "
                f"(|df|={abs(rec['f'] - signal.f):.2e} Hz, stat={rec['stat']:.1f})"
            )

        # 7. Browse Vernier's shipped certified design atlas.
        a = vernier.atlas()
        print("\n7. Certified design atlas:")
        print("  ", a.summary())
        print("   Best at <= 1e15 ops:", a.best(max_cost=1e15).summary())

    print(f"\nQuickstart completed in {time.monotonic() - t0:.2f} s.")


if __name__ == "__main__":
    main()
