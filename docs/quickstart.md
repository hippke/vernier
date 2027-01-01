# Quickstart

This walkthrough follows [`examples/quickstart.py`](../examples/quickstart.py) end to end. It runs on synthetic
stationary Gaussian noise with no external SFT files or LAL ephemeris installation required, and finishes in seconds on
a single CPU core.

The same walkthrough as a Jupyter notebook: [`examples/quickstart.ipynb`](../examples/quickstart.ipynb).

Run the full script directly from a built clone:

```bash
python examples/quickstart.py
```

## 1. Create and load SFT data

Vernier reads standard LAL SFT v2/v3 files. For testing or tutorials, `vernier.Data.synthetic` generates stationary
Gaussian SFTs in memory (`E[|X_k|^2] = T_sft * S_n / 2`), and `to_sfts()` writes them to disk so you can exercise the
exact same `load_sfts()` path used for real detector data:

```python
from pathlib import Path
import tempfile
import vernier

with tempfile.TemporaryDirectory(prefix="vernier_quickstart_") as tmp:
    work = Path(tmp)
    synth = vernier.Data.synthetic(
        (200.0, 200.5),
        duration_days=5.0,
        sqrt_sn=1.0,
        seed=42,
    )
    synth.to_sfts(work / "sfts")

    data = vernier.load_sfts(
        work / "sfts" / "*.sft",
        band=(200.0, 200.5),
        sqrt_sn=1.0,
        masks=[vernier.LineMask("H1", 200.45, 200.46)],
        timing="analytic",
    )
    print(data.summary())
```

Output:

```text
Data(sft_files): detectors=['H1', 'L1'], SFTs=(H1:242, L1:242), T_sft=1800 s, span=5.00 d, band=[200, 200.5] Hz (coverage [199.95, 200.55] Hz), noise=known, masks=1
```

For real LIGO/Virgo/KAGRA data, omit `sqrt_sn` to use running-median PSD estimation and set `timing="lal"` (requires
`pip install "vernier-gw[lal]"`) or point `timing` at a precomputed `vernier-timing/1` `.npz` file; see [Data & SFTs](data.md).

## 2. Specify the target

`vernier.Target` defines a directed continuous-wave search box for an isolated neutron star. Supplying `age_yr` sets
the physical spin-down bounds $\dot{f} \in [-f/\tau, 0]$ and $\ddot{f} \in [0, 5 f / \tau^2]$ automatically (or pass
explicit `fd` / `fdd` tuples):

```python
import vernier

target = vernier.Target(
    ra="23h23m27.9s",
    dec="+58d48m42s",
    f=(200.0, 200.5),
    age_yr=330.0,
    name="Synthetic Cas A",
)
print(target.summary())
```

Output:

```text
Target(Synthetic Cas A): ra=6.1238 rad (350.87 deg), dec=1.0265 rad (58.81 deg), f=[200, 200.5] Hz, age=330 yr, fd=[-1.925e-08, 0.000e+00] Hz/s, fdd=[0.000e+00, 9.244e-18] Hz/s^2
```

## 3. Plan and certify the search

`vernier.plan_search` chooses the stage ladder that maximises certified sensitivity depth $D_P$ within your compute
budget (`"1 core-s"`, `"10 core-hours"`, `"2 gpu-hours"`, `"1e13 ops"`, etc.) and attaches an outward-rounded interval
arithmetic certificate before any data are read:

```python
import vernier

data = vernier.Data.synthetic((200.0, 200.5), duration_days=5.0, sqrt_sn=1.0, seed=42)
target = vernier.Target(ra="23h23m27.9s", dec="+58d48m42s", f=(200.0, 200.5), age_yr=330.0, name="Synthetic Cas A")

design = vernier.plan_search(target, data, budget="1 core-s", device="cpu", time_limit_s=10.0)
print(design.summary())
print()
print(design.certificate.summary())
```

Output:

```text
Design(sc_bcc, device=cpu): D90 >= 11.00 (certified)
  band   : [200, 200.5] Hz, 1 tile(s)
  stages : INCOH_DIRECT(N=3, T=30.68h) -> COH_SEGCOMB(N=2, T=40.26h) -> COH_SEGCOMB(N=1, T=118.87h) -> COH_SEGCOMB(N=1, T=118.87h)
  cost   : 0.574 core-s, est. RAM 292.5 MiB
  P_FA   : <= 0.009999 (alpha = 0.01)

Certificate (4 stages)
  certified depth : D90 >= 11.00 (P_det >= 0.9000, target 0.9)
  false alarm     : P_FA <= 0.009999 (alpha = 0.01)
  assumptions     : noise=gaussian_stationary_known_floors, timing=exact_timing_tables, guarantee=per_source
  numerics        : arb (certified atlas row) (128 bits)
  plan sha256     : e52e1a114338ac51...
```

## 4. Run with checkpoint and resume

`design.run()` verifies that the plan and data-layout hashes match the certificate and executes the search in C (or
CUDA with `device="gpu"`). Passing `checkpoint=...` writes per-tile checkpoints so interrupted runs resume cleanly:

```python
from pathlib import Path
import tempfile
import vernier

data = vernier.Data.synthetic((200.0, 200.5), duration_days=5.0, sqrt_sn=1.0, seed=42)
target = vernier.Target(ra="23h23m27.9s", dec="+58d48m42s", f=(200.0, 200.5), age_yr=330.0)
design = vernier.plan_search(target, data, budget="1 core-s", device="cpu", time_limit_s=10.0)

with tempfile.TemporaryDirectory() as tmp:
    ckpt = Path(tmp) / "run_noise"
    noise_res = design.run(data, threads=1, checkpoint=ckpt)
    print(noise_res.summary())

    resumed = design.run(data, threads=1, checkpoint=ckpt)
    print(f"Resumed: {resumed.n_resumed}/{resumed.n_tiles} tiles from checkpoint")
```

Output:

```text
SearchResult [certified]
  candidates : 0 (loudest: none)
  tiles      : 1 done (0 resumed)
  runtime    : wall 4.32 s, cpu 2.31 s, peak RSS 420.5 MiB
Resumed: 1/1 tiles from checkpoint
```

## 5. Strain sensitivity, signal injection, and recovery

Combine the certified depth with the dataset's amplitude spectral density $\sqrt{S_n(f)}$ via `vernier.sensitivity`,
and verify end-to-end recovery with a software-injected continuous wave (`vernier.inject`):

```python
from pathlib import Path
import tempfile
import vernier

data = vernier.Data.synthetic((200.0, 200.5), duration_days=5.0, sqrt_sn=1.0, seed=42)
target = vernier.Target(ra="23h23m27.9s", dec="+58d48m42s", f=(200.0, 200.5), age_yr=330.0)
design = vernier.plan_search(target, data, budget="1 core-s", device="cpu", time_limit_s=10.0)

sens = vernier.sensitivity(design, data, band_width=0.25)
print(sens.summary())

signal = vernier.Injection.from_depth(
    depth=4.0,
    sqrt_sn=1.0,
    f=200.25,
    fd=-1.0e-10,
    cosi=0.8,
    psi=0.2,
    phi0=1.0,
)
with tempfile.TemporaryDirectory() as tmp:
    inj_res = vernier.inject(design, data, signal, threads=1, prep_cache=Path(tmp) / "prep_cache")
    print(inj_res.summary())
    rec = inj_res.recovered[0]
    assert rec is not None
    print(f"Injected f={signal.f:.6f} Hz -> recovered f={rec['f']:.6f} Hz (|df|={abs(rec['f'] - signal.f):.2e} Hz, stat={rec['stat']:.1f})")
```

Output:

```text
Sensitivity(D90=11.00, band=[200, 200.5] Hz, 2 sub-band(s)): median h0=9.091e-02 (range 9.091e-02 .. 9.091e-02)
InjectionResult: 1/1 detected (100.0%, match_df=0.001 Hz, candidates=692538)
Injected f=200.250000 Hz -> recovered f=200.249999 Hz (|df|=9.32e-07 Hz, stat=12682.8)
```

## 6. Browse the certified design atlas

Vernier ships a bundled atlas of 781 certified designs (665 rows in `frontier.jsonl` plus 116 antenna-demodulated
`'f'` variants) across the full cost–sensitivity frontier:

```python
import vernier

a = vernier.atlas()
print(a.summary())
print("Best at <= 1e15 ops:", a.best(max_cost=1e15).summary())
```

Output:

```text
Atlas(781 entries, 781 certified): shapes=['azf_zoom', 'coherent_prefix', 'fdmt_subcoh_zoom', 'mtf', 'sc_bcc', 'ss_chain'], D90=[0.35, 138.04], C_incl=[8.57e+07, 1.79e+26]
Best at <= 1e15 ops: sj-n3-e1500-r0-n3_k6_fex1_st4-f [mtf, certified]: D90=35.83, C_incl=9.944e+14, 6 stages, T_read=136.5 d, RAM=12.77 GiB
```

## Next steps

- For real LIGO/Virgo/KAGRA SFTs, line masks, and per-band checkpointing, see [`examples/real_data.py`](../examples/real_data.py) and [Data & SFTs](data.md).
- For the full set of classes and parameters, see the [Python API reference](api.md).
- For CUDA execution, see [GPU execution](gpu.md).
