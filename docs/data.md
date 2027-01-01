# Data, SFTs, and Real-Data Workflows

Vernier reads multi-detector Short Fourier Transforms (SFTs) natively in C — no LAL runtime installation is required
when precomputed timing tables are provided, and `lalsuite` is an optional extra for generating barycentring tables on
the fly.

## Loading SFTs

### LAL SFT v2 / v3 files

Use `vernier.load_sfts` (alias for `vernier.Data.from_sfts`) with file paths, directories, or glob patterns:

```python
# Requires SFT files on disk and lalsuite (or a precomputed timing.npz)
import vernier

data = vernier.load_sfts(
    "data/H1/*.sft",
    "data/L1/*.sft",
    band=(190.0, 210.0),
    noise="running_median",
    timing="lal",  # or path to a vernier-timing/1 .npz file
)
print(data.summary())
```

Both single-SFT and merged multi-SFT LAL v2/v3 files are supported. Detector ordering (`detectors=("H1", "L1")`) is
auto-detected from the SFT headers if omitted.

### In-memory arrays and synthetic data

For programmatic inputs or tests, construct a `Data` object from complex64 NumPy arrays (`Data.from_arrays`) or
generate stationary Gaussian SFTs in memory (`Data.synthetic`):

```python
import numpy as np
import vernier

# 1. Synthetic SFTs in memory (E[|X_k|^2] = T_sft * S_n / 2)
synth = vernier.Data.synthetic(
    (200.0, 200.5),
    duration_days=2.0,
    detectors=("H1", "L1"),
    T_sft=1800.0,
    sqrt_sn=1.0,
    duty=0.85,
    seed=7,
)
print(synth.summary())

# 2. Construct from complex64 NumPy arrays (non-finite values are rejected)
n_sft, n_bins = 24, 180
rng = np.random.default_rng(0)
re = rng.normal(0.0, np.sqrt(1800.0 / 4.0), size=(n_sft, n_bins))
im = rng.normal(0.0, np.sqrt(1800.0 / 4.0), size=(n_sft, n_bins))
arr = (re + 1j * im).astype(np.complex64)
ts = 1368975618.0 + np.arange(n_sft, dtype=np.float64) * 1800.0

from_arr = vernier.Data.from_arrays(
    {"H1": {"t_start": ts, "bins": arr}},
    T_sft=1800.0,
    k0=int(200.0 * 1800.0),
    sqrt_sn=1.0,
    timing="analytic",
)
print(from_arr.summary())
```

`Data.from_arrays` and the C SFT ingress path reject `NaN` and `Inf` bins with an explicit error so corrupted inputs
never silently propagate.

## Noise normalisation and ingress scaling

Vernier follows the LAL SFT convention $\mathbb{E}[|X_k|^2] = T_{\mathrm{sft}} S_n / 2$, where $\sqrt{S_n}$ is the
single-sided amplitude spectral density (ASD) in $\mathrm{Hz}^{-1/2}$.

- **`noise="running_median"`** (default when `sqrt_sn` is omitted): estimates $S_n$ per SFT and frequency bin from a
  running median of $|X_k|^2$ (default window 101 bins). Use this for real detector data. The plan key
  `prep.median_bias` selects the estimator:
  - `"unbiased"` (default for running-median plans): the lower median of the window's other bins (the bin itself left
    out), scaled by the exact order-statistic factor $1/\mathbb{E}[1/X_{(q:W-1)}]$ and a small correction for the
    correlation of the per-SFT weight with the whitened powers. The statistic scale in Gaussian noise is
    $0.9995 \pm 0.0007$, on 18 line-free O4a bands $0.9997$ (band scatter 0.0014).
  - `"lal"`: the conventional median of the window including the bin, divided by the LAL median-to-mean bias. Its
    statistic is $\approx 1.0115$ times too large (Jensen, self-inclusion, weight correlation), which raises the
    false-alarm probability of a fixed coherent threshold by 1.3-1.6x (N = 1) to 2-3x (N = 47 segments). Set it only
    to reproduce runs made before the default change.

  The key has no effect with `noise="known"`; `vernier.plan_search(..., median_bias=...)` writes it into
  running-median plans.
- **`noise="known"`** (default when `sqrt_sn` is provided): divides by the supplied per-detector (or per-SFT) ASD floor.
  Required for stationary-noise pre-run certificates.

On ingress in C, raw SFT bins (which can have amplitudes $\sim 10^{-22}$ in real LIGO data, where $|X_k|^2 \sim 10^{-44}$
would underflow to fp32 denormals) are rescaled to unit noise in **fp64** before any fp32 squaring, median, or FFT.

## Detector-frame line masks

Attach static or time-limited frequency vetoes with `vernier.LineMask`:

```python
import vernier

data = vernier.Data.synthetic((59.5, 60.5), duration_days=1.0, sqrt_sn=1.0, seed=1)

# Static masks (t_lo = t_hi = 0.0 applies across the entire observation span)
# and a time-limited mask over a specific GPS interval
t0, t1 = data.window_gps
masked = data.with_masks(
    vernier.LineMask("H1", 59.95, 60.05),
    vernier.LineMask("L1", 59.95, 60.05),
    vernier.LineMask("H1", 60.20, 60.22, t_lo=t0 + 3600.0, t_hi=t0 + 7200.0),
)
print(masked.summary())
print("Layout hash changes with masks:", data.layout_sha256 != masked.layout_sha256)
```

Masked bins are zeroed in the detector frame before barycentring. Masks are hashed into `data.layout_sha256`, so
changing a mask invalidates any certificate computed for a different mask set.

Two consequences matter for real data:

- **Injections.** `inject=` / `vernier.inject` add the signal to the prepared (whitened, masked) band series with a
  band-averaged amplitude: exact for `noise="known"` without masks, but the signal part inside masked bins is not
  removed and the running-median whitening is not applied to it. For masked or running-median data, add the signal to
  the SFT bins instead (`vernier.sftinject`: `read_band_arrays`, `SFTInjector(...).inject(injections)`, then run on
  `Data.from_arrays` / a `source: arrays` data set without `inject=`); this is what a real signal sees.
- **Noise normalisation.** Zeroed bins lower the noise of every template whose track crosses a mask, so these templates
  run below the design false-alarm rate and lose detection probability (strongly in semi-coherent stages). The plan
  key `prep.mask_fill = "noise"` (`vernier.plan_search(..., mask_fill="noise")`; CPU and GPU prep) fills masked bins
  with deterministic unit-variance Gaussian noise, a function of the plan's `rng.seed`, the detector, the SFT start and
  the bin (the same value in every tile, run and backend), which restores the unit-noise normalisation; the signal
  inside masked bins stays removed. Use it consistently for the search and its upper-limit injections. Default:
  `"zero"` (zero fill, unchanged); without masks both settings give identical results. The research switches
  `VERNIER_MASK_FILL` / `VERNIER_MASK_FILL_SEED` were replaced by the plan key; a run that still sets one of them is
  refused.

## Barycentring timing tables

To transform detector-frame SFTs to the solar-system barycentre (SSB), Vernier uses fp64 cubic-Hermite timing tables
giving the SSB arrival-time delay $\Delta t(t)$, its derivative, and the antenna-pattern functions $a(t), b(t)$ on a
regular detector-time grid covering the SFT span with at least 600 s of margin on both sides. A 600 s grid matches LAL
to $< 3 \times 10^{-7}\,$s.

Three timing sources are supported:

1. **`timing="lal"`** (default for `load_sfts`): computes timing tables directly via `lalpulsar` (requires
   `pip install -e ".[lal]"`).
2. **`timing="path/to/timing.npz"`**: loads a precomputed `vernier-timing/1` `.npz` file saved with
   `vernier.ephem.save_timing(...)`. This allows running searches on machines or compute nodes without `lalsuite`.
3. **`timing="analytic"`**: analytic JKS (1998) / LAL detector antenna patterns (`a(t), b(t)` matching LAL
   `ComputeMultiAMCoeffs` to $< 10^{-5}$ for H1, L1, V1, K1, G1) paired with a Keplerian Earth-orbit + WGS84 rotation
   Roemer delay, for synthetic benchmarks, tutorials, and unit tests without `lalsuite`. Because the Keplerian orbit
   omits planetary barycentre perturbations ($\sim 3\text{--}5\,$s), real detector SFTs always require `timing="lal"` or
   a precomputed DE405/DE440 `vernier-timing/1` table.

## The `vernier-data/1` JSON format and layout hash

For CLI runs (`vernier run PLAN --cert CERT --data dataset.json`) or reproducible archival workflows, datasets can be
described by a `vernier-data/1` JSON file and loaded via `Data.from_description("dataset.json")`:

```json
{
  "schema": "vernier-data/1",
  "source": "sft_files",
  "sft_paths": ["sft/H1_1800SFT.sft", "sft/L1_1800SFT.sft"],
  "detectors": ["H1", "L1"],
  "noise": {"kind": "running_median", "bins": 101},
  "timing": {"file": "timing.npz"},
  "masks": [
    {"det": "H1", "f_lo": 59.9, "f_hi": 60.1, "t_lo": 0, "t_hi": 0}
  ],
  "provenance": {"run": "O4a", "note": "GWOSC narrow-band SFTs"}
}
```

Relative paths inside `vernier-data/1` are resolved relative to the JSON file itself. `source` may be `"sft_files"`
(LAL SFT v2/v3) or `"npz"`. `noise` may be `{"kind": "known", "sqrt_sn": [...]}` or
`{"kind": "running_median", "bins": 101}`. `timing` may reference a `vernier-timing/1` `.npz` file or
`{"lal": {"dt": 600, "ephem": "DE405", "span_gps": [t0, t1]}}`.

Every dataset produces a deterministic SHA-256 **layout hash** (`data.layout_sha256`, matching `vn_data_layout_sha256`
in C) over detector names, `T_sft`, SFT count, noise mode and floors, little-endian int64 GPS nanosecond timestamps,
and line masks.

## Real-data GWOSC / O4a workflow

To download public GWOSC strain data directly and build narrow-band 1800-s SFTs with science-segment selection
(`CW_CAT1`), glitch self-gating, and public instrumental line masks, install the optional `[gwosc]` extra
(`pip install -e ".[gwosc]"`) and call `vernier.gwosc.fetch(...)`:

```python
import vernier

data = vernier.gwosc.fetch(
    ("H1", "L1"),
    gps_start=1368979913,
    gps_end=1369000000,
    band=(108.0, 110.0),
    run="O4a",
)
print(data.summary())
```

Downloads are streamed, resumable, and cached under `~/.cache/vernier/gwosc` (or `$VERNIER_CACHE/gwosc`).

[`examples/real_data.py`](../examples/real_data.py) provides a complete template for a directed search on public LIGO
O4a SFTs (targeting the supernova remnant Vela Jr. / G266.2–1.2 with line masks, per-band checkpointing, and optional
empirical 95 % upper limits):

```bash
# Requires real H1/L1 SFT files and lalsuite or a precomputed timing.npz
python examples/real_data.py \
    --h1-sfts "data/H1/*.sft" \
    --l1-sfts "data/L1/*.sft" \
    --band 190 210 \
    --budget "4 gpu-hours" \
    --device gpu \
    --band-width 2.0 \
    --out-dir runs/velajr_o4a \
    --measure-ul
```

Key real-data practices illustrated in `examples/real_data.py`:

- Pass `noise="running_median"` and attach known instrumental lines via `LineMask` (power mains, calibration lines,
  violin modes, comb lines).
- Persist the planned `Design` and `Certificate` (`design.save(...)`) before starting execution.
- Use `band_width=...` together with `checkpoint=...` and `resume=True` so wide-band runs checkpoint per sub-band and
  resume cleanly after interruptions.
- Because real noise is non-Gaussian, complement the pre-run certificate (`vernier.sensitivity`) with an empirical
  injection upper-limit campaign (`vernier.upper_limit(..., prep_cache=...)`), which reuses the prepared barycentred
  band series across injection depths.
