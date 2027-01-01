# Performance

All performance numbers on this page are taken directly from the accompanying paper (Hippke, in preparation) and
measured on Vernier's C/CUDA engine, with the hardware and methodology stated for each table. Estimates are labelled
explicitly.

## Reference benchmark setup

- **Search model**: one-year directed search for an isolated neutron star ($f \in [20, 1500]\,\mathrm{Hz}$,
  $\dot{f} \in [-f/\tau, 0]$, $\ddot{f} \in [0, 5f/\tau^2]$, characteristic age $\tau = 330\,\mathrm{yr}$), two
  detectors, Gaussian noise with the gapped LIGO O3 duty pattern (~0.75 duty factor), box false-alarm probability $\alpha = 0.01$, detection
  depth $D_{90}$ at $90\,\%$ recovery over isotropic orientations.
- **Reference CPU**: one core of an **AMD EPYC 4565P** (Zen 5, boost disabled, 4.3 GHz; single-core STREAM Copy
  bandwidth 38.7 GB/s; single-core AVX2 FMA peak 137 Gflop/s; median sustained throughput on certified designs
  33 Gop/s, range 27–60 Gop/s).
- **Measured GPUs**: one **NVIDIA A100** (40 GB) and one **NVIDIA RTX 5060** (8 GB card, run with a 3.4 GB VRAM budget).
- **Estimated GPU**: **NVIDIA B200** (bandwidth-scaled estimate from the A100 measurements; not directly measured).

## Speed-up against published pipelines (measured, single CPU core)

In the one-year directed search (Gaussian noise with the observing gaps of O3), each published pipeline's depth is
matched by an injection-measured Vernier 0.2.0 design and both run on the same single AMD EPYC 4565P core:

| Published search pipeline | $D_{90}$ ($\mathrm{Hz}^{-1/2}$) | Published | Vernier (1 CPU core) | Vernier (A100) | Speed-up (CPU) |
|---|---|---|---|---|---|
| PyStoch (radiometer) | 5.4 | 12.1 h | 1.0 s | 0.40 s | $4.4 \times 10^4\times$ |
| Viterbi (public code) | 9.1 | 15.4 h | 2.5 s | 1.0 s | $2.2 \times 10^4\times$ |
| FrequencyHough (public CPU) | 45.1 | $1.47 \times 10^4$ h | 3.8 h | 0.60 h | $3800\times$ |
| Weave (LVK O4a) | 94.9 | $1.00 \times 10^7$ h | $1.43 \times 10^4$ h | 469 h | $700\times$ |
| Einstein@Home (GCT + 4) | 107.2 | $6.53 \times 10^7$ h | $6.25 \times 10^4$ h | $1.32 \times 10^3$ h | $1000\times$ |

The speed-up combines fewer operations (multi-stage pruning: $22\times$ over Weave, $20\times$ over Einstein@Home,
$61\times$ over public FrequencyHough, $1700\times$ over PyStoch, at uniform kernel prices) with faster kernels.

For frequency-wandering sources on the dual-harmonic Viterbi benchmark (50 days, 10 × 5-day segments, $f_\star = 100.1\,\mathrm{Hz}$,
measured single-threaded on an **Intel Core i5-13500 P-core at 4.0 GHz**): a full-band dual-harmonic search takes
**1.05 s** in Vernier (`MAXPLUS_TRACK`, with the max-plus recursion itself taking **4 ms**) versus 2.0 s (recursion
0.2 s) in a standalone reference implementation, with detection efficiencies matching to within 2 percentage points.

## Measured sensitivity vs. wall-clock time on CPU (AMD EPYC 4565P, 1 core)

Measured with Vernier 0.2.0 on one AMD EPYC 4565P core (4.3 GHz; consecutive tiles for small and medium budgets,
sampled tiles and frequency slices for deep budgets; vendored AVX-512 FFTW with the shipped PATIENT wisdom, see below).
$D_{90}$ is measured with software injections (300 sources per design, exact antenna patterns, detection at the final
stage) and lies 1.03–1.9× above the certified depth. Points on the speed envelope:

| Single-core wall-clock time (measured) | Measured $D_{90}$ ($\mathrm{Hz}^{-1/2}$) |
|---|---|
| 0.18 s | 3.2 |
| 0.98 s | 5.4 |
| 2.2 s | 8.3 |
| 6.4 s | 13.8 |
| 21 s | 16.5 |
| 50 s | 19.6 |
| 2.8 min | 23.9 |
| 21 min | 33.5 |
| 1.2 core-h | 38.0 |
| 4.3 core-h | 45.8 |
| 37 core-h | 55.3 |
| 267 core-h | 67.7 |
| 642 core-h | 74.9 |
| 3233 core-h | 84.9 |
| $1.4 \times 10^{4}$ core-h | 95.0 |
| $1.3 \times 10^{5}$ core-h | 113.2 |
| $1.3 \times 10^{5}$ core-h | 113.6 |
| $6.1 \times 10^{5}$ core-h | 127.9 |
| $1.2 \times 10^{6}$ core-h | 133.6 |
| $2.5 \times 10^{6}$ core-h | 135.6 |
| $3.2 \times 10^{6}$ core-h | 135.8 |
| $2.3 \times 10^{7}$ core-h | 137.6 |

The curve is smooth from $D_{90} \approx 10$ at $10^{11}$ operations (3 s) to $D_{90} \approx 138$ at
$3 \times 10^{21}$ operations, within 4 % of the proven unlimited-cost ceiling $141.0 \le D_{90} < 143.0\,\mathrm{Hz}^{-1/2}$
of a one-year directed survey. Designs shown fit 64 GiB of memory per process. Because tiles are independent, searches
scale linearly across cores and cluster nodes.

## Measured GPU performance (and B200 estimate)

Wall-clock time on one GPU for the same final plan set (full search time = number of tiles × mean measured tile
time; $D_{90}$ from the CPU injection measurements of the same plans):

| Hardware | Type | Selected points (wall-clock time $\to$ $D_{90}$) | Speed-up vs. 1 EPYC 4565P core at equal $D_{90}$ |
|---|---|---|---|
| **NVIDIA A100** (40 GB) | **Measured** | 6 s $\to$ 16.5; 7 min $\to$ 38.0; 5.2 h $\to$ 55.3; 52 h $\to$ 84.9; $2.4 \times 10^4$ h $\to$ 133.5; $8.6 \times 10^5$ h $\to$ 137.6 | 4–62× plan for plan between $D_{90} \approx 16$ and 95 (~1× at the lowest depths) |
| **NVIDIA RTX 5060** (3.4 GB VRAM budget) | **Measured** | $2.1 \times 10^6$ h $\to$ 137.6 | 8–13× between $D_{90} = 68$ and 95 |
| **NVIDIA B200** | **Estimated** (not measured) | A100 times / 5.1 | Bandwidth-scaled from A100 ($8.0 / 1.555\,\mathrm{TB\,s}^{-1}$; uncertain by a factor of a few) |

## Certified operation-count frontier (`b` units)

Counting elementary random-access-machine operations (`b`, including the 202 ops/sample vectorised barycentring pass)
on stationary Gaussian data, the planner's picks at the standard budgets (`vernier.plan`, objective `b_incl`, price
table `paper-M2`, default per-tile box, Vernier 0.2.0) certify:

| Operations $C_{\mathrm{incl}}$ (`b`) | Certified $D_{90}$ ($\mathrm{Hz}^{-1/2}$) | Ladder shape of the pick |
|---|---|---|
| $10^8$ | 0.38 | `azf_zoom` (adaptive coherent zoom) |
| $10^{10}$ | 3.16 | `ss_chain` (StackSlide chain, antenna 'f') |
| $10^{12}$ | 15.06 | `fdmt_subcoh_zoom` (FDMT tree + StackSlide + coherent zoom) |
| $10^{14}$ | 27.17 | `mtf` (multi-stage, antenna 'f') |
| $10^{16}$ | 51.98 | `mtf` (multi-stage, antenna 'f') |
| $10^{18}$ | 73.29 | `mtf` (multi-stage, antenna 'f') |
| $10^{20}$ | 99.6 | `sc_bcc` ($A_3^*$ lattice ladder) |

The deepest certified atlas designs (`coherent_prefix`, $1.6 \times 10^{22}$ to $1.8 \times 10^{26}$ b) reach
$D_{90} = 124$-$138$. On single-core wall-clock time (AMD EPYC 4565P), wall-clock-optimal ladders replace the stage-0
FDMT tree with a cache-tiled full-bank StackSlide sum from about $3 \times 10^3$ core-hours ($10^{18}$ operations) upward.

## Tuning for your machine

### Host calibration (`vernier calibrate`)

To let the planner pick the fastest design on your specific CPU rather than using the default reference price table,
calibrate a local price table once:

```bash
vernier calibrate --host mybox --out mybox_prices.json --wisdom mybox_fftw.wisdom
```

Pass `--prices mybox_prices.json` to `vernier plan` or `prices="mybox_prices.json"` to `vernier.plan_search(...)`.
Use `--quick` for a fast reduced-grid calibration.

### FFTW wisdom and SIMD dispatch

- **FFTW planning (`VERNIER_FFTW_MODE` / `VERNIER_FFTW_WISDOM`)**: By default (`adaptive`), Vernier starts with
  `FFTW_ESTIMATE` and upgrades frequently used sizes to `FFTW_MEASURE` (or uses `FFTW_PATIENT` plans from a wisdom
  file when `VERNIER_FFTW_WISDOM=/path/to/wisdom` is set). Set `VERNIER_FFTW_MODE=estimate` or
  `VERNIER_FFTW_MODE=wisdom` for strict plan determinism across runs.
- **Timing configuration of the published CPU figures (vendored AVX-512 FFTW + PATIENT wisdom)**: the measured CPU
  times (the `fig_measured_d90` points from this release on) were taken with Vernier linked against a vendored FFTW
  3.3.10 built with AVX-512 codelets and a PATIENT wisdom file for the figure designs' FFT sizes. To reproduce them:
  1. `scripts/vendor_fftw.sh` (builds `third_party/fftw/install`; configure flags include `--enable-avx512`);
  2. `make FFTW_PREFIX=third_party/fftw/install`;
  3. use the shipped wisdom of the reference host (AMD EPYC 4565P, FFTW fingerprint
     `fftw-3.3.10-sse2-avx-avx2-avx2_128-avx512`, 54 problems, PATIENT):
     `VERNIER_FFTW_WISDOM=scripts/fftw_wisdom/epyc4565p_fftw-3.3.10-avx512.wisdom` (metadata, sha256 and per-problem
     planning time in the `.json` next to it; problem list in the `.keys` file), or regenerate it on your machine with
     `python3 scripts/fftwisdom.py collect build/libvernier.so keys.txt <plan slices>` and
     `python3 scripts/fftwisdom.py plan keys.txt --out "$(python3 scripts/fftwisdom.py path)"`.

  FFTW only imports wisdom made by the same FFTW build; with any other build the file is ignored and Vernier plans
  adaptively. This configuration is FFT-rounding class with respect to the default build (about 1.7 stage survivors
  per million flip at the threshold; final candidate counts unchanged where checked); without the wisdom the AVX-512
  FFTW can be slower than the system FFTW. Builds against the system FFTW (the default) give bit-identical search
  results to earlier releases.
- **AVX-512 runtime dispatch**: `libvernier.so` is compiled for AVX2/FMA and automatically dispatches AVX-512
  stage-0 kernels at run time when the CPU and OS support AVX-512F. Set `VERNIER_AVX512=0` to force the AVX2 path.
- **Parallelism**: For multi-tile searches, running independent tiles across processes (`processes=N, threads=1`)
  avoids OpenMP synchronisation overhead and scales cleanly across CPU cores. For single-tile searches or large
  tiles, use OpenMP threads (`threads=N`).
