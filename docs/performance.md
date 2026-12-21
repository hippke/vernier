# Performance

All performance numbers on this page are taken directly from the accompanying paper (Hippke, in preparation) and
measured on Vernier's C/CUDA engine, with the hardware and methodology stated for each table. Estimates are labelled
explicitly.

## Reference benchmark setup

- **Search model**: one-year directed search for an isolated neutron star ($f \in [20, 1500]\,\mathrm{Hz}$,
  $\dot{f} \in [-f/\tau, 0]$, $\ddot{f} \in [0, 5f/\tau^2]$, characteristic age $\tau = 330\,\mathrm{yr}$), two
  detectors, gapped LIGO O3 duty pattern (~0.75 duty factor), box false-alarm probability $\alpha = 0.01$, detection
  depth $D_{90}$ at $90\,\%$ recovery over isotropic orientations.
- **Reference CPU**: one core of an **AMD EPYC 4565P** (Zen 5, boost disabled, 4.3 GHz; single-core STREAM Copy
  bandwidth 38.7 GB/s; single-core AVX2 FMA peak 137 Gflop/s; median sustained throughput on certified designs
  33 Gop/s, range 27–60 Gop/s).
- **Measured GPUs**: one **NVIDIA A100** (40 GiB VRAM) and one **NVIDIA RTX 5060** (capped at 3 GiB VRAM).
- **Estimated GPU**: **NVIDIA B200** (bandwidth-scaled estimate from the A100 measurements; not directly measured).

## Speed-up against published pipelines (measured, single CPU core)

In the one-year directed search on gapped O3 data, evaluated at equal sensitivity depth $D_{90}$ on the same single
AMD EPYC 4565P core:

| Published search pipeline | Vernier speed-up at equal $D_{90}$ (measured) |
|---|---|
| Weave | ~140× |
| Einstein@Home | ~180× |
| FrequencyHough | ~460× |
| Viterbi | ~8800× |
| PyStoch | ~4 × 10⁴× |

For frequency-wandering sources on the dual-harmonic Viterbi benchmark (50 days, 10 × 5-day segments, $f_\star = 100.1\,\mathrm{Hz}$,
measured single-threaded on an **Intel Core i5-13500 P-core at 4.0 GHz**): a full-band dual-harmonic search takes
**1.05 s** in Vernier (`MAXPLUS_TRACK`, with the max-plus recursion itself taking **4 ms**) versus 2.0 s (recursion
0.2 s) in a standalone reference implementation, with detection efficiencies matching to within 2 percentage points.

## Measured sensitivity vs. wall-clock time on CPU (AMD EPYC 4565P, 1 core)

Measured on gapped O3 data on one AMD EPYC 4565P core (4.3 GHz, consecutive tiles in one process for small/medium
budgets; sampled tiles and frequency slices for deep budgets; depths $D_{90}$ measured via software injections as
final-stage detections, lying 1.03–1.41× above the certified depth):

| Single-core wall-clock time (measured) | Measured $D_{90}$ ($\mathrm{Hz}^{-1/2}$) |
|---|---|
| 0.07 s | 2.3 |
| 6 s | 8.7 |
| 43 s | 17 |
| 3.3 min | 23.8 |
| 16 min | 30.0 |
| 1.1 core-h | 36.1 |
| 3.9 core-h | 37.2 |
| 10 core-h | 41.9 |
| 33 core-h | 45.7 |
| 92 core-h | 49.1 |
| 310 core-h | 58.9 |
| 850 core-h | 67.8 |
| 2700 core-h | 75.8 |
| 7700 core-h | 81.2 |
| $2.8 \times 10^4$ core-h | 89.3 |
| $2.2 \times 10^5$ core-h | 102.7 |
| $6.3 \times 10^5$ core-h | 112.3 |
| $2.5 \times 10^6$ core-h | 128.9 |
| $8.3 \times 10^6$ core-h | 135.6 |

Within a 64 GiB per-process RAM cap, the deepest timed multi-stage design reaches certified $D_{90} = 133.7$ (measured
$134.4$) in $1.1 \times 10^8$ core-hours on the reference core, approaching the correlated-field unlimited-cost
ceiling of $141.71$–$142.37\,\mathrm{Hz}^{-1/2}$. Because tiles are independent, searches scale linearly across cores
and cluster nodes.

## Measured GPU performance (and B200 estimate)

Wall-clock time on one GPU for the same one-year directed search (full search time = number of tiles × mean measured
tile time; $D_{90}$ from CPU injection measurements of the same designs):

| Hardware | Type | Selected points (wall-clock time $\to$ $D_{90}$) | Speed-up vs. 1 EPYC 4565P core |
|---|---|---|---|
| **NVIDIA A100** (40 GiB) | **Measured** | 5 s $\to$ 17; 4 min $\to$ 25.5; 15 min $\to$ 37.2; 3 h $\to$ 49; 130 h $\to$ 81; $2.0 \times 10^5$ h $\to$ 135.5 | 6–70× from $D_{90} \approx 16$ upward (~1× below $D_{90} \approx 2$) |
| **NVIDIA RTX 5060** (3 GiB cap) | **Measured** | $3.2 \times 10^5$ h $\to$ 128.9; $2.4 \times 10^6$ h $\to$ 135.7 | 5–17× above $D_{90} = 59$ |
| **NVIDIA B200** | **Estimated** (not measured) | ~3 min $\to$ 37; ~17 min $\to$ 43 | Bandwidth-scaled from A100 ($8.0 / 1.555\,\mathrm{TB\,s}^{-1}$; uncertain by a factor of a few) |

## Certified operation-count frontier (`b` units)

Counting elementary random-access-machine operations (`b`, including the 202 ops/sample vectorised barycentring pass)
on stationary Gaussian data, certified designs achieve:

| Operations $C_{\mathrm{incl}}$ (`b`) | Certified $D_{90}$ ($\mathrm{Hz}^{-1/2}$) | Dominant ladder structure |
|---|---|---|
| $10^8$ | 0.44 | Short coherent / adaptive zoom (`Cs`) |
| $10^{10}$ | 2.60 | Short StackSlide / FDMT tree (`Is` / `It`) |
| $10^{12}$ | 14.6 | FDMT tree (`Is`) + StackSlide (`It`) + coherent follow-up (`Ct`) |
| $10^{14}$ | 28.7 | FDMT tree (`Is`) + StackSlide (`It`) + coherent follow-up (`Ct`) |
| $10^{16}$ | 45.6 | FDMT / full-bank StackSlide + coherent follow-up (`Ct`) |
| $10^{18}$ | 71.5 | Full-bank StackSlide (`It`) + 3–4 coherent stages (`Ct`) |
| $10^{20}$ | 107.7 | Full-bank StackSlide (`It`) + 3–4 coherent stages (`Ct`) |
| $10^{22}$ | 136.1 | Full-year coherent pruning / $A_3^*$ lattice stages (`It` + `Ct`) |

On single-core wall-clock time (AMD EPYC 4565P), the switch from FDMT trees (`Is`) to full-bank StackSlide (`It`) at
stage 0 occurs around 300 core-hours (~$10^{17}$ operations).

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
- **AVX-512 runtime dispatch**: `libvernier.so` is compiled for AVX2/FMA and automatically dispatches AVX-512
  stage-0 kernels at run time when the CPU and OS support AVX-512F. Set `VERNIER_AVX512=0` to force the AVX2 path.
- **Parallelism**: For multi-tile searches, running independent tiles across processes (`processes=N, threads=1`)
  avoids OpenMP synchronisation overhead and scales cleanly across CPU cores. For single-tile searches or large
  tiles, use OpenMP threads (`threads=N`).
