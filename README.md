![Logo](https://raw.githubusercontent.com/hippke/vernier/main/docs/logo.png)

# vernier

[![Docs](https://img.shields.io/badge/docs-docs%2F-blue.svg)](docs/index.md)
[![License: GPL v3](https://img.shields.io/badge/License-GPLv3-blue.svg)](LICENSE)
[![arXiv](https://img.shields.io/badge/arXiv-in%20preparation-lightgrey.svg)](#citing)

**A unified, certified search engine for continuous gravitational waves.**

`vernier` searches for continuous gravitational waves from spinning neutron stars. All of its search designs belong to
one family: a ladder of stages that sum the coherent $\mathcal{F}$-statistics of a number of segments, so that
coherent, semicoherent and intermediate searches differ only in that number. One C/CUDA + Python code base covers
budgets from about $10^8$ to $10^{25}$ elementary operations, from fractions of a CPU-second to the largest
distributed searches.

- A **planner** chooses the stage ladder for a given compute budget and parameter box.
- A **certifier** bounds the false-alarm probability, the detection probability and the expected cost in interval
  arithmetic (`arb`) before any data are read; the certificate's numbers are the hypotheses of a machine-checked Lean 4
  theorem (`lean/`).
- An **executor** runs the plan on CPU (AVX2/AVX-512, OpenMP) or CUDA GPU, refuses a plan that does not match its
  certificate, and counts its cost in elementary operations.

Known searches such as StackSlide, Weave and Viterbi tracking are members of the same family; a step tolerance
$\delta$ per stage admits frequency wandering.

[![Sensitivity depth versus computing cost](https://raw.githubusercontent.com/hippke/vernier/main/docs/vernier_sensitivity_speed.png)](https://github.com/hippke/vernier/blob/main/docs/vernier_sensitivity_speed.pdf)

*Sensitivity depth D<sub>90</sub> of a one-year directed search versus wall-clock time and computing cost: Vernier on one
CPU core (red, a smooth fit to depths measured with injections, faint points) and on one GPU (RTX 5060 and A100 measured,
B200 estimated, dashed), compared with published searches (markers; open markers: public codes of the Kaggle G2Net
continuous-wave competition).*

## Install

```bash
pip install vernier-gw
```

This installs the Python package `vernier` (`import vernier`) and the `vernier` command. The binary wheel (Linux x86_64,
Python $\ge 3.10$) bundles the compiled C library with FFTW3f and OpenMP and needs a CPU with AVX2 and FMA. Optional
extras (`pandas` for DataFrame export, `lal` for LAL ephemerides, `gwosc` for public GWOSC data):

```bash
pip install "vernier-gw[pandas,lal,gwosc]"
```

For the CUDA GPU backend, other platforms, or development, build from source (a C17 compiler with OpenMP and FFTW3f):

```bash
git clone https://github.com/hippke/vernier
cd vernier
make GPU=1 && pip install -e .        # drop GPU=1 for a CPU-only build
```

See [Installation](docs/installation.md) for system packages, `FFTW_PREFIX`, `CUDA_ARCH`, `VERNIER_LIB`,
`VERNIER_ATLAS`, and troubleshooting.

## A certified search in ten lines

```python
import vernier

data = vernier.Data.synthetic((200.0, 200.5), duration_days=5.0, sqrt_sn=1.0, seed=42)
target = vernier.Target(ra="23h23m27.9s", dec="+58d48m42s", f=(200.0, 200.5), age_yr=330)
design = vernier.plan_search(target, data, budget="1 core-s", device="cpu", time_limit_s=10.0)
print(design.certificate.summary())

result = design.run(data, threads=1)
print(result.summary())
print(result.candidates.top(5))
```

For a guided tour with output, open the [quickstart notebook](examples/quickstart.ipynb).

## Why it is fast and certified

- **One unifying ladder**: incoherent shared trees (FDMT), incoherent per-template sums (StackSlide), coherent shared
  transforms (FFT / zoom), coherent per-template segment merges, and max-plus frequency tracking ($\delta > 0$) are
  stages of one engine; the planner picks the best combination for your budget and memory limit.
- **No Python in the hot path**: the entire tile and stage loop runs in C17 (AVX2/FMA, optional AVX-512 runtime
  dispatch, scalar reference build, OpenMP) or device-resident CUDA with two-stream overlap and automatic stage
  eviction.
- **Pre-run interval-arithmetic certificates**: before touching the data, the certifier computes outward-rounded `arb`
  bounds on the box false-alarm probability ($\le \alpha$), detection probability ($\ge p_{\mathrm{det}}$ at depth
  $D_P$), and per-stage survivor counts under stationary Gaussian noise; the executor enforces plan/data hashes and
  declared survivor caps at run time.
- **Machine-checked proofs**: `lean/` ships 14 Lean 4 libraries (202 axiom-checked results in `lean/Axioms.lean`,
  standard axioms only, no `sorry` or `native_decide`) covering the paper's theoretical bounds and
  `GwReach.design_guarantee`, which proves that the size, power, and cost bounds follow from the certificate's
  hypotheses; `vernier lean-emit --check` checks the size and cost arithmetic of each certificate (`vernier certify`,
  `vernier plan`, and every certified atlas row, `--row ID`) against the proof (see [Lean proofs](docs/lean.md) for what
  is proved, what is checked, and what is assumed).
- **Shipped certified design atlas**: 781 certified designs spanning $D_{90} \in [0.35, 138.04]\,\mathrm{Hz}^{-1/2}$
  and $8.6 \times 10^7$ to $1.8 \times 10^{26}$ operations are bundled as package data and accessible via
  `vernier.atlas()` (each with its certificate for the conformed plan; see [Atlas](docs/atlas.md)).

Measured single-core speed-ups at equal measured sensitivity depth $D_{90}$ in a one-year directed search (Gaussian noise
with the observing gaps of LIGO O3, 20-1500 Hz; one core of an AMD EPYC 4565P at 4.3 GHz, the same core for every
pipeline). Each published pipeline's depth is matched by an injection-measured Vernier 0.2.0 design; see
[Performance](docs/performance.md) for the method and the GPU curves:

| compared pipeline | $D_{90}$ (Hz$^{-1/2}$) | published | Vernier (1 CPU core) | speed-up |
|---|---|---|---|---|
| PyStoch (radiometer) | 5.4 | 12.1 h | 1.0 s | 4.4 × 10⁴× |
| Viterbi (public code) | 9.1 | 15.4 h | 2.5 s | 2.2 × 10⁴× |
| FrequencyHough (public CPU) | 45.1 | 1.47 × 10⁴ h | 3.8 h | 3800× |
| Weave (LVK O4a) | 94.9 | 1.00 × 10⁷ h | 1.43 × 10⁴ h | 700× |
| Einstein@Home (GCT + 4) | 107.2 | 6.53 × 10⁷ h | 6.25 × 10⁴ h | 1000× |

On one graphics card the same plans run faster than on the CPU core, plan for plan: by 4-62× between
$D_{90} \approx 16$ and $95\,\mathrm{Hz}^{-1/2}$ on an NVIDIA A100 (40 GB; $D_{90} = 16.5$ in 6 s, $38.0$ in 7 min, $55.3$
in 5.2 h, $84.9$ in 52 h) and by 8-13× between $D_{90} = 68$ and $95$ on a consumer RTX 5060.

## Learn more

| | |
|---|---|
| [Documentation index](docs/index.md) | full map of user and reference guides |
| [Installation](docs/installation.md) | compilers, FFTW3f, CUDA, Python extras, environment variables |
| [Quickstart](docs/quickstart.md) | step-by-step walkthrough of `examples/quickstart.py` with output |
| [Tutorial notebooks](examples/) | Jupyter notebooks: [quickstart](examples/quickstart.ipynb) (synthetic data, plan, run, injection, atlas) and [dual-harmonic spin-wandering tracking](examples/sun2019_dual_harmonic.ipynb) (Sun, Melatos & Lasky 2019 Fig. 4 reproduction) |
| [Python API reference](docs/api.md) | `load_sfts`, `Target`, `plan_search`, `Design`, `Certificate`, `inject`, `upper_limit`, `atlas` |
| [Method & certificates](docs/method.md) | stage ladder, budget regimes, planner, interval-arithmetic certificates |
| [Data & SFTs](docs/data.md) | SFT v2/v3 input, line masks, timing tables, real-data O4a workflow |
| [GPU execution](docs/gpu.md) | `make GPU=1`, VRAM budgets, device-resident executor, CPU/GPU parity |
| [GPU planning](docs/gpu_planning.md) | device-aware planning with measured A100 / L4 / RTX 5060 prices (`device="a100"`) |
| [Certified design atlas](docs/atlas.md) | browsing the 781 certified designs and turning rows into runnable plans |
| [Performance](docs/performance.md) | measured CPU (EPYC 4565P) and GPU (RTX 5060, A100) benchmarks and host calibration |
| [Lean 4 proofs](docs/lean.md) | 14 Lean 4 libraries (202 axiom-checked results in `Axioms.lean`), `GwReach.design_guarantee`, setup, and licences |
| [Testing](docs/testing.md) | `make test`, `make test-full`, GPU/Lean/sanitizer suites |
| [Citing](docs/citing.md) | paper citation and foundational references |
| [Changelog](docs/changelog.md) | release history |
| [Reproducing the paper](reproduction/README.md) | scripts, data, benchmark plans and O4a upper-limit tables behind every figure and table of the paper (not part of the PyPI package) |

## The name

A [vernier scale](https://en.wikipedia.org/wiki/Vernier_scale), named after Pierre Vernier (1631), refines a coarse
reading into a fine one: a sliding scale with ten divisions in the space of nine reads the main scale to a tenth of its
step, at the one tick where the two line up. `vernier` refines its search in the same way, step by step, as its ladders
climb from coarse short Fourier transforms to coherent $\mathcal{F}$-statistics over the full span of the data. The name
also stands for calibration and certified precision: every plan comes with a proven bound on how deep it reaches. The
logo shows a circular vernier around a pulsar, with the coinciding tick in gold.

## Contributing

All my repositories embrace collaboration between humans and AI. Contributions are welcome, whether they are written by
you, by an AI assistant, or by both together, and they will be handled promptly. Please open an
[issue](https://github.com/hippke/vernier/issues) or a pull request, and see [CONTRIBUTING.md](CONTRIBUTING.md) for
build, test, and code-style guidelines.

## Citing

*Placeholder.* Please cite the accompanying paper, Hippke (in preparation), *Vernier: A Unified, Certified Search
Engine Across the Continuous Gravitational-Wave Frontier*. A BibTeX entry will be added once it is on arXiv; see
[docs/citing.md](docs/citing.md) for foundational method references.

License: GPL-3.0-or-later (see [LICENSE](LICENSE)).
