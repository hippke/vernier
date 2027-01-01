# Vernier Documentation

**A unified, certified search engine for continuous gravitational waves.**

`vernier` expresses continuous-wave searches as multi-stage pruning ladders over nested coherence times and spans, plans
the optimal ladder for a compute budget and parameter box, certifies its false-alarm probability, detection depth, and
expected cost in interval arithmetic (`arb`) before reading data, and executes the plan in C17 (AVX2/AVX-512, OpenMP)
or CUDA.

## Guides

| Page | Contents |
|---|---|
| [Installation](installation.md) | `pip install vernier-gw`, system dependencies, building `libvernier.so` (CPU and optional CUDA), Python installation and extras, environment variables, and troubleshooting |
| [Quickstart](quickstart.md) | End-to-end walkthrough of `examples/quickstart.py` with real output: synthetic SFTs, planning, certification, checkpointed execution, sensitivity, injection recovery, and the atlas |
| [Python API reference](api.md) | Complete reference for top-level functions and classes (`load_sfts`, `Data`, `Target`, `plan_search`, `Design`, `Certificate`, `SearchResult`, `Candidates`, `sensitivity`, `inject`, `upper_limit`, `atlas`), CLI commands, and lower-level modules |
| [Method and certificates](method.md) | Stage ladder (`Is`/`It`/`Cs`/`Ct` and max-plus tracking), the four budget regimes, planner optimisation, interval-arithmetic certificates, run conformance, and assumptions |
| [Data, SFTs, and real-data workflows](data.md) | LAL SFT v2/v3 loading, running-median vs known noise floors, barycentring timing tables, detector-frame line masks, `vernier-data/1` format, and a GWOSC O4a workflow template |
| [GPU execution](gpu.md) | Building with `make GPU=1`, VRAM budgets, the device-resident whole-tile executor, CPU/GPU parity, and GPU performance |
| [Certified design atlas](atlas.md) | The 781 bundled certified designs, schema fields, filtering and selecting designs, and converting atlas rows into runnable `Design` objects |
| [Performance](performance.md) | Measured CPU (AMD EPYC 4565P) and GPU (RTX 5060, A100) sensitivity-versus-time benchmarks, speed-ups over published pipelines, host calibration, and FFTW wisdom |
| [Lean 4 proofs](lean.md) | The 14 Lean 4 libraries (202 axiom-checked results in `Axioms.lean`), `GwReach.design_guarantee`, what `vernier lean-emit --check` verifies per certificate, setup, and licences |
| [Testing](testing.md) | Test targets (`make test`, `make test-full`, `make test-gpu`, `make test-lean`, `make test-asan`), pytest markers, fixtures, and memory-limit notes |
| [Citing](citing.md) | Citation details for the accompanying paper and foundational references |
| [Changelog](changelog.md) | Release history |

## Reproducing the paper

The [`reproduction/`](../reproduction/README.md) folder of the repository holds the figure and table scripts, the derived
data, the 29 benchmark plans of the sensitivity-versus-time figure, the published-pipeline benchmark configurations and
the stored LIGO O4a upper-limit injection rows with their refit scripts. It is not part of the PyPI package.

## Runnable examples

- [`examples/quickstart.py`](../examples/quickstart.py): self-contained synthetic search, checkpoint/resume, injection
  recovery, and atlas browsing (runs in seconds with no external data or LAL ephemerides).
- [`examples/quickstart.ipynb`](../examples/quickstart.ipynb): the same quickstart as a Jupyter notebook with output.
- [`examples/budget_tradeoff.ipynb`](../examples/budget_tradeoff.ipynb): certified sensitivity depth vs. CPU/GPU compute
  budget, stage-structure evolution (`Is`/`It`/`Ct`/`Cs`), and when a GPU pays off.
- [`examples/atlas.ipynb`](../examples/atlas.ipynb): browsing the 781 certified designs, plotting the Pareto frontier,
  filtering by family/memory/span, and converting atlas rows into runnable designs.
- [`examples/certificate_lean.ipynb`](../examples/certificate_lean.ipynb): reading a `vernier-cert/1` certificate,
  machine-checking it with Lean 4 (`vernier lean-emit --check`), and testing fail-closed rejection on a tampered `alpha`.
- [`examples/upper_limits.ipynb`](../examples/upper_limits.ipynb): per-sub-band `upper_limit()` injection studies,
  measured vs. certified $D_{90}$, strain $h_0^{90\%}$, ellipticity $\varepsilon$, $r$-mode amplitude $\alpha$, and
  age-based spin-down limits.
- [`examples/gwosc_data.ipynb`](../examples/gwosc_data.ipynb): fetching public LIGO O4a strain with `vernier.gwosc.fetch`,
  running-median ASD, LVK line masks, and `vernier-timing/1` barycentring tables.
- [`examples/hardware_injection.ipynb`](../examples/hardware_injection.ipynb): recovering LIGO O4a CW hardware
  injections (Pulsar 3 and Pulsar 5) in public data and comparing recovered vs. catalog parameters.
- [`examples/large_searches.ipynb`](../examples/large_searches.ipynb): pre-run time/RAM estimates, `max_ram_gb` tile
  fitting, band splitting with checkpoint/resume, and multi-machine distribution.
- [`examples/spin_wandering.ipynb`](../examples/spin_wandering.ipynb): single-harmonic rigid vs. `MAXPLUS_TRACK`
  spin-wandering tolerance (`wander=0, 1, 2`) and the wandering-rate crossover.
- [`examples/gpu.ipynb`](../examples/gpu.ipynb): CUDA execution (`device="gpu"`), VRAM budgeting
  (`VERNIER_GPU_BUDGET_MB`), CPU/GPU parity, and measured RTX 5060 / A100 speed-ups.
- [`examples/tuning.ipynb`](../examples/tuning.ipynb): FFTW wisdom, threads vs. processes, AVX-512 dispatch, and
  `vernier calibrate` host price tables and planner adaptation.
- [`examples/custom_plans.ipynb`](../examples/custom_plans.ipynb): writing a `vernier-plan/1` JSON plan by hand,
  schema validation, canonical SHA-256 hashing, certification, and execution.
- [`examples/candidate_followup.ipynb`](../examples/candidate_followup.ipynb): post-search follow-up with
  `vernier.followup` (clustering, line/HW-injection/single-detector vetoes, and zoomed coherent re-search).
- [`examples/sun2019_dual_harmonic.ipynb`](../examples/sun2019_dual_harmonic.ipynb): Jupyter notebook reproducing Figs. 3–4
  of Sun, Melatos & Lasky (2019) (dual-harmonic spin-wandering tracking with `MAXPLUS_TRACK`; loads saved Monte Carlo
  results from `examples/sun2019/data/` by default).
- [`examples/real_data.py`](../examples/real_data.py): directed search template for public LIGO O4a SFTs (Vela Jr.)
  with line masks, per-band checkpointing, and optional injection upper limits.
- [`examples/plans/i100_s24a.plan.json`](../examples/plans/i100_s24a.plan.json): example `vernier-plan/1` JSON plan.
