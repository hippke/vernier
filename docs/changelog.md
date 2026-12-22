# Changelog

## Unreleased

- Certificates use the cos²(√m) retained-power law (`retained_power_law = cos2/1`, Lean `PruneTree.phase_loss_cos`);
  224 N4 atlas rows re-certified (+0.03 to +2.13 % in D).
- Atlas soundness fix: 88 rows of the 0.1.0 atlas stored a certified depth up to 0.48 % above their own re-derivation
  on the current certifier; they now store the re-derived value (40 planner certificates regenerated), and a test keeps
  every stored depth at or below its re-derivation. The atlas depth range is now $D_{90} \in [0.30, 138.05]$.
  `VERNIER_RETAINED_LAW=linear/1` reproduces the 0.1.0 values as a legacy, non-certified mode.

## v0.1.0 (first public release)

First public release of Vernier at [github.com/hippke/vernier](https://github.com/hippke/vernier).

### Highlights

- **Binary wheel on PyPI**: `pip install vernier-gw` (Linux x86-64, AVX2/FMA; bundles `libvernier.so`, FFTW3f and
  OpenMP; the package is imported as `vernier`).
- **Unified C17 search engine (`libvernier.so`)**:
  - Native LAL SFT v2/v3 reader with fp64 ingress rescaling, running-median or known PSD normalisation, detector-frame
    line masks, and deterministic barycentring/de-chirping pass.
  - Five stage combiners covering the entire cost–sensitivity frontier: incoherent shared tree (`INCOH_TREE` /
    CS-FDMT), incoherent per-template sum (`INCOH_DIRECT` / StackSlide with AVX2 and runtime-dispatched AVX-512
    kernels), coherent shared transform (`COH_DIRECT` / FFT & zoom), coherent per-template segment combination
    (`COH_SEGCOMB`), and max-plus frequency tracking (`MAXPLUS_TRACK`, supporting single- and dual-harmonic wandering
    tolerance $\delta \ge 1$ and optional glitch jumps).
  - Portable scalar reference build (`libvernier_scalar.so`, `-DVN_SCALAR`) alongside the AVX2/FMA build.
  - Tile-level checkpointing and automatic resume, deterministic thread-independent results, and declared survivor caps.
- **Optional CUDA GPU backend (`make GPU=1`)**:
  - Device-resident whole-tile executor with two-stream H2D/compute overlap, automatic per-stage VRAM eviction,
    multi-tile batching, and runtime VRAM budget control (`VERNIER_GPU_BUDGET_MB`).
- **High-level Python API (`import vernier`)**:
  - Lazy top-level imports (`< 1 ms` import time without eagerly loading NumPy/SciPy).
  - `load_sfts`, `Data` (including `Data.synthetic`, `Data.from_arrays`, `Data.from_description`), `LineMask`,
    `Target`, `plan_search`, `Design`, `Certificate`, `SearchResult`, `Candidates`, `sensitivity`, `Injection`,
    `inject`, `upper_limit`, and `atlas`.
  - Optional extras `vernier[pandas]` and `vernier[lal]`, plus `VERNIER_LIB` and `VERNIER_ATLAS` overrides.
- **Planner, interval-arithmetic certifier, and Lean 4 proofs**:
  - Multi-stage planner optimising certified depth $D_P$ under compute (`core-hours`, `gpu-hours`, or elementary
    operations `b`) and RAM budgets, with host micro-benchmark calibration (`vernier calibrate`).
  - Outward-rounded `arb` certifier (`vernier-cert/1`) bounding box false-alarm probability, detection probability at
    depth $D_P$, and per-stage survivor counts.
  - Shipped Lean 4 formalisation (`lean/`, 12 libraries, 118 axiom-checked results in `lean/Axioms.lean`, standard axioms
    only, no `sorry` or `native_decide`, built on Mathlib and Tau Ceti) covering `GwReach.design_guarantee` and the
    accompanying paper's theoretical bounds, plus `vernier lean-emit --check` for verifying emitted certificate instances.
- **Certified design atlas**:
  - 733 certified frontier designs bundled as package data covering $D_{90} \in [0.30, 138.07]\,\mathrm{Hz}^{-1/2}$
    and $8.6 \times 10^7$ to $1.8 \times 10^{26}$ elementary operations.
- **CLI and test suite**:
  - `vernier` command-line interface (`plan`, `certify`, `lean-emit`, `run`, `validate`, `hash`, `calibrate`, `info`).
  - Self-contained C + Python test suite (`make test`, `make test-full`, `make test-gpu`, `make test-lean`,
    `make test-asan`).
