# Vernier Test Suite

This document describes the test targets, pytest markers, fixtures, and conventions for `tests/`.

## Makefile Targets

| Target | Scope | Typical runtime | Per-test timeout |
|---|---|---:|---:|
| `make test-smoke` | `headercheck` + fast C tests + core fast Python tests (`-m "smoke and not gpu and not external_data and not lean"`) | < 15 s | 30 s |
| `make test` | **Default suite**: `headercheck` + all C unit tests (AVX2 & scalar) + parallel Python suite (`-m "not slow and not gpu and not external_data and not lean"`). Self-contained: passes on any machine without external data or Lean. | ~30–90 s (4–9 cores) | 60 s |
| `make test-full` | Full CPU suite including `@pytest.mark.slow`, plus `@pytest.mark.lean` whenever `lean/` is built (`-m "not gpu and not external_data"`) | ~2–4 min | 60 s (600 s for `slow`) |
| `make test-gpu` | GPU test suite (`-m gpu`; requires `make GPU=1` and a CUDA device) | ~2–3 min | 120 s |
| `make test-lean` | Lean 4 certificate-checking tests (`-m lean`; requires `elan` and `make lean-build`) | ~30 s | 600 s |
| `make test-external` | Optional maintainer tests requiring external benchmark data (`-m "external_data and not gpu"`) | — | 60 s |
| `make test-asan` | C unit tests built and run under AddressSanitizer + UndefinedBehaviorSanitizer + LeakSanitizer (`build_asan/`) | ~1 min | 120 s / binary |
| `make test-c` | All C unit test binaries (AVX2 + scalar), `VERNIER_FFTW_WISDOM=none` | ~8 s | 120 s / binary |

Override worker count with `PYTEST_WORKERS=N` (default: bounded by `os.sched_getaffinity(0)`, disabled automatically if `pytest-xdist` is not installed). Override library location with `VERNIER_LIB=/path/to/libvernier.so` and atlas path with `VERNIER_ATLAS=/path/to/frontier.jsonl`.

### Building: FFTW, `local.mk`, `NO_FFTW`

The library needs single-precision FFTW3 with `libfftw3f_omp` and headers. The Makefile finds it via `FFTW_PREFIX`,
pkg-config, `/usr`, a copy built by `scripts/vendor_fftw.sh` (in `third_party/fftw/install`) or an active conda
environment (`CONDA_PREFIX`). If none is found, `make` stops with an error. Machine-specific settings go into an
untracked `local.mk` next to the Makefile (read with `-include`, listed in `.gitignore`), for example:

```make
FFTW_PREFIX := /opt/fftw-3.3.10
```

`make NO_FFTW=1` builds a library without FFTW: its spectra return `VN_EBACKEND`, so it cannot run a search (only
for plan/header tooling). `make info` shows what was detected.

### Memory Limits (GPU & Lean)

Do **not** run `make test-gpu` or `make test-lean` (or `make test-full` when `lean/` is built) under an address-space limit (`prlimit --as=...` or `ulimit -v`). CUDA reserves > 15 GiB of virtual address space at initialisation even when using only a few hundred MiB of physical RAM/VRAM (causing spurious `CUFFT_INTERNAL_ERROR` / init failures), and the Lean runtime fails under a virtual address-space cap with `failed to create thread`. Use a cgroup or RSS memory cap for host RAM, and `VERNIER_GPU_BUDGET_MB` to cap device VRAM usage.

## Pytest Markers

Markers are registered in `pyproject.toml` (`[tool.pytest.ini_options]`):

- `@pytest.mark.smoke`: core fast tests (< 1 s) included in `make test-smoke`.
- `@pytest.mark.slow`: long end-to-end, full-atlas, or high-budget planner tests (> ~10 s). Excluded from default `make test`; included in `make test-full`. Automatically given a 600 s timeout.
- `@pytest.mark.gpu`: tests requiring a `GPU=1` build and a CUDA device. Excluded from CPU targets; run via `make test-gpu`.
- `@pytest.mark.gpu_mem(gib)`: GPU test requiring at least `gib` GiB of free device VRAM; skips when `nvidia-smi` reports less (`VERNIER_GPU_MEM_SKIP=0` overrides; `VERNIER_GPU_BUDGET_MB` caps VRAM).
- `@pytest.mark.lean`: tests that compile emitted Lean 4 instances via `lake`. Run via `make test-lean`, and automatically included in `make test-full` whenever `lean/` is built (skipped cleanly otherwise).
- `@pytest.mark.external_data`: tests that depend on optional external reference datasets (e.g., full LAL T0/T1 archives). Excluded from `make test` and `make test-full`; run via `make test-external` when the data are present.

## Test Data & Fixtures

- `tests/data/plans/`: self-contained reference search plans and certificates across the budget frontier. The certificates of b1e14, b1e18, b1e20, b1e22 and b1e25 are legacy and not valid (see `tests/data/plans/README.md`); the plans serve as executor fixtures only.
- `tests/data/prices/`: reference benchmark price and baseline tables for pricing/planner unit tests.
- `tests/t0/test_t0_fixture.py`: self-contained synthetic Tier-0 SFT v3 fixture test that exercises SFT reading, layout hashing, injection recovery, and checkpointing without external benchmark archives.
- Session-scoped fixtures in `tests/conftest.py`:
  - `vernier_lib`: session-scoped `vernier.lowlevel.load()` handle (honours `VERNIER_LIB`).
  - `atlas_rows` / `atlas_by_id`: session-scoped read-only rows loaded from the bundled package atlas (`python/vernier/data/frontier.jsonl`, or `VERNIER_ATLAS`). Always `copy.deepcopy` before mutating.
  - `builtin_prices`: session-cached callable `builtin_prices(name)` returning a read-only price table dict.
  - `quick_calibrated_prices`: session-scoped `prices.calibrate(host_tag="unit", quick=True)` table (read-only).
  - `gpu_available`: session-scoped boolean indicating whether `libvernier.so` was built with `GPU=1` and a CUDA device is usable.

## Writing Fast, Parallel-Safe Tests

1. **Keep default unit tests fast (< 1 s each, < 5 s per file)**:
   - Use the smallest problem size (narrow frequency band, short `T_read`, 1–2 tiles, `sa_steps=0`) that exercises the invariant under test.
   - Mark long end-to-end or multi-budget planner tests `@pytest.mark.slow`.
   - Never use `time.sleep()` or busy-wait polling.
2. **Parallel (`pytest-xdist`) and order safety**:
   - Default `make test` runs Python tests in parallel with `OMP_NUM_THREADS=1`.
   - Always use `tmp_path` for temporary files; never write fixed paths under `/tmp` or the source tree.
   - Never mutate shared globals (`planner_shapes.REF_BOX`, `REF_DATA_LAYOUT`, `atlas_rows`, `os.environ`) without `copy.deepcopy` or `monkeypatch`.
   - Do not hard-code `build/libvernier.so`; resolve via `vernier.lowlevel.library_path()` or `VERNIER_LIB`.
3. **File naming & licence headers**:
   - Helper modules with no test functions must be prefixed with `_` (e.g. `_prep_lib.py`, `_subbox.py`).
   - Include `# SPDX-License-Identifier: GPL-3.0-or-later` at the top of every source and test file.
4. **Timeouts**:
   - Per-test timeouts (60 s default, 600 s for `@pytest.mark.slow`) are enforced via `pytest-timeout` (or the `conftest.py` `SIGALRM` fallback). Always pass `timeout=...` to subprocesses.
