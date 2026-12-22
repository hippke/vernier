# Testing

Vernier ships a self-contained C and Python test suite under `tests/`, plus optional GPU, Lean 4, and sanitizer test
targets. No external data archives or remote CI services are required for the default suite.

## Makefile targets

| Target | Scope | Typical runtime | Per-test timeout |
|---|---|---:|---:|
| `make test-smoke` | `headercheck` + fast C tests + core fast Python tests (`-m "smoke and not gpu and not external_data and not lean"`) | < 15 s | 30 s |
| `make test` | **Default suite**: `headercheck` + all C unit tests (AVX2 & scalar) + parallel Python suite (`-m "not slow and not gpu and not external_data and not lean"`). Self-contained. | ~45 s (4 cores) | 60 s |
| `make test-full` | Full CPU suite including `@pytest.mark.slow`, plus `@pytest.mark.lean` whenever `lean/` is built (`-m "not gpu and not external_data"`) | ~2–4 min | 60 s (600 s for `slow`) |
| `make test-gpu` | GPU test suite (`-m gpu`; requires `make GPU=1` and a CUDA device) | ~2–3 min | 120 s |
| `make test-lean` | Lean 4 certificate-checking tests (`-m lean`; requires `elan` and `make lean-build`) | ~30 s | 600 s |
| `make test-external` | Optional maintainer tests requiring external reference datasets (`-m "external_data and not gpu"`) | — | 60 s |
| `make test-asan` | C unit tests built and run under AddressSanitizer + UndefinedBehaviorSanitizer + LeakSanitizer (`build_asan/`) | ~1–3 min | 120 s / binary |
| `make test-c` | All C unit test binaries (AVX2 + scalar), `VERNIER_FFTW_WISDOM=none` | ~8 s | 120 s / binary |
| `make headercheck` | Verifies `include/vernier.h` compiles standalone under C17, C11, and C++17 (`-Wall -Wextra -Wpedantic -Werror`) | ~1 s | — |

Install the test dependencies with `pip install -e ".[dev]"` (`pytest`, `pytest-xdist`, `pytest-timeout`,
`coverage`).

### Customising test runs

- **Worker count**: `PYTEST_WORKERS=N make test` overrides the automatic worker count (default: bounded by
  `os.sched_getaffinity(0)`, automatically serial if `pytest-xdist` is not installed).
- **Extra pytest arguments**: pass `PYTEST_ARGS="-k pattern"` to filter tests.
- **Library and atlas overrides**: set `VERNIER_LIB=/path/to/libvernier.so` and
  `VERNIER_ATLAS=/path/to/frontier.jsonl`.

## Memory limits for GPU and Lean tests

Do **not** run `make test-gpu`, `make test-lean`, or `make test-full` (when `lean/` is built) under a virtual
address-space limit (`prlimit --as=...` or `ulimit -v`):

- CUDA reserves > 15 GiB of virtual address space at initialisation even when using only a few hundred MiB of
  physical RAM/VRAM, causing spurious `CUFFT_INTERNAL_ERROR` or initialisation failures under `RLIMIT_AS`.
- The Lean runtime fails under a virtual address-space cap with `failed to create thread`.

Use a cgroup or RSS memory cap for host RAM, and `VERNIER_GPU_BUDGET_MB` to cap device VRAM usage.

## Pytest markers

Markers are registered in `pyproject.toml` (`[tool.pytest.ini_options]`):

- `@pytest.mark.smoke`: core fast tests (< 1 s) run by `make test-smoke`.
- `@pytest.mark.slow`: longer end-to-end, full-atlas, or high-budget planner tests (> ~10 s), excluded from `make test`
  and run in `make test-full` (600 s timeout).
- `@pytest.mark.gpu`: tests requiring a `make GPU=1` build and a CUDA device (`make test-gpu`).
- `@pytest.mark.gpu_mem(gib)`: GPU tests requiring at least `gib` GiB of free VRAM; skipped when `nvidia-smi` reports
  less (`VERNIER_GPU_MEM_SKIP=0` overrides).
- `@pytest.mark.lean`: tests that compile emitted Lean 4 instances via `lake` (`make test-lean`, and included in
  `make test-full` when `lean/` is built).
- `@pytest.mark.external_data`: optional maintainer tests requiring external reference archives (`make test-external`).

## Fixtures and test data

- `tests/data/plans/`: self-contained reference plans and certificates across the budget frontier. The certificates of b1e14, b1e18, b1e20, b1e22 and b1e25 are legacy and not valid (see `tests/data/plans/README.md`); the plans serve as executor fixtures only.
- `tests/data/prices/`: reference price and baseline tables for planner and pricing tests.
- `tests/t0/test_t0_fixture.py`: self-contained synthetic SFT v3 fixture exercising SFT reading, layout hashing,
  injection recovery, and checkpointing without external archives.
- Session-scoped fixtures in `tests/conftest.py`:
  - `vernier_lib`: loaded `vernier.lowlevel` handle (honours `VERNIER_LIB`).
  - `atlas_rows` / `atlas_by_id`: read-only rows from the bundled certified atlas (`copy.deepcopy` before mutating).
  - `builtin_prices`: cached read-only built-in price tables.
  - `quick_calibrated_prices`: session-scoped quick host calibration table.
  - `gpu_available`: whether `libvernier.so` was built with `GPU=1` and a CUDA device is usable.

## Guidelines for adding tests

1. Keep default unit tests fast (< 1 s per test) and use small problem sizes (narrow frequency band, short `T_read`,
   1–2 tiles); mark long tests `@pytest.mark.slow`.
2. Keep tests parallel-safe under `pytest-xdist`: use `tmp_path` for files, never mutate shared session fixtures or
   globals without `copy.deepcopy` / `monkeypatch`, and resolve the shared library via `vernier.lowlevel.library_path()`
   or `VERNIER_LIB`.
3. Prefix non-test helper modules with `_` and include `# SPDX-License-Identifier: GPL-3.0-or-later` at the top of
   every test file.
