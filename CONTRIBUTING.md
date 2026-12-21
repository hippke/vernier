# Contributing to Vernier

All my repositories embrace collaboration between humans and AI. Contributions are welcome, whether they are written by
you, by an AI assistant, or by both together, and they will be handled promptly. Please open an
[issue](https://github.com/hippke/vernier/issues) or a pull request on
[github.com/hippke/vernier](https://github.com/hippke/vernier).

## Development setup

Vernier has a C17 (+ optional CUDA) core library under `src/` and `include/`, a Python control plane under
`python/vernier/`, a Lean 4 proof project under `lean/`, and a C + Python test suite under `tests/`.

```bash
git clone https://github.com/hippke/vernier
cd vernier
make WERROR=1
pip install -e ".[dev]"
make test
```

See [docs/installation.md](docs/installation.md) for compiler, FFTW3f, CUDA, and Lean 4 prerequisites.

## Running tests before opening a PR

There is no remote CI service; please run the local test targets before submitting a pull request:

```bash
make headercheck      # verifies include/vernier.h compiles standalone in C17, C11, and C++17
make WERROR=1         # strict warning-free build (AVX2 + scalar)
make test             # default suite: headercheck + all C tests (AVX2 & scalar) + fast Python tests
make test-asan        # C unit tests under AddressSanitizer + UndefinedBehaviorSanitizer + LeakSanitizer
```

For larger changes that touch the planner, certifier, GPU kernels, or Lean proofs, also run the relevant extended
targets:

```bash
make test-full        # full CPU Python suite (includes @pytest.mark.slow and @pytest.mark.lean when built)
make GPU=1 test-gpu   # CUDA test suite (requires CUDA toolkit and GPU)
make test-lean        # Lean 4 certificate instance compilation (requires elan and `make lean-build`)
```

See [docs/testing.md](docs/testing.md) for markers, timeouts, and memory-limit notes (do not run GPU or Lean tests
under `prlimit --as` / `ulimit -v`).

## Code guidelines

### C and CUDA (`include/`, `src/`)

- **Standard and warnings**: C17, `-Wall -Wextra -Werror` clean (`make WERROR=1`) on GCC 12+ and Clang.
- **No `-ffast-math`**: `include/vernier/prec.h` refuses to compile with `-ffast-math`. `-std=c17` implies
  `-ffp-contract=off`; use explicit FMA intrinsics where fused multiply-add is desired so AVX2 and scalar builds stay
  consistent.
- **Scalar twin**: every AVX2/AVX-512 kernel must have a scalar counterpart compiled under `-DVN_SCALAR`
  (`build/libvernier_scalar.so`). Both builds are exercised by `make test-c`.
- **Precision rules**: follow `include/vernier/prec.h` (R1–R9) — fp64 for GPS times, reference epochs, timing tables,
  and span-referenced phases; fp64 ingress rescaling of SFT bins before fp32 operations; 64-byte alignment; threshold
  comparisons via `VN_PASSES` (`stat >= x * (1 - VN_THRESH_GUARD)`).
- **Error handling and memory**: public entry points return `vn_status` and reject `NULL` or inconsistent arguments
  with `VN_EINVAL`. Allocate working memory from the caller's `vn_arena` where applicable, keep `vn_counters`
  thread-private, and avoid hidden mutable global state (except the serialised FFTW plan cache).
- **Determinism**: results are bit-identical for any OpenMP thread count and tile order when using a fixed FFTW plan
  (`VERNIER_FFTW_MODE=estimate` or a shared wisdom file via `VERNIER_FFTW_WISDOM`; sorted survivors and deterministic
  Philox streams keyed by `(seed, stage, tile, purpose, rng_stream, index)`). Under the default adaptive FFTW planner,
  results agree up to FFT-plan floating-point rounding at threshold edges.
- **CUDA kernels**: guard CUDA error returns with descriptive messages, verify parity against the CPU build, and use
  one execution backend per process (process-wide backend selection is not thread-safe to switch concurrently across
  host threads).

### Python (`python/vernier/`)

- **Control plane only**: keep hot numerical loops in C/CUDA; Python handles planning, certification, I/O, and
  high-level orchestration.
- **Fast imports**: top-level exports in `python/vernier/__init__.py` use PEP 562 lazy loading so `import vernier`
  stays fast and does not eagerly import `numpy` or `scipy`. Keep new top-level symbols lazy.
- **Model twins**: every C search primitive has a corresponding model twin (`python/vernier/twins*.py`) describing its
  operation counts, null tail, miss law, and memory usage. Keep twins and kernels in sync; unit tests check twin/kernel
  agreement.
- **Linting and tests**: keep `python/vernier/` and `tests/` free of `pyflakes` warnings, keep default unit tests fast
  (< 1 s each) and parallel-safe under `pytest-xdist` (use `tmp_path`, avoid mutating shared fixtures or globals), and
  mark slow/GPU/Lean tests with the markers registered in `pyproject.toml`.

### Licence headers

Every source and test file must carry the SPDX header at the top:

```c
/* SPDX-License-Identifier: GPL-3.0-or-later */
```

or in Python:

```python
# SPDX-License-Identifier: GPL-3.0-or-later
```

All contributions are licensed under GPL-3.0-or-later (see [LICENSE](LICENSE)).
