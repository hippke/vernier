# Installation

Vernier consists of a compiled C17 shared library (`libvernier.so`, with optional CUDA support) and a Python control
plane (`vernier`). The quickest way to install it is the binary wheel from PyPI:

```bash
pip install vernier-gw                        # import vernier; command-line tool `vernier`
pip install "vernier-gw[pandas,lal,gwosc]"    # with optional extras
```

The PyPI distribution is named `vernier-gw` (the name `vernier` belongs to an unrelated project); the package is
imported as `vernier`. The wheel (Linux x86-64, Python $\ge 3.10$, CPU with AVX2 and FMA) bundles `libvernier.so`
together with FFTW3f and the OpenMP runtime, so no compiler or system libraries are needed. It is a CPU build; for the
CUDA GPU backend, other platforms, or development, build from source as described below. Check the installation with
`vernier info` or `python -c "import vernier; print(vernier.build_info())"`.

## Requirements

### C library (required)

- **OS / CPU**: Linux x86-64 with AVX2 and FMA (`libvernier_scalar.so` provides a portable x86-64 scalar reference
  build; AVX-512 kernels are dispatched automatically at run time when supported by the CPU and OS).
- **C/C++ compiler**: `gcc` 12+ or `clang` with OpenMP support (`libomp-dev` on Debian/Ubuntu when using Clang), plus
  `g++` for `make headercheck`.
- **FFTW3 (single precision + OpenMP)**: `libfftw3-dev` providing `fftw3.h`, `libfftw3f.so`, and `libfftw3f_omp.so`.

On Debian/Ubuntu:

```bash
sudo apt-get install build-essential libfftw3-dev pkg-config
```

### Python package (required)

- **Python** $\ge 3.10$
- Runtime Python packages (installed automatically by `pip`):
  - `numpy`
  - `scipy`
  - `cffi`
  - `jsonschema >= 4.18`
  - `python-flint >= 0.9` (interval arithmetic via `arb` for certification)
  - `mpmath`

### Optional dependencies

| Feature | Requirement | Install extra / setup |
|---|---|---|
| CUDA GPU execution | NVIDIA CUDA Toolkit (`nvcc`, `libcudart`, `libcufft`) + CUDA-capable GPU | build with `make GPU=1` |
| DataFrame export (`to_dataframe()`) | `pandas >= 1.5` | `pip install "vernier-gw[pandas]"` |
| Real-data LAL ephemeris timing (`timing="lal"`) | `lalsuite >= 7.0` (`lalpulsar`) | `pip install "vernier-gw[lal]"` |
| Public GWOSC strain download & SFT building (`vernier.gwosc`) | `requests >= 2.28`, `h5py >= 3.8` | `pip install "vernier-gw[gwosc]"` |
| Running the full test suite | `pytest >= 8.0`, `pytest-xdist >= 3.5`, `pytest-timeout >= 2.3`, `coverage >= 7.0` | `pip install -e ".[dev]"` |
| Machine-checked Lean 4 proofs & certificate checking | `elan` (Lean 4 `v4.37.0-rc1` + Mathlib + Tau Ceti) | `make lean-build` (first full build compiles imported Tau Ceti modules unless cached: ~2–4 min on 15 cores, up to ~55 min on fewer cores; `lake build GwReach` takes ~15 s; see [Lean proofs](lean.md)) |

## Build and install from source

The requirements below apply to source builds only; `pip install vernier-gw` needs none of them.
```bash
git clone https://github.com/hippke/vernier
cd vernier

# 1. Build the C shared libraries (build/libvernier.so and build/libvernier_scalar.so)
make

# 2. Install the Python package (editable install)
pip install -e .
```

To install optional Python extras at the same time:

```bash
pip install -e ".[pandas,lal,dev]"
```

A standard non-editable install (`pip install .`) also works: it runs `make build/libvernier.so` and bundles the
library in the installed package (make variables such as `FFTW_PREFIX`, `GPU=1` or `CUDA_ARCH` are read from the
environment or `local.mk`; `VERNIER_MAKE_ARGS` passes further arguments). The certified design atlas
(`python/vernier/data/frontier.jsonl`), JSON schemas, and built-in price tables are bundled as package data
(`VERNIER_ATLAS` overrides the bundled atlas). Top-level exports in `vernier` are loaded lazily, so `import vernier`
completes in under 1 ms without eagerly importing NumPy or SciPy. `VERNIER_LIB` overrides the library path (see below).

### Machine-local build settings (`local.mk`) and FFTW3f

`make` automatically includes an optional, gitignored `local.mk` next to the `Makefile` for persistent machine-specific
settings, for example:

```makefile
FFTW_PREFIX := /opt/fftw
```

If FFTW3f (`fftw3.h`, `libfftw3f.so`, and `libfftw3f_omp.so`) is not found via `FFTW_PREFIX`, `pkg-config`, `/usr`,
`third_party/fftw/install`, or an active `CONDA_PREFIX`, `make` stops with an explicit error. If no system FFTW3f is
available, run `scripts/vendor_fftw.sh` to build a local copy under `third_party/fftw/install`. Passing `NO_FFTW=1`
opts out of FFTW3f (builds a library without spectra; searches fail with `VN_EBACKEND`).

### Optional CUDA GPU build

```bash
make GPU=1
pip install -e .
```

When `GPU=1` is set, the Makefile auto-detects the local GPU's compute capability via `nvidia-smi` (falling back to
`sm_120` if no GPU is detected). Override the target architecture(s) explicitly with `CUDA_ARCH`:

```bash
make GPU=1 CUDA_ARCH=sm_80             # NVIDIA A100
make GPU=1 CUDA_ARCH="sm_80 sm_89"     # multiple architectures
```

See [GPU execution](gpu.md) for runtime options and VRAM configuration.

### Building the PyPI wheel (maintainers)

The `manylinux2014` wheel is built from the sdist with a glibc 2.17 toolchain (e.g. conda-forge `gcc_linux-64` with
`sysroot_linux-64=2.17`, or a manylinux container) against an FFTW 3.3.10 built by the same compiler with
`scripts/vendor_fftw.sh` options, then repaired with `auditwheel`, which bundles FFTW3f and `libgomp`:

```bash
python -m build --sdist
FFTW_PREFIX=/path/to/fftw CC=x86_64-conda-linux-gnu-gcc pip wheel --no-deps dist/vernier_gw-*.tar.gz -w raw/
auditwheel repair raw/*.whl -w dist/
twine upload dist/*
```

## Makefile targets

| Target | Description |
|---|---|
| `make` (or `make all`) | Build `build/libvernier.so` (AVX2/FMA) and `build/libvernier_scalar.so` (scalar reference, `-DVN_SCALAR`) |
| `make GPU=1` | Include CUDA kernels (`src/gpu/*.cu`) in `build/libvernier.so` |
| `make WERROR=1` | Build with `-Werror` (strict warning check) |
| `make NO_FFTW=1` | Opt out of FFTW3f (builds without spectra; searches fail with `VN_EBACKEND`) |
| `make cg` | Build `build/libvernier_cg.so` with Callgrind instrumentation (`-DVN_CG`, requires `valgrind/callgrind.h`) |
| `make headercheck` | Verify `include/vernier.h` compiles standalone in C17, C11, and C++17 with `-Wall -Wextra -Wpedantic -Werror` |
| `make info` | Print detected compiler, FFTW3f prefix/library, GPU settings, and source files |
| `make test` | Run `headercheck`, all C unit tests (AVX2 & scalar), and the fast self-contained Python test suite (~45 s on 4 cores) |
| `make test-full` | Run the full CPU suite (including `@pytest.mark.slow`, plus `@pytest.mark.lean` when `lean/` is built) |
| `make test-gpu` | Run GPU tests (requires `make GPU=1` and a CUDA device) |
| `make lean-build` | Fetch prebuilt Mathlib cache and build the default Lean 4 libraries in `lean/` (first build compiles imported Tau Ceti modules unless cached: ~2–4 min on 15 cores, up to ~55 min on fewer cores; use `cd lean && lake build GwReach` for certificate checking only) |
| `make test-lean` | Run Lean 4 certificate compilation tests |
| `make test-external` | Run optional maintainer tests requiring external benchmark data (`-m "external_data and not gpu"`) |
| `make test-asan` | Build and run C unit tests under ASan + UBSan + LSan (`build_asan/`) |
| `make clean` | Remove the `build/` directory |

## Verifying the installation

Check that the library loads and inspect its compile-time features:

```bash
vernier info
```

Example output:

```json
{
 "library": "/path/to/vernier/build/libvernier.so",
 "abi": 5,
 "version": "0.2.0",
 "avx2": true,
 "openmp": true,
 "fftw": true,
 "callgrind": false,
 "fftw_version": "fftw-3.3.11-sse2-avx",
 "cflags": "-O3 -mavx2 -mfma "
}
```

Then run the default self-contained test suite and the quickstart script:

```bash
make test
python examples/quickstart.py
```

## Environment variables

| Variable | Effect |
|---|---|
| `FFTW_PREFIX` | Build-time override for the FFTW3f installation prefix (if not found via `pkg-config`, `/usr`, `third_party/fftw/install`, or active `CONDA_PREFIX`) |
| `CUDA_ARCH` | Build-time CUDA architecture(s) for `make GPU=1` (e.g. `sm_80`, `sm_120`, or `native`) |
| `CUDA_HOME` | Build-time CUDA toolkit prefix if `nvcc` is not on `PATH` |
| `VERNIER_LIB` | Runtime path to `libvernier.so` (defaults to `<source-tree>/build/libvernier.so` if built, else the copy bundled in the wheel) |
| `VERNIER_ATLAS` | Runtime path to an alternative `frontier.jsonl` atlas (defaults to the bundled package data) |
| `VERNIER_CFFI` | CFFI binding mode: `auto` (default: compiled API mode if available, else ABI), `api`, or `abi` |
| `VERNIER_FFTW_MODE` | FFTW planning mode: `adaptive` (default), `estimate`, `eager`, or `wisdom` (strict deterministic mode with a wisdom file) |
| `VERNIER_FFTW_WISDOM` | Path to an FFTW3f wisdom file, or `none` to disable loading wisdom |
| `VERNIER_AVX512` | Set to `0` to disable runtime AVX-512 dispatch on AVX-512-capable CPUs |
| `VERNIER_RETAINED_LAW` | Retained-power law of the certifier: `cos2/1` (default) or `linear/1`. `linear/1` is a legacy mode that reproduces the 0.1.0 certificates and atlas depths byte for byte (including depths above their own re-derivation); it is not a certified mode (see [Method](method.md)) |
| `VERNIER_GPU_BUDGET_MB` | Cap CUDA device VRAM usage in MiB (see [GPU execution](gpu.md)) |
| `VERNIER_GPU_EXEC` | GPU executor mode: `2` (default, device-resident whole-tile), `1` (single-tile resident), `0` (kernel-by-kernel) |
| `VERNIER_PLAN_MAX_RAM_GB` | Override the default per-process working-set memory limit used by the planner |
| `VERNIER_LEAN_PROJECT` | Path to a Lean 4 project directory for `vernier lean-emit --check` (defaults to `lean/` in the source tree) |

## Troubleshooting

- **FFTW3f not found**: `make` stops with an explicit error when FFTW3f is missing. Run `make info` to check where
  the Makefile looked. Either install `libfftw3-dev`, set `FFTW_PREFIX=/path/to/prefix` on the command line or in an
  untracked `local.mk`:
  ```bash
  make FFTW_PREFIX="$CONDA_PREFIX"
  ```
  or build a local copy with `scripts/vendor_fftw.sh`. Ensure `libfftw3f_omp.so` is present alongside `libfftw3f.so`
  (on Debian/Ubuntu both are in `libfftw3-dev`). Only pass `NO_FFTW=1` if you explicitly want a library without
  spectra.
- **`libvernier.so` not found at import/run time**: Build the C library with `make` first, or export
  `VERNIER_LIB=/absolute/path/to/libvernier.so` when running a non-editable install outside the repository directory.
- **Compiler rejects `-ffast-math`**: Vernier intentionally forbids `-ffast-math` in `include/vernier/prec.h` to
  preserve certified threshold guards and scalar/SIMD consistency. Do not pass `-ffast-math` in custom `CFLAGS`.
- **CUDA `CUFFT_INTERNAL_ERROR` or Lean `failed to create thread` under memory limits**: Do not run GPU or Lean
  workloads under a virtual address-space limit (`ulimit -v` or `prlimit --as`). CUDA reserves > 15 GiB of virtual
  address space on initialisation and the Lean runtime allocates virtual thread stacks. Use RSS or cgroup limits for
  host memory and `VERNIER_GPU_BUDGET_MB` for GPU memory.
- **LAL timing tables unavailable (`timing="lal"`)**: Install the optional `lalsuite` extra (`pip install -e ".[lal]"`),
  or pass a precomputed `vernier-timing/1` `.npz` file to `load_sfts(..., timing="timing.npz")`. For synthetic tests no
  LAL installation is needed (`timing="analytic"`).

## Third-party dependencies and licences

Vernier itself is licensed under **GPL-3.0-or-later** (see [`LICENSE`](../LICENSE)). External libraries are linked or
installed separately and retain their own licences:

- **FFTW3f** (`libfftw3f`, `libfftw3f_omp`): linked as a system library (or optionally built locally via
  `scripts/vendor_fftw.sh`); licensed under **GPL-2.0-or-later** (compatible with GPL-3.0-or-later).
- **Python runtime dependencies** (`numpy`, `scipy`, `cffi`, `jsonschema`, `python-flint`, `mpmath`, and optional
  `pandas`, `lalsuite`): installed via `pip` under their respective open-source licences (`python-flint` / FLINT is
  LGPL-3.0-or-later).
- **Lean 4 dependencies** (optional, under `lean/`): Lean 4, Mathlib, and Tau Ceti are fetched by Lake and licensed
  under **Apache-2.0** (see [Lean 4 proofs](lean.md#dependencies-and-licences)).
