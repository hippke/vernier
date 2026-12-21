# SPDX-License-Identifier: GPL-3.0-or-later
# Vernier build. Dependencies: gcc (or clang with libomp-dev), libfftw3-dev (with libfftw3f_omp), optional CUDA toolkit.
# Targets:
#   make              libvernier.so (AVX2/FMA) and libvernier_scalar.so (scalar reference, -DVN_SCALAR)
#   make WERROR=1     build with -Werror (strict development check)
#   make GPU=1        include CUDA kernels (requires nvcc / CUDA toolkit)
#   make cg           libvernier_cg.so (callgrind cost build, -DVN_CG, needs valgrind/callgrind.h)
#   make headercheck  vernier.h compiles alone with -Wall -Wextra -Wpedantic -Werror (C17, C11, C++17)
#   make test         headercheck + C unit tests (both builds) + fast Python tests (self-contained)
#   make test-full    headercheck + C unit tests + full CPU Python suite (incl. slow, excl. external_data)
#   make test-gpu     GPU test suite (needs GPU=1; use RSS/cgroup limits rather than prlimit --as, as CUDA
#                     reserves >15 GiB of virtual address space)
#   make info         toolchain and FFTW detection
# Sources: every src/<package>/*.c is compiled; packages add files without touching this Makefile.
# Machine settings (optional, not tracked): local.mk next to this Makefile, e.g. `FFTW_PREFIX := /opt/fftw`.
# Without FFTW3f the build stops; NO_FFTW=1 builds a library without spectra (searches fail with VN_EBACKEND).

-include local.mk

CC      ?= gcc
CXX     ?= g++
PYTHON  ?= python3
BUILD   ?= build
GPU     ?= 0
NVCC    ?= nvcc
# CUDA_ARCH: explicit override (single sm_XX or space-separated list); when unset or "native" with GPU=1,
# auto-detects the local GPU via nvidia-smi and falls back to sm_120 if no GPU is detected.

# ---- FFTW3f: FFTW_PREFIX=... overrides; else pkg-config, /usr, the vendored copy, or active CONDA_PREFIX -----------
ifeq ($(origin FFTW_PREFIX), undefined)
  FFTW_PREFIX := $(shell pkg-config --variable=prefix fftw3f 2>/dev/null)
  ifeq ($(FFTW_PREFIX),)
    ifneq ($(wildcard /usr/include/fftw3.h),)
      FFTW_PREFIX := /usr
    else ifneq ($(wildcard third_party/fftw/install/include/fftw3.h),)
      FFTW_PREFIX := $(CURDIR)/third_party/fftw/install
    else ifneq ($(CONDA_PREFIX),)
      ifneq ($(wildcard $(CONDA_PREFIX)/include/fftw3.h),)
        FFTW_PREFIX := $(CONDA_PREFIX)
      endif
    endif
  endif
endif
ifneq ($(FFTW_PREFIX),)
  ifneq ($(wildcard $(FFTW_PREFIX)/include/fftw3.h),)
    ifneq ($(wildcard $(FFTW_PREFIX)/lib/libfftw3f.so $(FFTW_PREFIX)/lib/x86_64-linux-gnu/libfftw3f.so),)
      HAVE_FFTW := 1
    endif
  endif
endif
ifeq ($(HAVE_FFTW),1)
  FFTW_CFLAGS := -DVN_HAVE_FFTW -isystem $(FFTW_PREFIX)/include
  FFTW_LIBDIR := $(firstword $(dir $(wildcard $(FFTW_PREFIX)/lib/libfftw3f.so $(FFTW_PREFIX)/lib/x86_64-linux-gnu/libfftw3f.so)))
  FFTW_LIBS   := -L$(FFTW_LIBDIR) -Wl,-rpath,$(FFTW_LIBDIR) -lfftw3f_omp -lfftw3f
else
  FFTW_CFLAGS :=
  FFTW_LIBS   :=
  # Stop unless asked for a library without FFTW (its spectra return VN_EBACKEND, so it cannot run a search);
  # `make info` and `make clean` still work.
  ifneq ($(NO_FFTW),1)
    ifneq ($(filter-out info clean,$(or $(MAKECMDGOALS),all)),)
      $(error FFTW3f not found (single precision with libfftw3f_omp, headers included). Install libfftw3-dev, \
        set FFTW_PREFIX=<prefix> on the command line or in local.mk, or build a copy with scripts/vendor_fftw.sh; \
        NO_FFTW=1 builds without FFTW (no spectra: searches fail with VN_EBACKEND))
    endif
  endif
endif

# ---- CUDA (GPU=1): nvcc on PATH or via CUDA_HOME ------------------------------------------------------------------
ifeq ($(GPU),1)
  ifeq ($(origin CUDA_ARCH), undefined)
    _CUDA_CAP := $(shell nvidia-smi --query-gpu=compute_cap --format=csv,noheader 2>/dev/null | head -n1 | tr -d '[:space:].')
    CUDA_ARCH := $(if $(_CUDA_CAP),sm_$(_CUDA_CAP),sm_120)
  else ifeq ($(CUDA_ARCH),native)
    _CUDA_CAP := $(shell nvidia-smi --query-gpu=compute_cap --format=csv,noheader 2>/dev/null | head -n1 | tr -d '[:space:].')
    CUDA_ARCH := $(if $(_CUDA_CAP),sm_$(_CUDA_CAP),sm_120)
  endif
  CUDA_HOME ?= $(patsubst %/bin/nvcc,%,$(shell command -v $(NVCC) 2>/dev/null))
  CUDA_INCDIR := $(CUDA_HOME)/include
  CUDA_LIBDIR := $(CUDA_HOME)/lib
  ifeq ($(wildcard $(CUDA_LIBDIR)/libcudart.so),)
    CUDA_LIBDIR := $(CUDA_HOME)/lib64
  endif
  _CUDA_LAST_NUM := $(patsubst compute_%,%,$(patsubst sm_%,%,$(lastword $(CUDA_ARCH))))
  CUDA_GENCODE := $(foreach a,$(CUDA_ARCH),-gencode arch=compute_$(patsubst compute_%,%,$(patsubst sm_%,%,$(a))),code=$(a)) \
                  -gencode arch=compute_$(_CUDA_LAST_NUM),code=compute_$(_CUDA_LAST_NUM)
  CUDA_CFLAGS := -DVN_HAVE_CUDA -DVN_GPU
  CUDA_LIBS   := -L$(CUDA_LIBDIR) -Wl,-rpath,$(CUDA_LIBDIR) -lcudart -lcufft -lstdc++
  NVCC_FLAGS  := -O3 $(CUDA_GENCODE) -Iinclude -I$(CUDA_INCDIR) -I$(CUDA_INCDIR)/cccl -DVN_HAVE_CUDA -DVN_GPU -Xcompiler -fPIC
  SRC_CU      := $(sort $(wildcard src/gpu/*.cu))
  OBJ_CU      := $(patsubst src/%.cu,$(BUILD)/cuda/%.o,$(SRC_CU))
else
  CUDA_ARCH   ?= sm_120
  CUDA_CFLAGS :=
  CUDA_LIBS   :=
  SRC_CU      :=
  OBJ_CU      :=
endif

# ---- flags --------------------------------------------------------------------------------------------------------
# -std=c17 implies -ffp-contract=off: kernels use explicit FMA intrinsics, so scalar and AVX2 builds stay comparable.
# Never add -ffast-math (prec.h rule R8; the header refuses to compile with it).
WERROR     ?= 0
ifeq ($(WERROR),1)
  WARN     := -Wall -Wextra -Werror -Wno-unknown-pragmas
else
  WARN     := -Wall -Wextra -Wno-unknown-pragmas
endif
COMMON     := -std=c17 -fPIC -fopenmp -Iinclude $(WARN) $(FFTW_CFLAGS) $(CUDA_CFLAGS) -D_POSIX_C_SOURCE=200809L
FLAGS_AVX2 := -O3 -mavx2 -mfma $(CUDA_CFLAGS)
FLAGS_SCAL := -O3 -march=x86-64 -DVN_SCALAR
FLAGS_CG   := -O3 -g -mavx2 -mfma -DVN_CG
LDLIBS     := $(FFTW_LIBS) -fopenmp -lm
LDLIBS_AVX2 := $(LDLIBS) $(CUDA_LIBS)

ifeq ($(GPU),1)
AVX2_DIR := $(BUILD)/avx2_gpu
else
AVX2_DIR := $(BUILD)/avx2
endif
SRC := $(sort $(wildcard src/*/*.c))
OBJ_AVX2 := $(patsubst src/%.c,$(AVX2_DIR)/%.o,$(SRC))
OBJ_SCAL := $(patsubst src/%.c,$(BUILD)/scalar/%.o,$(SRC))
OBJ_CG   := $(patsubst src/%.c,$(BUILD)/cg/%.o,$(SRC))
HDR := include/vernier.h include/vernier/prec.h include/vernier/phase_model.h $(wildcard src/*/*.h) $(wildcard src/*/*/*.h)

.PHONY: all cg headercheck test test-smoke test-full test-gpu test-lean lean-build test-external test-asan test-c test-c-smoke test-py test-py-full info clean
all: $(BUILD)/libvernier.so $(BUILD)/libvernier_scalar.so

$(AVX2_DIR)/%.o: src/%.c $(HDR)
	@mkdir -p $(dir $@)
	$(CC) $(COMMON) $(FLAGS_AVX2) -DVN_CFLAGS='"$(FLAGS_AVX2)"' -c $< -o $@
$(BUILD)/scalar/%.o: src/%.c $(HDR)
	@mkdir -p $(dir $@)
	$(CC) $(filter-out $(CUDA_CFLAGS),$(COMMON)) $(FLAGS_SCAL) -DVN_CFLAGS='"$(FLAGS_SCAL)"' -c $< -o $@
$(BUILD)/cg/%.o: src/%.c $(HDR)
	@mkdir -p $(dir $@)
	$(CC) $(filter-out $(CUDA_CFLAGS),$(COMMON)) $(FLAGS_CG) -DVN_CFLAGS='"$(FLAGS_CG)"' -c $< -o $@
$(BUILD)/cuda/%.o: src/%.cu $(HDR)
	@mkdir -p $(dir $@)
	$(NVCC) $(NVCC_FLAGS) -c $< -o $@

$(BUILD)/libvernier.so: $(OBJ_AVX2) $(OBJ_CU)
	$(CC) -shared -o $@ $^ $(LDLIBS_AVX2)
$(BUILD)/libvernier_scalar.so: $(OBJ_SCAL)
	$(CC) -shared -o $@ $^ $(LDLIBS)
$(BUILD)/libvernier_cg.so: $(OBJ_CG)
	$(CC) -shared -o $@ $^ $(LDLIBS)
cg: $(BUILD)/libvernier_cg.so

# ---- header check ------------------------------------------------------------------------------------------------
$(BUILD)/headercheck.stamp: $(HDR) tests/unit/headercheck.c
	@mkdir -p $(BUILD)
	$(CC) -std=c17 -Wall -Wextra -Wpedantic -Werror -Iinclude -c tests/unit/headercheck.c -o $(BUILD)/hc_c.o
	$(CC) -std=c11 -Wall -Wextra -Wpedantic -Werror -Iinclude -c tests/unit/headercheck.c -o $(BUILD)/hc_c11.o
	$(CXX) -std=c++17 -Wall -Wextra -Werror -Iinclude -x c++ -c tests/unit/headercheck.c -o $(BUILD)/hc_cxx.o
	@touch $@
headercheck: $(BUILD)/headercheck.stamp

# ---- tests -------------------------------------------------------------------------------------------------------
UNIT_C := $(sort $(wildcard tests/unit/test_*.c))
$(BUILD)/tests/%: tests/unit/%.c $(BUILD)/libvernier.so $(HDR)
	@mkdir -p $(dir $@)
	$(CC) $(COMMON) $(FLAGS_AVX2) $< -o $@ -L$(BUILD) -Wl,-rpath,'$$ORIGIN/..' -lvernier $(LDLIBS_AVX2)
$(BUILD)/tests_scalar/%: tests/unit/%.c $(BUILD)/libvernier_scalar.so $(HDR)
	@mkdir -p $(dir $@)
	$(CC) $(filter-out $(CUDA_CFLAGS),$(COMMON)) $(FLAGS_SCAL) $< -o $@ -L$(BUILD) -Wl,-rpath,'$$ORIGIN/..' -lvernier_scalar $(LDLIBS)

TESTBIN := $(patsubst tests/unit/%.c,$(BUILD)/tests/%,$(UNIT_C)) $(patsubst tests/unit/%.c,$(BUILD)/tests_scalar/%,$(UNIT_C))

TEST_C_TIMEOUT ?= 120
PYTEST_TIMEOUT ?= 60
PYTEST_ARGS    ?=
SMOKE_C_NAMES  := test_core test_exec test_integ test_select test_multicol_edges test_lowpass_exact \
                  test_segcomb_fftgrid_edges test_mcfg_edges test_mtfseg_edges test_combine test_prep \
                  test_bank test_spectra test_sums
TESTBIN_SMOKE  := $(addprefix $(BUILD)/tests/,$(SMOKE_C_NAMES))

# Auto-detect CPU count allowed by taskset/sched_getaffinity so parallel test runs stay inside assigned cores.
define RUN_C_BINS
	@set -e; \
	jobs="$${TEST_C_JOBS:-$$($(PYTHON) -c 'import os; print(len(os.sched_getaffinity(0)))' 2>/dev/null || nproc 2>/dev/null || echo 1)}"; \
	if [ "$$jobs" -gt 1 ]; then \
	  printf '%s\n' $(1) | xargs -P "$$jobs" -I{} sh -c 'echo "== {}"; OMP_NUM_THREADS=1 timeout $(TEST_C_TIMEOUT) {} || exit 255'; \
	else \
	  for t in $(1); do echo "== $$t"; OMP_NUM_THREADS=$${OMP_NUM_THREADS:-1} timeout $(TEST_C_TIMEOUT) $$t; done; \
	fi
endef

define RUN_PYTEST
	@set -e; \
	workers="$${PYTEST_WORKERS:-$$($(PYTHON) -c 'import os; print(len(os.sched_getaffinity(0)))' 2>/dev/null || echo 1)}"; \
	extra=""; \
	if [ "$(2)" = "parallel" ] && [ "$$workers" -gt 1 ] && $(PYTHON) -I -c "import xdist" 2>/dev/null; then \
	  extra="$$extra -n $$workers --dist worksteal"; \
	fi; \
	if $(PYTHON) -I -c "import pytest_timeout" 2>/dev/null; then \
	  extra="$$extra --timeout=$(3)"; \
	fi; \
	VERNIER_LIB=$(CURDIR)/$(BUILD)/libvernier.so OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 \
	  VERNIER_TEST_TIMEOUT_S=$(3) $(PYTHON) -I -m pytest -q -p no:cacheprovider $$extra $(1) $(PYTEST_ARGS) tests
endef

# C unit tests never pick up a machine's installed FFTW wisdom (~/.cache/vernier/fftw)
test-c: export VERNIER_FFTW_WISDOM=none
test-c: $(TESTBIN)
	$(call RUN_C_BINS,$(TESTBIN))

test-c-smoke: export VERNIER_FFTW_WISDOM=none
test-c-smoke: $(TESTBIN_SMOKE)
	$(call RUN_C_BINS,$(TESTBIN_SMOKE))

test-py: all
	$(call RUN_PYTEST,-m "not slow and not gpu and not external_data and not lean",parallel,$(PYTEST_TIMEOUT))

test-py-full: all
	$(call RUN_PYTEST,-m "not gpu and not external_data",parallel,$(PYTEST_TIMEOUT))

test-external: all
	$(call RUN_PYTEST,-m "external_data and not gpu",parallel,$(PYTEST_TIMEOUT))

test-smoke: headercheck test-c-smoke all
	$(call RUN_PYTEST,-m "smoke and not gpu and not external_data and not lean",parallel,30)

test-gpu: all
	$(call RUN_PYTEST,-m "gpu",serial,120)

# Lean: verify all paper Lean libraries + emitted design_guarantee instances (needs elan; setup: cd lean && lake exe cache get && lake build)
# Do not run under prlimit --as / ulimit -v (Lean fails with 'failed to create thread'); use a cgroup/RSS cap instead.
test-lean:
	VERNIER_LIB=$(CURDIR)/$(BUILD)/libvernier.so $(PYTHON) -I -m pytest -q -p no:cacheprovider -m lean -rs tests/unit/test_cert_lean.py tests/unit/test_lean_atlas.py tests/unit/test_lean_paper.py

lean-build:
	cd lean && lake exe cache get && lake build

test-asan:
	$(MAKE) BUILD=build_asan CC="$(CC) -fsanitize=address,undefined -fno-omit-frame-pointer -g" \
	  ASAN_OPTIONS=detect_leaks=1:detect_stack_use_after_return=1:strict_string_checks=1 \
	  UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 test-c

test: headercheck test-c test-py

test-full: headercheck test-c test-py-full

info:
	@echo "CC        $$($(CC) --version | head -1)"
	@echo "FFTW      $(if $(HAVE_FFTW),$(FFTW_PREFIX) (lib $(FFTW_LIBDIR)),not found: set FFTW_PREFIX (command line or local.mk) or run scripts/vendor_fftw.sh)"
	@echo "GPU       $(GPU) (NVCC=$(NVCC) ARCH=$(CUDA_ARCH) CUDA_HOME=$(CUDA_HOME))"
	@echo "sources   $(SRC) $(SRC_CU)"

clean:
	rm -rf $(BUILD)
