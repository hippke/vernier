# GPU Execution

Vernier includes an optional CUDA backend (`src/gpu/`) that executes the full tile pipeline — barycentring /
band-series upload, segment spectra, stage combiners, threshold selection, and child gathering — directly on an
NVIDIA GPU.

## Building with CUDA support

Build `libvernier.so` with `GPU=1` (requires the NVIDIA CUDA Toolkit providing `nvcc`, `libcudart`, and `libcufft`):

```bash
make GPU=1
pip install -e .
```

By default, `make GPU=1` queries `nvidia-smi` to detect the local GPU's compute capability and compiles native SASS
plus forward-compatible PTX for it (falling back to `sm_120` when no GPU is attached on a build node). Override the
target architecture explicitly with `CUDA_ARCH`:

```bash
make GPU=1 CUDA_ARCH=sm_80             # NVIDIA A100
make GPU=1 CUDA_ARCH=sm_89             # Ada Lovelace (e.g. L40S, RTX 40xx)
make GPU=1 CUDA_ARCH=sm_120            # Blackwell consumer (e.g. RTX 5060)
make GPU=1 CUDA_ARCH="sm_80 sm_89"     # fat binary covering multiple architectures
```

If `nvcc` is not on `PATH`, pass `CUDA_HOME=/usr/local/cuda` or `NVCC=/path/to/nvcc`. Verify the build with
`make info GPU=1` and run the GPU test suite with `make test-gpu`.

## Planning and running on GPU

Pass `device="gpu"` (or `device="auto"`, which selects GPU automatically when a CUDA build and device are available
or when a `gpu-hours` / `gpu-s` budget unit is used):

```python
# Requires a GPU=1 build and an available CUDA GPU
import vernier

data = vernier.Data.synthetic((200.0, 200.5), duration_days=5.0, sqrt_sn=1.0, seed=42)
target = vernier.Target(ra="23h23m27.9s", dec="+58d48m42s", f=(200.0, 200.5), age_yr=330.0)

design = vernier.plan_search(target, data, budget="10 gpu-s", device="gpu", time_limit_s=10.0)
result = design.run(data, device="gpu")
print(result.summary())
```

When `device="gpu"` is requested without a GPU-calibrated price table, `plan_search` converts GPU time to CPU-core
equivalent time using a reference throughput factor (`25×` one CPU core) and binds `design.device = "gpu"`. You can
also run any CPU-planned `Design` on a GPU by passing `device="gpu"` to `design.run(...)`.

## Device-resident whole-tile executor

By default (`VERNIER_GPU_EXEC=2`), when every spectra provider and combiner in a plan has a CUDA implementation,
Vernier runs the **device-resident whole-tile executor**:

- SFT inputs or prepared band series are uploaded once per tile (or prepared on-device via pipelined barycentring).
- Spectra, combination, selection, and child-gather stages stay on the GPU with no intermediate host round-trips
  except surviving candidate lists.
- Each stage spectrum buffer is evicted from VRAM immediately after the last stage that reads it.
- Pinned host staging buffers and two CUDA streams overlap the next tile's upload with the current tile's compute,
  and small tiles are automatically batched together.

Control the execution mode with `VERNIER_GPU_EXEC`:

| `VERNIER_GPU_EXEC` | Mode |
|---|---|
| `2` (default) | Device-resident whole-tile executor with two-stream overlap, stage eviction, and multi-tile batching |
| `1` | Single-tile device-resident path |
| `0` | Kernel-by-kernel GPU execution (host–device transfers at every kernel boundary; mainly for diagnostics) |

Plans that include a stage without a CUDA kernel automatically fall back to mixed CPU/GPU execution while preserving
results.

## VRAM management and memory limits

At run time, Vernier queries live free device memory via `cudaMemGetInfo()` (reserving 256 MiB headroom) and caps
device allocations to the active VRAM budget.

- **`VERNIER_GPU_BUDGET_MB`**: optionally caps the usable VRAM budget in MiB (e.g., `VERNIER_GPU_BUDGET_MB=3072` to
  share an 8 GiB desktop GPU cleanly).
- **`VERNIER_GPU_MEM_SKIP`**: GPU tests marked `@pytest.mark.gpu_mem(gib)` skip automatically when `nvidia-smi`
  reports fewer than `gib` GiB free; set `VERNIER_GPU_MEM_SKIP=0` to force running them.
- **Do not use `prlimit --as` or `ulimit -v`**: CUDA reserves more than 15 GiB of virtual address space at
  initialisation even when using only a few hundred MiB of physical RAM/VRAM. Setting a virtual address-space limit
  causes spurious `CUFFT_INTERNAL_ERROR` or CUDA initialisation failures. Use a cgroup or RSS limit for host memory
  and `VERNIER_GPU_BUDGET_MB` for VRAM.

## CPU/GPU parity

GPU kernels follow the same precision rules (`include/vernier/prec.h`: fp64 GPS times and span-referenced phases,
fp64 SFT ingress scaling, explicit threshold guard `VN_PASSES`) and the same deterministic Philox random shifts as
the CPU build. Across verified designs and software-injection campaigns on RTX 5060 and A100, CPU and GPU stage
survivor counts agree within the floating-point rounding class and recover the same injected signals.

## Measured GPU performance (and B200 estimate)

For the one-year directed search benchmark ($f \in [20, 1500]\,\mathrm{Hz}$, $\tau = 330\,\mathrm{yr}$, gapped O3
data; see [Performance](performance.md) for full details and CPU reference timings):

- **NVIDIA A100 (40 GiB VRAM, measured)**: 6–70× faster than a single AMD EPYC 4565P core (4.3 GHz) from
  $D_{90} \approx 16\,\mathrm{Hz}^{-1/2}$ upward (about as fast as one CPU core below $D_{90} \approx 2$ where fixed
  launch overhead dominates):
  - $D_{90} = 17$ in 5 s, $25.5$ in 4 min, $37.2$ in 15 min, $49$ in 3 h, $81$ in 130 h, and $135.5$ in
    $2.0 \times 10^5$ card-hours (full search time = number of tiles × mean measured tile time; depths from CPU
    injections of the same plans).
- **NVIDIA RTX 5060 (capped at 3 GiB VRAM, measured)**: 5–17× faster than one AMD EPYC 4565P core above
  $D_{90} = 59$, reaching $D_{90} = 128.9$ in $3.2 \times 10^5$ card-hours and $D_{90} = 135.7$ in $2.4 \times 10^6$
  card-hours with tiles fitted to 3 GiB.
- **NVIDIA B200 (estimated, not measured)**: scaling the measured A100 curve by the ratio of memory bandwidths
  ($8.0 / 1.555\,\mathrm{TB\,s}^{-1} \approx 5.1\times$, uncertain by a factor of a few) gives $D_{90} = 37$ in
  ~3 min and $D_{90} = 43$ in ~17 min.
