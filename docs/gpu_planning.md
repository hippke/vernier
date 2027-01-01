# Device-aware GPU planning

GPU designs used to be chosen with CPU prices divided by a fixed factor (`DEFAULT_GPU_CORE_EQUIV = 25`). The measured
CPU/GPU ratio of the designs of the published speed figure runs from about 1 (tiny tiles, prep-bound) to 62 (N4 SC-BCC at large tiles), and
the best tile size on a GPU differs from the CPU's RAM fit. Device-aware planning prices plans with a whole-tile GPU
wall-time model per device and chooses the tiling inside the price.

## Use

```python
design = vernier.plan_search(target, data, budget="20 gpu-hours", device="a100")   # or "l4", "rtx5060"
design.report["gpu"]        # device, predicted gpu_s, chosen tiling (mode, n_tiles), host share, all tilings
```

Low level: `planner.plan(..., objective="core_s", knobs={"gpu_device": "a100"})` (budget in device seconds), or
`prices.with_gpu_device(table, "a100")` for any code that prices through `prices.plan_wall_cost`. Plain
`device="gpu"` keeps the old factor-25 behaviour. Without the knob every plan is unchanged.

## Model (`vernier/gpu_price.py`, `data/gpu_prices.json`, schema `vernier-gpu-prices/1`)

`t_tile = shape_scale[shape] * sum_f coef_f * x_f`, `x` per tile:

| feature | meaning |
|---|---|
| `const`, `stages` | fixed per-tile cost; per stage/spectra fixed cost |
| `pass`, `spectra`, `incoh_direct`, `incoh_tree`, `coh`, `children` | CPU kernel-price families of the tiled plan per tile (reference table `local-epyc4565p-s3`, probe prices) |
| `surv0`, `surv1` | expected noise survivors per tile at stage 0 / later stages (millions): host-side survivor handling |

Coefficients are non-negative, fitted on the log ratio to whole-tile card times of the executor (one host thread),
so the host-bound share is part of the measured wall. Tilings offered: the plan's own (if it fits) and
`fit_tile_to_ram` at 90 ... 6 % of the device's VRAM budget (as the timing harnesses), VRAM checked with the
executor's static estimate when a GPU build of libvernier is loaded, else the planner's RAM estimate.

Fit data (Vernier 0.2.0 executor): A100 110 card times of 51 designs (the designs of the published speed figure + 21
atlas designs at D_cert 15-71, at 1-4 tilings each); RTX 5060 60 card times of 39 designs (the figure designs + 10 atlas
designs timed as a held-out check). Leave-one-design-out rms error factor 1.29 (A100), 1.52 (RTX with the atlas designs).
Held-out A100 check (21 atlas designs, before they entered the fit): rms factor 1.24 and median error 9 % on N3/N4
rows, but N2 fdmt / SS rows ran ~2x slower than predicted (fixed by the refit: LODO 1.43 on them). The held-out RTX
check gave 1.22 on N4 SC-BCC rows, 1.6 on N3 mtf rows, 2.2 on N2 fdmt rows; treat RTX N2 / N3 / SS predictions of
designs unlike the fit set as +-2x, A100 ones as +-1.5x. L4 is the A100 model times the measured L4/A100 per-tile ratio (3.53;
not validated on a design scan). The fitted coefficients, their basis and validation are stored in
`data/gpu_prices.json`; `vernier.gpu_price.devices()` lists the devices.

## Certification

Planning only. The winner is re-tiled to its device tiling with `fit_tile_to_ram` (exact: tile narrowing keeps the
thresholds and the certified depth). On rectangle boxes the certificate is re-stamped (plan hash, per-tile survivor
bounds) as in `_optimize_wall_tile_width`; if the fit re-conforms a stage the plan is re-certified and kept only if
its depth is at least 0.995 x the certified depth. Per-tile boxes keep their certified tiling.
Under device pricing the SC-BCC re-balance (`rebalance`) is off unless asked for, because it balances CPU rows.
