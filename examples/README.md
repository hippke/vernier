# Examples and tutorials

| | |
|---|---|
| [`quickstart.ipynb`](quickstart.ipynb) | Jupyter notebook: synthetic SFTs, target, planning and certification, checkpointed run, sensitivity, signal injection and recovery, design atlas. Runs in well under a minute on one CPU core. |
| [`budget_tradeoff.ipynb`](budget_tradeoff.ipynb) | Jupyter notebook: `plan_search` over 10 orders of magnitude of CPU and GPU budgets for a one-year Cas A box, stage-architecture evolution (`Is`/`It`/`Ct`/`Cs`), and when a GPU pays off. Loads saved sweep data (`examples/budget_tradeoff/data/`) by default. |
| [`atlas.ipynb`](atlas.ipynb) | Jupyter notebook: browse the 733 bundled certified designs, plot the sensitivity-vs.-cost frontier, filter by family, memory, and span, turn an atlas row into a runnable `Design`, and compare with `plan_search`. Runs live in under a minute on one CPU core. |
| [`certificate_lean.ipynb`](certificate_lean.ipynb) | Jupyter notebook: inspect an interval-arithmetic `vernier-cert/1` certificate, verify it with Lean 4 (`vernier lean-emit --check`), and watch both the Python emitter and Lean 4 reject a tampered false-alarm bound. Loads saved Lean outputs (`examples/certificate_lean/data/`) when Lean is not installed. |
| [`upper_limits.ipynb`](upper_limits.ipynb) | Jupyter notebook: per-sub-band `upper_limit()` injection campaigns, measured vs. certified $D_{90}$, strain $h_0^{90\%}$, and astrophysical reach (equatorial ellipticity $\varepsilon$, $r$-mode amplitude $\alpha$, age-based spin-down limits). Loads saved 768-injection results (`examples/upper_limits/data/`) by default. |
| [`gwosc_data.ipynb`](gwosc_data.ipynb) | Jupyter notebook: public LIGO O4a strain via `vernier.gwosc.fetch`, 1800 s SFTs, running-median ASD, LVK line masks, and `vernier-timing/1` barycentring tables. Loads a saved O4a snapshot (`examples/gwosc_data/data/`) offline by default. |
| [`hardware_injection.ipynb`](hardware_injection.ipynb) | Jupyter notebook: recover LIGO O4a continuous-wave hardware injections (Pulsar 3 at $108.857\,\mathrm{Hz}$ and Pulsar 5 at $52.808\,\mathrm{Hz}$) in public H1+L1 data and compare recovered vs. catalog parameters and sidereal sidebands. Loads saved recoveries (`examples/hardware_injection/data/`) by default. |
| [`large_searches.ipynb`](large_searches.ipynb) | Jupyter notebook: pre-run time and memory estimates, fitting tiles to `max_ram_gb`, splitting by frequency band with tile-level checkpoint/resume, and distributing bands across machines. Runs live in ~1 min on one CPU core. |
| [`spin_wandering.ipynb`](spin_wandering.ipynb) | Jupyter notebook: single-harmonic spin-wandering tolerance (`wander=0` rigid vs. `wander=1, 2` `MAXPLUS_TRACK`), cost/depth trade-off, and Monte Carlo detection efficiency vs. wandering rate (cross-linked to `sun2019_dual_harmonic.ipynb`). Loads saved MC (`examples/spin_wandering/data/`) by default. |
| [`gpu.ipynb`](gpu.ipynb) | Jupyter notebook: CUDA execution (`device="gpu"`), VRAM budgets (`VERNIER_GPU_BUDGET_MB`), CPU/GPU parity, and measured RTX 5060 and A100 speed-ups. Loads saved GPU benchmark results (`examples/gpu/data/`) when no GPU is present. |
| [`sun2019_dual_harmonic.ipynb`](sun2019_dual_harmonic.ipynb) | Jupyter notebook reproducing Figs. 3–4 of Sun, Melatos & Lasky (2019): dual-harmonic spin-wandering tracking ($f_\star$, $2f_\star$, and both) with Vernier's `MAXPLUS_TRACK`. Loads saved Monte Carlo results by default (`examples/sun2019/data/`); runs in under a minute on one CPU core. |
| [`budget_tradeoff/`](budget_tradeoff), [`certificate_lean/`](certificate_lean), [`upper_limits/`](upper_limits), [`gwosc_data/`](gwosc_data), [`hardware_injection/`](hardware_injection), [`spin_wandering/`](spin_wandering), [`gpu/`](gpu), [`sun2019/`](sun2019) | helper modules and saved precomputed data for the tutorial notebooks |
| [`quickstart.py`](quickstart.py) | the same steps as a plain Python script |
| [`real_data.py`](real_data.py) | directed search template for public LIGO O4a SFTs (Vela Jr.) with line masks, per-band checkpointing and optional injection upper limits |
| [`plans/`](plans) | an example plan file (`vernier-plan/1`) |

Run the notebooks from a built clone (`make && pip install -e .`, see [Installation](../docs/installation.md)), e.g. with
`jupyter lab examples/quickstart.ipynb`.
