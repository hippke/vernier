# Reproducing the paper

This folder holds what is needed to reproduce the figures, tables and quoted numbers of the paper
Hippke (in preparation), *Vernier: A Unified, Certified Search Engine Across the Continuous Gravitational-Wave Frontier*:
the figure and table scripts, the derived data they read, the Vernier plans of the benchmark, the published-pipeline
benchmark configurations, and the stored LIGO O4a upper-limit injection rows with the scripts that refit them.
The Vernier engine itself is the rest of this repository; the Lean 4 formalisations cited in the paper are in
[`../lean/`](../lean/) (see [`../docs/lean.md`](../docs/lean.md)).

The folder is not part of the PyPI package (`pip install vernier-gw` does not install it). Clone the repository to use it.

## What reproduces what

| Paper item | Script (in `scripts/` unless noted) | Inputs |
|---|---|---|
| Fig. 1 (`fig:speed`, sensitivity depth vs. wall-clock time; `vernier_sensitivity_speed.pdf`), its caption speed-ups and the top block of Table 3 (`tab:bench`) (published hours, Vernier CPU / A100 times, speed-ups) | `fig_vernier_sensitivity_speed.py` (+ `cond_bounds.py`, `smooth_fit.py`); writes `vernier_sensitivity_speed_speedups.json` | `data/benchmark/`, `data/bounds/`, `plans/index.json` |
| Fig. 1 published-pipeline markers, Table 3 "Op ratio" column and the operation-count factors of Sect. 5.2 | `benchmark/` (see [`benchmark/README.md`](benchmark/README.md)) | `benchmark/published_pipelines.json` |
| The 29 Vernier designs of the Fig. 1 CPU curve (+ the deepest A100 point) | Vernier plans `plans/bench_NN.plan.json`, `plans/a100_extra_01.plan.json` | index with measured $D_{90}$ (95 % CI), certified depth, core-seconds on the reference core, A100 and RTX 5060 card-seconds: `plans/index.json` |
| Table 2 (`tab:measured` measured depth and time of twelve designs on one CPU core and one A100) and the numbers quoted with it in Sect. 5.2 (measured / certified depth 1.03-1.93, A100 4-62x plan for plan, RTX 5060 at equal depth) | `table_measured.py` | `plans/index.json` |
| Fig. 2 (`fig:structure`, structure of certified designs) | `fig_structure.py` (+ `fig_stages.py`) | `data/atlas/frontier_rows.jsonl` |
| Fig. 3 (`fig:loop`, the search as a loop of stages) | `fig_loop.py` | none (toy simulation) |
| Fig. 4 (`fig:stages`, stage ladders) | `fig_ladders.py` (+ `fig_stages.py`) | `data/ladders/wallclock_ladder_rows.jsonl` |
| Fig. 5 (`fig:velajr`), Vela Jr upper limits; Table 3 Vela Jr medians | `fig_velajr.py` (+ `ul_refit.py`) | `ul/velajr/`, `data/o4a/asd_1hz.json` |
| Fig. 6 (`fig:g347`), G347.3-0.5 upper limits and median | `fig_g347.py` | `ul/g347/` |
| Fig. 7 (`fig:casa`), Cas A upper limits and median | `fig_casa.py` | `ul/casa/` |
| Table 3 bottom block: A100 card-hours of the seven O4a searches (Vela Jr 14.9 / 11.0 / 62.4 / 30.7 min and 25.7 h, G347.3 16.2 h, Cas A 15.2 h; Sects. 6.1-6.3: G347.3 60.4 L4 card-hours, Cas A 12.1 A100 + 11.8 L4 card-hours, "under 28 A100 card-hours" for Vela Jr) | `o4a_card_hours.py` | `data/o4a_timing/`, `ul/g347/search_bands.jsonl`, `ul/casa/search_bands.jsonl` |
| Pooled upper-limit refit (Sect. 6) | `ul/refit/refit.py` (G347.3, Cas A), `ul/refit/refit_vj.py` (five Vela Jr configurations), `ul/refit/g347_calcorr.py` (G347.3 calibration check), `ul/refit/casa_summary.py` (Cas A figure data) | stored injection rows in `ul/*/`, `data/o4a/` (line masks, segments, timing tables, Vela Jr band plans) |
| Upper-limit tables as CSV | `make_ul_tables.py` | `ul/` |
| Fig. B.1 (`fig:census`) and the census table of Appendix B (compute census of published searches) | `fig_compute_census.py` (+ `census/build.py`, entries with references) | inline in `census/build.py` |
| Figs. D.1 and D.2 (`fig:dhv_paths`, `fig:dhv_eff`, dual-harmonic tracking) | `fig_dhv_paths.py`, `fig_dhv_efficiency.py` | `data/tracking/dual_harmonic_summary.json` |
| Theorems and Table 1 (`tab:ceiling`) | Lean 4 (`../lean/`, `lake build`, `Axioms.lean`) | - |

Figure and table numbers follow the manuscript (LaTeX labels in brackets); the file names (`vernier_sensitivity_speed.pdf`, `structure.pdf`,
`loop.pdf`, `ladders.pdf`, `velajr_o4a.pdf`, `g347_o4a.pdf`, `casa_o4a.pdf`, `compute_census.pdf`, `dhv_paths.pdf`,
`dhv_efficiency.pdf`) are those of the paper source.

## Running

Requirements: Python 3.10 or later with numpy, scipy and matplotlib, and a TeX installation with the `txfonts` package
(the figures use LaTeX text rendering). The figure and refit scripts do not need the Vernier library; running the plans
in `plans/` does.

    scripts/make_all.sh /tmp/paper_figures      # all ten paper figures, the census table, the upper-limit CSV tables (~1 min)
    python3 scripts/o4a_card_hours.py           # card-hours of the O4a searches (seconds)
    python3 scripts/table_measured.py           # table tab:measured and the CPU/GPU factors (seconds)
    python3 benchmark/published_markers.py      # published-pipeline markers and speed-ups (seconds)
    python3 benchmark/op_ratio.py               # operation-count ratios (seconds)

Environment variables: `VERNIER_PAPER_DATA` (default `data/`), `VERNIER_PAPER_UL` (default `ul/` next to the data root)
and `VERNIER_PAPER_OUT` (default `figures/`) relocate inputs and outputs; `PYTHON` selects the interpreter of
`make_all.sh`.

The refits run from the stored injection counts, no strain data are needed:

    python3 ul/refit/refit.py casa --out /tmp/refit_casa.json         # ~20 min on one core (200 bootstrap draws per band)
    python3 ul/refit/refit.py g347 --out /tmp/refit_g347.json         # ~20 min
    python3 ul/refit/refit_vj.py weave --out /tmp/refit_weave.json    # one Vela Jr configuration (weave, bsd_fh,
                                                                      #  pystoch_fine, shv_viterbi, pystoch_coarse)
    python3 ul/refit/g347_calcorr.py /tmp ; python3 ul/refit/casa_summary.py /tmp

`--nboot 2` gives the point estimates ($\mathcal{D}^{95\%}$ per band) in a few minutes; the bootstrap only sets the
confidence intervals, which the paper does not use. A rerun reproduces every per-band $\mathcal{D}^{95\%}$; bootstrap
intervals differ at the per-cent level from the stored files (different random draws).

The plans run with Vernier (`vernier run plan.json`, or `vernier.run` in Python) on Gaussian noise with the O3 observing
gaps (the data block of each plan); `vernier hash` prints a plan's canonical hash. The measured depths need injection
campaigns of 300 sources per design and the timings the reference hardware (one AMD EPYC 4565P core, one NVIDIA A100
40 GB, one RTX 5060); both are stored in `plans/index.json` and `data/benchmark/`.

## Notes on the data

- Fields such as `source`, `label`, `note`, `method`, `recipe`, `build` and `*_src` inside the JSON files record how a
  number was produced in the original working tree. Paths, machine and session names and internal work-package names in
  these text fields were replaced by neutral words or short tags (`x1a2b3`); numbers, identifiers that other files refer to
  (atlas row ids, design ids) and everything the scripts read are unchanged.
- The plans in `plans/` are the plans that were measured, with the same neutral replacement in descriptive text fields
  of `meta` (`label`, `window_select.rule` and two provenance notes under `exec_res`) of 22 of the 30 plans; stages, spectra,
  thresholds, box, data and cost blocks are byte-for-byte those of the measured plans. `plans/index.json` gives
  `plan_sha256` (the file as shipped) and `plan_sha256_as_run` (the file that was measured). The `plan_sha` values quoted
  inside `data/benchmark/*.json` refer to the plans as run.
- Paths named `not_included/...` in `fig_vernier_sensitivity_speed.py` belong to optional curves that are disabled in the
  paper figure; their files are not part of this folder and the script skips them.

## Provenance and licences

- Our scripts, plans and derived data: GPL-3.0-or-later, like the rest of the repository ([`../LICENSE`](../LICENSE)).
- `data/o4a/` (amplitude spectral density, line masks, science segments, barycentring timing tables, per-band plans),
  `data/o4a_timing/` and `ul/` are derived from LIGO O4a strain data, segment lists and line lists released by the
  Gravitational Wave Open Science Center (GWOSC, https://gwosc.org) under the Creative Commons Attribution 4.0
  International licence (CC BY 4.0). Attribution: this material uses data obtained from GWOSC, a service of the LIGO
  Scientific Collaboration, the Virgo Collaboration and KAGRA (LIGO Scientific Collaboration, Virgo Collaboration and
  KAGRA Collaboration, *Open Data from LIGO, Virgo, and KAGRA through the First Part of the Fourth Observing Run*, 2025).
  Our derived tables are released under CC BY 4.0 as well.
- Published-pipeline numbers (configurations, published depths, upper limits and computing budgets in `benchmark/`,
  `scripts/census/build.py` and the figure scripts) are taken from the papers cited next to each entry and in the paper's
  bibliography; please cite those papers when you use them.
