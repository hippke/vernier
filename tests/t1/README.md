# Tier 1: reference end-to-end benchmarks

One folder per benchmark (`i10`, `i40k`, `i100`):

| file | content |
|---|---|
| `*.plan.json` | like-for-like and certified (`*_cert`) multi-stage plans |
| `expected.json` | reference D90 / D95 with sd, threshold, decision rule (`analysis`), injection ladder, seeds, cost rule |
| `reference_outcomes.npz` | reduced reference Monte Carlo outcomes (noise maxima, per-injection statistics) |
| `injections.json` | exact injection parameters and noise seeds for paired campaigns |

| benchmark | design | reference D90 | shared library on reference outcomes | cost rule |
|---|---|---|---|---|
| i10 | LF128 | 14.4407 +- 0.3901 (mixture fit, empirical region threshold 94.870) | 14.4407 +- 0.3901 | search kernels <= 1.19e8 b per Hz of data band |
| i40k | P6_h9216_M135_M050_k4000_Rx0 | 23.0736 +- 0.4888 (logistic, empirical box threshold 429.568) | 23.0736 +- 0.538 | 6.12e8 b and 38 ms per box, +-15 % |
| i100 | S24-A | 55.256 +- 1.499 (logistic, x_f 75) | 55.253 +- 1.499 | <= 25 CPU-s, <= 3 GB |

## Running external Tier-1 campaigns
1. Install `lalsuite` with DE405 ephemerides (`LAL_DATA_PATH`), set `VERNIER_T1_REF` to the external benchmark directory,
   and build Vernier (`make`).
2. Run a campaign via `vernier.accept.LeadData`, `vernier.accept.VernierEngine`, and `vernier.accept.Campaign`, reusing
   each noise realisation across its injections and amplitudes.
3. Run `python -m vernier.accept test t1 [BENCH ...]` without `--outcomes` to re-analyse the shipped reference outcomes
   (self-check). Set `VERNIER_SLOW=1` to include full bootstraps.
