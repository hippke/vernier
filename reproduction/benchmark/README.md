# Published-pipeline benchmark: configurations and markers

This folder holds the benchmark configurations of the published continuous-wave search pipelines in the one-year directed
benchmark of the paper (Fig. 1 markers, top block of the benchmark table, operation factors of Sect. 5.2), and the scripts
that turn them into the numbers printed in the paper.

The benchmark box: 20-1500 Hz, spin-down age tau = 330 yr (fd in [-f/tau, 0], fdd in [0, 5 f/tau^2]), one year of H1 + L1
data at duty cycle 0.75, Gaussian noise with the O3 gap pattern, 1 % false alarm, depth D90 at 90 % detection probability.

## Files

| File | Content |
|---|---|
| `published_pipelines.json` | One entry per published search: references (citation keys of the paper, full references at the top), published configuration (coherence times, segments, mismatches, stage-0 selection, follow-up, frequency and spin-down ranges, detectors), one-year-box scaling (segments, template counts, coherent results, cells, peaks, bins), kernel unit prices with provenance, operation counts, depth D90 with its source and the native-box depth checks. Also the reference-implementation entries that the public-code markers are scaled from, the kernel-class conversion ratios between the machines and the machine factor MACH. |
| `published_pipelines.csv`, `published_pipelines.md` | Readable views of the table with the recomputed core-hours, speed-ups and operation ratios. |
| `vernier_certified_ops.json` | Snapshot of the 781 certified designs of the atlas shipped with this release (`python/vernier/data/frontier.jsonl` + `frontier_scafix.jsonl`): atlas id, inclusive operations `C_incl`, certified depth `cert.power.D_P`; the reference of the Op-ratio column. `op_ratio.py` reads the atlas itself when the repository is present and checks the snapshot against it. |
| `reference_values.json` | Values to compare against: the speed-ups written by the Fig. 1 script and the numbers printed in the paper. |
| `published_markers.py` | Recomputes every marker (template counts from the published grids, core-hours from the unit prices, MACH conversion, D90 where a stored detection-probability table exists), compares with the stored markers that the Fig. 1 script reads, and computes the iso-depth speed-ups of the benchmark table and the Fig. 1 caption, plus the Kaggle open markers. |
| `op_ratio.py` | Recomputes the Op-ratio column and the operation factors of the text (pipeline operations at uniform kernel prices against the Vernier design certified to the same depth) and the remaining wall-clock factor. |
| `benchcommon.py` | Shared helpers (phase metric, lattice counts, data location, Vernier CPU envelope). |

## Running

```
cd reproduction/benchmark
python3 published_markers.py          # markers, speed-ups, Kaggle markers; exit status 1 on any mismatch > 1e-6
python3 op_ratio.py                   # Op ratio column and Sect. 5.2 operation factors
```

Python 3 with numpy only; each script runs in about a second. The speed-ups need the measured Vernier CPU points
`benchmark/cpu_measured_d90.json` and the stored figure markers `benchmark/*.json` of the paper data, found through the
environment variable `VERNIER_PAPER_DATA` (default `../data`, i.e. `reproduction/data`). Both scripts accept
`--json OUT.json` to write their results.

## How the markers are built

1. **Scaling to the one-year box.** Each pipeline keeps its published coherence-time rule, grid mismatches and stage-0
   selection fraction. Segment counts are scaled to one year and template banks with the metric volume of the box
   (semicoherent and coherent phase metrics of (f, fd, fdd); for Weave A3* lattices at the published maximum mismatches,
   for Einstein@Home the published template counts scaled by volume and metric determinant). FrequencyHough gets fdd layers,
   which the published search (fdd = 0) does not need.
2. **Unit prices.** Weave and the Einstein@Home GCT hierarchy (with its line-robust statistic BSGLtL) were timed with the
   public LALSuite codes on a cloud AMD EPYC 7B12 core and converted per kernel class (DRAM-streaming sums, FFTW coherent
   F-statistic, scalar fp64) to the former reference core (Intel desktop-class P-core at 4.0 GHz) with ratios measured on both
   machines with the same code. The public Viterbi codes (LALSuite F-statistic + Melbourne CUDA tracker), the public Rome
   FrequencyHough code and the public pygwb / PyStoch codes were timed on the former core on Vela Jr injection boxes and
   scaled to the box by cells, peaks and segments. The Fig. 1 script converts all of them to the reference core
   (AMD EPYC 4565P at 4.3 GHz) with MACH = 0.79, the geometric mean of the Vernier kernel price ratios of the two cores.
3. **Depth.** D90 of Einstein@Home, Weave and PyStoch are stored outputs of the published-configuration sensitivity model
   (stage-0 threshold at the published selection, final coherent stage at 1 % false alarm, mismatch distribution of the
   published grid; PyStoch: radiometer model calibrated on Monte Carlo injections). The model code is not part of this
   folder; `native_box_depth_checks` in the JSON lists how it reproduces published depths on their native boxes. The
   Viterbi D90 is recomputed from the stored tracker detection probabilities. The public-code depths are the reference
   depths times the measured public / reference depth ratio on the same injection boxes.
4. **Speed-up** = pipeline core-hours / Vernier CPU core-hours at the same D90 (log-linear interpolation of the upper
   envelope of the injection-measured Vernier points), as in the Fig. 1 script.
5. **Op ratio** = pipeline operations / operations of the certified Vernier design at the same D90: upper envelope of
   the certified atlas designs (`C_incl` against `cert.power.D_P`), interpolated log-linearly in operations. Operations:
   one floating-point lane operation (FMA 2) or non-floating-point instruction, 1 per sample read, 202 per complex
   sample for one barycentring pass. The atlas uses the same uniform kernel prices (price set `paper-V2`) as the
   pipeline counts.

Three correction factors enter as measured inputs without their measurement code: the Einstein@Home line-robust statistic
(x 4.58 in operations, measured with the public GCT code), the Weave operations per semicoherent term (x 0.323 = 2.192 / 6.8,
Callgrind of the public code) and the FrequencyHough reference implementation (x 1.9 operations per Hough update, x 1.17 in
depth from injections).

These comparisons place each pipeline in a setting it was not necessarily designed for (a one-year directed search in
Gaussian noise) and do not credit line-robust statistics, vetoes, all-sky or binary coverage. Corrections from the
pipeline developers are welcome.

## Licence and attribution

GPL-3.0-or-later, like the repository. The configuration values of published searches come from the cited papers:
LIGO Scientific, Virgo and KAGRA Collaborations, ApJ 1004, 204 (2026), arXiv:2603.25808; Ming et al., ApJ 1004, 65 (2026),
arXiv:2512.15672; Astone et al., Phys. Rev. D 90, 042002 (2014), arXiv:1407.8333; Ain, Suresh & Mitra, Phys. Rev. D 98,
024001 (2018), arXiv:1803.08285; Tenorio et al., Mach. Learn.: Sci. Technol. 6, 040702 (2025), arXiv:2509.06445.
