# Published-pipeline benchmark configurations

Readable view of `published_pipelines.json` (one-year directed benchmark: 20-1500 Hz, tau = 330 yr, 1 yr of H1+L1 at duty 0.75, Gaussian noise with O3 gaps). Numbers below are recomputed by `published_markers.py` and `op_ratio.py`; references are the citation keys of the paper (full references in the JSON).

## Results against the paper (benchmark table, top block)

| Pipeline | D90 recomputed (paper) | Pipeline core-h, reference core (paper) | Vernier CPU core-h | Speed-up recomputed (paper) | Op ratio recomputed (paper) |
|---|---|---|---|---|---|
| PyStoch (radiometer) | 5.43 (5.4) | 12.06 (12.1) | 0.000276 | 4.365e+04 (4.4e+04) | 1232 (1200) |
| Viterbi (public code) | 9.09 (9.1) | 15.37 (15.4) | 0.0007 | 2.195e+04 (2.2e+04) | 4627 (4600) |
| FrequencyHough (public CPU code) | 45.06 (45.1) | 1.471e+04 (1.47e+04) | 3.83 | 3846 (3.8e+03) | 56.38 (56) |
| Weave (LVK O4a), Cas A setup | 94.94 (94.9) | 1e+07 (1e+07) | 1.43e+04 | 699.8 (7e+02) | 6.159 (6.2) |
| Einstein@Home (GCT + 4), Cas A setups | 107.19 (107.2) | 6.527e+07 (6.53e+07) | 6.25e+04 | 1044 (1e+03) | 4.432 (4.4) |

Fig. 1 variants (small markers): Weave, Vela Jr / G347.3 setup (variant): D90 101.48, 2.223e+07 core-h, speed-up 706.6; Einstein@Home GCT, 15-d setup over the whole box (variant): D90 120.66, 6.505e+08 core-h, speed-up 2315.

## Configurations and one-year-box scaling

### PyStoch (radiometer)

- References: AinEtAl2018 LVK2026SNR
- Published configuration: 192-s CSDs (96-s step), coarse-grained to 1/32 Hz; folded onto 898 sidereal bins of one sidereal day; adjacent 1/32-Hz bins combined up to Nmax(f) to collect the spin-down drift
- One-year box: 1.916e+05 segments, coincident fraction 0.583, 47360 bins of 1/32 Hz, Nmax(1500 Hz) 78
- Cost: public pygwb 1.5.1 front end and PyStoch 1.0.2 kernel timed on the former core; former-core 15.27 core-h, reference core 12.06 core-h
- Depth: D90 = 5.435; stored output of the radiometer model calibrated on PyStoch Monte Carlo injections (agreeing within 4 %), sky-averaged; spin-down dispersion across 1/32-Hz bins caps the depth

### Viterbi (public code)

- References: LVK2026SNR
- Published configuration: Tcoh = 1/sqrt(2 |fd|) per band; +-1 frequency bin per step
- One-year box: Tcoh(f) = sqrt(tau/2f), 0.5-4 h; 9.335e+10 cells
- Cost: public codes timed on the former core on one Vela Jr injection box; former-core 19.46 core-h, reference core 15.37 core-h
- Depth: D90 = 9.085; reference-implementation D90 x measured ratio of public / reference D90 at 1 % false alarm on the same injection box

### FrequencyHough (public CPU code)

- References: LVK2026SNR AstoneEtAl2014
- Published configuration: FFT 17.8-3.3 h (8 h at 100 Hz), over-resolution 10 (f) / 2 (fd), fdd 0 (age >= 3.8 kyr); per-detector candidates + coincidences, critical ratio 4.74-4.87
- One-year box: Tfft 0.73-6.34 h, fdd layers added; 5.77e+13 templates per detector
- Cost: public Rome FrequencyHough code (gpu-frequencyhough 2.0, NumPy CPU path) timed on the former core on Vela Jr injection boxes; former-core 1.862e+04 core-h, reference core 1.471e+04 core-h
- Depth: D90 = 45.062; reference-implementation D90 x measured ratio public / reference D90 at 1 % false alarm per box (100 noise boxes, 400 injection windows)

### Weave (LVK O4a), Cas A setup

- References: LVK2026SNR
- Published configuration: Tcoh 5.0 d x 47, mismatch coherent 0.1 / semicoherent 0.2, 20-475 Hz, tau 300 yr; 1 noise candidate per 1-Hz band; coherence-time doubling stages to 40 d
- One-year box: 5.00 d x 73: 3.16e+18 semicoherent templates, 2.19e+14 coherent results
- Cost: per-kernel conversion of cloud-core timings of the public code; former-core 1.266e+07 core-h, reference core 1e+07 core-h
- Depth: D90 = 94.937; stored output of the published-configuration sensitivity model (stage-0 threshold at 1 noise candidate per Hz, lossless follow-up, final coherent stage at 1 % total false alarm)
- Depth validation: the model gives 0.94 (Cas A), 0.93 (Vela Jr), 0.94 (G347.3) of the published O4a D95

### Einstein@Home (GCT + 4), Cas A setups

- References: MingEtAl2025
- Published configuration: 360 h x 12 (20-500 Hz, mean mismatch 0.173, refinement 21/21, 1.9e+17 templates); 240 h x 18 (500-1500 Hz, mean mismatch 0.329, refinement 13/21, 2.7e+17 templates); top 5 candidates per pixel, 1000 pixels per 0.5 Hz; 4 stages (coherent spans increasing to the full data)
- One-year box: 15.21 d x 24 (20-500 Hz): 1.19e+18 templates, 8.02e+15 coherent results, 4.8e+06 candidates; 10.14 d x 36 (500-1500 Hz): 1.69e+18 templates, 2.76e+16 coherent results, 1e+07 candidates
- Cost: per-kernel conversion of cloud-core timings of the public code; former-core 8.262e+07 core-h, reference core 6.527e+07 core-h
- Depth: D90 = 107.193; stored output of the published-configuration sensitivity model (semicoherent chi^2 stage-0 threshold at the published selection fraction, final coherent stage at 1 % total false alarm, mismatch distribution of the published grid)
- Depth validation: the same model gives 0.93 (Cas A 20-500 Hz) and 0.93 (500-1500 Hz) of the published O3a depths; 0.88-1.01 over the three targets

### Weave, Vela Jr / G347.3 setup (variant)

- References: LVK2026SNR
- Published configuration: Tcoh 7.5 d x 32, mismatch coherent 0.1 / semicoherent 0.2, 20-475 Hz, tau 690 yr; 1 noise candidate per 1-Hz band; coherence-time doubling stages to 240 d
- One-year box: 7.45 d x 49: 1.04e+19 semicoherent templates, 1.61e+15 coherent results
- Cost: per-kernel conversion of cloud-core timings of the public code; former-core 2.814e+07 core-h, reference core 2.223e+07 core-h
- Depth: D90 = 101.484; stored output of the published-configuration sensitivity model (stage-0 threshold at 1 noise candidate per Hz, lossless follow-up, final coherent stage at 1 % total false alarm)
- Depth validation: the model gives 0.94 (Cas A), 0.93 (Vela Jr), 0.94 (G347.3) of the published O4a D95

### Einstein@Home GCT, 15-d setup over the whole box (variant)

- References: MingEtAl2025
- Published configuration: 360 h x 12 (20-500 Hz, mean mismatch 0.173, refinement 21/21, 1.9e+17 templates); 240 h x 18 (500-1500 Hz, mean mismatch 0.329, refinement 13/21, 2.7e+17 templates); top 5 candidates per pixel, 1000 pixels per 0.5 Hz; 4 stages (coherent spans increasing to the full data)
- One-year box: 15.21 d x 24 (20-1500 Hz): 3.22e+19 templates, 2.17e+17 coherent results, 1.48e+07 candidates
- Cost: per-kernel conversion of cloud-core timings of the public code; former-core 8.234e+08 core-h, reference core 6.505e+08 core-h
- Depth: D90 = 120.656; stored output of the published-configuration sensitivity model (semicoherent chi^2 stage-0 threshold at the published selection fraction, final coherent stage at 1 % total false alarm, mismatch distribution of the published grid)
- Depth validation: the same model gives 0.93 (Cas A 20-500 Hz) and 0.93 (500-1500 Hz) of the published O3a depths; 0.88-1.01 over the three targets

### Viterbi single-harmonic tracker, our reference C implementation

- References: LVK2026SNR
- Published configuration: Tcoh = 1/sqrt(2 |fd|) per band; +-1 frequency bin per step
- One-year box: Tcoh(f) = sqrt(tau/2f), 0.5-4 h; 9.335e+10 cells
- Cost: reference C implementation timed on the former core; former-core 1.037 core-h, reference core 0.8194 core-h
- Depth: D90 = 8.919; Monte Carlo of the tracker on the box (64 trials per grid point and band); D90 recomputed from the stored detection probabilities by log-linear interpolation of the band-weighted average
- Depth validation: model / published 0.93 for Vela Jr at 200 Hz

### band-sampled FrequencyHough, our reference implementation

- References: LVK2026SNR AstoneEtAl2014
- Published configuration: FFT 17.8-3.3 h (8 h at 100 Hz), over-resolution 10 (f) / 2 (fd), fdd 0 (age >= 3.8 kyr); per-detector candidates + coincidences, critical ratio 4.74-4.87
- One-year box: Tfft 0.73-6.34 h, fdd layers added; 5.77e+13 templates per detector
- Cost: reference C implementation timed on the former core on one Vela Jr injection box; former-core 2224 core-h, reference core 1757 core-h
- Depth: D90 = 43.557; number-count model of the box (stored output) x 1.17 (depth of the reference implementation measured with injections against the model)

## Unit prices and conversions

- Cloud core to former core, per kernel class: DRAM-streaming sums x0.6445, FFTW coherent F-statistic x0.7716, scalar fp64 x0.7098 (same codes timed on both machines).
- Former core to reference core: MACH = 0.79 (geometric mean over 87 kernel shapes of the Vernier kernel price ratio reference core / former core (identical kernel sources, single thread), 0.786 rounded to 0.79; per-kernel ratios range 0.38-1.62 and whole-design ratios 0.69-1.05, so the factor carries about +-25 %).
- Barycentring pass: 12.58 ns per complex sample on the former core.
- Cores: reference core: AMD EPYC 4565P, one core at 4.3 GHz (boost off): the core of Fig. 1 and of the benchmark table; former core: Intel desktop-class P-core at 4.0 GHz, single thread: the core on which the public codes were timed and to which the cloud timings were converted; cloud core: AMD EPYC 7B12 (cloud virtual machine), single thread: where the public LALSuite Weave and Einstein@Home GCT codes were timed.

