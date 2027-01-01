# `GwPaper`: machine-checked statements of the accompanying paper

This library proves in Lean 4 the mathematical statements and numbers of the accompanying paper that can be stated
as theorems: the correlated and independent-cell ceilings, Theorem S2 at the paper's sample budgets, the phase metric
and template counts, max-plus tracking, the Grover exponents, the physical limits, the TAM surrogate floor, the
sign-bit reduction of Appendix C, class membership of real pipelines, and the model lemmas behind Vernier's
certificates. It contains 1434 Lean files. Every theorem depends only on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`); there is no `sorry`, no `axiom`/`opaque`, no `native_decide` and no
`implemented_by`. Numeric facts are proved by `norm_num`, Taylor bounds, or `decide +kernel` on exact rational and
integer checkers with proved soundness lemmas (no floating-point constants and no external interval arithmetic).
All declarations live in namespaces `GwPaper.*`.

```bash
cd lean
lake build GwPaper                # not part of the default targets
lake env lean AxiomsPaper.lean    # axiom audit of the 328 theorems of the 48 headline modules
```

Every assumption is a visible model hypothesis (for example the field model `IsMIQField` or the certificate
predicate `S2CertAt`); no named hypothesis stands in for a proof.

## What the paper's numbers rest on

| Paper item | Lean |
|---|---|
| Correlated ceiling `141.0 ≤ D90 < 143.0` | `GwPaper.Cr.ceiling_upper` (`D90 < 143`), `ck_reach_141` (141 is reachable), `ceiling_reach`, `ceiling_nonvacuous` (`CiMain`, `CkMain`) |
| Independent cells `< 145.8`, Eq. (capped) | `GwPaper.Ik.if_capped_headline` (no hypothesis; `IfMain`) |
| Independent cells 145.3 / Neyman-Pearson about 145.4 | `if_npDepth_bracket` (`145.26 ≤ NP ≤ 145.8`), `ig_maxTest_14540_global` (the maximum test reaches 145.40; `IgMain`) |
| `D50`/`D95` ratios and per-decade slopes | `id_D50`, `id_D95`, `id_ratio_*` (`IdMain`) |
| Theorem S2 numbers 9.9 / 29.4 / 86.7 and the knee (`D ≥ 142.37` at `≤ 2.88·10¹⁰` samples) | `GwPaper.Sg.s2_gw_1e8`, `s2_gw_1e9`, `s2_gw_1e10`, `s2_gw_knee` (from `cert_*`, dual LP certificates checked by the kernel; `SfMain`, `SdMain`) |
| Operations per read 0.75 / 3 / 1.5 | `ops_of_cert`, `ops_whole_of_cert`, `cops_both_of_cert` (complex-word model; `ShMain`, `SjMain`) |
| Phase metric, `N_coh = 4.12·10²²`, sample counts, exponents, `√N` law | `GwPaper.Pm.*` (`pm_Ncoh`, `pm_samples`, `pm_exponents`, `pm_sqrt_law`, ...), necessity half `pn_*` (`PmMain`, `PnMain`) |
| Max-plus frequency tracking (Sect. 5.3) | `GwPaper.Mx.*` (`mx_v1`, `mx_v2`, `mx_trackdepth`, `mx_tstar`, ...; `MxMain`) |
| Grover exponents 7 and 9 | `GwPaper.Qg.qg_D7`, `qg_D9`, `qg_grover`, `qg_bbht_theorem3` (`QgMain`) |
| Physical limits (`D^2.1` local exponents, light-travel floor, parallel work) | `GwPaper.Ph.*` (`ph_checkpoint_exponents`, `ph_serial_light_floor`, ...; `PhMain`) |
| TAM surrogate floor | `GwPaper.Tm.tam_floor`, `tam_D100`, `tam_D135` (`TmMain`) |
| Sign-bit reduction (Appendix C) | `GwPaper.Yw.yw_main_*`, `yx_main_*` (`YwMain`, `YxMain`) |
| Class membership of FDMT, Hough, cross-correlation pipelines; survivor caps | `GwPaper.Lc.lc_main_*` (`LcMain`) |
| Model lemmas of Vernier's certificates (lattices, windows, retained-power laws, stage statistics) | `ta_*`, `tb_*`, `tc_*`, `td_*`, `tf_*`, `tg_*` (`TaMain` to `TgMain`, `TfInstance`) |
| Physical orientation prior | `GwPaper.Op.*` (statements about 2F fields transfer exactly: `op_transfer_radial`; `OpMain`) |
| Theorem S2 under the physical orientation prior: D <= 10.7 / 31.3 / 92.6 at 1e8 / 1e9 / 1e10 samples, > 2.47e10 samples at 142.37 | `GwPaper.Sp.sp_s2_phys_1e8`, `sp_s2_phys_1e9`, `sp_s2_phys_1e10`, `sp_s2_phys_kneeC` (`SpMain`) |
| Verified numeric toolkit | `GwPaper.Nv.*` (`NvMain`) |

## Not proved here

- The independent-cell upper bound 145.43 stays with `GwQ6.q2_D90_lt_dft` (Lean 4 with interval-arithmetic inputs).
- Out of scope: measured timings and depths, fits to data, Monte Carlo values, hardware and literature statements.

## Reading the files

Each part has a two-letter prefix (for example `Sd`), a definitions file `<Prefix>Defs.lean` and a headline file
`<Prefix>Main.lean`; the statements of the headline and definitions files were fixed before the proofs were written.
The header comment of a file states the mathematics and the proof plan. Comments cite the research notes from which
statements were taken by short labels (R3, R5, R8: segment laws; R9: FDMT trees and coherent blocks; N2, N3: stage-family
laws; U4-U11: correlated-field ceiling; the max-plus ladder notes; the physical-limits notes), the design notes of
each part, and the scripts that generated certificate data (for example the S2 certificate generator and verifier); these
are not part of this repository, and the Lean statements do not depend on them.
Generated data files (`Sd*`, `Sp*` data, `Tf*`, `Cj*`, `Cm*`, ...) are untrusted inputs: the kernel checks them.
