# Lean 4 formalisations for Vernier and the accompanying paper

This Lake project consolidates all 13 Lean 4 libraries cited in the accompanying paper together with Vernier's
runtime certificate proofs under one toolchain (`leanprover/lean4:v4.37.0-rc1`), one Mathlib revision
(`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`), and one Tau Ceti revision
(`d513b84650dd984e737934ea693f6f6a360479be`). See [docs/lean.md](../docs/lean.md) for the statement-by-statement
table of what is proved versus what remains a hypothesis or model input.

| library | files | contents |
|---|---:|---|
| `PruneTree` | 2 | threshold-pruning tree search, outcome-dependent banks (`RSearch`), lineage detection, Markov cap bound |
| `GwReach` | 6 | `design_guarantee` (size, power, cost), planner/atlas per-shift witnesses (`Planner`), random-shift offset laws (`Shift`, `R8Shifts`), two-stage instance (`r8_S2_1e16_full`) |
| `GwQ1` | 4 | independent-cell maximum-statistic test, Erlang/non-central $\chi^2_4$ Poisson mixture, exact size bound |
| `GwQ2` | 8 | Neyman–Pearson lemma, Abel summation, layer cake, independent-cell upper-bound chain ($D_{90} < 145.43$) |
| `GwQ4` | 5 | `GwQ1.law_norm_sq_add_eq_ncx2` ($\|Z+m\|^2 \sim \chi'^2_4(\lambda)$), densities, Gaussian-cell bridge to `GwQ1` and `GwQ2` |
| `GwQ5` | 16 | kernel-checked (`decide +kernel`) fixed-point arithmetic certificates for `GwQ8` |
| `GwQ6` | 7 | depth monotonicity via Gaussian garbling (`bestPower_antitone`) and tilted inverse-DFT compound-law identity (`q2_D90_lt_dft`) |
| `GwQ7` | 5 | adaptive oracle reduction (Theorem A, `theoremA_iso`) and Gaussian white-noise bound (Theorem A') |
| `GwQ8` | 1 | hypothesis-free Gaussian-cell achievable ceiling (`q1_gauss_kernel` at $D=145.26$, `q1_gauss_headline` at $D=145.263$) |
| `GwQ9` | 11 | kernel-checked adaptive oracle impossibility numbers at $10^8, 10^9, 10^{10}$ samples (`impossible_lt_nine_tenths`) |
| `GWCeiling` | 19 | capped second-moment ceiling, frame steps, 1-D Gaussian Poincaré, Theorem P, monotonicity, shell-dual Theorem S2, lazy RAM operations ($1.5\times$), straight-line programs ($2\times$), Morgenstern / Bürgisser–Lotz linear-circuit bounds |
| `Hitting` | 7 | deterministic, randomised, measure-theoretic and pathwise adaptive hitting lemmas (`hitProbG_le_tail`), and correlated-field phase-retrieval collapse (`PhaseCollapse.MTree.prefix_collapse`) |
| `GwExponent` | 42 | depth exponent 12 (paper Appendix C): sixth-moment footprint `pairResponse_sixth` ($\int\|R_K\|^6 \le 32\pi^2\|K\|^6$), GW gate footprint `gw_footprint`, search theorem `exponent_twelve` (adaptive positive quadratic searches need $c_\epsilon D^{12-\epsilon}$ work), robust jet theorem `exponent_twelve_robust`; streaming lower bound `Streaming.streaming_bound` ($pS = \Omega(n/h^{10})$ for $p$-pass, $S$-bit streaming detectors of the Boolean chirp problem); headline statements in `GwExponent/Theorems.lean` and `GwExponent/Streaming/Main.lean` |
| `GwExponent/Algebra` | 1352 | classes of algorithms for which the exponent 12 is proved, and the remaining hypotheses of `GwExponent` discharged (paper Appendix C): exactness for the sampled chirp family with no footprint hypothesis `za_exponent_exact`, sampled transfer `yt_transfer_uniform`, robust programs with proved $k$-linear footprints `za_twelve_robust_uniform`, tests that are functions of segment powers `za_twelve_segment_powers`, threshold tests of arbitrary symmetric quadratic forms `za_twelve_symmetric`, sign-bit reduction `yo_main_chirp_equiv`, one-tape machines and layouts, statistical-query algorithms, explicit-feature schemes, structured circuits, determinant barrier; overview in [`GwExponent/Algebra/README.md`](GwExponent/Algebra/README.md); built with `lake build GwExponent.Algebra.All` (not a default target), audit `AxiomsAlgebra.lean` |
| `GwPaper` | 1434 | the paper's mathematical statements and numbers: correlated ceiling `141.0 ≤ D90 < 143.0` (`Cr.ceiling_upper`, `Cr.ck_reach_141`), independent-cell ceiling `< 145.8` (`Ik.if_capped_headline`) and maximum test `≥ 145.40` (`Ik.ig_maxTest_14540_global`), Theorem S2 at $10^8, 10^9, 10^{10}$ samples and the knee (`Sg.s2_gw_*`, kernel-checked dual LP certificates) with operations per read, phase metric and template counts (`Pm.*`), max-plus tracking (`Mx.*`), Grover exponents 7 and 9 (`Qg.*`), physical limits (`Ph.*`), TAM surrogate floor (`Tm.*`), sign-bit reduction (`Yw.*`, `Yx.*`), class membership of real pipelines (`Lc.*`), model lemmas of Vernier's certificates (`Ta*`-`Tg*`); overview in [`GwPaper/README.md`](GwPaper/README.md); built with `lake build GwPaper` (not a default target), audit `AxiomsPaper.lean` |
| `Axioms.lean` | 1 | `#print axioms` audit of 143 main results across all 13 libraries (all strictly $\subseteq$ `{propext, Classical.choice, Quot.sound}`) |

No `sorry`, no `native_decide`, no custom axioms.

## Build and axiom audit

```bash
cd lean
lake exe cache get      # prebuilt Mathlib (~1 min; 7.8 GB on disk)
lake build GwReach      # fast build for Vernier certificate checking (~15 s on 5 cores)
lake build              # all 12 libraries (first build also compiles 198 TauCeti modules unless cached)
lake env lean Axioms.lean
lake build GwExponent.Algebra.All   # optional: the 1352 files of GwExponent/Algebra (several minutes on 20 cores)
lake env lean AxiomsAlgebra.lean
lake build GwPaper                  # optional: the 1434 files of GwPaper (paper statements)
lake env lean AxiomsPaper.lean
```

Optional: fetching Tau Ceti's prebuilt cache (`bash .lake/packages/TauCeti/scripts/lake-cache-get.sh .` after
`lake exe cache get`) avoids compiling Tau Ceti from source on the first build (without it, the first full `lake build`
takes ~2–4 min on 15 cores and up to ~55 min on fewer cores or slower hosts).

Never run `lake clean` (it also deletes the Mathlib and Tau Ceti builds); use `rm -rf .lake/build` to rebuild only
the project modules.

## Licences

The Lean 4 files in this directory are licensed under **GPL-3.0-or-later** (see [`../LICENSE`](../LICENSE)). The
external Lean dependencies — Lean 4, Mathlib (`leanprover-community/mathlib4`), and Tau Ceti
(`TauCetiProject/TauCeti`) — are licensed under **Apache-2.0**.
