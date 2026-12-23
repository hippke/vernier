# `GwExponent/Algebra`: classes of algorithms for which the depth exponent 12 is proved

This directory extends the `GwExponent` library (paper Appendix C, "The depth exponent and the template-amplitude
conjecture"). It contains 1352 Lean files (about 170 000 lines). Every theorem depends only on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`); there is no `sorry`, no `native_decide` and no custom axiom.
All declarations live in the namespace `GwExponent.Algebra`.

```bash
cd lean
lake build GwExponent.Algebra.All     # not part of the default targets (about 22 000 jobs including Mathlib)
lake env lean AxiomsAlgebra.lean      # axiom audit of the main results
```

Two problems are treated.

1. **The sampled cubic-chirp family on Gaussian data** (the model of `GwExponent.exponent_twelve`): signal
   `gwSignal U t B D κ λ` on uniform sample times, source parameter `λ` with bounded density in a box.
2. **The Boolean chirp problem**: `2n` sign bits (`n = m³` sample times), `n²` labels, bit means
   `(h/√n)(cos φ, sin φ)` with a cubic phase `φ` and `h = (log n)^a`. A quadratic lower bound `n^{2-o(1)}` in this
   problem corresponds to the depth exponent `12 - o(1)`.

## Main results

| Statement | Theorem | Files |
|---|---|---|
| The exponent is exact: an explicit search needs at most `C D¹² (log D)⁶` evaluations and every search of the class needs `c D^{12-ε}`; no footprint or transfer hypothesis | `za_exponent_exact` | `Za*`, `Yu*`, `Yt*` |
| Transfer of the sixth-moment footprint from the continuous to the sampled pair response | `yt_transfer_uniform`, `yt_exponent_twelve_gw_uniform` | `Yt*` |
| Numerically robust programs: the `k`-linear footprints for `k ≤ 5` are proved (five-order extension estimate for the cubic phase) | `za_twelve_robust_uniform`, `yg_exponent_twelve_robust_gw` | `Ye*`, `Ya*`, `Yb*`, `Yc*`, `Yd*`, `Yh*`, `Yf*`, `Yg*` |
| Tests that are arbitrary functions of segment powers (Hough number counts included), true false-alarm probabilities | `za_twelve_segment_powers`, `xp_main_til`, `xp_main_hough_search` | `Xp*` |
| Threshold tests of arbitrary real symmetric quadratic forms, false-alarm budget through Chernoff bounds | `za_twelve_symmetric`, `xq_main_test`, `xq_main_footprint` | `Xq*` |
| The same tests in terms of the true false-alarm probability (margin lemma, Anderson's inequality for these sets, reverse Chernoff bound) | `xr_main_true_rate`, `xr_main_footprint`, `xr_main_nsd` | `Xr*` |
| Sign-bit reduction between Gaussian data and one sign bit per sample (statistical maps with explicit total-variation errors; operation counts are not formalised) | `yo_main_chirp_equiv`, `yo_main_sign_to_gauss`, `yo_main_gauss_to_sign` | `Yo*` |
| One-tape machines with polylogarithmic state need `n^{2-o(1)}` steps; fixed three-dimensional layouts need wire length `n^{4/3-o(1)}` | `yl_onetape_asymp`, `yl_layout_asymp3` | `Yl*` |
| Adaptive machines that read every bit once need `Ω(n/h¹⁰)` bits of state | `fresh_chirp_read_once_exists` | `Fresh*` |
| Frame bound of the chirp dictionary at every word length `j ≥ 8` | `chirp_frame_uncond` | `Unconditional`, `Box8*`, `ChirpFrame` |
| Explicit-feature schemes (features that are monomials or functions of few samples) need `n²/polylog` features or statistics | `cor6_chirp_mono_uncond`, `cor6_chirp_local_uncond` | `Val*` |
| Statistical-query algorithms need `n²/polylog` queries; matched-filter queries suffice | `sq_unary_chirp_n`, `sq_kwise_chirp`, `sq_degree_chirp`, `sq_upper_chirp` | `SQ*` |
| Read-once oblivious algebraic branching programs and ordered lifts | `roabp_chirp_asymp_uncond`, `ordered_lift_chirp_asymp_uncond` | `ROABP*`, `OrderedLift*` |
| Every detector has split rank above `n^{2-ε}/K`; structured circuits need `n^{2-ε}/K` gates and `6n³` suffice | `srRank_lower_asymp`, `str_lower_asymp`, `ccs_two_sided` | `Sr*`, `Str*`, `CCS*` |
| Rank does not bound general circuits: the determinant has split rank `2^{(0.918-o(1))J}` and a circuit with `3(J+1)⁴` gates | `xd_det_barrier` | `Xd*`, `Dbar*`, `Cjd*` |
| The open general-circuit statement implies a circuit lower bound for one explicitly defined multilinear polynomial of degree at most `log n` | `xe_side_by_side`, `xe_explicit_detector` | `Xe*` |
| Arithmetic with one threshold simulates Boolean circuits | `adt_boolean_barrier` | `Adt*` |

Further parts (circuits with reuse under norm hypotheses, sums of products with shared factors, determinants and
matrix products on shared data, window and noise-stability bounds, pipelines, machines with re-reads, two-pass
sketches) are listed with their headline theorems in the header of each `<Part>Main.lean`.

## Reading the files

Each part has a prefix (for example `Xq`), a definitions file `<Prefix>Defs.lean` and a file `<Prefix>Main.lean`
with its main theorems. The header comment of a file states the mathematics and the proof plan that was fixed
before the proof was written. These comments cite the research notes from which the statements were taken by
name (for example LOWER, VALIANT, CROSSCORR, EXTENSION); the notes are not part of this repository, and the Lean
statements do not depend on them.

Scope: the results are asymptotic (the constants are explicit but large), and the theorems about restricted
classes of algorithms in the Boolean chirp problem are statements about that model.
