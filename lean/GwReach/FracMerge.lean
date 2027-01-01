-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Average

/-!
# Fractional (power-domain) merges in the incoherent tree: capture ceiling and null law

A fractional merge (2-tap linear shift, or any short kernel) in `INCOH_TREE` makes every output template read, in
segment `s`, a weighted sum `∑_k w_{s,k} P_{s,k}` of half-bin powers instead of the single power `P_{s,k(s)}` of the
integer (Brady) path. For a NONNEGATIVE kernel (`w ≥ 0`, `∑_k w_{s,k} = 1`; every composition of 2-tap linear
shifts is one) two facts settle what such a tree can be certified to:

* `capture_le_bound` (**capture ceiling**): the signal power read in segment `s` is at most the largest power
  response over the grid points, i.e. at most what per-segment nearest-grid rounding reads. Hence no nonnegative
  merge scheme can beat the certifier run with the Brady path error set to zero (the "ceil" column of the fractional-merge study).
* `lmgf_le_integer` (**null law, Chernoff form**): per segment the noise power is a Gaussian quadratic form whose
  eigenvalues `μ_j` lie in `[0, 1]` and sum to the readout rank `r` (a convex combination of rank-`r` orthogonal
  projections; `quadform_le_norm_sq` is the Rayleigh-quotient form of the upper bound). Then its log-MGF is at most
  the integer path's: `∑_j -log (1 - θ μ_j) ≤ -r log (1 - θ)` for `0 ≤ θ < 1`. Every exact-MGF Chernoff threshold of
  the integer tree (Lemma S8) is therefore valid for the fractional tree.
* `convex_selection_le` / `integral_convex_selection_le` (**null law, convex-order form**): the fractional statistic
  is the average, over random path selections `κ` (independent across segments, `P(κ_s = k) = w_{s,k}`), of
  integer-path statistics `Z κ`; each `Z κ` is `χ²_n` under the null. Jensen gives `E φ(X) ≤ max_κ E φ(Z κ)` for every
  convex `φ`; with the hinge `φ = (· - s)_+` and Markov (`tail_le_hinge`) this is the stop-loss threshold of the
  fractional-merge study (excess over the exact χ² quantile 0.13-0.23 sd). The exact χ² quantile itself does NOT transfer:
  the Schur-type tail comparisons in the literature (Roosta-Khorasani & Székely 2015) need thresholds above
  1.5x the mean, and stage-0 thresholds are 1.1-1.3x the mean.

Signed short kernels (cubic etc.) satisfy none of these (eigenvalues can leave `[0, 1]`); the fractional-merge study treats them numerically.
-/

namespace GwReach.FracMerge

open Finset Real MeasureTheory

/-- **Capture ceiling.** A nonnegative merge kernel `w` (`∑ w = 1`) reads a segment's signal power as
`∑ w k * c k`, `c k` = power response at grid point `k`. If every `c k ≤ B` (e.g. `B` = the best grid point), the read
power is `≤ B`. -/
theorem capture_le_bound {ι : Type*} (t : Finset ι) (w c : ι → ℝ) (h0 : ∀ k ∈ t, 0 ≤ w k)
    (h1 : ∑ k ∈ t, w k = 1) {B : ℝ} (hB : ∀ k ∈ t, c k ≤ B) : ∑ k ∈ t, w k * c k ≤ B := by
  calc ∑ k ∈ t, w k * c k ≤ ∑ k ∈ t, w k * B :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hB k hk) (h0 k hk)
    _ = B := by rw [← Finset.sum_mul, h1, one_mul]

/-- Chord bound of the per-eigenvalue log-MGF (Bernoulli's inequality for real exponents):
for `0 ≤ θ < 1` and `0 ≤ μ ≤ 1`, `μ log (1 - θ) ≤ log (1 - θ μ)`. -/
theorem log_chord {θ μ : ℝ} (_hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    μ * Real.log (1 - θ) ≤ Real.log (1 - θ * μ) := by
  have hpos : 0 < 1 - θ := by linarith
  have hb := rpow_one_add_le_one_add_mul_self (s := -θ) (by linarith) hμ0 hμ1
  have e1 : (1 : ℝ) + -θ = 1 - θ := by ring
  have e2 : (1 : ℝ) + μ * -θ = 1 - θ * μ := by ring
  rw [e1, e2] at hb
  calc μ * Real.log (1 - θ) = Real.log ((1 - θ) ^ μ) := (Real.log_rpow hpos μ).symm
    _ ≤ Real.log (1 - θ * μ) := Real.log_le_log (Real.rpow_pos_of_pos hpos μ) hb

/-- **Null law, Chernoff form.** Eigenvalues `μ j ∈ [0, 1]` with `∑ μ = r` (one segment's noise quadratic form under a
nonnegative merge kernel, readout rank `r`): the log-MGF `∑ -log (1 - θ μ_j)` (complex Gaussian, unit-mean powers) is at
most the integer path's `-r log (1 - θ)`, for every `0 ≤ θ < 1`. Summed over independent segments: the whole
fractional statistic's log-MGF is at most that of `Gamma(r M, 1)`, the integer tree's null law. -/
theorem lmgf_le_integer {ι : Type*} (t : Finset ι) (μ : ι → ℝ) {θ r : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (h0 : ∀ j ∈ t, 0 ≤ μ j) (h1 : ∀ j ∈ t, μ j ≤ 1) (hr : ∑ j ∈ t, μ j = r) :
    ∑ j ∈ t, -Real.log (1 - θ * μ j) ≤ -(r * Real.log (1 - θ)) := by
  rw [← hr, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun j hj => neg_le_neg (log_chord hθ0 hθ1 (h0 j hj) (h1 j hj))

/-- Rayleigh-quotient form of `Q ≤ I` for `Q = ∑ w_k P_k`, `P_k` norm-nonincreasing (orthogonal projections onto the
readout subspaces): `∑ w_k ‖P_k x‖² ≤ ‖x‖²`. Together with `Q ≥ 0` and `tr Q = r` this places the eigenvalues in
`[0, 1]` with sum `r`, the hypotheses of `lmgf_le_integer`. -/
theorem quadform_le_norm_sq {E : Type*} [SeminormedAddCommGroup E] {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (P : ι → E → E) (x : E) (h0 : ∀ k ∈ t, 0 ≤ w k) (h1 : ∑ k ∈ t, w k = 1)
    (hP : ∀ k ∈ t, ‖P k x‖ ≤ ‖x‖) : ∑ k ∈ t, w k * ‖P k x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  capture_le_bound t w (fun k => ‖P k x‖ ^ 2) h0 h1 fun k hk =>
    pow_le_pow_left₀ (norm_nonneg _) (hP k hk) 2

/-- **Selection mixture, pointwise Jensen.** If the fractional statistic is `X = ∑_κ p κ * Z κ` with `p` a probability
vector over path selections, then `φ X ≤ ∑_κ p κ φ (Z κ)` for every convex `φ`. -/
theorem convex_selection_le {K : Type*} (s : Finset K) (p Z : K → ℝ) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (hp0 : ∀ κ ∈ s, 0 ≤ p κ) (hp1 : ∑ κ ∈ s, p κ = 1) :
    φ (∑ κ ∈ s, p κ * Z κ) ≤ ∑ κ ∈ s, p κ * φ (Z κ) := by
  simpa [smul_eq_mul] using hφ.map_sum_le hp0 hp1 (fun κ _ => Set.mem_univ (Z κ))

/-- **Null law, convex-order form.** Random variables `Z κ` on a probability space (integer-path statistics, each
`χ²_n` under the null), `X = ∑_κ p κ Z κ` with fixed selection probabilities `p`. If `E φ(Z κ) ≤ B` for every `κ`
(convex `φ`, integrable), then `E φ(X) ≤ B`. -/
theorem integral_convex_selection_le {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (s : Finset K) (p : K → ℝ) (Z : K → Ω → ℝ) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hp0 : ∀ κ ∈ s, 0 ≤ p κ) (hp1 : ∑ κ ∈ s, p κ = 1)
    (hX : Integrable (fun ω => φ (∑ κ ∈ s, p κ * Z κ ω)) P)
    (hZ : ∀ κ ∈ s, Integrable (fun ω => φ (Z κ ω)) P) {B : ℝ} (hB : ∀ κ ∈ s, ∫ ω, φ (Z κ ω) ∂P ≤ B) :
    ∫ ω, φ (∑ κ ∈ s, p κ * Z κ ω) ∂P ≤ B := by
  have hint : Integrable (fun ω => ∑ κ ∈ s, p κ * φ (Z κ ω)) P :=
    integrable_finsetSum _ fun κ hκ => (hZ κ hκ).const_mul (p κ)
  calc ∫ ω, φ (∑ κ ∈ s, p κ * Z κ ω) ∂P ≤ ∫ ω, ∑ κ ∈ s, p κ * φ (Z κ ω) ∂P :=
        integral_mono hX hint fun ω => convex_selection_le s p (fun κ => Z κ ω) hφ hp0 hp1
    _ = ∑ κ ∈ s, p κ * ∫ ω, φ (Z κ ω) ∂P := by
        rw [integral_finsetSum _ fun κ hκ => (hZ κ hκ).const_mul (p κ)]
        exact Finset.sum_congr rfl fun κ _ => integral_const_mul _ _
    _ ≤ ∑ κ ∈ s, p κ * B := Finset.sum_le_sum fun κ hκ => mul_le_mul_of_nonneg_left (hB κ hκ) (hp0 κ hκ)
    _ = B := by rw [← Finset.sum_mul, hp1, one_mul]

/-- **Hinge (stop-loss) tail bound** (Markov): for `c < t`, `P(X ≥ t) (t - c) ≤ E (X - c)_+`. With
`integral_convex_selection_le` at `φ = (· - c)_+` this bounds the fractional statistic's tail by the integer law's
stop-loss transform: `P(X ≥ t) ≤ E(χ²_n - c)_+ / (t - c)`. -/
theorem tail_le_hinge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    {c t : ℝ} (hct : c < t) (hX : Integrable (fun ω => max (X ω - c) 0) P) :
    (t - c) * (P {ω | t ≤ X ω}).toReal ≤ ∫ ω, max (X ω - c) 0 ∂P := by
  have hpos : 0 < t - c := sub_pos.mpr hct
  have hsub : {ω | t ≤ X ω} ⊆ {ω | t - c ≤ max (X ω - c) 0} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact le_max_of_le_left (by linarith)
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := P) (Filter.Eventually.of_forall fun ω => le_max_right _ _) hX
    (t - c)
  calc (t - c) * (P {ω | t ≤ X ω}).toReal ≤ (t - c) * (P {ω | t - c ≤ max (X ω - c) 0}).toReal := by
        gcongr
        exact measure_ne_top _ _
    _ ≤ ∫ ω, max (X ω - c) 0 ∂P := hm

end GwReach.FracMerge
