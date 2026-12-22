-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic

/-!
# Gaussian tails of linear functionals

For `q ∈ ℝ^d` the functional `z ↦ ⟪q, z⟫` is `N(0, ‖q‖²)` under `γ d`
(Mathlib: `stdGaussian_map`, `variance_dual_stdGaussian`, `IsGaussian` maps), and the standard
Chernoff bound gives the tails below.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GwExponent

variable {d : ℕ}

/-- Chernoff tail on the line: under `N(0, v)` one has `P(t ≤ x) ≤ exp (-t² / (2 v))` for `t > 0`.
The optimal exponent is `s = t / v`. For `v = 0` the bound is `exp 0 = 1`, which is trivial. -/
private theorem gaussianReal_tail_le {v : NNReal} {t : ℝ} (ht : 0 < t) :
    gaussianReal 0 v {x | t ≤ x} ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * (v : ℝ)))) := by
  by_cases hv : v = 0
  · subst hv
    simp only [NNReal.coe_zero, mul_zero, div_zero, Real.exp_zero, ENNReal.ofReal_one]
    exact prob_le_one
  · have hvR : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hs : 0 ≤ t / (v : ℝ) := div_nonneg ht.le hvR.le
    have hint : Integrable (fun x : ℝ => Real.exp (t / (v : ℝ) * x)) (gaussianReal 0 v) :=
      integrable_exp_mul_gaussianReal _
    have key := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 v) (t := t / (v : ℝ))
      t hs hint
    have hm : mgf id (gaussianReal 0 v) (t / (v : ℝ)) =
        Real.exp (0 * (t / (v : ℝ)) + (v : ℝ) * (t / (v : ℝ)) ^ 2 / 2) :=
      congrFun mgf_id_gaussianReal _
    have hexp : -(t / (v : ℝ)) * t + (0 * (t / (v : ℝ)) + (v : ℝ) * (t / (v : ℝ)) ^ 2 / 2)
        = -t ^ 2 / (2 * (v : ℝ)) := by
      field_simp
      ring
    rw [hm, ← Real.exp_add, hexp] at key
    calc gaussianReal 0 v {x | t ≤ x}
        = ENNReal.ofReal ((gaussianReal 0 v).real {x | t ≤ x}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal key

/-- One-sided tail (the case `q = 0` is included: then the set is empty for `t > 0`). -/
theorem gauss_linear_tail (q : Sp d) {t : ℝ} (ht : 0 < t) :
    γ d {z | t ≤ inner ℝ q z} ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * ‖q‖ ^ 2))) := by
  have hset : {z : Sp d | t ≤ inner ℝ q z} = (innerSL ℝ q) ⁻¹' {x | t ≤ x} := by
    ext z
    simp
  have hmap : (γ d).map (innerSL ℝ q) = gaussianReal 0 (‖q‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
  have h2 : (((‖q‖ : ℝ) ^ 2).toNNReal : ℝ) = ‖q‖ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hS : MeasurableSet {x : ℝ | t ≤ x} := measurableSet_le measurable_const measurable_id
  rw [hset, ← Measure.map_apply (innerSL ℝ q).continuous.measurable hS, hmap]
  have := gaussianReal_tail_le (v := (‖q‖ ^ 2).toNNReal) ht
  rwa [h2] at this

/-- Two-sided tail. -/
theorem gauss_linear_tail_abs (q : Sp d) {t : ℝ} (ht : 0 < t) :
    γ d {z | t ≤ |inner ℝ q z|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * ‖q‖ ^ 2))) := by
  have hsub : {z : Sp d | t ≤ |inner ℝ q z|} ⊆
      {z | t ≤ inner ℝ q z} ∪ {z | t ≤ inner ℝ (-q) z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
    rcases le_total 0 (inner ℝ q z) with h | h
    · left
      rw [abs_of_nonneg h] at hz
      exact hz
    · right
      rw [abs_of_nonpos h] at hz
      rw [inner_neg_left]
      linarith
  calc γ d {z | t ≤ |inner ℝ q z|}
      ≤ γ d ({z | t ≤ inner ℝ q z} ∪ {z | t ≤ inner ℝ (-q) z}) := measure_mono hsub
    _ ≤ γ d {z | t ≤ inner ℝ q z} + γ d {z | t ≤ inner ℝ (-q) z} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * ‖q‖ ^ 2)))
          + ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * ‖-q‖ ^ 2))) :=
        add_le_add (gauss_linear_tail q ht) (gauss_linear_tail (-q) ht)
    _ = ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * ‖q‖ ^ 2))) := by
        rw [norm_neg, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

end GwExponent
