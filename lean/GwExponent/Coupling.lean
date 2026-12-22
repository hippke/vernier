-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Lemmas
import GwExponent.GaussTail

/-!
# Weak gates barely move under the common-noise coupling

Under the coupling `X ↦ X + s`,
`F(X+s) - F(X) = ν + 2⟪A s, X⟫` with `ν = sᵀAs` (`score_add`), and `2⟪As, X⟫ ~ N(0, 4‖As‖²)` with
`‖As‖² ≤ ν` (`norm_mulVecE_sq_le_response`). If `ν ≤ δ³` and `δ ≤ 1/2` then `δ - ν ≥ δ/2` and the
Gaussian tail (`gauss_linear_tail`) gives `exp(-(δ/2)² / (8 δ³)) = exp(-1/(32 δ))`.
If `A s = 0` the set is empty.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent

variable {d : ℕ}

theorem weak_shift_tail (g : Gate d) (s : Sp d) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hweak : response g s ≤ δ ^ 3) :
    γ d {x | g.score x + δ < g.score (x + s)} ≤ ENNReal.ofReal (Real.exp (-1 / (32 * δ))) := by
  -- `δ³ ≤ δ/2`, since `δ ≤ 1/2` gives `δ² ≤ 1/4`.
  have hδ3 : δ ^ 3 ≤ δ / 2 := by
    nlinarith [mul_le_mul hδ2 hδ2 hδ.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  -- The event lies in the half-space `{δ/4 ≤ ⟪As, z⟫}`: by `score_add`, `δ < ν + 2⟪As, x⟫`
  -- with `ν ≤ δ³ ≤ δ/2`.
  have hsub : {x | g.score x + δ < g.score (x + s)} ⊆
      {z | δ / 4 ≤ inner ℝ (mulVecE g.A s) z} := by
    intro x hx
    have h := score_add g x s
    simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith
  refine (measure_mono hsub).trans ?_
  by_cases hq : mulVecE g.A s = 0
  · -- If `A s = 0` the half-space is empty (`0 < δ/4`).
    have hempty : {z : Sp d | δ / 4 ≤ inner ℝ (mulVecE g.A s) z} = ∅ := by
      ext z
      simp only [hq, inner_zero_left, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_le]
      linarith
    rw [hempty, measure_empty]
    exact zero_le
  · -- Otherwise apply the Gaussian tail with `‖As‖² ≤ ν ≤ δ³`.
    have hqpos : 0 < ‖mulVecE g.A s‖ := norm_pos_iff.mpr hq
    have hqν : ‖mulVecE g.A s‖ ^ 2 ≤ δ ^ 3 :=
      (norm_mulVecE_sq_le_response g s).trans hweak
    refine (gauss_linear_tail (mulVecE g.A s) (by positivity : (0 : ℝ) < δ / 4)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h1 : (δ / 4) ^ 2 / (2 * δ ^ 3) = 1 / (32 * δ) := by
      field_simp
      ring
    have h2 : (δ / 4) ^ 2 / (2 * δ ^ 3) ≤ (δ / 4) ^ 2 / (2 * ‖mulVecE g.A s‖ ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h3 : -(δ / 4) ^ 2 / (2 * ‖mulVecE g.A s‖ ^ 2) =
        -((δ / 4) ^ 2 / (2 * ‖mulVecE g.A s‖ ^ 2)) := neg_div _ _
    have h4 : -1 / (32 * δ) = -(1 / (32 * δ)) := neg_div _ _
    rw [h3, h4]
    linarith

end GwExponent
