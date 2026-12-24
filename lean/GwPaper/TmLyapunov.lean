-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmDefs

/-!
# Tm: fractional moments of a likelihood ratio (Lyapunov / Hölder)

For a density `h ≥ 0` with ∫ h dν = 1 under a probability measure `ν` and `0 ≤ s ≤ 1`:
  ∫ h^(1+s) dν ≤ (∫ h² dν)^s.

Proof plan (about 80 lines). Hölder with exponents `p = 1/(1−s)`, `q = 1/s` applied to `h^(1−s)` and `h^(2s)`
(`integral_mul_le_Lp_mul_Lq_of_nonneg`, `Real.HolderConjugate`): ∫ h^(1−s) h^(2s) ≤ (∫ h)^(1−s) (∫ h²)^s, and
`h^(1−s) h^(2s) = h^(1+s)` (`Real.rpow_add'`/`Real.rpow_natCast`). Edge cases `s = 0` (both sides 1 since ∫ h = 1)
and `s = 1` (equality) separately. Equivalent route: Jensen for the concave `x^s` under the probability measure
`ν.withDensity h` (`ConcaveOn.le_map_integral`).
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Tm

variable {X : Type*} [MeasurableSpace X]

private lemma tmly_pt_le (x s : ℝ) (hx : 0 ≤ x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    x ^ (1 + s) ≤ x + x ^ 2 := by
  rcases le_total x 1 with h | h
  · have h1 : x ^ (1 + s) = x * x ^ s := by
      rw [Real.rpow_add' hx (by linarith), Real.rpow_one]
    have h2 : x ^ s ≤ 1 := Real.rpow_le_one hx h hs0
    have : x * x ^ s ≤ x * 1 := mul_le_mul_of_nonneg_left h2 hx
    nlinarith [sq_nonneg x]
  · have h2 : x ^ (1 + s) ≤ x ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h (by linarith)
    have h3 : x ^ (2 : ℝ) = x ^ 2 := by exact_mod_cast Real.rpow_natCast x 2
    rw [h3] at h2
    linarith

theorem integrable_rpow_of_sq (ν : Measure X) [IsProbabilityMeasure ν] (h : X → ℝ) (hm : Measurable h)
    (h0 : ∀ x, 0 ≤ h x) (hint : Integrable h ν) (hsq : Integrable (fun x => h x ^ 2) ν) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Integrable (fun x => h x ^ (1 + s)) ν := by
  refine Integrable.mono' (hint.add hsq) (hm.pow_const _).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (h0 x) _)]
  exact tmly_pt_le (h x) s (h0 x) hs0 hs1

theorem integral_rpow_le_sq_rpow (ν : Measure X) [IsProbabilityMeasure ν] (h : X → ℝ) (hm : Measurable h)
    (h0 : ∀ x, 0 ≤ h x) (h1 : ∫ x, h x ∂ν = 1) (hint : Integrable h ν)
    (hsq : Integrable (fun x => h x ^ 2) ν) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ x, h x ^ (1 + s) ∂ν ≤ (∫ x, h x ^ 2 ∂ν) ^ s := by
  set M := ∫ x, h x ^ 2 ∂ν with hM
  have hMpos : 0 < M := by
    rcases (integral_nonneg (fun x => sq_nonneg (h x))).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hz : (fun x => h x ^ 2) =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (h x)) hsq).1 heq.symm
      have : h =ᵐ[ν] 0 := hz.mono fun x hx => by
        simpa using (pow_eq_zero_iff (two_ne_zero)).1 hx
      have := integral_congr_ae this
      simp at this
      linarith
  have hI := integrable_rpow_of_sq ν h hm h0 hint hsq s hs0 hs1
  have hpt : ∀ x, h x ^ (1 + s) ≤ M ^ s * ((1 - s) * h x + s * (h x ^ 2 / M)) := by
    intro x
    have hx := h0 x
    have hamgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - s) (w₂ := s)
      (p₁ := h x) (p₂ := h x ^ 2 / M) (by linarith) hs0 hx (by positivity) (by ring)
    have e : h x ^ (1 + s) = M ^ s * (h x ^ (1 - s) * (h x ^ 2 / M) ^ s) := by
      rcases hx.eq_or_lt with h00 | hpos
      · rw [← h00]
        have : (0:ℝ) ^ (1 + s) = 0 := Real.zero_rpow (by linarith)
        rw [this]
        simp
        rcases hs1.lt_or_eq with hlt | heq
        · exact Or.inr (Or.inl (Real.zero_rpow (by linarith)))
        · exact Or.inr (Or.inr (by rw [heq]; simp))
      · rw [Real.div_rpow (by positivity) hMpos.le]
        have e2 : (h x ^ 2) ^ s = h x ^ (2 * s) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
        have e3 : h x ^ (1 + s) = h x ^ (1 - s) * h x ^ (2 * s) := by
          rw [← Real.rpow_add hpos]; ring_nf
        rw [e2, e3]
        have : M ^ s ≠ 0 := (Real.rpow_pos_of_pos hMpos s).ne'
        field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hamgm (Real.rpow_nonneg hMpos.le _)
  have hint2 : Integrable (fun x => M ^ s * ((1 - s) * h x + s * (h x ^ 2 / M))) ν :=
    (((hint.const_mul (1 - s)).add ((hsq.div_const M).const_mul s))).const_mul _
  calc ∫ x, h x ^ (1 + s) ∂ν ≤ ∫ x, M ^ s * ((1 - s) * h x + s * (h x ^ 2 / M)) ∂ν :=
        integral_mono hI hint2 hpt
    _ = M ^ s := by
        rw [integral_const_mul, integral_add (hint.const_mul _) ((hsq.div_const M).const_mul s),
          integral_const_mul, integral_const_mul, integral_div, h1, ← hM]
        field_simp
        ring

end GwPaper.Tm
