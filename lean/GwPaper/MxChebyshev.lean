-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# MxChebyshev — lower tail of a sum of independent L² variables (explicit Chebyshev bound)

**Statement.** If `S_0..S_{M-1}` (`M ≥ 1`) are independent, in `L²`, with `E S_g ≥ m` and `E S_g² ≤ s2`, then for
`ε > 0`: `P(Σ S_g ≤ M (m - ε)) ≤ s2 / (M ε²)`.

**Proof plan.** `Var(Σ S_g) = Σ Var(S_g)` (`IndepFun.variance_sum` with pairwise independence from
`iIndepFun.indepFun`), `Var(S_g) ≤ E S_g² ≤ s2` (`variance_le_expectation_sq`/`variance_def'`: `Var = E S² - (E S)²`).
`E Σ S_g ≥ M m` (`integral_finsetSum`). On the event, `|Σ S_g - E Σ| ≥ M ε`; Chebyshev
`meas_ge_le_variance_div_sq` with `c = M ε` (`memLp_finset_sum`), then `M s2/(M ε)² = s2/(M ε²)` (`field_simp`).
Convert `P` (ENNReal) to `P.real` (`measureReal_def`, `ENNReal.toReal_le_of_le_ofReal`), `measureReal_mono`.


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem mx_sum_lower_tail {M : ℕ} (hM : 0 < M) (S : Fin M → Ω → ℝ) (hmeas : ∀ g, Measurable (S g))
    (hind : iIndepFun S P) (hL2 : ∀ g, MemLp (S g) 2 P) {m s2 ε : ℝ}
    (hm : ∀ g, m ≤ ∫ ω, S g ω ∂P) (hs : ∀ g, ∫ ω, (S g ω) ^ 2 ∂P ≤ s2) (hε : 0 < ε) :
    P.real {ω | ∑ g, S g ω ≤ (M : ℝ) * (m - ε)} ≤ s2 / (M * ε ^ 2) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hint : ∀ g, Integrable (S g) P := fun g => (hL2 g).integrable one_le_two
  have hLsum : MemLp (∑ g, S g) 2 P := memLp_finsetSum' _ (fun g _ => hL2 g)
  have hvar_g : ∀ g, variance (S g) P ≤ s2 := fun g =>
    (variance_le_expectation_sq (hL2 g).aestronglyMeasurable).trans (by
      have : P[(S g) ^ 2] = ∫ ω, (S g ω) ^ 2 ∂P := rfl
      rw [this]; exact hs g)
  have hvar : variance (∑ g, S g) P = ∑ g, variance (S g) P :=
    IndepFun.variance_sum (fun g _ => hL2 g)
      (fun i _ j _ hij => hind.indepFun hij)
  have hvar_le : variance (∑ g, S g) P ≤ M * s2 := by
    rw [hvar]
    calc ∑ g, variance (S g) P ≤ ∑ _g : Fin M, s2 := Finset.sum_le_sum (fun g _ => hvar_g g)
      _ = M * s2 := by simp
  have hmean : (M : ℝ) * m ≤ P[∑ g, S g] := by
    have : P[∑ g, S g] = ∑ g, ∫ ω, S g ω ∂P := by
      simp only [Finset.sum_apply]
      exact integral_finsetSum _ (fun g _ => hint g)
    rw [this]
    calc (M : ℝ) * m = ∑ _g : Fin M, m := by simp
      _ ≤ _ := Finset.sum_le_sum (fun g _ => hm g)
  have hc : 0 < (M : ℝ) * ε := mul_pos hMpos hε
  have hsub : {ω | ∑ g, S g ω ≤ (M : ℝ) * (m - ε)} ⊆
      {ω | (M : ℝ) * ε ≤ |(∑ g, S g) ω - P[∑ g, S g]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : (∑ g, S g) ω = ∑ g, S g ω := by simp [Finset.sum_apply]
    rw [h1]
    have : (M : ℝ) * ε ≤ P[∑ g, S g] - ∑ g, S g ω := by nlinarith
    exact this.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _ |>.trans (by rw [abs_sub_comm]))
  have hcheb := meas_ge_le_variance_div_sq hLsum hc
  have h2 : P {ω | ∑ g, S g ω ≤ (M : ℝ) * (m - ε)} ≤ ENNReal.ofReal (s2 / (M * ε ^ 2)) := by
    refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    have hpos : 0 < ((M : ℝ) * ε) ^ 2 := by positivity
    rw [div_le_div_iff₀ hpos (by positivity)]
    have : (0:ℝ) ≤ s2 := by
      have := variance_nonneg (S ⟨0, hM⟩) P
      linarith [hvar_g ⟨0, hM⟩]
    nlinarith [mul_nonneg this (sq_nonneg ε), hvar_le, sq_nonneg ε, mul_le_mul_of_nonneg_right hvar_le (mul_nonneg hMpos.le (sq_nonneg ε))]
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by
    have : (0:ℝ) ≤ s2 := by
      have := variance_nonneg (S ⟨0, hM⟩) P
      linarith [hvar_g ⟨0, hM⟩]
    positivity) h2

end GwPaper.Mx
