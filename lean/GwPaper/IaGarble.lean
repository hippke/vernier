-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IaBridge

/-!
# Ia (group Ik), package `IaGarble`: orientation monotonicity of the single-orientation model by Gaussian garbling

(`ia_garble_core` below was tested; `ia_garb_params` is real arithmetic; near-copy of `GwQ6.garble_experiment`, `GwQ6/Mono.lean`; NNReal/Real coercions).

Paper Sect. 4.1, "optimising τ per orientation": to evaluate the population bound on finitely many orientation
nodes one needs that a test cannot do better at a smaller noncentrality. For `λ' < λ` put `a = √(λ'/λ)`,
`b = √(1 - λ'/λ)`; then `a² + b² = 1`, `b ≠ 0`, `a² λ = λ'`, and the one-cell garbling `GwQ6.garb a b`
(with independent `N(0, I₄)` noise `GwQ6.eta4`) maps `ncx2 λ` to `ncx2 λ'` (`GwQ6.garb_ncx2`) and `chi4` to
itself (`GwQ6.garb_chi4`). The randomised test `GwQ6.garbTest a b ψ` therefore has, under the model at `λ`,
the size and power that `ψ` has under the model at `λ'`.

## Statements
* `ia_garb_params`: for `λ' < λ`: `a² + b² = 1`, `b ≠ 0`, `(a²).toNNReal * λ = λ'`.
* `ia_garb_update`: the garbled coordinate laws of `plantedLaw(ncx2 λ)` are those of `plantedLaw(ncx2 λ')`.
* `ia_garble_core`: the interface `ia_garble` of `IaMain`.

## Proof plan
* `ia_garb_params`: `have hl : (0:ℝ) < lam := lt_of_le_of_lt lam'.2 hlt` (coerce `hlt` with `NNReal.coe_lt_coe.2`);
  `set r := (lam' : ℝ) / lam`; `0 ≤ r` (`div_nonneg`), `r < 1` (`(div_lt_one hl).2`);
  `Real.sq_sqrt` for both squares: `r + (1 - r) = 1` (`ring`); `b ≠ 0` from `Real.sqrt_pos.2 (by linarith)`;
  last item: `NNReal.eq`/`ext`; `push_cast [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]`;
  `rw [Real.sq_sqrt hr0]`; `field_simp`.
* `ia_garb_update`: `rcases eq_or_ne i u with rfl | h`;
  `· rw [Function.update_self, Function.update_self, GwQ6.garb_ncx2 _ _ hab hb lam, hcoef]`;
  `· rw [Function.update_of_ne h, Function.update_of_ne h, GwQ6.garb_chi4 _ _ hab hb]`
  with `⟨hab, hb, hcoef⟩ := ia_garb_params hlt`.
* `ia_garble_core` (compiled in a test file; avoid `congr 1` on the `n⁻¹ • Σ` goal: `whnf` timeout):
  ```
  rcases eq_or_lt_of_le hle with h | hlt
  · exact ⟨ψ, hψ, rfl, by rw [h]⟩
  obtain ⟨hab, hb, -⟩ := ia_garb_params hlt
  refine ⟨GwQ6.garbTest (√((lam' : ℝ) / lam)) (√(1 - (lam' : ℝ) / lam)) ψ,
    GwQ6.garbTest_isTest _ _ hψ, ?_, ?_⟩
  · unfold GwQ2.nullLaw
    rw [GwQ6.integral_garbTest _ _ hψ (fun _ => GwQ2.chi4)]
    simp_rw [GwQ6.garb_chi4 _ _ hab hb]
  · unfold altLam GwQ2.altLaw
    rw [integral_smul_measure, integral_smul_measure,
      integral_finsetSum_measure fun u _ => by
        have := ia_plantedLaw_isProb n u lam; exact (GwQ6.garbTest_isTest _ _ hψ).integrable _,
      integral_finsetSum_measure fun u _ => by
        have := ia_plantedLaw_isProb n u lam'; exact hψ.integrable _]
    have hterm : ∀ u : Fin n,
        ∫ x, GwQ6.garbTest (√((lam' : ℝ) / lam)) (√(1 - (lam' : ℝ) / lam)) ψ x
          ∂GwQ2.plantedLaw n GwQ2.chi4 (GwQ1.ncx2 lam) u =
          ∫ x, ψ x ∂GwQ2.plantedLaw n GwQ2.chi4 (GwQ1.ncx2 lam') u := by
      intro u
      have := ia_update_isProb n u lam
      have hfun := funext (ia_garb_update (n := n) u hlt)
      unfold GwQ2.plantedLaw
      rw [GwQ6.integral_garbTest _ _ hψ, hfun]
    simp_rw [hterm]
  ```
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ia_garb_params {lam lam' : ℝ≥0} (hlt : lam' < lam) :
    (√((lam' : ℝ) / lam)) ^ 2 + (√(1 - (lam' : ℝ) / lam)) ^ 2 = 1 ∧
      √(1 - (lam' : ℝ) / lam) ≠ 0 ∧
      ((√((lam' : ℝ) / lam)) ^ 2).toNNReal * lam = lam' := by
  have hlt' : (lam' : ℝ) < lam := NNReal.coe_lt_coe.2 hlt
  have hl : (0:ℝ) < lam := lt_of_le_of_lt (NNReal.coe_nonneg lam') hlt'
  have hr0 : 0 ≤ (lam' : ℝ) / lam := div_nonneg (NNReal.coe_nonneg lam') hl.le
  have hr1 : (lam' : ℝ) / lam < 1 := (div_lt_one hl).2 hlt'
  have h1 : 0 < 1 - (lam' : ℝ) / lam := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sq_sqrt hr0, Real.sq_sqrt h1.le]
    ring
  · exact (Real.sqrt_pos.2 h1).ne'
  · rw [Real.sq_sqrt hr0]
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hr0]
    exact div_mul_cancel₀ _ hl.ne'

theorem ia_garb_update {n : ℕ} (u : Fin n) {lam lam' : ℝ≥0} (hlt : lam' < lam) (i : Fin n) :
    ((Function.update (fun _ : Fin n => GwQ2.chi4) u (GwQ1.ncx2 lam) i).prod GwQ6.eta4).map
        (GwQ6.garb (√((lam' : ℝ) / lam)) (√(1 - (lam' : ℝ) / lam))) =
      Function.update (fun _ : Fin n => GwQ2.chi4) u (GwQ1.ncx2 lam') i := by
  obtain ⟨hab, hb, hcoef⟩ := ia_garb_params hlt
  rcases eq_or_ne i u with rfl | h
  · rw [Function.update_self, Function.update_self, GwQ6.garb_ncx2 _ _ hab hb lam, hcoef]
  · rw [Function.update_of_ne h, Function.update_of_ne h, GwQ6.garb_chi4 _ _ hab hb]

theorem ia_garble_core {n : ℕ} {lam lam' : ℝ≥0} (hle : lam' ≤ lam) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : TauCeti.IsStatisticalTest ψ) :
    ∃ ψ' : (Fin n → ℝ) → ℝ, TauCeti.IsStatisticalTest ψ' ∧
      ∫ x, ψ' x ∂GwQ2.nullLaw n GwQ2.chi4 = ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ∧
      ∫ x, ψ' x ∂altLam n lam = ∫ x, ψ x ∂altLam n lam' := by
  rcases eq_or_lt_of_le hle with h | hlt
  · exact ⟨ψ, hψ, rfl, by rw [h]⟩
  obtain ⟨hab, hb, -⟩ := ia_garb_params hlt
  refine ⟨GwQ6.garbTest (√((lam' : ℝ) / lam)) (√(1 - (lam' : ℝ) / lam)) ψ,
    GwQ6.garbTest_isTest _ _ hψ, ?_, ?_⟩
  · unfold GwQ2.nullLaw
    rw [GwQ6.integral_garbTest _ _ hψ (fun _ => GwQ2.chi4)]
    simp_rw [GwQ6.garb_chi4 _ _ hab hb]
  · unfold altLam GwQ2.altLaw
    rw [integral_smul_measure, integral_smul_measure,
      integral_finsetSum_measure fun u _ => by
        have := ia_plantedLaw_isProb n u lam; exact (GwQ6.garbTest_isTest _ _ hψ).integrable _,
      integral_finsetSum_measure fun u _ => by
        have := ia_plantedLaw_isProb n u lam'; exact hψ.integrable _]
    have hterm : ∀ u : Fin n,
        ∫ x, GwQ6.garbTest (√((lam' : ℝ) / lam)) (√(1 - (lam' : ℝ) / lam)) ψ x
          ∂GwQ2.plantedLaw n GwQ2.chi4 (GwQ1.ncx2 lam) u =
          ∫ x, ψ x ∂GwQ2.plantedLaw n GwQ2.chi4 (GwQ1.ncx2 lam') u := by
      intro u
      have := ia_update_isProb n u lam
      have hfun := funext (ia_garb_update (n := n) u hlt)
      unfold GwQ2.plantedLaw
      rw [GwQ6.integral_garbTest _ _ hψ, hfun]
    simp_rw [hterm]

end GwPaper.Ik
