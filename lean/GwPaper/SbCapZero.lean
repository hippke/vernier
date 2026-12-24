-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbLmixIso
import GwPaper.SbEllConvex
import GwPaper.SbCapInteg

/-!
# SbCapZero: `cap_exists` for `t = 0` (then `s = 0`): the constant cap `e^{-λ/2}`

Source: the design notes of part Sb step 4 ("Case `t = 0` (`s = 0`): constant `e^{-λ/2}`").

## Proof plan
`h' := fun _ => exp (-λ/2)`, `Bh' := exp (-λ/2)`, `Bd' := 0`.
* `Reg`: `contDiff_const`; `|exp| = exp` (`abs_of_pos (exp_pos _)`); `grad` of a constant is `0`
  (`GWCeiling.Q10.grad`, `fderiv_const`, `Pi.zero_apply`, `ContinuousLinearMap.zero_apply`), `abs_zero`.
* nonneg: `(exp_pos _).le`.
* `≤ Lmix`: `sbLmix_iso hlam y ▸ sbEll_ge hlam (sum_nonneg fun i _ => sq_nonneg _)`.
* mass: `integral_const`, `measure_univ` (probability; `μn 4` is `Measure.pi` of probability measures),
  `smul_eq_mul`, `one_mul`; `sbCapH0_zero`.
* energy: integrand `0` (grad of constant), `integral_zero`, `sbCapE_nonneg` (or `sbCapE_zero`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbCap_exists_zero {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ (h' : (Fin 4 → ℝ) → ℝ) (Bh' Bd' : ℝ), GWCeiling.Q10.Reg h' Bh' Bd' ∧
      (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ GWCeiling.Q11.Lmix (GwQ7.isoPrior 4 lam) y) ∧
      capH0 lam 0 0 ≤ ∫ z, h' z ∂(GWCeiling.Q10.μn 4) ∧
      ∫ z, ∑ i, GWCeiling.Q10.grad h' z i ^ 2 ∂(GWCeiling.Q10.μn 4) ≤ capE lam 0 0 := by
  refine ⟨fun _ => Real.exp (-lam / 2), Real.exp (-lam / 2), 0, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨contDiff_const, ?_, ?_⟩
    · intro x
      rw [abs_of_pos (Real.exp_pos _)]
    · intro x i
      simp [GWCeiling.Q10.grad]
  · intro x
    exact (Real.exp_pos _).le
  · intro y
    rw [sbLmix_iso hlam y]
    exact sbEll_ge hlam (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · rw [sbCapH0_zero, integral_const, smul_eq_mul, probReal_univ, one_mul]
  · simp [GWCeiling.Q10.grad, sbCapE_zero]

end GwPaper.Sg
