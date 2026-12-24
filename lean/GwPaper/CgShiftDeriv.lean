-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgFieldBasic

/-!
# CgShiftDeriv: the Rice integrand of a translated path at 0 equals the integrand at the shift point

`cgRiceVal (fun θ => G (θ + θ₁)) J u ε 0 = cgRiceVal G J u ε θ₁` (no regularity needed), and the field version
`cgRiceVal (cgField (cgShift X θ₁) ω) J u ε 0 = cgRiceVal (cgField X ω) J u ε θ₁`.

## Proof plan
`fderiv_comp_add_right` (Mathlib/Analysis/Calculus/FDeriv/Add.lean, unconditional):
`fderiv (fun θ => G (θ + θ₁)) θ = fderiv G (θ + θ₁)`. Hence `(fun θ => fderiv (G (· + θ₁)) θ a) = fun θ => k (θ + θ₁)` with
`k θ = fderiv G θ a` (`funext`), and `fderiv` of that at 0 is `fderiv k θ₁` (`fderiv_comp_add_right` again, `zero_add`).
So `cgHess (G (· + θ₁)) J 0 = cgHess G J θ₁` (`ext`), gradients and values agree; `unfold cgRiceVal`; `simp only [..]`.
Field version: `cg_field_shift` then the first statement.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cg_riceVal_shift (G : Θ → ℝ) (J : Face) (u ε : ℝ) (θ₁ : Θ) :
    cgRiceVal (fun θ => G (θ + θ₁)) J u ε 0 = cgRiceVal G J u ε θ₁ := by
  have hg : ∀ i : FreeIdx J, fderiv ℝ (fun θ => G (θ + θ₁)) 0 (faceTan J i) = fderiv ℝ G θ₁ (faceTan J i) := by
    intro i
    rw [fderiv_comp_add_right, zero_add]
  have key : ∀ (k : Θ → ℝ), fderiv ℝ (fun θ => k (θ + θ₁)) 0 = fderiv ℝ k θ₁ := by
    intro k
    rw [fderiv_comp_add_right, zero_add]
  have hH : cgHess (fun θ => G (θ + θ₁)) J 0 = cgHess G J θ₁ := by
    funext i j
    simp only [cgHess]
    have e1 : (fun θ' => fderiv ℝ (fun θ => G (θ + θ₁)) θ' (faceTan J i)) =
        fun θ' => fderiv ℝ G (θ' + θ₁) (faceTan J i) := by
      funext θ'
      rw [fderiv_comp_add_right]
    rw [e1]
    exact congrArg (fun L => L (faceTan J j)) (key (fun x => fderiv ℝ G x (faceTan J i)))
  classical
  unfold cgRiceVal
  refine if_congr ?_ ?_ rfl
  · simp only [zero_add, hg, hH]
  · rw [hH]

theorem cg_riceVal_field_shift {Ω : Type*} (X : Θ → Ω → V4) (ω : Ω) (J : Face) (u ε : ℝ) (θ₁ : Θ) :
    cgRiceVal (cgField (cgShift X θ₁) ω) J u ε 0 = cgRiceVal (cgField X ω) J u ε θ₁ := by
  exact cg_riceVal_shift (cgField X ω) J u ε θ₁

end GwPaper.Cr
