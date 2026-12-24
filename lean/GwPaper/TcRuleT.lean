-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# TcRuleT: the rule template in parameter space (package of sub-part Tc, group Ct)

Statement `tc_ruleT_eq`: for a bank `θ' = O + A (N + s)` on the BCC lattice with rule cell `F`, the rule template of
the source `θ`, `O + A (bccHom (cellIdx (A⁻¹(θ - O) - s)) + s)` (`TfMain.ruleT`, by `rfl`), equals
`θ - A δ` with the c-space offset `δ = cellRep (A⁻¹(θ - O) - s) ∈ F` (`TfMain.ruleOff`). Hence
`ruleT_{k+1} - ruleT_k = A_k δ_k - A_{k+1} δ_{k+1}`: the window of `TfMain.hW` is formed in one coordinate system
(parameter space at the common reference time; both stages' banks use `θ = (f, ḟ, f̈)` at `refTime`).

Proof plan (10-20 lines): put `g = A⁻¹ *ᵥ (θ - O) - s`; `GwReach.cellRep hF g = g - bccHom (cellIdx hF g)` (`rfl` /
`unfold GwReach.cellRep`); `A *ᵥ (A⁻¹ *ᵥ (θ - O)) = θ - O` (`Matrix.mulVec_mulVec`,
`Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA)`, `Matrix.one_mulVec`); expand with `Matrix.mulVec_sub`,
`Matrix.mulVec_add`; close by `abel`.
-/

open Matrix

namespace GwPaper.Ct

theorem tc_ruleT_eq (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0) (O : Fin 3 → ℝ) {F : Set (Fin 3 → ℝ)}
    (hF : GwReach.IsFundCell bccHom F) (s θ : Fin 3 → ℝ) :
    O + A *ᵥ (bccHom (GwReach.cellIdx hF (A⁻¹ *ᵥ (θ - O) - s)) + s) =
      θ - A *ᵥ (GwReach.cellRep hF (A⁻¹ *ᵥ (θ - O) - s)) := by
  have hAA : A *ᵥ (A⁻¹ *ᵥ (θ - O)) = θ - O := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
  unfold GwReach.cellRep
  generalize GwReach.cellIdx hF (A⁻¹ *ᵥ (θ - O) - s) = i
  rw [Matrix.mulVec_sub A (A⁻¹ *ᵥ (θ - O) - s) (bccHom i), Matrix.mulVec_sub A (A⁻¹ *ᵥ (θ - O)) s, hAA,
    Matrix.mulVec_add]
  abel

end GwPaper.Ct
