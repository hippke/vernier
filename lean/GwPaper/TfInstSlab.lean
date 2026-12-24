-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfDefs
import GwPaper.TcMain
import GwPaper.TcRuleT
import GwPaper.TfInstDet

/-!
# Tf package `TfInstSlab` (instance: rule templates of slab sources lie in the template slab)

Statement: for every source `θ` of the slab `tfBoxZ` (`|θ 2 - fdd_c| ≤ 3.3e-20`) and every shift `s`, the rule template
`ruleT (tfA k) tfO hF s θ` has `|fdd - fdd_c| ≤ tfDzT = 3.7e-20` (so its segment-spectra fdd residual against the single
fdd column at `fdd_c = tfO 2` gives `z ≤ tfZ k`; see `TfDefs`).

Proof plan (~40 lines). `ruleT A O hF s θ = θ - A *ᵥ δ` with `δ := GwReach.cellRep hF (A⁻¹ *ᵥ (θ - O) - s)`
(`unfold ruleT`, then `tc_ruleT_eq (tfA k) (tf_det_ne k) tfO hF s θ`). `δ ∈ F ⊆ truncOct`
(`GwReach.cellRep_mem`, `hsub`). Coordinate 2: `(A *ᵥ δ) 2 = Σ_e A 2 e δ e` (`Matrix.mulVec`, `dotProduct`), and
`|Σ_e A 2 e δ e| ≤ toSupp (fun e => A 2 e)` (`tc_truncOct_support`). `toSupp ![0, 0, a] = |a|` (unfold `toSupp`,
`simp`, `max` arithmetic) with `a = tfA k 2 2 ≤ 3.3e-21` (`norm_num [tfA, tfA0, tfA1, tfTwo]`). Then
`|ruleT 2 - tfO 2| ≤ |θ 2 - tfO 2| + |(A δ) 2| ≤ 33/10^21 + 4/10^21 = tfDzT` (`abs_sub_le`-type triangle inequality,
`norm_num [tfDz, tfDzT]`).
-/

open Matrix

namespace GwPaper.Ct

/-- The support function of a row `(0, 0, a)` is `|a|` (only the upper bound is needed). -/
theorem tf_toSupp_row2 (A : Matrix (Fin 3) (Fin 3) ℝ) (h0 : A 2 0 = 0) (h1 : A 2 1 = 0) :
    toSupp (fun e => A 2 e) ≤ |A 2 2| := by
  unfold toSupp
  simp only [h0, h1, abs_zero, zero_div, add_zero, zero_add]
  repeat' apply max_le
  all_goals linarith [abs_nonneg (A 2 2), le_abs_self (A 2 2), neg_le_abs (A 2 2)]

theorem tf_slab (F : Set (Fin 3 → ℝ)) (hF : GwReach.IsFundCell bccHom F) (hsub : F ⊆ truncOct) :
    ∀ k ≤ 1, ∀ θ ∈ tfBoxZ, ∀ s : Fin 3 → ℝ, |ruleT (tfA k) tfO hF s θ 2 - tfO 2| ≤ tfDzT := by
  intro k hk θ hθ s
  have hk' : k = 0 ∨ k = 1 := by omega
  have hrow : tfA k 2 0 = 0 ∧ tfA k 2 1 = 0 := by
    rcases hk' with rfl | rfl <;> norm_num [tfA, tfTwo, tfA0, tfA1]
  have hdiag : |tfA k 2 2| ≤ 4 / 10 ^ 21 := by
    rcases hk' with rfl | rfl <;> norm_num [tfA, tfTwo, tfA0, tfA1]
  set δ := GwReach.cellRep hF ((tfA k)⁻¹ *ᵥ (θ - tfO) - s) with hδdef
  have hδ : δ ∈ truncOct := hsub (GwReach.cellRep_mem hF _)
  have hmv : |(tfA k *ᵥ δ) 2| ≤ toSupp (fun e => tfA k 2 e) := by
    have h' : (tfA k *ᵥ δ) 2 = ∑ e, tfA k 2 e * δ e := rfl
    rw [h']
    exact tc_truncOct_support (fun e => tfA k 2 e) δ hδ
  have hsupp : toSupp (fun e => tfA k 2 e) ≤ 4 / 10 ^ 21 :=
    (tf_toSupp_row2 (tfA k) hrow.1 hrow.2).trans hdiag
  have e : ruleT (tfA k) tfO hF s θ 2 = θ 2 - (tfA k *ᵥ δ) 2 :=
    congrFun (tc_ruleT_eq (tfA k) (tf_det_ne k) tfO hF s θ) 2
  have hθb : |θ 2 - tfO 2| ≤ 33 / 10 ^ 21 := hθ.2
  have h1 := abs_le.1 hθb
  have h2 := abs_le.1 (hmv.trans hsupp)
  rw [e, abs_le]
  unfold tfDzT
  constructor <;> norm_num at * <;> linarith [h1.1, h1.2, h2.1, h2.2]

end GwPaper.Ct
