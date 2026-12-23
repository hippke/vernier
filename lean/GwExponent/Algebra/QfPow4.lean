-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QfDefs
import GwExponent.Algebra.TshPair

/-!
# `(yᵀ A y)⁴ = ⟨A^{⊗4}, y^{⊗8}⟩` for an arbitrary matrix (package `QfPow4`)

Source: `CROSSCORR.md` sect. 7 item 3. [num] checked for random non-symmetric `A`, n = 2, 3
(`check_qf.out`, error ~1e-17).

Proof plan: copy `TshPow4.tsh_formSq_pow4` with `tshP e` replaced by `A` (the Tsh proof never used the shape of `tshP`).
1. local lemma (the Tsh one is private, so restate it): `(∑ a, g a) ^ 4 = ∑ v : Fin 4 → α, ∏ k, g (v k)`, proof:
   `rw [show (∑ a, g a) ^ 4 = ∏ _k : Fin 4, ∑ a, g a by simp [Finset.prod_const]]; rw [Finset.prod_univ_sum, Fintype.piFinset_univ]`.
2. `unfold qfForm; rw [that lemma]; symm; refine Fintype.sum_equiv (tshPairEquiv ι) _ _ fun w => ?_`
3. `rw [Finset.prod_mul_distrib, ← tsh_prod_pair y w]; rfl` (the `qfCoef` factor is `∏ₖ A (pair k)` by definition).
Name private helpers `qf_…` to avoid clashes with Tsh's private lemmas.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fourth power of a finite sum as a sum over length-4 index words:
`(∑ a, g a) ^ 4 = ∑ v : Fin 4 → α, ∏ k, g (v k)` (`Finset.prod_const`, then `Finset.prod_univ_sum`). -/
private lemma qf_sum_pow4 {α : Type*} [Fintype α] (g : α → ℝ) :
    (∑ a, g a) ^ 4 = ∑ v : Fin 4 → α, ∏ k, g (v k) := by
  rw [show (∑ a, g a) ^ 4 = ∏ _k : Fin 4, ∑ a, g a by simp [Finset.prod_const]]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Fourth power of a quadratic form as the pairing of `A^{⊗4}` with `y^{⊗8}`. -/
theorem qf_form_pow4 (A : ι → ι → ℝ) (y : ι → ℝ) :
    qfForm A y ^ 4 = ∑ w : Fin 8 → ι, qfCoef A w * ∏ t, y (w t) := by
  unfold qfForm
  rw [qf_sum_pow4]
  symm
  refine Fintype.sum_equiv (tshPairEquiv ι) _ _ fun w => ?_
  rw [Finset.prod_mul_distrib, ← tsh_prod_pair y w]
  rfl

end GwExponent.Algebra
