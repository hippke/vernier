-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TshPair

/-!
# `⟨y, P y⟩⁴ = ⟨P^{⊗4}, y^{⊗8}⟩` (package `TshPow4`)

Source: `TREESHARED.md` sect. 2, Lemma P4 (proof, first identity). No orthonormality needed.
Checked numerically (n = 3, 4; r = 1..3) before freezing.

Proof plan.
1. `tsh_formSq_pair`: `rspFormSq e y = ∑_p g p` with `g p = tshP e p.1 p.2 * (y p.1 * y p.2)`.
2. `(∑_p g p)^4 = ∏_{k : Fin 4} ∑_p g p` (`Finset.prod_const`, `Finset.card_univ`, `Fintype.card_fin`; e.g.
   `simp [Finset.prod_const]` as in `RspTensor8.rsp_formSq_pow8`) `= ∑_{v : Fin 4 → ι × ι} ∏_k g (v k)`
   (`Finset.prod_univ_sum`, `Fintype.piFinset_univ`).
3. Reindex the sum over `v` by `w = (tshPairEquiv ι).symm v`: `Fintype.sum_equiv (tshPairEquiv ι)` (sum over `w : Fin 8 → ι`
   of `F (tshPairEquiv ι w)` equals sum over `v` of `F v`).
4. For fixed `w`: `∏_k g (pair k) = (∏_k tshP ..) * ∏_k (y .. * y ..)` (`Finset.prod_mul_distrib`) `= tshCoef e w * ∏_t y (w t)`
   (`tshCoef` by `rfl`, `tsh_prod_pair` backwards).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fourth power of a finite sum as a sum over length-4 index words:
`(∑ a, g a) ^ 4 = ∑ v : Fin 4 → α, ∏ k, g (v k)` (`Finset.prod_const`, then `Finset.prod_univ_sum`). -/
private lemma tsh_sum_pow4 {α : Type*} [Fintype α] (g : α → ℝ) :
    (∑ a, g a) ^ 4 = ∑ v : Fin 4 → α, ∏ k, g (v k) := by
  rw [show (∑ a, g a) ^ 4 = ∏ _k : Fin 4, ∑ a, g a by simp [Finset.prod_const]]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Fourth-power expansion of the response form through the pair grouping: the 4th power of
`∑_p tshP p.1 p.2 * (y p.1 * y p.2)` is a sum over length-8 words `w` of `P^{⊗4}(w) * y^{⊗8}(w)`.
The sum over `Fin 4 → ι × ι` is reindexed by `tshPairEquiv ι`; each summand is the product of the
four pair factors, which regroups as `tshCoef e w * ∏ t, y (w t)` by `Finset.prod_mul_distrib` and
`tsh_prod_pair`. -/
theorem tsh_formSq_pow4 {r : ℕ} (e : Fin r → ι → ℝ) (y : ι → ℝ) :
    rspFormSq e y ^ 4 = ∑ w : Fin 8 → ι, tshCoef e w * ∏ t, y (w t) := by
  rw [tsh_formSq_pair, tsh_sum_pow4]
  symm
  refine Fintype.sum_equiv (tshPairEquiv ι) _ _ fun w => ?_
  rw [Finset.prod_mul_distrib, ← tsh_prod_pair y w]
  rfl

end GwExponent.Algebra
