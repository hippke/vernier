-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QfDefs
import GwExponent.Algebra.TshPair

/-!
# `‖A^{⊗4}‖² = (‖A‖_F²)⁴` for an arbitrary matrix (package `QfCoefNorm`)

Source: `CROSSCORR.md` sect. 7 item 3 ("`‖A^{⊗4}‖² = ‖A‖_F⁸`"). [num] checked, n = 2, 3.

Proof plan: copy `TshCoefNorm.tsh_coef_norm` with `tshP e` replaced by `A` and `tsh_P_frob he` replaced by `rfl`/`qfFrob`:
1. `qfCoef A w ^ 2 = ∏ k, A (pair k).1 (pair k).2 ^ 2` (`unfold qfCoef; rw [Finset.prod_pow]`).
2. reindex: `Fintype.sum_equiv (tshPairEquiv ι) _ _ (fun _ => rfl)` to a sum over `v : Fin 4 → ι × ι`.
3. `Finset.prod_univ_sum` + `Fintype.piFinset_univ` (restate the private `tsh_sum_pi_prod` locally, name `qf_sum_pi_prod`):
   `∑_v ∏_k G (v k) = ∏_k ∑_p G p` with `G p = A p.1 p.2 ^ 2`.
4. `∏ _k : Fin 4, qfFrob A = qfFrob A ^ 4` (`Finset.prod_const, Finset.card_univ, Fintype.card_fin`); `qfFrob` unfolds to the inner sum.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Sum over `n`-tuples of pairs of a product of a pairwise function is the product of the sums:
`∑_v ∏_k G (v k) = ∏_k ∑_p G p` (`Finset.prod_univ_sum` over `Fintype.piFinset_univ`). -/
private lemma qf_sum_pi_prod {n : ℕ} (G : ι × ι → ℝ) :
    ∑ v : Fin n → ι × ι, ∏ k, G (v k) = ∏ _k : Fin n, ∑ p : ι × ι, G p := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [Fintype ι] [DecidableEq ι] in
/-- Squared coefficient of `A^{⊗4}`: `qfCoef A w ^ 2 = ∏_k A(pair k)²` (`Finset.prod_pow`). -/
private lemma qf_coef_sq (A : ι → ι → ℝ) (w : Fin 8 → ι) :
    qfCoef A w ^ 2 = ∏ k : Fin 4, A (tshPairEquiv ι w k).1 (tshPairEquiv ι w k).2 ^ 2 := by
  unfold qfCoef
  rw [Finset.prod_pow]

/-- Squared norm of the coefficient tensor `A^{⊗4}`. -/
theorem qf_coef_norm (A : ι → ι → ℝ) :
    ∑ w : Fin 8 → ι, qfCoef A w ^ 2 = qfFrob A ^ 4 := by
  simp only [qf_coef_sq]
  -- reindex the sum over words by the 4-tuples of pairs
  have h2 : ∑ w : Fin 8 → ι, ∏ k : Fin 4, A (tshPairEquiv ι w k).1 (tshPairEquiv ι w k).2 ^ 2
      = ∑ v : Fin 4 → ι × ι, ∏ k : Fin 4, A (v k).1 (v k).2 ^ 2 :=
    Fintype.sum_equiv (tshPairEquiv ι) _ _ (fun _ => rfl)
  have h3 := qf_sum_pi_prod (n := 4) (fun p : ι × ι => A p.1 p.2 ^ 2)
  rw [h2, h3]
  simp only [qfFrob, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end GwExponent.Algebra
