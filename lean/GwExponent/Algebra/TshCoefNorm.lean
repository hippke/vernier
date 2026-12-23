-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TshPair

/-!
# `‖P^{⊗4}‖² = ‖P‖_F⁸ = r⁴` (package `TshCoefNorm`)

Source: `TREESHARED.md` sect. 2, Lemma P4 (proof, second identity).
Checked numerically (n = 3, 4; r = 1..3) before freezing.

Proof plan.
1. `tshCoef e w ^ 2 = ∏_k tshP e (pair k).1 (pair k).2 ^ 2` (`tshCoef`, `Finset.prod_pow`).
2. Reindex the sum over `w : Fin 8 → ι` by `tshPairEquiv ι` (`Fintype.sum_equiv`): `= ∑_{v : Fin 4 → ι × ι} ∏_k G (v k)`,
   `G p = tshP e p.1 p.2 ^ 2`.
3. `∑_v ∏_k G (v k) = ∏_k ∑_p G p` (`Finset.prod_univ_sum`, `Fintype.piFinset_univ`, backwards) `= ∏_k r = r ^ 4`
   (`tsh_P_frob he`, `Finset.prod_const`, `Finset.card_univ`, `Fintype.card_fin`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Sum over `n`-tuples of pairs of a product of a pairwise function is the product of the sums:
`∑_v ∏_k G (v k) = ∏_k ∑_p G p` (`Finset.prod_univ_sum` over `Fintype.piFinset_univ`). -/
private lemma tsh_sum_pi_prod {n : ℕ} (G : ι × ι → ℝ) :
    ∑ v : Fin n → ι × ι, ∏ k, G (v k) = ∏ _k : Fin n, ∑ p : ι × ι, G p := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [Fintype ι] [DecidableEq ι] in
/-- Squared coefficient of `P^{⊗4}`: `tshCoef e w ^ 2 = ∏_k tshP(pair k)²` (`Finset.prod_pow`). -/
private lemma tsh_coef_sq {r : ℕ} (e : Fin r → ι → ℝ) (w : Fin 8 → ι) :
    tshCoef e w ^ 2 = ∏ k : Fin 4, tshP e (tshPairEquiv ι w k).1 (tshPairEquiv ι w k).2 ^ 2 := by
  unfold tshCoef
  rw [Finset.prod_pow]

theorem tsh_coef_norm {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) :
    ∑ w : Fin 8 → ι, tshCoef e w ^ 2 = (r : ℝ) ^ 4 := by
  simp only [tsh_coef_sq]
  -- reindex the sum over words by the 4-tuples of pairs
  have h2 : ∑ w : Fin 8 → ι, ∏ k : Fin 4, tshP e (tshPairEquiv ι w k).1 (tshPairEquiv ι w k).2 ^ 2
      = ∑ v : Fin 4 → ι × ι, ∏ k : Fin 4, tshP e (v k).1 (v k).2 ^ 2 :=
    Fintype.sum_equiv (tshPairEquiv ι) _ _ (fun _ => rfl)
  have h3 := tsh_sum_pi_prod (n := 4) (fun p : ι × ι => tshP e p.1 p.2 ^ 2)
  rw [h2, h3]
  simp only [tsh_P_frob he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end GwExponent.Algebra
