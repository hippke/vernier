-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpinePolML
import GwExponent.Algebra.SpineCount
import GwExponent.Algebra.CircCube

/-!
# MLS Lemma 2.1 for circuits with multilinear output (package `SpinePolEval`)

Under H1 (`IsML (toPoly C)`), with `f = cubeFn C`:
`P_j w = [w injective] f̂(image w)`, `⟨P_j, y^{⊗j}⟩ = j! f_j(y)` and `‖P_j‖² = j! ‖f_j‖²`.

Proof plan. `polTensor_eq`: `polTensor = (polI j).run C univ`, `polI_run_eq`, `polMap_univ_of_ML`,
`walsh_cubeFn_of_ML` (CircCube). `tEval_polTensor`: unfold `tEval`, `polTensor_eq`, `ite_mul`, `zero_mul`,
`prod_inj_word`, then `sum_inj_words` with `F S = walsh f S * ∏_{i∈S} y i` (the `if` must be massaged into
`if inj then F (image w) else 0`); compare with `degPart`. `tNormSq_polTensor`: same with `F S = walsh f S ^ 2`
(`ite_pow`), compare with `degNormSq`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The polarised tensor of a multilinear circuit: `P_j w = [w injective] f̂(image w)`. -/
theorem polTensor_eq {C : Circuit ι} (hC : IsML (toPoly C)) (j : ℕ) (w : Fin j → ι) :
    polTensor C j w = if Function.Injective w then walsh (cubeFn C) (univ.image w) else 0 := by
  unfold polTensor
  rw [polI_run_eq, polMap_univ_of_ML hC, walsh_cubeFn_of_ML hC]

/-- The polynomial of `P_j` at `y` is `j!` times the degree-`j` part of the cube function. -/
theorem tEval_polTensor {C : Circuit ι} (hC : IsML (toPoly C)) (j : ℕ) (y : ι → ℝ) :
    tEval (polTensor C j) y = (j.factorial : ℝ) * degPart (cubeFn C) j y := by
  unfold tEval degPart
  have h1 : ∀ w : Fin j → ι, polTensor C j w * ∏ a, y (w a) =
      if Function.Injective w then walsh (cubeFn C) (univ.image w) * ∏ i ∈ univ.image w, y i else 0 := by
    intro w
    rw [polTensor_eq hC j w]
    split_ifs with h
    · rw [prod_inj_word y h]
    · simp
  rw [Finset.sum_congr rfl (fun w _ => h1 w)]
  exact (sum_inj_words j (fun S => walsh (cubeFn C) S * ∏ i ∈ S, y i)).trans rfl

/-- The squared coefficient norm of `P_j` is `j!` times the squared norm of the degree-`j` part. -/
theorem tNormSq_polTensor {C : Circuit ι} (hC : IsML (toPoly C)) (j : ℕ) :
    tNormSq (polTensor C j) = (j.factorial : ℝ) * degNormSq (cubeFn C) j := by
  unfold tNormSq degNormSq
  have h1 : ∀ w : Fin j → ι, polTensor C j w ^ 2 =
      if Function.Injective w then walsh (cubeFn C) (univ.image w) ^ 2 else 0 := by
    intro w
    rw [polTensor_eq hC j w]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun w _ => h1 w)]
  exact (sum_inj_words j (fun S => walsh (cubeFn C) S ^ 2)).trans rfl

end GwExponent.Algebra
