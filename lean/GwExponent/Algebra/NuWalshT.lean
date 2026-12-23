-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSymT
import GwExponent.Algebra.SpinePolEval
import GwExponent.Algebra.Walsh

/-!
# The polarised Walsh tensor of an arbitrary cube function (package `NuWalshT`)

Source: NORMN.md sect. 1 (`‖P_j‖ = √(j!) ‖f_j‖ ≤ √(j!) σ_0`, MLS Lemma 2.1 (b)), sect. 7 (Thm 7 is stated for any
multilinear `p`, i.e. any function on the cube).

Statements.
* `nu_tEval_walshT`: `tEval (walshT f j) y = j! · degPart f j y`.
* `nu_tNormSq_walshT`: `tNormSq (walshT f j) = j! · degNormSq f j`.
* `nu_tNorm_walshT_le`: for `1 ≤ j`, `tNorm (walshT f j) ≤ √(j!) √(nullVar f)`.
* `nu_symT_walshT`: `symT (walshT f j) = walshT f j` (`P_j` is symmetric).
* `nu_polTensor_eq_walshT`: for a circuit with multilinear output, `polTensor C j = walshT (cubeFn C) j`.

Proof plan.
* `nu_tEval_walshT`: unfold `tEval walshT degPart`; `ite_mul`, `zero_mul`; on injective words
  `∏ k, y (w k) = ∏_{i ∈ image w} y i` (`prod_inj_word`, SpineCount); then `sum_inj_words` (SpineCount) with
  `F S = walsh f S * ∏_{i∈S} y i`. Rewriting the summand into the `if Injective w then F (image w) else 0` form
  needs `Finset.sum_congr` with `split_ifs`.
* `nu_tNormSq_walshT`: same with `F S = walsh f S ^ 2` (`ite_pow`, `zero_pow two_ne_zero`).
* `nu_tNorm_walshT_le`: `Real.sqrt_le_sqrt` of `j! degNormSq ≤ j! nullVar` (`degNormSq_le_nullVar`, Walsh.lean),
  `Real.sqrt_mul` (`j! ≥ 0`).
* `nu_symT_walshT`: `funext w`; every summand `walshT f j (w ∘ π) = walshT f j w`
  (`Function.Injective.comp` both ways with `π.injective` / `π.symm`, `Finset.image_comp`-type:
  `univ.image (w ∘ π) = univ.image w` via `Finset.image_univ_equiv` or `ext` + `π.surjective`);
  `Finset.sum_const`, `Fintype.card_perm`, `Fintype.card_fin`, `nsmul_eq_mul`, `field_simp` (`j! ≠ 0`).
* `nu_polTensor_eq_walshT`: `funext w`; `polTensor_eq hC j w` (SpinePolEval); unfold `walshT`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinatewise product of a word `w` is the product over its image, when `w` is injective. -/
private lemma walshT_summand_eq (f : (ι → Bool) → ℝ) (j : ℕ) (y : ι → ℝ) (w : Fin j → ι) :
    walshT f j w * ∏ a, y (w a) =
      if Function.Injective w then walsh f (univ.image w) * ∏ i ∈ univ.image w, y i else 0 := by
  unfold walshT
  split_ifs with h
  · rw [prod_inj_word y h]
  · simp

/-- Injective words: the square of the Walsh tensor entry is the square of the Walsh coefficient. -/
private lemma walshT_sq_eq (f : (ι → Bool) → ℝ) (j : ℕ) (w : Fin j → ι) :
    walshT f j w ^ 2 = if Function.Injective w then walsh f (univ.image w) ^ 2 else 0 := by
  unfold walshT
  split_ifs <;> simp

/-- Permuting the entries of a word does not change the Walsh tensor entry. -/
private lemma walshT_comp_perm (f : (ι → Bool) → ℝ) (j : ℕ) (w : Fin j → ι) (π : Equiv.Perm (Fin j)) :
    walshT f j (w ∘ π) = walshT f j w := by
  have himg : univ.image (w ∘ π) = univ.image w := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨π a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨π.symm a, by simp⟩
  have hiff : Function.Injective (w ∘ π) ↔ Function.Injective w := by
    constructor
    · intro hinj a b hab
      have h : π.symm a = π.symm b := hinj (by simpa using hab)
      exact π.symm.injective h
    · intro h
      exact h.comp π.injective
  unfold walshT
  by_cases h : Function.Injective w
  · rw [if_pos h, if_pos (hiff.2 h), himg]
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]

theorem nu_tEval_walshT (f : (ι → Bool) → ℝ) (j : ℕ) (y : ι → ℝ) :
    tEval (walshT f j) y = (j.factorial : ℝ) * degPart f j y := by
  unfold tEval degPart
  rw [Finset.sum_congr rfl (fun w _ => walshT_summand_eq f j y w)]
  exact (sum_inj_words j (fun S => walsh f S * ∏ i ∈ S, y i)).trans rfl

theorem nu_tNormSq_walshT (f : (ι → Bool) → ℝ) (j : ℕ) :
    tNormSq (walshT f j) = (j.factorial : ℝ) * degNormSq f j := by
  unfold tNormSq degNormSq
  rw [Finset.sum_congr rfl (fun w _ => walshT_sq_eq f j w)]
  exact (sum_inj_words j (fun S => walsh f S ^ 2)).trans rfl

theorem nu_tNorm_walshT_le (f : (ι → Bool) → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    tNorm (walshT f j) ≤ Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar f) := by
  unfold tNorm
  rw [← Real.sqrt_mul (Nat.cast_nonneg (j.factorial) : (0 : ℝ) ≤ (j.factorial : ℝ)), nu_tNormSq_walshT]
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (degNormSq_le_nullVar f hj) (Nat.cast_nonneg _)

theorem nu_symT_walshT (f : (ι → Bool) → ℝ) (j : ℕ) : symT (walshT f j) = walshT f j := by
  funext w
  unfold symT
  rw [Finset.sum_congr rfl (fun π _ => walshT_comp_perm f j w π)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

theorem nu_polTensor_eq_walshT {C : Circuit ι} (hC : IsML (toPoly C)) (j : ℕ) :
    polTensor C j = walshT (cubeFn C) j := by
  funext w
  rw [polTensor_eq hC j w]
  unfold walshT
  rfl

end GwExponent.Algebra
