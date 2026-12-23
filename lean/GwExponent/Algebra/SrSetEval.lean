-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrCanonWords
import GwExponent.Algebra.SrTriple

/-!
# Evaluations and norms of set-form tensors and of their Schur restrictions (package `SrSetEval`)

Source: BLOCKSYS.md sect. 2, Lemma 1 (i), (iii) and Thm 2 (B1), (B3), in the set form. For `SetForm x g`:
* `srSet_tEval`: `x(y^{⊗k}) = k! ∑_{|M| = k} g(M) ∏_{i ∈ M} y_i`;
* `srSet_tNormSq`: `‖x‖² = k! ∑_{|M| = k} g(M)²`;
* `srMask_tEval` (`h : f + (k1 + k2) = k`): `(srMask δ k f k1 x)(y^{⊗k}) = f! k1! k2! ∑_{|M| = k} [SrClass δ M f k1 k2]
  g(M) ∏_{i ∈ M} y_i`;
* `srMask_tNormSq`: `‖srMask δ k f k1 x‖² = f! k1! k2! ∑_{|M| = k} [SrClass δ M f k1 k2] g(M)²`.

Proof plan.
* `srSet_tEval`, `srSet_tNormSq`: as `nu_tEval_walshT`/`nu_tNormSq_walshT` (NuWalshT): `unfold tEval`; summand
  `x w * ∏ y (w r) = if inj w then g (img w) * ∏_{i ∈ img w} y i else 0` (`hx w`, `split_ifs`, `prod_inj_word`,
  SpineCount); then `sum_inj_words`. Norm: `ite_pow`, `zero_pow two_ne_zero`.
* `srMask_tEval`: `unfold tEval`; summand `srMask δ k f k1 x w * ∏ y = if srMaskP δ k f k1 w then G (img w) else 0`
  with `G M = g M * ∏_{i ∈ M} y i` (`srMask_apply`; on the mask `w` is injective (first conjunct), so `hx w` and
  `prod_inj_word` apply); `srCanon_words δ h G`; `srTriple_sum`; `subst h` for the index `f + (k1 + k2) = k`.
* `srMask_tNormSq`: the same with `G M = g M ^ 2`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem srSet_tEval {k : ℕ} {x : (Fin k → ι) → ℝ} {g : Finset ι → ℝ} (hx : SetForm x g) (y : ι → ℝ) :
    tEval x y = (k.factorial : ℝ) * ∑ M ∈ (univ : Finset ι).powersetCard k, g M * ∏ i ∈ M, y i := by
  have hterm : ∀ w : Fin k → ι, x w * ∏ a, y (w a) =
      if Function.Injective w then g (univ.image w) * ∏ i ∈ univ.image w, y i else 0 := by
    intro w
    rw [hx w]
    split_ifs with hw
    · rw [prod_inj_word y hw]
    · simp
  unfold tEval
  rw [Finset.sum_congr rfl (fun w _ => hterm w)]
  exact (sum_inj_words k (fun S => g S * ∏ i ∈ S, y i)).trans rfl

theorem srSet_tNormSq {k : ℕ} {x : (Fin k → ι) → ℝ} {g : Finset ι → ℝ} (hx : SetForm x g) :
    tNormSq x = (k.factorial : ℝ) * ∑ M ∈ (univ : Finset ι).powersetCard k, g M ^ 2 := by
  have hterm : ∀ w : Fin k → ι, x w ^ 2 =
      if Function.Injective w then g (univ.image w) ^ 2 else 0 := by
    intro w
    rw [hx w]
    split_ifs <;> simp
  unfold tNormSq
  rw [Finset.sum_congr rfl (fun w _ => hterm w)]
  exact (sum_inj_words k (fun S => g S ^ 2)).trans rfl

open Classical in
theorem srMask_tEval (δ : Finset ι → SrDatum ι) {f k1 k2 k : ℕ} (h : f + (k1 + k2) = k)
    {x : (Fin k → ι) → ℝ} {g : Finset ι → ℝ} (hx : SetForm x g) (y : ι → ℝ) :
    tEval (srMask δ k f k1 x) y =
      (f.factorial : ℝ) * ((k1.factorial : ℝ) * (k2.factorial : ℝ)) *
        ∑ M ∈ (univ : Finset ι).powersetCard k,
          (if SrClass δ M f k1 k2 then g M * ∏ i ∈ M, y i else 0) := by
  have hterm : ∀ w : Fin k → ι,
      (if srMaskP δ k f k1 w then x w else 0) * ∏ a, y (w a) =
        if srMaskP δ k f k1 w then g (univ.image w) * ∏ i ∈ univ.image w, y i else 0 := by
    intro w
    by_cases hP : srMaskP δ k f k1 w
    · rw [if_pos hP, if_pos hP, hx w, if_pos hP.1, prod_inj_word y hP.1]
    · simp [hP]
  unfold tEval
  simp only [srMask_apply]
  rw [Finset.sum_congr rfl (fun w _ => hterm w)]
  rw [srCanon_words δ h (fun M => g M * ∏ i ∈ M, y i),
    srTriple_sum δ f k1 k2 (fun M => g M * ∏ i ∈ M, y i)]
  subst h
  rfl

open Classical in
theorem srMask_tNormSq (δ : Finset ι → SrDatum ι) {f k1 k2 k : ℕ} (h : f + (k1 + k2) = k)
    {x : (Fin k → ι) → ℝ} {g : Finset ι → ℝ} (hx : SetForm x g) :
    tNormSq (srMask δ k f k1 x) =
      (f.factorial : ℝ) * ((k1.factorial : ℝ) * (k2.factorial : ℝ)) *
        ∑ M ∈ (univ : Finset ι).powersetCard k, (if SrClass δ M f k1 k2 then g M ^ 2 else 0) := by
  have hterm : ∀ w : Fin k → ι,
      (if srMaskP δ k f k1 w then x w else 0) ^ 2 =
        if srMaskP δ k f k1 w then g (univ.image w) ^ 2 else 0 := by
    intro w
    by_cases hP : srMaskP δ k f k1 w
    · rw [if_pos hP, if_pos hP, hx w, if_pos hP.1]
    · simp [hP]
  unfold tNormSq
  simp only [srMask_apply]
  rw [Finset.sum_congr rfl (fun w _ => hterm w)]
  rw [srCanon_words δ h (fun M => g M ^ 2), srTriple_sum δ f k1 k2 (fun M => g M ^ 2)]
  subst h
  rfl

end GwExponent.Algebra
