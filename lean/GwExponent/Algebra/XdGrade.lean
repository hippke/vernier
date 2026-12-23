-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdDefs

/-!
# Xd: a diagonal family of vectors is linearly independent (package `XdGrade`)

Source: MSR.md sect. 3, Lemma 3.1 (a) ("nonzero homogeneous vectors of distinct weights are linearly independent"),
in the evaluation form used for Sr's word spaces (same argument as `dbar_grade_card_le`, DbarGrade, over `ℝ`).

Statement (`xd_grade_card_le`). Let `U ≤ (Fin k → ι) → ℝ`, `B` a finite index set, `v x ∈ U` and words `w x`
(`x ∈ B`) with `v x (w x) ≠ 0` and `v x' (w x) = 0` for `x ≠ x'` in `B`. Then `|B| ≤ dim U`.

Proof plan (about 50 lines).
* The family `fun x : B => (⟨v x, hv x x.2⟩ : U)` is linearly independent: `Fintype.linearIndependent_iff`; given
  `∑ c x • v x = 0`, evaluate at `w i` (`congrFun` after `Submodule.coe_sum`/`Subtype.ext_iff`), `Finset.sum_eq_single i`
  kills the other terms by `ho`, and `v i (w i) ≠ 0` gives `c i = 0`.
* `LinearIndependent.fintype_card_le_finrank` gives `Fintype.card B ≤ finrank ℝ U`; `Fintype.card_coe`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem xd_grade_card_le {k : ℕ} (U : Submodule ℝ ((Fin k → ι) → ℝ)) {β : Type*} [DecidableEq β]
    (B : Finset β) (v : β → (Fin k → ι) → ℝ) (w : β → Fin k → ι)
    (hv : ∀ x ∈ B, v x ∈ U) (hd : ∀ x ∈ B, v x (w x) ≠ 0)
    (ho : ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' → v x' (w x) = 0) :
    B.card ≤ Module.finrank ℝ U := by
  classical
  -- the family of the vectors `v x`, `x ∈ B`, is linearly independent (evaluate at the witnesses)
  have hli : LinearIndependent ℝ (fun x : B => (⟨v x.1, hv x.1 x.2⟩ : U)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i0
    have hsum : ∑ x : B, g x • v x.1 = 0 := by
      have h := congrArg Subtype.val hg
      simpa [Submodule.coe_sum] using h
    have heval := congrFun hsum (w i0.1)
    rw [Finset.sum_apply, Finset.sum_eq_single i0] at heval
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
      exact (mul_eq_zero.mp heval).resolve_right (hd i0.1 i0.2)
    · intro j _ hji
      have hne : i0.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [ho i0.1 i0.2 j.1 j.2 hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  have hcard := hli.fintype_card_le_finrank
  simpa [Fintype.card_coe] using hcard

end GwExponent.Algebra
