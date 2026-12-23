-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevDefs

/-!
# Section projection of a block-Tucker decomposition (pieces may be taken set-multilinear)

Source: LEVELSET.md Cor 4.4 ("the w_{k,i} are set-multilinear on block d"; implicit: pieces of a set-multilinear
`T` may be projected onto sections without changing `T` or the number of pieces). **Gap filled here:** the notes
assume the pieces are set-multilinear; for arbitrary pieces the projection is needed for the `j_t!` gain.

Statement (`lev_blk_proj`). If `BSetML χ T` and `IsBlockTucker T R p C`, then `IsBlockTucker T R p' C'` with
`p' t r := blkProj χ t.castSucc (p t r)` and `C' i := blkProj χ (Fin.last e) (C i)`; these are supported on
sections (`lev_blkProj_supp`).

Plan. Fix `w z`. Case all block words are sections: `blkProj` is the identity on them (`if_pos`), so the
right sides agree. Otherwise `T w z = 0` (`BSetML`, contrapositive) and every term of the new sum has a zero
factor: either some `p' t (i t) (w t) = 0` (`Finset.prod_eq_zero`) or `C' i z = 0` (`if_neg`), so the sum is `0`
(`Finset.sum_eq_zero`). `lev_blkProj_supp`: `if_neg`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lev_blkProj_supp {e b : ℕ} (χ : ι → Fin (e + 1) × Fin b) (t : Fin (e + 1))
    (a : (Fin b → ι) → ℝ) (v : Fin b → ι) (hv : ¬ BlkSec χ t v) : blkProj χ t a v = 0 := by
  unfold blkProj
  simp [hv]

/-- On a section word the projection is the identity. -/
private lemma blkProj_of_sec {e b : ℕ} (χ : ι → Fin (e + 1) × Fin b) (t : Fin (e + 1))
    (a : (Fin b → ι) → ℝ) (v : Fin b → ι) (hv : BlkSec χ t v) : blkProj χ t a v = a v := by
  unfold blkProj
  simp [hv]

theorem lev_blk_proj {e b R : ℕ} (χ : ι → Fin (e + 1) × Fin b)
    {T : (Fin e → Fin b → ι) → (Fin b → ι) → ℝ} (hT : BSetML χ T)
    {p : Fin e → Fin R → (Fin b → ι) → ℝ} {C : (Fin e → Fin R) → (Fin b → ι) → ℝ}
    (hTk : IsBlockTucker T R p C) :
    IsBlockTucker T R (fun t r => blkProj χ t.castSucc (p t r)) (fun i => blkProj χ (Fin.last e) (C i)) := by
  intro w z
  by_cases hs : (∀ t : Fin e, BlkSec χ t.castSucc (w t)) ∧ BlkSec χ (Fin.last e) z
  · -- all block words are sections: the projections are the identity on them
    have hC : ∀ i, blkProj χ (Fin.last e) (C i) z = C i z := fun i =>
      blkProj_of_sec χ _ _ _ hs.2
    have hP : ∀ t r, blkProj χ t.castSucc (p t r) (w t) = p t r (w t) := fun t r =>
      blkProj_of_sec χ _ _ _ (hs.1 t)
    simp only [hC, hP]
    exact hTk w z
  · -- otherwise `T w z = 0` and every term of the new sum vanishes
    have h0 : T w z = 0 := by
      by_contra hne
      exact hs (hT w z hne)
    rw [h0]
    symm
    apply Finset.sum_eq_zero
    intro i _
    dsimp only
    by_cases hA : ∀ t : Fin e, BlkSec χ t.castSucc (w t)
    · have hB : ¬ BlkSec χ (Fin.last e) z := fun hB => hs ⟨hA, hB⟩
      have hC : blkProj χ (Fin.last e) (C i) z = 0 := lev_blkProj_supp χ _ _ _ hB
      rw [hC, mul_zero]
    · obtain ⟨t, ht⟩ := not_forall.mp hA
      have hP : blkProj χ t.castSucc (p t (i t)) (w t) = 0 :=
        lev_blkProj_supp χ _ _ _ ht
      have hprod : ∏ t', blkProj χ t'.castSucc (p t' (i t')) (w t') = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) hP
      rw [hprod, zero_mul]

end GwExponent.Algebra
