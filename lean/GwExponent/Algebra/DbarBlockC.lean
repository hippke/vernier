-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarGraph

/-!
# Dbar: the weight of the complementary part

Statement (`dbarBlock_sdiff`): the weight of `graph σ \ A` is the complement (in rows and in columns) of the
weight of `graph σ ∩ A`. (Every row and every column carries exactly one letter of `graph σ`.)
This is why the flattening is block diagonal for the grading `w(a, c) = (e_a, e'_c)` (MSR Thm D proof).

Proof plan (about 60 lines). `Prod.ext`; two `Finset.ext`.
* Rows: `a ∈ (graph σ \ A).image fst ↔ (a, σ⁻¹ a) ∉ A ↔ a ∉ (graph σ ∩ A).image fst`, using `mem_dbarGraph`:
  the only letter of `graph σ` in row `a` is `(a, σ⁻¹ a)` (`Equiv.Perm.apply_inv_self`, `Equiv.Perm.inv_apply_self`).
* Columns: the only letter in column `c` is `(σ c, c)`; same argument.
* `simp only [dbarBlock, mem_image, mem_sdiff, mem_inter, mem_univ, true_and]` and `constructor` in each case.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- The only letter of `dbarGraph σ` in row `a` is `(a, σ.symm a)`. -/
private lemma dbarGraph_row_eq {σ : Equiv.Perm (Fin j)} {l : DLet j} (hl : l ∈ dbarGraph σ)
    (a : Fin j) (h : l.1 = a) : l = (a, σ.symm a) := by
  rw [mem_dbarGraph] at hl
  refine Prod.ext h ?_
  rw [← h, hl, Equiv.symm_apply_apply]

/-- The letter `(a, σ.symm a)` lies in `dbarGraph σ`. -/
private lemma dbarGraph_row_mem (σ : Equiv.Perm (Fin j)) (a : Fin j) :
    (a, σ.symm a) ∈ dbarGraph σ := by
  rw [mem_dbarGraph]
  simp

/-- The only letter of `dbarGraph σ` in column `c` is `(σ c, c)`. -/
private lemma dbarGraph_col_eq {σ : Equiv.Perm (Fin j)} {l : DLet j} (hl : l ∈ dbarGraph σ)
    (c : Fin j) (h : l.2 = c) : l = (σ c, c) := by
  rw [mem_dbarGraph] at hl
  refine Prod.ext ?_ h
  rw [← h]
  exact hl

/-- The letter `(σ c, c)` lies in `dbarGraph σ`. -/
private lemma dbarGraph_col_mem (σ : Equiv.Perm (Fin j)) (c : Fin j) :
    (σ c, c) ∈ dbarGraph σ := by
  rw [mem_dbarGraph]

theorem dbarBlock_sdiff (A : Finset (DLet j)) (σ : Equiv.Perm (Fin j)) :
    dbarBlock (dbarGraph σ \ A) =
      (univ \ (dbarBlock (dbarGraph σ ∩ A)).1, univ \ (dbarBlock (dbarGraph σ ∩ A)).2) := by
  refine Prod.ext ?_ ?_
  · ext a
    simp only [dbarBlock, mem_image, mem_sdiff, mem_inter, mem_univ, true_and]
    constructor
    · rintro ⟨l, ⟨hl, hlA⟩, hla⟩ ⟨m, ⟨hm, hmA⟩, hma⟩
      have e1 := dbarGraph_row_eq hl a hla
      have e2 := dbarGraph_row_eq hm a hma
      apply hlA
      rw [e1, ← e2]
      exact hmA
    · intro h
      refine ⟨(a, σ.symm a), ⟨dbarGraph_row_mem σ a, ?_⟩, rfl⟩
      intro hA
      exact h ⟨(a, σ.symm a), ⟨dbarGraph_row_mem σ a, hA⟩, rfl⟩
  · ext c
    simp only [dbarBlock, mem_image, mem_sdiff, mem_inter, mem_univ, true_and]
    constructor
    · rintro ⟨l, ⟨hl, hlA⟩, hlc⟩ ⟨m, ⟨hm, hmA⟩, hmc⟩
      have e1 := dbarGraph_col_eq hl c hlc
      have e2 := dbarGraph_col_eq hm c hmc
      apply hlA
      rw [e1, ← e2]
      exact hmA
    · intro h
      refine ⟨(σ c, c), ⟨dbarGraph_col_mem σ c, ?_⟩, rfl⟩
      intro hA
      exact h ⟨(σ c, c), ⟨dbarGraph_col_mem σ c, hA⟩, rfl⟩

end GwExponent.Algebra
