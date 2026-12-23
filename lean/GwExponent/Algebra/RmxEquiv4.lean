-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RmxDefs

/-!
# Rmx: four-block coordinates around one cell (package 9)

Source: `RECMIX.md` sect. 3, Thm 2T proof step (i) (the four index groups of a cell `C = A_i ∩ B_j`). When the cells
are the common refinement of `A` and `B` (`(A, B)` injective), the cells split into `{c}`, the rest of `c`'s
`A`-part, the rest of `c`'s `B`-part, and the others; the coordinates of a tensor index split accordingly.

## Proof plan
* For `j ≠ c` at most one of `A j = A c`, `B j = B c` holds (`hAB`: both give `(A j, B j) = (A c, B c)`, so `j = c`).
* Forward map: `x ↦ (x c, fun j => x j.1, fun j => x j.1, fun j => x j.1)`.
  Inverse: `y ↦ fun j => if h : j = c then h ▸ y.1 else if h1 : A j = A c then y.2.1 ⟨j, h1, h⟩
  else if h2 : B j = B c then y.2.2.1 ⟨j, h2, h⟩ else y.2.2.2 ⟨j, h1, h2⟩` (use `cast`/`Eq.rec` with `h.symm`).
* `left_inv`: `funext j`, `split_ifs`, `subst`; `right_inv`: `Prod.ext` and `funext` on each block; in the `Z`
  block, `j.1 ≠ c` and `A j.1 = A c`; in the `W1` block, `A j.1 ≠ A c` by the first bullet; `simp [dif_neg, dif_pos]`.
  Alternative: `Equiv.ofBijective` (injectivity is easy: every `j` lies in one of the four blocks; surjectivity by
  the inverse above).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)]
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Inverse of the four-block split: the value at `c` comes from the first block, and each other index `j`
goes to the `Z` block (`A j = A c`), the `W` block (`B j = B c`), or the rest block, in that order. -/
private def rmxInv4 (A : ι → α) (B : ι → β) (c : ι)
    (y : V c × (∀ j : {j // A j = A c ∧ j ≠ c}, V j.1) × (∀ j : {j // B j = B c ∧ j ≠ c}, V j.1) ×
        (∀ j : {j // A j ≠ A c ∧ B j ≠ B c}, V j.1)) (j : ι) : V j :=
  if h : j = c then cast (congrArg V h.symm) y.1
  else if h1 : A j = A c then y.2.1 ⟨j, h1, h⟩
  else if h2 : B j = B c then y.2.2.1 ⟨j, h2, h⟩
  else y.2.2.2 ⟨j, h1, h2⟩

theorem rmx_equiv4 (A : ι → α) (B : ι → β) (hAB : Function.Injective fun j => (A j, B j)) (c : ι) :
    ∃ e : (∀ j, V j) ≃ V c × (∀ j : {j // A j = A c ∧ j ≠ c}, V j.1) × (∀ j : {j // B j = B c ∧ j ≠ c}, V j.1) ×
        (∀ j : {j // A j ≠ A c ∧ B j ≠ B c}, V j.1),
      ∀ x, e x = (x c, fun j : {j // A j = A c ∧ j ≠ c} => x j.1, fun j : {j // B j = B c ∧ j ≠ c} => x j.1,
        fun j : {j // A j ≠ A c ∧ B j ≠ B c} => x j.1) := by
  /- For `j ≠ c`, `A j = A c` and `B j = B c` cannot both hold (by `hAB`). -/
  have hnot : ∀ j, j ≠ c → A j = A c → B j ≠ B c := by
    intro j hj hA hB
    apply hj
    apply hAB
    simp only [Prod.mk.injEq]
    exact ⟨hA.trans rfl, hB.trans rfl⟩
  refine ⟨{ toFun := fun x => (x c, fun j => x j.1, fun j => x j.1, fun j => x j.1),
            invFun := rmxInv4 A B c,
            left_inv := ?_,
            right_inv := ?_ }, fun x => rfl⟩
  · intro x
    funext j
    unfold rmxInv4
    by_cases h : j = c
    · subst h
      simp
    · by_cases h1 : A j = A c
      · simp [h, h1]
      · by_cases h2 : B j = B c
        · simp [h, h1, h2]
        · simp [h, h1, h2]
  · rintro ⟨y0, y1, y2, y3⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [rmxInv4]
    · funext j
      have hj := j.2
      simp [rmxInv4, hj.2, hj.1]
    · funext j
      have hj := j.2
      have hA : ¬ A j.1 = A c := fun h => hnot j.1 hj.2 h hj.1
      simp [rmxInv4, hj.2, hj.1, hA]
    · funext j
      have hj := j.2
      have hjc : ¬ j.1 = c := fun h => hj.1 (by rw [h])
      simp [rmxInv4, hjc, hj.1, hj.2]

end GwExponent.Algebra
