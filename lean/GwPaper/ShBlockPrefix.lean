-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShBlockOrd
import GwPaper.ShInstPrefix

/-!
# ShBlockPrefix: the block read order is predictable for every program


Statement `bord_prefix`: for `0 < r` and every program `p` over `B × Fin r`,
`OrdPrefix p (blockOrd B r C hC)`, i.e. if `x'` agrees with `x` on the first `k` positions of
`bord r (used p x)`, the first `k + 1` positions of `bord r (used p x')` and `bord r (used p x)`
coincide.

## Proof plan
`unfold OrdPrefix blockOrd` (the `ord` field is `bord r`, `dsimp only`). Fix `x x' k h`,
put `i := k / r`, `U = used p x`, `U' = used p x'`, `P = lpad (instsOf U)`, `P' = lpad (instsOf U')`.
1. `hri : r * i ≤ k` (`Nat.mul_div_le k r`), `hk1 : k + 1 ≤ r * (i + 1)` (`Nat.lt_mul_div_succ k hr`
   or `Nat.div_add_mod` + `Nat.mod_lt`).
2. Agreement on instants: for `s` with `s.1 ∈ P.take i`, `s ∈ (P.take i).flatMap (blockOf r)`
   (`mem_flatMap_block`) `= (bord r U).take (r * i)` (`take_flatMap_block`, `bord` unfolded)
   `⊆ (bord r U).take k` (`(List.take_prefix_take_left …)` / `List.take_subset_take_left`
   style lemma for `r * i ≤ k`, or `List.take_take` + `List.take_subset`); apply `h`.
3. `inst_prefix p x x' i (step 2)` : `P'.take (i+1) = P.take (i+1)`.
4. `(bord r U').take (r * (i+1)) = (bord r U).take (r * (i+1))` by `take_flatMap_block` twice and 3.
5. Take `k + 1` of both sides: `List.take_take` (`(l.take m).take n = l.take (min n m)`) with
   `min (k+1) (r*(i+1)) = k+1` (`hk1`), i.e. `congrArg (List.take (k+1))` of 4 then simplify.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

variable {B : Type} [DecidableEq B] [Fintype B] {r : ℕ}

theorem bord_prefix (hr : 0 < r) {C : ℕ} (hC : r * Fintype.card B = C) (p : Prog (B × Fin r)) :
    OrdPrefix p (blockOrd B r C hC) := by
  unfold OrdPrefix blockOrd
  dsimp only
  intro x x' k h
  unfold bord at h ⊢
  have hdm := Nat.div_add_mod k r
  have hml := Nat.mod_lt k hr
  generalize k / r = i at hdm
  have hri : r * i ≤ k := by omega
  have hk1 : k + 1 ≤ r * (i + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hinst : ∀ s : B × Fin r, s.1 ∈ (lpad (instsOf (used p x))).take i → x' s = x s := by
    intro s hs
    apply h
    have hmem : s ∈ ((lpad (instsOf (used p x))).take i).flatMap (blockOf r) :=
      (mem_flatMap_block _ _).2 hs
    rw [← take_flatMap_block] at hmem
    exact List.take_subset_take_left _ hri hmem
  have h3 := inst_prefix p x x' i hinst
  have h4 : ((lpad (instsOf (used p x'))).flatMap (blockOf r)).take (r * (i + 1)) =
      ((lpad (instsOf (used p x))).flatMap (blockOf r)).take (r * (i + 1)) := by
    rw [take_flatMap_block, take_flatMap_block, h3]
  have h5 := congrArg (List.take (k + 1)) h4
  rw [List.take_take, List.take_take, min_eq_left hk1] at h5
  exact h5

end GwPaper.Sg
