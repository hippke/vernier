-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RmxDefs

/-!
# Rmx: mode operators keep products along a partition (package 4)

Source: `RECMIX.md` sect. 3, Thm 2T proof step (ii)-(iii): `P_C` and `I - P_C` act on one factor only, so every
telescoping piece `phi_l` is again a product along `A` (this makes `Q_A` a colour-product sum along `A` with at most
`r` terms).

## Proof plan
* `rmxMode_prodAlong`: from `T = rmxProdAlong A φ` define
  `φ' p y := if h : A c = p then a (y ⟨c, h⟩) * ∑ v, a v * φ p (Function.update y ⟨c, h⟩ v) else φ p y`.
  For `x`, split `∏ p` as the factor `p = A c` times the rest (`Fintype.prod_eq_mul_prod_compl` or
  `Finset.prod_eq_mul_prod_diff_singleton`). For `p ≠ A c`, `(fun j : {j // A j = p} => update x c v j.1) =
  fun j => x j.1` (`Function.update_of_ne`, since `A j.1 = p ≠ A c` gives `j.1 ≠ c`), so those factors leave the
  sum over `v`. For `p = A c`: `(fun j => update x c v j.1) = update (fun j => x j.1) ⟨c, rfl⟩ v`
  (`funext j`; cases `j.1 = c` with `Subtype.ext`; `Function.update_apply`). `Finset.mul_sum`, `ring`.
* `rmxSubMode_prodAlong`: same with `φ' p y := if h : A c = p then φ p y - a (y ⟨c,h⟩) * ∑ v, ... else φ p y`.
* `rmxTele_prodAlong`: induction on `l`; `List.mem_cons`, `List.mem_map`; the two lemmas above.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Splitting the product along `A` at the part `A c` of a cell `c`. -/
private lemma prod_part_split (A : ι → α) (φ : ∀ p : α, (∀ j : {j // A j = p}, V j.1) → ℝ) (y : ∀ j, V j)
    (c : ι) :
    ∏ p, φ p (fun j => y j.1) = φ (A c) (fun j => y j.1) * ∏ p ∈ univ.erase (A c), φ p (fun j => y j.1) :=
  (Finset.mul_prod_erase univ _ (mem_univ (A c))).symm

/-- Off the part of `c`, updating cell `c` does not change the restriction. -/
private lemma restr_update_ne (A : ι → α) (c : ι) (x : ∀ j, V j) (v : V c) {p : α} (hp : p ≠ A c)
    (j : {j // A j = p}) : Function.update x c v j.1 = x j.1 := by
  apply Function.update_of_ne
  intro h
  apply hp
  rw [← j.2, h]

/-- On the part of `c`, updating cell `c` is updating the restriction at the subtype index `⟨c, rfl⟩`. -/
private lemma restr_update_self (A : ι → α) (c : ι) (x : ∀ j, V j) (v : V c) :
    (fun j : {j // A j = A c} => Function.update x c v j.1) =
      Function.update (fun j : {j // A j = A c} => x j.1) ⟨c, rfl⟩ v := by
  funext j
  by_cases hj : j = ⟨c, rfl⟩
  · subst hj
    simp
  · have hjc : j.1 ≠ c := fun h => hj (Subtype.ext h)
    rw [Function.update_of_ne hjc, Function.update_of_ne hj]

/-- The product along `A` with one cell updated, split at the part of `c`. -/
private lemma prod_update_part (A : ι → α) (φ : ∀ p : α, (∀ j : {j // A j = p}, V j.1) → ℝ) (x : ∀ j, V j)
    (c : ι) (v : V c) :
    ∏ p, φ p (fun j => Function.update x c v j.1) =
      φ (A c) (fun j => Function.update x c v j.1) * ∏ p ∈ univ.erase (A c), φ p (fun j => x j.1) := by
  rw [prod_part_split A φ (Function.update x c v) c]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  congr 1
  funext j
  exact restr_update_ne A c x v (Finset.ne_of_mem_erase hp) j

/-- The mode sum of a product along `A`, written with the part of `c` factored out. -/
private lemma mode_sum_eq (A : ι → α) (φ : ∀ p : α, (∀ j : {j // A j = p}, V j.1) → ℝ) (x : ∀ j, V j)
    (c : ι) (a : V c → ℝ) :
    a (x c) * ∑ v, a v * ∏ p, φ p (fun j => Function.update x c v j.1) =
      (a (x c) * ∑ v, a v * φ (A c) (Function.update (fun j : {j // A j = A c} => x j.1) ⟨c, rfl⟩ v)) *
        ∏ p ∈ univ.erase (A c), φ p (fun j => x j.1) := by
  have h1 : ∀ v : V c, a v * ∏ p, φ p (fun j => Function.update x c v j.1) =
      a v * φ (A c) (Function.update (fun j : {j // A j = A c} => x j.1) ⟨c, rfl⟩ v) *
        ∏ p ∈ univ.erase (A c), φ p (fun j => x j.1) := by
    intro v
    rw [prod_update_part A φ x c v, restr_update_self A c x v]
    ring
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ => by rw [h1 v]; ring

theorem rmxMode_prodAlong (A : ι → α) (c : ι) (a : V c → ℝ) (T : (∀ j, V j) → ℝ) (hT : RmxIsProdAlong A T) :
    RmxIsProdAlong A (rmxMode c a T) := by
  obtain ⟨φ, rfl⟩ := hT
  refine ⟨fun p y => if h : A c = p then a (y ⟨c, h⟩) * ∑ v, a v * φ p (Function.update y ⟨c, h⟩ v)
    else φ p y, ?_⟩
  funext x
  simp only [rmxMode, rmxProdAlong]
  rw [mode_sum_eq A φ x c a, ← Finset.mul_prod_erase univ _ (mem_univ (A c)), dif_pos (rfl : A c = A c)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [dif_neg (Ne.symm (Finset.ne_of_mem_erase hp))]

theorem rmxSubMode_prodAlong (A : ι → α) (c : ι) (a : V c → ℝ) (T : (∀ j, V j) → ℝ) (hT : RmxIsProdAlong A T) :
    RmxIsProdAlong A (T - rmxMode c a T) := by
  obtain ⟨φ, rfl⟩ := hT
  refine ⟨fun p y => if h : A c = p then φ p y - a (y ⟨c, h⟩) * ∑ v, a v * φ p (Function.update y ⟨c, h⟩ v)
    else φ p y, ?_⟩
  funext x
  simp only [Pi.sub_apply, rmxMode, rmxProdAlong]
  rw [mode_sum_eq A φ x c a, prod_part_split A φ x c, ← Finset.mul_prod_erase univ _ (mem_univ (A c)),
    dif_pos (rfl : A c = A c), sub_mul]
  congr 1
  · congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [dif_neg (Ne.symm (Finset.ne_of_mem_erase hp))]
  · congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [dif_neg (Ne.symm (Finset.ne_of_mem_erase hp))]

theorem rmxTele_prodAlong (A : ι → α) (a : ∀ c, V c → ℝ) (l : List ι) (T : (∀ j, V j) → ℝ)
    (hT : RmxIsProdAlong A T) : ∀ Q ∈ rmxTele a l T, RmxIsProdAlong A Q := by
  induction l with
  | nil => intro Q hQ; simp [rmxTele] at hQ
  | cons c l ih =>
    intro Q hQ
    simp only [rmxTele, List.mem_cons, List.mem_map] at hQ
    rcases hQ with rfl | ⟨Q', hQ', rfl⟩
    · exact rmxSubMode_prodAlong A c (a c) T hT
    · exact rmxMode_prodAlong A c (a c) Q' (ih Q' hQ')

end GwExponent.Algebra
