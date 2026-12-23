-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpreadCriteria

/-!
# Second and fourth moments of fair signs (package `SpkSignMom`)

Under `nullLaw` (independent fair signs `ε_i = sgn x_i`):
* `E 1 = 1`; `E[ε_i ε_j] = [i = j]`;
* for `i ≠ j`, `k ≠ l`: `E[ε_i ε_j ε_k ε_l] = [i = k ∧ j = l] + [i = l ∧ j = k]`.

Source: SPIKE.md Lemma 0 (b) proof ("Expanding the fourth moment").

Proof plan.
1. `expect_null_one`: `expect`, `mul_one`, `prodLaw_sum_one` (SpreadCriteria; `nullLaw = prodLaw 0`).
2. `expect_null_flip_zero`: `nullLaw x` is the constant `∏ (1/2)` (`nullLaw`, `prodLaw`, `zero_mul`, `add_zero`), so
   it is invariant under the flip `φ x = Function.update x a (!x a)`; `φ` is an involution
   (`Function.update_idem`, `Function.update_eq_self`, `Bool.not_not`), take `e := Function.Involutive.toPerm φ _`;
   `Equiv.sum_comp e` gives `S = ∑ P (φ x) f (φ x) = -S`, so `S = 0` (`linarith`).
3. `sgn_not` (private): `sgn (!b) = - sgn b` (`cases b <;> simp [sgn]`). Under the flip at `a`, `sgn (x i)` is
   unchanged for `i ≠ a` (`Function.update_of_ne`) and negated for `i = a` (`Function.update_self`).
4. `expect_null_sgn2`: `i = j`: `sgn b * sgn b = 1` (`cases b`), step 1. `i ≠ j`: step 2 with `a = i`.
5. `expect_null_sgn4`: if `{i, j} = {k, l}` as one of the two matchings, the integrand is `1` (squares) and the two
   indicators are `1, 0` or `0, 1` (they cannot both hold since `i ≠ j`); step 1. Otherwise some index occurs exactly
   once among `i, j, k, l`: `i ∉ {k, l}` → flip `i`; `i = k`, `j ≠ l` → flip `j` (`j ≠ i = k`, `j ≠ l`);
   `i = l`, `j ≠ k` → flip `j`; step 2 and step 3. Case split with `by_cases`, `simp` the indicators.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `sgn b * sgn b = 1`. -/
private lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

/-- `sgn (!b) = - sgn b`. -/
private lemma sgn_not (b : Bool) : sgn (!b) = - sgn b := by
  cases b <;> simp [sgn]

/-- The product of two squared signs is `1`. -/
private lemma sgn_quad (p q : Bool) : sgn p * sgn q * (sgn p * sgn q) = 1 := by
  calc sgn p * sgn q * (sgn p * sgn q) = (sgn p * sgn p) * (sgn q * sgn q) := by ring
    _ = 1 := by rw [sgn_mul_self, sgn_mul_self, mul_one]

omit [DecidableEq κ] in
/-- The fair law is a constant function of `x`, so it is invariant under coordinate flips. -/
private lemma nullLaw_eq_const (x y : κ → Bool) : nullLaw x = nullLaw y := by
  unfold nullLaw prodLaw
  simp

theorem expect_null_one : expect nullLaw (fun _ : κ → Bool => (1 : ℝ)) = 1 := by
  unfold GwExponent.Streaming.expect
  simp only [mul_one]
  exact prodLaw_sum_one (fun _ : κ => (0 : ℝ))

theorem expect_null_flip_zero (a : κ) (f : (κ → Bool) → ℝ)
    (hf : ∀ x, f (Function.update x a (!x a)) = - f x) : expect nullLaw f = 0 := by
  let φ : (κ → Bool) → (κ → Bool) := fun x => Function.update x a (!x a)
  have hinv : Function.Involutive φ := by
    intro x
    simp [φ, Function.update_idem]
  let e : Equiv.Perm (κ → Bool) := Function.Involutive.toPerm φ hinv
  have he : ∀ x, e x = φ x := fun x => rfl
  have hS : expect nullLaw f = ∑ x, nullLaw (e x) * f (e x) := by
    unfold GwExponent.Streaming.expect
    exact (Equiv.sum_comp e (fun x => nullLaw x * f x)).symm
  have h1 : ∀ x, nullLaw (e x) * f (e x) = - (nullLaw x * f x) := by
    intro x
    rw [nullLaw_eq_const (e x) x, he x]
    simp only [φ]
    rw [hf x]
    ring
  have hflip : ∑ x, nullLaw (e x) * f (e x) = - GwExponent.Streaming.expect nullLaw f := by
    simp only [h1, Finset.sum_neg_distrib]
    rfl
  linarith

theorem expect_null_sgn2 (i j : κ) :
    expect nullLaw (fun x => sgn (x i) * sgn (x j)) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · rw [if_pos hij, hij]
    have h : (fun x : κ → Bool => sgn (x j) * sgn (x j)) = fun _ => 1 := by
      funext x
      exact sgn_mul_self (x j)
    rw [h, expect_null_one]
  · rw [if_neg hij]
    have hji : j ≠ i := fun h => hij h.symm
    refine expect_null_flip_zero i _ (fun x => ?_)
    simp [Function.update_apply, sgn_not, hij, hji]

theorem expect_null_sgn4 (i j k l : κ) (hij : i ≠ j) (hkl : k ≠ l) :
    expect nullLaw (fun x => sgn (x i) * sgn (x j) * (sgn (x k) * sgn (x l))) =
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) := by
  by_cases h1 : i = k ∧ j = l
  · obtain ⟨hik, hjl⟩ := h1
    have hsq : (fun x : κ → Bool => sgn (x i) * sgn (x j) * (sgn (x k) * sgn (x l))) = fun _ => 1 := by
      funext x
      show sgn (x i) * sgn (x j) * (sgn (x k) * sgn (x l)) = 1
      rw [hik, hjl]
      exact sgn_quad (x k) (x l)
    have h2 : ¬ (i = l ∧ j = k) := fun h => hij (h.1.trans hjl.symm)
    rw [hsq, expect_null_one, if_pos (And.intro hik hjl), if_neg h2]
    norm_num
  by_cases h2 : i = l ∧ j = k
  · obtain ⟨hil, hjk⟩ := h2
    have hsq : (fun x : κ → Bool => sgn (x i) * sgn (x j) * (sgn (x k) * sgn (x l))) = fun _ => 1 := by
      funext x
      show sgn (x i) * sgn (x j) * (sgn (x k) * sgn (x l)) = 1
      rw [hil, hjk]
      linear_combination sgn_quad (x k) (x l)
    have h1' : ¬ (i = k ∧ j = l) := fun h => hkl (h.1.symm.trans hil)
    rw [hsq, expect_null_one, if_neg h1', if_pos (And.intro hil hjk)]
    norm_num
  rw [if_neg h1, if_neg h2, add_zero]
  by_cases hk : i = k
  · -- `i = k`: index `j` occurs exactly once, flip it
    have hjk : j ≠ k := fun h => hij (hk.trans h.symm)
    have hjl : j ≠ l := fun h => h1 ⟨hk, h⟩
    refine expect_null_flip_zero j _ (fun x => ?_)
    simp [Function.update_apply, sgn_not, hij, Ne.symm hij, hjk, Ne.symm hjk, hjl, Ne.symm hjl, hk]
  by_cases hl : i = l
  · -- `i = l`: index `j` occurs exactly once, flip it
    have hjl : j ≠ l := fun h => hij (hl.trans h.symm)
    have hjk : j ≠ k := fun h => h2 ⟨hl, h⟩
    refine expect_null_flip_zero j _ (fun x => ?_)
    simp [Function.update_apply, sgn_not, hij, Ne.symm hij, hjk, Ne.symm hjk, hjl, Ne.symm hjl, hk, Ne.symm hk, hl]
  · -- `i` occurs exactly once, flip it
    refine expect_null_flip_zero i _ (fun x => ?_)
    simp [Function.update_apply, sgn_not, hij, Ne.symm hij, hk, Ne.symm hk, hl, Ne.symm hl]

end GwExponent.Algebra
