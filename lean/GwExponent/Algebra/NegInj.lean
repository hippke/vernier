-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwExponent.Algebra.Defs

/-!
# Part `Neg`, package 7: `x ↦ ∑ 3^l sgn(x_l)` is injective on the cube

Source: `FORMULA.md` sect. 4, Prop C1 ("c_l := 3^l, so x ↦ ⟨c, x⟩ is injective on the cube").
[num] brute force for n ≤ 9: 2^n distinct values.

Plan.
* `neg_pow3_bound`: induction on `n` with `Fin.sum_univ_castSucc`: `|S_{n+1}| ≤ |S_n| + 3^n · |d n| ≤ (3^n - 1) + 2 · 3^n = 3^(n+1) - 1`
  (`abs_add_le`, `abs_mul`, `abs_of_pos (pow_pos …)`); base case `n = 0`: sum is empty, `3^0 - 1 = 0`.
* `neg_pow3_zero`: induction on `n` (generalising `d`) with `Fin.sum_univ_castSucc`. Write `S = S' + 3^n d_last`. If `d_last ≠ 0` then
  `|d_last| = 2`, so `|S'| = 2 · 3^n > 3^n - 1`, contradicting `neg_pow3_bound` for `S'` (`|d l| ≤ 2` from the trichotomy).
  So `d_last = 0`, `S' = 0`, and the induction hypothesis gives `d ∘ castSucc = 0`; combine with `Fin.lastCases`.
* `neg_pow3_inj`: for `x, x'` with equal sums, `d l := sgn (x l) - sgn (x' l) ∈ {-2, 0, 2}` (`cases x l <;> cases x' l <;> simp [sgn]`),
  `∑ 3^l d l = 0` (`Finset.sum_sub_distrib`, `mul_sub`), so `d = 0` by `neg_pow3_zero`, hence `sgn (x l) = sgn (x' l)`, hence
  `x l = x' l` (`cases … <;> simp [sgn] <;> norm_num`), `funext`.
-/

open GwExponent.Streaming

namespace GwExponent.Algebra

/-- A number in `{-2, 0, 2}` has absolute value at most `2`. -/
private lemma negInj_abs_le_two (a : ℝ) (h : a = -2 ∨ a = 0 ∨ a = 2) : |a| ≤ 2 := by
  rcases h with rfl | rfl | rfl <;> norm_num

/-- The difference of two signs lies in `{-2, 0, 2}`. -/
private lemma negInj_sgn_sub (a b : Bool) :
    sgn a - sgn b = -2 ∨ sgn a - sgn b = 0 ∨ sgn a - sgn b = 2 := by
  cases a <;> cases b <;> norm_num [sgn]

/-- Equal signs come from equal Booleans. -/
private lemma negInj_sgn_inj (a b : Bool) (h : sgn a = sgn b) : a = b := by
  revert h
  cases a <;> cases b <;> norm_num [sgn]

theorem neg_pow3_bound (n : ℕ) (d : Fin n → ℝ) (hd : ∀ l, |d l| ≤ 2) :
    |∑ l : Fin n, (3 : ℝ) ^ (l : ℕ) * d l| ≤ 3 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun l => d (Fin.castSucc l)) (fun l => hd _)
    have hpos : (0 : ℝ) < 3 ^ n := pow_pos (by norm_num) n
    have h2 : |(3 : ℝ) ^ n * d (Fin.last n)| ≤ 2 * 3 ^ n := by
      rw [abs_mul, abs_of_pos hpos]
      have := hd (Fin.last n)
      nlinarith
    calc |∑ l : Fin n, (3 : ℝ) ^ (l : ℕ) * d (Fin.castSucc l) + (3 : ℝ) ^ n * d (Fin.last n)|
        ≤ |∑ l : Fin n, (3 : ℝ) ^ (l : ℕ) * d (Fin.castSucc l)|
            + |(3 : ℝ) ^ n * d (Fin.last n)| := abs_add_le _ _
      _ ≤ (3 ^ n - 1) + 2 * 3 ^ n := add_le_add h1 h2
      _ = 3 ^ (n + 1) - 1 := by ring

theorem neg_pow3_zero (n : ℕ) (d : Fin n → ℝ) (hd : ∀ l, d l = -2 ∨ d l = 0 ∨ d l = 2)
    (h : ∑ l : Fin n, (3 : ℝ) ^ (l : ℕ) * d l = 0) : ∀ l, d l = 0 := by
  induction n with
  | zero => intro l; exact l.elim0
  | succ n ih =>
    rw [Fin.sum_univ_castSucc] at h
    simp only [Fin.val_castSucc, Fin.val_last] at h
    have hpos : (0 : ℝ) < 3 ^ n := pow_pos (by norm_num) n
    rcases hd (Fin.last n) with hl | hl | hl
    · -- last digit -2: the first n digits would have to sum to 2 * 3^n, above the bound 3^n - 1
      exfalso
      have hb := neg_pow3_bound n (fun l => d (Fin.castSucc l))
        (fun l => negInj_abs_le_two _ (hd (Fin.castSucc l)))
      rw [abs_le] at hb
      rw [hl] at h
      linarith [hb.1, hb.2]
    · -- last digit 0: the first n digits sum to 0, so the induction hypothesis applies
      have hIH := ih (fun l => d (Fin.castSucc l)) (fun l => hd (Fin.castSucc l))
        (by rw [hl, mul_zero, add_zero] at h; exact h)
      intro l
      refine Fin.lastCases ?_ (fun i => hIH i) l
      exact hl
    · -- last digit 2: symmetric to the first case
      exfalso
      have hb := neg_pow3_bound n (fun l => d (Fin.castSucc l))
        (fun l => negInj_abs_le_two _ (hd (Fin.castSucc l)))
      rw [abs_le] at hb
      rw [hl] at h
      linarith [hb.1, hb.2]

theorem neg_pow3_inj (n : ℕ) :
    Function.Injective (fun x : Fin n → Bool => ∑ l : Fin n, (3 : ℝ) ^ (l : ℕ) * sgn (x l)) := by
  intro x x' hxx
  have hxx' : ∑ l : Fin n, (3 : ℝ) ^ (l : ℕ) * sgn (x l)
      = ∑ l : Fin n, (3 : ℝ) ^ (l : ℕ) * sgn (x' l) := hxx
  have hsum : ∑ l : Fin n, (3 : ℝ) ^ (l : ℕ) * (sgn (x l) - sgn (x' l)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hxx'
  have hz := neg_pow3_zero n (fun l => sgn (x l) - sgn (x' l))
    (fun l => negInj_sgn_sub (x l) (x' l)) hsum
  funext l
  have hl : sgn (x l) - sgn (x' l) = 0 := hz l
  exact negInj_sgn_inj _ _ (sub_eq_zero.mp hl)

end GwExponent.Algebra
