-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkSignMom
import GwExponent.Algebra.SpkGram

/-!
# Sign sums: diagonal/off-diagonal split and the mean (package `SpkKhinMean`)

For `Y(x) = |∑_k ε_k u_k|²` (`ε_k = sgn x_k`):
  `Y = D + Z`, `D = ∑_k |u_k|²`, `Z = ∑_{k ≠ k'} ε_k ε_k' g(k,k')`, `E Z = 0`, hence `E Y = D`.

Source: SPIKE.md Lemma 0 (b) proof (`E Y = ∑ ‖u_i‖²`).

Proof plan.
1. `sign_comb_split`: `cnsq_real_comb u (fun k => sgn (x k))` (the cast `((sgn b : ℝ) : ℂ)` matches the statement);
   split each inner sum at `k' = k` (`Finset.sum_ite_eq`/`Finset.add_sum_erase`, or write
   `t = (if k = k' then t else 0) + (if k = k' then 0 else t)` and `Finset.sum_add_distrib`); on the diagonal
   `sgn b * sgn b = 1` and `gram_self`.
2. `expect_offdiag_zero`: linearity of `expect` over finite sums and constants (private helpers: unfold `expect`,
   `Finset.mul_sum`, `Finset.sum_comm`, `mul_left_comm`); each term with `k ≠ k'` is `gram * E[ε_k ε_k'] = 0`
   (`expect_null_sgn2`, `if_neg`).
3. `khin_mean`: step 1, linearity, `expect_null_one`, step 2.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {κ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype n]

/-- `sgn b * sgn b = 1`. -/
private lemma sgn_mul_self_km (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

/-- Row split: the diagonal term `k' = k` of the row sum is `|u_k|²`, the rest is off-diagonal. -/
private lemma row_split (u : κ → n → ℂ) (x : κ → Bool) (k : κ) :
    ∑ k', sgn (x k) * sgn (x k') * gram u k k' =
      cnsq (u k) + ∑ k', (if k = k' then 0 else sgn (x k) * sgn (x k') * gram u k k') := by
  calc ∑ k', sgn (x k) * sgn (x k') * gram u k k'
      = ∑ k', ((if k = k' then sgn (x k) * sgn (x k') * gram u k k' else 0) +
          (if k = k' then 0 else sgn (x k) * sgn (x k') * gram u k k')) :=
        Finset.sum_congr rfl fun k' _ => by
          by_cases h : k = k' <;> simp [h]
    _ = ∑ k', (if k = k' then sgn (x k) * sgn (x k') * gram u k k' else 0) +
          ∑ k', (if k = k' then 0 else sgn (x k) * sgn (x k') * gram u k k') :=
        Finset.sum_add_distrib
    _ = sgn (x k) * sgn (x k) * gram u k k +
          ∑ k', (if k = k' then 0 else sgn (x k) * sgn (x k') * gram u k k') := by
        simp
    _ = cnsq (u k) + ∑ k', (if k = k' then 0 else sgn (x k) * sgn (x k') * gram u k k') := by
        rw [sgn_mul_self_km, one_mul, gram_self]

/-- Expectation commutes with finite sums. -/
private lemma expect_sum_km {ι : Type*} [Fintype ι] (P : (κ → Bool) → ℝ) (f : ι → (κ → Bool) → ℝ) :
    expect P (fun x => ∑ i, f i x) = ∑ i, expect P (fun x => f i x) := by
  unfold GwExponent.Streaming.expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- Expectation is additive. -/
private lemma expect_add_km (P : (κ → Bool) → ℝ) (f g : (κ → Bool) → ℝ) :
    expect P (fun x => f x + g x) = expect P f + expect P g := by
  unfold GwExponent.Streaming.expect
  simp only [mul_add, Finset.sum_add_distrib]

/-- A constant factor passes through the expectation. -/
private lemma expect_const_mul_km (P : (κ → Bool) → ℝ) (c : ℝ) (f : (κ → Bool) → ℝ) :
    expect P (fun x => c * f x) = c * expect P f := by
  unfold GwExponent.Streaming.expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The expectation of a constant under the fair law is the constant. -/
private lemma expect_null_const_km (c : ℝ) : expect nullLaw (fun _ : κ → Bool => c) = c := by
  calc expect nullLaw (fun _ : κ → Bool => c) = c * expect nullLaw (fun _ : κ → Bool => (1 : ℝ)) := by
        unfold GwExponent.Streaming.expect
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = c := by rw [expect_null_one, mul_one]

theorem sign_comb_split (u : κ → n → ℂ) (x : κ → Bool) :
    cnsq (∑ k, (sgn (x k) : ℂ) • u k) =
      ∑ k, cnsq (u k) + ∑ k, ∑ k', (if k = k' then 0 else sgn (x k) * sgn (x k') * gram u k k') := by
  have h := cnsq_real_comb u (fun k => sgn (x k))
  rw [h]
  simp only [row_split, Finset.sum_add_distrib]

theorem expect_offdiag_zero (u : κ → n → ℂ) :
    expect nullLaw
      (fun x => ∑ k, ∑ k', (if k = k' then 0 else sgn (x k) * sgn (x k') * gram u k k')) = 0 := by
  have hterm : ∀ k k' : κ,
      expect nullLaw (fun x => if k = k' then (0 : ℝ) else sgn (x k) * sgn (x k') * gram u k k') = 0 := by
    intro k k'
    by_cases hkk : k = k'
    · simp [hkk, GwExponent.Streaming.expect]
    · have hfun : (fun x : κ → Bool => if k = k' then (0 : ℝ) else sgn (x k) * sgn (x k') * gram u k k')
          = fun x => gram u k k' * (sgn (x k) * sgn (x k')) := by
        funext x
        simp only [hkk, ite_false]
        ring
      rw [hfun, expect_const_mul_km, expect_null_sgn2]
      simp [hkk]
  rw [expect_sum_km]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [expect_sum_km]
  exact Finset.sum_eq_zero fun k' _ => hterm k k'

theorem khin_mean (u : κ → n → ℂ) :
    expect nullLaw (fun x => cnsq (∑ k, (sgn (x k) : ℂ) • u k)) = ∑ k, cnsq (u k) := by
  have hfun : (fun x : κ → Bool => cnsq (∑ k, (sgn (x k) : ℂ) • u k)) =
      fun x => (∑ k, cnsq (u k)) +
        ∑ k, ∑ k', (if k = k' then (0 : ℝ) else sgn (x k) * sgn (x k') * gram u k k') :=
    funext fun x => sign_comb_split u x
  rw [hfun, expect_add_km, expect_null_const_km, expect_offdiag_zero, add_zero]

end GwExponent.Algebra
