-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkKhinMean

/-!
# Fourth moment of sign sums: `E Y² ≤ 3 (E Y)²` (package `SpkKhinFourth`)

With `Y = D + Z` as in `SpkKhinMean`: `E Z² = 2 ∑_{k ≠ k'} g(k,k')² ≤ 2 ∑_{k≠k'} |u_k|²|u_k'|² ≤ 2 D²`, so
`E Y² = D² + 2 D E Z + E Z² ≤ 3 D²` (Khintchine's inequality for `p = 4` with constant 3).

Source: SPIKE.md Lemma 0 (b) proof (`E Y² = (∑ ‖u_i‖²)² + 2 ∑_{i≠j} ⟨u_i, u_j⟩² ≤ 3 (E Y)²`).

Proof plan.
1. `expect_offdiag_sq`: expand the square of the double sum into a quadruple sum (`sq`, `Finset.sum_mul_sum`),
   linearity of `expect` (private helpers), and for `k ≠ k'`, `l ≠ l'` use `expect_null_sgn4 k k' l l'`; the
   terms with `k = k'` or `l = l'` vanish (`if_pos`, `zero_mul`, `mul_zero`). The quadruple sum of
   `g(k,k') g(l,l') ([k=l ∧ k'=l'] + [k=l' ∧ k'=l])` collapses (`Finset.sum_ite_eq`, `ite_and`) to
   `∑_{k≠k'} (g(k,k')² + g(k,k') g(k',k)) = 2 ∑_{k≠k'} g(k,k')²` (`gram_symm`).
2. `khin_fourth`: `Y² = D² + 2 D Z + Z²` pointwise (`sign_comb_split`, `ring`); linearity; `expect_null_one`,
   `expect_offdiag_zero`, step 1; then `g(k,k')² ≤ |u_k|²|u_k'|²` (`gram_sq_le`) and
   `∑_{k≠k'} |u_k|² |u_k'|² ≤ ∑_k ∑_k' |u_k|² |u_k'|² = D²` (`Finset.sum_le_sum`, `split_ifs`, `cnsq_nonneg`,
   `Finset.sum_mul_sum`); `nlinarith`/`linarith`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {κ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype n]

/-- The expectation of a finite sum is the sum of the expectations. -/
private lemma expect_sum_fin {ι : Type*} (s : Finset ι) (g : ι → (κ → Bool) → ℝ) :
    expect nullLaw (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, expect nullLaw (g i) := by
  unfold GwExponent.Streaming.expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- A constant factor comes out of the expectation. -/
private lemma expect_const_mul_fin (c : ℝ) (f : (κ → Bool) → ℝ) :
    expect nullLaw (fun x => c * f x) = c * expect nullLaw f := by
  unfold GwExponent.Streaming.expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The expectation is additive. -/
private lemma expect_add_fin (f g : (κ → Bool) → ℝ) :
    expect nullLaw (fun x => f x + g x) = expect nullLaw f + expect nullLaw g := by
  unfold GwExponent.Streaming.expect
  simp only [mul_add, Finset.sum_add_distrib]

/-- The expectation of a constant under the fair law is the constant. -/
private lemma expect_null_const (c : ℝ) : expect nullLaw (fun _ : κ → Bool => c) = c := by
  have h := expect_const_mul_fin (κ := κ) c (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h, expect_null_one, mul_one]

/-- Each off-diagonal coefficient `(if k = k' then 0 else g(k,k')²)` is at most `|u_k|² |u_k'|²`. -/
private lemma offdiag_sq_le_cnsq (u : κ → n → ℂ) (k k' : κ) :
    (if k = k' then 0 else gram u k k' ^ 2) ≤ cnsq (u k) * cnsq (u k') := by
  split_ifs
  · exact mul_nonneg (cnsq_nonneg _) (cnsq_nonneg _)
  · exact gram_sq_le u k k'

/-- The square of a double sum, expanded into a quadruple sum of products. -/
private lemma sq_double_sum (F : κ → κ → (κ → Bool) → ℝ) (x : κ → Bool) :
    (∑ k, ∑ k', F k k' x) ^ 2 = ∑ k, ∑ k', ∑ l, ∑ l', F k k' x * F l l' x := by
  rw [sq]
  simp only [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- The coefficient of `g(k,k') g(l,l')` in the off-diagonal square, for `k ≠ k'`, `l ≠ l'`. -/
private noncomputable def offdiagCoef (u : κ → n → ℂ) (k k' l l' : κ) : ℝ :=
  if k = k' then 0 else if l = l' then 0 else
    gram u k k' * gram u l l' *
      ((if k = l ∧ k' = l' then 1 else 0) + (if k = l' ∧ k' = l then 1 else 0))

/-- The expectation of one product of two off-diagonal terms is the coefficient `offdiagCoef`. -/
private lemma expect_offdiag_pair (u : κ → n → ℂ) (k k' l l' : κ) :
    expect nullLaw (fun x => (if k = k' then 0 else sgn (x k) * sgn (x k') * gram u k k') *
      (if l = l' then 0 else sgn (x l) * sgn (x l') * gram u l l')) = offdiagCoef u k k' l l' := by
  unfold offdiagCoef
  by_cases h1 : k = k'
  · simp [h1, GwExponent.Streaming.expect]
  by_cases h2 : l = l'
  · simp [h2, GwExponent.Streaming.expect]
  have hfun : (fun x : κ → Bool => (if k = k' then (0 : ℝ) else sgn (x k) * sgn (x k') * gram u k k') *
      (if l = l' then 0 else sgn (x l) * sgn (x l') * gram u l l')) =
      fun x => gram u k k' * gram u l l' * (sgn (x k) * sgn (x k') * (sgn (x l) * sgn (x l'))) := by
    funext x
    simp only [if_neg h1, if_neg h2]
    ring
  rw [hfun, expect_const_mul_fin, expect_null_sgn4 k k' l l' h1 h2, if_neg h1, if_neg h2]

/-- For fixed `k ≠ k'`, the sum of the coefficients over `l, l'` is `2 g(k,k')²`. -/
private lemma sum_offdiagCoef (u : κ → n → ℂ) (k k' : κ) (hkk : k ≠ k') :
    ∑ l, ∑ l', offdiagCoef u k k' l l' = 2 * gram u k k' ^ 2 := by
  have hterm : ∀ l l', offdiagCoef u k k' l l' = gram u k k' *
      (gram u l l' * (if k = l ∧ k' = l' then 1 else 0) +
        gram u l l' * (if k = l' ∧ k' = l then 1 else 0)) := by
    intro l l'
    unfold offdiagCoef
    rw [if_neg hkk]
    by_cases hl : l = l'
    · subst hl
      have h1 : ¬ (k = l ∧ k' = l) := fun h => hkk (h.1.trans h.2.symm)
      simp [h1]
    · rw [if_neg hl]
      ring
  simp only [hterm]
  simp [ite_and, mul_ite, Finset.sum_ite_eq, ← Finset.mul_sum,
    Finset.sum_add_distrib, gram_symm u k k']
  ring

theorem expect_offdiag_sq (u : κ → n → ℂ) :
    expect nullLaw
      (fun x => (∑ k, ∑ k', (if k = k' then 0 else sgn (x k) * sgn (x k') * gram u k k')) ^ 2) =
      2 * ∑ k, ∑ k', (if k = k' then 0 else gram u k k' ^ 2) := by
  set F : κ → κ → (κ → Bool) → ℝ :=
    fun k k' x => if k = k' then 0 else sgn (x k) * sgn (x k') * gram u k k' with hF
  have h1 : (fun x : κ → Bool => (∑ k, ∑ k', (if k = k' then 0 else sgn (x k) * sgn (x k') * gram u k k')) ^ 2)
      = fun x => ∑ k, ∑ k', ∑ l, ∑ l', F k k' x * F l l' x := by
    funext x
    exact sq_double_sum F x
  rw [h1]
  simp only [expect_sum_fin]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  refine (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ =>
    expect_offdiag_pair u k k' l l').trans ?_
  by_cases hkk : k = k'
  · subst hkk
    have h0 : ∀ l l', offdiagCoef u k k l l' = 0 := fun l l' => by
      unfold offdiagCoef
      simp
    simp [h0]
  · rw [if_neg hkk]
    exact sum_offdiagCoef u k k' hkk

theorem khin_fourth (u : κ → n → ℂ) :
    expect nullLaw (fun x => cnsq (∑ k, (sgn (x k) : ℂ) • u k) ^ 2) ≤ 3 * (∑ k, cnsq (u k)) ^ 2 := by
  set D : ℝ := ∑ k, cnsq (u k) with hD
  set Z : (κ → Bool) → ℝ :=
    fun x => ∑ k, ∑ k', (if k = k' then 0 else sgn (x k) * sgn (x k') * gram u k k') with hZ
  set S : ℝ := ∑ k, ∑ k', (if k = k' then 0 else gram u k k' ^ 2) with hS
  have hpt : (fun x : κ → Bool => cnsq (∑ k, (sgn (x k) : ℂ) • u k) ^ 2) =
      fun x => D ^ 2 + 2 * D * Z x + Z x ^ 2 := by
    funext x
    rw [hZ, hD, sign_comb_split]
    ring
  have hZ0 : expect nullLaw Z = 0 := expect_offdiag_zero u
  have hZ2 : expect nullLaw (fun x => Z x ^ 2) = 2 * S := expect_offdiag_sq u
  have hSle : S ≤ D ^ 2 := by
    have hsum : ∑ k, ∑ k', cnsq (u k) * cnsq (u k') = D ^ 2 := by
      rw [hD, sq, Finset.sum_mul_sum]
    calc S ≤ ∑ k, ∑ k', cnsq (u k) * cnsq (u k') :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => offdiag_sq_le_cnsq u k k'
      _ = D ^ 2 := hsum
  rw [hpt, expect_add_fin, expect_add_fin, expect_null_const, expect_const_mul_fin, hZ0, hZ2]
  nlinarith [hSle]

end GwExponent.Algebra
