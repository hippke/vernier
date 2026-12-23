-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXDefs

/-!
# Cumulants of a ±1 variable (package `SpXKappa`)

Source: SPINE2.md sect. 1 ("Cumulants of a +-1 variable") and sect. 8, target 1.
Statements: the recursion `kapP_succ`, the values `κ_{1,1} = 1`, `κ_{2,0} = 1`, `κ_{2,2} = -1`, `κ_{3,1} = -2`,
`κ_{3,3} = 2`, vanishing outside `e ≤ b`, `e ≡ b (mod 2)`, and the bound `∑_e |κ_{b,e}| ≤ 2^b b!` (which gives
SPINE2's `|κ_{b,e}| ≤ 2^b b!`).

Proof plan.
1. `kapVec_stable`: `i ≤ n → kapVec n i = kapVec i i`, by induction on `n` (unfold `kapVec`, `if_pos`, and for
   `i = n + 1` `if_neg`). Then `kapP_succ` by unfolding `kapP`, `kapVec (n+1) (n+1)` (`if_neg (by omega)`) and
   rewriting each `kapVec n (k+1)` with `kapVec_stable` (`k + 1 ≤ n` from `mem_range`).
2. Values: `kapP 1 = X` (`kapP_succ 0`, empty sum, `momP 1 = X`); `kapP 2 = 1 - X^2`; `kapP 3 = -2 X + 2 X^3`
   (`simp [kapP_succ, momP, Finset.sum_range_succ, Nat.choose]`, then `Polynomial.coeff` lemmas: `coeff_X_pow`,
   `coeff_one`, `coeff_X`, `coeff_sub`, `coeff_add`, `coeff_C_mul`). Use `ring_nf` on polynomials if needed.
3. `kapC_eq_zero_of_lt` (`b < e`): `natDegree (kapP b) ≤ b` by strong induction with `kapP_succ`
   (`natDegree_sub_le`, `natDegree_sum_le`, `natDegree_smul_le`, `natDegree_mul_le`, `momP` has degree `≤ 1`
   and `≤ (n - k) % 2`... simpler: `natDegree (momP m) ≤ m`), then `coeff_eq_zero_of_natDegree_lt`.
4. Parity (`kapC_parity`): prove by strong induction that `kapP b` is even/odd: `(kapP b).comp (-X) = (-1)^b kapP b`
   (`momP m` satisfies it with `(-1)^m`; products and sums preserve it, `C(n,k)`-terms have parity
   `(k+1) + (n-k) = n+1`). Then compare coefficients: `coeff (p.comp (-X)) e = (-1)^e coeff p e`.
5. `kapC_abs_sum_le`: let `A b = ∑_{e ≤ b} |κ_{b,e}|`. From `kapP_succ`, `A (n+1) ≤ 1 + ∑_{k<n} C(n,k) A (k+1)`
   (coefficient triangle inequality; `momP` has coefficient abs-sum `1`; abs-sum of a product `≤` product of
   abs-sums). Induction claim `A b ≤ 2^b b!` for `b ≥ 1`: `C(n,k) 2^(k+1) (k+1)! ≤ (n+1)! 2^(n+1) · 2^(-(n-k))/(n-k)!`
   and `∑_{i ≥ 1} 2^(-i)/i! ≤ 2/3`, so `A (n+1) ≤ 1 + (2/3) 2^(n+1) (n+1)! ≤ 2^(n+1) (n+1)!` as `2^(n+1)(n+1)! ≥ 4 ≥ 3`.
   Bound the geometric-factorial sum by `1/2 + 1/8 + ∑_{i≥3} 2^(-i)/6 ≤ 2/3`.
-/

open Finset Polynomial

namespace GwExponent.Algebra

/-! ### Helper lemmas -/

/-- `momP m` is `X` or `1`, so its degree is at most `1`. -/
private lemma momP_natDegree_le (m : ℕ) : (momP m).natDegree ≤ 1 := by
  unfold momP
  split_ifs
  · exact natDegree_X_le
  · simp

/-- `kapP 0 = 0`. -/
private lemma kapP_zero : kapP 0 = 0 := rfl

theorem kapVec_stable {n i : ℕ} (h : i ≤ n) : kapVec n i = kapVec i i := by
  have key : ∀ n i : ℕ, i ≤ n → kapVec n i = kapVec i i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      rfl
    | succ n ih =>
      intro i hi
      rcases Nat.lt_or_ge n i with h1 | h1
      · obtain rfl : i = n + 1 := by omega
        rfl
      · simp only [kapVec, if_pos h1]
        exact ih i h1
  exact key n i h

theorem kapP_succ (n : ℕ) :
    kapP (n + 1) = momP (n + 1) - ∑ k ∈ range n, ((n.choose k : ℕ) : ℝ) • (kapP (k + 1) * momP (n - k)) := by
  have hn : ¬ (n + 1 ≤ n) := by omega
  show kapVec (n + 1) (n + 1) = _
  simp only [kapVec]
  rw [if_neg hn]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [kapP, kapVec_stable (show k + 1 ≤ n by omega)]

/-- Parity class: the coefficients of `p` at indices of the wrong parity (not `r` mod 2) vanish. -/
private abbrev KapPar (r : ℕ) (p : Polynomial ℝ) : Prop := ∀ i : ℕ, i % 2 ≠ r % 2 → p.coeff i = 0

/-- `ℓ¹`-mass of the first `N` coefficients of `p`. -/
private abbrev KapL (p : Polynomial ℝ) (N : ℕ) : ℝ := ∑ e ∈ range N, |p.coeff e|

/-- A product of parity-`a` and parity-`c` polynomials has parity `a + c`. -/
private lemma kapPar_mul {a c : ℕ} {p q : Polynomial ℝ} (hp : KapPar a p) (hq : KapPar c q) :
    KapPar (a + c) (p * q) := by
  intro e he
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have hij' : ij.1 + ij.2 = e := HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : ij.1 % 2 = a % 2
  · have hj : ij.2 % 2 ≠ c % 2 := fun hj => he (by omega)
    rw [hq _ hj, mul_zero]
  · rw [hp _ hi, zero_mul]

/-- Parity can be transported along an equality of residues. -/
private lemma kapPar_mono {r s : ℕ} {p : Polynomial ℝ} (h : KapPar r p) (hrs : r % 2 = s % 2) :
    KapPar s p := fun i hi => h i (by omega)

/-- `momP m` has parity `m`. -/
private lemma kapPar_momP (m : ℕ) : KapPar m (momP m) := by
  intro i hi
  unfold momP
  split_ifs with h
  · rw [Polynomial.coeff_X]
    split_ifs with h2
    · exfalso; omega
    · rfl
  · rw [Polynomial.coeff_one]
    split_ifs with h2
    · exfalso; omega
    · rfl

/-- Parity is preserved by subtraction. -/
private lemma kapPar_sub {r : ℕ} {p q : Polynomial ℝ} (hp : KapPar r p) (hq : KapPar r q) :
    KapPar r (p - q) := fun i hi => by rw [Polynomial.coeff_sub, hp i hi, hq i hi, sub_zero]

/-- Parity is preserved by scalar multiplication. -/
private lemma kapPar_smul {r : ℕ} {p : Polynomial ℝ} (c : ℝ) (hp : KapPar r p) :
    KapPar r (c • p) := fun i hi => by rw [Polynomial.coeff_smul, hp i hi, smul_zero]

/-- Parity is preserved by finite sums. -/
private lemma kapPar_sum {r : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (h : ∀ j ∈ s, KapPar r (f j)) : KapPar r (∑ j ∈ s, f j) := fun i hi => by
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun j hj => h j hj i hi

/-- `ℓ¹`-mass is subadditive under subtraction. -/
private lemma kapL_sub (p q : Polynomial ℝ) (N : ℕ) : KapL (p - q) N ≤ KapL p N + KapL q N := by
  unfold KapL
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Polynomial.coeff_sub]
  exact abs_sub _ _

/-- `ℓ¹`-mass of a finite sum is at most the sum of the masses. -/
private lemma kapL_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (N : ℕ) :
    KapL (∑ j ∈ s, f j) N ≤ ∑ j ∈ s, KapL (f j) N := by
  unfold KapL
  simp only [Polynomial.finsetSum_coeff]
  calc ∑ e ∈ range N, |∑ j ∈ s, (f j).coeff e|
      ≤ ∑ e ∈ range N, ∑ j ∈ s, |(f j).coeff e| :=
        Finset.sum_le_sum fun e _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ s, ∑ e ∈ range N, |(f j).coeff e| := Finset.sum_comm

/-- Scaling by a nonnegative constant scales the `ℓ¹`-mass. -/
private lemma kapL_smul (c : ℝ) (hc : 0 ≤ c) (p : Polynomial ℝ) (N : ℕ) :
    KapL (c • p) N = c * KapL p N := by
  unfold KapL
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Polynomial.coeff_smul, smul_eq_mul, abs_mul, abs_of_nonneg hc]

/-- Multiplying by `momP m` (`X` or `1`) does not increase the `ℓ¹`-mass. -/
private lemma kapL_mul_momP (p : Polynomial ℝ) (m N : ℕ) : KapL (p * momP m) N ≤ KapL p N := by
  unfold momP
  split_ifs
  · cases N with
    | zero => simp [KapL]
    | succ N' =>
      unfold KapL
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_zero, abs_zero, add_zero]
      linarith [abs_nonneg (p.coeff N')]
  · simp

/-- `momP m` has `ℓ¹`-mass at most `1`. -/
private lemma kapL_momP_le (m N : ℕ) : KapL (momP m) N ≤ 1 := by
  unfold momP
  split_ifs
  · have h : ∀ e, |(X : Polynomial ℝ).coeff e| = if 1 = e then 1 else 0 := fun e => by
      rw [Polynomial.coeff_X]; split_ifs <;> first | (exfalso; omega) | simp
    unfold KapL
    simp only [h]
    rw [Finset.sum_ite_eq]
    split_ifs <;> norm_num
  · have h : ∀ e, |(1 : Polynomial ℝ).coeff e| = if 0 = e then 1 else 0 := fun e => by
      rw [Polynomial.coeff_one]; split_ifs <;> first | (exfalso; omega) | simp
    unfold KapL
    simp only [h]
    rw [Finset.sum_ite_eq]
    split_ifs <;> norm_num

/-- `2^i ≤ 2 · i!` for `i ≥ 1`. -/
private lemma two_pow_le_two_mul_factorial (i : ℕ) (hi : 1 ≤ i) : 2 ^ i ≤ 2 * i.factorial := by
  induction i, hi using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ]
    nlinarith [Nat.factorial_pos n]

/-- Natural-number form of the one-term bound: `C(k+i,k) 2^(k+1) (k+1)! 4^i ≤ 2 · 2^(k+i+1) (k+i+1)!`. -/
private lemma kap_pt (m k : ℕ) (hk : k ≤ m) :
    m.choose k * 2 ^ (k + 1) * (k + 1).factorial * 4 ^ (m - k) ≤ 2 * 2 ^ (m + 1) * (m + 1).factorial := by
  obtain ⟨i, rfl⟩ : ∃ i, m = k + i := ⟨m - k, by omega⟩
  rw [show k + i - k = i by omega]
  have hC : (k + i).choose k * k.factorial * i.factorial = (k + i).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + i by omega)
    rwa [show k + i - k = i by omega] at this
  have h4 : (4 : ℕ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  have h2 : (2 : ℕ) ^ (k + i + 1) = 2 ^ (k + 1) * 2 ^ i := by
    rw [← pow_add]; congr 1; omega
  have hpow : (2 : ℕ) ^ i ≤ 2 * i.factorial := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · exact two_pow_le_two_mul_factorial i hi
  have h5 : (k + 1) * 2 ^ i ≤ 2 * (k + i + 1) * i.factorial := by
    calc (k + 1) * 2 ^ i ≤ (k + 1) * (2 * i.factorial) := Nat.mul_le_mul_left _ hpow
      _ ≤ 2 * (k + i + 1) * i.factorial := by nlinarith [Nat.factorial_pos i]
  rw [Nat.factorial_succ k, Nat.factorial_succ (k + i), ← hC, h4, h2]
  calc (k + i).choose k * 2 ^ (k + 1) * ((k + 1) * k.factorial) * (2 ^ i * 2 ^ i)
      = ((k + i).choose k * k.factorial * 2 ^ (k + 1)) * ((k + 1) * 2 ^ i) * 2 ^ i := by ring
    _ ≤ ((k + i).choose k * k.factorial * 2 ^ (k + 1)) * (2 * (k + i + 1) * i.factorial) * 2 ^ i := by
        gcongr
    _ = 2 * (2 ^ (k + 1) * 2 ^ i) * ((k + i + 1) * ((k + i).choose k * k.factorial * i.factorial)) := by
        ring

/-- Real form of `kap_pt` with the geometric weight `(1/4)^(m-k)`. -/
private lemma kap_term (m k : ℕ) (hk : k ≤ m) :
    ((m.choose k : ℕ) : ℝ) * (2 ^ (k + 1) * ((k + 1).factorial : ℝ))
      ≤ 2 * 2 ^ (m + 1) * ((m + 1).factorial : ℝ) * (1 / 4 : ℝ) ^ (m - k) := by
  have hc : ((m.choose k * 2 ^ (k + 1) * (k + 1).factorial * 4 ^ (m - k) : ℕ) : ℝ)
      ≤ ((2 * 2 ^ (m + 1) * (m + 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast kap_pt m k hk
  push_cast at hc
  have h4 : (4 : ℝ) ^ (m - k) * (1 / 4 : ℝ) ^ (m - k) = 1 := by
    rw [← mul_pow]; norm_num
  calc ((m.choose k : ℕ) : ℝ) * (2 ^ (k + 1) * ((k + 1).factorial : ℝ))
      = (((m.choose k : ℕ) : ℝ) * 2 ^ (k + 1) * ((k + 1).factorial : ℝ) * 4 ^ (m - k))
          * (1 / 4 : ℝ) ^ (m - k) := by
        linear_combination (-(((m.choose k : ℕ) : ℝ) * (2 ^ (k + 1) * ((k + 1).factorial : ℝ)))) * h4
    _ ≤ (2 * 2 ^ (m + 1) * ((m + 1).factorial : ℝ)) * (1 / 4 : ℝ) ^ (m - k) :=
        mul_le_mul_of_nonneg_right hc (by positivity)

/-- The geometric partial sums: `∑_{j<m} (1/4)^(j+1) = 1/3 - (1/3)(1/4)^m`. -/
private lemma kap_geo_eq (m : ℕ) : ∑ j ∈ range m, (1 / 4 : ℝ) ^ (j + 1) = 1 / 3 - 1 / 3 * (1 / 4 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- `∑_{k<m} (1/4)^(m-k) ≤ 1/3`. -/
private lemma kap_geo (m : ℕ) : ∑ k ∈ range m, (1 / 4 : ℝ) ^ (m - k) ≤ 1 / 3 := by
  have h : ∑ k ∈ range m, (1 / 4 : ℝ) ^ (m - k) = ∑ j ∈ range m, (1 / 4 : ℝ) ^ (j + 1) := by
    calc ∑ k ∈ range m, (1 / 4 : ℝ) ^ (m - k)
        = ∑ k ∈ range m, (1 / 4 : ℝ) ^ (m - 1 - k + 1) :=
          Finset.sum_congr rfl fun k hk => by
            rw [Finset.mem_range] at hk
            congr 1
            omega
      _ = ∑ j ∈ range m, (1 / 4 : ℝ) ^ (j + 1) :=
          Finset.sum_range_reflect (fun j => (1 / 4 : ℝ) ^ (j + 1)) m
  rw [h, kap_geo_eq]
  have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := by positivity
  linarith

/-- Arithmetic core: `1 + ∑_{k<m} C(m,k) 2^(k+1) (k+1)! ≤ 2^(m+1) (m+1)!`. -/
private lemma kap_arith (m : ℕ) :
    1 + ∑ k ∈ range m, ((m.choose k : ℕ) : ℝ) * (2 ^ (k + 1) * ((k + 1).factorial : ℝ))
      ≤ 2 ^ (m + 1) * ((m + 1).factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num
  · have hX : 3 ≤ (2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) := by
      have h1 : (2 : ℕ) ^ 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1' : (2 : ℝ) ^ 2 ≤ 2 ^ (m + 1) := by exact_mod_cast h1
      have h2 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (m + 1)
      have h3 : (0 : ℝ) ≤ 2 ^ (m + 1) := by positivity
      nlinarith
    have hS : ∑ k ∈ range m, ((m.choose k : ℕ) : ℝ) * (2 ^ (k + 1) * ((k + 1).factorial : ℝ))
        ≤ ∑ k ∈ range m, 2 * 2 ^ (m + 1) * ((m + 1).factorial : ℝ) * (1 / 4 : ℝ) ^ (m - k) :=
      Finset.sum_le_sum fun k hk => kap_term m k (by rw [Finset.mem_range] at hk; omega)
    have hmul : ∑ k ∈ range m, 2 * 2 ^ (m + 1) * ((m + 1).factorial : ℝ) * (1 / 4 : ℝ) ^ (m - k)
        = 2 * 2 ^ (m + 1) * ((m + 1).factorial : ℝ) * ∑ k ∈ range m, (1 / 4 : ℝ) ^ (m - k) :=
      (Finset.mul_sum _ _ _).symm
    have hg : 2 * 2 ^ (m + 1) * ((m + 1).factorial : ℝ) * ∑ k ∈ range m, (1 / 4 : ℝ) ^ (m - k)
        ≤ 2 * 2 ^ (m + 1) * ((m + 1).factorial : ℝ) * (1 / 3) :=
      mul_le_mul_of_nonneg_left (kap_geo m) (by positivity)
    linarith

/-- The `ℓ¹`-mass bound for all `n`, with `N > n` (so that the full support is counted). -/
private lemma kapL_bound (n : ℕ) : ∀ N, n < N → KapL (kapP n) N ≤ 2 ^ n * (n.factorial : ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN
    rcases n with _ | m
    · simp [KapL, kapP_zero]
    · rw [kapP_succ m]
      refine (kapL_sub _ _ N).trans ?_
      have h2 := kapL_momP_le (m + 1) N
      have h3 : KapL (∑ k ∈ range m, ((m.choose k : ℕ) : ℝ) • (kapP (k + 1) * momP (m - k))) N
          ≤ ∑ k ∈ range m, ((m.choose k : ℕ) : ℝ) * (2 ^ (k + 1) * ((k + 1).factorial : ℝ)) := by
        refine (kapL_sum _ _ N).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [Finset.mem_range] at hk
        rw [kapL_smul _ (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          ((kapL_mul_momP _ _ _).trans (ih (k + 1) (by omega) N (by omega))) (Nat.cast_nonneg _)
      have h4 := kap_arith m
      linarith

/-- `κ_1 = X`. -/
private lemma kapP_one : kapP 1 = X := by
  show kapP (0 + 1) = _
  rw [kapP_succ 0]
  simp [momP]

/-- `κ_2 = 1 - X^2`. -/
private lemma kapP_two : kapP 2 = 1 - X ^ 2 := by
  show kapP (1 + 1) = _
  rw [kapP_succ 1]
  simp [momP, kapP_one, pow_two]

/-- `κ_3 = 2 X^3 - 2 X`. -/
private lemma kapP_three : kapP 3 = C 2 * X ^ 3 - C 2 * X := by
  show kapP (2 + 1) = _
  rw [kapP_succ 2]
  have hC2 : (C (2 : ℝ) : Polynomial ℝ) = 2 := map_ofNat C 2
  simp [Finset.sum_range_succ, Nat.choose, momP, kapP_one, kapP_two, Polynomial.smul_eq_C_mul, hC2] <;> ring

theorem kapC_values : kapC 1 1 = 1 ∧ kapC 1 0 = 0 ∧ kapC 2 0 = 1 ∧ kapC 2 2 = -1 ∧ kapC 3 1 = -2 ∧ kapC 3 3 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [kapC, kapP_one, kapP_two, kapP_three, Polynomial.coeff_X, Polynomial.coeff_one,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] <;> norm_num

/-- `κ_b` has parity `b`: `KapPar b (kapP b)`. -/
private lemma kapP_par (b : ℕ) : KapPar b (kapP b) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases b with _ | n
    · rw [kapP_zero]
      intro i _
      rw [Polynomial.coeff_zero]
    · rw [kapP_succ n]
      refine kapPar_sub (kapPar_momP (n + 1)) (kapPar_sum _ _ fun k hk => ?_)
      rw [Finset.mem_range] at hk
      refine kapPar_smul _ (kapPar_mono (kapPar_mul (ih (k + 1) (by omega)) (kapPar_momP (n - k))) ?_)
      omega

/-- `κ_b` has degree at most `b`. -/
private lemma kapP_natDegree (b : ℕ) : (kapP b).natDegree ≤ b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases b with _ | n
    · simp [kapP_zero]
    · rw [kapP_succ n]
      refine (natDegree_sub_le _ _).trans (max_le ((momP_natDegree_le _).trans (by omega)) ?_)
      refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      rw [Finset.mem_range] at hk
      refine (natDegree_smul_le _ _).trans (natDegree_mul_le.trans ?_)
      have h1 := ih (k + 1) (by omega)
      have h2 := momP_natDegree_le (n - k)
      omega

theorem kapC_eq_zero_of_lt {b e : ℕ} (h : b < e) : kapC b e = 0 := by
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (kapP_natDegree b) h)

theorem kapC_parity {b e : ℕ} (h : e % 2 ≠ b % 2) : kapC b e = 0 := by
  exact kapP_par b e h

theorem kapC_abs_sum_le {b : ℕ} (hb : 1 ≤ b) :
    ∑ e ∈ range (b + 1), |kapC b e| ≤ 2 ^ b * (b.factorial : ℝ) := by
  exact kapL_bound b (b + 1) (by omega)

theorem kapC_abs_le (b e : ℕ) : |kapC b e| ≤ 2 ^ b * (b.factorial : ℝ) := by
  rcases lt_or_ge b e with h | h
  · rw [kapC_eq_zero_of_lt h, abs_zero]
    positivity
  · have hs : |kapC b e| ≤ ∑ e' ∈ range (b + 1), |kapC b e'| :=
      Finset.single_le_sum (f := fun e' => |kapC b e'|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    exact le_trans hs (kapL_bound b (b + 1) (by omega))

end GwExponent.Algebra
