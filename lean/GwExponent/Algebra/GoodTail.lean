-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Tail of the transfer-matrix series on good labels (package `GoodTail`)

If `‖M x‖ ≤ Λ ‖x‖` (`Λ ≥ 1`), `‖M⁸ x‖ ≤ η ‖x‖` (`0 ≤ η ≤ 1/2`) and `‖ω‖ ≤ 1`, then for all `s ≤ J`
  `∑_{s ≤ j < J} |ω ⬝ M^j γ| ≤ 16 Λ⁷ η^{⌊s/8⌋} ‖γ‖`.

Source: LOWER.md Thm 2.1 proof ("at most 16 (k0 h)^7 L^(-b floor(s/8)) ||g'||"); ORDERED.md sect. 2.

Proof plan.
1. `nsq_mulVec_le_frob`: Cauchy-Schwarz per row (`Finset.sum_mul_sq_le_sq_mul_sq`).
2. `|ω ⬝ x| ≤ √(nsq ω) √(nsq x)` (`Finset.inner_mul_le_norm_mul_norm` / `Real.sqrt` monotonicity).
3. For `j = 8q + t`, `t < 8`: `nsq (M^j γ) ≤ Λ^{2t} η^{2q} nsq γ` (induction, `pow_add`, `pow_mul`,
   `Matrix.mulVec_mulVec`), so `|ω ⬝ M^j γ| ≤ Λ⁷ η^q ‖γ‖` (`Λ ≥ 1`).
4. Sum: `∑_{j ∈ [s, J)} ≤ 8 Λ⁷ ∑_{q ≥ ⌊s/8⌋} η^q ‖γ‖ ≤ 8 Λ⁷ η^{⌊s/8⌋}/(1 - η) ‖γ‖ ≤ 16 Λ⁷ η^{⌊s/8⌋} ‖γ‖`
   (`Nat.div_add_mod`, group `j` by `j / 8` with `Finset.sum_fiberwise_of_maps_to`, `geom_sum_le`-type bound
   `∑_{q<Q} η^q ≤ 1/(1-η)`).
-/

open Finset

namespace GwExponent.Algebra

variable {r : ℕ}

/-- Row-wise Cauchy-Schwarz: `‖A x‖² ≤ ‖A‖_F² ‖x‖²`. -/
theorem nsq_mulVec_le_frob (A : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) :
    nsq (A.mulVec x) ≤ frob A * nsq x := by
  unfold nsq frob
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (A a) x
  simpa [Matrix.mulVec, dotProduct] using h

/-- Powers of a `Λ`-bounded matrix: `‖M^t x‖² ≤ Λ^(2t) ‖x‖²`. -/
private theorem nsq_pow_mulVec_le {M : Matrix (Fin r) (Fin r) ℝ} {Λ : ℝ}
    (hM : ∀ x, nsq (M.mulVec x) ≤ Λ ^ 2 * nsq x) (t : ℕ) (x : Fin r → ℝ) :
    nsq ((M ^ t).mulVec x) ≤ Λ ^ (2 * t) * nsq x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [pow_succ' M t, ← Matrix.mulVec_mulVec]
    calc nsq (M.mulVec ((M ^ t).mulVec x)) ≤ Λ ^ 2 * nsq ((M ^ t).mulVec x) := hM _
      _ ≤ Λ ^ 2 * (Λ ^ (2 * t) * nsq x) := mul_le_mul_of_nonneg_left (ih x) (sq_nonneg Λ)
      _ = Λ ^ (2 * (t + 1)) * nsq x := by ring

/-- Blocks of eight: `‖(M⁸)^q x‖² ≤ η^(2q) ‖x‖²`. -/
private theorem nsq_pow8_pow_mulVec_le {M : Matrix (Fin r) (Fin r) ℝ} {η : ℝ}
    (hM8 : ∀ x, nsq ((M ^ 8).mulVec x) ≤ η ^ 2 * nsq x) (q : ℕ) (x : Fin r → ℝ) :
    nsq (((M ^ 8) ^ q).mulVec x) ≤ η ^ (2 * q) * nsq x := by
  induction q generalizing x with
  | zero => simp
  | succ q ih =>
    rw [pow_succ' (M ^ 8) q, ← Matrix.mulVec_mulVec]
    calc nsq ((M ^ 8).mulVec (((M ^ 8) ^ q).mulVec x)) ≤ η ^ 2 * nsq (((M ^ 8) ^ q).mulVec x) := hM8 _
      _ ≤ η ^ 2 * (η ^ (2 * q) * nsq x) := mul_le_mul_of_nonneg_left (ih x) (sq_nonneg η)
      _ = η ^ (2 * (q + 1)) * nsq x := by ring

/-- One term: `|ω ⬝ M^j γ| ≤ Λ⁷ η^(⌊j/8⌋) ‖γ‖`. -/
private theorem abs_dot_pow_le {M : Matrix (Fin r) (Fin r) ℝ} {Λ η : ℝ} (hΛ : 1 ≤ Λ) (hη0 : 0 ≤ η)
    (hM : ∀ x, nsq (M.mulVec x) ≤ Λ ^ 2 * nsq x)
    (hM8 : ∀ x, nsq ((M ^ 8).mulVec x) ≤ η ^ 2 * nsq x) (ω γ : Fin r → ℝ) (hω : nsq ω ≤ 1) (j : ℕ) :
    |ω ⬝ᵥ (M ^ j).mulVec γ| ≤ Λ ^ 7 * η ^ (j / 8) * Real.sqrt (nsq γ) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hdecomp : M ^ j = M ^ (j % 8) * (M ^ 8) ^ (j / 8) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hvec : (M ^ j).mulVec γ = (M ^ (j % 8)).mulVec (((M ^ 8) ^ (j / 8)).mulVec γ) := by
    rw [hdecomp, Matrix.mulVec_mulVec]
  have hw := nsq_pow8_pow_mulVec_le hM8 (j / 8) γ
  have ht := nsq_pow_mulVec_le hM (j % 8) (((M ^ 8) ^ (j / 8)).mulVec γ)
  have hsq : nsq ((M ^ j).mulVec γ) ≤ Λ ^ (2 * (j % 8)) * (η ^ (2 * (j / 8)) * nsq γ) := by
    rw [hvec]
    calc _ ≤ Λ ^ (2 * (j % 8)) * nsq (((M ^ 8) ^ (j / 8)).mulVec γ) := ht
      _ ≤ Λ ^ (2 * (j % 8)) * (η ^ (2 * (j / 8)) * nsq γ) :=
          mul_le_mul_of_nonneg_left hw (pow_nonneg hΛ0 _)
  have hdot : (ω ⬝ᵥ (M ^ j).mulVec γ) ^ 2 ≤ nsq ((M ^ j).mulVec γ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ ω ((M ^ j).mulVec γ)
    unfold nsq
    have hnn : 0 ≤ ∑ a, ((M ^ j).mulVec γ a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    unfold nsq at hω
    calc (ω ⬝ᵥ (M ^ j).mulVec γ) ^ 2 ≤ (∑ a, ω a ^ 2) * ∑ a, ((M ^ j).mulVec γ a) ^ 2 := by
          simpa [dotProduct] using h
      _ ≤ 1 * ∑ a, ((M ^ j).mulVec γ a) ^ 2 := mul_le_mul_of_nonneg_right hω hnn
      _ = ∑ a, ((M ^ j).mulVec γ a) ^ 2 := one_mul _
  have key : (ω ⬝ᵥ (M ^ j).mulVec γ) ^ 2 ≤ (Λ ^ (j % 8) * η ^ (j / 8)) ^ 2 * nsq γ := by
    calc _ ≤ nsq ((M ^ j).mulVec γ) := hdot
      _ ≤ Λ ^ (2 * (j % 8)) * (η ^ (2 * (j / 8)) * nsq γ) := hsq
      _ = (Λ ^ (j % 8) * η ^ (j / 8)) ^ 2 * nsq γ := by ring
  have hpos : 0 ≤ Λ ^ (j % 8) * η ^ (j / 8) :=
    mul_nonneg (pow_nonneg hΛ0 _) (pow_nonneg hη0 _)
  have hpow : Λ ^ (j % 8) ≤ Λ ^ 7 := pow_le_pow_right₀ hΛ (by omega)
  calc |ω ⬝ᵥ (M ^ j).mulVec γ|
      = Real.sqrt ((ω ⬝ᵥ (M ^ j).mulVec γ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((Λ ^ (j % 8) * η ^ (j / 8)) ^ 2 * nsq γ) := Real.sqrt_le_sqrt key
    _ = Λ ^ (j % 8) * η ^ (j / 8) * Real.sqrt (nsq γ) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos]
    _ ≤ Λ ^ 7 * η ^ (j / 8) * Real.sqrt (nsq γ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (pow_nonneg hη0 _))
            (Real.sqrt_nonneg _)

/-- Block sums: `∑_{k<8n} η^(⌊k/8⌋) = 8 ∑_{q<n} η^q`. -/
private theorem sum_div8_block (η : ℝ) (n : ℕ) :
    ∑ k ∈ range (8 * n), η ^ (k / 8) = 8 * ∑ q ∈ range n, η ^ q := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h8 : ∀ x ∈ range 8, η ^ ((8 * n + x) / 8) = η ^ n := by
      intro x hx
      have hx' := Finset.mem_range.1 hx
      have : (8 * n + x) / 8 = n := by omega
      rw [this]
    rw [show 8 * (n + 1) = 8 * n + 8 by ring, Finset.sum_range_add, ih,
      Finset.sum_congr rfl h8, Finset.sum_range_succ (fun q => η ^ q) n]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

/-- Geometric bound on blocks: `∑_{k<K} η^(⌊k/8⌋) ≤ 16` for `0 ≤ η ≤ 1/2`. -/
private theorem sum_div8_le {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (K : ℕ) :
    ∑ k ∈ range K, η ^ (k / 8) ≤ 16 := by
  have hgeo : ∑ q ∈ range K, η ^ q ≤ 2 := by
    calc ∑ q ∈ range K, η ^ q ≤ ∑ q ∈ range K, (1 / 2 : ℝ) ^ q :=
          Finset.sum_le_sum fun q _ => pow_le_pow_left₀ hη0 hη q
      _ ≤ 2 := sum_geometric_two_le K
  calc ∑ k ∈ range K, η ^ (k / 8) ≤ ∑ k ∈ range (8 * K), η ^ (k / 8) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          (fun k _ _ => pow_nonneg hη0 _)
    _ = 8 * ∑ q ∈ range K, η ^ q := sum_div8_block η K
    _ ≤ 16 := by linarith

/-- Shifted sums over `[s, J)`: `∑_{s ≤ j < J} η^(⌊j/8⌋) ≤ 16 η^(⌊s/8⌋)`. -/
private theorem sum_Ico_pow_div8_le {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (s J : ℕ) :
    ∑ j ∈ Ico s J, η ^ (j / 8) ≤ 16 * η ^ (s / 8) := by
  rcases le_total J s with h | h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
    positivity
  · rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ k ∈ range (J - s), η ^ ((s + k) / 8)
        ≤ ∑ k ∈ range (J - s), η ^ (s / 8) * η ^ (k / 8) := by
          apply Finset.sum_le_sum
          intro k _
          rw [← pow_add]
          exact pow_le_pow_of_le_one hη0 (by linarith) (by omega)
      _ = η ^ (s / 8) * ∑ k ∈ range (J - s), η ^ (k / 8) := by rw [Finset.mul_sum]
      _ ≤ η ^ (s / 8) * 16 := mul_le_mul_of_nonneg_left (sum_div8_le hη0 hη _) (pow_nonneg hη0 _)
      _ = 16 * η ^ (s / 8) := by ring

theorem good_tail (M : Matrix (Fin r) (Fin r) ℝ) (ω γ : Fin r → ℝ) {Λ η : ℝ} (hΛ : 1 ≤ Λ)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hM : ∀ x, nsq (M.mulVec x) ≤ Λ ^ 2 * nsq x)
    (hM8 : ∀ x, nsq ((M ^ 8).mulVec x) ≤ η ^ 2 * nsq x) (hω : nsq ω ≤ 1) (s J : ℕ) :
    ∑ j ∈ Ico s J, |ω ⬝ᵥ (M ^ j).mulVec γ| ≤ 16 * Λ ^ 7 * η ^ (s / 8) * Real.sqrt (nsq γ) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  calc ∑ j ∈ Ico s J, |ω ⬝ᵥ (M ^ j).mulVec γ|
      ≤ ∑ j ∈ Ico s J, (Λ ^ 7 * Real.sqrt (nsq γ)) * η ^ (j / 8) :=
        Finset.sum_le_sum fun j _ => by
          have := abs_dot_pow_le hΛ hη0 hM hM8 ω γ hω j
          linarith [this, show Λ ^ 7 * η ^ (j / 8) * Real.sqrt (nsq γ)
            = (Λ ^ 7 * Real.sqrt (nsq γ)) * η ^ (j / 8) by ring]
    _ = (Λ ^ 7 * Real.sqrt (nsq γ)) * ∑ j ∈ Ico s J, η ^ (j / 8) := by rw [Finset.mul_sum]
    _ ≤ (Λ ^ 7 * Real.sqrt (nsq γ)) * (16 * η ^ (s / 8)) :=
        mul_le_mul_of_nonneg_left (sum_Ico_pow_div8_le hη0 hη s J)
          (mul_nonneg (pow_nonneg hΛ0 _) (Real.sqrt_nonneg _))
    _ = 16 * Λ ^ 7 * η ^ (s / 8) * Real.sqrt (nsq γ) := by ring

end GwExponent.Algebra
