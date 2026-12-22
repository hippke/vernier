-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.Pinsker

/-!
# Switching off a few weak coordinates changes every expectation by at most their ℓ² norm

`|E_μ f - E_{μ'} f| ≤ √(∑_{j∈Z} μⱼ²)` for `f ∈ [0, 1]`, where `μ'` zeroes the coordinates in `Z`.
Proof: total variation `≤ √(KL(P_μ ‖ P_{μ'})/2)` (`pinsker_fin`), and KL of product laws is the sum
over coordinates; on `j ∈ Z` it is `KL(Bern((1+μⱼ)/2) ‖ fair) ≤ χ² = μⱼ²`, elsewhere zero.

Implementation: the proof goes through the Hellinger affinity instead of KL (same conclusion,
no logarithms). The affinity `BC(p, q) = ∑ √(p q)` factorises over coordinates; each coordinate factor is `1`
off `Z`, and on `Z` its square is at least `1 - μⱼ²`. Cauchy–Schwarz gives
`(E_p f - E_q f)² ≤ 1 - BC(p, q)²`, hence `BC(p, q)² ≥ 1 - ∑_{j∈Z} μⱼ²` finishes the proof.
-/

open Finset

namespace GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Sign weights and the per-coordinate Hellinger affinity -/

/-- The sign weight `(1 + a·sgn s)/2` is nonnegative when `|a| ≤ 1`. -/
private lemma signWeight_nonneg {a : ℝ} (ha : |a| ≤ 1) (s : Bool) :
    0 ≤ (1 + a * sgn s) / 2 := by
  have h := abs_le.mp ha
  cases s <;> simp [sgn] <;> linarith [h.1, h.2]

/-- The two sign weights of a coordinate sum to one. -/
private lemma sum_signWeight (a : ℝ) : ∑ s : Bool, (1 + a * sgn s) / 2 = 1 := by
  simp [sgn]
  ring

omit [DecidableEq ι] in
/-- A product of sign laws is nonnegative. -/
private lemma prodLaw_nonneg' {μ : ι → ℝ} (hμ : ∀ j, |μ j| ≤ 1) (x : ι → Bool) :
    0 ≤ prodLaw μ x :=
  Finset.prod_nonneg (fun j _ => signWeight_nonneg (hμ j) (x j))

/-- Product laws are normalised. -/
private lemma prodLaw_sum' (μ : ι → ℝ) : ∑ x, prodLaw μ x = 1 := by
  have h : ∑ x, prodLaw μ x = ∏ j, ∑ s : Bool, (1 + μ j * sgn s) / 2 :=
    (Fintype.prod_sum (fun j (s : Bool) => (1 + μ j * sgn s) / 2)).symm
  rw [h]
  exact Finset.prod_eq_one (fun j _ => sum_signWeight (μ j))

/-- Per-coordinate Hellinger affinity `∑_s √(p_s q_s)` of the sign laws with means `a`, `b`. -/
noncomputable def coordBC (a b : ℝ) : ℝ :=
  ∑ s : Bool, Real.sqrt ((1 + a * sgn s) / 2 * ((1 + b * sgn s) / 2))

/-- Equal means: the affinity is `1`. -/
private lemma coordBC_self {a : ℝ} (ha : |a| ≤ 1) : coordBC a a = 1 := by
  have h : ∀ s : Bool, Real.sqrt ((1 + a * sgn s) / 2 * ((1 + a * sgn s) / 2))
      = (1 + a * sgn s) / 2 := fun s => Real.sqrt_mul_self (signWeight_nonneg ha s)
  unfold coordBC
  simp only [h]
  exact sum_signWeight a

/-- Affinity against the fair law: `(√(1+a) + √(1-a))/2` squared is at least `1 - a²`. -/
private lemma coordBC_zero {a : ℝ} (ha : |a| ≤ 1) : 1 - a ^ 2 ≤ coordBC a 0 ^ 2 := by
  have h := abs_le.mp ha
  have e1 : (1 + a * sgn true) / 2 * ((1 + 0 * sgn true) / 2) = (1 + a) / 4 := by
    simp [sgn]; ring
  have e2 : (1 + a * sgn false) / 2 * ((1 + 0 * sgn false) / 2) = (1 - a) / 4 := by
    simp [sgn]; ring
  have hA : coordBC a 0 = Real.sqrt ((1 + a) / 4) + Real.sqrt ((1 - a) / 4) := by
    unfold coordBC
    simp only [Fintype.sum_bool, e1, e2]
  have hA2 : Real.sqrt ((1 + a) / 4) ^ 2 = (1 + a) / 4 := Real.sq_sqrt (by linarith)
  have hB2 : Real.sqrt ((1 - a) / 4) ^ 2 = (1 - a) / 4 := Real.sq_sqrt (by linarith)
  have hAB0 : 0 ≤ Real.sqrt ((1 + a) / 4) * Real.sqrt ((1 - a) / 4) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hAB : (Real.sqrt ((1 + a) / 4) * Real.sqrt ((1 - a) / 4)) ^ 2 = (1 - a ^ 2) / 16 := by
    rw [mul_pow, hA2, hB2]; ring
  have hx1 : 4 * (Real.sqrt ((1 + a) / 4) * Real.sqrt ((1 - a) / 4)) ≤ 1 := by
    nlinarith [sq_nonneg a]
  have hx : 1 - a ^ 2 ≤ 4 * (Real.sqrt ((1 + a) / 4) * Real.sqrt ((1 - a) / 4)) := by
    nlinarith [mul_nonneg hAB0 (sub_nonneg.2 hx1), sq_nonneg a]
  rw [hA]
  nlinarith [hA2, hB2, hx, sq_nonneg a]

/-! ### Factorisation of the affinity of product laws -/

/-- The Hellinger affinity of two product laws factorises over coordinates. -/
private lemma bc_prod {μ ν : ι → ℝ} (hμ : ∀ j, |μ j| ≤ 1) (hν : ∀ j, |ν j| ≤ 1) :
    ∑ x, Real.sqrt (prodLaw μ x) * Real.sqrt (prodLaw ν x) = ∏ j, coordBC (μ j) (ν j) := by
  have hterm : ∀ x, Real.sqrt (prodLaw μ x) * Real.sqrt (prodLaw ν x)
      = ∏ j, Real.sqrt ((1 + μ j * sgn (x j)) / 2 * ((1 + ν j * sgn (x j)) / 2)) := by
    intro x
    rw [← Real.sqrt_mul (prodLaw_nonneg' hμ x)]
    unfold prodLaw
    rw [← Finset.prod_mul_distrib]
    exact Real.sqrt_prod _ (fun j _ => mul_nonneg (signWeight_nonneg (hμ j) _)
      (signWeight_nonneg (hν j) _))
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  exact (Fintype.prod_sum (fun j (s : Bool) =>
    Real.sqrt ((1 + μ j * sgn s) / 2 * ((1 + ν j * sgn s) / 2)))).symm

omit [Fintype ι] in
/-- `∏ (1 - cⱼ) ≥ 1 - ∑ cⱼ` for `cⱼ ∈ [0, 1]`. -/
private lemma one_sub_sum_le_prod_one_sub (s : Finset ι) (c : ι → ℝ) (h0 : ∀ j, 0 ≤ c j)
    (h1 : ∀ j, c j ≤ 1) : 1 - ∑ j ∈ s, c j ≤ ∏ j ∈ s, (1 - c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hS : 0 ≤ ∑ j ∈ s, c j := Finset.sum_nonneg (fun j _ => h0 j)
    nlinarith [mul_nonneg (sub_nonneg.2 (h1 a)) (sub_nonneg.2 ih), mul_nonneg (h0 a) hS]

/-- Lower bound on the squared affinity: `1 - ∑_{j∈Z} μⱼ² ≤ BC(μ, μ')²`. -/
private lemma bc_lower (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1 / 2) (Z : Finset ι) :
    1 - ∑ j ∈ Z, μ j ^ 2 ≤
      (∑ x, Real.sqrt (prodLaw μ x) *
        Real.sqrt (prodLaw (fun j => if j ∈ Z then 0 else μ j) x)) ^ 2 := by
  have hν : ∀ j, |(if j ∈ Z then 0 else μ j)| ≤ 1 := by
    intro j
    split_ifs
    · simp
    · exact le_trans (hμ j) (by norm_num)
  have h1 : ∀ j, |μ j| ≤ 1 := fun j => le_trans (hμ j) (by norm_num)
  rw [bc_prod h1 hν, ← Finset.prod_pow]
  set c : ι → ℝ := fun j => if j ∈ Z then μ j ^ 2 else 0 with hc
  have hc0 : ∀ j, 0 ≤ c j := by
    intro j; simp only [hc]; split_ifs
    · exact sq_nonneg _
    · exact le_refl _
  have hc1 : ∀ j, c j ≤ 1 := by
    intro j; simp only [hc]; split_ifs with h
    · nlinarith [hμ j, abs_nonneg (μ j), sq_abs (μ j)]
    · norm_num
  have hsum : ∑ j, c j = ∑ j ∈ Z, μ j ^ 2 := by
    simp only [hc]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hcoord : ∀ j, 1 - c j ≤ coordBC (μ j) (if j ∈ Z then 0 else μ j) ^ 2 := by
    intro j
    by_cases h : j ∈ Z
    · simp only [hc, h, ite_true]
      exact coordBC_zero (h1 j)
    · simp only [hc, h, ite_false]
      rw [coordBC_self (h1 j)]
      norm_num
  have hlow := one_sub_sum_le_prod_one_sub (Finset.univ : Finset ι) c hc0 hc1
  rw [hsum] at hlow
  have hprod : ∏ j, (1 - c j) ≤ ∏ j, coordBC (μ j) (if j ∈ Z then 0 else μ j) ^ 2 := by
    gcongr
    all_goals first
      | exact hcoord _
      | exact fun j _ => sub_nonneg.2 (hc1 j)
  exact hlow.trans hprod

/-! ### Cauchy–Schwarz for the Hellinger affinity -/

/-- For laws `p, q` and `f ∈ [0, 1]`: `(E_p f - E_q f)² ≤ 1 - (∑ √(p q))²`. -/
private lemma hellinger_bound {α : Type*} [Fintype α] (p q f : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    (∑ a, p a * f a - ∑ a, q a * f a) ^ 2 ≤
      1 - (∑ a, Real.sqrt (p a) * Real.sqrt (q a)) ^ 2 := by
  have hs2 : ∀ a, Real.sqrt (p a) ^ 2 = p a := fun a => Real.sq_sqrt (hp a)
  have ht2 : ∀ a, Real.sqrt (q a) ^ 2 = q a := fun a => Real.sq_sqrt (hq a)
  have hs0 : ∀ a, 0 ≤ Real.sqrt (p a) := fun a => Real.sqrt_nonneg _
  have ht0 : ∀ a, 0 ≤ Real.sqrt (q a) := fun a => Real.sqrt_nonneg _
  -- centring: the sums of `p` and `q` cancel
  have hA : ∑ a, (p a - q a) * (f a - 1 / 2) = ∑ a, p a * f a - ∑ a, q a * f a := by
    have e : ∀ a, (p a - q a) * (f a - 1 / 2) = p a * f a - q a * f a - 1 / 2 * (p a - q a) :=
      fun a => by ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, hq1]
    ring
  -- |f - 1/2| ≤ 1/2 gives the first-order bound
  have hB : |∑ a, (p a - q a) * (f a - 1 / 2)| ≤ (∑ a, |p a - q a|) / 2 := by
    calc |∑ a, (p a - q a) * (f a - 1 / 2)|
        ≤ ∑ a, |(p a - q a) * (f a - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, |p a - q a| / 2 := by
          apply Finset.sum_le_sum
          intro a _
          rw [abs_mul]
          have hfa : |f a - 1 / 2| ≤ 1 / 2 := by
            rw [abs_le]; constructor <;> linarith [hf a]
          nlinarith [abs_nonneg (p a - q a), mul_le_mul_of_nonneg_left hfa (abs_nonneg (p a - q a))]
      _ = (∑ a, |p a - q a|) / 2 := by rw [Finset.sum_div]
  -- Hellinger factorisation: p - q = (√p - √q)(√p + √q)
  have hd : ∀ a, |p a - q a| = |Real.sqrt (p a) - Real.sqrt (q a)| *
      (Real.sqrt (p a) + Real.sqrt (q a)) := by
    intro a
    have : p a - q a = (Real.sqrt (p a) - Real.sqrt (q a)) * (Real.sqrt (p a) + Real.sqrt (q a)) := by
      linear_combination ht2 a - hs2 a
    rw [this, abs_mul, abs_of_nonneg (add_nonneg (hs0 a) (ht0 a))]
  have e1 : ∑ a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2
      = 2 - 2 * ∑ a, Real.sqrt (p a) * Real.sqrt (q a) := by
    have e : ∀ a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2
        = p a + q a - 2 * (Real.sqrt (p a) * Real.sqrt (q a)) := fun a => by
      linear_combination hs2 a + ht2 a
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hq1]
    ring
  have e2 : ∑ a, (Real.sqrt (p a) + Real.sqrt (q a)) ^ 2
      = 2 + 2 * ∑ a, Real.sqrt (p a) * Real.sqrt (q a) := by
    have e : ∀ a, (Real.sqrt (p a) + Real.sqrt (q a)) ^ 2
        = p a + q a + 2 * (Real.sqrt (p a) * Real.sqrt (q a)) := fun a => by
      linear_combination hs2 a + ht2 a
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hq1]
    ring
  -- Cauchy–Schwarz: (∑ |p - q|)² ≤ (∑ (√p - √q)²)(∑ (√p + √q)²) = 4 (1 - BC²)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => |Real.sqrt (p a) - Real.sqrt (q a)|) (fun a => Real.sqrt (p a) + Real.sqrt (q a))
  simp only [sq_abs] at hcs
  have hsum : ∑ a, |p a - q a| = ∑ a, |Real.sqrt (p a) - Real.sqrt (q a)| *
      (Real.sqrt (p a) + Real.sqrt (q a)) := Finset.sum_congr rfl (fun a _ => hd a)
  rw [e1, e2] at hcs
  have hC : (∑ a, |p a - q a|) ^ 2 ≤ 4 * (1 - (∑ a, Real.sqrt (p a) * Real.sqrt (q a)) ^ 2) := by
    rw [hsum]
    nlinarith [hcs]
  rw [← hA]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hB 2
  rw [sq_abs] at h2
  nlinarith [h2, hC]

/-! ### Truncation -/

/-- Switching off the weak coordinates `Z` changes every expectation of a `[0,1]`-valued function
by at most `√(∑_{j∈Z} μⱼ²)`. -/
theorem trunc_tv (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1 / 2) (Z : Finset ι) (f : (ι → Bool) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |expect (prodLaw μ) f - expect (prodLaw (fun j => if j ∈ Z then 0 else μ j)) f| ≤
      Real.sqrt (∑ j ∈ Z, μ j ^ 2) := by
  have h1 : ∀ j, |μ j| ≤ 1 := fun j => le_trans (hμ j) (by norm_num)
  have hν : ∀ j, |(if j ∈ Z then 0 else μ j)| ≤ 1 := by
    intro j
    split_ifs
    · simp
    · exact h1 j
  have key := hellinger_bound (prodLaw μ) (prodLaw (fun j => if j ∈ Z then 0 else μ j)) f
    (prodLaw_nonneg' h1) (prodLaw_nonneg' hν) (prodLaw_sum' μ)
    (prodLaw_sum' (fun j => if j ∈ Z then 0 else μ j)) hf
  have hbc := bc_lower μ hμ Z
  have hfinal : (∑ x, prodLaw μ x * f x - ∑ x, prodLaw (fun j => if j ∈ Z then 0 else μ j) x * f x) ^ 2
      ≤ ∑ j ∈ Z, μ j ^ 2 := by
    linarith
  exact Real.abs_le_sqrt hfinal

end GwExponent.Streaming
