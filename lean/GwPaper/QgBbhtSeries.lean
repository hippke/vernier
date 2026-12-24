-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# The BBHT series bound (package `QgBbhtSeries`)

Statements. Let `q s ∈ [0,1]` (stage success probabilities) with `q s ≥ 1/4` for `s ≥ s₀`, and stage costs
`0 ≤ c s ≤ (3/2)(6/5)^s`, and `(6/5)^{s₀} ≤ (6/5) m₀`.  Then for every `S`
* `∑_{s<S} (∏_{r<s} (1 - q r)) c s ≤ 27 m₀`;
* `∏_{s < s₀ + S} (1 - q s) ≤ (3/4)^S`.

Source: BBHT (1998), proof of Theorem 3 (with their `λ = 6/5`; constants recomputed: before the critical stage the
cost is at most `(3/2)(6/5)^{s₀}/(1/5) ≤ 9 m₀`, after it at most `(3/2)(6/5)^{s₀} ∑_u (9/10)^u = 15 (6/5)^{s₀} ≤ 18 m₀`).

Proof plan.
1. Split the range at `s₀` (`Finset.sum_range_add` / `Finset.range_eq_Ico`, `Finset.sum_Ico_consecutive`; if `S ≤ s₀`
   only the first part).
2. First part: products are `≤ 1` (`Finset.prod_le_one`), so it is `≤ ∑_{s<s₀} (3/2)(6/5)^s
   = (3/2)((6/5)^{s₀} - 1)·5 ≤ 7.5 (6/5)^{s₀} ≤ 9 m₀` (`geom_sum_eq`).
3. Second part: for `s = s₀ + u`, `∏_{r<s}(1-q r) ≤ (3/4)^u` (split the product, first factor `≤ 1`, the rest
   `≤ 3/4` each: `Finset.prod_le_pow_card`-style), so the term is `≤ (3/2)(6/5)^{s₀} (9/10)^u`;
   `∑_u (9/10)^u ≤ 10` (`geom_sum_lt` or `geom_sum_eq` with `1 - (9/10)^U ≤ 1`), total `≤ 15 (6/5)^{s₀} ≤ 18 m₀`.
4. The product bound is step 3's product estimate with `s = s₀ + S`.
-/

namespace GwPaper.Qg

private lemma qgbs_prod_nonneg (q : ℕ → ℝ) (hq : ∀ s, 0 ≤ q s ∧ q s ≤ 1) (s : ℕ) :
    0 ≤ ∏ r ∈ Finset.range s, (1 - q r) :=
  Finset.prod_nonneg (fun r _ => by linarith [(hq r).2])

private lemma qgbs_prod_le_one (q : ℕ → ℝ) (hq : ∀ s, 0 ≤ q s ∧ q s ≤ 1) (s : ℕ) :
    ∏ r ∈ Finset.range s, (1 - q r) ≤ 1 :=
  Finset.prod_le_one₀ (fun r _ => by linarith [(hq r).2]) (fun r _ => by linarith [(hq r).1])

private lemma qgbs_prod_tail (q : ℕ → ℝ) (s₀ : ℕ) (hq : ∀ s, 0 ≤ q s ∧ q s ≤ 1)
    (hgood : ∀ s, s₀ ≤ s → 1 / 4 ≤ q s) (u : ℕ) :
    ∏ r ∈ Finset.range (s₀ + u), (1 - q r) ≤ (3 / 4 : ℝ) ^ u := by
  induction u with
  | zero => simpa using qgbs_prod_le_one q hq s₀
  | succ u ih =>
    rw [← add_assoc, Finset.prod_range_succ, pow_succ]
    have h1 := hgood (s₀ + u) (by omega)
    have h2 := (hq (s₀ + u)).2
    have h0 := qgbs_prod_nonneg q hq (s₀ + u)
    exact mul_le_mul ih (by linarith) (by linarith) (by positivity)

theorem bbht_series (c q : ℕ → ℝ) (m₀ : ℝ) (s₀ : ℕ)
    (hq : ∀ s, 0 ≤ q s ∧ q s ≤ 1) (hgood : ∀ s, s₀ ≤ s → 1 / 4 ≤ q s)
    (hc : ∀ s, 0 ≤ c s ∧ c s ≤ 3 / 2 * (6 / 5 : ℝ) ^ s) (hs₀ : (6 / 5 : ℝ) ^ s₀ ≤ 6 / 5 * m₀) (S : ℕ) :
    ∑ s ∈ Finset.range S, (∏ r ∈ Finset.range s, (1 - q r)) * c s ≤ 27 * m₀ := by
  set f : ℕ → ℝ := fun s => (∏ r ∈ Finset.range s, (1 - q r)) * c s with hf
  have hfnn : ∀ s, 0 ≤ f s := fun s =>
    mul_nonneg (qgbs_prod_nonneg q hq s) (hc s).1
  have hsub : ∑ s ∈ Finset.range S, f s ≤ ∑ s ∈ Finset.range (s₀ + S), f s :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (by omega)) (fun i _ _ => hfnn i)
  rw [Finset.sum_range_add] at hsub
  -- first part
  have hA : ∑ s ∈ Finset.range s₀, f s ≤ 9 * m₀ := by
    have h1 : ∑ s ∈ Finset.range s₀, f s ≤ ∑ s ∈ Finset.range s₀, 3 / 2 * (6 / 5 : ℝ) ^ s := by
      apply Finset.sum_le_sum
      intro s _
      have h0 := qgbs_prod_nonneg q hq s
      have h1 := qgbs_prod_le_one q hq s
      have hc1 := hc s
      calc f s = (∏ r ∈ Finset.range s, (1 - q r)) * c s := rfl
        _ ≤ 1 * (3 / 2 * (6 / 5 : ℝ) ^ s) :=
          mul_le_mul h1 hc1.2 hc1.1 (by norm_num)
        _ = _ := one_mul _
    have h2 : ∑ s ∈ Finset.range s₀, 3 / 2 * (6 / 5 : ℝ) ^ s
        = 3 / 2 * (((6 / 5 : ℝ) ^ s₀ - 1) / (6 / 5 - 1)) := by
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
    have hp : (0:ℝ) ≤ (6 / 5 : ℝ) ^ s₀ := by positivity
    rw [h2] at h1
    have : 3 / 2 * (((6 / 5 : ℝ) ^ s₀ - 1) / (6 / 5 - 1)) ≤ 15 / 2 * (6 / 5 : ℝ) ^ s₀ := by
      have : ((6 / 5 : ℝ) - 1) = 1 / 5 := by norm_num
      rw [this]; rw [div_div_eq_mul_div, div_one]; linarith
    linarith
  -- second part
  have hB : ∑ u ∈ Finset.range S, f (s₀ + u) ≤ 18 * m₀ := by
    have h1 : ∑ u ∈ Finset.range S, f (s₀ + u)
        ≤ ∑ u ∈ Finset.range S, 3 / 2 * (6 / 5 : ℝ) ^ s₀ * (9 / 10 : ℝ) ^ u := by
      apply Finset.sum_le_sum
      intro u _
      have h0 := qgbs_prod_nonneg q hq (s₀ + u)
      have hP := qgbs_prod_tail q s₀ hq hgood u
      have hc1 := hc (s₀ + u)
      calc f (s₀ + u) = (∏ r ∈ Finset.range (s₀ + u), (1 - q r)) * c (s₀ + u) := rfl
        _ ≤ (3 / 4 : ℝ) ^ u * (3 / 2 * (6 / 5 : ℝ) ^ (s₀ + u)) :=
          mul_le_mul hP hc1.2 hc1.1 (by positivity)
        _ = 3 / 2 * (6 / 5 : ℝ) ^ s₀ * (9 / 10 : ℝ) ^ u := by
          rw [pow_add]
          have : (9 / 10 : ℝ) ^ u = (3 / 4 : ℝ) ^ u * (6 / 5 : ℝ) ^ u := by
            rw [← mul_pow]; norm_num
          rw [this]; ring
    have h2 : ∑ u ∈ Finset.range S, 3 / 2 * (6 / 5 : ℝ) ^ s₀ * (9 / 10 : ℝ) ^ u
        = 3 / 2 * (6 / 5 : ℝ) ^ s₀ * (((9 / 10 : ℝ) ^ S - 1) / (9 / 10 - 1)) := by
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
    have hp : (0:ℝ) ≤ (6 / 5 : ℝ) ^ s₀ := by positivity
    have hg : ((9 / 10 : ℝ) ^ S - 1) / (9 / 10 - 1) ≤ 10 := by
      have : ((9 / 10 : ℝ) - 1) = -(1 / 10) := by norm_num
      rw [this, div_neg, div_div_eq_mul_div, div_one]
      have : (0:ℝ) ≤ (9 / 10 : ℝ) ^ S := by positivity
      linarith
    rw [h2] at h1
    have : 3 / 2 * (6 / 5 : ℝ) ^ s₀ * (((9 / 10 : ℝ) ^ S - 1) / (9 / 10 - 1))
        ≤ 3 / 2 * (6 / 5 : ℝ) ^ s₀ * 10 :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    linarith
  linarith

theorem bbht_notfound (q : ℕ → ℝ) (s₀ : ℕ) (hq : ∀ s, 0 ≤ q s ∧ q s ≤ 1)
    (hgood : ∀ s, s₀ ≤ s → 1 / 4 ≤ q s) (S : ℕ) :
    ∏ s ∈ Finset.range (s₀ + S), (1 - q s) ≤ (3 / 4 : ℝ) ^ S := by
  exact qgbs_prod_tail q s₀ hq hgood S

end GwPaper.Qg
