-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDefs

/-!
# Splitting a tolerance over degrees (package `SQSplitReal`)

Source: SQ.md sect. 2.2, proof of Theorem 2: "put t_r = τ‖P_r‖/√k. By Cauchy-Schwarz ∑_r ‖P_r‖ ≤ √k sd(P), so
∑_r t_r ≤ τ sd(P), and |Δ| > τ sd(P) forces |Δ_r| > t_r for some r."

Statement (`exists_gt_of_sum_gt`): for reals `d r`, `a r ≥ 0` on a finset `s` with `card s ≤ k`, `k > 0`, `τ ≥ 0`:
`τ √(∑ a) < |∑ d|` implies `∃ r ∈ s, τ √(a r / k) < |d r|`.

Proof plan. By contradiction (`by_contra hne; push_neg at hne`). `|∑ d| ≤ ∑ |d r|` (`Finset.abs_sum_le_sum_abs`)
`≤ ∑ τ √(a r / k) = (τ / √k) ∑ √(a r)` (`Real.sqrt_div'`... use `Real.sqrt_div (ha r) k`, `Finset.mul_sum`).
`(∑ √(a r))² ≤ card s · ∑ a r` (`sq_sum_le_card_mul_sum_sq` with `Real.sq_sqrt`), hence
`∑ √(a r) ≤ √(card s) √(∑ a) ≤ √k √(∑ a)` (`Real.le_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_mul`).
So `|∑ d| ≤ τ √(∑ a)`, contradiction (`linarith`). Keep `√k > 0` (`Real.sqrt_pos.2 hk`).
-/

open Finset

namespace GwExponent.Algebra

/-- The square-root sum bound: `∑ √(a r) ≤ √k · √(∑ a r)` when `card s ≤ k`, by Cauchy-Schwarz. -/
private lemma sum_sqrt_le_sqrt_mul_sqrt_sum {α : Type*} (s : Finset α) (a : α → ℝ)
    (ha : ∀ r ∈ s, 0 ≤ a r) {k : ℝ} (hk0 : 0 < k) (hk : (s.card : ℝ) ≤ k) :
    ∑ r ∈ s, Real.sqrt (a r) ≤ Real.sqrt k * Real.sqrt (∑ r ∈ s, a r) := by
  have hS0 : 0 ≤ ∑ r ∈ s, a r := Finset.sum_nonneg ha
  have hT0 : 0 ≤ ∑ r ∈ s, Real.sqrt (a r) :=
    Finset.sum_nonneg (fun r _ => Real.sqrt_nonneg _)
  have hsq : (∑ r ∈ s, Real.sqrt (a r)) ^ 2 ≤ k * ∑ r ∈ s, a r := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun r => Real.sqrt (a r))
    have h2 : ∑ r ∈ s, Real.sqrt (a r) ^ 2 = ∑ r ∈ s, a r :=
      Finset.sum_congr rfl (fun r hr => Real.sq_sqrt (ha r hr))
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hk hS0)
  rw [← Real.sqrt_mul hk0.le]
  exact (Real.le_sqrt hT0 (mul_nonneg hk0.le hS0)).mpr hsq

theorem exists_gt_of_sum_gt {α : Type*} (s : Finset α) (d a : α → ℝ) (ha : ∀ r ∈ s, 0 ≤ a r)
    {τ k : ℝ} (hτ : 0 ≤ τ) (hk0 : 0 < k) (hk : (s.card : ℝ) ≤ k)
    (h : τ * Real.sqrt (∑ r ∈ s, a r) < |∑ r ∈ s, d r|) :
    ∃ r ∈ s, τ * Real.sqrt (a r / k) < |d r| := by
  by_contra hne
  push Not at hne
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  -- Each term: τ √(a r / k) · √k = τ √(a r).
  have key : (∑ r ∈ s, τ * Real.sqrt (a r / k)) * Real.sqrt k
      = τ * ∑ r ∈ s, Real.sqrt (a r) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Real.sqrt_div (ha r hr) k]
    field_simp [hsk.ne']
  have hU : |∑ r ∈ s, d r| ≤ ∑ r ∈ s, τ * Real.sqrt (a r / k) :=
    (Finset.abs_sum_le_sum_abs d s).trans (Finset.sum_le_sum hne)
  have hT := sum_sqrt_le_sqrt_mul_sqrt_sum s a ha hk0 hk
  have hbound : |∑ r ∈ s, d r| * Real.sqrt k
      ≤ τ * Real.sqrt (∑ r ∈ s, a r) * Real.sqrt k := by
    calc |∑ r ∈ s, d r| * Real.sqrt k
        ≤ (∑ r ∈ s, τ * Real.sqrt (a r / k)) * Real.sqrt k :=
          mul_le_mul_of_nonneg_right hU hsk.le
      _ = τ * ∑ r ∈ s, Real.sqrt (a r) := key
      _ ≤ τ * (Real.sqrt k * Real.sqrt (∑ r ∈ s, a r)) :=
          mul_le_mul_of_nonneg_left hT hτ
      _ = τ * Real.sqrt (∑ r ∈ s, a r) * Real.sqrt k := by ring
  have h2 : |∑ r ∈ s, d r| ≤ τ * Real.sqrt (∑ r ∈ s, a r) :=
    le_of_mul_le_mul_right hbound hsk
  linarith

end GwExponent.Algebra
