-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetDefs

/-!
# Elementary facts on the scan statistic (package `DetW`)

* `scanW_normSq_le`: `∑ᵢ w_{θ,i}² ≤ 1` (equal to `1` if `μ_θ ≠ 0`, `0` otherwise).
* `scanW_dot`: `∑ᵢ w_{θ,i} μ_{θ,i} = ‖μ_θ‖ = √(∑ᵢ μ_{θ,i}²)`.
* `scanFun_mem`: `0 ≤ f ≤ 1`.
* `scanFun_le_sum`: `f(x) ≤ ∑_θ 1[t ≤ S_θ(x)]` (union bound, pointwise).
* `scanFun_ge`: `1[t ≤ S_θ(x)] ≤ f(x)` for every label.

Source: brief of part Det (scan statistic), the design report sect. 2.

Proof plan.
* Put `s = ∑ₖ μ θ k²` (`≥ 0`). `scanW_normSq_le`: `∑ᵢ (μ θ i / √s)² = (∑ᵢ μ θ i²)/(√s)² ` (`div_pow`,
  `Finset.sum_div`); if `s = 0` the left side is `0` (`Real.sqrt_zero`, `div_zero`); else `(√s)² = s`
  (`Real.sq_sqrt`) and the quotient is `1` (`div_self`).
* `scanW_dot`: `∑ᵢ μ θ i / √s · μ θ i = s/√s` (`Finset.sum_div`, `sq`); `s / √s = √s` (`Real.div_sqrt`).
* `scanFun_mem`: `unfold scanFun; split_ifs <;> norm_num`.
* `scanFun_le_sum`: if `∃ θ₀` with `t ≤ S_θ₀`, the `θ₀` term of the sum is `1` and the others are `≥ 0`
  (`Finset.single_le_sum`); else the left side is `0 ≤` a sum of nonnegative terms (`Finset.sum_nonneg`).
* `scanFun_ge`: `split_ifs`; the case `t ≤ S_θ` and `¬ ∃ θ', …` is contradictory (`⟨θ, h⟩`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- The indicator `1[p]` is nonnegative. -/
private lemma indic_nonneg (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by
  split_ifs <;> norm_num

/-- The indicator `1[p]` is at most one. -/
private lemma indic_le_one (p : Prop) [Decidable p] : (if p then 1 else 0 : ℝ) ≤ 1 := by
  split_ifs <;> norm_num

theorem scanW_normSq_le (μ : Θ → ι → ℝ) (θ : Θ) : ∑ i, scanW μ θ i ^ 2 ≤ 1 := by
  have hs0 : 0 ≤ ∑ k, μ θ k ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  unfold scanW
  simp_rw [div_pow]
  rw [← Finset.sum_div, Real.sq_sqrt hs0]
  rcases hs0.eq_or_lt with h | h
  · rw [← h]
    simp
  · exact (div_self h.ne').le

theorem scanW_dot (μ : Θ → ι → ℝ) (θ : Θ) :
    ∑ i, scanW μ θ i * μ θ i = Real.sqrt (∑ i, μ θ i ^ 2) := by
  have h : ∑ i, scanW μ θ i * μ θ i = (∑ i, μ θ i ^ 2) / Real.sqrt (∑ i, μ θ i ^ 2) := by
    unfold scanW
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [h, Real.div_sqrt]

theorem scanFun_mem (μ : Θ → ι → ℝ) (t : ℝ) (x : ι → Bool) : 0 ≤ scanFun μ t x ∧ scanFun μ t x ≤ 1 := by
  unfold scanFun
  split_ifs <;> norm_num

theorem scanFun_le_sum (μ : Θ → ι → ℝ) (t : ℝ) (x : ι → Bool) :
    scanFun μ t x ≤ ∑ θ, (if t ≤ scanScore μ θ x then (1 : ℝ) else 0) := by
  unfold scanFun
  split_ifs with h
  · obtain ⟨θ₀, hθ₀⟩ := h
    have hle : (if t ≤ scanScore μ θ₀ x then (1 : ℝ) else 0) ≤
        ∑ θ, (if t ≤ scanScore μ θ x then (1 : ℝ) else 0) :=
      Finset.single_le_sum (f := fun θ => if t ≤ scanScore μ θ x then (1 : ℝ) else 0)
        (fun θ _ => indic_nonneg _) (Finset.mem_univ θ₀)
    rw [if_pos hθ₀] at hle
    exact hle
  · exact Finset.sum_nonneg (fun θ _ => indic_nonneg _)

theorem scanFun_ge (μ : Θ → ι → ℝ) (t : ℝ) (θ : Θ) (x : ι → Bool) :
    (if t ≤ scanScore μ θ x then (1 : ℝ) else 0) ≤ scanFun μ t x := by
  unfold scanFun
  by_cases h : t ≤ scanScore μ θ x
  · have hex : ∃ θ', t ≤ scanScore μ θ' x := ⟨θ, h⟩
    rw [if_pos h, if_pos hex]
  · rw [if_neg h]
    split_ifs <;> norm_num

end GwExponent.Algebra
