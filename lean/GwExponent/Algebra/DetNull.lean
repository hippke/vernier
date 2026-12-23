-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetW
import GwExponent.Algebra.PipeChernoff
import GwExponent.Algebra.SpreadCriteria

/-!
# Null pass probability of the scan statistic (package `DetNull`)

`E₀ f ≤ |Θ| e^{-t²/2}` for `t ≥ 0`: union bound over labels and Hoeffding for fair signs
(`P₀(⟨w, sgn x⟩ ≥ t) ≤ e^{-t²/2}` for `‖w‖ ≤ 1`).

Source: brief of part Det, item 1; Hoeffding from `PipeChernoff.prodLaw_lin_tail`.

Proof plan.
* Per label: `scan_null_one`: `expect nullLaw (fun x => if t ≤ scanScore μ θ x then 1 else 0) ≤ e^{-t²/2}`.
  `nullLaw = prodLaw (fun _ => 0)` (by `rfl`/`unfold nullLaw`). `expect P (indicator) = evProb P (decide …)`:
  `unfold expect evProb`, `Finset.sum_congr`, `split_ifs <;> simp` (`mul_one`, `mul_zero`, `decide_eq_true_eq`).
  Apply `prodLaw_lin_tail (fun _ => 0) (scanW μ θ) (by simp) (scanW_normSq_le μ θ) t (by simp [ht])`; the
  right side is `exp(-(t - ∑ w·0)²/2) = exp(-t²/2)` (`mul_zero`, `sum_const_zero`, `sub_zero`).
* Sum: `expect nullLaw (scanFun μ t) ≤ expect nullLaw (∑_θ indicator_θ)` (pointwise `scanFun_le_sum`,
  `nullLaw ≥ 0` from `prodLaw_nonneg` of `SpreadCriteria` with `|0| ≤ 1`, `Finset.sum_le_sum`,
  `mul_le_mul_of_nonneg_left`) `= ∑_θ expect nullLaw indicator_θ` (`Finset.mul_sum`, `Finset.sum_comm`)
  `≤ ∑_θ e^{-t²/2} = |Θ| e^{-t²/2}` (`Finset.sum_le_sum`, `Finset.sum_const`, `Finset.card_univ`, `nsmul_eq_mul`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem scan_null_one (μ : Θ → ι → ℝ) (θ : Θ) {t : ℝ} (ht : 0 ≤ t) :
    expect nullLaw (fun x => if t ≤ scanScore μ θ x then (1 : ℝ) else 0) ≤ Real.exp (-t ^ 2 / 2) := by
  have h := prodLaw_lin_tail (fun _ : ι => (0 : ℝ)) (scanW μ θ) (by simp) (scanW_normSq_le μ θ) t
    (by simp [ht])
  have hE : GwExponent.Streaming.expect nullLaw (fun x => if t ≤ scanScore μ θ x then (1 : ℝ) else 0) =
      evProb (prodLaw (fun _ : ι => (0 : ℝ))) (fun x => decide (t ≤ ∑ i, scanW μ θ i * sgn (x i))) := by
    unfold GwExponent.Streaming.expect evProb nullLaw
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold scanScore
    by_cases h1 : t ≤ ∑ i, scanW μ θ i * sgn (x i) <;> simp [h1]
  rw [hE]
  refine h.trans (le_of_eq ?_)
  simp

theorem scan_null_le (μ : Θ → ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    expect nullLaw (scanFun μ t) ≤ (Fintype.card Θ : ℝ) * Real.exp (-t ^ 2 / 2) := by
  have hP : ∀ x, 0 ≤ nullLaw x := fun x => prodLaw_nonneg (fun _ : ι => (0 : ℝ)) (by simp) x
  have h1 : GwExponent.Streaming.expect nullLaw (scanFun μ t) ≤
      GwExponent.Streaming.expect nullLaw (fun x => ∑ θ, (if t ≤ scanScore μ θ x then (1 : ℝ) else 0)) := by
    unfold GwExponent.Streaming.expect
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (scanFun_le_sum μ t x) (hP x)
  have h2 : GwExponent.Streaming.expect nullLaw (fun x => ∑ θ, (if t ≤ scanScore μ θ x then (1 : ℝ) else 0)) =
      ∑ θ, GwExponent.Streaming.expect nullLaw (fun x => if t ≤ scanScore μ θ x then (1 : ℝ) else 0) := by
    unfold GwExponent.Streaming.expect
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have h3 : ∑ θ, GwExponent.Streaming.expect nullLaw (fun x => if t ≤ scanScore μ θ x then (1 : ℝ) else 0) ≤
      ∑ _θ : Θ, Real.exp (-t ^ 2 / 2) :=
    Finset.sum_le_sum fun θ _ => scan_null_one μ θ ht
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
  linarith

end GwExponent.Algebra
