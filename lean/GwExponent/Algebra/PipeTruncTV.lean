-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeTV
import GwExponent.Streaming.Truncate

/-!
# Switching off weak coordinates moves the law of any output by little in total variation (package `PipeTruncTV`)

`TV(P_μ^F, P_{μ_Z}^F) ≤ √(∑_{j ∈ Z} μ_j²)` where `μ_Z` zeroes the coordinates in `Z` (`|μ| ≤ 1/2`), for every output
map `F`. This is the TV form of `GwExponent.Streaming.trunc_tv` (which is stated for `[0,1]`-valued functions).

Proof plan. `tvFin_le_of_forall` (totals: `∑_o pushLaw P F o = ∑ P = 1`, `Finset.sum_fiberwise`, `prodLaw_sum'`
pattern: `Fintype.prod_sum`). For a set `S` of outputs take `f x = if F x ∈ S then 1 else 0` in `trunc_tv`;
`∑_{o ∈ S} pushLaw P F o = expect P f` (`Finset.sum_fiberwise`, `Finset.sum_filter`), and `a - b ≤ |a - b|`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The product law of signs has total mass one (`∑_s (1 + a s)/2 = 1` for each coordinate). -/
private lemma pipeTrunc_prodLaw_total {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) :
    ∑ x, prodLaw μ x = 1 := by
  have h : ∑ x, prodLaw μ x = ∏ j, ∑ s : Bool, (1 + μ j * sgn s) / 2 :=
    (Fintype.prod_sum (fun j (s : Bool) => (1 + μ j * sgn s) / 2)).symm
  rw [h]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [Fintype.sum_bool]
  simp [sgn]
  ring

/-- Pushing a law forward through `F` preserves its total mass. -/
private lemma pipeTrunc_pushLaw_total {Ω O : Type*} [Fintype Ω] [Fintype O] [DecidableEq O]
    (P : Ω → ℝ) (F : Ω → O) : ∑ o, pushLaw P F o = ∑ x, P x := by
  unfold pushLaw
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- The mass of a set `S` of outputs is the expectation of the indicator `F x ∈ S`. -/
private lemma pipeTrunc_sum_pushLaw_eq_expect {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O]
    [DecidableEq O] (P : (ι → Bool) → ℝ) (F : (ι → Bool) → O) (S : Finset O) :
    ∑ o ∈ S, pushLaw P F o = GwExponent.Streaming.expect P (fun x => if F x ∈ S then 1 else 0) := by
  unfold pushLaw GwExponent.Streaming.expect
  simp only [Finset.sum_filter, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

theorem trunc_push_tv {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1 / 2) (Z : Finset ι) (F : (ι → Bool) → O) :
    tvFin (pushLaw (prodLaw μ) F) (pushLaw (prodLaw (fun j => if j ∈ Z then 0 else μ j)) F) ≤
      Real.sqrt (∑ j ∈ Z, μ j ^ 2) := by
  have hsum : ∑ o, pushLaw (prodLaw μ) F o =
      ∑ o, pushLaw (prodLaw (fun j => if j ∈ Z then 0 else μ j)) F o := by
    rw [pipeTrunc_pushLaw_total, pipeTrunc_pushLaw_total, pipeTrunc_prodLaw_total,
      pipeTrunc_prodLaw_total]
  refine tvFin_le_of_forall _ _ hsum fun S => ?_
  have hf : ∀ x, 0 ≤ (if F x ∈ S then (1 : ℝ) else 0) ∧ (if F x ∈ S then (1 : ℝ) else 0) ≤ 1 := by
    intro x
    split_ifs <;> norm_num
  have key := trunc_tv μ hμ Z (fun x => if F x ∈ S then (1 : ℝ) else 0) hf
  rw [← pipeTrunc_sum_pushLaw_eq_expect (prodLaw μ) F S,
    ← pipeTrunc_sum_pushLaw_eq_expect (prodLaw (fun j => if j ∈ Z then 0 else μ j)) F S] at key
  rw [Finset.sum_sub_distrib]
  exact le_trans (le_abs_self _) key

end GwExponent.Algebra
