-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtAlarm
import GwExponent.Algebra.AdtLinFoot
import GwExponent.Algebra.PipeTV

/-!
# Linear alarms: the comparison count (package `AdtLinAlarm`, ADT Cor 4.3, linear case)

Source: `ADT.md` Cor 4.3.

Statement (`lin_alarm_count`). Product laws `P θ = prodLaw μ_θ`, null `nullLaw`, `|μ| ≤ 1`, `FrameBound μ 8 K8`, `η > 0`.
Coins `r`, trees `T r`, designations `des r`. Every comparison `i < Q_r` on the designated path compares a linear
statistic of the input: at every `x` its entry of `dCmps` is `(⟨W r i, sgn x⟩ + Bc r i, Tt r i)` (fixed weights, offset and
threshold, whatever the arithmetic that computed it). If the alarm rates sum to `≤ α` for every `r` and the acceptance gap is
`≥ Δ`, then `Δ - α ≤ (K8/η¹⁶) ∑_r ρ_r Q_r`.

Proof plan.
* `alarm_theorem` with `rate r i = alarmRate (W r i) (Bc r i) (Tt r i) η (des r i)` and `E r i = linBad μ (W r i) η`.
  `devAt` at comparison `i` unfolds (`CmpTree.devAt`, the `hlin` entry) to `decide (Tt ≤ ⟨W, sgn x⟩ + Bc) != des r i`.
* `hnull`: `alarmRate_bound` with `μ0 = 0` (`nullLaw = prodLaw 0`, `|⟨w, 0⟩| = 0 ≤ η ‖w‖`).
  `hplant`: `alarmRate_bound` with `μ0 = μ θ`, `θ ∉ linBad` (`Finset.mem_filter`, `not_lt`).
* `IsProb` of `prodLaw` (`|μ| ≤ 1`: factors in `[0,1]`, sum `1`).
* `|⋃_{i<Q} linBad| ≤ Q |Θ| K8/η¹⁶` (`card_biUnion_le`, `linBad_card`), divide by `|Θ|`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
  {R : Type*} [Fintype R]

/-- **ADT Cor 4.3 (linear alarms).** -/
theorem lin_alarm_count [Nonempty Θ] (μ : Θ → ι → ℝ) (hμ1 : ∀ θ i, |μ θ i| ≤ 1) {K8 : ℝ}
    (hF8 : FrameBound μ 8 K8) (hK8 : 0 ≤ K8) {η : ℝ} (hη : 0 < η)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1) (T : R → CmpTree ι) (des : R → ℕ → Bool)
    (W : R → ℕ → ι → ℝ) (Bc Tt : R → ℕ → ℝ)
    (hlin : ∀ r, ∀ i < (T r).dCount (des r) 0, ∀ x : ι → Bool,
      ((T r).dCmps (des r) (fun k => sgn (x k)) [] 0)[i]? =
        some (∑ k, W r i k * sgn (x k) + Bc r i, Tt r i))
    {α Δ : ℝ} (hα : ∀ r, ∑ i ∈ range ((T r).dCount (des r) 0),
      alarmRate (W r i) (Bc r i) (Tt r i) η (des r i) ≤ α)
    (hΔ : Δ ≤ eθ (fun θ => ∑ r, ρ r * evProb (prodLaw (μ θ)) (fun x => (T r).run (fun k => sgn (x k)) [])) -
      ∑ r, ρ r * evProb nullLaw (fun x => (T r).run (fun k => sgn (x k)) [])) :
    Δ - α ≤ K8 / η ^ 16 * ∑ r, ρ r * ((T r).dCount (des r) 0 : ℝ) := by
  have hc : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  -- on the designated path the alarm event is the Hoeffding event of `alarmRate_bound`
  have hdev : ∀ r, ∀ i < (T r).dCount (des r) 0, ∀ x : ι → Bool,
      (T r).devAt (des r) i (fun k => sgn (x k)) =
        (decide (Tt r i ≤ ∑ k, W r i k * sgn (x k) + Bc r i) != des r i) := by
    intro r i hi x
    simp only [CmpTree.devAt, hlin r i hi x]
  have hnull : ∀ r, ∀ i < (T r).dCount (des r) 0,
      evProb nullLaw (fun x => (T r).devAt (des r) i (fun k => sgn (x k))) ≤
        alarmRate (W r i) (Bc r i) (Tt r i) η (des r i) := by
    intro r i hi
    have h0 : |∑ k, W r i k * (fun _ : ι => (0 : ℝ)) k| ≤ η * Real.sqrt (∑ k, W r i k ^ 2) := by
      simp only [mul_zero, Finset.sum_const_zero, abs_zero]
      exact mul_nonneg hη.le (Real.sqrt_nonneg _)
    have key := alarmRate_bound (fun _ : ι => (0 : ℝ)) (fun _ => by simp) (W r i) (Bc r i) (Tt r i)
      hη.le h0 (des r i)
    simp only [hdev r i hi]
    exact key
  have hplant : ∀ r, ∀ i < (T r).dCount (des r) 0, ∀ θ ∉ linBad μ (W r i) η,
      evProb (prodLaw (μ θ)) (fun x => (T r).devAt (des r) i (fun k => sgn (x k))) ≤
        alarmRate (W r i) (Bc r i) (Tt r i) η (des r i) := by
    intro r i hi θ hθ
    have h0 : |∑ k, W r i k * μ θ k| ≤ η * Real.sqrt (∑ k, W r i k ^ 2) := by
      simp only [linBad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hθ
      exact hθ
    have key := alarmRate_bound (μ θ) (hμ1 θ) (W r i) (Bc r i) (Tt r i) hη.le h0 (des r i)
    simp only [hdev r i hi]
    exact key
  have hAT := alarm_theorem nullLaw (fun θ => prodLaw (μ θ)) nullLaw_isProb
    (fun θ => prodLaw_isProb (μ θ) (hμ1 θ)) ρ hρ0 hρ1 T des
    (fun r i => alarmRate (W r i) (Bc r i) (Tt r i) η (des r i)) (fun r i => linBad μ (W r i) η)
    hnull hplant hα hΔ
  refine le_trans hAT ?_
  -- per seed: the union of the bad sets has size at most `Q |Θ| K8/η¹⁶`
  have hper : ∀ r, ((((range ((T r).dCount (des r) 0)).biUnion (fun i => linBad μ (W r i) η)).card : ℝ) /
      Fintype.card Θ) ≤ K8 / η ^ 16 * ((T r).dCount (des r) 0 : ℝ) := by
    intro r
    rw [div_le_iff₀ hc]
    have h1 : (((range ((T r).dCount (des r) 0)).biUnion (fun i => linBad μ (W r i) η)).card : ℝ) ≤
        ∑ i ∈ range ((T r).dCount (des r) 0), ((linBad μ (W r i) η).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ i ∈ range ((T r).dCount (des r) 0), ((linBad μ (W r i) η).card : ℝ) ≤
        ∑ i ∈ range ((T r).dCount (des r) 0), (Fintype.card Θ * (K8 / η ^ 16)) :=
      Finset.sum_le_sum (fun i _ => linBad_card μ hF8 hK8 (W r i) hη)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    calc (((range ((T r).dCount (des r) 0)).biUnion (fun i => linBad μ (W r i) η)).card : ℝ)
        ≤ ((T r).dCount (des r) 0 : ℝ) * (Fintype.card Θ * (K8 / η ^ 16)) := h1.trans h2
      _ = K8 / η ^ 16 * ((T r).dCount (des r) 0 : ℝ) * Fintype.card Θ := by ring
  calc ∑ r, ρ r * ((((range ((T r).dCount (des r) 0)).biUnion (fun i => linBad μ (W r i) η)).card : ℝ) /
        Fintype.card Θ)
      ≤ ∑ r, ρ r * (K8 / η ^ 16 * ((T r).dCount (des r) 0 : ℝ)) :=
        Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hper r) (hρ0 r))
    _ = K8 / η ^ 16 * ∑ r, ρ r * ((T r).dCount (des r) 0 : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun r _ => by ring)

end GwExponent.Algebra
