-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetW
import GwExponent.Algebra.PipeChernoff
import GwExponent.Algebra.SpreadCriteria

/-!
# Planted pass probability of the scan statistic (package `DetPlanted`)

For a label `θ` with `|μ_{θ,i}| ≤ 1` and `t ≤ ‖μ_θ‖`:
`E_θ f = F(μ_θ) ≥ P_θ(S_θ ≥ t) ≥ 1 - e^{-(‖μ_θ‖ - t)²/2}`.
(`E_θ S_θ = ⟨w_θ, μ_θ⟩ = ‖μ_θ‖`; Hoeffding lower tail = upper tail of `-S_θ`.)

Source: brief of part Det, item 1; `PipeChernoff.prodLaw_lin_tail` applied to `-w_θ`.

Proof plan. Write `H = √(∑ μ θ i²)`, `S = scanScore μ θ`, `P = prodLaw (μ θ)`.
* Lower tail: `prodLaw_lin_tail (μ θ) (fun i => -scanW μ θ i) (hμ) (hw) (-t) (hle)` with
  `hw : ∑ (-w)² = ∑ w² ≤ 1` (`neg_sq`, `scanW_normSq_le`), `hle : ∑ (-w) μ = -H ≤ -t`
  (`Finset.sum_neg_distrib`, `neg_mul`, `scanW_dot`). It gives
  `evProb P (decide (-t ≤ ∑ -w sgn)) ≤ exp(-(-t - (-H))²/2) = exp(-(H - t)²/2)` (`ring_nf` on the exponent).
* Pointwise: `1 - 1[-t ≤ -S x] ≤ 1[t ≤ S x] ≤ scanFun μ t x` (`scanFun_ge`; case split on `t ≤ S x`; note
  `∑ -w sgn = -S` by `Finset.sum_neg_distrib`).
* Integrate: `mlExt f (μ θ) = expect P f ≥ expect P (1 - 1[-t ≤ -S]) = 1 - evProb P (…)`
  (`P ≥ 0`: `prodLaw_nonneg` (SpreadCriteria) with `hμ`; `∑ P = 1`: `prodLaw_sum_one`; `Finset.sum_le_sum`,
  `Finset.sum_sub_distrib`, `mul_sub`, `mul_one`; `expect P (indicator) = evProb P (decide …)` as in `DetNull`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem scan_planted_ge (μ : Θ → ι → ℝ) (θ : Θ) (hμ : ∀ i, |μ θ i| ≤ 1) {t : ℝ}
    (ht : t ≤ Real.sqrt (∑ i, μ θ i ^ 2)) :
    1 - Real.exp (-(Real.sqrt (∑ i, μ θ i ^ 2) - t) ^ 2 / 2) ≤ mlExt (scanFun μ t) (μ θ) := by
  -- Abbreviations: `H = ‖μ_θ‖`, `P = prodLaw (μ θ)`, `A` = the event `t ≤ S_θ` written with `-w`.
  set H := Real.sqrt (∑ i, μ θ i ^ 2) with hH
  set P := prodLaw (μ θ) with hP
  have hPnn : ∀ x, 0 ≤ P x := fun x => prodLaw_nonneg (μ θ) (fun i => hμ i) x
  have hP1 : ∑ x, P x = 1 := prodLaw_sum_one (μ θ)
  -- Hoeffding lower tail: the event `-t ≤ -S_θ` (i.e. `t ≤ S_θ` reflected) has small probability.
  have hw : ∑ i, (-scanW μ θ i) ^ 2 ≤ 1 := by
    simpa only [neg_sq] using scanW_normSq_le μ θ
  have hdot : ∑ i, -scanW μ θ i * μ θ i = -H := by
    simp only [neg_mul, Finset.sum_neg_distrib, scanW_dot]
    rfl
  have hle : ∑ i, -scanW μ θ i * μ θ i ≤ -t := by
    rw [hdot]; linarith
  have htail : evProb P (fun x => decide (-t ≤ ∑ i, -scanW μ θ i * sgn (x i))) ≤
      Real.exp (-(-t - ∑ i, -scanW μ θ i * μ θ i) ^ 2 / 2) :=
    prodLaw_lin_tail (μ θ) (fun i => -scanW μ θ i) (fun i => hμ i) hw (-t) hle
  have hexp : -(-t - ∑ i, -scanW μ θ i * μ θ i) ^ 2 / 2 = -(H - t) ^ 2 / 2 := by
    rw [hdot]; ring
  rw [hexp] at htail
  -- Pointwise: the score `∑ -w sgn` is `-S_θ`, and off the event `t ≤ S_θ` the scan statistic is `1`.
  have hscore : ∀ x, ∑ i, -scanW μ θ i * sgn (x i) = -scanScore μ θ x := by
    intro x
    unfold scanScore
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hpt : ∀ x, P x - (if -t ≤ ∑ i, -scanW μ θ i * sgn (x i) then P x else 0) ≤
      P x * scanFun μ t x := by
    intro x
    by_cases h : -t ≤ ∑ i, -scanW μ θ i * sgn (x i)
    · rw [if_pos h]
      have hf : 0 ≤ P x * scanFun μ t x := mul_nonneg (hPnn x) (scanFun_mem μ t x).1
      linarith
    · rw [if_neg h]
      have hS : t ≤ scanScore μ θ x := by
        rw [hscore x] at h
        linarith [not_le.mp h]
      have hge := scanFun_ge μ t θ x
      rw [if_pos hS] at hge
      have := mul_le_mul_of_nonneg_left hge (hPnn x)
      linarith
  -- Sum the pointwise bound against `P`.
  have hsum : ∑ x, (P x - (if -t ≤ ∑ i, -scanW μ θ i * sgn (x i) then P x else 0)) ≤
      ∑ x, P x * scanFun μ t x := Finset.sum_le_sum (fun x _ => hpt x)
  rw [Finset.sum_sub_distrib, hP1] at hsum
  have hev : ∑ x, (if -t ≤ ∑ i, -scanW μ θ i * sgn (x i) then P x else 0) =
      evProb P (fun x => decide (-t ≤ ∑ i, -scanW μ θ i * sgn (x i))) := by
    unfold evProb
    exact Finset.sum_congr rfl (fun x _ => by simp)
  rw [hev] at hsum
  have hgoal : mlExt (scanFun μ t) (μ θ) = ∑ x, P x * scanFun μ t x := by
    rfl
  rw [hgoal]
  linarith

end GwExponent.Algebra
