-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetNull
import GwExponent.Algebra.DetPlanted
import GwExponent.Algebra.DetSpreadAux

/-!
# Mean shift of the scan statistic (package `DetGap`)

If all `|μ_{θ,i}| ≤ 1`, `0 ≤ t ≤ H₀` and `H₀ ≤ ‖μ_θ‖` for every label, then
`Δ = gap μ f ≥ 1 - e^{-(H₀ - t)²/2} - |Θ| e^{-t²/2}`.

Source: brief of part Det, item 1.

Proof plan.
* `hN : card Θ ≠ 0` from `Nonempty Θ` (`Fintype.card_ne_zero`).
* `gap μ f = eθ (fun θ => mlExt f (μ θ)) - mlExt f 0` (`gap`, `shift`, `eθ`, `Finset.sum_sub_distrib`,
  `Finset.sum_const`, `card_univ`, `nsmul_eq_mul`, `field_simp` with `hN`).
* Per label: `scan_planted_ge μ θ (hμ θ) (ht ≤ H₀ ≤ ‖μ_θ‖)` and
  `exp(-(‖μ_θ‖ - t)²/2) ≤ exp(-(H₀ - t)²/2)` (`Real.exp_le_exp`; `0 ≤ H₀ - t ≤ ‖μ_θ‖ - t`, `pow_le_pow_left₀`,
  `neg_div`, `neg_le_neg`). So each `mlExt f (μ θ) ≥ 1 - e^{-(H₀-t)²/2}` and so is `eθ` of them
  (`Finset.sum_le_sum`, divide by `card Θ > 0`: `le_div_iff₀`).
* Null: `mlExt f 0 = expect nullLaw f` (`mlExt_zero_eq_expect_null`) `≤ |Θ| e^{-t²/2}` (`scan_null_le μ ht`).
* `linarith`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Per-label bound: under `t ≤ H₀ ≤ ‖μ_θ‖`, the planted scan statistic of label `θ` is at least
`1 - e^{-(H₀ - t)²/2}`. -/
private theorem scan_planted_ge_H0 (μ : Θ → ι → ℝ) (hμ : ∀ θ i, |μ θ i| ≤ 1) {t H0 : ℝ}
    (htH : t ≤ H0) (hH : ∀ θ, H0 ≤ Real.sqrt (∑ i, μ θ i ^ 2)) (θ : Θ) :
    1 - Real.exp (-(H0 - t) ^ 2 / 2) ≤ mlExt (scanFun μ t) (μ θ) := by
  have h1 := scan_planted_ge μ θ (hμ θ) (htH.trans (hH θ))
  have h2 : (H0 - t) ^ 2 ≤ (Real.sqrt (∑ i, μ θ i ^ 2) - t) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [hH θ]) 2
  have h3 : -(Real.sqrt (∑ i, μ θ i ^ 2) - t) ^ 2 / 2 ≤ -(H0 - t) ^ 2 / 2 := by linarith
  have h4 := Real.exp_le_exp.mpr h3
  linarith

theorem scan_gap_ge [Nonempty Θ] (μ : Θ → ι → ℝ) (hμ : ∀ θ i, |μ θ i| ≤ 1) {t H0 : ℝ} (ht : 0 ≤ t)
    (htH : t ≤ H0) (hH : ∀ θ, H0 ≤ Real.sqrt (∑ i, μ θ i ^ 2)) :
    1 - Real.exp (-(H0 - t) ^ 2 / 2) - (Fintype.card Θ : ℝ) * Real.exp (-t ^ 2 / 2) ≤
      gap μ (scanFun μ t) := by
  have hNpos : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
  have hN : (Fintype.card Θ : ℝ) ≠ 0 := ne_of_gt hNpos
  -- `gap` is the average of the label shifts, i.e. the label mean minus the null value.
  have hgap : gap μ (scanFun μ t) =
      (∑ θ, mlExt (scanFun μ t) (μ θ)) / (Fintype.card Θ : ℝ) - mlExt (scanFun μ t) 0 := by
    simp only [gap, eθ, shift]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hN]
  -- Planted side: every label contributes at least `1 - e^{-(H₀-t)²/2}`.
  have hsum : ∑ _θ : Θ, (1 - Real.exp (-(H0 - t) ^ 2 / 2)) ≤ ∑ θ, mlExt (scanFun μ t) (μ θ) :=
    Finset.sum_le_sum fun θ _ => scan_planted_ge_H0 μ hμ htH hH θ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hmean : 1 - Real.exp (-(H0 - t) ^ 2 / 2) ≤
      (∑ θ, mlExt (scanFun μ t) (μ θ)) / (Fintype.card Θ : ℝ) := by
    rw [le_div_iff₀ hNpos]
    linarith
  -- Null side: `mlExt f 0 = E₀ f ≤ |Θ| e^{-t²/2}`.
  have hnull : mlExt (scanFun μ t) 0 ≤ (Fintype.card Θ : ℝ) * Real.exp (-t ^ 2 / 2) := by
    rw [mlExt_zero_eq_expect_null]
    exact scan_null_le μ ht
  rw [hgap]
  linarith

end GwExponent.Algebra
