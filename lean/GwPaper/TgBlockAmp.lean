-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: coherent-block amplitude bound (R9 Lemma C2)

Sub-part Tg (group Ct), package `TgBlockAmp`. Shared definitions: `TgDefs.lean`.
Source: the R9 FDMT / coherent-block notes, Lemma C2 (used by the FDMT-SUBCOH, N2 SUBCOH-SC/D4 and N3 SC stages): `|(1/G) sum e^{i X_s} mu_s| >= r - V/2 - iota sqrt V`.

## Statement
For weights `v` (a probability vector on `B`), complex segment amplitudes `μ_s` with `r ≤ Re μ_s ≤ 1`,
`|Im μ_s| ≤ ι`, and real block phase errors `X_s` with `Σ v_s X_s² ≤ V`:
`r - V/2 - ι√V ≤ ‖Σ v_s e^{iX_s} μ_s‖`. (The R9 statement asks for a zero-mean `X`; only the mean square is used.)

## Proof plan
1. `‖z‖ ≥ Re z` (`Complex.re_le_norm`); `Re(e^{iX} μ) = Re μ cos X - Im μ sin X` (`Complex.exp_mul_I`,
   `Complex.mul_re`, `Complex.cos_ofReal_re`, ...).
2. Termwise: `Re μ cos X = Re μ - Re μ (1 - cos X) ≥ Re μ - X²/2` (`Real.one_sub_cos_le`-type bound
   `1 - cos X ≤ X²/2`: Mathlib `Real.one_sub_sq_div_two_le_cos`; `Re μ ≤ 1`, `1 - cos X ≥ 0`),
   `-Im μ sin X ≥ -ι|X|` (`Real.abs_sin_le_abs`, `abs_mul`).
3. Sum with weights (`Finset.sum_le_sum`, `Finset.mul_sum`): `Σ v Re μ ≥ r`, `Σ v X²/2 ≤ V/2`,
   `Σ v |X| ≤ √(Σ v X²) ≤ √V` (weighted Cauchy-Schwarz: `Finset.inner_mul_le_norm_mul_norm` or
   `Real.add_pow_le_pow_mul_pow_of_sq_le_sq`; simplest: `Σ v|X| ≤ √(Σ v)·√(Σ v X²)` via
   `Finset.sum_mul_sq_le_sq_mul_sq` with `√v`, `√v |X|`), `Real.sqrt_le_sqrt`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_block_amp {ι : Type*} (B : Finset ι) (v : ι → ℝ) (hv0 : ∀ s ∈ B, 0 ≤ v s) (hv1 : ∑ s ∈ B, v s = 1)
    (μ : ι → ℂ) (X : ι → ℝ) (r io V : ℝ)
    (hre : ∀ s ∈ B, r ≤ (μ s).re) (hre1 : ∀ s ∈ B, (μ s).re ≤ 1) (him : ∀ s ∈ B, |(μ s).im| ≤ io)
    (hV : ∑ s ∈ B, v s * X s ^ 2 ≤ V) :
    r - V / 2 - io * Real.sqrt V ≤ ‖∑ s ∈ B, (v s : ℂ) * Complex.exp (Complex.I * (X s : ℂ)) * μ s‖ := by
  -- B is nonempty (the weights sum to 1), so `io ≥ |Im μ_s| ≥ 0`
  have hBne : B.Nonempty := by
    rcases B.eq_empty_or_nonempty with h | h
    · simp [h] at hv1
    · exact h
  obtain ⟨s0, hs0⟩ := hBne
  have hio0 : 0 ≤ io := (abs_nonneg _).trans (him s0 hs0)
  -- pointwise: Re(e^{iX} μ) = cos X · Re μ - sin X · Im μ ≥ Re μ - X²/2 - io |X|
  have hpt : ∀ s ∈ B, (μ s).re - X s ^ 2 / 2 - io * |X s| ≤
      (Complex.exp (Complex.I * (X s : ℂ)) * μ s).re := by
    intro s hs
    have hE : (Complex.exp (Complex.I * (X s : ℂ)) * μ s).re
        = Real.cos (X s) * (μ s).re - Real.sin (X s) * (μ s).im := by
      rw [show Complex.I * (X s : ℂ) = (X s : ℂ) * Complex.I from mul_comm _ _,
        Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos1 : Real.cos (X s) ≤ 1 := Real.cos_le_one _
    have hcos2 : 1 - X s ^ 2 / 2 ≤ Real.cos (X s) := Real.one_sub_sq_div_two_le_cos
    have hre1' := hre1 s hs
    have hpart1 : (μ s).re - X s ^ 2 / 2 ≤ Real.cos (X s) * (μ s).re := by
      rcases le_total 0 (μ s).re with ha | ha
      · nlinarith [mul_nonneg (sub_nonneg.2 hre1') (sub_nonneg.2 hcos1), sq_nonneg (X s)]
      · nlinarith [mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 hcos1), sq_nonneg (X s)]
    have habs : |Real.sin (X s) * (μ s).im| ≤ |X s| * io := by
      rw [abs_mul]
      exact mul_le_mul Real.abs_sin_le_abs (him s hs) (abs_nonneg _) (abs_nonneg _)
    have hpart2 : -(|X s| * io) ≤ -(Real.sin (X s) * (μ s).im) := by
      have := le_abs_self (Real.sin (X s) * (μ s).im)
      linarith [le_trans this habs]
    rw [hE]
    nlinarith [hpart1, hpart2]
  -- real part of the full sum
  have hz : (∑ s ∈ B, (v s : ℂ) * Complex.exp (Complex.I * (X s : ℂ)) * μ s).re
      = ∑ s ∈ B, v s * (Complex.exp (Complex.I * (X s : ℂ)) * μ s).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [mul_assoc, Complex.re_ofReal_mul]
  have hsum : ∑ s ∈ B, v s * ((μ s).re - X s ^ 2 / 2 - io * |X s|) ≤
      ∑ s ∈ B, v s * (Complex.exp (Complex.I * (X s : ℂ)) * μ s).re :=
    Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hpt s hs) (hv0 s hs)
  have hL : ∑ s ∈ B, v s * ((μ s).re - X s ^ 2 / 2 - io * |X s|)
      = ∑ s ∈ B, v s * (μ s).re - (1 / 2) * ∑ s ∈ B, v s * X s ^ 2
        - io * ∑ s ∈ B, v s * |X s| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  -- the three sums
  have h1 : r ≤ ∑ s ∈ B, v s * (μ s).re := by
    calc r = ∑ s ∈ B, v s * r := by rw [← Finset.sum_mul, hv1, one_mul]
      _ ≤ ∑ s ∈ B, v s * (μ s).re :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hre s hs) (hv0 s hs)
  have h2 : ∑ s ∈ B, v s * X s ^ 2 ≤ V := hV
  have h3 : ∑ s ∈ B, v s * |X s| ≤ Real.sqrt V := by
    have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul B (r := fun s => v s * |X s|) (f := v)
      (g := fun s => v s * X s ^ 2) hv0 (fun s hs => mul_nonneg (hv0 s hs) (sq_nonneg _))
      (fun s hs => le_of_eq (by simp only [mul_pow, sq_abs]; ring))
    rw [hv1, one_mul] at hcs
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt (le_trans hcs h2))
  -- conclude
  have hre_lb : r - V / 2 - io * Real.sqrt V ≤ (∑ s ∈ B, (v s : ℂ) * Complex.exp (Complex.I * (X s : ℂ)) * μ s).re := by
    rw [hz]
    have hm : io * ∑ s ∈ B, v s * |X s| ≤ io * Real.sqrt V := mul_le_mul_of_nonneg_left h3 hio0
    linarith
  exact le_trans hre_lb (Complex.re_le_norm _)

end GwPaper.Ct
