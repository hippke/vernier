-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: RMS of the block-midpoint phase error (AZF Lemma Z2, continuous model)

Sub-part Tg (group Ct), package `TgBlockRms`. Shared definitions: `TgDefs.lean`.
Source: the R9 FDMT / coherent-block notes, Lemma Z2: `sigma_b <= 2 pi Delta f h_b/sqrt 12 + pi |Delta fd| h_b^2/sqrt 180`.

## Statement
On a block of length `h > 0` (time `τ ∈ [-h/2, h/2]` from the block midpoint) the phase error
`2π p τ + π q (τ² - h²/12)` has mean `0` and mean square `(2πp)² h²/12 + (πq)² h⁴/180`, so its RMS is at most
`2π|p| h/√12 + π|q| h²/√180`.

## Proof plan
* `intervalIntegral.integral_comp_mul_left`-free: expand the square (`ring_nf`), `integral_pow`, `integral_id`,
  `integral_const`, `intervalIntegral.integral_add/sub/const_mul`, `norm_num`, `field_simp`, `ring`.
* RMS: `Real.sqrt_le_sqrt` + `Real.sqrt_le_left`-free route: `√(A² + B²) ≤ |A| + |B|` (`Real.sqrt_le_sqrt`,
  `Real.sqrt_sq`, `(|A|+|B|)² ≥ A² + B²`), with `A = 2π|p|h/√12`, `B = π|q|h²/√180` (`Real.sq_sqrt`, `div_pow`).
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

/-- Integral of a polynomial of degree ≤ 4 over the block `[-h/2, h/2]`. -/
theorem tg_int_poly (h K0 K1 K2 K3 K4 : ℝ) :
    ∫ τ in (-(h / 2))..(h / 2), (K0 + K1 * τ + K2 * τ ^ 2 + K3 * τ ^ 3 + K4 * τ ^ 4)
      = K0 * h + K2 * h ^ 3 / 12 + K4 * h ^ 5 / 80 := by
  have hk0 : ∫ τ in (-(h / 2))..(h / 2), K0 = K0 * h := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hk1 : ∫ τ in (-(h / 2))..(h / 2), K1 * τ = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hk2 : ∫ τ in (-(h / 2))..(h / 2), K2 * τ ^ 2 = K2 * h ^ 3 / 12 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  have hk3 : ∫ τ in (-(h / 2))..(h / 2), K3 * τ ^ 3 = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  have hk4 : ∫ τ in (-(h / 2))..(h / 2), K4 * τ ^ 4 = K4 * h ^ 5 / 80 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  have ic : ∀ (K : ℝ) (k : ℕ), IntervalIntegrable (fun τ : ℝ => K * τ ^ k) volume (-(h / 2)) (h / 2) :=
    fun K k => (by fun_prop : Continuous _).intervalIntegrable _ _
  have ic1 : IntervalIntegrable (fun τ : ℝ => K1 * τ) volume (-(h / 2)) (h / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have ic0 : IntervalIntegrable (fun _ : ℝ => K0) volume (-(h / 2)) (h / 2) := intervalIntegrable_const
  rw [intervalIntegral.integral_add (((ic0.add ic1).add (ic K2 2)).add (ic K3 3)) (ic K4 4),
    intervalIntegral.integral_add ((ic0.add ic1).add (ic K2 2)) (ic K3 3),
    intervalIntegral.integral_add (ic0.add ic1) (ic K2 2),
    intervalIntegral.integral_add ic0 ic1, hk0, hk1, hk2, hk3, hk4]
  ring

theorem tg_block_mean (h p q : ℝ) :
    ∫ τ in (-(h / 2))..(h / 2), (2 * Real.pi * p * τ + Real.pi * q * (τ ^ 2 - h ^ 2 / 12)) = 0 := by
  have e : ∀ τ : ℝ, 2 * Real.pi * p * τ + Real.pi * q * (τ ^ 2 - h ^ 2 / 12)
      = (-(Real.pi * q * (h ^ 2 / 12))) + (2 * Real.pi * p) * τ + (Real.pi * q) * τ ^ 2
        + 0 * τ ^ 3 + 0 * τ ^ 4 := by
    intro τ; ring
  simp only [e]
  rw [tg_int_poly]
  ring

theorem tg_block_ms (h p q : ℝ) (hh : 0 < h) :
    (∫ τ in (-(h / 2))..(h / 2), (2 * Real.pi * p * τ + Real.pi * q * (τ ^ 2 - h ^ 2 / 12)) ^ 2) / h =
      (2 * Real.pi * p) ^ 2 * h ^ 2 / 12 + (Real.pi * q) ^ 2 * h ^ 4 / 180 := by
  have e : ∀ τ : ℝ, (2 * Real.pi * p * τ + Real.pi * q * (τ ^ 2 - h ^ 2 / 12)) ^ 2
      = (Real.pi * q) ^ 2 * (h ^ 2 / 12) ^ 2
        + (-(2 * (2 * Real.pi * p) * (Real.pi * q) * (h ^ 2 / 12))) * τ
        + ((2 * Real.pi * p) ^ 2 - 2 * (Real.pi * q) ^ 2 * (h ^ 2 / 12)) * τ ^ 2
        + (2 * (2 * Real.pi * p) * (Real.pi * q)) * τ ^ 3
        + (Real.pi * q) ^ 2 * τ ^ 4 := by
    intro τ; ring
  simp only [e]
  rw [tg_int_poly]
  field_simp
  ring

theorem tg_block_sigma (h p q : ℝ) (hh : 0 < h) :
    Real.sqrt ((∫ τ in (-(h / 2))..(h / 2), (2 * Real.pi * p * τ + Real.pi * q * (τ ^ 2 - h ^ 2 / 12)) ^ 2) / h) ≤
      2 * Real.pi * |p| * h / Real.sqrt 12 + Real.pi * |q| * h ^ 2 / Real.sqrt 180 := by
  rw [tg_block_ms h p q hh]
  have s12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have s180 : Real.sqrt 180 ^ 2 = 180 := Real.sq_sqrt (by norm_num)
  have hA2 : (2 * Real.pi * |p| * h / Real.sqrt 12) ^ 2 = (2 * Real.pi * p) ^ 2 * h ^ 2 / 12 := by
    have : (2 * Real.pi * |p| * h) ^ 2 = (2 * Real.pi * p) ^ 2 * h ^ 2 := by
      rw [show (2 * Real.pi * |p| * h) ^ 2 = (2 * Real.pi) ^ 2 * |p| ^ 2 * h ^ 2 by ring, sq_abs]
      ring
    rw [div_pow, this, s12]
  have hB2 : (Real.pi * |q| * h ^ 2 / Real.sqrt 180) ^ 2 = (Real.pi * q) ^ 2 * h ^ 4 / 180 := by
    have : (Real.pi * |q| * h ^ 2) ^ 2 = (Real.pi * q) ^ 2 * h ^ 4 := by
      rw [show (Real.pi * |q| * h ^ 2) ^ 2 = Real.pi ^ 2 * |q| ^ 2 * h ^ 4 by ring, sq_abs]
      ring
    rw [div_pow, this, s180]
  have hA0 : 0 ≤ 2 * Real.pi * |p| * h / Real.sqrt 12 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (abs_nonneg p)) hh.le)
      (Real.sqrt_nonneg _)
  have hB0 : 0 ≤ Real.pi * |q| * h ^ 2 / Real.sqrt 180 :=
    div_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg q)) (by positivity)) (Real.sqrt_nonneg _)
  have key : (2 * Real.pi * p) ^ 2 * h ^ 2 / 12 + (Real.pi * q) ^ 2 * h ^ 4 / 180
      ≤ (2 * Real.pi * |p| * h / Real.sqrt 12 + Real.pi * |q| * h ^ 2 / Real.sqrt 180) ^ 2 := by
    rw [← hA2, ← hB2]
    nlinarith [mul_nonneg hA0 hB0]
  calc Real.sqrt ((2 * Real.pi * p) ^ 2 * h ^ 2 / 12 + (Real.pi * q) ^ 2 * h ^ 4 / 180)
      ≤ Real.sqrt ((2 * Real.pi * |p| * h / Real.sqrt 12 + Real.pi * |q| * h ^ 2 / Real.sqrt 180) ^ 2) :=
        Real.sqrt_le_sqrt key
    _ = 2 * Real.pi * |p| * h / Real.sqrt 12 + Real.pi * |q| * h ^ 2 / Real.sqrt 180 :=
        Real.sqrt_sq (add_nonneg hA0 hB0)

end GwPaper.Ct
