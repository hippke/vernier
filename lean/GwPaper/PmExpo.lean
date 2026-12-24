-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# PmExpo: exponents from doubling factors

Source: paper Sect. 3.1: "Doubling T doubles D² at 64 times the templates, whereas doubling the summed segment count
L/T raises D² by √2 at 8 times the templates ... Sensitivity therefore grows as the twelfth root of the template count along
either axis, while below the f̈-resolution span incoherent sums grow only as D⁴ against D⁶ for coherent merges".
If each doubling multiplies templates by `a` and `D²` by `b > 1`, then along the doubling sequence templates `= K₀ (D²/D₀²)^(log a/log b)`,
i.e. templates `∝ D^(2 log a / log b)`: `(64, 2) → 12`, `(8, √2) → 12`, `(2, √2) → 4` (f̈ unresolved: only the factor 2 of ḟ),
`(8, 2) → 6` (coherent with f̈ unresolved: factors 2 and 4 of f and ḟ).

Proof plan:
* `doubling_law`: `(b^n)^(log a/log b) = exp(n log b · log a/log b) = a^n` (`Real.rpow_def_of_pos`, `Real.log_pow`,
  `Real.log_pos hb`, `field_simp`, `Real.exp_log`/`Real.exp_nat_mul`); `mul_div_assoc`, `div_self`.
* `exponent_values`: `Real.log_pow` (`64 = 2^6`, `8 = 2^3`), `Real.log_sqrt` (`log √2 = log 2 / 2`), `Real.log_pos one_lt_two`,
  `field_simp; ring`/`norm_num`.

Helper lemmas: `private` or prefix `pmExpo_`.
-/

open Real

noncomputable section

namespace GwPaper.Pm

theorem doubling_law (a b K0 Dsq0 : ℝ) (ha : 0 < a) (hb : 1 < b) (hD : 0 < Dsq0) (n : ℕ) :
    a ^ n * K0 = K0 * (b ^ n * Dsq0 / Dsq0) ^ (Real.log a / Real.log b) := by
  have hD0 : Dsq0 ≠ 0 := ne_of_gt hD
  have hbpos : 0 < b := by linarith
  have hdiv : b ^ n * Dsq0 / Dsq0 = b ^ n := by
    field_simp
  have hbn : 0 < b ^ n := pow_pos hbpos n
  have hlb : Real.log b ≠ 0 := ne_of_gt (Real.log_pos hb)
  have hexp : Real.log (b ^ n) * (Real.log a / Real.log b) = (n : ℝ) * Real.log a := by
    rw [Real.log_pow]
    field_simp
  rw [hdiv, Real.rpow_def_of_pos hbn, hexp, Real.exp_natCast_mul, Real.exp_log ha]
  ring

theorem exponent_values :
    2 * Real.log 64 / Real.log 2 = 12 ∧ 2 * Real.log 8 / Real.log √2 = 12 ∧
      2 * Real.log 2 / Real.log √2 = 4 ∧ 2 * Real.log 8 / Real.log 2 = 6 := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hs : Real.log √2 = Real.log 2 / 2 := Real.log_sqrt (by norm_num)
  have hsne : Real.log 2 / 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h64]
    field_simp
    ring
  · rw [h8, hs]
    field_simp
    ring
  · rw [hs]
    field_simp
    ring
  · rw [h8]
    field_simp
    ring

end GwPaper.Pm
