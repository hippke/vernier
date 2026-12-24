-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfDefs

/-!
# Tf package `TfLeafSig` (numeric leaf: the executed segment phase errors)

Statement: `sigmaE 4 (tfY k) (tfZ k) ≤ tfSig k` for `k ≤ 1`, i.e.
`sigmaE 4 2 1 = 0.343605287488... ≤ 0.3437` and `sigmaE 4 1 (1/50) = 0.255610180816... ≤ 0.2557`
(mpmath 50 digits; margins 9.5e-5, 9.0e-5).

Proof plan (~50 lines). `interval_cases k` (`k ≤ 1`), `simp [tfY, tfZ, tfSig, tfTwo]`, `unfold sigmaE`.
`Real.sqrt_le_left`/`Real.sqrt_le_sqrt` reduce to `(a + b)^2 + c^2 ≤ s^2` with `a = π/(4√12)`, `b = π z/(6√448)`,
`c = π y/(2√180)`: bound `π ≤ 3.1416` (`Real.pi_lt_d4`-type, Mathlib `Real.pi_lt_3141593`) and the square roots from
below: `√12 ≥ 3.4641` (`Real.le_sqrt` with `3.4641² ≤ 12`), `√448 ≥ 21.166`, `√180 ≥ 13.416`; each term is then a
rational upper bound (`div_le_div` with positive denominators) and `norm_num` closes `(a⁺ + b⁺)² + c⁺² ≤ s²`
(stage 0: 0.118069 ≤ 0.118130; stage 1: 0.065343 ≤ 0.065382).
-/

namespace GwPaper.Ct

lemma tfl_sqrt12 : (3.4641:ℝ) ≤ √12 :=
  (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

lemma tfl_sqrt448 : (21.166:ℝ) ≤ √448 :=
  (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

lemma tfl_sqrt180 : (13.416:ℝ) ≤ √180 :=
  (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

lemma tfl_key (y z s : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : 0 ≤ s)
    (h : (3.1416 / (4 * 3.4641) + 3.1416 * z / (6 * 21.166)) ^ 2
          + (3.1416 * y / (2 * 13.416)) ^ 2 ≤ s ^ 2) :
    sigmaE 4 y z ≤ s := by
  unfold sigmaE
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi' : Real.pi ≤ 3.1416 := Real.pi_lt_d4.le
  have h1 : Real.pi / (4 * √12) ≤ 3.1416 / (4 * 3.4641) := by
    gcongr; exact tfl_sqrt12
  have h2 : Real.pi * z / (6 * √448) ≤ 3.1416 * z / (6 * 21.166) := by
    gcongr; exact tfl_sqrt448
  have h3 : Real.pi * y / (2 * √180) ≤ 3.1416 * y / (2 * 13.416) := by
    gcongr; exact tfl_sqrt180
  have hX0 : 0 ≤ Real.pi / (4 * √12) + Real.pi * z / (6 * √448) :=
    add_nonneg (div_nonneg hpi.le (by positivity))
      (div_nonneg (mul_nonneg hpi.le hz) (by positivity))
  have hY0 : 0 ≤ Real.pi * y / (2 * √180) :=
    div_nonneg (mul_nonneg hpi.le hy) (by positivity)
  have hXb := add_le_add h1 h2
  have hX2 : (Real.pi / (4 * √12) + Real.pi * z / (6 * √448)) ^ 2
      ≤ (3.1416 / (4 * 3.4641) + 3.1416 * z / (6 * 21.166)) ^ 2 :=
    pow_le_pow_left₀ hX0 hXb 2
  have hY2 : (Real.pi * y / (2 * √180)) ^ 2 ≤ (3.1416 * y / (2 * 13.416)) ^ 2 :=
    pow_le_pow_left₀ hY0 h3 2
  exact (Real.sqrt_le_left hs).mpr (le_trans (add_le_add hX2 hY2) h)

theorem tf_sig_leaf : ∀ k ≤ 1, sigmaE 4 (tfY k) (tfZ k) ≤ tfSig k := by
  intro k hk
  interval_cases k
  · simp only [tfY, tfZ, tfSig, tfTwo_zero]
    exact tfl_key 2 1 (3437 / 10 ^ 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · simp only [tfY, tfZ, tfSig, tfTwo_one]
    exact tfl_key 1 (1 / 50) (2557 / 10 ^ 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

end GwPaper.Ct
