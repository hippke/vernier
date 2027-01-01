-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: moments of the uniform segment law

Sub-part Tg (group Ct), package `TgSegUnif`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S4 (`|da/dx| <= 2 pi E|u| = pi/2`, `|da/dy| <= pi E u^2 = pi/12`), the N2-family notes SC-A item 3 (`||u||_2 = 1/sqrt 12`, `||u^2 - 1/12||_2 = 1/sqrt 180`), R3 Lemma M (`zeta = pi|z|/(24 sqrt 7)`).

## Statement
`segUnif` (Lebesgue measure on `[-1/2, 1/2]`) is a probability measure carried by `[-1/2, 1/2]`, with
`∫|u| = 1/4`, `∫u² = 1/12`, `∫|u|³ = 1/32`, `∫(u² - 1/12)² = 1/180`, `∫|u² - 1/12| = 1/(9√3)`.

## Proof plan
* `tg_segUnif_prob`: `isProbabilityMeasure_iff`, `Measure.restrict_apply_univ`, `Real.volume_Icc`, `norm_num`.
* `tg_segUnif_supp`: `Measure.restrict_apply` (`measurableSet_Icc.compl`), `Set.compl_inter_self`, `measure_empty`.
* moments: `integral_restrict` to `∫ u in Icc (-1/2) (1/2), f u`, then `integral_Icc_eq_integral_Ioc`,
  `intervalIntegral.integral_of_le`, split at `0` (`intervalIntegral.integral_add_adjacent_intervals`) for the
  absolute values; on each piece `|u| = ±u` (`intervalIntegral.integral_congr` with `abs_of_nonneg`/`abs_of_nonpos`)
  and `integral_pow`/`integral_id`, `norm_num`. For `|u² - 1/12|` split at `±1/√12` (`u0 = 1/(2√3)`), each piece a
  polynomial; the total is `4 u0/9 · ... = 1/(9√3)` (sympy: `2*(2*u0/18)`, `u0 = 1/sqrt(12)`); use
  `Real.sq_sqrt`, `Real.sqrt_mul_self`, `field_simp`, `ring_nf`, `nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_int_unif (f : ℝ → ℝ) :
    ∫ u, f u ∂segUnif = ∫ u in (-(1/2):ℝ)..(1/2), f u := by
  unfold segUnif
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]

theorem tg_iq (a b : ℝ) :
    ∫ u in a..b, (u ^ 2 - 1 / 12) = (b ^ 3 - a ^ 3) / 3 - (b - a) / 12 := by
  rw [intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b), integral_pow]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  norm_num
  ring

theorem tg_segUnif_prob : IsProbabilityMeasure segUnif := by
  constructor
  unfold segUnif
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

theorem tg_segUnif_supp : segUnif (Icc (-(1 / 2 : ℝ)) (1 / 2))ᶜ = 0 := by
  unfold segUnif
  rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]

theorem tg_segUnif_abs : ∫ u, |u| ∂segUnif = 1 / 4 := by
  rw [tg_int_unif, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (continuous_abs.intervalIntegrable _ _) (continuous_abs.intervalIntegrable _ _)]
  have h1 : ∫ u in (-(1/2):ℝ)..0, |u| = ∫ u in (-(1/2):ℝ)..0, -u :=
    intervalIntegral.integral_congr (fun u hu => by
      rw [Set.uIcc_of_le (by norm_num)] at hu
      exact abs_of_nonpos hu.2)
  have h2 : ∫ u in (0:ℝ)..(1/2), |u| = ∫ u in (0:ℝ)..(1/2), u :=
    intervalIntegral.integral_congr (fun u hu => by
      rw [Set.uIcc_of_le (by norm_num)] at hu
      exact abs_of_nonneg hu.1)
  rw [h1, h2, intervalIntegral.integral_neg, integral_id]
  norm_num

theorem tg_segUnif_sq : ∫ u, u ^ 2 ∂segUnif = 1 / 12 := by
  rw [tg_int_unif, integral_pow]
  norm_num

theorem tg_segUnif_cube : ∫ u, |u| ^ 3 ∂segUnif = 1 / 32 := by
  have hc : Continuous fun u : ℝ => |u| ^ 3 := by fun_prop
  rw [tg_int_unif, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ u in (-(1/2):ℝ)..0, |u| ^ 3 = ∫ u in (-(1/2):ℝ)..0, -(u ^ 3) :=
    intervalIntegral.integral_congr (fun u hu => by
      rw [Set.uIcc_of_le (by norm_num)] at hu
      rw [abs_of_nonpos hu.2]; ring)
  have h2 : ∫ u in (0:ℝ)..(1/2), |u| ^ 3 = ∫ u in (0:ℝ)..(1/2), u ^ 3 :=
    intervalIntegral.integral_congr (fun u hu => by
      rw [Set.uIcc_of_le (by norm_num)] at hu
      rw [abs_of_nonneg hu.1])
  rw [h1, h2, intervalIntegral.integral_neg, integral_pow, integral_pow]
  norm_num

theorem tg_segUnif_c2 : ∫ u, (u ^ 2 - 1 / 12) ^ 2 ∂segUnif = 1 / 180 := by
  rw [tg_int_unif]
  have e : (fun u : ℝ => (u ^ 2 - 1 / 12) ^ 2) = fun u => (u ^ 4 - u ^ 2 / 6 + 1 / 144) := by
    funext u; ring
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_div,
    integral_pow, integral_pow]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem tg_segUnif_absc : ∫ u, |u ^ 2 - 1 / 12| ∂segUnif = 1 / (9 * Real.sqrt 3) := by
  have ht : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, ht]
  have hpos : 0 < Real.sqrt 3 := by positivity
  have hs2 : (Real.sqrt 3 / 6) ^ 2 = 1 / 12 := by rw [div_pow, ht]; norm_num
  have hs0 : 0 ≤ Real.sqrt 3 / 6 := by positivity
  have hs1 : Real.sqrt 3 / 6 ≤ 1 / 2 := by nlinarith
  rw [tg_int_unif]
  set s := Real.sqrt 3 / 6 with hsdef
  have I1 : IntervalIntegrable (fun u : ℝ => |u ^ 2 - 1 / 12|) volume (-(1/2)) (-s) :=
    (continuous_abs.comp ((continuous_pow 2).sub continuous_const)).intervalIntegrable _ _
  have I2 : IntervalIntegrable (fun u : ℝ => |u ^ 2 - 1 / 12|) volume (-s) s :=
    (continuous_abs.comp ((continuous_pow 2).sub continuous_const)).intervalIntegrable _ _
  have I3 : IntervalIntegrable (fun u : ℝ => |u ^ 2 - 1 / 12|) volume s (1/2) :=
    (continuous_abs.comp ((continuous_pow 2).sub continuous_const)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (I1.trans I2) I3,
    ← intervalIntegral.integral_add_adjacent_intervals I1 I2]
  have hA : ∫ u in (-(1/2):ℝ)..(-s), |u ^ 2 - 1 / 12| = ∫ u in (-(1/2):ℝ)..(-s), (u ^ 2 - 1 / 12) :=
    intervalIntegral.integral_congr (fun u hu => by
      rw [Set.uIcc_of_le (by linarith)] at hu
      rw [abs_of_nonneg]
      nlinarith [hu.1, hu.2])
  have hB : ∫ u in (-s)..s, |u ^ 2 - 1 / 12| = ∫ u in (-s)..s, (1 / 12 - u ^ 2) :=
    intervalIntegral.integral_congr (fun u hu => by
      rw [Set.uIcc_of_le (by linarith)] at hu
      rw [abs_of_nonpos]
      · ring
      · nlinarith [hu.1, hu.2])
  have hC : ∫ u in s..(1/2), |u ^ 2 - 1 / 12| = ∫ u in s..(1/2), (u ^ 2 - 1 / 12) :=
    intervalIntegral.integral_congr (fun u hu => by
      rw [Set.uIcc_of_le (by linarith)] at hu
      rw [abs_of_nonneg]
      nlinarith [hu.1, hu.2])
  rw [hA, hB, hC, tg_iq, tg_iq]
  rw [intervalIntegral.integral_sub (intervalIntegrable_const) ((continuous_pow 2).intervalIntegrable _ _),
    integral_pow]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [show 1 / (9 * Real.sqrt 3) = Real.sqrt 3 / 27 by
    rw [div_eq_div_iff (by positivity) (by norm_num)]; nlinarith [ht]]
  rw [hsdef]
  ring_nf
  nlinarith [ht, ht3]

end GwPaper.Ct
