-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: Cauchy-Schwarz for unit-norm windows

Sub-part Tg (group Ct), package `TgWindowCS`. Shared definitions: `TgDefs.lean`.
Source: N2 PROOFS Theorem SC-A item 3 ("Parseval gives ||W_j||_2 = ||w||_2 = 1; by Cauchy-Schwarz ...").

## Statement
If `∫‖w‖² dν ≤ 1` (unit-norm window) then `∫ ‖w u‖ |g u| dν ≤ √(∫ g² dν)` for measurable `g` with `g²`
integrable.

## Proof plan
`MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg` with `p = q = 2` (`Real.IsConjExponent` / `Real.HolderConjugate 2 2`),
`Real.rpow_natCast`, `Real.sqrt_eq_rpow`; the factor `(∫‖w‖²)^{1/2} ≤ 1` by `Real.rpow_le_one`. Memℒp from the
integrability hypotheses (`memLp_two_iff_integrable_sq`).
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_window_cs (ν : Measure ℝ) [IsFiniteMeasure ν] (w : ℝ → ℂ) (hwm : Measurable w)
    (hw2i : Integrable (fun u => ‖w u‖ ^ 2) ν) (hw2 : ∫ u, ‖w u‖ ^ 2 ∂ν ≤ 1)
    (g : ℝ → ℝ) (hgm : Measurable g) (hg2i : Integrable (fun u => g u ^ 2) ν) :
    ∫ u, ‖w u‖ * |g u| ∂ν ≤ Real.sqrt (∫ u, g u ^ 2 ∂ν) := by
  have hc : (2:ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have hf : MemLp (fun u => ‖w u‖) (ENNReal.ofReal 2) ν := by
    rw [h2, memLp_two_iff_integrable_sq hwm.norm.aestronglyMeasurable]
    exact hw2i
  have hg : MemLp (fun u => |g u|) (ENNReal.ofReal 2) ν := by
    rw [h2, memLp_two_iff_integrable_sq hgm.abs.aestronglyMeasurable]
    simpa [sq_abs] using hg2i
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Filter.Eventually.of_forall fun u => norm_nonneg (w u))
    (Filter.Eventually.of_forall fun u => abs_nonneg (g u)) hf hg
  simp only [Real.rpow_two, sq_abs] at key
  have hA : (∫ u, ‖w u‖ ^ 2 ∂ν) ^ (1 / (2:ℝ)) ≤ 1 :=
    Real.rpow_le_one (integral_nonneg fun u => by positivity) hw2 (by norm_num)
  have hB : 0 ≤ (∫ u, g u ^ 2 ∂ν) ^ (1 / (2:ℝ)) :=
    Real.rpow_nonneg (integral_nonneg fun u => by positivity) _
  rw [Real.sqrt_eq_rpow]
  calc _ ≤ _ := key
    _ ≤ 1 * (∫ u, g u ^ 2 ∂ν) ^ (1 / (2:ℝ)) := by gcongr
    _ = _ := one_mul _

end GwPaper.Ct
