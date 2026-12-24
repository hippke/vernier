-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbDefs

/-!
# Tb package `TbCapInt`: `∫_d^ρ π(ρ² - z²) dz = capVol ρ d`

Statement: `tb_cap_int`: for `ρ, d ≥ 0`,
`∫⁻ z, (Icc d ρ).indicator (fun z => ofReal (π (ρ² - z²))) z = ofReal (capVol ρ d)`.

Mathematics. For `d ≤ ρ`: `∫_d^ρ π(ρ² - z²) dz = π(ρ²(ρ - d) - (ρ³ - d³)/3) = π(ρ - d)²(2ρ + d)/3`, and with
`h = max 0 (ρ - d) = ρ - d`: `capVol ρ d = π h² (3ρ - h)/3 = π(ρ - d)²(2ρ + d)/3`. For `ρ < d`: both sides are `0`
(`Icc d ρ = ∅`; `max 0 (ρ - d) = 0`).

Proof plan.
1. `rw [lintegral_indicator measurableSet_Icc]`.
2. Case `ρ < d`: `Set.Icc_eq_empty (not_le.2 h)`, `Measure.restrict_empty`, `lintegral_zero_measure`; right side:
   `capVol`, `max_eq_left (by linarith)`, `simp`.
3. Case `d ≤ ρ`: `← ofReal_integral_eq_lintegral_ofReal` (integrable: `(by fun_prop : Continuous _).integrableOn_Icc`;
   nonneg a.e.: `ae_restrict_of_forall_mem measurableSet_Icc` with `0 ≤ π (ρ² - z²)` for `0 ≤ d ≤ z ≤ ρ`:
   `mul_nonneg pi_pos.le (by nlinarith)`); then `integral_Icc_eq_integral_Ioc`, `← intervalIntegral.integral_of_le h`,
   `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_sub`, `integral_pow`, `intervalIntegral.integral_const`
   (or `integral_eq_sub_of_hasDerivAt` with antiderivative `π(ρ² z - z³/3)`); finally `congr 1`,
   `unfold capVol`, `max_eq_right (by linarith)`, `ring`.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_cap_int (ρ d : ℝ) (hρ : 0 ≤ ρ) (hd : 0 ≤ d) :
    ∫⁻ z, (Set.Icc d ρ).indicator (fun z => ENNReal.ofReal (π * (ρ ^ 2 - z ^ 2))) z =
      ENNReal.ofReal (capVol ρ d) := by
  rw [lintegral_indicator measurableSet_Icc]
  rcases lt_or_ge ρ d with h | h
  · rw [Set.Icc_eq_empty (not_le.2 h), Measure.restrict_empty, lintegral_zero_measure]
    have : max 0 (ρ - d) = 0 := max_eq_left (by linarith)
    simp [capVol, this]
  · have hint : IntegrableOn (fun z : ℝ => π * (ρ ^ 2 - z ^ 2)) (Set.Icc d ρ) volume :=
      (by fun_prop : Continuous (fun z : ℝ => π * (ρ ^ 2 - z ^ 2))).integrableOn_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc d ρ)] fun z : ℝ => π * (ρ ^ 2 - z ^ 2) := by
      refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall ?_)
      intro z hz
      exact mul_nonneg pi_pos.le (by nlinarith [hz.1, hz.2])
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
    have hmax : max 0 (ρ - d) = ρ - d := max_eq_right (by linarith)
    simp only [capVol, hmax]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun z : ℝ => z ^ 2)).intervalIntegrable _ _)]
    simp [integral_pow]
    ring

end GwPaper.Ct
