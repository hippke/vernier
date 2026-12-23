-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YaBox
import GwExponent.Algebra.YaCont
import GwExponent.Algebra.YaCS

/-!
# Part Ya, package YaTrivial: the trivial box bound (= `ya_box_trivial`)

Statement: if `f` vanishes off a measurable `S` and `f` is a.e.-strongly measurable (from `f ∈ L²(ν)`), then for `L ≥ 0`,
`q > 0`: `∫_{yeBox L} |E_F f|^q ≤ (2L)³ (ν(S) ∫⁻|f|²)^{q/2}`.
Source: `EXTENSION.md` sect. B2, last paragraph, and sect. C (pieces of small input volume are discarded).
Notes: when `f ∉ L¹` the Bochner integral is `0` (fine: `ya_enorm_extG_le` has no hypothesis); when `ν S = ∞` and
`∫⁻|f|² > 0` the right side is `⊤`.

Proof plans.
* `yaTriv_l1_le` (about 15 lines): `‖f x‖ₑ = S.indicator 1 x * ‖f x‖ₑ` for all `x` (`by_cases hx : x ∈ S`; off `S`
  use `hfS`, `enorm_zero`); `ya_lintegral_mul_le_sq ν _ _ (aemeasurable_one.indicator hS) hf2.1.enorm`;
  `∫⁻ (S.indicator 1)^2 = ν S` (`Set.indicator` squared is the indicator: `lintegral_congr` with `by_cases`, then
  `lintegral_indicator_one hS`); `← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)`.
* `yaTriv_pointwise` (6 lines): `ENNReal.rpow_le_rpow ((ya_enorm_extG_le ν F f lam).trans (yaTriv_l1_le ..)) hq.le`,
  then `← ENNReal.rpow_mul` and `1/2 * q = q/2` (`ring_nf`).
* `yaTriv_box_trivial` (3 lines): `ya_setLIntegral_le_yeBox L hL _ _ (yaTriv_pointwise ..)`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yaTriv_l1_le {X : Type*} [MeasurableSpace X] (ν : Measure X) (f : X → ℂ) (S : Set X)
    (hS : MeasurableSet S) (hfS : ∀ x, x ∉ S → f x = 0) (hf2 : MemLp f 2 ν) :
    ∫⁻ x, ‖f x‖ₑ ∂ν ≤ (ν S * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  have hpt : ∀ x, ‖f x‖ₑ = (S.indicator (1 : X → ℝ≥0∞) x) * ‖f x‖ₑ := by
    intro x
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hfS x hx]
  have hsq : ∀ x, (S.indicator (1 : X → ℝ≥0∞) x) ^ 2 = S.indicator (1 : X → ℝ≥0∞) x := by
    intro x
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hind : ∫⁻ x, (S.indicator (1 : X → ℝ≥0∞) x) ^ 2 ∂ν = ν S := by
    simp_rw [hsq]
    exact lintegral_indicator_one hS
  have hmeas : AEMeasurable (S.indicator (1 : X → ℝ≥0∞)) ν :=
    aemeasurable_const.indicator hS
  calc ∫⁻ x, ‖f x‖ₑ ∂ν = ∫⁻ x, (S.indicator (1 : X → ℝ≥0∞) x) * ‖f x‖ₑ ∂ν :=
        lintegral_congr hpt
    _ ≤ (∫⁻ x, (S.indicator (1 : X → ℝ≥0∞) x) ^ 2 ∂ν) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) :=
        ya_lintegral_mul_le_sq ν _ _ hmeas hf2.aestronglyMeasurable.eNorm
    _ = (ν S * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
        rw [hind, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

theorem yaTriv_pointwise {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ)
    (f : X → ℂ) (S : Set X) (hS : MeasurableSet S) (hfS : ∀ x, x ∉ S → f x = 0) (hf2 : MemLp f 2 ν)
    (q : ℝ) (hq : 0 < q) (lam : ℝ × ℝ × ℝ) :
    ‖yeExtG ν F f lam‖ₑ ^ q ≤ (ν S * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) ^ (q / 2) := by
  have h1 := (ya_enorm_extG_le ν F f lam).trans (yaTriv_l1_le ν f S hS hfS hf2)
  calc ‖yeExtG ν F f lam‖ₑ ^ q
      ≤ ((ν S * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ q := ENNReal.rpow_le_rpow h1 hq.le
    _ = (ν S * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) ^ (q / 2) := by
        rw [← ENNReal.rpow_mul]
        congr 1
        ring

/-- The trivial bound on a bounded source box (= `ya_box_trivial`). -/
theorem yaTriv_box_trivial {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ)
    (hF : Measurable F) (f : X → ℂ) (S : Set X) (hS : MeasurableSet S) (hfS : ∀ x, x ∉ S → f x = 0)
    (hf2 : MemLp f 2 ν) (L q : ℝ) (hL : 0 ≤ L) (hq : 0 < q) :
    ∫⁻ lam in yeBox L, ‖yeExtG ν F f lam‖ₑ ^ q ≤
      ENNReal.ofReal ((2 * L) ^ 3) * (ν S * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) ^ (q / 2) := by
  exact ya_setLIntegral_le_yeBox L hL _ _ (fun lam => yaTriv_pointwise ν F f S hS hfS hf2 q hq lam)

end GwExponent.Algebra
