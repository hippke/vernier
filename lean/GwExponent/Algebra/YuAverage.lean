-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuDefs

/-!
# Part Yu, package `YuAverage`: pointwise detection gives averaged detection

If a function `f ≥ c` on a set `L` of full `μ`-measure (`μ Lᶜ = 0`, `μ` a probability measure), then
`∫⁻ f dμ ≥ c`. Used with `f lam = γ{x | S.alarm (x + s lam)}`: pointwise power on the box implies the power
hypothesis of `exponent_twelve` for every source law supported on the box.

Statement.
* `yu_average_power`.

Proof plan.
* `∀ᵐ l ∂μ, l ∈ L` (`ae_iff`/`compl_mem_ae_iff`-style: `measure_zero_iff_ae_notMem` or
  `mem_ae_iff.2 hL`); hence `∀ᵐ l, c ≤ f l` (`Filter.Eventually.mono`).
* `c = ∫⁻ _, c ∂μ` (`lintegral_const`, `measure_univ`, `mul_one`), then `lintegral_mono_ae` (no measurability needed).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yu_average_power {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ]
    (L : Set Λ) (hL : μ Lᶜ = 0) (f : Λ → ℝ≥0∞) {c : ℝ≥0∞} (hf : ∀ l ∈ L, c ≤ f l) :
    c ≤ ∫⁻ l, f l ∂μ := by
  have hae : ∀ᵐ l ∂μ, c ≤ f l :=
    Filter.Eventually.mono (mem_ae_iff.2 hL) fun l hl => hf l hl
  calc c = ∫⁻ _, c ∂μ := by simp
    _ ≤ ∫⁻ l, f l ∂μ := lintegral_mono_ae hae

end GwExponent.Algebra
