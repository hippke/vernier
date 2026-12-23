-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcWeights

/-!
# Yc package `YcEnergy`: the pieces of the decomposition have total energy at most `‖f‖₂²`

Statements (generic: measurable sets `Q c`, `c ∈ s`, and a measurable set `D` disjoint from `⋃_{c∈s} Q c`):
* `yc_weight_pt`: `‖(w : ℂ) * z‖ₑ ^ 2 ≤ ofReal w * ‖z‖ₑ ^ 2` for `0 ≤ w ≤ 1`.
* `yc_weight_sum_le`: `∑_{c∈s} ofReal (ycW s Q c x) + D.indicator 1 x ≤ 1`.
* `yc_energy`: `∑_{c∈s} ∫⁻ ‖ycW c · f‖ₑ² + ∫⁻ ‖1_D f‖ₑ² ≤ ∫⁻ ‖f‖ₑ²` for `AEMeasurable f`.

Source: replaces the disjointness of the classes (architect plan step 1, `disjointed`) in `ya_sum_pieces`'s
hypothesis `∑ e_c ≤ E`.

Proof plan:
* `yc_weight_pt`: `enorm_mul`, `Complex.enorm_real`/`Real.enorm_eq_ofReal` (`‖(w:ℂ)‖ₑ = ofReal w` for `w ≥ 0`), `mul_pow`;
  `ofReal w ^ 2 ≤ ofReal w` since `ofReal w ≤ 1` (`ENNReal.ofReal_le_one`, `pow_le_of_le_one`-style:
  `sq`, `mul_le_of_le_one_left`), `mul_le_mul_right'`.
* `yc_weight_sum_le`: by cases `x ∈ ⋃_{c∈s} Q c`: then `x ∉ D` (`hD`), `∑ ofReal w = ofReal (∑ w) = ofReal 1 = 1`
  (`ENNReal.ofReal_sum_of_nonneg`, `ycW_nonneg`, `ycW_sum_one`), indicator `0`. Otherwise every `ycW = 0`
  (`ycW_sum_zero` or termwise `ycW_eq_zero`), sum `0`, indicator `≤ 1` (`Set.indicator_le_self'`/`Set.indicator_apply`).
* `yc_energy`: termwise `yc_weight_pt` (`ycW_nonneg`, `ycW_le_one`) and `‖D.indicator f x‖ₑ^2 = D.indicator 1 x * ‖f x‖ₑ^2`
  (`Set.indicator_apply`, `split_ifs`, `simp`). `← lintegral_finsetSum'` (AEMeasurable: `(ycW_measurable ..).ennreal_ofReal.
  aemeasurable.mul (hf.eNorm.pow_const 2)`), `← lintegral_add_left'`, then `lintegral_mono` with pointwise
  `∑_c ofReal (w_c x) ‖f x‖ₑ² + 1_D(x) ‖f x‖ₑ² = (∑_c ofReal (w_c x) + 1_D x) ‖f x‖ₑ² ≤ ‖f x‖ₑ²`
  (`Finset.sum_mul`, `add_mul`, `yc_weight_sum_le`, `mul_le_of_le_one_left`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

variable {ι α : Type*}

theorem yc_weight_pt {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (z : ℂ) :
    ‖(w : ℂ) * z‖ₑ ^ 2 ≤ ENNReal.ofReal w * ‖z‖ₑ ^ 2 := by
  have hnorm : ‖(w : ℂ)‖ₑ = ENNReal.ofReal w := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw0]
  have hle : ENNReal.ofReal w ≤ 1 := ENNReal.ofReal_le_one.mpr hw1
  rw [eNorm_mul, hnorm, mul_pow, sq (ENNReal.ofReal w)]
  gcongr
  exact mul_le_of_le_one_right (by positivity) hle

theorem yc_weight_sum_le (s : Finset ι) (Q : ι → Set α) (D : Set α) (hD : ∀ x ∈ D, x ∉ ⋃ c ∈ s, Q c)
    (x : α) : ∑ c ∈ s, ENNReal.ofReal (ycW s Q c x) + D.indicator (fun _ => (1 : ℝ≥0∞)) x ≤ 1 := by
  by_cases hx : x ∈ ⋃ c ∈ s, Q c
  · have hxD : x ∉ D := fun h => hD x h hx
    rw [Set.indicator_of_notMem hxD, add_zero,
      ← ENNReal.ofReal_sum_of_nonneg (fun c _ => ycW_nonneg s Q c x), ycW_sum_one s Q hx,
      ENNReal.ofReal_one]
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => ycW_nonneg s Q c x), ycW_sum_zero s Q hx,
      ENNReal.ofReal_zero, zero_add]
    unfold Set.indicator
    split_ifs <;> simp

theorem yc_energy [MeasurableSpace α] (μ : Measure α) (s : Finset ι) (Q : ι → Set α)
    (hQ : ∀ c, MeasurableSet (Q c)) (D : Set α) (hDm : MeasurableSet D) (hD : ∀ x ∈ D, x ∉ ⋃ c ∈ s, Q c)
    (f : α → ℂ) (hf : AEMeasurable f μ) :
    ∑ c ∈ s, ∫⁻ x, ‖(ycW s Q c x : ℂ) * f x‖ₑ ^ 2 ∂μ + ∫⁻ x, ‖D.indicator f x‖ₑ ^ 2 ∂μ ≤
      ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have hmeas_i : ∀ c ∈ s, AEMeasurable (fun x => ‖(ycW s Q c x : ℂ) * f x‖ₑ ^ 2) μ := by
    intro c _
    exact ((Complex.measurable_ofReal.comp (ycW_measurable s Q hQ c)).aemeasurable.mul hf).eNorm.pow_const 2
  have hmeasD : AEMeasurable (fun x => ‖D.indicator f x‖ₑ ^ 2) μ :=
    (hf.indicator hDm).eNorm.pow_const 2
  have hpt : ∀ x, ∑ c ∈ s, ‖(ycW s Q c x : ℂ) * f x‖ₑ ^ 2 + ‖D.indicator f x‖ₑ ^ 2 ≤ ‖f x‖ₑ ^ 2 := by
    intro x
    have h1 : ∑ c ∈ s, ‖(ycW s Q c x : ℂ) * f x‖ₑ ^ 2 ≤
        ∑ c ∈ s, ENNReal.ofReal (ycW s Q c x) * ‖f x‖ₑ ^ 2 :=
      Finset.sum_le_sum fun c _ =>
        yc_weight_pt (ycW_nonneg s Q c x) (ycW_le_one s Q c x) (f x)
    have h2 : ‖D.indicator f x‖ₑ ^ 2 = D.indicator (fun _ => (1 : ℝ≥0∞)) x * ‖f x‖ₑ ^ 2 := by
      by_cases hxD : x ∈ D <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hxD]
    rw [h2]
    calc ∑ c ∈ s, ‖(ycW s Q c x : ℂ) * f x‖ₑ ^ 2 + D.indicator (fun _ => (1 : ℝ≥0∞)) x * ‖f x‖ₑ ^ 2
        ≤ ∑ c ∈ s, ENNReal.ofReal (ycW s Q c x) * ‖f x‖ₑ ^ 2
          + D.indicator (fun _ => (1 : ℝ≥0∞)) x * ‖f x‖ₑ ^ 2 := add_le_add h1 le_rfl
      _ = (∑ c ∈ s, ENNReal.ofReal (ycW s Q c x) + D.indicator (fun _ => (1 : ℝ≥0∞)) x) * ‖f x‖ₑ ^ 2 := by
          rw [add_mul, Finset.sum_mul]
      _ ≤ 1 * ‖f x‖ₑ ^ 2 := by
          gcongr
          exact yc_weight_sum_le s Q D hD x
      _ = ‖f x‖ₑ ^ 2 := one_mul _
  calc ∑ c ∈ s, ∫⁻ x, ‖(ycW s Q c x : ℂ) * f x‖ₑ ^ 2 ∂μ + ∫⁻ x, ‖D.indicator f x‖ₑ ^ 2 ∂μ
      = ∫⁻ x, ∑ c ∈ s, ‖(ycW s Q c x : ℂ) * f x‖ₑ ^ 2 ∂μ + ∫⁻ x, ‖D.indicator f x‖ₑ ^ 2 ∂μ := by
        rw [lintegral_finsetSum' s hmeas_i]
    _ = ∫⁻ x, (∑ c ∈ s, ‖(ycW s Q c x : ℂ) * f x‖ₑ ^ 2 + ‖D.indicator f x‖ₑ ^ 2) ∂μ :=
        (lintegral_add_right' _ hmeasD).symm
    _ ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := lintegral_mono fun x => hpt x

end GwExponent.Algebra
