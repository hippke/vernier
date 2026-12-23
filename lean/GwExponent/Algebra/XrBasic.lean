-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrDefs

/-!
# Basic facts about the product-layer objects (package `XrBasic`)

Source: design of part Xr (the design report sect. 2). Bookkeeping used by most later packages.

* `xrY_continuous`, `xrY_update` (`Y(z with zₖ := y) = aₖ y² + Y(z with zₖ := 0)`), `xrY_add`
  (`Y(z + m) = Y(z) + ∑ 2 aᵢ mᵢ zᵢ + ∑ aᵢ mᵢ²`).
* `xrPm_eq`: `xrPm a m η = P₀(η ≤ Y(z + m))`; `xrPm_zero`: `xrPm a 0 = xrP0 a`.
* `0 ≤ xrP0 ≤ 1`, `0 ≤ xrPm ≤ 1`, `xrP0_anti` (antitone in `η`).
* `xrD_nonneg`, `xrW_nonneg`, `xrF2_nonneg`, `xrF4_nonneg`; masked sums:
  `∑ aᵢ (xrMask a m)ᵢ² = xrD a m`, `∑ (2 aᵢ (xrMask a m)ᵢ)² = 4 xrW a m`.

Proof plan.
* Continuity: `continuous_finset_sum`, `continuous_apply`, `fun_prop`. Measurability of `{z | η ≤ Y z}`:
  `measurableSet_le measurable_const xrY_continuous.measurable`.
* `xrY_update`: `Finset.sum_erase`/`Fintype.sum_eq_add_sum_compl k` and `Function.update_self`,
  `Function.update_of_ne`; `ring`.
* `xrY_add`: `Pi.add_apply`, expand `(zᵢ + mᵢ)²`, `Finset.sum_add_distrib`, `ring_nf`.
* `xrPm_eq`: `gShift`, `gProb`, `Measure.map_apply (measurable_id.add_const m)` (or `measurable_add_const`).
* `xrPm_zero`: `add_zero`, `Measure.map_id`.
* Bounds: `gNull ι` is a probability measure (`Measure.pi` of probability measures:
  `MeasureTheory.Measure.pi.instIsProbabilityMeasure` / `inferInstance`), `prob_le_one`, `ENNReal.toReal_nonneg`,
  `ENNReal.toReal_le_of_le_ofReal`; for `gShift`: `isProbabilityMeasure_map`.
* Masked sums: case split `0 < aᵢ` (then `max (aᵢ) 0 = aᵢ`) or not (mask `0`, `max = 0`), `Finset.sum_congr`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

/-- The null law is a probability measure (helper instance). -/
private instance gNull_isProbabilityMeasure : IsProbabilityMeasure (gNull ι) := by
  unfold gNull
  infer_instance

theorem xrY_continuous (a : ι → ℝ) : Continuous (xrY a) := by
  unfold xrY
  fun_prop

theorem xrY_measurableSet (a : ι → ℝ) (η : ℝ) : MeasurableSet {z : ι → ℝ | η ≤ xrY a z} := by
  exact measurableSet_le measurable_const (xrY_continuous a).measurable

theorem xrY_update [DecidableEq ι] (a z : ι → ℝ) (k : ι) (y : ℝ) :
    xrY a (Function.update z k y) = a k * y ^ 2 + xrY a (Function.update z k 0) := by
  unfold xrY
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hs : ∑ i ∈ Finset.univ.erase k, a i * (Function.update z k y i ^ 2 - 1)
      = ∑ i ∈ Finset.univ.erase k, a i * (Function.update z k 0 i ^ 2 - 1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hs, Function.update_self, Function.update_self]
  ring

theorem xrY_add (a z m : ι → ℝ) :
    xrY a (z + m) = xrY a z + ∑ i, 2 * a i * m i * z i + ∑ i, a i * m i ^ 2 := by
  unfold xrY
  simp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem xrPm_eq (a m : ι → ℝ) (η : ℝ) :
    xrPm a m η = (gNull ι {z | η ≤ xrY a (z + m)}).toReal := by
  unfold xrPm gProb gShift
  rw [Measure.map_apply (measurable_add_const m) (xrY_measurableSet a η)]
  rfl

theorem xrPm_zero (a : ι → ℝ) (η : ℝ) : xrPm a 0 η = xrP0 a η := by
  rw [xrPm_eq]
  simp only [add_zero, xrP0, gProb]

theorem xrP0_nonneg (a : ι → ℝ) (η : ℝ) : 0 ≤ xrP0 a η := by
  unfold xrP0 gProb
  exact ENNReal.toReal_nonneg

theorem xrP0_le_one (a : ι → ℝ) (η : ℝ) : xrP0 a η ≤ 1 := by
  unfold xrP0 gProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

theorem xrPm_nonneg (a m : ι → ℝ) (η : ℝ) : 0 ≤ xrPm a m η := by
  rw [xrPm_eq]
  exact ENNReal.toReal_nonneg

theorem xrPm_le_one (a m : ι → ℝ) (η : ℝ) : xrPm a m η ≤ 1 := by
  rw [xrPm_eq]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

theorem xrP0_anti (a : ι → ℝ) {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) : xrP0 a η₂ ≤ xrP0 a η₁ := by
  unfold xrP0 gProb
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun z (hz : η₂ ≤ xrY a z) => h.trans hz)

theorem xrD_nonneg (a m : ι → ℝ) : 0 ≤ xrD a m := by
  unfold xrD
  exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (sq_nonneg _)

theorem xrW_nonneg (a m : ι → ℝ) : 0 ≤ xrW a m := by
  unfold xrW
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem xrF2_nonneg (a : ι → ℝ) : 0 ≤ xrF2 a := by
  unfold xrF2
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem xrF4_nonneg (a : ι → ℝ) : 0 ≤ xrF4 a := by
  unfold xrF4
  exact Finset.sum_nonneg fun i _ => pow_nonneg (le_max_right _ _) 4

theorem xrMask_sum_d (a m : ι → ℝ) : ∑ i, a i * xrMask a m i ^ 2 = xrD a m := by
  unfold xrD
  simp only [xrMask]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 < a i
  · rw [if_pos h, max_eq_left h.le]
  · rw [if_neg h, max_eq_right (not_lt.1 h)]
    ring

theorem xrMask_sum_w (a m : ι → ℝ) : ∑ i, (2 * a i * xrMask a m i) ^ 2 = 4 * xrW a m := by
  unfold xrW
  simp only [xrMask]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 < a i
  · rw [if_pos h, max_eq_left h.le]
    ring
  · rw [if_neg h, max_eq_right (not_lt.1 h)]
    ring

end GwExponent.Algebra
