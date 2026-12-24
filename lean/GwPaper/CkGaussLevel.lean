-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# CkGaussLevel: Gaussian tail at a certified distance

If `0 ≤ v ≤ v_up`, `m ≥ c` and `y² v_up ≤ (m - c)²` with `y ≥ 0`, then `P(N(m, v) ≥ c) ≥ Φ(y) ≥ L`.
Source: U6 R' (vi).

## Plan
* `v = 0`: `gaussianReal m 0 = dirac m` (`gaussianReal_zero_var`), `m ∈ Ici c`, value 1 `≥ ofReal L` (`L ≤ Φ(y) ≤ 1`).
* `v > 0`: `gaussianReal m v = (gaussianReal 0 1).map (fun z => m + √v z)` (`gaussianReal_map_const_mul`,
  `gaussianReal_map_add_const`); `{z | m + √v z ≥ c} ⊇ {z | z ≥ -y}` because `y √v ≤ y √v_up ≤ m - c`
  (`Real.sqrt_le_sqrt`, `Real.sqrt_le_sqrt` of `y² v_up ≤ (m-c)²`); symmetry `P(N ≥ -y) = P(N ≤ y)`
  (`gaussianReal_map_neg`), `ENNReal.ofReal_le_iff_le_toReal`.
Expected 50-110 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

lemma ck_gl_rep (m v : ℝ) (hv : 0 ≤ v) :
    gaussianReal m v.toNNReal = (gaussianReal 0 1).map (fun z => m + Real.sqrt v * z) := by
  have hA : Measurable (fun z : ℝ => Real.sqrt v * z) := measurable_const.mul measurable_id
  have hB : Measurable (fun z : ℝ => z + m) := measurable_id.add_const m
  calc gaussianReal m v.toNNReal
      = (gaussianReal (Real.sqrt v * 0 + m) (NNReal.mk (Real.sqrt v ^ 2) (sq_nonneg _) * 1)) := by
        congr 1
        · ring
        · apply NNReal.eq
          rw [Real.coe_toNNReal _ hv, NNReal.coe_mul, NNReal.coe_one, mul_one, NNReal.coe_mk,
            Real.sq_sqrt hv]
    _ = ((gaussianReal (Real.sqrt v * 0) (NNReal.mk (Real.sqrt v ^ 2) (sq_nonneg _) * 1)).map (fun x => x + m)) :=
        (gaussianReal_map_add_const m).symm
    _ = ((gaussianReal 0 1).map (fun x => Real.sqrt v * x)).map (fun z => z + m) := by
        rw [gaussianReal_map_const_mul]
    _ = (gaussianReal 0 1).map ((fun z => z + m) ∘ (fun x => Real.sqrt v * x)) :=
        Measure.map_map hB hA
    _ = (gaussianReal 0 1).map (fun z => m + Real.sqrt v * z) := by
        congr 1
        funext z
        simp only [Function.comp]
        ring

theorem ck_gauss_level {m v vup c y L : ℝ} (hv : 0 ≤ v) (hvup : v ≤ vup) (hy : 0 ≤ y) (hd : c ≤ m)
    (hlev : y ^ 2 * vup ≤ (m - c) ^ 2) (hL : L ≤ (gaussianReal 0 1).real (Iic y)) :
    ENNReal.ofReal L ≤ gaussianReal m v.toNNReal (Ici c) := by
  have hrep := ck_gl_rep m v hv
  have hA : Measurable (fun z : ℝ => m + Real.sqrt v * z) :=
    measurable_const.add (measurable_const.mul measurable_id)
  -- the event {N ≥ -y} lies inside {m + √v z ≥ c}
  have hsq : (Real.sqrt v * y) ^ 2 ≤ (m - c) ^ 2 := by
    have e : (Real.sqrt v * y) ^ 2 = v * y ^ 2 := by rw [mul_pow, Real.sq_sqrt hv]
    rw [e]
    calc v * y ^ 2 ≤ vup * y ^ 2 := mul_le_mul_of_nonneg_right hvup (sq_nonneg y)
      _ = y ^ 2 * vup := mul_comm _ _
      _ ≤ (m - c) ^ 2 := hlev
  have hlin : Real.sqrt v * y ≤ m - c := by
    have ha : 0 ≤ Real.sqrt v * y := mul_nonneg (Real.sqrt_nonneg v) hy
    have hb : 0 ≤ m - c := sub_nonneg.mpr hd
    nlinarith
  have hsub : Ici (-y) ⊆ (fun z : ℝ => m + Real.sqrt v * z) ⁻¹' Ici c := by
    intro z hz
    simp only [mem_Ici, mem_preimage] at hz ⊢
    have h3 : Real.sqrt v * (-y) ≤ Real.sqrt v * z :=
      mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg v)
    nlinarith
  -- symmetry of the standard normal: P(N ≥ -y) = P(N ≤ y)
  have hneg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hsym : (gaussianReal 0 1) (Iic y) = (gaussianReal 0 1) (Ici (-y)) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Iic y = Ici (-y) := by
      ext x
      simp
    calc (gaussianReal 0 1) (Iic y)
        = ((gaussianReal 0 1).map (fun x : ℝ => -x)) (Iic y) := by rw [hneg]
      _ = (gaussianReal 0 1) ((fun x : ℝ => -x) ⁻¹' Iic y) :=
          Measure.map_apply measurable_neg measurableSet_Iic
      _ = (gaussianReal 0 1) (Ici (-y)) := by rw [hpre]
  rw [hrep, Measure.map_apply hA measurableSet_Ici]
  calc ENNReal.ofReal L
      ≤ ENNReal.ofReal ((gaussianReal 0 1).real (Iic y)) := ENNReal.ofReal_le_ofReal hL
    _ = (gaussianReal 0 1) (Iic y) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = (gaussianReal 0 1) (Ici (-y)) := hsym
    _ ≤ (gaussianReal 0 1) ((fun z : ℝ => m + Real.sqrt v * z) ⁻¹' Ici c) := measure_mono hsub

end GwPaper.Cr
