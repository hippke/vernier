-- SPDX-License-Identifier: GPL-3.0-or-later
/-
The chi-square law with 4 degrees of freedom, `χ²₄`, as a density measure on `ℝ`, its tail
`P(Y > y) = e^{-y/2} (1 + y/2)` (y ≥ 0) and its total mass 1 — all proved here. The certificate
(`scripts/cert_main.py`, function `sf4`) uses exactly this tail formula for every null-cell probability.
-/
import Mathlib

noncomputable section

namespace GwQ2

open MeasureTheory Real Set Filter Topology

/-- Density of `χ²₄`: `y e^{-y/2} / 4` for `y ≥ 0`, `0` otherwise. -/
def chi4Pdf (y : ℝ) : ℝ := if 0 ≤ y then y * exp (-y / 2) / 4 else 0

/-- The law `χ²₄`. -/
def chi4 : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (chi4Pdf y)

/-- Antiderivative `F(t) = -e^{-t/2}(1 + t/2)`, `F' = t e^{-t/2}/4`. -/
lemma hasDerivAt_chi4F (t : ℝ) :
    HasDerivAt (fun t => -(exp (-t / 2) * (1 + t / 2))) (t * exp (-t / 2) / 4) t := by
  have h1 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2) t := by
    simpa using ((hasDerivAt_id t).neg).div_const 2
  have h2 : HasDerivAt (fun t : ℝ => 1 + t / 2) (1 / 2) t := by
    simpa using ((hasDerivAt_id t).div_const 2).const_add 1
  have h3 := (h1.exp.mul h2).neg
  convert h3 using 1
  ring

lemma tendsto_chi4F : Tendsto (fun t : ℝ => -(exp (-t / 2) * (1 + t / 2))) atTop (𝓝 0) := by
  have hs : Tendsto (fun t : ℝ => t / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hs
  have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hs
  have := (h0.add h1).neg
  simp only [neg_zero, add_zero] at this
  refine this.congr fun t => ?_
  simp only [Function.comp, pow_zero, one_mul, pow_one]
  rw [show -(t / 2) = -t / 2 by ring]
  ring

lemma chi4F_deriv_nonneg {y : ℝ} (hy : 0 ≤ y) : ∀ t ∈ Ioi y, 0 ≤ t * exp (-t / 2) / 4 :=
  fun t ht => by have : 0 ≤ t := hy.trans (le_of_lt ht); positivity

/-- `∫_{y}^{∞} t e^{-t/2}/4 dt = e^{-y/2}(1 + y/2)` for `y ≥ 0`. -/
lemma integral_chi4_Ioi {y : ℝ} (hy : 0 ≤ y) :
    ∫ t in Ioi y, t * exp (-t / 2) / 4 = exp (-y / 2) * (1 + y / 2) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hasDerivAt_chi4F t) (chi4F_deriv_nonneg hy)
    tendsto_chi4F]
  ring

lemma chi4_Ioi {y : ℝ} (hy : 0 ≤ y) :
    chi4 (Ioi y) = ENNReal.ofReal (exp (-y / 2) * (1 + y / 2)) := by
  have hint : IntegrableOn (fun t => t * exp (-t / 2) / 4) (Ioi y) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hasDerivAt_chi4F t) (chi4F_deriv_nonneg hy)
      tendsto_chi4F
  rw [chi4, withDensity_apply _ measurableSet_Ioi, ← integral_chi4_Ioi hy,
    ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ (chi4F_deriv_nonneg hy)))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have : 0 ≤ t := hy.trans (le_of_lt ht)
  simp [chi4Pdf, this]

/-- **The `χ²₄` tail**: `P(Y > y) = e^{-y/2} (1 + y/2)` for `y ≥ 0`. -/
theorem chi4_tail {y : ℝ} (hy : 0 ≤ y) : chi4.real (Ioi y) = exp (-y / 2) * (1 + y / 2) := by
  rw [measureReal_def, chi4_Ioi hy, ENNReal.toReal_ofReal (by positivity)]

/-- `χ²₄` is a probability law. -/
instance chi4_isProbabilityMeasure : IsProbabilityMeasure chi4 := by
  constructor
  have hsupp : (Function.support fun t => ENNReal.ofReal (chi4Pdf t)) ⊆ Ioi 0 := by
    intro t ht
    by_contra h
    simp only [mem_Ioi, not_lt] at h
    apply ht
    rcases h.lt_or_eq with h | h
    · simp [chi4Pdf, not_le.2 h]
    · simp [chi4Pdf, h]
  rw [chi4, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← setLIntegral_eq_of_support_subset hsupp]
  have := chi4_Ioi (le_refl (0 : ℝ))
  rw [chi4, withDensity_apply _ measurableSet_Ioi] at this
  rw [this]
  simp

end GwQ2
