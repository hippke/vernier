-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: three-factor Hölder inequality with an event (exponents 30, 30, 30, 10/9)

## Proof plan
`1/30 + 1/30 + 1/30 + 9/10 = 1`. Apply the two-factor Hölder inequality (`MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`)
three times: first with `(p, q) = (10, 10/9)` to `|fgh| · 1_E` (`∫ 1_E^{10/9} = μ(E)`), then to `|fgh|^{10}` with
`(3, 3/2)` and `(2, 2)` (exponent bookkeeping with `Real.rpow_natCast`, `Real.mul_rpow`, `Real.rpow_mul`), or use the
generalised Hölder for finitely many functions (`MeasureTheory.eLpNorm_prod_le`-type / `ENNReal.lintegral_prod_norm_pow_le`)
on the lintegral side and convert (`integral_eq_lintegral_of_nonneg_ae`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma chholder_pw (x : ℝ) : (ENNReal.ofReal (|x| ^ (30 : ℝ))) ^ ((1 : ℝ) / 30) = ENNReal.ofReal |x| := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul (abs_nonneg x)]
  norm_num

private lemma chholder_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (f : Ω → ℝ) (hf : MemLp f 30 μ) :
    ∫⁻ ω, ENNReal.ofReal (|f ω| ^ (30 : ℝ)) ∂μ = ENNReal.ofReal (∫ ω, |f ω| ^ (30 : ℝ) ∂μ) := by
  have hi := hf.integrable_norm_rpow (by norm_num : (30 : ℝ≥0∞) ≠ 0) (by simp)
  have h30 : ((30 : ℝ≥0∞)).toReal = 30 := by norm_num
  simp only [h30, Real.norm_eq_abs] at hi
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun ω => by positivity)]

theorem ch_holder3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f g h : Ω → ℝ)
    (E : Set Ω) (hE : MeasurableSet E) (hf : MemLp f 30 μ) (hg : MemLp g 30 μ) (hh : MemLp h 30 μ) :
    ∫ ω, |f ω * g ω * h ω| * E.indicator 1 ω ∂μ ≤
      (∫ ω, |f ω| ^ (30 : ℝ) ∂μ) ^ ((1 : ℝ) / 30) * (∫ ω, |g ω| ^ (30 : ℝ) ∂μ) ^ ((1 : ℝ) / 30) *
        (∫ ω, |h ω| ^ (30 : ℝ) ∂μ) ^ ((1 : ℝ) / 30) * μ.real E ^ ((9 : ℝ) / 10) := by
  set If := ∫ ω, |f ω| ^ (30 : ℝ) ∂μ with hIf
  set Ig := ∫ ω, |g ω| ^ (30 : ℝ) ∂μ with hIg
  set Ih := ∫ ω, |h ω| ^ (30 : ℝ) ∂μ with hIh
  have hIf0 : 0 ≤ If := integral_nonneg fun ω => by positivity
  have hIg0 : 0 ≤ Ig := integral_nonneg fun ω => by positivity
  have hIh0 : 0 ≤ Ih := integral_nonneg fun ω => by positivity
  -- the four functions
  let F : Fin 4 → Ω → ℝ≥0∞ := ![fun ω => ENNReal.ofReal (|f ω| ^ (30 : ℝ)),
    fun ω => ENNReal.ofReal (|g ω| ^ (30 : ℝ)), fun ω => ENNReal.ofReal (|h ω| ^ (30 : ℝ)),
    E.indicator 1]
  let P : Fin 4 → ℝ := ![1 / 30, 1 / 30, 1 / 30, 9 / 10]
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin 4)), AEMeasurable (F i) μ := by
    intro i _
    fin_cases i
    · exact (hf.aestronglyMeasurable.aemeasurable.abs.pow_const _).ennreal_ofReal
    · exact (hg.aestronglyMeasurable.aemeasurable.abs.pow_const _).ennreal_ofReal
    · exact (hh.aestronglyMeasurable.aemeasurable.abs.pow_const _).ennreal_ofReal
    · exact (measurable_one.indicator hE).aemeasurable
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 4)), P i = 1 := by
    simp [P, Fin.sum_univ_four]; norm_num
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ P i := by
    intro i _; fin_cases i <;> norm_num [P]
  have key := ENNReal.lintegral_prod_norm_pow_le Finset.univ hmeas hsum hnn
  have key2 : ∫⁻ a, (ENNReal.ofReal (|f a| ^ (30 : ℝ))) ^ ((1 : ℝ) / 30) *
        (ENNReal.ofReal (|g a| ^ (30 : ℝ))) ^ ((1 : ℝ) / 30) *
        (ENNReal.ofReal (|h a| ^ (30 : ℝ))) ^ ((1 : ℝ) / 30) * (E.indicator (1 : Ω → ℝ≥0∞) a) ^ ((9 : ℝ) / 10) ∂μ ≤
      (∫⁻ a, ENNReal.ofReal (|f a| ^ (30 : ℝ)) ∂μ) ^ ((1 : ℝ) / 30) *
        (∫⁻ a, ENNReal.ofReal (|g a| ^ (30 : ℝ)) ∂μ) ^ ((1 : ℝ) / 30) *
        (∫⁻ a, ENNReal.ofReal (|h a| ^ (30 : ℝ)) ∂μ) ^ ((1 : ℝ) / 30) *
        (∫⁻ a, E.indicator (1 : Ω → ℝ≥0∞) a ∂μ) ^ ((9 : ℝ) / 10) := by
    simp only [Fin.prod_univ_four] at key
    exact key
  have hind : ∀ a, (E.indicator (1 : Ω → ℝ≥0∞) a) ^ ((9 : ℝ) / 10) = E.indicator (1 : Ω → ℝ≥0∞) a := by
    intro a
    by_cases ha : a ∈ E <;> simp [ha]
  have hpt : ∀ a, (ENNReal.ofReal (|f a| ^ (30 : ℝ))) ^ ((1 : ℝ) / 30) *
        (ENNReal.ofReal (|g a| ^ (30 : ℝ))) ^ ((1 : ℝ) / 30) *
        (ENNReal.ofReal (|h a| ^ (30 : ℝ))) ^ ((1 : ℝ) / 30) * (E.indicator (1 : Ω → ℝ≥0∞) a) ^ ((9 : ℝ) / 10)
        = ENNReal.ofReal (|f a * g a * h a| * E.indicator 1 a) := by
    intro a
    rw [chholder_pw, chholder_pw, chholder_pw, hind]
    by_cases ha : a ∈ E
    · simp only [ha, Set.indicator_of_mem, Pi.one_apply, abs_mul, mul_one, mul_one]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    · simp [ha]
  simp only [hpt] at key2
  rw [chholder_int f hf, chholder_int g hg, chholder_int h hh, lintegral_indicator_one hE,
    ← ofReal_measureReal, ENNReal.ofReal_rpow_of_nonneg hIf0 (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hIg0 (by norm_num), ENNReal.ofReal_rpow_of_nonneg hIh0 (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at key2
  have hnn' : 0 ≤ᵐ[μ] fun ω => |f ω * g ω * h ω| * E.indicator 1 ω :=
    Filter.Eventually.of_forall fun ω => by
      by_cases ha : ω ∈ E <;> simp [ha]; positivity
  have hms : AEStronglyMeasurable (fun ω => |f ω * g ω * h ω| * E.indicator 1 ω) μ :=
    (((hf.aestronglyMeasurable.mul hg.aestronglyMeasurable).mul hh.aestronglyMeasurable).norm.mul
      ((measurable_one.indicator hE).aestronglyMeasurable)).congr (Filter.Eventually.of_forall fun ω => by simp)
  rw [integral_eq_lintegral_of_nonneg_ae hnn' hms]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) key2

end GwPaper.Cr
