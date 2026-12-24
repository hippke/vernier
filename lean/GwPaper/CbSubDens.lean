-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbCondExp
import GwPaper.CbCondProps
import GwPaper.CbGbar

/-!
# Cb: a measurable sub-density on the observation space with the moments of the K-average

L-A needs a MEASURABLE `g` on the observation space `Obs = Θ → ℝ` with `0 ≤ g ≤ f` EVERYWHERE, where
`f` is the measurable density of the population law (from `ca_density`, equal to `lrPop D` null-a.e.).
The natural candidate `y ↦ vol⁻¹ ∫_K h(y θ) dθ` is not measurable for the product σ-algebra (it depends on
uncountably many coordinates). We take instead the conditional expectation of `G = cbAvg h X` given the
observation (`cb_condExp_obs` with `S = obs0 X`), and clip it to `[0, f]`:
`g = max 0 (min φ f)`. Then `g = φ` null-a.e. (because `φ ≤ f` a.e. by `cb_condExp_le`, using
`G ≤ lrPop D ∘ obs0 = f ∘ obs0` a.s.), `E₀ g = E G = radMean h` and `E₀ g² = E₀ φ² ≤ E G²`.

## Proof plan
`haveI := hX.isProb`; `μ := nullLaw P X = P.map (obs0 X)` (`rfl`); `S := obs0 X`, measurable by
`cbObs0_measurable hX.meas`; `T := cbAvg (htr ..) X`, measurable `cbGbar_measurable`, `0 ≤ T ≤ B`
(`cbGbar_nonneg`, `cbGbar_le_bound`), `B := cbHtrBound ystar what J ≥ 0` (`Finset.sum_nonneg`).
1. `obtain ⟨φ, hφm, hφB, hφ⟩ := cb_condExp_obs P hS hT hB hT0 hTB`.
2. `T ≤ f ∘ S` `P`-a.e.: `cbGbar_le_lrPop hX hw0 hw ω` and `f (S ω) = lrPop D (S ω)` for `P`-a.e. `ω`
   (`Filter.Eventually.of_forall hfae`; revised 2026-12-23: pathwise form of `ca_density`, item E-Ca1).
3. `φ ≤ f` `μ`-a.e.: `cb_condExp_le hS hT hT0 hTB hφm hφB hφ hf hf0 (step 2)`.
4. `g y := max 0 (min (φ y) (f y))`: measurable (`Measurable.max`, `Measurable.min`), `0 ≤ g`
   (`le_max_left`), `g ≤ f` (`max_le (hf0 y) (min_le_right ..)`), `g =ᵐ[μ] φ` (on `φ ≤ f`:
   `min φ f = φ`, `max 0 φ = φ` since `0 ≤ φ`).
5. `g² ≤ B²` everywhere (`g ≤ max 0 φ = φ ≤ B`), so `Integrable (g²) μ` on the probability measure
   `μ` (`ca`-free: `isProbabilityMeasure_map hS.aemeasurable`).
6. `∫ g dμ = ∫ φ dμ` (`integral_congr_ae`) `= ∫ T dP` (`cb_condExp_integral`) `= radMean` (`cbGbar_mean`).
7. `∫ g² dμ = ∫ φ² dμ ≤ ∫ T² dP` (`cb_condExp_sq_le`).
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem cbSubDens (hX : IsMIQField P X) {D : ℝ} {f : Obs → ℝ} (hf : Measurable f)
    (hf0 : ∀ y, 0 ≤ f y) (hfae : ∀ ω, f (obs0 X ω) = lrPop D (obs0 X ω))
    {ystar : ℝ} {what : ℕ → ℝ} {J : ℕ} (hw0 : ∀ j, 0 ≤ what j)
    (hw : ∀ j < J, what j ≤ popWeight D j) :
    ∃ g : Obs → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧ (∀ y, g y ≤ f y) ∧
      Integrable (fun y => g y ^ 2) (nullLaw P X) ∧
      ∫ y, g y ∂(nullLaw P X) = radMean (htr ystar what J) ∧
      ∫ y, g y ^ 2 ∂(nullLaw P X) ≤ ∫ ω, cbAvg (htr ystar what J) X ω ^ 2 ∂P := by
  have := hX.isProb
  have hS : Measurable (obs0 X) := cbObs0_measurable hX.meas
  have hT : Measurable (cbAvg (htr ystar what J) X) := cbGbar_measurable hX
  have hT0 : ∀ ω, 0 ≤ cbAvg (htr ystar what J) X ω := cbGbar_nonneg hX hw0
  have hTB : ∀ ω, cbAvg (htr ystar what J) X ω ≤ cbHtrBound ystar what J :=
    cbGbar_le_bound hX hw0
  have hB : 0 ≤ cbHtrBound ystar what J := by
    unfold cbHtrBound
    refine Finset.sum_nonneg fun j _ => ?_
    have : 0 ≤ max ystar 0 / 2 := div_nonneg (le_max_right _ _) (by norm_num)
    have := hw0 j
    positivity
  obtain ⟨φ, hφm, hφB, hφ⟩ := cb_condExp_obs P hS hT hB hT0 hTB
  have hTf : ∀ᵐ ω ∂P, cbAvg (htr ystar what J) X ω ≤ f (obs0 X ω) :=
    Filter.Eventually.of_forall fun ω => by
      rw [hfae ω]; exact cbGbar_le_lrPop hX hw0 hw ω
  have hle : ∀ᵐ y ∂(nullLaw P X), φ y ≤ f y :=
    cb_condExp_le hS hT hT0 hTB hφm hφB hφ hf hf0 hTf
  have hμ : IsProbabilityMeasure (nullLaw P X) :=
    inferInstanceAs (IsProbabilityMeasure (P.map (obs0 X)))
  have hgm : Measurable (fun y => max 0 (min (φ y) (f y))) :=
    measurable_const.max (hφm.min hf)
  have hae : (fun y => max 0 (min (φ y) (f y))) =ᵐ[nullLaw P X] φ := by
    filter_upwards [hle] with y hy
    rw [min_eq_left hy, max_eq_right (hφB y).1]
  have hgB : ∀ y, max 0 (min (φ y) (f y)) ≤ cbHtrBound ystar what J := fun y =>
    max_le hB ((min_le_left _ _).trans (hφB y).2)
  have hg0 : ∀ y, 0 ≤ max 0 (min (φ y) (f y)) := fun y => le_max_left _ _
  refine ⟨fun y => max 0 (min (φ y) (f y)), hgm, hg0,
    fun y => max_le (hf0 y) (min_le_right _ _), ?_, ?_, ?_⟩
  · refine Integrable.mono' (integrable_const (cbHtrBound ystar what J ^ 2))
      (hgm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (hg0 y) (hgB y) 2
  · rw [integral_congr_ae hae]
    rw [show nullLaw P X = P.map (obs0 X) from rfl,
      cb_condExp_integral hS hT hT0 hTB hφm hφB hφ]
    exact cbGbar_mean hX hw0
  · have h2 : ∫ y, max 0 (min (φ y) (f y)) ^ 2 ∂(nullLaw P X) = ∫ y, φ y ^ 2 ∂(nullLaw P X) :=
      integral_congr_ae (hae.mono fun y hy => by simp only [hy])
    rw [h2]
    exact cb_condExp_sq_le hS hT hT0 hTB hφm hφB hφ

end GwPaper.Cr
