-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CiPointProb
import GwPaper.CiKbox
import GwPaper.CiJointMeas

/-!
# CiPowerFubini: the detection probability at the signal template, averaged over the population
(package of part Ci)

`ci_event_ge`: `∫⁻_{c ∈ [0,1]} ofReal (Q(x; λ(D,c))) dc ≤ μ {q | θ₀ ∈ K ∧ x ≤ |X_{θ₀}(ω) + ampOf D c z|²}`,
`μ = unifC ⊗ unifK ⊗ eta4 ⊗ P`, `Q = GwQ1.Qtail` (tail of `ncx2_4`), `x ≥ 0`.

## Proof plan
Let `E` be the event, measurable by `ci_event_measurable hX D x`. Instances as in `CiPowerMap` (`hX.isProb`,
`ci_unifK_isProb`, `ci_eta4_isProb`).
1. `Measure.prod_apply hE : μ E = ∫⁻ c, ν (Prod.mk c ⁻¹' E) ∂unifC` with `ν = unifK ⊗ eta4 ⊗ P`;
   `unifC = volume.restrict (Icc 0 1)` (`rfl`), so it suffices (`lintegral_mono`) to show for every `c`:
   `ofReal (Q(x; λ(D,c))) ≤ ν (Prod.mk c ⁻¹' E)`.
2. For fixed `c`: `Measure.prod_apply` again (the slice is measurable: `measurable_prodMk_left hE`):
   `ν (slice) = ∫⁻ θ₀, (eta4 ⊗ P)(slice_{c,θ₀}) ∂unifK`; for `θ₀ ∈ K` (a.e., `ci_unifK_ae_mem`) once more
   `(eta4 ⊗ P)(slice) = ∫⁻ z, P {ω | x ≤ twoF (X θ₀ ω + ampOf D c z)} ∂eta4`.
3. For `z ≠ 0` (a.e., `ci_eta4_ae_ne_zero`): `ci_point_prob hX hx θ₀ (ampOf D c z)` and
   `ci_twoF_ampOf D c hz` give `ofReal (Q(x; λ(D,c))) ≤ P {…}`.
4. Integrate constants against probability measures: `lintegral_mono_ae` + `lintegral_const` + `measure_univ`
   (`mul_one`), first over `z` (eta4), then over `θ₀` (unifK).

-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ci_event_ge (hX : IsMIQField P X) (D : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (GwQ1.Qtail x (GwQ1.lamOf D c)) ≤
      (unifC.prod (unifK.prod (eta4.prod P)))
        {q : ℝ × Θ × V4 × Ω | q.2.1 ∈ Kbox ∧ x ≤ twoF (X q.2.1 q.2.2.2 + ampOf D q.1 q.2.2.1)} := by
  have := hX.isProb
  have := ci_unifK_isProb
  have := ci_unifC_isProb
  have := ci_eta4_isProb
  set E : Set (ℝ × Θ × V4 × Ω) :=
    {q | q.2.1 ∈ Kbox ∧ x ≤ twoF (X q.2.1 q.2.2.2 + ampOf D q.1 q.2.2.1)} with hEdef
  have hE : MeasurableSet E := ci_event_measurable hX D x
  rw [Measure.prod_apply hE]
  have hunif : unifC = volume.restrict (Icc (0 : ℝ) 1) := rfl
  rw [hunif]
  refine lintegral_mono fun c => ?_
  have hS : MeasurableSet (Prod.mk c ⁻¹' E) := measurable_prodMk_left hE
  rw [Measure.prod_apply hS]
  calc ENNReal.ofReal (GwQ1.Qtail x (GwQ1.lamOf D c))
      = ∫⁻ _θ, ENNReal.ofReal (GwQ1.Qtail x (GwQ1.lamOf D c)) ∂unifK := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ci_unifK_ae_mem] with θ hθ
      have hS2 : MeasurableSet (Prod.mk θ ⁻¹' (Prod.mk c ⁻¹' E)) :=
        measurable_prodMk_left hS
      rw [Measure.prod_apply hS2]
      calc ENNReal.ofReal (GwQ1.Qtail x (GwQ1.lamOf D c))
          = ∫⁻ _z, ENNReal.ofReal (GwQ1.Qtail x (GwQ1.lamOf D c)) ∂eta4 := by
            rw [lintegral_const, measure_univ, mul_one]
        _ ≤ _ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ci_eta4_ae_ne_zero] with z hz
          have h := ci_point_prob hX hx θ (ampOf D c z)
          rw [ci_twoF_ampOf D c hz] at h
          refine h.trans (le_of_eq ?_)
          congr 1
          ext ω
          simp [hEdef, hθ]

end GwPaper.Cr
