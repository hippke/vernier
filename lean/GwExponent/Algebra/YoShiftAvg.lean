-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoShift

/-!
# Random cubic-phase shifts: the randomised test (package `YoShiftAvg`, part Yo)

Statements (shift law: any probability measure `ν` on `ℝ³`; measurable test `g` with values in `[0,1]`;
`shiftTest m ν g y = ∫ g(rotC m s y) dν(s)`).
* `shiftTest m ν g` is measurable with values in `[0,1]` (a randomised Gaussian-side test);
* null unchanged: `∫ shiftTest dN(0,I) = ∫ g dN(0,I)`;
* alternatives: `∫ shiftTest dN(chirpMeanR m h θ, I) = ∫ (∫ g dN(chirpMeanR m h (θ + s), I)) dν(s)` — the power at
  every label `θ` is the `ν`-average of the power of `g` at the shifted labels `θ + s`.
Source: BOOLEAN.md (random shift uniform on a box; the box itself is in `YoHit`).

Proof plan.
* Joint measurability of `F(s, y) = g(rotC m s y)`: `hg.comp (yo_rotC_continuous m).measurable`.
* Measurability of `shiftTest`: `(hF.stronglyMeasurable).integral_prod_left'`-pattern
  (`MeasureTheory.StronglyMeasurable.integral_prod_left`), `.measurable`.
* Range: `integral_nonneg`, `integral_mono` with `integrable_const`, `measure_univ` (`IsProbabilityMeasure ν`).
* Null and alternatives: `integral_integral_swap` (Fubini) for the bounded measurable `F` on `ν.prod P`
  (`Integrable` on a finite product measure: `Integrable.mono' (integrable_const 1)` with `ae_of_all`); then
  `yo_shift_null` / `yo_shift_chirp` inside the `ν`-integral (`integral_congr_ae (ae_of_all _ _)`).
  (`IsProbabilityMeasure (gShift v)`: `unfold gShift gNull; infer_instance` via `isProbabilityMeasure_map`.)
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming

namespace GwExponent.Algebra

/-- Joint measurability of `(s, y) ↦ g (rotC m s y)`. -/
private lemma yo_jointF_measurable (m : ℕ) (g : (CIdx m → ℝ) → ℝ) (hg : Measurable g) :
    Measurable (fun p : (ℝ × ℝ × ℝ) × (CIdx m → ℝ) => g (rotC m p.1 p.2)) :=
  hg.comp (yo_rotC_continuous m).measurable

/-- Swap the shift average and the data integral for a bounded measurable test. -/
private lemma yo_swap (m : ℕ) (ν : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure ν]
    (P : Measure (CIdx m → ℝ)) [IsProbabilityMeasure P]
    (g : (CIdx m → ℝ) → ℝ) (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    ∫ y, shiftTest m ν g y ∂P = ∫ s, (∫ y, g (rotC m s y) ∂P) ∂ν := by
  unfold shiftTest
  symm
  refine integral_integral_swap (f := fun s y => g (rotC m s y)) ?_
  refine Integrable.mono' (integrable_const (1 : ℝ))
    ((yo_jointF_measurable m g hg).comp measurable_id).aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  have := hg01 (rotC m p.1 p.2)
  simp only [Function.uncurry, Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2

theorem yo_shiftTest_measurable (m : ℕ) (ν : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure ν]
    (g : (CIdx m → ℝ) → ℝ) (hg : Measurable g) : Measurable (shiftTest m ν g) := by
  have hF : Measurable (fun p : (CIdx m → ℝ) × (ℝ × ℝ × ℝ) => g (rotC m p.2 p.1)) :=
    hg.comp ((yo_rotC_continuous m).comp (continuous_snd.prodMk continuous_fst)).measurable
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

theorem yo_shiftTest_mem (m : ℕ) (ν : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure ν]
    (g : (CIdx m → ℝ) → ℝ) (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (y : CIdx m → ℝ) :
    0 ≤ shiftTest m ν g y ∧ shiftTest m ν g y ≤ 1 := by
  unfold shiftTest
  refine ⟨integral_nonneg fun s => (hg01 _).1, ?_⟩
  have hmeas : Measurable (fun s : ℝ × ℝ × ℝ => g (rotC m s y)) :=
    hg.comp ((yo_rotC_continuous m).comp (Continuous.prodMk_left y)).measurable
  calc ∫ s, g (rotC m s y) ∂ν ≤ ∫ _s, (1 : ℝ) ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun s => (hg01 _).1) (integrable_const 1)
          (ae_of_all _ fun s => (hg01 _).2)
    _ = 1 := by simp

theorem yo_shiftTest_null (m : ℕ) (ν : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure ν]
    (g : (CIdx m → ℝ) → ℝ) (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    ∫ y, shiftTest m ν g y ∂(gNull (CIdx m)) = ∫ y, g y ∂(gNull (CIdx m)) := by
  have : IsProbabilityMeasure (gNull (CIdx m)) := by unfold gNull; infer_instance
  rw [yo_swap m ν _ g hg hg01]
  simp_rw [yo_shift_null m _ g hg]
  simp

theorem yo_shiftTest_chirp (m : ℕ) (ν : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure ν]
    (g : (CIdx m → ℝ) → ℝ) (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (h : ℝ)
    (θ : ℝ × ℝ × ℝ) :
    ∫ y, shiftTest m ν g y ∂(gShift (chirpMeanR m h θ)) =
      ∫ s, (∫ y, g y ∂(gShift (chirpMeanR m h (θ + s)))) ∂ν := by
  have : IsProbabilityMeasure (gShift (chirpMeanR m h θ)) := by
    unfold gShift gNull
    infer_instance
  rw [yo_swap m ν _ g hg hg01]
  exact integral_congr_ae (ae_of_all _ fun s => yo_shift_chirp m h θ s g hg)

end GwExponent.Algebra
