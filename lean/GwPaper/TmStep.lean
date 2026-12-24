-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmTV

/-!
# Tm: the step bound of the surrogate (surrogate Theorem 2, one step, proved)

For one step of the product surrogate (lower state with `Na` cells, upper state with `Nb` cells, ancestor map `anc`),
every measurable adaptive prober that makes `C` probes of upper cells and every test `ψ ∈ [0,1]` of the free
information and the transcript satisfy, for all `l₁, l₂ ≥ 0`,
  power − size ≤ [sigTail(l₁) + ½ √(fibreMax · l₁ / Nb)] + [sigTail(l₂) + C l₂ / Nb].
The end view (a test of the free information alone, planted cell uniform among the `Na` cells) has
power − size ≤ tvM. Powers are at most 1.

Proof plan.
* `step_bound`: `Hitting.test_advantageM_le` (needs `measurable_rhoF`, `integrable_rhoF`, `integral_rhoF`) gives
  `≤ tvM + hitProbM`; `Hitting.hitProbM_le_tail` gives `hitProbM ≤ tailProbM + C l₂ / Nb`; rewrite
  `tailProbM_rhoF`; `tvM_rhoF_le` with `l₁`. `linarith`.
* `end_bound`: apply `Hitting.test_advantageM_le` with `Nb = Na`, `anc = id`, `C = 0`, any prober
  (`⟨fun _ _ => ⟨0, hNa⟩⟩`, measurable since constant), `ψ f t = ψe f`; `hitProbM` with `C = 0` is 0
  (`Hitting.probed` of `range 0` is empty). Unfold `E1testM`/`E0testM`: with `ψ` independent of the transcript,
  `∑ y, labelLaw Q0 Q1 u y * ψe f = ψe f` (`Hitting.sum_labelLaw_eq` or `IsPMF` of the product law) — choose
  `Y = Unit`, `Q0 = Q1 = 1` to make this trivial.
* `E1testM_le_one`, `endPower_le_one`: `lawM` is a probability measure (`integral_rhoF`, `withDensity` total mass
  `∫⁻ ρ = 1`), integrand in [0,1]; average over `u`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Tm

variable {X : Type*} [MeasurableSpace X]

private lemma tmst_int_le {Na Nb : ℕ} (ν : Measure X) [IsProbabilityMeasure ν] (lr : X → ℝ≥0)
    (hlr : Measurable lr) (hint : Integrable (fun x => (lr x : ℝ)) ν) (h1 : ∫ x, (lr x : ℝ) ∂ν = 1)
    (anc : Fin Nb → Fin Na) (u : Fin Nb) (A : (Fin Na → X) → ℝ) (hA0 : ∀ f, 0 ≤ A f) (hA1 : ∀ f, A f ≤ 1) :
    ∫ f, A f ∂(Hitting.lawM (nullF Na ν) (rhoF lr anc) u) ≤ 1 := by
  unfold Hitting.lawM
  rw [integral_withDensity_eq_integral_smul (measurable_rhoF lr hlr anc u)]
  rw [← integral_rhoF ν lr hlr h1 anc u]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun f => ?_)
    (integrable_rhoF ν lr hlr hint anc u) (Filter.Eventually.of_forall fun f => ?_)
  · exact smul_nonneg (NNReal.coe_nonneg _) (hA0 f)
  · show (rhoF lr anc u f) • A f ≤ _
    rw [NNReal.smul_def, smul_eq_mul]
    exact mul_le_of_le_one_right (NNReal.coe_nonneg _) (hA1 f)

theorem step_bound {Y : Type*} [Fintype Y] [DecidableEq Y] {Na Nb : ℕ} (ν : Measure X) [IsProbabilityMeasure ν]
    (lr : X → ℝ≥0) (hlr : Measurable lr) (hint : Integrable (fun x => (lr x : ℝ)) ν)
    (h1 : ∫ x, (lr x : ℝ) ∂ν = 1) (anc : Fin Nb → Fin Na) (hNb : 0 < Nb)
    (P : Hitting.Prober Nb (Fin Na → X) Y) (hP : P.IsMeasurable) (Q0 Q1 : Y → ℝ) (hQ0 : Hitting.IsPMF Q0)
    (hQ1 : Hitting.IsPMF Q1) (C : ℕ) (ψ : (Fin Na → X) → List (Fin Nb × Y) → ℝ)
    (hψm : ∀ t, Measurable (fun f => ψ f t)) (hψ0 : ∀ f t, 0 ≤ ψ f t) (hψ1 : ∀ f t, ψ f t ≤ 1)
    (l₁ l₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    Hitting.E1testM P (nullF Na ν) (rhoF lr anc) Q0 Q1 C ψ - Hitting.E0testM P (nullF Na ν) Q0 C ψ ≤
      (sigTail ν lr l₁ + (1 / 2) * Real.sqrt ((fibreMax anc : ℝ) * l₁ / Nb)) +
        (sigTail ν lr l₂ + C * l₂ / Nb) := by
  have hρ := measurable_rhoF (Na := Na) lr hlr anc
  have hρi := integrable_rhoF ν lr hlr hint anc
  have hρ1 := integral_rhoF ν lr hlr h1 anc
  have h := Hitting.test_advantageM_le P (nullF Na ν) (rhoF lr anc) Q0 Q1 hNb hP hρ hρi hρ1 hQ0 hQ1 C ψ hψm
    hψ0 hψ1
  have h2 := Hitting.hitProbM_le_tail P (nullF Na ν) (rhoF lr anc) Q0 Q1 hP hρ hρi hQ0 hQ1 C l₂ hl₂
  rw [tailProbM_rhoF ν lr hlr anc hNb] at h2
  have h3 := tvM_rhoF_le ν lr hlr hint h1 anc hNb l₁ hl₁
  linarith

theorem end_bound {Na : ℕ} (ν : Measure X) [IsProbabilityMeasure ν] (lr : X → ℝ≥0) (hlr : Measurable lr)
    (hint : Integrable (fun x => (lr x : ℝ)) ν) (h1 : ∫ x, (lr x : ℝ) ∂ν = 1) (hNa : 0 < Na)
    (ψ : (Fin Na → X) → ℝ) (hψm : Measurable ψ) (hψ0 : ∀ f, 0 ≤ ψ f) (hψ1 : ∀ f, ψ f ≤ 1) :
    (Na : ℝ)⁻¹ * ∑ u, ∫ f, ψ f ∂(Hitting.lawM (nullF Na ν) (rhoF lr id) u) - ∫ f, ψ f ∂(nullF Na ν) ≤
      Hitting.tvM (nullF Na ν) (rhoF lr (id : Fin Na → Fin Na)) := by
  classical
  have hρ := measurable_rhoF (Na := Na) lr hlr (id : Fin Na → Fin Na)
  have hρi := integrable_rhoF ν lr hlr hint (id : Fin Na → Fin Na)
  have hρ1 := integral_rhoF ν lr hlr h1 (id : Fin Na → Fin Na)
  have hQ : Hitting.IsPMF (fun _ : Unit => (1 : ℝ)) := ⟨fun _ => zero_le_one, by simp⟩
  let P : Hitting.Prober Na (Fin Na → X) Unit := ⟨fun _ _ => ⟨0, hNa⟩⟩
  have hP : P.IsMeasurable := fun h c => by
    by_cases hc : (⟨0, hNa⟩ : Fin Na) = c
    · have : {f : Fin Na → X | P.next f h = c} = Set.univ := by ext f; simp [P, hc]
      rw [this]; exact MeasurableSet.univ
    · have : {f : Fin Na → X | P.next f h = c} = ∅ := by ext f; simp [P, hc]
      rw [this]; exact MeasurableSet.empty
  have h := Hitting.test_advantageM_le P (nullF Na ν) (rhoF lr id) (fun _ : Unit => (1 : ℝ))
    (fun _ : Unit => (1 : ℝ)) hNa hP hρ hρi hρ1 hQ hQ 0 (fun f _ => ψ f) (fun _ => hψm) (fun f _ => hψ0 f)
    (fun f _ => hψ1 f)
  have hhit : Hitting.hitProbM P (nullF Na ν) (rhoF lr id) (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => (1 : ℝ)) 0 = 0 := by
    simp [Hitting.hitProbM, Hitting.probed]
  have hE1 : Hitting.E1testM P (nullF Na ν) (rhoF lr id) (fun _ : Unit => (1 : ℝ))
      (fun _ : Unit => (1 : ℝ)) 0 (fun f _ => ψ f) =
      (Na : ℝ)⁻¹ * ∑ u, ∫ f, ψ f ∂(Hitting.lawM (nullF Na ν) (rhoF lr id) u) := by
    simp [Hitting.E1testM, Hitting.labelLaw]
  have hE0 : Hitting.E0testM P (nullF Na ν) (fun _ : Unit => (1 : ℝ)) 0 (fun f _ => ψ f) =
      ∫ f, ψ f ∂(nullF Na ν) := by
    simp [Hitting.E0testM, Hitting.nullLaw]
  rw [hE1, hE0, hhit] at h
  linarith

theorem E1testM_le_one {Y : Type*} [Fintype Y] [DecidableEq Y] {Na Nb : ℕ} (ν : Measure X)
    [IsProbabilityMeasure ν] (lr : X → ℝ≥0) (hlr : Measurable lr) (h1 : ∫ x, (lr x : ℝ) ∂ν = 1)
    (hint : Integrable (fun x => (lr x : ℝ)) ν) (anc : Fin Nb → Fin Na) (hNb : 0 < Nb)
    (P : Hitting.Prober Nb (Fin Na → X) Y) (hP : P.IsMeasurable) (Q0 Q1 : Y → ℝ) (hQ0 : Hitting.IsPMF Q0)
    (hQ1 : Hitting.IsPMF Q1) (C : ℕ) (ψ : (Fin Na → X) → List (Fin Nb × Y) → ℝ)
    (hψm : ∀ t, Measurable (fun f => ψ f t)) (hψ0 : ∀ f t, 0 ≤ ψ f t) (hψ1 : ∀ f t, ψ f t ≤ 1) :
    Hitting.E1testM P (nullF Na ν) (rhoF lr anc) Q0 Q1 C ψ ≤ 1 := by
  classical
  unfold Hitting.E1testM
  have hu : ∀ u : Fin Nb, ∫ f, (∑ y, Hitting.labelLaw Q0 Q1 u y * ψ f (Hitting.history P f y C))
      ∂(Hitting.lawM (nullF Na ν) (rhoF lr anc) u) ≤ 1 := by
    intro u
    refine tmst_int_le ν lr hlr hint h1 anc u _ (fun f => ?_) (fun f => ?_)
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (Hitting.labelLaw_nonneg Q0 Q1 hQ0.1 hQ1.1 u y) (hψ0 _ _)
    · calc _ ≤ ∑ y, Hitting.labelLaw Q0 Q1 u y :=
            Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (Hitting.labelLaw_nonneg Q0 Q1 hQ0.1 hQ1.1 u y)
              (hψ1 _ _)
        _ = 1 := by
          have := Hitting.sum_labelLaw_eq Q0 Q1 hQ0.2 hQ1.2 u (fun _ => (1 : ℝ)) (fun y z => rfl)
          simpa [Hitting.sum_nullLaw Q0 hQ0.2] using this
  have hNbR : (0 : ℝ) < Nb := by exact_mod_cast hNb
  calc (Nb : ℝ)⁻¹ * ∑ u, _ ≤ (Nb : ℝ)⁻¹ * ∑ _u : Fin Nb, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hu u) (by positivity)
    _ = 1 := by simp; field_simp

theorem endPower_le_one {Na : ℕ} (ν : Measure X) [IsProbabilityMeasure ν] (lr : X → ℝ≥0) (hlr : Measurable lr)
    (hint : Integrable (fun x => (lr x : ℝ)) ν) (h1 : ∫ x, (lr x : ℝ) ∂ν = 1) (hNa : 0 < Na)
    (ψ : (Fin Na → X) → ℝ) (hψm : Measurable ψ) (hψ0 : ∀ f, 0 ≤ ψ f) (hψ1 : ∀ f, ψ f ≤ 1) :
    (Na : ℝ)⁻¹ * ∑ u, ∫ f, ψ f ∂(Hitting.lawM (nullF Na ν) (rhoF lr id) u) ≤ 1 := by
  have hNaR : (0 : ℝ) < Na := by exact_mod_cast hNa
  calc (Na : ℝ)⁻¹ * ∑ u, ∫ f, ψ f ∂(Hitting.lawM (nullF Na ν) (rhoF lr id) u)
      ≤ (Na : ℝ)⁻¹ * ∑ _u : Fin Na, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => tmst_int_le ν lr hlr hint h1 id u ψ hψ0 hψ1)
          (by positivity)
    _ = 1 := by simp; field_simp

end GwPaper.Tm
