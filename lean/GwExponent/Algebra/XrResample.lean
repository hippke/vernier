-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrDefs

/-!
# Resampling one coordinate of the product Gaussian (package `XrResample`)

Source: design of part Xr; the conditioning step "condition on all coordinates except one" of G1CORNER.md sect. 2 (3)
and of the Anderson reduction (G1CLASS_S.md sect. 1).

`xr_resample`: for every coordinate `k` and measurable `E ⊆ ℝ^ι`,
`P₀(E) = ∫ P_{y ~ N(0,1)}(update z k y ∈ E) dP₀(z)`.

Proof plan. Let `Φ : (ι → ℝ) × ℝ → (ι → ℝ)`, `Φ (z, y) = Function.update z k y` (measurable:
`measurable_update'`/`Measurable.update`, or `measurable_pi_iff` + `Function.update_apply` with `measurable_fst`,
`measurable_snd`). Claim `((gNull ι).prod (gaussianReal 0 1)).map Φ = gNull ι`. By `Measure.pi_eq` it suffices to
check boxes `∏ᵢ sᵢ`: `Φ⁻¹' (pi univ s) = (pi univ s') ×ˢ s k` with `s' i = if i = k then univ else s i`
(`Set.ext`, `Function.update_apply`); `Measure.prod_prod`, `Measure.pi_pi`; `∏ᵢ (gaussianReal (s' i)) * γ(s k) = ∏ᵢ γ(s i)`
(`Finset.prod_ite_eq`/`Fintype.prod_eq_mul_prod_compl k`, `measure_univ`). Then
`RHS = ∫⁻ z, γ (Prod.mk z ⁻¹' (Φ⁻¹' E)) = (gNull ι).prod γ (Φ⁻¹' E)` (`Measure.prod_apply`, measurable preimage)
`= (map Φ) E = gNull ι E` (`Measure.map_apply`).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- The update map `(z, y) ↦ update z k y` is measurable. -/
private lemma measurable_updatePair {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) :
    Measurable (fun p : (ι → ℝ) × ℝ => Function.update p.1 k p.2) := by
  rw [measurable_pi_iff]
  intro i
  by_cases h : i = k
  · subst h
    simpa using measurable_snd
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply i).comp measurable_fst

/-- Resampling coordinate `k` of an independent pair maps the product law to the null law. -/
private lemma map_updatePair {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) :
    ((gNull ι).prod (gaussianReal 0 1)).map (fun p : (ι → ℝ) × ℝ => Function.update p.1 k p.2) =
      gNull ι := by
  symm
  unfold gNull
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply (measurable_updatePair k) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (ι → ℝ) × ℝ => Function.update p.1 k p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun i => if i = k then Set.univ else s i)) ×ˢ s k := by
    ext ⟨z, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h k⟩
      by_cases hik : i = k
      · simp [hik]
      · simpa [hik, Function.update_of_ne hik] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hik : i = k
      · subst hik; simpa using h2
      · simpa [hik, Function.update_of_ne hik] using h1 i
  rw [hpre]
  rw [Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => gaussianReal 0 1 (s i)) (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ
      (fun i => gaussianReal 0 1 (if i = k then Set.univ else s i)) (Finset.mem_univ k)]
  have h2 : ∏ i ∈ Finset.univ.erase k, gaussianReal 0 1 (if i = k then Set.univ else s i) =
      ∏ i ∈ Finset.univ.erase k, gaussianReal 0 1 (s i) :=
    Finset.prod_congr rfl (fun i hi => by simp [Finset.ne_of_mem_erase hi])
  rw [h2]
  simp [mul_comm]

theorem xr_resample {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) {E : Set (ι → ℝ)}
    (hE : MeasurableSet E) :
    gNull ι E = ∫⁻ z, gaussianReal 0 1 {y | Function.update z k y ∈ E} ∂(gNull ι) := by
  have hΦ := measurable_updatePair k
  have hmeas : MeasurableSet ((fun p : (ι → ℝ) × ℝ => Function.update p.1 k p.2) ⁻¹' E) := hΦ hE
  have h1 := Measure.prod_apply (μ := gNull ι) (ν := gaussianReal 0 1) hmeas
  have h2 := Measure.map_apply (μ := (gNull ι).prod (gaussianReal 0 1)) hΦ hE
  rw [map_updatePair k] at h2
  rw [h2, h1]
  rfl

end GwExponent.Algebra
