-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: factorisation over the coordinates `η = ξ'(1, ·)` and the rest

## Proof plan
`chStd Noise'` is a product measure; split `Noise' = {m | m.1 = 1} ⊕ {m | m.1 ≠ 1}` (`MeasurableEquiv.piEquivPiSubtypeProd`,
`measurePreserving_piEquivPiSubtypeProd`), so `ξ' ↦ (ξ'|_{m.1 = 1}, ξ'|_{m.1 ≠ 1})` maps `chStd Noise'` to a product of two
standard Gaussians. `f (chEta ξ')` depends only on the first block (through the three coordinates `(1, chI3 a)`; the
other coordinates `(1, 3), (1, 4), (1, 5)` integrate out to `1`: `chEta` pushes the first block's law to
`chStd (Fin 3)`, `Measure.pi_map_eval`-type marginal), `g` only on the second (`hgi`). Then `lintegral_prod_mul`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-- The coordinates `(1, 0), (1, 1), (1, 2)` of the noise array. -/
private def chisP (m : Noise') : Prop := m.1 = 1 ∧ m.2.val < 3

private instance : DecidablePred chisP := fun m => by unfold chisP; infer_instance

private def chisEqv : Fin 3 ≃ {m : Noise' // chisP m} :=
  Equiv.ofBijective (fun a => ⟨(1, chI3 a), rfl, by simp [chI3]⟩)
    ⟨fun a b h => by
        have := congrArg (fun x => x.1.2.val) h
        exact Fin.ext (by simpa [chI3] using this),
     fun ⟨m, h1, h2⟩ => ⟨⟨m.2.val, h2⟩, by
        apply Subtype.ext
        ext
        · simp [h1.symm]
        · simp [chI3]⟩⟩

private lemma chis_step (φ : ({m : Noise' // chisP m} → ℝ) → ℝ≥0∞)
    (ψ : ({m : Noise' // ¬ chisP m} → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hψ : Measurable ψ) :
    ∫⁻ ξ, φ (fun i => ξ i) * ψ (fun i => ξ i) ∂(chStd Noise') =
      (∫⁻ a, φ a ∂(Measure.pi fun _ : {m : Noise' // chisP m} => gaussianReal 0 1)) *
        ∫⁻ b, ψ b ∂(Measure.pi fun _ : {m : Noise' // ¬ chisP m} => gaussianReal 0 1) := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Noise' => gaussianReal 0 1) chisP
  have := hmp.lintegral_comp_emb (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Noise' => ℝ) chisP).measurableEmbedding
    (fun x => φ x.1 * ψ x.2)
  unfold chStd
  rw [← lintegral_prod_mul hφ.aemeasurable hψ.aemeasurable]
  exact this

private lemma chis_marg (f : (Fin 3 → ℝ) → ℝ≥0∞) (_hf : Measurable f) :
    ∫⁻ a, f (fun i => a (chisEqv i)) ∂(Measure.pi fun _ : {m : Noise' // chisP m} => gaussianReal 0 1) =
      ∫⁻ η, f η ∂(chStd (Fin 3)) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : {m : Noise' // chisP m} => gaussianReal 0 1) chisEqv
  have := hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft (fun _ : {m : Noise' // chisP m} => ℝ) chisEqv).measurableEmbedding
    (fun a => f (fun i => a (chisEqv i)))
  unfold chStd
  rw [← this]
  congr 1
  funext x
  congr 1
  funext i
  simp [MeasurableEquiv.coe_piCongrLeft]

theorem ch_indep_split (f : (Fin 3 → ℝ) → ℝ≥0∞) (g : (Noise' → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (hg : Measurable g) (hgi : ∀ ξ' ξ'' : Noise' → ℝ, (∀ m, m.1 ≠ 1 → ξ' m = ξ'' m) → g ξ' = g ξ'') :
    ∫⁻ ξ', f (chEta ξ') * g ξ' ∂(chStd Noise') =
      (∫⁻ η, f η ∂(chStd (Fin 3))) * ∫⁻ ξ', g ξ' ∂(chStd Noise') := by
  set F : ({m : Noise' // chisP m} → ℝ) → ℝ≥0∞ := fun a => f (fun i => a (chisEqv i)) with hF
  set H : ({m : Noise' // ¬ chisP m} → ℝ) → ℝ≥0∞ :=
    fun b => g (fun m => if h : chisP m then 0 else b ⟨m, h⟩) with hH
  have hFm : Measurable F :=
    hf.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  have hHm : Measurable H :=
    hg.comp (measurable_pi_iff.2 fun m => by
      by_cases h : chisP m
      · simp only [h, dite_true]; exact measurable_const
      · simp only [h, dite_false]; exact measurable_pi_apply _)
  have h1 : ∀ ξ : Noise' → ℝ, f (chEta ξ) = F (fun i => ξ i) := fun ξ => rfl
  have h2 : ∀ ξ : Noise' → ℝ, g ξ = H (fun i => ξ i) := by
    intro ξ
    apply hgi
    intro m hm
    have : ¬ chisP m := fun h => hm h.1
    simp [this]
  have e1 : ∫⁻ ξ', f (chEta ξ') * g ξ' ∂(chStd Noise') =
      (∫⁻ a, F a ∂(Measure.pi fun _ : {m : Noise' // chisP m} => gaussianReal 0 1)) *
        ∫⁻ b, H b ∂(Measure.pi fun _ : {m : Noise' // ¬ chisP m} => gaussianReal 0 1) := by
    simp_rw [h1, h2]
    exact chis_step F H hFm hHm
  have e2 : ∫⁻ ξ', g ξ' ∂(chStd Noise') =
      ∫⁻ b, H b ∂(Measure.pi fun _ : {m : Noise' // ¬ chisP m} => gaussianReal 0 1) := by
    have := chis_step (fun _ => 1) H measurable_const hHm
    simp only [one_mul] at this
    simp_rw [h2]
    rw [this]
    simp
  rw [e1, e2, chis_marg f hf]

end GwPaper.Cr
