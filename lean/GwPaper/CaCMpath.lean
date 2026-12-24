-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaCMfin
import GwPaper.CaLaw0
import GwPaper.CaObsMeas

/-!
# Ca: Cameron-Martin on path space for the shift `sigMean θ₀ A`

**Statement.** For measurable `S ⊆ (Θ → V4)` (product σ-algebra):
`P(X + sigMean θ₀ A ∈ S) = E[1{X ∈ S} exp(⟨A, X θ₀⟩ - |A|²/2)]`.

**Plan.** Both sides are finite measures in `S`: `μ₁ = P.map (fun ω θ => X θ ω + sigMean θ₀ A θ)` and
`μ₂ = (P.withDensity e).map (fun ω θ => X θ ω)` with `e ω = ofReal(exp(..))`, measurable by `ca_path_meas`.
Total masses: `μ₁ univ = 1`; `μ₂ univ = E e = 1` (`ca_cm_fin` with `ι = Empty`/`Fin 0`, `g = 1`).
Equality on measurable cylinders (`MeasureTheory.measurableCylinders`; `generateFrom_measurableCylinders`,
`isPiSystem_measurableCylinders`, `Measure.ext_of_generate_finite`): for a finset `I` and measurable
`B ⊆ (I → V4)`, flatten to `ι = I × Fin 4`, `W ω (θ,k) = X θ ω k`, `U = X θ₀`, `C (θ,k) i = Rcov (gam (θ₀ - θ)) k i`
(`hX.cov θ θ₀ k i`), so that `W + C A` is the restriction of `X + sigMean θ₀ A` (`sigMean`, `Matrix.mulVec`).
Joint Gaussianity of `(U, W)` from `hX.gaussian.hasGaussianLaw` on the finset `insert θ₀ I` and a continuous linear map
(`HasGaussianLaw.map`); `hU` is `ca_law_X`; `hWmean` is `hX.mean_zero`. Apply `ca_cm_fin` with `g = indicator`.
About 200 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ca_cm_path (hX : IsMIQField P X) (θ₀ : Θ) (A : V4) (S : Set (Θ → V4)) (hS : MeasurableSet S) :
    P {ω | (fun θ => X θ ω + sigMean θ₀ A θ) ∈ S} =
      ∫⁻ ω in {ω | (fun θ => X θ ω) ∈ S}, ENNReal.ofReal (Real.exp (∑ i, A i * X θ₀ ω i - twoF A / 2)) ∂P := by
  classical
  have := hX.isProb
  set e : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (∑ i, A i * X θ₀ ω i - twoF A / 2)) with he
  have hpath : Measurable (fun ω : Ω => fun θ => X θ ω) := ca_path_meas hX
  have hem : Measurable e := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    exact (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((measurable_pi_apply i).comp (hX.meas θ₀))).sub_const _
  set F₁ : Ω → (Θ → V4) := fun ω θ => X θ ω + sigMean θ₀ A θ with hF₁def
  have hF₁ : Measurable F₁ := Measurable.of_eval fun θ => (hX.meas θ).add_const _
  set μ₁ : Measure (Θ → V4) := P.map F₁ with hμ₁
  set μ₂ : Measure (Θ → V4) := (P.withDensity e).map (fun ω θ => X θ ω) with hμ₂
  have : IsProbabilityMeasure μ₁ := inferInstance
  have key : ∀ (I : Finset Θ) (B : Set (∀ i : I, V4)), MeasurableSet B →
      μ₁ (cylinder I B) = μ₂ (cylinder I B) := by
    intro I B hB
    -- flattening
    let T : (↥I × Fin 4 → ℝ) → (∀ i : I, V4) := fun w i k => w (i, k)
    have hT : Measurable T :=
      measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => measurable_pi_apply _
    let g : (↥I × Fin 4 → ℝ) → ℝ≥0∞ := fun w => B.indicator 1 (T w)
    have hg : Measurable g := (measurable_one.indicator hB).comp hT
    let W : Ω → ↥I × Fin 4 → ℝ := fun ω j => X j.1.1 ω j.2
    let C : ↥I × Fin 4 → V4 := fun j i => Rcov (gam (θ₀ - j.1.1)) j.2 i
    let J : Finset Θ := insert θ₀ I
    let L : (∀ j : J, V4) →L[ℝ] V4 × (↥I × Fin 4 → ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => V4) ⟨θ₀, Finset.mem_insert_self _ _⟩).prod
        (ContinuousLinearMap.pi fun p : ↥I × Fin 4 =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) p.2).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => V4)
              ⟨p.1.1, Finset.mem_insert_of_mem p.1.2⟩))
    have hG : HasGaussianLaw (fun ω => (X θ₀ ω, W ω)) P :=
      (hX.gaussian.hasGaussianLaw J).map_fun L
    have hcm := ca_cm_fin hG (ca_law_X hX θ₀) (fun j => hX.mean_zero j.1.1 j.2) C
      (fun j i => hX.cov j.1.1 θ₀ j.2 i) A g hg
    have h1 : μ₁ (cylinder I B) = ∫⁻ ω, g (fun j => W ω j + ∑ i, C j i * A i) ∂P := by
      rw [hμ₁, Measure.map_apply hF₁ (hB.cylinder), ← lintegral_indicator_one (hF₁ hB.cylinder)]
      refine lintegral_congr fun ω => ?_
      have hrw : T (fun j => W ω j + ∑ i, C j i * A i) = I.restrict (F₁ ω) := by
        funext i k
        simp [T, W, C, F₁, sigMean, Matrix.mulVec, dotProduct, Finset.restrict]
      simp only [g, hrw]
      simp only [Set.indicator_apply, Set.mem_preimage, mem_cylinder, Pi.one_apply]
    have h2 : μ₂ (cylinder I B) = ∫⁻ ω, g (W ω) * e ω ∂P := by
      rw [hμ₂, Measure.map_apply hpath (hB.cylinder), withDensity_apply _ (hpath hB.cylinder),
        ← lintegral_indicator (hpath hB.cylinder)]
      refine lintegral_congr fun ω => ?_
      have hrw : T (W ω) = I.restrict (fun θ => X θ ω) := by
        funext i k
        simp [T, W, Finset.restrict]
      simp only [g, hrw]
      simp only [Set.indicator_apply, Set.mem_preimage, mem_cylinder]
      split_ifs <;> simp
    rw [h1, h2, hcm]
  have hμ : μ₁ = μ₂ := by
    refine ext_of_generate_finite (measurableCylinders fun _ : Θ => V4)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
    · intro s hs
      obtain ⟨I, B, hB, rfl⟩ := (mem_measurableCylinders s).1 hs
      exact key I B hB
    · have := key ∅ univ MeasurableSet.univ
      simpa [cylinder_univ] using this
  have hL : P {ω | (fun θ => X θ ω + sigMean θ₀ A θ) ∈ S} = μ₁ S := by
    rw [hμ₁, Measure.map_apply hF₁ hS]; rfl
  rw [hL, hμ, hμ₂, Measure.map_apply hpath hS, withDensity_apply _ (hpath hS)]
  rfl

end GwPaper.Cr
