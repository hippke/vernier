-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaGam

/-!
# Ca: each value `X θ` of an M_IQ field is standard normal on `ℝ⁴`

**Plan.** `HasGaussianLaw (X θ) P` (`hX.gaussian.hasGaussianLaw_eval θ`, Mathlib IsGaussianProcess/Basic).
Both `P.map (X θ)` and `eta4` are Gaussian (`eta4 = Measure.pi N(0,1)`; it is the image of `stdGaussian` on
`EuclideanSpace ℝ (Fin 4)` under `ofLp`: `map_pi_eq_stdGaussian`, `isGaussian_map`).
Compare characteristic functionals: `Measure.ext_of_charFunDual` and `IsGaussian.charFunDual_eq`
(`charFunDual μ L = exp(i μ[L] - Var[L; μ]/2)`). For `L : StrongDual ℝ V4`, `L x = Σ_i ℓ_i x_i` (`ℓ_i = L (single i 1)`);
mean `Σ ℓ_i E[X θ i] = 0` (`hX.mean_zero`); variance `Σ_{i,j} ℓ_i ℓ_j E[X θ i X θ j] = Σ ℓ_i²`
(`hX.cov θ θ`, `sub_self`, `ca_Rcov_zero`; integrability from `HasGaussianLaw.memLp_two`); same values for
`eta4` (`variance_dual_stdGaussian` / independence of coordinates). About 120 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma calaw_dual_eq (L : StrongDual ℝ V4) (x : V4) :
    L x = ∑ i, L (Pi.single i 1) * x i := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (x i) : V4) = x i • Pi.single i (1:ℝ) := by
    ext j; by_cases h : j = i <;> simp [h]
  rw [this, map_smul, smul_eq_mul, mul_comm]

private def calawE : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] V4 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

private lemma calaw_eta4_eq : eta4 = (stdGaussian (EuclideanSpace ℝ (Fin 4))).map calawE := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map]
  · have : (calawE ∘ WithLp.toLp 2 : V4 → V4) = id := by ext; rfl
    rw [this, Measure.map_id]; rfl
  · exact calawE.continuous.measurable
  · exact (PiLp.continuous_toLp 2 _).measurable

private instance calaw_isGaussian_eta4 : IsGaussian eta4 := by
  rw [calaw_eta4_eq]; infer_instance

private lemma calaw_eta4_mean (L : StrongDual ℝ V4) : eta4[L] = 0 := by
  rw [calaw_eta4_eq, integral_map calawE.continuous.measurable.aemeasurable (by fun_prop)]
  exact integral_strongDual_stdGaussian (L.comp (calawE : EuclideanSpace ℝ (Fin 4) →L[ℝ] V4))

private lemma calaw_eta4_var (L : StrongDual ℝ V4) (ℓ : Fin 4 → ℝ) (hℓ : ∀ x, L x = ∑ i, ℓ i * x i) :
    Var[L; eta4] = ∑ i, ℓ i ^ 2 := by
  have h : (L : V4 → ℝ) = ∑ i, fun ω : V4 => (fun (i : Fin 4) (y : ℝ) => ℓ i * y) i (ω i) := by
    funext x
    rw [hℓ x]; simp
  have hm : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
  have hm2 : ∀ i : Fin 4, MemLp (fun y : ℝ => ℓ i * y) 2 (gaussianReal 0 1) :=
    fun i => hm.const_mul (ℓ i)
  have hv := variance_sum_pi (μ := fun _ : Fin 4 => gaussianReal 0 1)
    (X := fun i y => ℓ i * y) hm2
  rw [← h] at hv
  unfold eta4
  rw [hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [variance_const_mul]
  have : Var[fun y : ℝ => y; gaussianReal 0 1] = 1 := variance_id_gaussianReal
  rw [this]; simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ca_law_X (hX : IsMIQField P X) (θ : Θ) : P.map (X θ) = eta4 := by
  have := hX.isProb
  have hG : HasGaussianLaw (X θ) P := hX.gaussian.hasGaussianLaw_eval θ
  have : IsGaussian (P.map (X θ)) := hG.isGaussian_map
  have hmeas := hX.meas θ
  have hi : ∀ i : Fin 4, MemLp (fun ω => X θ ω i) 2 P := fun i =>
    (hG.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)).memLp_two
  have hii : ∀ i j : Fin 4, Integrable (fun ω => X θ ω i * X θ ω j) P := fun i j =>
    (hi i).integrable_mul (hi j)
  have h1 : ∀ i : Fin 4, Integrable (fun ω => X θ ω i) P := fun i => (hi i).integrable (by norm_num)
  apply Measure.ext_of_charFunDual
  funext L
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq (μ := eta4)]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin 4 → ℝ, ∀ x, L x = ∑ i, ℓ i * x i := ⟨_, calaw_dual_eq L⟩
  have hmean : (P.map (X θ))[L] = 0 := by
    rw [integral_map hmeas.aemeasurable L.continuous.aestronglyMeasurable]
    simp_rw [hℓ]
    rw [integral_finsetSum _ (fun i _ => (h1 i).const_mul _)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hX.mean_zero]; simp
  have hvar : Var[L; P.map (X θ)] = ∑ i, ℓ i ^ 2 := by
    rw [variance_map L.continuous.measurable.aemeasurable hmeas.aemeasurable]
    have hm0 : P[(L : V4 → ℝ) ∘ X θ] = 0 := by
      have := hmean
      rwa [integral_map hmeas.aemeasurable L.continuous.aestronglyMeasurable] at this
    rw [variance_of_integral_eq_zero (L.continuous.measurable.comp hmeas).aemeasurable hm0]
    have hsq : ∀ ω, ((L : V4 → ℝ) ∘ X θ) ω ^ 2 = ∑ i, ∑ j, ℓ i * ℓ j * (X θ ω i * X θ ω j) := by
      intro ω
      simp only [Function.comp_apply]
      rw [hℓ, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hsq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hii i j).const_mul _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => (hii i j).const_mul _)]
    have hc : ∀ j, ∫ ω, ℓ i * ℓ j * (X θ ω i * X θ ω j) ∂P = ℓ i * ℓ j * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
      intro j
      rw [integral_const_mul, hX.cov θ θ i j, sub_self, ca_Rcov_zero]
    simp_rw [hc]
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
    · simp
  rw [integral_complex_ofReal, integral_complex_ofReal, hmean, calaw_eta4_mean, hvar, calaw_eta4_var L ℓ hℓ]

end GwPaper.Cr
