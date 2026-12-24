-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs

/-!
# Cb: a Gaussian vector in `ι → ℝ⁴` is determined in law by its first and second moments

Generic (two possibly different probability spaces). Used for: the law of a point of an M_IQ field
(`= eta4`), equality of the finite-dimensional laws of two M_IQ fields (hence of their path laws and null
laws), and the rotation invariance of `eta4 ⊗ eta4`.

## Proof plan
`E := ι → V4` (finite product of finite products of `ℝ`: normed, complete, second countable, Borel).
`μᵢ := Qᵢ.map Uᵢ`; `HasGaussianLaw` gives `IsGaussian μᵢ` (`HasGaussianLaw.isGaussian_map`) and
`IsProbabilityMeasure`.
* Use `IsGaussian.ext_covarianceBilinDual` (Mathlib, Gaussian/CharFun.lean): equal means and equal
  `covarianceBilinDual`.
* Means: `∫ x ∂μᵢ = fun i k => ∫ Uᵢ ω i k ∂Qᵢ` (`integral_map`, then evaluate coordinates: the coordinate maps
  `x ↦ x i k` are continuous linear (`ContinuousLinearMap.proj`), `ContinuousLinearMap.integral_comp_comm`
  with integrability `HasGaussianLaw.integrable`), equal by `hmean` (`funext`).
* Covariance: for `L ∈ StrongDual ℝ E`, `L x = Σ_{i,k} L (Pi.single i (Pi.single k 1)) * x i k`
  (`ContinuousLinearMap` on a finite product: decompose `x = Σ_{i,k} x i k • e_{ik}`,
  `Finset.univ_sum_single`, `map_sum`, `map_smul`). `covarianceBilinDual_apply` (needs `MemLp id 2 μ`, from
  `IsGaussian.memLp_two_id`) writes it as `∫ (L x - L m)(L' x - L' m) dμ`; expand into the finite double sum
  `Σ Σ L e_{ik} L' e_{jl} (∫ x i k x j l - m_{ik} m_{jl})` (`integral_finset_sum`, `integral_mul_left`,
  integrability of products by `MemLp.integrable_mul` of `L²` coordinates), then `integral_map` back to `Uᵢ`
  and `hmean`, `hcov`.
-/

open MeasureTheory ProbabilityTheory Real Set

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

/-- Unit vector of coordinate `(i,k)`. -/
private def cbE {ι : Type*} [DecidableEq ι] (p : ι × Fin 4) : ι → V4 :=
  Pi.single p.1 (Pi.single p.2 1)

private lemma cbE_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → V4) :
    x = ∑ p : ι × Fin 4, x p.1 p.2 • cbE p := by
  funext i k
  simp only [Finset.sum_apply, Pi.smul_apply, cbE, smul_eq_mul]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

private lemma cb_dual_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (L : StrongDual ℝ (ι → V4))
    (x : ι → V4) : L x = ∑ p : ι × Fin 4, L (cbE p) * x p.1 p.2 := by
  conv_lhs => rw [cbE_decomp x]
  simp [map_sum, map_smul, mul_comm]

private lemma cb_coord_memLp {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {U : Ω → ι → V4} (h : HasGaussianLaw U Q) (i : ι) (k : Fin 4) :
    MemLp (fun ω => U ω i k) 2 Q := by
  have := (h.map_fun ((ContinuousLinearMap.proj k : V4 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : (ι → V4) →L[ℝ] V4))).memLp_two
  simpa using this

private lemma cb_mean {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {U : Ω → ι → V4} (h : HasGaussianLaw U Q) :
    (Q.map U)[id] = fun i k => ∫ ω, U ω i k ∂Q := by
  have hint : Integrable U Q := h.integrable
  have h1 : (Q.map U)[id] = ∫ ω, U ω ∂Q := by
    simp only [id_eq]
    exact integral_map h.aemeasurable aestronglyMeasurable_id
  rw [h1]
  funext i k
  have hi : ∀ i, Integrable (fun ω => U ω i) Q := fun i =>
    ((ContinuousLinearMap.proj i : (ι → V4) →L[ℝ] V4).integrable_comp hint)
  have hik : ∀ i k, Integrable (fun ω => U ω i k) Q := fun i k =>
    ((ContinuousLinearMap.proj k : V4 →L[ℝ] ℝ).integrable_comp (hi i))
  rw [eval_integral hi, eval_integral (hik i)]

private lemma cb_cov_formula {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} {U : Ω → ι → V4} (h : HasGaussianLaw U Q)
    (L L' : StrongDual ℝ (ι → V4)) :
    covarianceBilinDual (Q.map U) L L' =
      ∑ p : ι × Fin 4, ∑ q : ι × Fin 4, L (cbE p) * L' (cbE q) *
        ((∫ ω, U ω p.1 p.2 * U ω q.1 q.2 ∂Q) -
          (∫ ω, U ω p.1 p.2 ∂Q) * (∫ ω, U ω q.1 q.2 ∂Q)) := by
  haveI := h.isProbabilityMeasure
  haveI := h.isGaussian_map
  rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
    covariance_map L.continuous.aestronglyMeasurable L'.continuous.aestronglyMeasurable
      h.aemeasurable]
  have e1 : (L ∘ U) = fun ω => ∑ p : ι × Fin 4, L (cbE p) * U ω p.1 p.2 := by
    funext ω; exact cb_dual_apply L (U ω)
  have e2 : (L' ∘ U) = fun ω => ∑ p : ι × Fin 4, L' (cbE p) * U ω p.1 p.2 := by
    funext ω; exact cb_dual_apply L' (U ω)
  rw [e1, e2]
  have hm : ∀ (c : ℝ) (p : ι × Fin 4), MemLp (fun ω => c * U ω p.1 p.2) 2 Q :=
    fun c p => (cb_coord_memLp h p.1 p.2).const_mul c
  rw [covariance_fun_sum_fun_sum (fun p => hm (L (cbE p)) p) (fun p => hm (L' (cbE p)) p)]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_eq_sub (cb_coord_memLp h p.1 p.2) (cb_coord_memLp h q.1 q.2)]
  simp only [Pi.mul_apply]
  ring

theorem cb_gauss_law_eq {ι : Type*} [Fintype ι] {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Q₁ : Measure Ω₁} {Q₂ : Measure Ω₂} {U₁ : Ω₁ → ι → V4} {U₂ : Ω₂ → ι → V4}
    (h₁ : HasGaussianLaw U₁ Q₁) (h₂ : HasGaussianLaw U₂ Q₂)
    (hmean : ∀ i k, ∫ ω, U₁ ω i k ∂Q₁ = ∫ ω, U₂ ω i k ∂Q₂)
    (hcov : ∀ i k j l, ∫ ω, U₁ ω i k * U₁ ω j l ∂Q₁ = ∫ ω, U₂ ω i k * U₂ ω j l ∂Q₂) :
    Q₁.map U₁ = Q₂.map U₂ := by
  classical
  haveI := h₁.isGaussian_map
  haveI := h₂.isGaussian_map
  refine IsGaussian.ext_covarianceBilinDual ?_ ?_
  · rw [cb_mean h₁, cb_mean h₂]
    funext i k
    exact hmean i k
  · ext L L'
    rw [cb_cov_formula h₁ L L', cb_cov_formula h₂ L L']
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hcov p.1 p.2 q.1 q.2, hmean p.1 p.2, hmean q.1 q.2]

end GwPaper.Cr
