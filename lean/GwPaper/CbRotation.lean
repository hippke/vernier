-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbPointLaw
import GwPaper.CbDefs

/-!
# Cb: `eta4 ⊗ eta4` is invariant under `(z, w) ↦ (a z + b w, b z - a w)` for `a² + b² = 1`

## Proof plan
Transport to `Bool → V4` (or `Fin 2 → V4`) with the measurable linear equivalence
`e : V4 × V4 ≃ (Fin 2 → V4)`, `e (z, w) = ![z, w]` (`MeasurableEquiv.piFinTwo`/`finTwoArrowEquiv` reversed).
* `HasGaussianLaw (e ∘ id) (eta4.prod eta4)`: the coordinates `Prod.fst`, `Prod.snd` are independent under the
  product measure with Gaussian laws `eta4` (`cb_eta4_isGaussian`), so `IndepFun.hasGaussianLaw`; compose with
  the continuous linear equivalence `e`.
* `HasGaussianLaw (e ∘ cbRot a b)`: `cbRot a b` is continuous linear, so `HasGaussianLaw.map_fun`.
* Means `0` (`cb_eta4_mean`, `integral_prod`, linearity); covariances: for the identity side
  `E[z_k z_l] = E[w_k w_l] = δ_kl`, `E[z_k w_l] = 0` (`MeasureTheory.integral_prod_mul`, `cb_eta4_cov`,
  `cb_eta4_mean`); for the rotated side `E[(a z_k + b w_k)(a z_l + b w_l)] = (a²+b²) δ = δ`,
  `E[(b z_k - a w_k)(b z_l - a w_l)] = δ`, `E[(a z_k + b w_k)(b z_l - a w_l)] = (ab - ab) δ = 0`.
* `cb_gauss_law_eq` gives `(η⊗η).map (e ∘ cbRot) = (η⊗η).map e`; apply `e.symm` (`Measure.map_map`,
  `MeasurableEquiv.symm_comp_self`).
-/

open MeasureTheory ProbabilityTheory Real Set

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cbRot_measurable (a b : ℝ) : Measurable (cbRot a b) := by
  have : Continuous (cbRot a b) := by
    unfold cbRot
    fun_prop
  exact this.measurable

theorem cbRot_involutive {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (p : V4 × V4) :
    cbRot a b (cbRot a b p) = p := by
  refine Prod.ext ?_ ?_
  · funext k
    simp only [cbRot, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (p.1 k) * hab
  · funext k
    simp only [cbRot, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (p.2 k) * hab

private instance cbr_prob : IsProbabilityMeasure eta4 := by
  unfold eta4; infer_instance

/-- The pair map `V4 × V4 → (Fin 2 → V4)`. -/
private def cbrPair (p : V4 × V4) : Fin 2 → V4 := ![p.1, p.2]

private lemma cbrPair_meas : Measurable cbrPair := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

private lemma cbr_gauss_id : HasGaussianLaw (id : V4 × V4 → V4 × V4) (eta4.prod eta4) := by
  haveI : IsGaussian eta4 := cb_eta4_isGaussian
  exact IsGaussian.hasGaussianLaw_id

private def cbrL : (V4 × V4) →L[ℝ] (Fin 2 → V4) :=
  ContinuousLinearMap.pi fun i => if i = 0 then ContinuousLinearMap.fst ℝ V4 V4
    else ContinuousLinearMap.snd ℝ V4 V4

private lemma cbrL_apply (p : V4 × V4) : cbrL p = cbrPair p := by
  funext i
  fin_cases i <;> simp [cbrL, cbrPair]

private def cbrLrot (a b : ℝ) : (V4 × V4) →L[ℝ] (Fin 2 → V4) :=
  ContinuousLinearMap.pi fun i => if i = 0
    then a • ContinuousLinearMap.fst ℝ V4 V4 + b • ContinuousLinearMap.snd ℝ V4 V4
    else b • ContinuousLinearMap.fst ℝ V4 V4 - a • ContinuousLinearMap.snd ℝ V4 V4

private lemma cbrLrot_apply (a b : ℝ) (p : V4 × V4) : cbrLrot a b p = cbrPair (cbRot a b p) := by
  funext i
  fin_cases i <;> simp [cbrLrot, cbrPair, cbRot]

private lemma cbr_memLp1 (k : Fin 4) : MemLp (fun p : V4 × V4 => p.1 k) 2 (eta4.prod eta4) := by
  have := (cbr_gauss_id.map_fun (((ContinuousLinearMap.proj k : V4 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ V4 V4)))).memLp_two
  simpa using this

private lemma cbr_memLp2 (k : Fin 4) : MemLp (fun p : V4 × V4 => p.2 k) 2 (eta4.prod eta4) := by
  have := (cbr_gauss_id.map_fun (((ContinuousLinearMap.proj k : V4 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ V4 V4)))).memLp_two
  simpa using this

private lemma cbr_int1 (k : Fin 4) : Integrable (fun p : V4 × V4 => p.1 k) (eta4.prod eta4) :=
  (cbr_memLp1 k).integrable (by norm_num)

private lemma cbr_int2 (k : Fin 4) : Integrable (fun p : V4 × V4 => p.2 k) (eta4.prod eta4) :=
  (cbr_memLp2 k).integrable (by norm_num)

private lemma cbr_mean1 (k : Fin 4) : ∫ p : V4 × V4, p.1 k ∂(eta4.prod eta4) = 0 := by
  have := integral_prod (μ := eta4) (ν := eta4) (fun p : V4 × V4 => p.1 k)
    (by simpa using cbr_int1 k)
  rw [this]; simp [cb_eta4_mean]

private lemma cbr_mean2 (k : Fin 4) : ∫ p : V4 × V4, p.2 k ∂(eta4.prod eta4) = 0 := by
  have := integral_prod (μ := eta4) (ν := eta4) (fun p : V4 × V4 => p.2 k)
    (by simpa using cbr_int2 k)
  rw [this]; simp [cb_eta4_mean]

private lemma cbr_cov11 (k l : Fin 4) :
    ∫ p : V4 × V4, p.1 k * p.1 l ∂(eta4.prod eta4) = if k = l then 1 else 0 := by
  have := integral_prod (μ := eta4) (ν := eta4) (fun p : V4 × V4 => p.1 k * p.1 l)
    ((cbr_memLp1 k).integrable_mul (cbr_memLp1 l))
  rw [this]; simp [cb_eta4_cov]

private lemma cbr_cov22 (k l : Fin 4) :
    ∫ p : V4 × V4, p.2 k * p.2 l ∂(eta4.prod eta4) = if k = l then 1 else 0 := by
  have := integral_prod (μ := eta4) (ν := eta4) (fun p : V4 × V4 => p.2 k * p.2 l)
    ((cbr_memLp2 k).integrable_mul (cbr_memLp2 l))
  rw [this]; simp [cb_eta4_cov]

private lemma cbr_cov12 (k l : Fin 4) :
    ∫ p : V4 × V4, p.1 k * p.2 l ∂(eta4.prod eta4) = 0 := by
  have := integral_prod (μ := eta4) (ν := eta4) (fun p : V4 × V4 => p.1 k * p.2 l)
    ((cbr_memLp1 k).integrable_mul (cbr_memLp2 l))
  rw [this]
  simp [integral_mul_const, integral_const_mul, cb_eta4_mean]

private lemma cbr_cov21 (k l : Fin 4) :
    ∫ p : V4 × V4, p.2 k * p.1 l ∂(eta4.prod eta4) = 0 := by
  have := cbr_cov12 l k
  simpa [mul_comm] using this

private lemma cbr_lin_mean (c d : ℝ) (k : Fin 4) :
    ∫ p : V4 × V4, (c * p.1 k + d * p.2 k) ∂(eta4.prod eta4) = 0 := by
  rw [integral_add ((cbr_int1 k).const_mul c) ((cbr_int2 k).const_mul d),
    integral_const_mul, integral_const_mul, cbr_mean1, cbr_mean2]
  simp

private lemma cbr_lin_cov (c d c' d' : ℝ) (k l : Fin 4) :
    ∫ p : V4 × V4, (c * p.1 k + d * p.2 k) * (c' * p.1 l + d' * p.2 l) ∂(eta4.prod eta4)
      = (c * c' + d * d') * (if k = l then 1 else 0) := by
  have i11 := (cbr_memLp1 k).integrable_mul (cbr_memLp1 l)
  have i12 := (cbr_memLp1 k).integrable_mul (cbr_memLp2 l)
  have i21 := (cbr_memLp2 k).integrable_mul (cbr_memLp1 l)
  have i22 := (cbr_memLp2 k).integrable_mul (cbr_memLp2 l)
  have e : (fun p : V4 × V4 => (c * p.1 k + d * p.2 k) * (c' * p.1 l + d' * p.2 l)) =
      fun p => (c * c') * (p.1 k * p.1 l) + (c * d') * (p.1 k * p.2 l)
        + (d * c') * (p.2 k * p.1 l) + (d * d') * (p.2 k * p.2 l) := by
    funext p; ring
  rw [e, integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, cbr_cov11, cbr_cov12, cbr_cov21, cbr_cov22]
  · ring
  · exact i11.const_mul _
  · exact i12.const_mul _
  · exact (i11.const_mul _).add (i12.const_mul _)
  · exact i21.const_mul _
  · exact ((i11.const_mul _).add (i12.const_mul _)).add (i21.const_mul _)
  · exact i22.const_mul _

theorem cbRot_preserves {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    (eta4.prod eta4).map (cbRot a b) = eta4.prod eta4 := by
  have h₁ : HasGaussianLaw (fun p : V4 × V4 => cbrPair (cbRot a b p)) (eta4.prod eta4) := by
    have := cbr_gauss_id.map_fun (cbrLrot a b)
    simpa [Function.comp_def, cbrLrot_apply] using this
  have h₂ : HasGaussianLaw (fun p : V4 × V4 => cbrPair p) (eta4.prod eta4) := by
    have := cbr_gauss_id.map_fun cbrL
    simpa [Function.comp_def, cbrL_apply] using this
  have L0 : ∀ (p : V4 × V4) (k : Fin 4), cbrPair (cbRot a b p) 0 k = a * p.1 k + b * p.2 k := by
    intro p k; simp [cbrPair, cbRot]
  have L1 : ∀ (p : V4 × V4) (k : Fin 4), cbrPair (cbRot a b p) 1 k = b * p.1 k - a * p.2 k := by
    intro p k; simp [cbrPair, cbRot]
  have M0 : ∀ (p : V4 × V4) (k : Fin 4), cbrPair p 0 k = p.1 k := by
    intro p k; simp [cbrPair]
  have M1 : ∀ (p : V4 × V4) (k : Fin 4), cbrPair p 1 k = p.2 k := by
    intro p k; simp [cbrPair]
  have sub_eq : ∀ k : Fin 4, ∀ (p : V4 × V4), b * p.1 k - a * p.2 k = b * p.1 k + (-a) * p.2 k := by
    intro k p; ring
  have key := cb_gauss_law_eq h₁ h₂
    (fun i k => by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [L0, M0]
        rw [cbr_lin_mean a b k, cbr_mean1]
      · simp only [L1, M1, sub_eq k]
        rw [cbr_lin_mean b (-a) k, cbr_mean2])
    (fun i k j l => by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [L0, M0]
        rw [cbr_lin_cov a b a b k l, cbr_cov11]
        rw [show a * a + b * b = 1 by nlinarith, one_mul]
      · simp only [L0, L1, M0, M1, sub_eq l]
        rw [cbr_lin_cov a b b (-a) k l, cbr_cov12]
        rw [show a * b + b * -a = 0 by ring, zero_mul]
      · simp only [L0, L1, M0, M1, sub_eq k]
        rw [cbr_lin_cov b (-a) a b k l, cbr_cov21]
        rw [show b * a + -a * b = 0 by ring, zero_mul]
      · simp only [L1, M1, sub_eq k, sub_eq l]
        rw [cbr_lin_cov b (-a) b (-a) k l, cbr_cov22]
        rw [show b * b + -a * -a = 1 by nlinarith, one_mul])
  let f : (Fin 2 → V4) → V4 × V4 := fun u => (u 0, u 1)
  have hf : Measurable f := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hfe : f ∘ cbrPair = id := by funext p; simp [f, cbrPair]
  have hm : Measurable (cbRot a b) := cbRot_measurable a b
  have := congrArg (fun m => m.map f) key
  rw [show (fun p : V4 × V4 => cbrPair (cbRot a b p)) = cbrPair ∘ cbRot a b from rfl,
    show (fun p : V4 × V4 => cbrPair p) = cbrPair from rfl,
    Measure.map_map hf (cbrPair_meas.comp hm), Measure.map_map hf cbrPair_meas] at this
  have h3 : f ∘ (cbrPair ∘ cbRot a b) = cbRot a b := by
    funext p; simp [f, cbrPair, Function.comp_def]
  rw [h3, hfe, Measure.map_id] at this
  exact this

end GwPaper.Cr
