-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbVarSq

/-!
# Cb: variance of the K-average bounded by the chaos expansion with the overlap moments

`E[G²] - (radMean h)² ≤ Σ_{m=1}^{M1} c_m μ_m + (Var h - Σ_{m≤M1} c_m) μ_{M1+1}` with `μ_m = ovMom m`
(U5 Lemma I2 + Lemma I4's variance formula; the pair covariance bound is `cc_pair_cov_le` with
`g = γ(θ' - θ)`, `‖g‖ ≤ 1`).

## Proof plan
Notation as in CbVarSq; `r := radMean h`, `c_m := chaosCoef h m`, `t := radSecond h - r² - Σ_{m∈Icc 1 M1} c_m`,
`V := (volume Kbox).toReal > 0`, `γ' θ θ' := ‖gam (θ' - θ)‖`.
* Pointwise in `(θ, θ')`: `∫ H θ ω * H θ' ω ∂P ≤ r² + Σ_m c_m γ'^{2m} + t γ'^{2(M1+1)}` by
  `cc_pair_cov_le (cbField_pair_gauss hX θ θ') (fun i => ⟨hX.mean_zero θ i, hX.mean_zero θ' i⟩)
   (cbField_cov_self hX θ) (cbField_cov_self hX θ') (hX.cov θ θ') (cbGam_norm_le _) cbHtr_measurable
   cbHtr_sq_integrableOn M1` (with `haveI := hX.isProb`).
* Integrate over `K × K` (iterated `setIntegral_mono_on` twice, or via `integral_prod` + `integral_mono`):
  LHS integrable by `cbPairMom_integrable`; RHS integrable as a finite sum of bounded continuous functions
  (`cbGam_continuous`, `‖·‖^n ≤ 1`) on a finite measure.
* Evaluate: `∫_K ∫_K r² = V² r²`; `∫_K ∫_K γ'^{2m} = V² ovMom m` (unfold `ovMom`:
  `ovMom m = V⁻¹² * ∫∫`, so `∫∫ = V² ovMom m` by `field_simp`); linearity (`integral_add`, `integral_finsetSum`,
  `integral_mul_left`).
* Multiply by `V⁻²` and use `cbGbar_sq_mean`: `E[G²] ≤ r² + Σ c_m ovMom m + t ovMom (M1+1)`; `linarith`.
No sign condition on `c_m` or `t` is needed here (exact linear combination).
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}
  {ystar : ℝ} {what : ℕ → ℝ} {J : ℕ}

/-- pointwise pair bound -/
private lemma cbvp_pair (hX : IsMIQField P X) (M1 : ℕ) (θ θ' : Θ) :
    ∫ ω, htr ystar what J (twoF (X θ ω)) * htr ystar what J (twoF (X θ' ω)) ∂P -
        radMean (htr ystar what J) ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 M1, chaosCoef (htr ystar what J) m * ‖gam (θ' - θ)‖ ^ (2 * m) +
        (radSecond (htr ystar what J) - radMean (htr ystar what J) ^ 2 -
          ∑ m ∈ Finset.Icc 1 M1, chaosCoef (htr ystar what J) m) *
          ‖gam (θ' - θ)‖ ^ (2 * (M1 + 1)) := by
  haveI := hX.isProb
  exact cc_pair_cov_le (cbField_pair_gauss hX θ θ') (fun i => ⟨hX.mean_zero θ i, hX.mean_zero θ' i⟩)
    (cbField_cov_self hX θ) (cbField_cov_self hX θ') (hX.cov θ θ') (cbGam_norm_le _)
    cbHtr_measurable cbHtr_sq_integrableOn M1

private lemma cbvp_fn_meas (n : ℕ) : Measurable fun p : Θ × Θ => ‖gam (p.2 - p.1)‖ ^ n :=
  (cbGam_continuous.norm.comp (continuous_snd.sub continuous_fst)).pow n |>.measurable

private lemma cbvp_fn_int (n : ℕ) :
    Integrable (fun p : Θ × Θ => ‖gam (p.2 - p.1)‖ ^ n)
      ((volume.restrict Kbox).prod (volume.restrict Kbox)) := by
  haveI : IsFiniteMeasure (volume.restrict Kbox) :=
    isFiniteMeasure_restrict.2 cbKbox_volume_ne_top
  refine Integrable.of_bound (C := 1) (cbvp_fn_meas n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_pow, norm_norm]
  exact pow_le_one₀ (norm_nonneg _) (cbGam_norm_le _)

private lemma cbvp_ov (n : ℕ) :
    ∫ p : Θ × Θ, ‖gam (p.2 - p.1)‖ ^ n ∂((volume.restrict Kbox).prod (volume.restrict Kbox)) =
      ∫ θ in Kbox, ∫ θ' in Kbox, ‖gam (θ' - θ)‖ ^ n := by
  rw [integral_prod _ (cbvp_fn_int n)]

private lemma cbvp_ov' (m : ℕ) :
    ∫ p : Θ × Θ, ‖gam (p.2 - p.1)‖ ^ (2 * m)
        ∂((volume.restrict Kbox).prod (volume.restrict Kbox)) =
      ((volume Kbox).toReal) ^ 2 * ovMom m := by
  rw [cbvp_ov]
  unfold ovMom
  have hV := cbKbox_toReal_pos
  field_simp

theorem cbGbar_var_le (hX : IsMIQField P X) (hw0 : ∀ j, 0 ≤ what j) (M1 : ℕ) :
    ∫ ω, cbAvg (htr ystar what J) X ω ^ 2 ∂P - radMean (htr ystar what J) ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 M1, chaosCoef (htr ystar what J) m * ovMom m +
        (radSecond (htr ystar what J) - radMean (htr ystar what J) ^ 2 -
          ∑ m ∈ Finset.Icc 1 M1, chaosCoef (htr ystar what J) m) * ovMom (M1 + 1) := by
  haveI := hX.isProb
  haveI : IsFiniteMeasure (volume.restrict Kbox) :=
    isFiniteMeasure_restrict.2 cbKbox_volume_ne_top
  set μK : Measure Θ := volume.restrict Kbox with hμK
  set r := radMean (htr ystar what J) with hr
  set c := fun m => chaosCoef (htr ystar what J) m with hc
  set t := radSecond (htr ystar what J) - r ^ 2 -
    ∑ m ∈ Finset.Icc 1 M1, chaosCoef (htr ystar what J) m with ht
  set V := (volume Kbox).toReal with hV
  have hVpos : 0 < V := cbKbox_toReal_pos
  -- RHS function
  set R : Θ × Θ → ℝ := fun p => r ^ 2 + (∑ m ∈ Finset.Icc 1 M1, c m * ‖gam (p.2 - p.1)‖ ^ (2 * m) +
      t * ‖gam (p.2 - p.1)‖ ^ (2 * (M1 + 1))) with hR
  have hS : Integrable (fun p : Θ × Θ => ∑ m ∈ Finset.Icc 1 M1, c m * ‖gam (p.2 - p.1)‖ ^ (2 * m))
      (μK.prod μK) := integrable_finsetSum _ fun m _ => (cbvp_fn_int (2 * m)).const_mul (c m)
  have hT : Integrable (fun p : Θ × Θ => t * ‖gam (p.2 - p.1)‖ ^ (2 * (M1 + 1))) (μK.prod μK) :=
    (cbvp_fn_int (2 * (M1 + 1))).const_mul t
  have hRint : Integrable R (μK.prod μK) := (integrable_const (r ^ 2)).add (hS.add hT)
  have hRval : ∫ p, R p ∂(μK.prod μK) =
      V ^ 2 * (r ^ 2 + (∑ m ∈ Finset.Icc 1 M1, c m * ovMom m + t * ovMom (M1 + 1))) := by
    have h1 : ∫ p : Θ × Θ, r ^ 2 ∂(μK.prod μK) = V ^ 2 * r ^ 2 := by
      rw [integral_const, smul_eq_mul]
      congr 1
      rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, hμK, Measure.restrict_apply_univ,
        ENNReal.toReal_mul, sq]
    have h2 : ∀ m ∈ Finset.Icc 1 M1, ∫ p : Θ × Θ, c m * ‖gam (p.2 - p.1)‖ ^ (2 * m) ∂(μK.prod μK)
        = V ^ 2 * (c m * ovMom m) := by
      intro m _
      rw [integral_const_mul, cbvp_ov']; ring
    have h3 : ∫ p : Θ × Θ, t * ‖gam (p.2 - p.1)‖ ^ (2 * (M1 + 1)) ∂(μK.prod μK)
        = V ^ 2 * (t * ovMom (M1 + 1)) := by
      rw [integral_const_mul, cbvp_ov']; ring
    rw [hR]
    simp only
    rw [integral_add (integrable_const _), integral_add, h1, integral_finsetSum _ (fun m _ =>
      (cbvp_fn_int (2 * m)).const_mul (c m)), Finset.sum_congr rfl h2, h3, ← Finset.mul_sum]
    · ring
    · exact hS
    · exact hT
    · exact hS.add hT
  have hmono : ∫ p : Θ × Θ, ∫ ω, htr ystar what J (twoF (X p.1 ω)) *
      htr ystar what J (twoF (X p.2 ω)) ∂P ∂(μK.prod μK) ≤ ∫ p, R p ∂(μK.prod μK) := by
    refine integral_mono (cbPairMom_integrable hX hw0) hRint (fun p => ?_)
    have := cbvp_pair (ystar := ystar) (what := what) (J := J) hX M1 p.1 p.2
    simp only [hR]
    linarith
  have hI : ∫ θ in Kbox, ∫ θ' in Kbox, ∫ ω, htr ystar what J (twoF (X θ ω)) *
      htr ystar what J (twoF (X θ' ω)) ∂P = ∫ p : Θ × Θ, ∫ ω, htr ystar what J (twoF (X p.1 ω)) *
      htr ystar what J (twoF (X p.2 ω)) ∂P ∂(μK.prod μK) :=
    (integral_prod _ (cbPairMom_integrable hX hw0)).symm
  rw [cbGbar_sq_mean hX hw0, hI]
  rw [hRval] at hmono
  have h2 : V⁻¹ ^ 2 * ∫ p : Θ × Θ, ∫ ω, htr ystar what J (twoF (X p.1 ω)) *
      htr ystar what J (twoF (X p.2 ω)) ∂P ∂(μK.prod μK) ≤
      V⁻¹ ^ 2 * (V ^ 2 * (r ^ 2 + (∑ m ∈ Finset.Icc 1 M1, c m * ovMom m + t * ovMom (M1 + 1)))) :=
    mul_le_mul_of_nonneg_left hmono (by positivity)
  have h3 : V⁻¹ ^ 2 * (V ^ 2 * (r ^ 2 + (∑ m ∈ Finset.Icc 1 M1, c m * ovMom m + t * ovMom (M1 + 1))))
      = r ^ 2 + (∑ m ∈ Finset.Icc 1 M1, c m * ovMom m + t * ovMom (M1 + 1)) := by
    field_simp
  rw [h3] at h2
  linarith

end GwPaper.Cr
