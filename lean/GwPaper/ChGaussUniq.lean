-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: a centred Gaussian vector is determined by its covariance (explicit linear model)

If `Y : Ω → ι → ℝ` has a Gaussian law, mean `0` and `E[Y_i Y_j] = Σ_m A_im A_jm`, then `law(Y) = law(A ξ)`,
`ξ ~ chStd κ`.

## Proof plan
* `chStd κ` is Gaussian: `Measure.pi` of `gaussianReal 0 1`; via `map_pi_eq_stdGaussian` it is the image of
  `stdGaussian (EuclideanSpace ℝ κ)` under the continuous linear equivalence `EuclideanSpace ℝ κ ≃L (κ → ℝ)`
  (`PiLp.continuousLinearEquiv`), and `isGaussian_map_equiv_iff`; the image under `A.mulVec` (continuous linear,
  `Matrix.toLin'` + `LinearMap.toContinuousLinearMap`) is Gaussian (`isGaussian_map_of_measurable` / `HasGaussianLaw.map`).
* Both measures are probability measures on `ι → ℝ`; compare characteristic functions against every `L ∈ StrongDual`
  (`IsGaussian.charFunDual_eq`: `exp(i E L - Var L / 2)`). Means: `0` (`integral_finsetSum`, `hmean`; model:
  `integral_id_stdGaussian`). Variances of `L = Σ_i l_i · eval_i`: `Σ_{ij} l_i l_j E[Y_i Y_j]` (`hcov`, integrability
  from `HasGaussianLaw.memLp_two`) versus `Σ_m (Σ_i l_i A_im)^2` (independent coordinates: `variance_dual_stdGaussian`
  or `integral_mul` of independent centred coordinates of `Measure.pi`).
* Conclude with `Measure.ext_of_charFunDual` (finite-dimensional; or `Measure.ext_of_charFun` on the Euclidean copy).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma chgu_dual_expand {ι : Type*} [Fintype ι] [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ))
    (v : ι → ℝ) : L v = ∑ i, L (Pi.single i 1) * v i := by
  conv_lhs => rw [pi_eq_sum_univ v]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ext j
  by_cases h : i = j <;> simp [Pi.single_apply, h, eq_comm]

private lemma chgu_gauss_cf {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual ((chStd κ).map A.mulVec) L
      = Complex.exp (-(((∑ m, (∑ i, L (Pi.single i 1) * A i m) ^ 2 : ℝ) : ℂ) / 2)) := by
  have hA : Continuous A.mulVec := by fun_prop
  let Ac : (κ → ℝ) →L[ℝ] (ι → ℝ) := ⟨A.mulVecLin, hA⟩
  have hAc : (Ac : (κ → ℝ) → (ι → ℝ)) = A.mulVec := rfl
  rw [← hAc, charFunDual_map, chStd, charFunDual_pi]
  simp only [Complex.ofReal_sum, Finset.sum_div, ← Finset.sum_neg_distrib, Complex.exp_sum]
  refine Finset.prod_congr rfl fun m _ => ?_
  set c : ℝ := ∑ i, L (Pi.single i 1) * A i m with hc
  have hℓ : ∀ x : ℝ, ((L ∘SL Ac) ∘SL ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) m) x = c * x := by
    intro x
    have : ((L ∘SL Ac) ∘SL ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) m) x
        = x * ((L ∘SL Ac) (Pi.single m 1)) := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
      rw [show (Pi.single m x : κ → ℝ) = x • Pi.single m 1 by ext j; by_cases h : j = m <;> simp [h]]
      simp
    rw [this, mul_comm]
    congr 1
    simp only [ContinuousLinearMap.comp_apply]
    rw [hAc, chgu_dual_expand L]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec_single_one]
  rw [IsGaussian.charFunDual_eq]
  have h1 : (gaussianReal 0 1)[((L ∘SL Ac) ∘SL ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) m)] = 0 := by
    simp_rw [hℓ]
    rw [integral_const_mul]
    simp
  have h2 : Var[((L ∘SL Ac) ∘SL ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) m); gaussianReal 0 1] = c ^ 2 := by
    have : (((L ∘SL Ac) ∘SL ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) m) : ℝ → ℝ)
        = fun x => c * id x := by funext x; simp [hℓ]
    rw [this, variance_const_mul, variance_id_gaussianReal]
    simp
  rw [integral_complex_ofReal, h1, h2]
  simp [neg_div]

theorem ch_gauss_law_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {Y : Ω → ι → ℝ} (hY : HasGaussianLaw Y P)
    (hmean : ∀ i, ∫ ω, Y ω i ∂P = 0) (A : Matrix ι κ ℝ)
    (hcov : ∀ i j, ∫ ω, Y ω i * Y ω j ∂P = ∑ m, A i m * A j m) :
    P.map Y = (chStd κ).map A.mulVec := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map Y) := inferInstance
  have : IsProbabilityMeasure ((chStd κ).map A.mulVec) := by
    have : IsProbabilityMeasure (chStd κ) := by unfold chStd; infer_instance
    infer_instance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [chgu_gauss_cf, hY.charFunDual_map_eq]
  have hYi : ∀ i, MemLp (fun ω => Y ω i) 2 P := fun i =>
    (hY.eval (X := fun i ω => Y ω i) i).memLp_two
  have hL : ∀ ω, (L ∘ Y) ω = ∑ i, L (Pi.single i 1) * Y ω i := fun ω => chgu_dual_expand L (Y ω)
  have hLmem : MemLp (L ∘ Y) 2 P := by
    have : (L ∘ Y) = fun ω => ∑ i, L (Pi.single i 1) * Y ω i := funext hL
    rw [this]
    exact memLp_finsetSum _ fun i _ => (hYi i).const_mul _
  have hint : ∀ i, Integrable (fun ω => Y ω i) P := fun i => (hYi i).integrable (by norm_num)
  have h1 : P[L ∘ Y] = 0 := by
    simp_rw [hL]
    rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
    simp [integral_const_mul, hmean]
  have hprod : ∀ i j, Integrable (fun ω => Y ω i * Y ω j) P := fun i j =>
    (hYi i).integrable_mul (hYi j)
  have h2 : Var[L ∘ Y; P] = ∑ m, (∑ i, L (Pi.single i 1) * A i m) ^ 2 := by
    rw [variance_eq_sub hLmem, h1]
    have : (L ∘ Y) ^ 2 = fun ω => ∑ i, ∑ j, (L (Pi.single i 1) * L (Pi.single j 1)) * (Y ω i * Y ω j) := by
      funext ω
      simp only [Pi.pow_apply, hL, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hprod i j).const_mul _]
    simp_rw [integral_finsetSum _ fun j _ => (hprod _ j).const_mul _, integral_const_mul, hcov]
    simp only [sq, Finset.sum_mul_sum, mul_zero, sub_zero]
    simp_rw [Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
  rw [h1, h2]
  simp [neg_div]

end GwPaper.Cr
