-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcDefs

/-!
# CcGaussExt: Gaussian measures are determined by mean and covariance (package)

* `cc_gauss_ext` (generic): two Gaussian measures on a complete second-countable normed space with the same mean
  and variance of every continuous linear form are equal.
* `cc_gauss_ext_V4`: on `ℝ⁴` (`V4 = Fin 4 → ℝ`) it suffices that `E z_i` and `E z_i z_j` agree.

## Proof plan
1. `cc_gauss_ext`: `IsGaussian.charFunDual_eq` (Mathlib `Probability/Distributions/Gaussian/Basic.lean`):
   `charFunDual μ L = exp (μ[L] * I - Var[L; μ]/2)`; rewrite with `hmean`, `hvar`; `Measure.ext_of_charFunDual`
   (`funext`). Both measures are finite (`IsGaussian.toIsProbabilityMeasure`).
2. `cc_gauss_ext_V4`: for `L : StrongDual ℝ V4`, `L z = Σ_i c_i z_i` with `c_i = L (Pi.single i 1)`
   (`LinearMap.pi_apply_eq_sum_univ` or `Finset.univ_sum_single` + `map_sum`, `map_smul`).
   Integrability of `z_i` and `z_i z_j` under a Gaussian measure: `IsGaussian.memLp_two_id`/`memLp_id μ 2` composed with
   the continuous linear projection (`ContinuousLinearMap.proj i`, `MemLp.continuousLinearMap_comp`), then
   `MemLp.integrable_mul` for products (`p = q = 2`).
   Mean: `∫ L = Σ c_i ∫ z_i` (`integral_finsetSum`, `integral_const_mul`), equal by `hmean`.
   Variance: `variance_def'` (needs `MemLp L 2`: `IsGaussian.memLp_dual`): `Var[L] = ∫ L² - (∫ L)²` and
   `∫ L² = Σ_i Σ_j c_i c_j ∫ z_i z_j` (`Finset.sum_mul_sum`, `integral_finsetSum`), equal by `hcov`. Apply step 1.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cc_gauss_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [IsGaussian μ] [IsGaussian ν]
    (hmean : ∀ L : StrongDual ℝ E, ∫ x, L x ∂μ = ∫ x, L x ∂ν)
    (hvar : ∀ L : StrongDual ℝ E, variance (fun x => L x) μ = variance (fun x => L x) ν) :
    μ = ν := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq]
  have h1 : μ[L] = ν[L] := hmean L
  have h2 : Var[L; μ] = Var[L; ν] := hvar L
  simp only [integral_complex_ofReal, h1, h2]

private lemma ccgext_decomp (L : StrongDual ℝ V4) (z : V4) :
    L z = ∑ i, L (Pi.single i 1) * z i := by
  conv_lhs => rw [pi_eq_sum_univ z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun j : Fin 4 => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [map_smul, this, smul_eq_mul, mul_comm]

private lemma ccgext_memLp (μ : Measure V4) [IsGaussian μ] (i : Fin 4) :
    MemLp (fun z : V4 => z i) 2 μ :=
  IsGaussian.memLp_dual μ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) 2 (by simp)

private lemma ccgext_int1 (μ : Measure V4) [IsGaussian μ] (i : Fin 4) :
    Integrable (fun z : V4 => z i) μ := (ccgext_memLp μ i).integrable (by norm_num)

private lemma ccgext_int2 (μ : Measure V4) [IsGaussian μ] (i j : Fin 4) :
    Integrable (fun z : V4 => z i * z j) μ :=
  (ccgext_memLp μ i).integrable_mul (ccgext_memLp μ j)

private lemma ccgext_mean (μ : Measure V4) [IsGaussian μ] (L : StrongDual ℝ V4) :
    ∫ z, L z ∂μ = ∑ i, L (Pi.single i 1) * ∫ z, z i ∂μ := by
  rw [integral_congr_ae (Filter.Eventually.of_forall (ccgext_decomp L))]
  rw [integral_finsetSum _ (fun i _ => (ccgext_int1 μ i).const_mul _)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

private lemma ccgext_sq (μ : Measure V4) [IsGaussian μ] (L : StrongDual ℝ V4) :
    ∫ z, (L z) ^ 2 ∂μ =
      ∑ i, ∑ j, L (Pi.single i 1) * L (Pi.single j 1) * ∫ z, z i * z j ∂μ := by
  have e : ∀ z : V4, (L z) ^ 2 =
      ∑ i, ∑ j, L (Pi.single i 1) * L (Pi.single j 1) * (z i * z j) := by
    intro z
    rw [pow_two]
    conv_lhs => rw [ccgext_decomp L z]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (ccgext_int2 μ i j).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (ccgext_int2 μ i j).const_mul _)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

private lemma ccgext_var (μ : Measure V4) [IsGaussian μ] (L : StrongDual ℝ V4) :
    variance (fun x => L x) μ =
      ∑ i, ∑ j, L (Pi.single i 1) * L (Pi.single j 1) * ∫ z, z i * z j ∂μ
        - (∑ i, L (Pi.single i 1) * ∫ z, z i ∂μ) ^ 2 := by
  have hL : MemLp (fun x => L x) 2 μ := IsGaussian.memLp_dual μ L 2 (by simp)
  have := variance_eq_sub (μ := μ) hL
  rw [this]
  have e1 : μ[(fun x => L x) ^ 2] = ∫ z, (L z) ^ 2 ∂μ := rfl
  rw [e1, ccgext_sq, ← ccgext_mean]

theorem cc_gauss_ext_V4 {μ ν : Measure V4} [IsGaussian μ] [IsGaussian ν]
    (hmean : ∀ i, ∫ z, z i ∂μ = ∫ z, z i ∂ν)
    (hcov : ∀ i j, ∫ z, z i * z j ∂μ = ∫ z, z i * z j ∂ν) :
    μ = ν := by
  refine cc_gauss_ext (fun L => ?_) (fun L => ?_)
  · rw [ccgext_mean, ccgext_mean]
    simp_rw [hmean]
  · rw [ccgext_var, ccgext_var]
    simp_rw [hmean, hcov]

end GwPaper.Cr
