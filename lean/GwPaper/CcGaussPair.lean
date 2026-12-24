-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcGaussExt

/-!
# CcGaussPair: Gaussian measures on `ℝ⁴ × ℝ⁴` are determined by coordinate moments (package)

Statement `cc_gauss_ext_pair`: two Gaussian measures on `V4 × V4` with equal means of `p.1 i`, `p.2 i` and equal
second moments `E p.1 i p.1 j`, `E p.1 i p.2 j`, `E p.2 i p.2 j` are equal.

## Proof plan
As `CcGaussExt.cc_gauss_ext_V4`, with `L (x, y) = Σ_i a_i x_i + Σ_j b_j y_j`, `a_i = L (Pi.single i 1, 0)`,
`b_j = L (0, Pi.single j 1)` (`L (x, y) = L (x, 0) + L (0, y)`, `Prod.mk_add_mk`, then the `V4` expansion on each part;
`L.comp (ContinuousLinearMap.inl ℝ V4 V4)` and `.inr`). Second moment of `L`: four double sums, using `h11`, `h12`,
`h22` and `h12` again for the `(y, x)` block (`mul_comm`). Integrability of `p.1 i`, `p.2 j` and products: Gaussian
`MemLp id 2` (`IsGaussian.memLp_two_id`) composed with continuous linear projections
(`(ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ V4 V4)`), `MemLp.integrable_mul`.
Conclude with `CcGaussExt.cc_gauss_ext` (`V4 × V4` is complete, second countable, Borel: instances).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private def ccgpX : Fin 4 ⊕ Fin 4 → V4 × V4 → ℝ
  | Sum.inl i => fun p => p.1 i
  | Sum.inr j => fun p => p.2 j

private def ccgpC (L : StrongDual ℝ (V4 × V4)) : Fin 4 ⊕ Fin 4 → ℝ
  | Sum.inl i => L ((Pi.single i 1 : V4), (0 : V4))
  | Sum.inr j => L ((0 : V4), (Pi.single j 1 : V4))

private lemma ccgp_decomp1 (L : StrongDual ℝ V4) (z : V4) :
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

private lemma ccgp_decomp (L : StrongDual ℝ (V4 × V4)) (p : V4 × V4) :
    L p = ∑ k, ccgpC L k * ccgpX k p := by
  have h : p = (p.1, (0 : V4)) + ((0 : V4), p.2) := by simp
  have e1 := ccgp_decomp1 (L.comp (ContinuousLinearMap.inl ℝ V4 V4)) p.1
  have e2 := ccgp_decomp1 (L.comp (ContinuousLinearMap.inr ℝ V4 V4)) p.2
  rw [Fintype.sum_sum_type]
  conv_lhs => rw [h, map_add]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at e1 e2
  rw [e1, e2]
  simp [ccgpC, ccgpX]

private lemma ccgp_memLp (μ : Measure (V4 × V4)) [IsGaussian μ] (k : Fin 4 ⊕ Fin 4) :
    MemLp (ccgpX k) 2 μ := by
  rcases k with i | j
  · exact IsGaussian.memLp_dual μ
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ V4 V4)) 2 (by simp)
  · exact IsGaussian.memLp_dual μ
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).comp
        (ContinuousLinearMap.snd ℝ V4 V4)) 2 (by simp)

private lemma ccgp_int1 (μ : Measure (V4 × V4)) [IsGaussian μ] (k : Fin 4 ⊕ Fin 4) :
    Integrable (ccgpX k) μ := (ccgp_memLp μ k).integrable (by norm_num)

private lemma ccgp_int2 (μ : Measure (V4 × V4)) [IsGaussian μ] (k l : Fin 4 ⊕ Fin 4) :
    Integrable (fun p => ccgpX k p * ccgpX l p) μ :=
  (ccgp_memLp μ k).integrable_mul (ccgp_memLp μ l)

private lemma ccgp_mean (μ : Measure (V4 × V4)) [IsGaussian μ] (L : StrongDual ℝ (V4 × V4)) :
    ∫ p, L p ∂μ = ∑ k, ccgpC L k * ∫ p, ccgpX k p ∂μ := by
  rw [integral_congr_ae (Filter.Eventually.of_forall (ccgp_decomp L))]
  rw [integral_finsetSum _ (fun k _ => (ccgp_int1 μ k).const_mul _)]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

private lemma ccgp_sq (μ : Measure (V4 × V4)) [IsGaussian μ] (L : StrongDual ℝ (V4 × V4)) :
    ∫ p, (L p) ^ 2 ∂μ =
      ∑ k, ∑ l, ccgpC L k * ccgpC L l * ∫ p, ccgpX k p * ccgpX l p ∂μ := by
  have e : ∀ p : V4 × V4, (L p) ^ 2 =
      ∑ k, ∑ l, ccgpC L k * ccgpC L l * (ccgpX k p * ccgpX l p) := by
    intro p
    rw [pow_two]
    conv_lhs => rw [ccgp_decomp L p]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ =>
    (ccgp_int2 μ k l).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (fun l _ => (ccgp_int2 μ k l).const_mul _)]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

private lemma ccgp_var (μ : Measure (V4 × V4)) [IsGaussian μ] (L : StrongDual ℝ (V4 × V4)) :
    variance (fun x => L x) μ =
      ∑ k, ∑ l, ccgpC L k * ccgpC L l * ∫ p, ccgpX k p * ccgpX l p ∂μ
        - (∑ k, ccgpC L k * ∫ p, ccgpX k p ∂μ) ^ 2 := by
  have hL : MemLp (fun x => L x) 2 μ := IsGaussian.memLp_dual μ L 2 (by simp)
  have := variance_eq_sub (μ := μ) hL
  rw [this]
  have e1 : μ[(fun x => L x) ^ 2] = ∫ p, (L p) ^ 2 ∂μ := rfl
  rw [e1, ccgp_sq, ← ccgp_mean]

theorem cc_gauss_ext_pair {μ ν : Measure (V4 × V4)} [IsGaussian μ] [IsGaussian ν]
    (hm1 : ∀ i, ∫ p, p.1 i ∂μ = ∫ p, p.1 i ∂ν) (hm2 : ∀ i, ∫ p, p.2 i ∂μ = ∫ p, p.2 i ∂ν)
    (h11 : ∀ i j, ∫ p, p.1 i * p.1 j ∂μ = ∫ p, p.1 i * p.1 j ∂ν)
    (h12 : ∀ i j, ∫ p, p.1 i * p.2 j ∂μ = ∫ p, p.1 i * p.2 j ∂ν)
    (h22 : ∀ i j, ∫ p, p.2 i * p.2 j ∂μ = ∫ p, p.2 i * p.2 j ∂ν) :
    μ = ν := by
  have hm : ∀ k, ∫ p, ccgpX k p ∂μ = ∫ p, ccgpX k p ∂ν := by
    rintro (i | j)
    · exact hm1 i
    · exact hm2 j
  have hc : ∀ k l, ∫ p, ccgpX k p * ccgpX l p ∂μ = ∫ p, ccgpX k p * ccgpX l p ∂ν := by
    rintro (i | i) (j | j)
    · exact h11 i j
    · exact h12 i j
    · simp only [ccgpX]
      have e : ∀ m : Measure (V4 × V4), ∫ p : V4 × V4, p.2 i * p.1 j ∂m = ∫ p : V4 × V4, p.1 j * p.2 i ∂m :=
        fun m => by congr 1; funext p; ring
      rw [e μ, e ν]
      exact h12 j i
    · exact h22 i j
  refine cc_gauss_ext (fun L => ?_) (fun L => ?_)
  · rw [ccgp_mean, ccgp_mean]
    simp_rw [hm]
  · rw [ccgp_var, ccgp_var]
    simp_rw [hm, hc]

end GwPaper.Cr
