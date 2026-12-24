-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbDefs

/-!
# SbMixLaw: under the isotropic mixture, `|Y|²` is noncentral χ²₄(λ)

For measurable `A ⊆ ℝ`: `∫⁻_{|y|² ∈ A} Lmix(isoPrior 4 λ)(y) dN(0,I₄) = ncx2 λ (A)`.

Source: GwQ7/Martingale.lean (`gaussVec_hasDensity`: `N(m,I)` has density `oracleLik m`
w.r.t. `gaussC`), GwQ9/NP.lean (`gaussVec_eq_map`, `gaussVec_tail` (the same pattern for `A = Ioi t`),
`isoPrior_ae_nsq`), GwQ4/Gauss.lean (`law_sumsq_eq_ncx2`).

## Proof plan
1. `unfold GwQ9.Lmix`; `rw [← lintegral_indicator (measurable nsq preimage)]`-free form: write the set lintegral as
   `∫⁻ y, ∫⁻ m, (nsq⁻¹A).indicator 1 y * ofReal (oracleLik m y) ∂π ∂γ`
   and swap (`lintegral_lintegral_swap`, measurability of the uncurried function from
   `GwQ9.continuous_oracleLik2.measurable` and `measurable_indicator`), or use `setLIntegral` +
   `lintegral_lintegral_swap` on `γ.restrict S` (s-finite).
2. Inner integral for fixed `m`: `∫⁻ y in S, ofReal (oracleLik m y) ∂gaussC 4 = gaussVec m S`
   (`(GwQ7.gaussVec_hasDensity m).eq_withDensity`-type rewriting: `gaussVec m = (gaussC 4).withDensity
   (ofReal ∘ oracleLik m)`; `withDensity_apply _ hS`).
3. `gaussVec m S = ncx2 (nsq m).toNNReal A`: `GwQ9.gaussVec_eq_map`, `Measure.map_apply`, preimage
   rewriting as in `GwQ9.gaussVec_tail`, `GwQ1.law_sumsq_eq_ncx2 m _ (Real.coe_toNNReal _ (GwQ9.nsq_nonneg m))`.
4. `∀ᵐ m ∂isoPrior 4 λ, nsq m = λ` (`GwQ9.isoPrior_ae_nsq lam hlam`): `lintegral_congr_ae`, the integrand is the
   constant `ncx2 λ.toNNReal A`; `lintegral_const`, `measure_univ`, `mul_one`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem sbMix_law {lam : ℝ} (hlam : 0 ≤ lam) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ y in (fun x : Fin 4 → ℝ => ∑ i, x i ^ 2) ⁻¹' A, GwQ9.Lmix (GwQ7.isoPrior 4 lam) y ∂GwQ7.gaussC 4 =
      GwQ1.ncx2 lam.toNNReal A := by
  set S : Set (Fin 4 → ℝ) := (fun x : Fin 4 → ℝ => ∑ i, x i ^ 2) ⁻¹' A with hS
  have hSm : MeasurableSet S := GwQ9.measurable_nsq hA
  have h1 : ∫⁻ y in S, GwQ9.Lmix (GwQ7.isoPrior 4 lam) y ∂GwQ7.gaussC 4 =
      ∫⁻ y, GwQ9.Lmix (GwQ7.isoPrior 4 lam) y * S.indicator 1 y ∂GwQ7.gaussC 4 := by
    rw [← lintegral_indicator hSm]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ S <;> simp [Set.indicator_of_mem, hy]
  rw [h1, ← GwQ9.lintegral_mix _ _ (measurable_one.indicator hSm)]
  have h2 : ∀ᵐ m ∂GwQ7.isoPrior 4 lam,
      ∫⁻ y, ENNReal.ofReal (GwQ7.oracleLik m y) * S.indicator 1 y ∂GwQ7.gaussC 4 =
        GwQ1.ncx2 lam.toNNReal A := by
    filter_upwards [GwQ9.isoPrior_ae_nsq lam hlam] with m hm
    rw [← (GwQ7.gaussVec_hasDensity m).lintegral_eq, lintegral_indicator_one hSm]
    have hmeas : Measurable fun x : Fin 4 → ℝ => ∑ k, (x k + m k) ^ 2 := by fun_prop
    have hlaw := GwQ1.law_sumsq_eq_ncx2 m lam.toNNReal
      (by rw [Real.coe_toNNReal _ hlam]; exact hm)
    rw [GwQ9.gaussVec_eq_map, Measure.map_apply (by fun_prop) hSm]
    have hset : (fun x i => x i + m i) ⁻¹' S =
        (fun x : Fin 4 → ℝ => ∑ k, (x k + m k) ^ 2) ⁻¹' A := by
      ext x; simp [hS]
    rw [hset, ← Measure.map_apply hmeas hA]
    exact congrFun (congrArg DFunLike.coe hlaw) A
  rw [lintegral_congr_ae h2, lintegral_const, measure_univ, mul_one]

end GwPaper.Sg
