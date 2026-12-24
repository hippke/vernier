-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IaMixPlanted

/-!
# Ia (group Ik), package `IaMixBind`: the population alternative as a `Measure.bind` over orientations

(finite sums, `lintegral_const_mul`, `lintegral_finsetSum`, Giry-monad API).

Paper Sect. 4.1: `P₁(D) = ∫_0^1 P₁^{λ(D,c)} dc` as measures, where `P₁^λ = altLam n λ` is the single-orientation
alternative. In Mathlib this is `GwQ2.altLaw n chi4 (Qpop D) = (volume.restrict (Icc 0 1)).bind (c ↦ altLam n λ(D,c))`.

## Statements
* `ia_measurable_altLam_apply`: `c ↦ altLam n λ(D,c) A` is measurable for measurable `A`.
* `ia_measurable_altLam`: `c ↦ altLam n λ(D,c)` is measurable (as a `Measure`-valued map).
* `ia_altLaw_pop_bind`: the `bind` identity.

## Proof plan
(All three proofs compiled in a test file; `Measure.finsetSum_apply` is deprecated (warning only), the
replacement is `FunLike.coe_sum, Finset.sum_apply` as in `GwQ4/Q2Alt.lean`.)
* `ia_measurable_altLam_apply`: `unfold altLam GwQ2.altLaw`; `simp only [smul_apply, Measure.finsetSum_apply,
  smul_eq_mul]`;
  `exact (Finset.measurable_sum _ fun u _ => ia_measurable_planted_apply n u D hA).const_mul _`.
* `ia_measurable_altLam`: `Measure.measurable_of_measurable_coe _ fun A hA => ia_measurable_altLam_apply n D hA`.
* `ia_altLaw_pop_bind`: `ext A hA`; `rw [Measure.bind_apply hA (ia_measurable_altLam n D).aemeasurable]`;
  `unfold altLam GwQ2.altLaw`; `simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]`;
  `rw [lintegral_const_mul _ (Finset.measurable_sum _ fun u _ => ia_measurable_planted_apply n u D hA),
    lintegral_finsetSum _ fun u _ => ia_measurable_planted_apply n u D hA]`;
  `congr 1; refine Finset.sum_congr rfl fun u _ => (ia_planted_mix_apply n u D hA).symm`.
  (No `0 < n` needed: for `n = 0` both sides are `⊤ * 0 = 0`; the proof above does not case on `n`.)
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ia_measurable_altLam_apply (n : ℕ) (D : ℝ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    Measurable fun c : ℝ => altLam n (lamNN D c) A := by
  unfold altLam GwQ2.altLaw
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  exact (Finset.measurable_sum _ fun u _ => ia_measurable_planted_apply n u D hA).const_mul _

theorem ia_measurable_altLam (n : ℕ) (D : ℝ) : Measurable fun c : ℝ => altLam n (lamNN D c) := by
  exact Measure.measurable_of_measurable_coe _ fun A hA => ia_measurable_altLam_apply n D hA

theorem ia_altLaw_pop_bind (n : ℕ) (D : ℝ) :
    GwQ2.altLaw n GwQ2.chi4 (GwQ6.Qpop D) =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).bind (fun c => altLam n (lamNN D c)) := by
  ext A hA
  rw [Measure.bind_apply hA (ia_measurable_altLam n D).aemeasurable]
  unfold altLam GwQ2.altLaw
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun u _ => ia_measurable_planted_apply n u D hA),
    lintegral_finsetSum _ fun u _ => ia_measurable_planted_apply n u D hA]
  congr 1
  refine Finset.sum_congr rfl fun u _ => (ia_planted_mix_apply n u D hA).symm

end GwPaper.Ik
