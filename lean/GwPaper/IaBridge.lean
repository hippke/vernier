-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs
import GWCeiling.TruncatedSecondMoment

/-!
# Ia (group Ik), package `IaBridge`: GwQ2's single-orientation model is a `GWCeiling` independent-cell mixture

(unfolding, one `withDensity` identity, `lintegral` = 1 pattern of `GwQ1.lamPop_lintegral`).

Paper Sect. 4.1 (Eq. (capped)): the capped bound is stated for the independent-cell model with
likelihood ratio `Λ = ncx2LR λ` of one cell against `chi4`. This file connects the objects of `IkDefs`
(`altLam n λ = GwQ2.altLaw n chi4 (ncx2 λ)`, `GwQ2.nullLaw n chi4`) to `GWCeiling.indepCellMixture`/`indepCellNull`,
and collects the probability-measure facts used by the other Ia packages.

## Statements
* `ia_lamNN_eq`: `lamNN D c = (lamOf D c).toNNReal`.
* `ia_lamNN_mono`: `0 ≤ c ≤ c' → lamNN D c ≤ lamNN D c'`.
* `ia_ncx2_eq_withDensity`: `ncx2 λ = chi4.withDensity (ofReal ∘ ncx2LR λ)`.
* `ia_lintegral_ncx2LR`, `ia_integrable_ncx2LR`, `ia_integral_ncx2LR`: `Λ` is a probability density for `chi4`.
* `ia_nullLaw_eq`: `GwQ2.nullLaw n chi4 = GWCeiling.indepCellNull n chi4`.
* `ia_altLam_eq`: `altLam n λ = GWCeiling.indepCellMixture n chi4 (ncx2LR λ)`.
* `ia_update_isProb`, `ia_plantedLaw_isProb`, `ia_altLam_isProb`: probability measures.

## Proof plan
* `ia_lamNN_eq`: `Subtype.ext` (or `NNReal.eq`); goal `lamOf D c = ((lamOf D c).toNNReal : ℝ)`, i.e.
  `(Real.coe_toNNReal _ (GwQ1.lamOf_nonneg D c)).symm`. `lamNN` unfolds by `rfl`/`simp [lamNN]`.
* `ia_lamNN_mono`: `NNReal.coe_le_coe.1`, goal `lamOf D c ≤ lamOf D c'` = `GwQ1.lamOf_monotoneOn D hc (hc.trans hcc) hcc`
  (`Set.mem_Ici`).
* `ia_ncx2_eq_withDensity`: `rw [GwQ1.ncx2_eq_withDensity_chi2, GwQ1.chi4_eq_chi2]`.
* `ia_lintegral_ncx2LR`: `have h := congrArg (· Set.univ) (ia_ncx2_eq_withDensity lam)`; `withDensity_apply _ MeasurableSet.univ`,
  `Measure.restrict_univ`, `measure_univ` (instance `IsProbabilityMeasure (GwQ1.ncx2 lam)` exists in `GwQ1.Noncentral`).
* `ia_integrable_ncx2LR`: as `GwQ1.lamPop_integrable`: `(lintegral_ofReal_ne_top_iff_integrable
  (GwQ1.measurable_ncx2LR lam).aestronglyMeasurable (Filter.Eventually.of_forall (GwQ1.ncx2LR_nonneg lam))).1`, then
  `ia_lintegral_ncx2LR` and `ENNReal.one_ne_top`.
* `ia_integral_ncx2LR`: as `GwQ1.lamPop_integral`: `integral_eq_lintegral_of_nonneg_ae`, `ia_lintegral_ncx2LR`, `simp`.
* `ia_nullLaw_eq`: `rfl` (both are `Measure.pi fun _ => chi4`); else `unfold GwQ2.nullLaw GWCeiling.indepCellNull; rfl`.
* `ia_altLam_eq` (tested; do NOT `unfold` everything at once or use `congr 1` on the smul,
  both time out at `whnf`):
  ```
  have h : ∀ u : Fin n, GwQ2.plantedLaw n GwQ2.chi4 (GwQ1.ncx2 lam) u =
      GWCeiling.indepCellPlanted n GwQ2.chi4 (GwQ1.ncx2LR lam) u := by
    intro u
    rw [GwQ2.plantedLaw, GWCeiling.indepCellPlanted, ia_ncx2_eq_withDensity]
    congr 1
    funext i
    rw [Function.update_apply]
  simp only [altLam, GwQ2.altLaw, GWCeiling.indepCellMixture, h]
  ```
* `ia_update_isProb`: `rcases eq_or_ne i u with rfl | h`; `Function.update_self` / `Function.update_of_ne h`; `infer_instance`
  (copy of `GwQ6.update_isProb`).
* `ia_plantedLaw_isProb`: `haveI := ia_update_isProb n u lam`; `unfold GwQ2.plantedLaw; infer_instance`.
* `ia_altLam_isProb`: copy of `GwQ6.altLaw_isProb`: `constructor`; `rw [GwQ2.altLaw, Measure.smul_apply,
  Measure.finsetSum_apply]`; each summand is `1` (`ia_plantedLaw_isProb`, `measure_univ`);
  `simp only [measure_univ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]`;
  `ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ia_lamNN_eq (D c : ℝ) : lamNN D c = (GwQ1.lamOf D c).toNNReal := by
  apply NNReal.eq
  show GwQ1.lamOf D c = ((GwQ1.lamOf D c).toNNReal : ℝ)
  exact (Real.coe_toNNReal _ (GwQ1.lamOf_nonneg D c)).symm

theorem ia_lamNN_mono (D : ℝ) {c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') : lamNN D c ≤ lamNN D c' := by
  apply NNReal.coe_le_coe.1
  exact GwQ1.lamOf_monotoneOn D hc (hc.trans hcc) hcc

theorem ia_ncx2_eq_withDensity (lam : ℝ≥0) :
    GwQ1.ncx2 lam = GwQ2.chi4.withDensity (fun y => ENNReal.ofReal (GwQ1.ncx2LR lam y)) := by
  rw [GwQ1.ncx2_eq_withDensity_chi2, GwQ1.chi4_eq_chi2]

theorem ia_lintegral_ncx2LR (lam : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal (GwQ1.ncx2LR lam y) ∂GwQ2.chi4 = 1 := by
  have h := ia_ncx2_eq_withDensity lam
  have h2 : (GwQ2.chi4.withDensity fun y => ENNReal.ofReal (GwQ1.ncx2LR lam y)) Set.univ = 1 := by
    rw [← h, measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
  exact h2

theorem ia_integrable_ncx2LR (lam : ℝ≥0) : Integrable (GwQ1.ncx2LR lam) GwQ2.chi4 := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (GwQ1.measurable_ncx2LR lam).aestronglyMeasurable (Filter.Eventually.of_forall (GwQ1.ncx2LR_nonneg lam))).1 ?_
  rw [ia_lintegral_ncx2LR]; exact ENNReal.one_ne_top

theorem ia_integral_ncx2LR (lam : ℝ≥0) : ∫ y, GwQ1.ncx2LR lam y ∂GwQ2.chi4 = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (GwQ1.ncx2LR_nonneg lam))
    (GwQ1.measurable_ncx2LR lam).aestronglyMeasurable, ia_lintegral_ncx2LR]
  simp

theorem ia_nullLaw_eq (n : ℕ) : GwQ2.nullLaw n GwQ2.chi4 = GWCeiling.indepCellNull n GwQ2.chi4 := by
  rfl

theorem ia_altLam_eq (n : ℕ) (lam : ℝ≥0) :
    altLam n lam = GWCeiling.indepCellMixture n GwQ2.chi4 (GwQ1.ncx2LR lam) := by
  have h : ∀ u : Fin n, GwQ2.plantedLaw n GwQ2.chi4 (GwQ1.ncx2 lam) u =
      GWCeiling.indepCellPlanted n GwQ2.chi4 (GwQ1.ncx2LR lam) u := by
    intro u
    rw [GwQ2.plantedLaw, GWCeiling.indepCellPlanted, ia_ncx2_eq_withDensity]
    congr 1
    funext i
    rw [Function.update_apply]
  simp only [altLam, GwQ2.altLaw, GWCeiling.indepCellMixture, h]

theorem ia_update_isProb (n : ℕ) (u : Fin n) (lam : ℝ≥0) (i : Fin n) :
    IsProbabilityMeasure (Function.update (fun _ : Fin n => GwQ2.chi4) u (GwQ1.ncx2 lam) i) := by
  rcases eq_or_ne i u with rfl | h
  · rw [Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; infer_instance

theorem ia_plantedLaw_isProb (n : ℕ) (u : Fin n) (lam : ℝ≥0) :
    IsProbabilityMeasure (GwQ2.plantedLaw n GwQ2.chi4 (GwQ1.ncx2 lam) u) := by
  haveI := ia_update_isProb n u lam
  unfold GwQ2.plantedLaw; infer_instance

theorem ia_altLam_isProb {n : ℕ} (hn : 0 < n) (lam : ℝ≥0) : IsProbabilityMeasure (altLam n lam) := by
  haveI : ∀ u : Fin n, IsProbabilityMeasure (GwQ2.plantedLaw n GwQ2.chi4 (GwQ1.ncx2 lam) u) :=
    fun u => ia_plantedLaw_isProb n u lam
  constructor
  unfold altLam GwQ2.altLaw
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

end GwPaper.Ik
