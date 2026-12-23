-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqDefs

/-!
# Part Xq: splitting the standard Gaussian into two blocks of coordinates (package `XqSplit`)

Source: `CROSSCORR.md` Thm CC Step 1 ("conditioning on the big coordinates"): under
`gNull κ` the coordinates in `p` and outside `p` are independent standard Gaussian vectors.

* `xq_split_lintegral`: `∫⁻ f dgNull κ = ∫⁻ zb, ∫⁻ zs, f (xqJoin p zb zs) dgNull_{¬p} dgNull_p` (Tonelli).
* `xq_split_prob`: the same for the measure of a measurable set.
* `xq_split_integral`: a function of the `p`-coordinates only has the same integral under `gNull κ` and `gNull_p`.

Proof plan.
* `e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => ℝ) p`; `measurePreserving_piEquivPiSubtypeProd
  (fun _ => gaussianReal 0 1) p : MeasurePreserving e (gNull κ) ((gNull _).prod (gNull _))` (unfold `gNull`).
  `e.symm (zb, zs) = xqJoin p zb zs` by `rfl` (the `invFun` of `Equiv.piEquivPiSubtypeProd`).
* `xq_split_lintegral`: `rw [← (mp.symm _).lintegral_comp_emb e.symm.measurableEmbedding]` or
  `MeasurePreserving.lintegral_comp_emb`; then `lintegral_prod _ (hf.comp e.symm.measurable).aemeasurable`.
* `xq_split_prob`: `f = E.indicator 1`, `lintegral_indicator_one hE`, inner `lintegral_indicator_one`
  (measurability of `{zs | xqJoin p zb zs ∈ E}`: preimage under the measurable map `zs ↦ e.symm (zb, zs)`).
* `xq_split_integral`: `MeasurePreserving.integral_comp'` (or `integral_map_equiv`) with `e`, the integrand becomes
  `fun q => f q.1`; `MeasureTheory.integral_fun_fst` (or `integral_prod` + `integral_const`), `measure_univ`,
  `ENNReal.toReal_one`, `one_smul`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GwExponent.Algebra

variable {κ : Type*} [Fintype κ]

private instance xqSplit_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (gNull ι) := by
  unfold gNull; infer_instance

/-- The measurable equivalence splitting coordinates into the `p`-block and the `¬p`-block. -/
private noncomputable abbrev splitEquiv (p : κ → Prop) [DecidablePred p] :
    (κ → ℝ) ≃ᵐ (({i // p i} → ℝ) × ({i // ¬ p i} → ℝ)) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => ℝ) p

private lemma splitEquiv_mp (p : κ → Prop) [DecidablePred p] :
    MeasurePreserving (splitEquiv p) (gNull κ) ((gNull {i // p i}).prod (gNull {i // ¬ p i})) :=
  measurePreserving_piEquivPiSubtypeProd (fun _ : κ => gaussianReal 0 1) p

omit [Fintype κ] in
private lemma splitEquiv_symm (p : κ → Prop) [DecidablePred p] (q : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ)) :
    (splitEquiv p).symm q = xqJoin p q.1 q.2 := rfl

omit [Fintype κ] in
private lemma measurable_xqJoin (p : κ → Prop) [DecidablePred p] :
    Measurable (fun q : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ) => xqJoin p q.1 q.2) :=
  (splitEquiv p).symm.measurable

theorem xq_split_lintegral (p : κ → Prop) [DecidablePred p] (f : (κ → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂(gNull κ) =
      ∫⁻ zb, ∫⁻ zs, f (xqJoin p zb zs) ∂(gNull {i // ¬ p i}) ∂(gNull {i // p i}) := by
  have h1 := (splitEquiv_mp p).lintegral_comp_emb (splitEquiv p).measurableEmbedding
    (fun q => f ((splitEquiv p).symm q))
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  rw [h1]
  have hm : Measurable (fun q : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ) => f (xqJoin p q.1 q.2)) :=
    hf.comp (measurable_xqJoin p)
  exact lintegral_prod _ hm.aemeasurable

theorem xq_split_prob (p : κ → Prop) [DecidablePred p] (E : Set (κ → ℝ)) (hE : MeasurableSet E) :
    gNull κ E = ∫⁻ zb, gNull {i // ¬ p i} {zs | xqJoin p zb zs ∈ E} ∂(gNull {i // p i}) := by
  have h := xq_split_lintegral p (E.indicator 1) (measurable_one.indicator hE)
  rw [lintegral_indicator_one hE] at h
  rw [h]
  refine lintegral_congr (fun zb => ?_)
  have hm : MeasurableSet {zs | xqJoin p zb zs ∈ E} :=
    (measurable_xqJoin p |>.comp (measurable_const.prodMk measurable_id)) hE
  rw [← lintegral_indicator_one hm]
  rfl

theorem xq_split_integral (p : κ → Prop) [DecidablePred p] (f : ({i // p i} → ℝ) → ℝ) (hf : Measurable f) :
    ∫ z, f (fun i => z i.1) ∂(gNull κ) = ∫ zb, f zb ∂(gNull {i // p i}) := by
  have h1 := (splitEquiv_mp p).integral_comp' (fun q => f q.1)
  have h2 : ∫ z, f (fun i => z i.1) ∂(gNull κ) = ∫ z, (fun q : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ) => f q.1) (splitEquiv p z) ∂(gNull κ) := rfl
  rw [h2, h1, integral_fun_fst]
  simp

end GwExponent.Algebra
