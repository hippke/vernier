-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChStdRot
import GwPaper.ChEquiv
import GwPaper.CkDefs

/-!
# CkRotFubini: conditional rotation of the noise slots `1..4` by `chU2(x + A)`

`∫⁻ F d chStd(ckNoise) = ∫⁻_x ∫⁻_η F(ckGlue x (chBlockAct (chU2 (x + A)) η)) dη dx`: split off the value slot
(glue is measure preserving, port of `ch_glue_mp` to 4 remaining slots), then for fixed `x` the block rotation by the
orthogonal `chU2 (x + A)` preserves `chStd (Fin 4 × Fin 4)` (`ch_std_blockAct`, `ch_U2_orth`). Pattern: `ch_rotate`.

## Plan
* `ck_glue_mp`: `MeasurePreserving (fun p => ckGlue p.1 p.2) (chStd (Fin 4) ⊗ chStd (Fin 4 × Fin 4)) (chStd ckNoise)`:
  as `ch_glue_mp` (product of `Measure.pi` over a disjoint union of index sets: `MeasurableEquiv.piEquivPiSubtypeProd` /
  `measurePreserving_piEquivPiSubtypeProd`, reindexing `Fin 4 × Fin 5 ≃ Fin 4 ⊕ Fin 4 × Fin 4`).
* `ck_rot_fubini`: `lintegral_map_equiv`/`MeasurePreserving.lintegral_comp`, `lintegral_prod` (measurability of
  `(x, η) ↦ F (ckGlue x (chBlockAct (chU2 (x + A)) η))`: `chU2` is measurable (piecewise rational/sqrt, `Measurable.ite`)),
  then for each `x` `(ch_std_blockAct _ (ch_U2_orth _)).lintegral_comp`.
Expected 100-200 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma ckrf_prob (ι : Type) [Fintype ι] : IsProbabilityMeasure (chStd ι) := by
  unfold chStd; infer_instance

theorem ck_glue_mp :
    MeasurePreserving (fun p : V4 × (Fin 4 × Fin 4 → ℝ) => ckGlue p.1 p.2)
      ((chStd (Fin 4)).prod (chStd (Fin 4 × Fin 4))) (chStd ckNoise) := by
  have := ckrf_prob (Fin 4)
  have := ckrf_prob (Fin 4 × Fin 4)
  have hmeas : Measurable (fun p : V4 × (Fin 4 × Fin 4 → ℝ) => ckGlue p.1 p.2) := by
    refine measurable_pi_iff.mpr fun m => ?_
    obtain ⟨c, j⟩ := m
    refine Fin.cases ?_ (fun j' => ?_) j
    · have : (fun p : V4 × (Fin 4 × Fin 4 → ℝ) => ckGlue p.1 p.2 (c, 0)) = fun p => p.1 c := by
        funext p; simp [ckGlue]
      rw [this]; exact (measurable_pi_apply c).comp measurable_fst
    · have : (fun p : V4 × (Fin 4 × Fin 4 → ℝ) => ckGlue p.1 p.2 (c, j'.succ)) = fun p => p.2 (c, j') := by
        funext p; simp [ckGlue]
      rw [this]; exact (measurable_pi_apply (c, j')).comp measurable_snd
  refine ⟨hmeas, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : V4 × (Fin 4 × Fin 4 → ℝ) => ckGlue p.1 p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun c : Fin 4 => s (c, 0)) ×ˢ (Set.univ.pi fun p : Fin 4 × Fin 4 => s (p.1, p.2.succ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun c => ?_, fun p => ?_⟩
      · simpa [ckGlue] using h (c, 0)
      · simpa [ckGlue] using h (p.1, p.2.succ)
    · rintro ⟨h1, h2⟩ ⟨c, j⟩
      refine Fin.cases ?_ (fun j' => ?_) j
      · simpa [ckGlue] using h1 c
      · simpa [ckGlue] using h2 (c, j')
  rw [hpre, Measure.prod_prod, chStd, chStd, Measure.pi_pi, Measure.pi_pi, Fintype.prod_prod_type,
    Fintype.prod_prod_type]
  simp only [Fin.prod_univ_succ, Finset.prod_mul_distrib]

private lemma ckrf_chU2_meas : Measurable chU2 := by
  unfold chU2
  refine Measurable.ite (measurableSet_eq_fun ?_ measurable_const) measurable_const ?_
  · unfold twoF
    exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2
  · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    have h2 : Measurable fun x : Fin 4 → ℝ => (Real.sqrt (twoF x))⁻¹ := by
      refine Measurable.inv (Measurable.sqrt ?_)
      unfold twoF
      exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2
    fin_cases i <;> fin_cases j <;> simp <;> exact h2.mul (measurable_pi_apply _)

theorem ck_rot_fubini (A : V4) (F : (ckNoise → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ξ, F ξ ∂(chStd ckNoise) =
      ∫⁻ x, ∫⁻ η, F (ckGlue x (chBlockAct (chU2 (x + A)) η)) ∂(chStd (Fin 4 × Fin 4)) ∂(chStd (Fin 4)) := by
  have := ckrf_prob (Fin 4)
  have := ckrf_prob (Fin 4 × Fin 4)
  have h1 : ∫⁻ ξ, F ξ ∂(chStd ckNoise) =
      ∫⁻ p, F (ckGlue p.1 p.2) ∂((chStd (Fin 4)).prod (chStd (Fin 4 × Fin 4))) :=
    (ck_glue_mp.lintegral_comp hF).symm
  have hglue : Measurable (fun p : V4 × (Fin 4 × Fin 4 → ℝ) => ckGlue p.1 p.2) := ck_glue_mp.measurable
  have hrot : Measurable (fun p : V4 × (Fin 4 × Fin 4 → ℝ) =>
      (p.1, chBlockAct (chU2 (p.1 + A)) p.2)) := by
    refine measurable_fst.prodMk ?_
    refine measurable_pi_iff.mpr fun m => ?_
    unfold chBlockAct
    refine Finset.measurable_sum _ fun c' _ => ?_
    have hU : Measurable fun p : V4 × (Fin 4 × Fin 4 → ℝ) => chU2 (p.1 + A) :=
      ckrf_chU2_meas.comp (measurable_fst.add_const A)
    have hU' : Measurable fun p : V4 × (Fin 4 × Fin 4 → ℝ) => chU2 (p.1 + A) m.1 c' :=
      (measurable_pi_apply c').comp ((measurable_pi_apply m.1).comp hU)
    exact hU'.mul ((measurable_pi_apply (c', m.2)).comp measurable_snd)
  have hm : AEMeasurable (fun p : V4 × (Fin 4 × Fin 4 → ℝ) => F (ckGlue p.1 p.2))
      ((chStd (Fin 4)).prod (chStd (Fin 4 × Fin 4))) := (hF.comp hglue).aemeasurable
  rw [h1, lintegral_prod _ hm]
  refine lintegral_congr fun x => ?_
  have hG : Measurable fun η : Fin 4 × Fin 4 → ℝ => F (ckGlue x η) :=
    hF.comp (hglue.comp (measurable_const.prodMk measurable_id))
  have hmp := ch_std_blockAct (n := 4) (chU2 (x + A)) (ch_U2_orth _)
  exact (hmp.lintegral_comp hG).symm

end GwPaper.Cr
