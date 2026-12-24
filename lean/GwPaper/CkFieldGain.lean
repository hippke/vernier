-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkVLaw
import GwPaper.CkModelStep
import GwPaper.CkStepRule

/-!
# CkFieldGain: from the field to the model, summed over the countably many steps

For an M_IQ field (reference point 0) and amplitude `A`, with `σ(ω) = ckStepRule (X 0 ω + A) (ckG (X 0 ω + A) (ckJ X ω))`:
the gain integral of the model is `≤ P(|X(0) + A|² < x ∧ x ≤ 2F of the data at the step)`.

## Plan
1. `R = range (ckStepRule ∘ uncurry)` is countable (`ck_stepRule_countable`); the event is the disjoint union over `s ∈ R`
   of `E_s = {σ = s ∧ |d₀|² < x ∧ x ≤ twoF (ckXt X s ω + Rcov(ckGm s) A)}` (`measure_biUnion`/`tsum` over the countable
   set: `MeasureTheory.measure_biUnion` with `Set.Countable`, pairwise disjoint because `σ` is a function).
2. `E_s = (ckV X s)⁻¹' B_s` with `B_s = {ξ | (ckBlk ξ 0 + A, ckG (ckBlk ξ 0 + A) (ckJblk ξ)) ∈ S_s ∧ x ≤ twoF (ckBlk ξ 4 + …)}`,
   `S_s = {p | ckStepRule p.1 p.2 = s ∧ twoF p.1 < x}` (slots of `ckV`: `ckBlk (ckV X s ω) 0 = X 0 ω`,
   `ckJblk (ckV X s ω) = ckJ X ω`, `ckBlk (ckV X s ω) 4 = ckXt X s ω`, by `funext; simp [ckV, ckBlk, ckJblk]`).
   `P (E_s) = P.map (ckV X s) B_s = (chStd ckNoise).map (ckModel s) B_s` (`ck_V_law`, `Measure.map_apply`,
   `ck_V_measurable`; `B_s` measurable by `ck_stepRule_measurable`); the preimage under `ckModel s` is the event of
   `ck_model_step` (slots 0..3 of `ckModel s ξ` are those of `ξ`), with `c₀ = √x` (`Real.sq_sqrt`).
3. `ck_model_step s A (S_s) …`; sum over `s ∈ R`: `∑' s, ∫⁻∫⁻ 1_{S_s} G_s = ∫⁻∫⁻ ∑' s 1_{S_s} G_s` (`lintegral_tsum`),
   and `∑' s ∈ R, 1_{S_s}(p) G_s(p) = 1{region ∧ …}(p) · G_{σ(p)}(p)` (exactly one `s`, namely `ckStepRule p`; off the
   region the step is 0 and `ckMean`/indicator of the region kill the term: use `S_s ⊇ region ∩ {ckStepRule = s}` and monotonicity).
Expected 200-300 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

private lemma ckfg_unitDir_meas : Measurable (unitDir : V4 → V4) := by
  unfold unitDir twoF
  fun_prop

/-- The selection region. -/
private def ckfgReg : Set (V4 × (Fin 3 → ℝ)) :=
  {p | 843 / 100 ≤ Real.sqrt (twoF p.1) ∧ twoF p.1 < xThr ∧ ckNorm3 p.2 < 6}

/-- Region and step `s` selected. -/
private def ckfgS (s : Fin 3 → ℝ) : Set (V4 × (Fin 3 → ℝ)) :=
  ckfgReg ∩ {p | ckStepRule p.1 p.2 = s}

private lemma ckfg_twoF_cont : Continuous (twoF : V4 → ℝ) := by
  unfold twoF; fun_prop

private lemma ckfg_norm_cont : Continuous ckNorm3 := by
  unfold ckNorm3; fun_prop

private lemma ckfgReg_meas : MeasurableSet ckfgReg := by
  have h1 : Measurable (fun p : V4 × (Fin 3 → ℝ) => twoF p.1) :=
    ckfg_twoF_cont.measurable.comp measurable_fst
  have h2 : Measurable (fun p : V4 × (Fin 3 → ℝ) => ckNorm3 p.2) :=
    ckfg_norm_cont.measurable.comp measurable_snd
  refine (measurableSet_le measurable_const h1.sqrt).inter
    ((measurableSet_lt h1 measurable_const).inter (measurableSet_lt h2 measurable_const))

private lemma ckfgS_meas (s : Fin 3 → ℝ) : MeasurableSet (ckfgS s) :=
  ckfgReg_meas.inter (ck_stepRule_measurable (measurableSet_singleton s))

private lemma ckfg_mean_cont (s : Fin 3 → ℝ) (A : V4) :
    Continuous (fun q : V4 × (Fin 3 → ℝ) => ckMean s (q.1 + A) q.2) := by
  unfold ckMean twoF; fun_prop

private lemma ckfg_G_meas (s : Fin 3 → ℝ) (A : V4) (c : ℝ) :
    Measurable (fun q : V4 × (Fin 3 → ℝ) =>
      gaussianReal (ckMean s (q.1 + A) q.2) (ckSig2 s).toNNReal (Ici c)) := by
  have h : Measurable (fun q : V4 × (Fin 3 → ℝ) =>
      gaussianReal.uncurry (ckMean s (q.1 + A) q.2, (ckSig2 s).toNNReal)) :=
    measurable_gaussianReal.comp ((ckfg_mean_cont s A).measurable.prodMk measurable_const)
  exact (Measure.measurable_coe measurableSet_Ici).comp h

/-- The summand of step `s`. -/
private def ckfgF (A : V4) (s : Fin 3 → ℝ) (q : V4 × (Fin 3 → ℝ)) : ℝ≥0∞ :=
  (ckfgS s).indicator (fun _ => (1 : ℝ≥0∞)) (q.1 + A, q.2) *
    gaussianReal (ckMean s (q.1 + A) q.2) (ckSig2 s).toNNReal (Ici (Real.sqrt xThr))

private lemma ckfgF_meas (A : V4) (s : Fin 3 → ℝ) : Measurable (ckfgF A s) := by
  unfold ckfgF
  refine Measurable.mul ?_ (ckfg_G_meas s A _)
  exact (measurable_const.indicator (ckfgS_meas s)).comp
    ((measurable_fst.add measurable_const).prodMk measurable_snd)

/-- The countable set of steps. -/
private def ckfgR : Set (Fin 3 → ℝ) := Set.range (fun p : V4 × (Fin 3 → ℝ) => ckStepRule p.1 p.2)

private lemma ckfg_pt (A : V4) (x : V4) (g : Fin 3 → ℝ) :
    ckfgReg.indicator (fun _ => (1 : ℝ≥0∞)) (x + A, g) *
        gaussianReal (ckMean (ckStepRule (x + A) g) (x + A) g) (ckSig2 (ckStepRule (x + A) g)).toNNReal
          (Ici (Real.sqrt xThr)) ≤
      ∑' s : ckfgR, ckfgF A s (x, g) := by
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (f := fun s : ckfgR => ckfgF A s (x, g)) (⟨ckStepRule (x + A) g, ⟨(x + A, g), rfl⟩⟩ : ckfgR))
  unfold ckfgF
  congr 1
  by_cases h : (x + A, g) ∈ ckfgReg
  · have h' : (x + A, g) ∈ ckfgS (ckStepRule (x + A) g) := ⟨h, rfl⟩
    simp [indicator_of_mem h, indicator_of_mem h']
  · have h' : (x + A, g) ∉ ckfgS (ckStepRule (x + A) g) := fun hh => h hh.1
    simp [indicator_of_notMem h, indicator_of_notMem h']

/-- The pair (value + A, projected gradient) of a local vector. -/
private def ckfgPair (A : V4) (η : ckNoise → ℝ) : V4 × (Fin 3 → ℝ) :=
  (ckBlk η 0 + A, ckG (ckBlk η 0 + A) (ckJblk η))

private lemma ckfg_blk_cont (k : Fin 5) : Continuous (fun η : ckNoise → ℝ => ckBlk η k) := by
  unfold ckBlk; fun_prop

private lemma ckfg_jblk_cont : Continuous (fun η : ckNoise → ℝ => ckJblk η) := by
  unfold ckJblk ckBlk; fun_prop

private lemma ckfgPair_meas (A : V4) : Measurable (ckfgPair A) := by
  have h0 : Measurable (fun η : ckNoise → ℝ => ckBlk η 0 + A) :=
    ((ckfg_blk_cont 0).add continuous_const).measurable
  refine h0.prodMk ?_
  unfold ckG
  refine measurable_pi_iff.2 fun a => ?_
  refine Finset.measurable_sum _ fun c _ => ?_
  refine Measurable.mul ?_ ?_
  · exact (measurable_pi_apply c).comp (ckfg_unitDir_meas.comp h0)
  · exact (continuous_apply c).measurable.comp
      ((continuous_apply a).measurable.comp (ckfg_jblk_cont).measurable)

/-- The model/data event of step `s`. -/
private def ckfgB (A : V4) (s : Fin 3 → ℝ) : Set (ckNoise → ℝ) :=
  {η | ckfgPair A η ∈ ckfgS s ∧ xThr ≤ twoF (ckBlk η 4 + (Rcov (ckGm s)).mulVec A)}

private lemma ckfgB_meas (A : V4) (s : Fin 3 → ℝ) : MeasurableSet (ckfgB A s) := by
  change MeasurableSet (ckfgPair A ⁻¹' ckfgS s ∩
    {η | xThr ≤ twoF (ckBlk η 4 + (Rcov (ckGm s)).mulVec A)})
  refine (ckfgPair_meas A (ckfgS_meas s)).inter ?_
  exact measurableSet_le measurable_const
    (ckfg_twoF_cont.comp ((ckfg_blk_cont 4).add continuous_const)).measurable

private lemma ckfg_model_meas (s : Fin 3 → ℝ) : Measurable (ckModel s) := by
  have : ckModel s = fun ξ => (ckModelMat s).mulVec ξ := funext fun ξ => ck_model_eq_mulVec s ξ
  rw [this]
  exact (by fun_prop : Continuous (ckModelMat s).mulVec).measurable

private lemma ckfg_model_blk0 (s : Fin 3 → ℝ) (ξ : ckNoise → ℝ) : ckBlk (ckModel s ξ) 0 = ckBlk ξ 0 := by
  funext c; simp [ckBlk, ckModel]

private lemma ckfg_model_jblk (s : Fin 3 → ℝ) (ξ : ckNoise → ℝ) : ckJblk (ckModel s ξ) = ckJblk ξ := by
  funext a c
  fin_cases a <;> simp [ckJblk, ckBlk, ckModel]

private lemma ckfg_step (s : Fin 3 → ℝ) (A : V4) :
    ∫⁻ x, ∫⁻ g, ckfgF A s (x, g) ∂(chStd (Fin 3)) ∂(chStd (Fin 4)) ≤
      (chStd ckNoise).map (ckModel s) (ckfgB A s) := by
  have hc : (0 : ℝ) ≤ Real.sqrt xThr := Real.sqrt_nonneg _
  have h := ck_model_step s A (ckfgS_meas s) hc
  rw [Measure.map_apply (ckfg_model_meas s) (ckfgB_meas A s)]
  unfold ckfgF
  refine h.trans (le_of_eq (congrArg (chStd ckNoise) ?_))
  ext ξ
  have hx : (0 : ℝ) ≤ xThr := by norm_num [xThr]
  simp only [mem_ofPred_eq, mem_preimage, ckfgB, ckfgPair, ckfg_model_blk0, ckfg_model_jblk,
    Real.sq_sqrt hx]

private lemma ckfg_V_blk0 (s : Fin 3 → ℝ) (ω : Ω) : ckBlk (ckV X s ω) 0 = X 0 ω := by
  funext c; simp [ckBlk, ckV]

private lemma ckfg_V_blk4 (s : Fin 3 → ℝ) (ω : Ω) : ckBlk (ckV X s ω) 4 = ckXt X s ω := by
  funext c; simp [ckBlk, ckV]

private lemma ckfg_V_jblk (s : Fin 3 → ℝ) (ω : Ω) : ckJblk (ckV X s ω) = ckJ X ω := by
  funext a c
  fin_cases a <;> rfl

theorem ck_field_gain (hX : IsMIQField P X) (A : V4) :
    ∫⁻ x, ∫⁻ g, ({p : V4 × (Fin 3 → ℝ) | 843 / 100 ≤ Real.sqrt (twoF p.1) ∧ twoF p.1 < xThr ∧ ckNorm3 p.2 < 6}).indicator (fun _ => (1 : ℝ≥0∞)) (x + A, g) *
          gaussianReal (ckMean (ckStepRule (x + A) g) (x + A) g) (ckSig2 (ckStepRule (x + A) g)).toNNReal
            (Ici (Real.sqrt xThr)) ∂(chStd (Fin 3)) ∂(chStd (Fin 4)) ≤
      P {ω | twoF (X 0 ω + A) < xThr ∧
        xThr ≤ twoF (ckXt X (ckStepRule (X 0 ω + A) (ckG (X 0 ω + A) (ckJ X ω))) ω +
          (Rcov (ckGm (ckStepRule (X 0 ω + A) (ckG (X 0 ω + A) (ckJ X ω))))).mulVec A)} := by
  classical
  have hP := hX.isProb
  have h3 : IsProbabilityMeasure (chStd (Fin 3)) := by unfold chStd; infer_instance
  have hRc : ckfgR.Countable := ck_stepRule_countable
  haveI : Countable ckfgR := hRc.to_subtype
  set E : ckfgR → Set Ω := fun s => ckV X s ⁻¹' ckfgB A s with hEdef
  have hEm : ∀ s : ckfgR, MeasurableSet (E s) := fun s => ck_V_measurable hX s (ckfgB_meas A s)
  have hEd : Pairwise (Function.onFun Disjoint E) := by
    intro s t hst
    refine Set.disjoint_left.2 fun ω h1 h2 => hst ?_
    apply Subtype.ext
    have e1 := h1.1.2
    have e2 := h2.1.2
    simp only [ckfgPair, ckfg_V_blk0, ckfg_V_jblk, mem_ofPred_eq] at e1 e2
    exact e1.symm.trans e2
  have hstepE : ∀ s : ckfgR, P (E s) = (chStd ckNoise).map (ckModel s) (ckfgB A s) := by
    intro s
    rw [← ck_V_law hX s, Measure.map_apply (ck_V_measurable hX s) (ckfgB_meas A s)]
  have hsub : (⋃ s, E s) ⊆ {ω | twoF (X 0 ω + A) < xThr ∧
        xThr ≤ twoF (ckXt X (ckStepRule (X 0 ω + A) (ckG (X 0 ω + A) (ckJ X ω))) ω +
          (Rcov (ckGm (ckStepRule (X 0 ω + A) (ckG (X 0 ω + A) (ckJ X ω))))).mulVec A)} := by
    intro ω hω
    obtain ⟨s, hs⟩ := mem_iUnion.1 hω
    obtain ⟨⟨hreg, hσ⟩, hx⟩ := hs
    simp only [ckfgPair, ckfg_V_blk0, ckfg_V_jblk, ckfg_V_blk4, mem_ofPred_eq] at hreg hσ hx
    refine ⟨hreg.2.1, ?_⟩
    rw [hσ]
    exact hx
  calc _ ≤ ∫⁻ x, ∫⁻ g, ∑' s : ckfgR, ckfgF A s (x, g) ∂(chStd (Fin 3)) ∂(chStd (Fin 4)) := by
        refine lintegral_mono fun x => lintegral_mono fun g => ?_
        exact ckfg_pt A x g
    _ = ∫⁻ x, ∑' s : ckfgR, ∫⁻ g, ckfgF A s (x, g) ∂(chStd (Fin 3)) ∂(chStd (Fin 4)) := by
        refine lintegral_congr fun x => ?_
        exact lintegral_tsum fun s => ((ckfgF_meas A s).comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∑' s : ckfgR, ∫⁻ x, ∫⁻ g, ckfgF A s (x, g) ∂(chStd (Fin 3)) ∂(chStd (Fin 4)) := by
        refine lintegral_tsum fun s => ?_
        exact ((ckfgF_meas A s).lintegral_prod_right').aemeasurable
    _ ≤ ∑' s : ckfgR, P (E s) := by
        refine ENNReal.tsum_le_tsum fun s => ?_
        rw [hstepE]
        exact ckfg_step s A
    _ = P (⋃ s, E s) := (measure_iUnion hEd hEm).symm
    _ ≤ _ := measure_mono hsub

end GwPaper.Cr
