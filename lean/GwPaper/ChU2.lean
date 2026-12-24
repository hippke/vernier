-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChEquiv
import GwPaper.ChStdRot

/-!
# Ch: reduction to the rotated frame `x = |x| e₀`

For a measurable `F ≥ 0` on jets that is invariant under orthogonal maps of the component index,
`E F(model jet) = ∫ dx ∫ dξ' F(model jet of (|x| e₀, ξ'))`.

## Proof plan
1. `ch_glue_mp` and `lintegral_prod` (Tonelli; measurability of `F ∘ chModelJet ∘ chGlue`, `chModelJet` continuous):
   `∫ F(chModelJet ξ) = ∫ dx ∫ dξ' F(chModelJet (chGlue x ξ'))`.
2. Fix `x`; put `O = (chU2 x)ᵀ` (orthogonal: `ch_U2_orth` + `Matrix.mul_eq_one_comm`; commutes with `Rcov g`: transpose
   of `ch_U2_comm` with `Rcov(g)ᵀ = Rcov(conj g)`, or prove directly). Then
   `F(chModelJet (chGlue x ξ')) = F(chCompAct O (chModelJet (chGlue x ξ')))` (`hinv`)
   `= F(chModelJet (chBlockAct O (chGlue x ξ')))` (`ch_modelJet_equiv`)
   `= F(chModelJet (chGlue (chRad x • chE0) (chBlockAct O ξ')))` (`chBlockAct` acts blockwise; on the `j = 0` block it
   is `O.mulVec x = chRad x • chE0` by `ch_U2_col`).
3. `∫ dξ' G(chBlockAct O ξ') = ∫ dξ' G ξ'` (`ch_std_blockAct` with `n = 6`, `MeasurePreserving.lintegral_comp`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma chu2_meas_modelJet : Measurable chModelJet := by
  refine measurable_pi_iff.mpr fun p => ?_
  have : (fun ξ : Noise → ℝ => chModelJet ξ p) = fun ξ => ∑ m, chAmod p m * ξ m := by
    funext ξ; simp [chModelJet, Matrix.mulVec, dotProduct]
  rw [this]
  exact Finset.measurable_sum _ fun m _ => measurable_const.mul (measurable_pi_apply m)

private lemma chu2_blockAct_glue (O : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (ξ' : Noise' → ℝ) :
    chBlockAct O (chGlue x ξ') = chGlue (O.mulVec x) (chBlockAct O ξ') := by
  funext m
  obtain ⟨c, j⟩ := m
  by_cases h : j = 0
  · subst h
    simp [chBlockAct, chGlue, Matrix.mulVec, dotProduct]
  · simp [chBlockAct, chGlue, h]

private lemma chu2_comm (x : Fin 4 → ℝ) (g : ℂ) :
    (chU2 x)ᵀ * Rcov g = Rcov g * (chU2 x)ᵀ := by
  have h := ch_U2_comm x (starRingEnd ℂ g)
  have hT : (Rcov (starRingEnd ℂ g))ᵀ = Rcov g := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Rcov]
  have := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hT] at this
  exact this.symm

theorem ch_rotate (F : (JetIdx → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ O : Matrix (Fin 4) (Fin 4) ℝ, Oᵀ * O = 1 → ∀ z, F (chCompAct O z) = F z) :
    ∫⁻ ξ, F (chModelJet ξ) ∂(chStd Noise) =
      ∫⁻ x, ∫⁻ ξ', F (chModelJet (chGlue (chRad x • chE0) ξ')) ∂(chStd Noise') ∂(chStd (Fin 4)) := by
  have hFm : Measurable fun ξ : Noise → ℝ => F (chModelJet ξ) := hF.comp chu2_meas_modelJet
  have hprob : ∀ ι : Type, ∀ [Fintype ι], IsProbabilityMeasure (chStd ι) := fun ι _ => by
    unfold chStd; infer_instance
  have : SFinite (chStd (Fin 4)) := by have := hprob (Fin 4); infer_instance
  have : SFinite (chStd Noise') := by have := hprob Noise'; infer_instance
  have h1 : ∫⁻ ξ, F (chModelJet ξ) ∂(chStd Noise) =
      ∫⁻ p, F (chModelJet (chGlue p.1 p.2)) ∂((chStd (Fin 4)).prod (chStd Noise')) := by
    exact (ch_glue_mp.lintegral_comp hFm).symm
  have hm : AEMeasurable (fun p : (Fin 4 → ℝ) × (Noise' → ℝ) => F (chModelJet (chGlue p.1 p.2)))
      ((chStd (Fin 4)).prod (chStd Noise')) := (hFm.comp ch_glue_mp.measurable).aemeasurable
  rw [h1, lintegral_prod _ hm]
  refine lintegral_congr fun x => ?_
  have hpt : ∀ ξ' : Noise' → ℝ,
      F (chModelJet (chGlue x ξ')) =
        F (chModelJet (chGlue (chRad x • chE0) (chBlockAct (chU2 x)ᵀ ξ'))) := by
    intro ξ'
    have hO' : ((chU2 x)ᵀ)ᵀ * (chU2 x)ᵀ = 1 := by
      rw [Matrix.transpose_transpose]
      exact mul_eq_one_comm.mp (ch_U2_orth x)
    rw [← hinv (chU2 x)ᵀ hO' (chModelJet (chGlue x ξ')),
      ← ch_modelJet_equiv (chU2 x)ᵀ (fun g => (chu2_comm x g)) (chGlue x ξ'),
      chu2_blockAct_glue, ch_U2_col]
  have hG : Measurable fun ξ' : Noise' → ℝ => F (chModelJet (chGlue (chRad x • chE0) ξ')) := by
    have hpair : Measurable fun ξ' : Noise' → ℝ => ((chRad x • chE0 : Fin 4 → ℝ), ξ') :=
      measurable_const.prodMk measurable_id
    exact ((hFm.comp ch_glue_mp.measurable).comp hpair :)
  have hmp := ch_std_blockAct (n := 6) (chU2 x)ᵀ (by
      rw [Matrix.transpose_transpose]
      exact mul_eq_one_comm.mp (ch_U2_orth x))
  have h2 := hmp.lintegral_comp hG
  calc ∫⁻ ξ', F (chModelJet (chGlue x ξ')) ∂(chStd Noise')
      = ∫⁻ ξ', F (chModelJet (chGlue (chRad x • chE0) (chBlockAct (chU2 x)ᵀ ξ'))) ∂(chStd Noise') :=
        lintegral_congr hpt
    _ = _ := h2

end GwPaper.Cr
