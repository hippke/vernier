-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfDefs
import GwPaper.TbMain
import GwPaper.TbCube
import GwPaper.TdMain

/-!
# Tf package `TfRouteOffset` (route, `hβ` of `design_guarantee`, executor's cube shift)

Second design: the route takes the RAW shift as the offset variable of `design_guarantee` (`off θ k u := sh k u`, law
`ρ k := cellUnif volume tbCube`, so `hmap` is the executor's shift law itself), and the per-stage miss function
`m θ c k s := tfMissFun .. (ruleOff (A k) (O k) hF s θ)`. Then no law of the offset has to be computed (the first
design's `TfShiftCube`, `tf_hoff`, `tf_hmap` are gone) and `hβ` is Tb's cube headline:

`tf_hbeta`: for every source `θ`, the average over the cube shift of `tfMissFun` at the rule offset is at most
`tfBetaFun` (the certificate's atom sum).

Proof plan (~70 lines). `unfold tfMissFun tfBetaFun; split_ifs with hc`.
* Else-branch: `∫⁻ _, 1 ∂(cellUnif volume tbCube) = 1 ≤ 1`: `lintegral_const`, `measure_univ` of the probability
  measure `cellUnif volume tbCube` (`GwReach.cellUnif` of a set of volume 8: `tb_cube_vol` in `TbCube`, positive and
  finite; or `GwReach.cellUnif_isProb`-type lemma as used in `TbCube`).
* Main branch: let `h t := ENNReal.ofReal (ncCdf d (lamStage L D c * retCos2 (latMis amp μ σ t)) x)`; `Monotone h`
  by `td_missfun_mono` (TdMain; arguments `d hd x L D c amp μ σ hx hL hamp hμ hσ` and `0 ≤ c` from `hc`), finite
  (`ENNReal.ofReal_ne_top`). `ruleOff A O hF s θ = GwReach.cellRep hF (θ' - s)` with `θ' := A⁻¹ *ᵥ (θ - O)` (`rfl`), so
  the integrand is `h (sqn (cellRep hF (θ' - s)) / (5/4))` and
  `tb_offset_avg_cube F hF hFm hsub hsup θ' n hn h hmono hfin` gives `≤ Σ_j ofReal (bccW n j) * h ((j+1)/n)`.
  Finally `Σ_j ofReal (bccW n j) * ofReal (ncCdf ..) = ofReal (betaLat ..)`: `← ENNReal.ofReal_mul` (`bccW ≥ 0`:
  `tb_bccW_nonneg_sum` or Td's `td_bccW_nonneg`), `← ENNReal.ofReal_sum_of_nonneg` (terms `≥ 0`: `td_ncCdf_mem` with
  `lamStage ≥ 0` (`GwQ1.gOrient_nonneg`) and `retCos2 ≥ 0`), `unfold betaLat` (same summation order and atoms
  `t_j = (j+1)/n` as `bccW`).
-/

open MeasureTheory Real Matrix
open scoped ENNReal

namespace GwPaper.Ct

theorem tf_hbeta (A : Matrix (Fin 3) (Fin 3) ℝ) (O : Fin 3 → ℝ) (F : Set (Fin 3 → ℝ))
    (hF : GwReach.IsFundCell bccHom F) (hFm : MeasurableSet F) (hsub : F ⊆ truncOct) (hsup : truncOctOpen ⊆ F)
    (θ : Fin 3 → ℝ) (n : ℕ) (hn : 1 ≤ n) (d : ℕ) (hd : 1 ≤ d) (x L D c amp μ σ : ℝ)
    (hx : 0 ≤ x) (hL : 0 ≤ L) (hamp : 0 ≤ amp) (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) :
    ∫⁻ s, tfMissFun d x L D c amp μ σ (ruleOff A O hF s θ) ∂(GwReach.cellUnif volume tbCube) ≤
      tfBetaFun n d x L D c amp μ σ := by
  have hprob : IsProbabilityMeasure (GwReach.cellUnif volume tbCube) := by
    refine GwReach.cellUnif_isProb volume ?_ ?_ <;> rw [tb_cube_vol] <;> simp
  unfold tfMissFun tfBetaFun
  by_cases hc : c ∈ Set.Icc (0 : ℝ) 1
  · simp only [hc, ite_true]
    set h : ℝ → ℝ≥0∞ := fun t =>
      ENNReal.ofReal (ncCdf d (lamStage L D c * retCos2 (latMis amp μ σ t)) x) with hh
    have hmono : Monotone h := td_missfun_mono d hd x L D c amp μ σ hx hL hamp hμ hσ
    have hfin : ∀ t, h t ≠ ⊤ := fun t => ENNReal.ofReal_ne_top
    have key := tb_offset_avg_cube F hF hFm hsub hsup (A⁻¹.mulVec (θ - O)) n hn h hmono hfin
    refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
    · rfl
    · have hlam : 0 ≤ lamStage L D c := by
        unfold lamStage
        have := GwQ1.gOrient_nonneg c
        positivity
      have hret : ∀ m, 0 ≤ retCos2 m := by
        intro m; unfold retCos2; split_ifs
        · positivity
        · exact le_rfl
      unfold betaLat
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.ofReal_mul (td_bccW_nonneg n j)]
      · intro j _
        exact mul_nonneg (td_bccW_nonneg n j)
          (td_ncCdf_mem d hd _ x (mul_nonneg hlam (hret _)) hx).1
  · simp only [hc, ite_false]
    simp

end GwPaper.Ct
