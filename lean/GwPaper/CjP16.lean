-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjCosT16
import GwPaper.CjMomProd
import GwPaper.CdSqNorm

/-!
# CjP16: directional main-lobe bound `‖G‖² ≤ cjP16` (package)

`cd_normSq_G`: `‖G‖² = ¼∫∫ cos(φ(s)-φ(t))`; `cj_cos_le_T16` pointwise and `intervalIntegral.integral_mono_on` twice
(continuity of both integrands, `Continuous.intervalIntegrable`); `cjT16` is a finite sum: swap with the integrals
(`intervalIntegral.integral_finset_sum`, `integral_const_mul`/`div`), then `cj_Dmom_eq (2j)`. Same pattern as CdMainPt.
(Accuracy: `cjP16` equals `|G|²` to 4 decimals for `cdV ≤ 1.7`.)
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cjp_cont_param (F : ℝ → ℝ → ℝ) (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    Continuous (fun s : ℝ => ∫ t in (-1 : ℝ)..1, F s t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _

theorem cj_normSq_le_P16 (y : Θ) : ‖cdG y‖ ^ 2 ≤ cjP16 y := by
  have hphi : Continuous (cdPhi y) := by unfold cdPhi; fun_prop
  have hpoly : ∀ s t : ℝ, Real.cos (cdPhi y s - cdPhi y t) ≤
      ∑ j ∈ Finset.range 9, ((-1) ^ j / ((2 * j).factorial : ℝ)) * (cdPhi y s - cdPhi y t) ^ (2 * j) := by
    intro s t
    refine le_trans (cj_cos_le_T16 _) (le_of_eq ?_)
    unfold cjT16
    exact Finset.sum_congr rfl fun j _ => by ring
  have hcosC : ∀ s : ℝ, Continuous (fun t : ℝ => Real.cos (cdPhi y s - cdPhi y t)) :=
    fun s => by fun_prop
  have hPC : ∀ s : ℝ, Continuous (fun t : ℝ => ∑ j ∈ Finset.range 9,
      ((-1) ^ j / ((2 * j).factorial : ℝ)) * (cdPhi y s - cdPhi y t) ^ (2 * j)) :=
    fun s => by fun_prop
  have hcosS : Continuous (fun s : ℝ => ∫ t in (-1 : ℝ)..1, Real.cos (cdPhi y s - cdPhi y t)) :=
    cjp_cont_param (fun s t => Real.cos (cdPhi y s - cdPhi y t)) (by fun_prop)
  have hPS : Continuous (fun s : ℝ => ∫ t in (-1 : ℝ)..1, ∑ j ∈ Finset.range 9,
      ((-1) ^ j / ((2 * j).factorial : ℝ)) * (cdPhi y s - cdPhi y t) ^ (2 * j)) :=
    cjp_cont_param (fun s t => ∑ j ∈ Finset.range 9,
      ((-1) ^ j / ((2 * j).factorial : ℝ)) * (cdPhi y s - cdPhi y t) ^ (2 * j)) (by fun_prop)
  have hmono : ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, Real.cos (cdPhi y s - cdPhi y t) ≤
      ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∑ j ∈ Finset.range 9,
        ((-1) ^ j / ((2 * j).factorial : ℝ)) * (cdPhi y s - cdPhi y t) ^ (2 * j) :=
    intervalIntegral.integral_mono_on (by norm_num) (hcosS.intervalIntegrable _ _)
      (hPS.intervalIntegrable _ _)
      (fun s _ => intervalIntegral.integral_mono_on (by norm_num) ((hcosC s).intervalIntegrable _ _)
        ((hPC s).intervalIntegrable _ _) (fun t _ => hpoly s t))
  have hin : ∀ s : ℝ, ∫ t in (-1 : ℝ)..1, ∑ j ∈ Finset.range 9,
      ((-1) ^ j / ((2 * j).factorial : ℝ)) * (cdPhi y s - cdPhi y t) ^ (2 * j) =
      ∑ j ∈ Finset.range 9, ((-1) ^ j / ((2 * j).factorial : ℝ)) *
        ∫ t in (-1 : ℝ)..1, (cdPhi y s - cdPhi y t) ^ (2 * j) := by
    intro s
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => by rw [intervalIntegral.integral_const_mul]
    · intro j _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hswap : ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∑ j ∈ Finset.range 9,
        ((-1) ^ j / ((2 * j).factorial : ℝ)) * (cdPhi y s - cdPhi y t) ^ (2 * j) =
      ∑ j ∈ Finset.range 9, ((-1) ^ j / ((2 * j).factorial : ℝ)) *
        ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, (cdPhi y s - cdPhi y t) ^ (2 * j) := by
    simp_rw [hin]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => by rw [intervalIntegral.integral_const_mul]
    · intro j _
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul (cjp_cont_param (fun s t => (cdPhi y s - cdPhi y t) ^ (2 * j))
        (by fun_prop))
  have hD : ∀ j : ℕ, ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, (cdPhi y s - cdPhi y t) ^ (2 * j)
      = 4 * cjDmom (2 * j) y := by
    intro j
    rw [← cj_Dmom_eq (2 * j) y]
    ring
  have hP : ∑ j ∈ Finset.range 9, ((-1) ^ j / ((2 * j).factorial : ℝ)) *
        ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, (cdPhi y s - cdPhi y t) ^ (2 * j)
      = 4 * cjP16 y := by
    unfold cjP16
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hD j]
    ring
  have key := hmono.trans_eq (hswap.trans hP)
  rw [cd_normSq_G y]
  linarith

end GwPaper.Cr
