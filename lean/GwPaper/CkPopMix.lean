-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkNumWup
import GwPaper.CiBasic
import GwPaper.IdQtailMono
import GwPaper.IgQmeas

/-!
# CkPopMix: population tail at threshold `t` for `0 < D ≤ 141`

`∫_0^1 Q(t; λ(D,c)) dc ≥ ∫_0^1 Bnd₁₅₀(t; λ(141,c)) dc = S₁₅₀(t) - Σ_{j<150} popWeight 141 j (S₁₅₀(t) - S_j(t))
 ≥ S₁₅₀(t) - Σ_{j<150} ckWup j (S₁₅₀(t) - S_j(t))`, `S_j = chiSf (j+1)` (GwQ1 `Bnd_eq`, `Bnd_le_Qtail`).

## Plan
* `Q(t; λ(D, c)) ≥ Q(t; λ(141, c))`: `id_Qtail_monotoneOn` and `ci_lamOf_anti hD0 hD c`.
* `GwQ1.Bnd_le_Qtail 150`, `GwQ1.Bnd_eq`; integrate over `c ∈ [0, 1]`: linearity (`intervalIntegral.integral_finsetSum`,
  `integral_const_mul`, integrability: continuous in `c`, `GwQ1.poisW` continuous), `popWeight` is by definition the integral.
* `chiSf 151 t - chiSf (j+1) t ≥ 0` (`GwQ1.chiSf_mono_index`), `ck_num_wup`.
* Integrability of `c ↦ Qtail t (lamOf D c)` on `[0,1]`: bounded by 1 and measurable (`ig_measurable_Qtail`).
Expected 100-180 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma ckpm_bnd (J : ℕ) (t lam : ℝ) :
    GwQ1.Bnd J t lam = GwQ1.chiSf (J + 1) t - ∑ j ∈ Finset.range J,
      GwQ1.poisW (lam / 2) j * (GwQ1.chiSf (J + 1) t - GwQ1.chiSf (j + 1) t) := by
  rw [GwQ1.Bnd_eq]
  have h : ∑ j ∈ Finset.range J, GwQ1.poisW (lam / 2) j * GwQ1.chiSf (J + 1) t =
      GwQ1.chiSf (J + 1) t * ∑ j ∈ Finset.range J, GwQ1.poisW (lam / 2) j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [mul_sub, Finset.sum_sub_distrib, h]
  ring

private lemma ckpm_general (J : ℕ) (w : ℕ → ℝ) (hw : ∀ j < J, popWeight 141 j ≤ w j)
    {D : ℝ} (hD0 : 0 < D) (hD : D ≤ 141) {t : ℝ} (ht : 0 ≤ t) :
    GwQ1.chiSf (J + 1) t - ∑ j ∈ Finset.range J, w j * (GwQ1.chiSf (J + 1) t - GwQ1.chiSf (j + 1) t) ≤
      ∫ c in (0 : ℝ)..1, GwQ1.Qtail t (GwQ1.lamOf D c) := by
  have hpc : ∀ j : ℕ, Continuous (fun c : ℝ => GwQ1.poisW (GwQ1.lamOf 141 c / 2) j) := by
    intro j
    unfold GwQ1.poisW GwQ1.lamOf GwQ1.Rdepth GwQ1.gOrient
    fun_prop
  have hpi : ∀ j : ℕ, IntervalIntegrable (fun c : ℝ => GwQ1.poisW (GwQ1.lamOf 141 c / 2) j)
      MeasureTheory.volume 0 1 := fun j => (hpc j).intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun c : ℝ => GwQ1.Bnd J t (GwQ1.lamOf 141 c))
      MeasureTheory.volume 0 1 := by
    simp only [ckpm_bnd]
    exact (continuous_const.sub (continuous_finsetSum _ fun j _ =>
      (hpc j).mul continuous_const)).intervalIntegrable _ _
  have hfi : IntervalIntegrable (fun c : ℝ => GwQ1.Qtail t (GwQ1.lamOf D c))
      MeasureTheory.volume 0 1 := by
    have hm := GwPaper.Ik.ig_measurable_Qtail D ht
    refine (MeasureTheory.Measure.integrableOn_of_bounded (M := 1) (by simp)
      hm.aestronglyMeasurable ?_).intervalIntegrable
    refine Filter.Eventually.of_forall fun c => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (GwPaper.Ik.id_Qtail_nonneg ht (GwQ1.lamOf_nonneg D c))]
    exact GwPaper.Ik.id_Qtail_le_one ht (GwQ1.lamOf_nonneg D c)
  have hint : ∫ c in (0 : ℝ)..1, GwQ1.Bnd J t (GwQ1.lamOf 141 c) =
      GwQ1.chiSf (J + 1) t - ∑ j ∈ Finset.range J,
        popWeight 141 j * (GwQ1.chiSf (J + 1) t - GwQ1.chiSf (j + 1) t) := by
    simp only [ckpm_bnd]
    have hs : IntervalIntegrable (fun c : ℝ => ∑ j ∈ Finset.range J,
        GwQ1.poisW (GwQ1.lamOf 141 c / 2) j * (GwQ1.chiSf (J + 1) t - GwQ1.chiSf (j + 1) t))
        MeasureTheory.volume 0 1 :=
      (continuous_finsetSum _ fun j _ => (hpc j).mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const hs,
      intervalIntegral.integral_finsetSum fun j _ => (hpi j).mul_const _]
    simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const, popWeight]
    simp
  have hle : ∫ c in (0 : ℝ)..1, GwQ1.Bnd J t (GwQ1.lamOf 141 c) ≤
      ∫ c in (0 : ℝ)..1, GwQ1.Qtail t (GwQ1.lamOf D c) := by
    refine intervalIntegral.integral_mono_on zero_le_one hgi hfi fun c _ => ?_
    have h1 : GwQ1.Qtail t (GwQ1.lamOf 141 c) ≤ GwQ1.Qtail t (GwQ1.lamOf D c) :=
      GwPaper.Ik.id_Qtail_monotoneOn ht (Set.mem_Ici.2 (GwQ1.lamOf_nonneg 141 c))
        (Set.mem_Ici.2 (GwQ1.lamOf_nonneg D c)) (ci_lamOf_anti hD0 hD c)
    exact (GwQ1.Bnd_le_Qtail J ht (GwQ1.lamOf_nonneg 141 c)).trans h1
  refine le_trans ?_ hle
  rw [hint]
  have : ∑ j ∈ Finset.range J, popWeight 141 j * (GwQ1.chiSf (J + 1) t - GwQ1.chiSf (j + 1) t) ≤
      ∑ j ∈ Finset.range J, w j * (GwQ1.chiSf (J + 1) t - GwQ1.chiSf (j + 1) t) := by
    refine Finset.sum_le_sum fun j hj => ?_
    exact mul_le_mul_of_nonneg_right (hw j (Finset.mem_range.1 hj))
      (sub_nonneg.2 (GwQ1.chiSf_mono_index ht (by have := Finset.mem_range.1 hj; omega : j + 1 ≤ J + 1)))
  linarith

theorem ck_pop_mix {D : ℝ} (hD0 : 0 < D) (hD : D ≤ 141) {t : ℝ} (ht : 0 ≤ t) :
    GwQ1.chiSf 151 t - ∑ j ∈ Finset.range 150, ((ckWup j : ℚ) : ℝ) * (GwQ1.chiSf 151 t - GwQ1.chiSf (j + 1) t) ≤
      ∫ c in (0 : ℝ)..1, GwQ1.Qtail t (GwQ1.lamOf D c) := by
  exact ckpm_general 150 (fun j => ((ckWup j : ℚ) : ℝ)) (fun j hj => ck_num_wup j hj) hD0 hD ht

end GwPaper.Cr
