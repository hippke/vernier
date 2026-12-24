-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.ScEnergySeries
import GwPaper.SpDens
import GwPaper.SpVander2
import GwPaper.ScChiTail
import GwPaper.ScDensInt

/-!
# SpEnSeries

Closed form of the ideal energy: `spEnIdeal λ t = e^{-λ} Σ' cE2_k μ^{k+2} (1 - chiSf (k+1) t)`.
Plan: copy of `ScEnergySeries.sc_integral_Ioc_energy` with `sp_hasSum_en_rho2` and `sc_integral_Ioc_densF (k+1)`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_enIdeal_eq {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    spEnIdeal lam t = Real.exp (-lam) * ∑' k : ℕ, spCE2 k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 1) t) := by
  have hμ : 0 ≤ lam / 2 := by positivity
  set F : ℕ → ℝ → ℝ := fun k y =>
    Real.exp (-lam) * (spCE2 k * (lam / 2) ^ (k + 2) * densF (k + 1) y) with hF
  have hpt : ∀ y, 4 * y * spEll2D lam y ^ 2 * rho2 y = ∑' k, F k y :=
    fun y => ((sp_hasSum_en_rho2 lam y).tsum_eq).symm
  have hint : ∀ k, Integrable (F k) (volume.restrict (Ioc 0 t)) :=
    fun k => ((sc_integrableOn_densF_Ioc (k + 1) t).const_mul _).const_mul _
  have hnk : ∀ k, ∫ y in Ioc 0 t, F k y =
      Real.exp (-lam) * (spCE2 k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 1) t)) := by
    intro k
    simp only [hF]
    rw [integral_const_mul, integral_const_mul, sc_integral_Ioc_densF _ ht.le]
  have hF0 : ∀ k, ∀ y ∈ Ioc 0 t, 0 ≤ F k y := by
    intro k y hy
    have := sp_CE2_pos k
    have := densF_nonneg (k + 1) (le_of_lt hy.1)
    simp only [hF]
    positivity
  have hnorm : ∀ k, ∫ y in Ioc 0 t, ‖F k y‖ =
      Real.exp (-lam) * (spCE2 k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 1) t)) := by
    intro k
    have : ∫ y in Ioc 0 t, ‖F k y‖ = ∫ y in Ioc 0 t, F k y := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
      simpa using abs_of_nonneg (hF0 k y hy)
    rw [this, hnk]
  have hTint : IntegrableOn (fun y => 4 * y * spEll2D lam y ^ 2 * rho2 y) (Ioc 0 t) := by
    have hc : Continuous (fun y => 4 * y * spEll2D lam y ^ 2 * rho2 y) := by
      have := sp_continuous_ell2D lam
      unfold rho2
      fun_prop
    exact (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hsum : Summable (fun k => ∫ y in Ioc 0 t, ‖F k y‖) := by
    refine summable_of_sum_range_le (c := ∫ y in Ioc 0 t, 4 * y * spEll2D lam y ^ 2 * rho2 y)
      (fun k => ?_) (fun n => ?_)
    · rw [hnorm]
      have := sp_CE2_pos k
      have := sc_one_sub_chiSf_nonneg (k + 1) ht.le
      positivity
    · calc ∑ k ∈ range n, ∫ y in Ioc 0 t, ‖F k y‖
          = ∫ y in Ioc 0 t, ∑ k ∈ range n, F k y := by
            rw [MeasureTheory.integral_finsetSum _ (fun k _ => hint k)]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [hnorm, ← hnk]
        _ ≤ _ := by
            refine setIntegral_mono_on (MeasureTheory.integrable_finsetSum _ (fun k _ => hint k)) hTint
              measurableSet_Ioc (fun y hy => ?_)
            rw [hpt y]
            exact (sp_hasSum_en_rho2 lam y).summable.sum_le_tsum _ (fun k _ => hF0 k y hy)
  have h1 := integral_tsum_of_summable_integral_norm hint hsum
  simp_rw [← hpt] at h1
  unfold spEnIdeal
  rw [← h1]
  simp_rw [hnk]
  rw [tsum_mul_left]

end GwPaper.Sp
