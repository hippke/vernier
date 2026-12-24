-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScNcDens
import GwPaper.ScDensInt
import GwPaper.ScEllDeriv

/-!
# Sc package `ScMassSeries`: `∫_{(0,t]} ℓ ρ₄ = 1 - Qtail(t; λ)`

Source: `ScDefs.lean` header (first bullet); `GwQ1.Qtail t λ = Σ_j poisW (λ/2) j · chiSf (j+1) t`.

## Proof plan
* `sc_integrableOn_ell_rho4`: `ell lam` (`sc_continuous_ell`) and `rho4` are continuous, so the product
  is integrable on the compact `Icc 0 t` (`ContinuousOn.integrableOn_Icc`), hence on `Ioc 0 t`
  (`IntegrableOn.mono_set Ioc_subset_Icc_self`).
* `sc_integral_Ioc_ell_rho4`: pointwise `ell lam y * rho4 y = ∑' k, F k y` with
  `F k y = poisW (lam/2) k * densF (k+1) y` (`(sc_hasSum_ell_rho4 lam y).tsum_eq.symm`); then
  `MeasureTheory.integral_tsum_of_summable_integral_norm` with `F k` integrable on `Ioc 0 t`
  (`sc_integrableOn_densF_Ioc`, constant multiple) and `∫ ‖F k‖ = poisW (lam/2) k * (1 - chiSf (k+1) t)`
  (nonneg: `GwQ1.densF_nonneg`, `integral_mul_left`, `sc_integral_Ioc_densF`), summable since
  `≤ poisW (lam/2) k` (`GwQ1.chiSf_nonneg`, `GwQ1.summable_poisW`). Finally
  `∑' k, poisW k (1 - chiSf (k+1) t) = ∑' poisW - ∑' poisW · chiSf (k+1) t = 1 - Qtail t lam`
  (`tsum_sub`, `GwQ1.tsum_poisW`, `GwQ1.summable_tail_terms`).
-/

open Real MeasureTheory Set GwQ1

namespace GwPaper.Sg

theorem sc_integrableOn_ell_rho4 (lam t : ℝ) :
    IntegrableOn (fun y => ell lam y * rho4 y) (Ioc 0 t) := by
  have hc : Continuous (fun y => ell lam y * rho4 y) := by
    refine (sc_continuous_ell lam).mul ?_
    unfold rho4
    fun_prop
  exact (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem sc_integral_Ioc_ell_rho4 {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ∫ y in Ioc 0 t, ell lam y * rho4 y = 1 - Qtail t lam := by
  have hμ : 0 ≤ lam / 2 := by positivity
  set F : ℕ → ℝ → ℝ := fun k y => poisW (lam / 2) k * densF (k + 1) y with hF
  have hpt : ∀ y, ell lam y * rho4 y = ∑' k, F k y :=
    fun y => ((sc_hasSum_ell_rho4 lam y).tsum_eq).symm
  have hint : ∀ k, Integrable (F k) (volume.restrict (Ioc 0 t)) :=
    fun k => (sc_integrableOn_densF_Ioc (k + 1) t).const_mul _
  have hnorm : ∀ k, ∫ y in Ioc 0 t, ‖F k y‖ = poisW (lam / 2) k * (1 - chiSf (k + 1) t) := by
    intro k
    have : ∫ y in Ioc 0 t, ‖F k y‖ = ∫ y in Ioc 0 t, F k y := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
      have h0 : 0 ≤ F k y :=
        mul_nonneg (poisW_nonneg hμ k) (densF_nonneg _ (le_of_lt hy.1))
      simpa using abs_of_nonneg h0
    rw [this]
    simp only [hF]
    rw [integral_const_mul, sc_integral_Ioc_densF _ ht]
  have hsum : Summable (fun k => ∫ y in Ioc 0 t, ‖F k y‖) := by
    simp_rw [hnorm]
    refine (summable_poisW (lam / 2)).of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    · have h1 : chiSf (k + 1) t ≤ 1 := by
        have h := sc_integral_Ioc_densF (k + 1) ht
        have h2 : 0 ≤ ∫ y in Ioc 0 t, densF (k + 1) y :=
          setIntegral_nonneg measurableSet_Ioc (fun y hy => densF_nonneg _ (le_of_lt hy.1))
        linarith
      exact mul_nonneg (poisW_nonneg hμ k) (by linarith)
    · have := chiSf_nonneg (k + 1) ht
      have := poisW_nonneg hμ k
      nlinarith
  have h1 := integral_tsum_of_summable_integral_norm hint hsum
  simp_rw [← hpt] at h1
  rw [← h1]
  have hnk : ∀ k, ∫ y in Ioc 0 t, F k y = poisW (lam / 2) k * (1 - chiSf (k + 1) t) := by
    intro k
    simp only [hF]
    rw [integral_const_mul, sc_integral_Ioc_densF _ ht]
  simp_rw [hnk, mul_sub, mul_one]
  rw [Summable.tsum_sub (summable_poisW _) (summable_tail_terms ht hlam), tsum_poisW]
  rfl

end GwPaper.Sg
