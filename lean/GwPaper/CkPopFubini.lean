-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkPointGain
import GwPaper.CkBoundary
import GwPaper.CiPowerMap
import GwPaper.CiPowerFubini
import GwPaper.IgSigDet
import GwPaper.IdQtailMono
import GwPaper.CkNumTable
import GwPaper.CkCellIdx

/-!
# CkPopFubini: population power `≥ (1 - ε) ∫_0^1 B(λ(D, c)) dc`

## Plan (as `CiPowerMap` + `CiPowerFubini`, with a function instead of an event)
1. `power P X D (supTest x) = ∫ q, supTest x (F q) dμ`, `μ = unifC ⊗ unifK ⊗ eta4 ⊗ P` (`integral_map`,
   `ci_obs1_measurable`), `ofReal (power) = ∫⁻ q, ofReal (supTest x (F q)) dμ` (`ofReal_integral_eq_lintegral_ofReal`).
2. Tonelli three times (`lintegral_prod`, measurability from `ci_obs1_measurable` and `ci_supTest_isTest`).
3. For fixed `c ∈ [0,1]`, `θ₀ ∈ ckKin`, `z ≠ 0` (a.e., `ci_eta4_ae_ne_zero`): `ck_point_gain` with `A = ampOf D c z`,
   `twoF A = lamOf D c` (`ci_twoF_ampOf`). For `θ₀ ∉ ckKin` use `0`.
4. Integrate the constant over `z` (probability), over `θ₀` (`unifK ckKin ≥ 1 - ε`, `ck_unifK_kin`), over `c`
   (`unifC = volume.restrict (Icc 0 1)`, `intervalIntegral.integral_of_le`, `ofReal_integral_eq_lintegral_ofReal`);
   `ckB ≥ 0` (`ck_om_nonneg`, `id_Qtail_nonneg`) and `ckB ≤ 1` (`Σ ω = 1`, `Q ≤ 1`) for integrability.
5. `ENNReal.ofReal_le_ofReal_iff` to return to reals.
Expected 150-260 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ck_pop_lower (hX : IsMIQField P X) (D : ℝ) :
    (1 - (ckEps : ℝ)) * ∫ c in (0 : ℝ)..1, ckB (GwQ1.lamOf D c) ≤ power P X D (supTest xThr) := by
  have := hX.isProb
  have := ci_unifK_isProb
  have := ci_unifC_isProb
  have := ci_eta4_isProb
  set μ : Measure (ℝ × Θ × V4 × Ω) := unifC.prod (unifK.prod (eta4.prod P)) with hμ
  set F : ℝ × Θ × V4 × Ω → Obs :=
    fun q => obs1 X q.2.1 (ampOf D q.1 q.2.2.1) q.2.2.2 with hFdef
  have hF : Measurable F := ci_obs1_measurable hX D
  have hψ : Measurable (supTest xThr) := (ci_supTest_isTest xThr).1
  have hpow : power P X D (supTest xThr) = ∫ q, supTest xThr (F q) ∂μ := by
    unfold power popLaw
    exact integral_map hF.aemeasurable hψ.aestronglyMeasurable
  have hmeas : Measurable fun q => supTest xThr (F q) := hψ.comp hF
  have hint : Integrable (fun q => supTest xThr (F q)) μ := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ci_supTest_nonneg xThr _)]
    exact ci_supTest_le_one xThr _
  have hpow0 : 0 ≤ power P X D (supTest xThr) := by
    rw [hpow]; exact integral_nonneg fun q => ci_supTest_nonneg xThr _
  have hofr : ENNReal.ofReal (power P X D (supTest xThr)) =
      ∫⁻ q, ENNReal.ofReal (supTest xThr (F q)) ∂μ := by
    rw [hpow, ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun q => ci_supTest_nonneg xThr _)]
  -- nonnegativity and integrability of `ckB ∘ lamOf`
  have hBnn : ∀ lam : ℝ, 0 ≤ lam → 0 ≤ ckB lam := by
    intro lam hlam
    unfold ckB
    refine Finset.sum_nonneg fun a ha => ?_
    have h1 : (0 : ℝ) ≤ (ckOm a : ℝ) := by
      have := ck_om_nonneg a (Finset.mem_range.mp ha)
      exact_mod_cast this
    exact mul_nonneg h1 (GwPaper.Ik.id_Qtail_nonneg (by exact_mod_cast ck_T_nonneg a) hlam)
  have hBint : IntegrableOn (fun c : ℝ => ckB (GwQ1.lamOf D c)) (Icc (0 : ℝ) 1) := by
    unfold ckB
    refine integrable_finsetSum _ fun a _ => ?_
    exact (GwPaper.Ik.ig_integrableOn_Qtail D (t := (ckT a : ℝ)) (by exact_mod_cast ck_T_nonneg a)).const_mul _
  have hBnn' : ∀ c, 0 ≤ ckB (GwQ1.lamOf D c) := fun c => hBnn _ (GwQ1.lamOf_nonneg D c)
  have hIcc : ∫ c in (0 : ℝ)..1, ckB (GwQ1.lamOf D c) = ∫ c in Icc (0 : ℝ) 1, ckB (GwQ1.lamOf D c) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  have hIofr : ENNReal.ofReal (∫ c in Icc (0 : ℝ) 1, ckB (GwQ1.lamOf D c)) =
      ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (ckB (GwQ1.lamOf D c)) :=
    ofReal_integral_eq_lintegral_ofReal hBint (Filter.Eventually.of_forall hBnn')
  -- Tonelli
  have hG : Measurable fun q => ENNReal.ofReal (supTest xThr (F q)) := ENNReal.measurable_ofReal.comp hmeas
  have hkin : MeasurableSet ckKin := ck_kin_closed.measurableSet
  have hunifK : ENNReal.ofReal (1 - (ckEps : ℝ)) ≤ unifK ckKin := by
    have h := ck_unifK_kin
    calc ENNReal.ofReal (1 - (ckEps : ℝ)) ≤ ENNReal.ofReal (unifK ckKin).toReal :=
          ENNReal.ofReal_le_ofReal h
      _ = unifK ckKin := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hlow : ENNReal.ofReal (1 - (ckEps : ℝ)) *
      ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (ckB (GwQ1.lamOf D c)) ≤
      ENNReal.ofReal (power P X D (supTest xThr)) := by
    rw [hofr, hμ, lintegral_prod _ hG.aemeasurable]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    show _ ≤ ∫⁻ c, _ ∂(volume.restrict (Icc (0 : ℝ) 1))
    refine lintegral_mono fun c => ?_
    have hG2 : Measurable fun p : Θ × V4 × Ω => ENNReal.ofReal (supTest xThr (F (c, p))) :=
      hG.comp measurable_prodMk_left
    rw [lintegral_prod _ hG2.aemeasurable]
    calc ENNReal.ofReal (1 - (ckEps : ℝ)) * ENNReal.ofReal (ckB (GwQ1.lamOf D c))
        ≤ unifK ckKin * ENNReal.ofReal (ckB (GwQ1.lamOf D c)) := by gcongr
      _ = ∫⁻ θ, ckKin.indicator (fun _ => ENNReal.ofReal (ckB (GwQ1.lamOf D c))) θ ∂unifK := by
          rw [lintegral_indicator_const hkin]; ring
      _ ≤ _ := by
          refine lintegral_mono fun θ => ?_
          by_cases hθ : θ ∈ ckKin
          · rw [Set.indicator_of_mem hθ]
            have hG3 : Measurable fun p : V4 × Ω => ENNReal.ofReal (supTest xThr (F (c, θ, p))) :=
              hG2.comp measurable_prodMk_left
            rw [lintegral_prod _ hG3.aemeasurable]
            calc ENNReal.ofReal (ckB (GwQ1.lamOf D c))
                = ∫⁻ _z, ENNReal.ofReal (ckB (GwQ1.lamOf D c)) ∂eta4 := by
                  rw [lintegral_const, measure_univ, mul_one]
              _ ≤ _ := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [ci_eta4_ae_ne_zero] with z hz
                  have h := ck_point_gain hX hθ (ampOf D c z)
                  rw [ci_twoF_ampOf D c hz] at h
                  exact h
          · rw [Set.indicator_of_notMem hθ]; exact zero_le
  have h1e : (0 : ℝ) ≤ 1 - (ckEps : ℝ) := by
    have : (ckEps : ℝ) ≤ 1 := by unfold ckEps; norm_num
    linarith
  rw [hIcc, ← ENNReal.ofReal_le_ofReal_iff hpow0, ENNReal.ofReal_mul h1e, hIofr]
  exact hlow

end GwPaper.Cr
