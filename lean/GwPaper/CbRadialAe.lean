-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbRadialLint

/-!
# Cb: the radial garbling identity holds for almost every `z`

`∫⁻ w, ofReal Λ₄(λ; |a z + b w|²) dη(w) = ofReal Λ₄(a²λ; |z|²)` for `η`-a.e. `z`.

## Proof plan
* `G z := ∫⁻ w, ofReal (Lam4 λ (twoF (a • z + b • w))) ∂eta4` depends only on `twoF z`:
  `G z = F (twoF z)` with `F y := ∫⁻ w, ofReal (Lam4 λ (GwQ6.garb a b (y, w))) ∂eta4`
  (`cbGarbLaw a hb z` and `lintegral_map` on both sides). `F` is measurable (`Measurable.lintegral_prod_right'`,
  measurability of `garb` = `GwQ6.measurable_garb`).
* Push both sides of `cbRadialLint` (with `φ` arbitrary measurable) to `ν := eta4.map twoF = chi2 1`
  (`lintegral_map`): `∫⁻ φ F dν = ∫⁻ φ (L(a²λ)) dν` for all measurable `φ ≥ 0`; with `φ = indicator s`:
  equal set integrals, so `F =ᵐ[ν] L(a²λ)` (`ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite`).
* Pull back along `twoF` (`ae_of_ae_map (measurable twoF).aemeasurable`).
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cbRadialAe {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hb : b ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ᵐ z ∂eta4, ∫⁻ w, ENNReal.ofReal (Lam4 lam (twoF (a • z + b • w))) ∂eta4 =
      ENNReal.ofReal (Lam4 (a ^ 2 * lam) (twoF z)) := by
  have hT : Measurable twoF := by unfold twoF; fun_prop
  have hL : ∀ l : ℝ, Measurable fun y : ℝ => ENNReal.ofReal (Lam4 l y) := fun l =>
    ((cbLam4_continuous.comp (Continuous.prodMk continuous_const continuous_id)).measurable).ennreal_ofReal
  have : IsProbabilityMeasure eta4 := by unfold eta4; infer_instance
  set F : ℝ → ℝ≥0∞ := fun y => ∫⁻ w, ENNReal.ofReal (Lam4 lam (GwQ6.garb a b (y, w))) ∂eta4 with hFdef
  have hFm : Measurable F :=
    ((hL lam).comp (GwQ6.measurable_garb a b)).lintegral_prod_right'
  have hG : ∀ z : V4, ∫⁻ w, ENNReal.ofReal (Lam4 lam (twoF (a • z + b • w))) ∂eta4 = F (twoF z) := by
    intro z
    have hm1 : Measurable fun w : V4 => twoF (a • z + b • w) := hT.comp (by fun_prop)
    have hm2 : Measurable fun w : V4 => GwQ6.garb a b (twoF z, w) :=
      (GwQ6.measurable_garb a b).comp (by fun_prop)
    calc _ = ∫⁻ y, ENNReal.ofReal (Lam4 lam y) ∂(eta4.map fun w => twoF (a • z + b • w)) :=
          (lintegral_map (hL lam) hm1).symm
      _ = ∫⁻ y, ENNReal.ofReal (Lam4 lam y) ∂(eta4.map fun w => GwQ6.garb a b (twoF z, w)) := by
          rw [cbGarbLaw a hb z]
      _ = F (twoF z) := lintegral_map (hL lam) hm2
  set L' : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Lam4 (a ^ 2 * lam) y) with hL'def
  have hL'm : Measurable L' := hL _
  have : IsProbabilityMeasure (eta4.map twoF) := inferInstance
  have hae : F =ᵐ[eta4.map twoF] L' := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hFm hL'm fun s hs _ => ?_
    have hφ : Measurable (s.indicator fun _ : ℝ => (1 : ℝ≥0∞)) := measurable_const.indicator hs
    have key := cbRadialLint hab hb hlam hφ
    simp_rw [hG] at key
    have e1 : ∀ g : ℝ → ℝ≥0∞, Measurable g →
        ∫⁻ z, s.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (twoF z) * g (twoF z) ∂eta4 =
        ∫⁻ y in s, g y ∂(eta4.map twoF) := by
      intro g hg
      have h1 : ∀ y, s.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) y * g y = s.indicator g y := by
        intro y
        by_cases hy : y ∈ s <;> simp [Set.indicator, hy]
      simp_rw [h1]
      rw [← lintegral_indicator hs, ← lintegral_map (hg.indicator hs) hT]
    exact (e1 F hFm).symm.trans (key.trans (e1 L' hL'm))
  filter_upwards [ae_of_ae_map hT.aemeasurable hae] with z hz
  rw [hG]; exact hz

end GwPaper.Cr
