-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdPair
import GwPaper.CdScale
import GwPaper.CdVolK
import GwPaper.CdNorm

/-!
# CdOvJ: `ovMom m ≤ cdJ m / (cdD0 · volgK)` (package; the U5 correlated-field notes, Lemma I3)

Mathematics: `γ` depends only on differences and `vol(K ∩ (K - Δ)) ≤ vol K`:
`∫_K ∫_K ‖γ(θ'-θ)‖^{2m} ≤ vol K · ∫_{ℝ³} ‖γ‖^{2m} = vol K · cdJ m / (cdD0 · sqrtDetG)` (`cd_pair_lintegral_le`,
`cd_lintegral_gam`), so `ovMom m = vol⁻² ∫∫ ≤ cdJ m / (cdD0 · sqrtDetG · vol K) = cdJ m / (cdD0 · volgK)`
(`volgK = sqrtDetG · vol K` by `cd_volume_Kbox_toReal` and the definition of `volgK`).

Plan.
1. The Bochner double integral in `ovMom` equals the `toReal` of the lintegral: integrand `‖gam‖^{2m} ∈ [0,1]`
   (`cd_gam_eq`, `cd_norm_G_le_one`), `Kbox` has finite measure; use `integral_eq_lintegral_of_nonneg_ae` twice
   (inner integral is measurable in `θ` by `Measurable.lintegral_prod_right'` on the continuous integrand) and
   `ENNReal.toReal_mono` with `hJ`.
2. `‖gam Δ‖ ^ (2m)` as `ENNReal`: `ENNReal.ofReal (‖z‖ ^ k) = (‖z‖₊ : ℝ≥0∞) ^ k` (`ofReal_norm_eq_coe_nnnorm`, `ENNReal.ofReal_pow`).
3. Algebra with `sqrtDetG > 0`, `cdD0 > 0`, `(volume Kbox).toReal > 0` (`cd_volume_Kbox_pos`): `field_simp`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cdoj_gam_cont : Continuous gam := by
  have : gam = fun Δ => cdG (cdScale Δ) := funext cd_gam_eq
  rw [this]
  refine cd_continuous_G.comp ?_
  unfold cdScale
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

private lemma cdoj_f_le_one (m : ℕ) (Δ : Θ) : ((‖gam Δ‖₊ : ℝ≥0∞) ^ (2 * m)) ≤ 1 := by
  have h : ‖gam Δ‖ ≤ 1 := by rw [cd_gam_eq]; exact cd_norm_G_le_one _
  have h' : (‖gam Δ‖₊ : ℝ≥0∞) ≤ 1 := by
    have : ‖gam Δ‖₊ ≤ 1 := by exact_mod_cast h
    exact_mod_cast this
  exact pow_le_one₀ (zero_le) h'

private lemma cdoj_sqrtDetG_pos : 0 < sqrtDetG := by
  unfold sqrtDetG
  have : 0 < Tspan := by norm_num [Tspan]
  positivity

private lemma cdoj_D0_pos : 0 < cdD0 := by
  unfold cdD0; positivity

theorem cd_ovMom_le_J (m : ℕ) (hJ : cdJ m ≠ ∞) : ovMom m ≤ (cdJ m).toReal / (cdD0 * volgK) := by
  set f : Θ → ℝ≥0∞ := fun Δ => (‖gam Δ‖₊ : ℝ≥0∞) ^ (2 * m) with hf
  have hfm : Measurable f := by
    have hc : Continuous fun Δ : Θ => (‖gam Δ‖₊ : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp (continuous_nnNorm.comp cdoj_gam_cont)
    exact (hc.measurable.pow_const _)
  have hvolK : volume Kbox ≠ ∞ := by rw [cd_volume_Kbox]; exact ENNReal.ofReal_ne_top
  set F : Θ → ℝ≥0∞ := fun θ => ∫⁻ θ' in Kbox, f (θ' - θ) with hF
  have hFm : Measurable F := by
    have : Measurable fun p : Θ × Θ => f (p.2 - p.1) :=
      hfm.comp (measurable_snd.sub measurable_fst)
    exact this.lintegral_prod_right'
  have hFle : ∀ θ, F θ ≤ volume Kbox := by
    intro θ
    calc F θ ≤ ∫⁻ θ' in Kbox, 1 := lintegral_mono fun θ' => cdoj_f_le_one m _
      _ = volume Kbox := by simp
  have hFtop : ∀ θ, F θ ≠ ∞ := fun θ => ne_top_of_le_ne_top hvolK (hFle θ)
  have hinner : ∀ θ : Θ, ∫ θ' in Kbox, ‖gam (θ' - θ)‖ ^ (2 * m) = (F θ).toReal := by
    intro θ
    rw [integral_eq_lintegral_of_nonneg_ae]
    · congr 1
      simp only [hF, hf]
      refine lintegral_congr fun θ' => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      simp [eNorm_eq_nnNorm]
    · exact Filter.Eventually.of_forall fun _ => by positivity
    · exact ((cdoj_gam_cont.comp (continuous_id.sub continuous_const)).norm.pow _).aestronglyMeasurable
  have houter : ∫ θ in Kbox, ∫ θ' in Kbox, ‖gam (θ' - θ)‖ ^ (2 * m) =
      (∫⁻ θ in Kbox, F θ).toReal := by
    simp_rw [hinner]
    exact integral_toReal hFm.aemeasurable (Filter.Eventually.of_forall fun θ => lt_top_iff_ne_top.2 (hFtop θ))
  have hpair : ∫⁻ θ in Kbox, F θ ≤ volume Kbox * ∫⁻ x, f x :=
    cd_pair_lintegral_le Kbox f
  have hlin : ∫⁻ x, f x = ENNReal.ofReal (1 / (cdD0 * sqrtDetG)) * cdJ m := cd_lintegral_gam m
  have hcpos : 0 < cdD0 * sqrtDetG := mul_pos cdoj_D0_pos cdoj_sqrtDetG_pos
  have hvpos := cd_volume_Kbox_pos
  have hbound : (∫⁻ θ in Kbox, F θ).toReal ≤
      (volume Kbox).toReal * (1 / (cdD0 * sqrtDetG) * (cdJ m).toReal) := by
    have h1 : volume Kbox * ∫⁻ x, f x ≠ ∞ := by
      rw [hlin]
      exact ENNReal.mul_ne_top hvolK (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ)
    refine (ENNReal.toReal_mono h1 hpair).trans ?_
    rw [hlin, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hvolgK : volgK = sqrtDetG * (volume Kbox).toReal := by
    rw [cd_volume_Kbox_toReal]; rfl
  unfold ovMom
  rw [houter, hvolgK]
  have hJ0 : 0 ≤ (cdJ m).toReal := ENNReal.toReal_nonneg
  calc ((volume Kbox).toReal)⁻¹ ^ 2 * (∫⁻ θ in Kbox, F θ).toReal
      ≤ ((volume Kbox).toReal)⁻¹ ^ 2 * ((volume Kbox).toReal * (1 / (cdD0 * sqrtDetG) * (cdJ m).toReal)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (cdJ m).toReal / (cdD0 * (sqrtDetG * (volume Kbox).toReal)) := by
        field_simp

end GwPaper.Cr
