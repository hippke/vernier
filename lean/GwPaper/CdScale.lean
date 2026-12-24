-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdGamG
import GwPaper.CdNorm

/-!
# CdScale: `∫_{ℝ³} ‖gam‖^{2m} = cdJ m / (cdD0 · sqrtDetG)` (package)

Mathematics: `gam = cdG ∘ cdScale` (`cd_gam_eq`) and `cdScale` is the diagonal linear map with entries
`πT, πT²/4, πT³/24`, determinant `π³T⁶/96`. For Lebesgue measure,
`∫⁻ f (L Δ) dΔ = |det L|⁻¹ ∫⁻ f`. Finally `cdD0 · sqrtDetG = π³T⁶/96` because
`√13608000 = 360 √105` (`13608000 = 360² · 105`), so `sqrtDetG = π³T⁶/(360√105)` and
`(15/4)√105 · π³T⁶/(360√105) = π³T⁶/96`.

Plan.
1. Write `cdScale` as `fun Δ i => d i * Δ i` with `d = ![πT, πT²/4, πT³/24]` (`funext i; fin_cases i; simp [cdScale]; ring`).
2. Lebesgue measure on `Fin 3 → ℝ` is `Measure.pi`; use `MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar`
   (or `lintegral_comp_linearMap`-type lemma: `MeasureTheory.Measure.addHaar_preimage_linearMap`) for the linear map
   `LinearMap.pi (fun i => d i • LinearMap.proj i)` with `LinearMap.det = ∏ d i` (`LinearMap.det_diagonal`-style via
   `Matrix.toLin'` of `Matrix.diagonal d`, `Matrix.det_diagonal`, `Fin.prod_univ_three`).
3. `lintegral_map_equiv` / `MeasurableEquiv` for the change of variables; `ENNReal.ofReal_inv_of_pos`.
4. Constant: `Real.sqrt 13608000 = 360 * Real.sqrt 105` (`Real.sqrt_eq_iff`, `Real.sq_sqrt`, `norm_num`), then `field_simp; ring`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cd_lintegral_gam (m : ℕ) :
    ∫⁻ Δ : Θ, (‖gam Δ‖₊ : ℝ≥0∞) ^ (2 * m) = ENNReal.ofReal (1 / (cdD0 * sqrtDetG)) * cdJ m := by
  set d : Fin 3 → ℝ := ![π * Tspan, π * Tspan ^ 2 / 4, π * Tspan ^ 3 / 24] with hd
  let L : Θ →ₗ[ℝ] Θ := Matrix.toLin' (Matrix.diagonal d)
  have hLapp : ∀ Δ : Θ, L Δ = cdScale Δ := by
    intro Δ
    funext i
    simp only [L, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    fin_cases i <;> simp [hd, cdScale] <;> ring
  have hdet : LinearMap.det L = π ^ 3 * Tspan ^ 6 / 96 := by
    simp only [L, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_three, hd]
    simp
    ring
  have hTpos : 0 < Tspan := by norm_num [Tspan]
  have hpos : 0 < π ^ 3 * Tspan ^ 6 / 96 := by positivity
  have hne : LinearMap.det L ≠ 0 := by rw [hdet]; exact hpos.ne'
  have hmap := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure Θ) hne
  have hLmeas : Measurable (fun Δ : Θ => cdScale Δ) := by
    have : (fun Δ : Θ => cdScale Δ) = fun Δ => L Δ := by funext Δ; exact (hLapp Δ).symm
    rw [this]
    exact L.continuous_of_finiteDimensional.measurable
  have hfm := cd_measurable_pow_G (2 * m)
  have h1 : ∫⁻ Δ : Θ, (‖gam Δ‖₊ : ℝ≥0∞) ^ (2 * m) =
      ∫⁻ Δ : Θ, (‖cdG (cdScale Δ)‖₊ : ℝ≥0∞) ^ (2 * m) := by
    congr 1; funext Δ; rw [cd_gam_eq]
  rw [h1]
  have h2 : ∫⁻ Δ : Θ, (‖cdG (cdScale Δ)‖₊ : ℝ≥0∞) ^ (2 * m) =
      ∫⁻ y : Θ, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * m) ∂(Measure.map (fun Δ : Θ => cdScale Δ) volume) := by
    rw [MeasureTheory.lintegral_map hfm hLmeas]
  have hmap' : Measure.map (fun Δ : Θ => cdScale Δ) (volume : Measure Θ) =
      ENNReal.ofReal |(π ^ 3 * Tspan ^ 6 / 96)⁻¹| • volume := by
    have : (fun Δ : Θ => cdScale Δ) = ⇑L := by funext Δ; exact (hLapp Δ).symm
    rw [this, hmap, hdet]
  rw [h2, hmap', lintegral_smul_measure]
  unfold cdJ
  congr 1
  have hs : Real.sqrt 13608000 = 360 * Real.sqrt 105 := by
    rw [show (13608000 : ℝ) = 360 ^ 2 * 105 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs105 : 0 < Real.sqrt 105 := Real.sqrt_pos.mpr (by norm_num)
  have : 1 / (cdD0 * sqrtDetG) = |(π ^ 3 * Tspan ^ 6 / 96)⁻¹| := by
    rw [abs_of_pos (inv_pos.mpr hpos)]
    unfold cdD0 sqrtDetG
    rw [hs]
    have hπ : 0 < π := Real.pi_pos
    field_simp
    norm_num
  rw [this]

end GwPaper.Cr
