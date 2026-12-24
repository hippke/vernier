-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvDefs

/-!
# Nv: the standard normal distribution function as an integral of the density

`Φ(w) - Φ(z) = ∫_z^w φ` (`z ≤ w`), `Φ(0) = 1/2`, `1 - Φ(z) = ∫_{(z,∞)} φ`, `Φ(-z) = 1 - Φ(z)`,
with `φ = gaussianPDFReal 0 1`.

Proof plan.
* `Phi_eq_real`: `ProbabilityTheory.cdf_eq_real` (`gaussianReal 0 1` is a probability measure:
  `instIsProbabilityMeasureGaussianReal`).
* `gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1)` (`gaussianReal_of_var_ne_zero`, `one_ne_zero`);
  `gaussianReal_apply_eq_integral`: `(gaussianReal 0 1).real s = ∫ x in s, φ x` (check the exact form; else
  `measureReal_def`, `withDensity_apply`, `ofReal_integral_eq_lintegral_ofReal` with
  `integrable_gaussianPDFReal`, `gaussianPDFReal_nonneg`).
* `Phi_sub`: `Iic w = Iic z ∪ Ioc z w` (disjoint), `measureReal_union`; `∫ x in Ioc z w, φ = ∫ x in z..w, φ`
  (`intervalIntegral.integral_of_le`).
* `one_sub_Phi`: `Iic zᶜ = Ioi z`, `measureReal_compl`/`prob_compl_eq_one_sub`, then the integral form.
* `Phi_zero`: symmetry `φ (-x) = φ x` (`gaussianPDFReal` depends on `(x - 0)^2`), so
  `∫_{Iic 0} φ = ∫_{Ici 0} φ` (`integral_comp_neg_Iic` or `MeasureTheory.integral_comp_neg`-type lemma
  `integral_comp_neg_Ioi`), and the two halves sum to `∫ φ = 1` (`integral_gaussianPDFReal_eq_one`,
  `intervalIntegral`-free: `integral_union_ae`/`setIntegral_union` with `Iic 0 ∪ Ioi 0 = univ`; `{0}` is null).
* `Phi_neg`: `Φ(-z) = ∫_{Iic (-z)} φ = ∫_{Ici z} φ = ∫_{Ioi z} φ = 1 - Φ z` (reflection as above; `Ici` vs
  `Ioi` by `integral_Ici_eq_integral_Ioi`).
-/

open MeasureTheory Set ProbabilityTheory

namespace GwPaper.Nv

theorem Phi_eq_real (z : ℝ) : Phi z = (gaussianReal 0 1).real (Iic z) := by
  unfold Phi
  exact cdf_eq_real _ z

private lemma nvg_real (s : Set ℝ) :
    (gaussianReal 0 1).real s = ∫ x in s, gaussianPDFReal 0 1 x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero s,
    ENNReal.toReal_ofReal]
  exact setIntegral_nonneg_of_ae_restrict (ae_of_all _ (gaussianPDFReal_nonneg _ _))

private lemma nvg_Phi_int (z : ℝ) : Phi z = ∫ x in Iic z, gaussianPDFReal 0 1 x := by
  rw [Phi_eq_real, nvg_real]

private lemma nvg_int_one : ∫ x, gaussianPDFReal 0 1 x = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

theorem Phi_sub {z w : ℝ} (hzw : z ≤ w) : Phi w - Phi z = ∫ x in z..w, gaussianPDFReal 0 1 x := by
  have hint := integrable_gaussianPDFReal 0 1
  rw [nvg_Phi_int, nvg_Phi_int, intervalIntegral.integral_of_le hzw]
  have h : Iic w = Iic z ∪ Ioc z w := (Iic_union_Ioc_eq_Iic hzw).symm
  rw [h, setIntegral_union (Set.disjoint_left.2 fun x (hx : x ∈ Iic z) (hx' : x ∈ Ioc z w) => absurd (show x ≤ z from hx) (not_le.2 hx'.1))
    measurableSet_Ioc hint.integrableOn hint.integrableOn]
  ring

theorem one_sub_Phi (z : ℝ) : 1 - Phi z = ∫ x in Ioi z, gaussianPDFReal 0 1 x := by
  have hint := integrable_gaussianPDFReal 0 1
  rw [nvg_Phi_int, ← nvg_int_one, ← setIntegral_univ]
  have h : (univ : Set ℝ) = Iic z ∪ Ioi z := (Iic_union_Ioi).symm
  rw [h, setIntegral_union (Set.disjoint_left.2 fun x (hx : x ∈ Iic z) (hx' : x ∈ Ioi z) => absurd (show x ≤ z from hx) (not_le.2 hx'))
    measurableSet_Ioi hint.integrableOn hint.integrableOn]
  ring

private lemma nvg_even (x : ℝ) : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  simp [gaussianPDFReal_def]

theorem Phi_neg (z : ℝ) : Phi (-z) = 1 - Phi z := by
  rw [one_sub_Phi, nvg_Phi_int, ← integral_comp_neg_Ioi z (gaussianPDFReal 0 1)]
  simp only [nvg_even]

theorem Phi_zero : Phi 0 = 1 / 2 := by
  have h := Phi_neg 0
  rw [neg_zero] at h
  linarith

end GwPaper.Nv
