-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdGamG
import GwPaper.CdNorm
import GwPaper.CdVolK

/-!
# CdHolder: Hölder interpolation of the overlap moments (package; port of `GwU5.moment_interp`)

Mathematics: with `ν` the uniform probability on `K × K` and `f = ‖γ(θ'-θ)‖`, `ovMom m = ∫ f^{2m} dν`, and
`2m = (1-w)·2 + w·20` with `w = (m-1)/9`; Hölder with exponents `1/(1-w)`, `1/w` gives
`ovMom m ≤ ovMom 1^{(10-m)/9} · ovMom 10^{(m-1)/9}` for `2 ≤ m ≤ 9`.

Plan.
1. Port `GwU5.moment_interp` (proved, `GwU5.Overlap` (an earlier formalisation, not in this repository);
   `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `Real.HolderConjugate`) as a private lemma.
2. Apply it to `μ = (vol⁻² • volume.restrict Kbox).prod (volume.restrict Kbox)`-type measure on `Θ × Θ`
   (or iterated set lintegrals with `lintegral_prod`), `f (θ, θ') = ‖gam (θ' - θ)‖₊`, `p = 2`, `q = 20`.
3. Convert to the Bochner form of `ovMom` (bounded integrand, finite measure; as in `CdOvJ`), `ENNReal.toReal_rpow`,
   `ENNReal.toReal_mul`; the normalisation `vol⁻²` splits as `(vol⁻²)^{1-w} (vol⁻²)^w`.
4. `cd_ovMom_nonneg`: `ovMom m` is a nonnegative constant times an integral of a nonnegative function.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cdh_gam_cont : Continuous gam := by
  have : gam = fun Δ => cdG (cdScale Δ) := funext cd_gam_eq
  rw [this]
  refine cd_continuous_G.comp ?_
  unfold cdScale
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

private def cdhA (z : Θ × Θ) : ℝ := ‖gam (z.2 - z.1)‖

private lemma cdhA_cont : Continuous cdhA := by
  unfold cdhA
  exact (cdh_gam_cont.comp (continuous_snd.sub continuous_fst)).norm

private lemma cdhA_nn (z : Θ × Θ) : 0 ≤ cdhA z := norm_nonneg _

private lemma cdhA_le (z : Θ × Θ) : cdhA z ≤ 1 := by
  unfold cdhA
  rw [cd_gam_eq]
  exact cd_norm_G_le_one _

private lemma cdh_fin : IsFiniteMeasure (volume.restrict Kbox) :=
  ⟨by rw [Measure.restrict_apply_univ, cd_volume_Kbox]; exact ENNReal.ofReal_lt_top⟩

private lemma cdh_ov_eq (m : ℕ) :
    ovMom m = ((volume Kbox).toReal)⁻¹ ^ 2 * ∫ z, cdhA z ^ (2 * m) ∂(volume.restrict Kbox).prod (volume.restrict Kbox) := by
  have := cdh_fin
  unfold ovMom
  congr 1
  rw [integral_prod]
  · rfl
  · refine Integrable.of_bound (C := 1) ((cdhA_cont.pow _).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (pow_nonneg (cdhA_nn z) _)]
    exact pow_le_one₀ (cdhA_nn z) (cdhA_le z)

theorem cd_ovMom_nonneg (m : ℕ) : 0 ≤ ovMom m := by
  unfold ovMom
  refine mul_nonneg (by positivity) ?_
  refine integral_nonneg fun θ => ?_
  exact integral_nonneg fun θ' => by positivity

theorem cd_ovMom_holder (m : ℕ) (hm2 : 2 ≤ m) (hm9 : m ≤ 9) :
    ovMom m ≤ ovMom 1 ^ ((10 - (m : ℝ)) / 9) * ovMom 10 ^ (((m : ℝ) - 1) / 9) := by
  have := cdh_fin
  set ν : Measure (Θ × Θ) := (volume.restrict Kbox).prod (volume.restrict Kbox) with hν
  set c : ℝ := ((volume Kbox).toReal)⁻¹ ^ 2 with hc
  have hc0 : 0 < c := by
    have := cd_volume_Kbox_pos
    positivity
  set w : ℝ := ((m : ℝ) - 1) / 9 with hw
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm9' : (m : ℝ) ≤ 9 := by exact_mod_cast hm9
  have hw0 : 0 < w := by rw [hw]; linarith
  have hw1 : w < 1 := by rw [hw]; linarith
  have h1w : 0 < 1 - w := by linarith
  have hexp : (10 - (m : ℝ)) / 9 = 1 - w := by rw [hw]; ring
  rw [hexp, cdh_ov_eq m, cdh_ov_eq 1, cdh_ov_eq 10, ← hc]
  have hPQ : Real.HolderConjugate (1 / (1 - w)) (1 / w) := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · rw [lt_div_iff₀ h1w]; linarith
    · rw [one_div, one_div, inv_inv, inv_inv]; ring
  set f : Θ × Θ → ℝ := fun z => cdhA z ^ (2 * (1 - w)) with hf
  set g : Θ × Θ → ℝ := fun z => cdhA z ^ (20 * w) with hg
  have hfc : Continuous f := cdhA_cont.rpow_const fun _ => Or.inr (by positivity)
  have hgc : Continuous g := cdhA_cont.rpow_const fun _ => Or.inr (by positivity)
  have hfb : ∀ z, f z ≤ 1 := fun z => Real.rpow_le_one (cdhA_nn z) (cdhA_le z) (by positivity)
  have hgb : ∀ z, g z ≤ 1 := fun z => Real.rpow_le_one (cdhA_nn z) (cdhA_le z) (by positivity)
  have hf0 : ∀ z, 0 ≤ f z := fun z => Real.rpow_nonneg (cdhA_nn z) _
  have hg0 : ∀ z, 0 ≤ g z := fun z => Real.rpow_nonneg (cdhA_nn z) _
  have hfL : MemLp f (ENNReal.ofReal (1 / (1 - w))) ν :=
    MemLp.of_bound hfc.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hf0 z)]; exact hfb z)
  have hgL : MemLp g (ENNReal.ofReal (1 / w)) ν :=
    MemLp.of_bound hgc.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hg0 z)]; exact hgb z)
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hPQ (Filter.Eventually.of_forall hf0)
    (Filter.Eventually.of_forall hg0) hfL hgL
  have e1 : ∀ z, f z ^ (1 / (1 - w)) = cdhA z ^ (2 * 1) := by
    intro z
    simp only [hf]
    rw [← Real.rpow_mul (cdhA_nn z)]
    have : 2 * (1 - w) * (1 / (1 - w)) = ((2 * 1 : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [this, Real.rpow_natCast]
  have e2 : ∀ z, g z ^ (1 / w) = cdhA z ^ (2 * 10) := by
    intro z
    simp only [hg]
    rw [← Real.rpow_mul (cdhA_nn z)]
    have : 20 * w * (1 / w) = ((2 * 10 : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [this, Real.rpow_natCast]
  have e3 : ∀ z, f z * g z = cdhA z ^ (2 * m) := by
    intro z
    simp only [hf, hg]
    rw [← Real.rpow_add' (cdhA_nn z)]
    · have : 2 * (1 - w) + 20 * w = ((2 * m : ℕ) : ℝ) := by
        rw [hw]; push_cast; ring
      rw [this, Real.rpow_natCast]
    · have : 2 * (1 - w) + 20 * w = 2 + 18 * w := by ring
      rw [this]; positivity
  simp only [e1, e2, e3, one_div_one_div] at hH
  have hI1 : 0 ≤ ∫ z, cdhA z ^ (2 * 1) ∂ν := integral_nonneg fun z => pow_nonneg (cdhA_nn z) _
  have hI10 : 0 ≤ ∫ z, cdhA z ^ (2 * 10) ∂ν := integral_nonneg fun z => pow_nonneg (cdhA_nn z) _
  rw [Real.mul_rpow hc0.le hI1, Real.mul_rpow hc0.le hI10]
  have hcc : c = c ^ (1 - w) * c ^ w := by
    rw [← Real.rpow_add hc0]; simp
  calc c * ∫ z, cdhA z ^ (2 * m) ∂ν
      ≤ (c ^ (1 - w) * c ^ w) * ((∫ z, cdhA z ^ (2 * 1) ∂ν) ^ (1 - w) *
          (∫ z, cdhA z ^ (2 * 10) ∂ν) ^ w) := by
        rw [← hcc]
        exact mul_le_mul_of_nonneg_left hH hc0.le
    _ = _ := by ring

end GwPaper.Cr
