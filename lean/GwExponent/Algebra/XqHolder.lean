-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqScalar
import GwExponent.Stability.QuadMGF
import GwExponent.Stability.ConvexSep

/-!
# Part Xq: Hölder against the chi-square likelihood bound (package `XqHolder`)

Source: `CROSSCORR.md` Thm CC Step 2. For `0 ≤ G ≤ 1` measurable on `β → ℝ`,
`L̃(w) = ∏ᵢ exp(mᵢ²wᵢ²/2 - mᵢ²/2)`, `λ > 1` with `λ mᵢ² < 1`:
  `E₀[G L̃] ≤ (E₀ G)^{1 - 1/λ} (E₀ L̃^λ)^{1/λ} ≤ (E₀ G)^{1-1/λ} exp(∑ λ mᵢ⁴ / (4 (1 - λ mᵢ²)))`.

Proof plan.
* `xq_chi_moment`: `L̃^λ = ∏ᵢ exp(cᵢ wᵢ² - aᵢ)`, `cᵢ = λmᵢ²/2 < 1/2`, `aᵢ = λmᵢ²/2`;
  `integral_fintype_prod_eq_prod` and `QuadMGF.gauss_mgf1 cᵢ aᵢ` give
  `∫ L̃^λ = ∏ᵢ exp(-(λmᵢ²/2 + ½ log(1 - λmᵢ²)))`. Then `(·)^{1/λ}` (`Real.exp_sum`, `Real.rpow_def_of_pos` or
  `Real.exp_mul`) and per term `(1/λ) · ½ (-xᵢ - log(1 - xᵢ)) ≤ (1/λ) xᵢ²/(4(1 - xᵢ)) = λ mᵢ⁴/(4(1 - λmᵢ²))`
  with `xᵢ = λ mᵢ²` (`xq_neg_log_le`).
* `xq_holder_chi`: `ENNReal.lintegral_mul_le_Lp_mul_Lq (gNull β) (Real.HolderConjugate p λ)` with
  `p = λ/(λ-1)` (`Real.HolderConjugate` from `1/p + 1/λ = 1`), `f = ofReal ∘ G`, `g = ofReal ∘ L̃`.
  `ofReal (G w) ^ p ≤ ofReal (G w)` (`G ∈ [0,1]`, `p ≥ 1`: `Real.rpow_le_self_of_le_one`-style, through
  `ENNReal.ofReal_rpow_of_nonneg`); `∫⁻ ofReal G = ofReal (∫ G)` (`ofReal_integral_eq_lintegral_ofReal`, `G` bounded
  measurable hence integrable on a probability measure); `(ofReal ∫G)^{1/p} = ofReal ((∫G)^{1 - 1/λ})`.
  `(ofReal L̃)^λ = ofReal (L̃^λ)`, `∫⁻ ofReal (L̃^λ) = ofReal (∫ L̃^λ)` (integrable: `Integrable.fintype_prod`
  with `ConvexSep.gauss1_exp_sq_int` times a constant), then `xq_chi_moment`; combine with `ENNReal.ofReal_mul`
  and `ENNReal.ofReal_rpow_of_nonneg`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GwExponent.Algebra

variable {β : Type*} [Fintype β]

/-- `L̃^λ` factorises as a product of one-dimensional penalised Gaussian exponentials. -/
private lemma xq_chi_pow (m : β → ℝ) (lam : ℝ) (w : β → ℝ) :
    (∏ i, Real.exp (m i ^ 2 * w i ^ 2 / 2 - m i ^ 2 / 2)) ^ lam =
      ∏ i, Real.exp ((lam * m i ^ 2 / 2) * w i ^ 2 - lam * m i ^ 2 / 2) := by
  rw [← Real.exp_sum, ← Real.exp_mul, ← Real.exp_sum]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The `λ`-th moment of the chi-square likelihood bound, as a product. -/
private lemma xq_chi_int (m : β → ℝ) {lam : ℝ} (hm : ∀ i, lam * m i ^ 2 < 1) :
    ∫ w, (∏ i, Real.exp (m i ^ 2 * w i ^ 2 / 2 - m i ^ 2 / 2)) ^ lam ∂(gNull β) =
      ∏ i, Real.exp (-(lam * m i ^ 2 / 2 + (1 / 2) * Real.log (1 - lam * m i ^ 2))) := by
  simp_rw [xq_chi_pow]
  unfold gNull
  rw [integral_fintype_prod_eq_prod
    (fun i (z : ℝ) => Real.exp ((lam * m i ^ 2 / 2) * z ^ 2 - lam * m i ^ 2 / 2))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := QuadMGF.gauss_mgf1 (lam * m i ^ 2 / 2) (lam * m i ^ 2 / 2) (by linarith [hm i])
  rw [h, show 1 - 2 * (lam * m i ^ 2 / 2) = 1 - lam * m i ^ 2 by ring]

theorem xq_chi_moment (m : β → ℝ) {lam : ℝ} (hlam : 1 < lam) (hm : ∀ i, lam * m i ^ 2 < 1) :
    (∫ w, (∏ i, Real.exp (m i ^ 2 * w i ^ 2 / 2 - m i ^ 2 / 2)) ^ lam ∂(gNull β)) ^ (1 / lam) ≤
      Real.exp (∑ i, lam * m i ^ 4 / (4 * (1 - lam * m i ^ 2))) := by
  rw [xq_chi_int m hm, ← Real.exp_sum, ← Real.exp_mul]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hl : 0 < lam := by linarith
  have hx0 : 0 ≤ lam * m i ^ 2 := by positivity
  have hx1 := hm i
  have h := xq_neg_log_le hx0 hx1
  have h1 : 0 < 1 - lam * m i ^ 2 := by linarith
  have key : -(lam * m i ^ 2 / 2 + 1 / 2 * Real.log (1 - lam * m i ^ 2)) * (1 / lam) =
      (1 / (2 * lam)) * (-(lam * m i ^ 2) - Real.log (1 - lam * m i ^ 2)) := by
    field_simp
    ring
  rw [key]
  calc (1 / (2 * lam)) * (-(lam * m i ^ 2) - Real.log (1 - lam * m i ^ 2))
      ≤ (1 / (2 * lam)) * ((lam * m i ^ 2) ^ 2 / (2 * (1 - lam * m i ^ 2))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = lam * m i ^ 4 / (4 * (1 - lam * m i ^ 2)) := by
        field_simp
        ring

private instance xq_gNull_isProb : IsProbabilityMeasure (gNull β) := by
  unfold gNull; infer_instance

/-- Integrability of `L̃^λ` under the Gaussian null. -/
private lemma xq_chi_integrable (m : β → ℝ) {lam : ℝ} (hm : ∀ i, lam * m i ^ 2 < 1) :
    Integrable (fun w => (∏ i, Real.exp (m i ^ 2 * w i ^ 2 / 2 - m i ^ 2 / 2)) ^ lam) (gNull β) := by
  simp_rw [xq_chi_pow]
  unfold gNull
  refine Integrable.fintype_prod (f := fun i (z : ℝ) =>
    Real.exp ((lam * m i ^ 2 / 2) * z ^ 2 - lam * m i ^ 2 / 2))
    (μ := fun _ => gaussianReal 0 1) fun i => ?_
  have h := (ConvexSep.gauss1_exp_sq_int (c := lam * m i ^ 2 / 2) (by linarith [hm i])).mul_const
    (Real.exp (-(lam * m i ^ 2 / 2)))
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [← Real.exp_add]
  congr 1

theorem xq_holder_chi (G : (β → ℝ) → ℝ) (hG : Measurable G) (hG0 : ∀ z, 0 ≤ G z) (hG1 : ∀ z, G z ≤ 1)
    (m : β → ℝ) {lam : ℝ} (hlam : 1 < lam) (hm : ∀ i, lam * m i ^ 2 < 1) :
    ∫⁻ w, ENNReal.ofReal (G w) *
        ENNReal.ofReal (∏ i, Real.exp (m i ^ 2 * w i ^ 2 / 2 - m i ^ 2 / 2)) ∂(gNull β) ≤
      ENNReal.ofReal ((∫ w, G w ∂(gNull β)) ^ (1 - 1 / lam) *
        Real.exp (∑ i, lam * m i ^ 4 / (4 * (1 - lam * m i ^ 2)))) := by
  set L : (β → ℝ) → ℝ := fun w => ∏ i, Real.exp (m i ^ 2 * w i ^ 2 / 2 - m i ^ 2 / 2) with hL
  have hL0 : ∀ w, 0 ≤ L w := fun w => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  have hLm : Measurable L := by simp only [hL]; fun_prop
  have hpq : (Real.conjExponent lam).HolderConjugate lam :=
    (Real.HolderConjugate.conjExponent hlam).symm
  set p := Real.conjExponent lam with hp
  have hp1 : 1 ≤ p := hpq.lt.le
  have hGint : Integrable G (gNull β) :=
    Integrable.of_bound hG.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG0 z)]; exact hG1 z)
  have hmeasf : Measurable fun w => ENNReal.ofReal (G w) := ENNReal.measurable_ofReal.comp hG
  have hmeasg : Measurable fun w => ENNReal.ofReal (L w) := ENNReal.measurable_ofReal.comp hLm
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (gNull β) hpq hmeasf.aemeasurable hmeasg.aemeasurable
  -- the `G` factor
  have hF : ∫⁻ w, ENNReal.ofReal (G w) ^ p ∂(gNull β) ≤ ENNReal.ofReal (∫ w, G w ∂(gNull β)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hGint (Filter.Eventually.of_forall hG0)]
    refine lintegral_mono fun w => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hG0 w) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_le_one (hG0 w) (hG1 w) hp1)
  have hF' : (∫⁻ w, ENNReal.ofReal (G w) ^ p ∂(gNull β)) ^ (1 / p) ≤
      ENNReal.ofReal ((∫ w, G w ∂(gNull β)) ^ (1 - 1 / lam)) := by
    have h1p : 1 / p = 1 - 1 / lam := by
      have := hpq.inv_add_inv_eq_one
      simp only [one_div]; linarith
    calc (∫⁻ w, ENNReal.ofReal (G w) ^ p ∂(gNull β)) ^ (1 / p)
        ≤ (ENNReal.ofReal (∫ w, G w ∂(gNull β))) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hF hpq.one_div_nonneg
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hG0) hpq.one_div_nonneg, h1p]
  -- the `L` factor
  have hLint := xq_chi_integrable m hm
  have hlam0 : 0 < lam := by linarith
  have hGL : (∫⁻ w, ENNReal.ofReal (L w) ^ lam ∂(gNull β)) ^ (1 / lam) ≤
      ENNReal.ofReal (Real.exp (∑ i, lam * m i ^ 4 / (4 * (1 - lam * m i ^ 2)))) := by
    have : ∫⁻ w, ENNReal.ofReal (L w) ^ lam ∂(gNull β) =
        ENNReal.ofReal (∫ w, (L w) ^ lam ∂(gNull β)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hLint
        (Filter.Eventually.of_forall fun w => Real.rpow_nonneg (hL0 w) _)]
      exact lintegral_congr fun w => ENNReal.ofReal_rpow_of_nonneg (hL0 w) hlam0.le
    rw [this, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun w => Real.rpow_nonneg (hL0 w) _)
      (by positivity)]
    exact ENNReal.ofReal_le_ofReal (xq_chi_moment m hlam hm)
  calc ∫⁻ w, ENNReal.ofReal (G w) * ENNReal.ofReal (L w) ∂(gNull β)
      ≤ _ := hH
    _ ≤ ENNReal.ofReal ((∫ w, G w ∂(gNull β)) ^ (1 - 1 / lam)) *
          ENNReal.ofReal (Real.exp (∑ i, lam * m i ^ 4 / (4 * (1 - lam * m i ^ 2)))) :=
        mul_le_mul' hF' hGL
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg hG0) _)]

end GwExponent.Algebra
