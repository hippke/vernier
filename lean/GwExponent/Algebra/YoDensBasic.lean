-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoClipKer

/-!
# The two product densities: positivity, integrability, total mass (package `YoDensBasic`, part Yo)

Statements (`P = simDens L μ = ∏ⱼ (1 + μⱼ clip(yⱼ))`, `Q = gDens μ = ∏ⱼ exp(μⱼ yⱼ - μⱼ²/2)`, under `N(0, I)`):
* `P > 0` when `|μⱼ| L ≤ 1/2` for all `j`; `P` measurable, integrable, `∫ P = 1` (any `μ`, `L ≥ 0`);
* `Q > 0`, measurable, integrable, `∫ Q = 1`;
* `Q²/P = ∏ⱼ qⱼ²/pⱼ` pointwise; `Q²/P` integrable when `|μⱼ| L ≤ 1/2`.

Proof plan.
* Positivity: `Finset.prod_pos` with `one_add_clip_ge_half` (`1/2 > 0`); `Real.exp_pos`.
* Measurability: `Finset.measurable_prod` with `measurable_pi_apply`, `measurable_clipL`, `fun_prop`.
* Integrability and mass: `Integrable.fintype_prod` (`MeasureTheory.Integrable.fintype_prod`, `gNull ι` is
  `Measure.pi (fun _ => gaussianReal 0 1)`) with `yo_integrable_one_add_clip`, `yo_integrable_exp`;
  `integral_fintype_prod_eq_prod` with `yo_integral_one_add_clip`, `yo_gauss_int_q`; `Finset.prod_const_one`.
* `yo_ratio_prod`: `unfold gDens simDens`; `← Finset.prod_pow`, `← Finset.prod_div_distrib`.
* `yo_ratio_integrable`: rewrite with `yo_ratio_prod`, `Integrable.fintype_prod`; per coordinate
  `qⱼ²/pⱼ ≤ 2 qⱼ²` (`div_le_iff₀`, `one_add_clip_ge_half`), `qⱼ² = exp(2μⱼ t - μⱼ²)` integrable
  (`yo_integrable_exp`, `← Real.exp_natCast_mul`/`sq`, `← Real.exp_add`), `Integrable.mono'` with measurability by
  `fun_prop`/`Measurable.div`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

/-- Coordinatewise ratio `q²/p` is bounded by `2 q²`. -/
private lemma yo_coord_ratio_le {L : ℝ} (hL : 0 ≤ L) {a : ℝ} (ha : |a| * L ≤ 1 / 2) (t : ℝ) :
    |Real.exp (a * t - a ^ 2 / 2) ^ 2 / (1 + a * clipL L t)| ≤ 2 * Real.exp (2 * a * t + (-(a ^ 2))) := by
  have hp := one_add_clip_ge_half hL ha t
  have hq : Real.exp (a * t - a ^ 2 / 2) ^ 2 = Real.exp (2 * a * t + (-(a ^ 2))) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hq, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith))]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.exp_pos (2 * a * t + (-(a ^ 2)))]

theorem yo_simDens_pos {L : ℝ} (hL : 0 ≤ L) {μ : ι → ℝ} (hμ : ∀ j, |μ j| * L ≤ 1 / 2) (y : ι → ℝ) :
    0 < simDens L μ y := by
  unfold simDens
  exact Finset.prod_pos fun j _ => by linarith [one_add_clip_ge_half hL (hμ j) (y j)]

theorem yo_gDens_pos (μ y : ι → ℝ) : 0 < gDens μ y := by
  unfold gDens
  exact Finset.prod_pos fun j _ => Real.exp_pos _

theorem yo_measurable_simDens (L : ℝ) (μ : ι → ℝ) : Measurable (simDens L μ) := by
  unfold simDens
  refine Finset.measurable_prod _ fun j _ => ?_
  exact measurable_const.add (measurable_const.mul ((measurable_clipL L).comp (measurable_pi_apply j)))

theorem yo_measurable_gDens (μ : ι → ℝ) : Measurable (gDens μ) := by
  unfold gDens
  refine Finset.measurable_prod _ fun j _ => ?_
  exact Real.measurable_exp.comp
    ((measurable_const.mul (measurable_pi_apply j)).sub measurable_const)

theorem yo_integrable_simDens {L : ℝ} (hL : 0 ≤ L) (μ : ι → ℝ) : Integrable (simDens L μ) (gNull ι) := by
  unfold simDens gNull
  exact Integrable.fintype_prod (f := fun j t => 1 + μ j * clipL L t)
    fun j => yo_integrable_one_add_clip L (μ j) hL

theorem yo_integral_simDens {L : ℝ} (hL : 0 ≤ L) (μ : ι → ℝ) : ∫ y, simDens L μ y ∂(gNull ι) = 1 := by
  unfold simDens gNull
  rw [integral_fintype_prod_eq_prod (f := fun j t => 1 + μ j * clipL L t)]
  simp [yo_integral_one_add_clip _ _ hL]

theorem yo_integrable_gDens (μ : ι → ℝ) : Integrable (gDens μ) (gNull ι) := by
  unfold gDens gNull
  refine Integrable.fintype_prod (f := fun j t => Real.exp (μ j * t - μ j ^ 2 / 2)) fun j => ?_
  simpa [sub_eq_add_neg] using yo_integrable_exp (μ j) (-(μ j ^ 2 / 2))

theorem yo_integral_gDens (μ : ι → ℝ) : ∫ y, gDens μ y ∂(gNull ι) = 1 := by
  unfold gDens gNull
  rw [integral_fintype_prod_eq_prod (f := fun j t => Real.exp (μ j * t - μ j ^ 2 / 2))]
  simp [yo_gauss_int_q]

theorem yo_ratio_prod (L : ℝ) (μ y : ι → ℝ) :
    gDens μ y ^ 2 / simDens L μ y =
      ∏ j, Real.exp (μ j * y j - μ j ^ 2 / 2) ^ 2 / (1 + μ j * clipL L (y j)) := by
  unfold gDens simDens
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]

theorem yo_ratio_integrable {L : ℝ} (hL : 0 ≤ L) {μ : ι → ℝ} (hμ : ∀ j, |μ j| * L ≤ 1 / 2) :
    Integrable (fun y => gDens μ y ^ 2 / simDens L μ y) (gNull ι) := by
  simp_rw [yo_ratio_prod]
  unfold gNull
  refine Integrable.fintype_prod
    (f := fun j t => Real.exp (μ j * t - μ j ^ 2 / 2) ^ 2 / (1 + μ j * clipL L t)) fun j => ?_
  have hm : Measurable fun t : ℝ => Real.exp (μ j * t - μ j ^ 2 / 2) ^ 2 / (1 + μ j * clipL L t) :=
    (by fun_prop : Measurable fun t : ℝ => Real.exp (μ j * t - μ j ^ 2 / 2) ^ 2).div
      (measurable_const.add (measurable_const.mul (measurable_clipL L)))
  exact Integrable.mono' ((yo_integrable_exp (2 * μ j) (-(μ j ^ 2))).const_mul 2) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]; exact yo_coord_ratio_le hL (hμ j) t)

end GwExponent.Algebra
