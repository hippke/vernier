-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaKvol
import GwQ9.Radial

/-!
# Ca: the isotropic likelihood ratio `ℓ_λ` is integrable, continuous and radial

**Plan.**
* `ca_iso_integrable`: `|Σ unitDir z i y i| ≤ Σ |y i|` (`|unitDir z i| ≤ 1`), so the integrand is bounded by
  `exp(√λ Σ|y i|)`; bounded measurable on a probability space (`Integrable.of_bound`/`integrable_of_le_of_le`).
* `ca_iso_cont`: `continuous_of_dominated` (bound `exp(√λ (Σ|y₀ i| + 1))` near `y₀`; continuity of the integrand in
  `y` for each `z`).
* `ca_iso_radial`: if `twoF y = twoF y'`, the Householder reflection `R = GwQ9.refl (y - y')` maps `y` to `y'`
  (`GwQ9.refl_map`, `nsq = twoF`), preserves `eta4` (`GwQ9.gaussC_map_refl`, `gaussC 4 = eta4` by `rfl`),
  commutes with `unitDir` (`GwQ9.nsq_refl`, `GwQ9.refl_smul`) and is self-adjoint (`GwQ9.dot_refl`): substitute
  `z = R z'` (`integral_map`). About 120 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma caisorad_unitDir_abs_le (z : V4) (i : Fin 4) : |unitDir z i| ≤ 1 := by
  unfold unitDir
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  by_cases h : twoF z = 0
  · simp [h]
  · have hpos : 0 < twoF z := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg (z j)) (Ne.symm h)
    have hs : 0 < Real.sqrt (twoF z) := Real.sqrt_pos.2 hpos
    have hzi : |z i| ≤ Real.sqrt (twoF z) := by
      apply Real.abs_le_sqrt
      unfold twoF
      exact Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg (z j))
        (Finset.mem_univ i)
    rw [abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs]
    simpa using hzi

private lemma caisorad_unitDir_meas : Measurable (unitDir : V4 → V4) := by
  unfold unitDir twoF
  fun_prop

private lemma caisorad_sum_abs_le (z y : V4) :
    |∑ i, unitDir z i * y i| ≤ ∑ i, |y i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  calc |unitDir z i| * |y i| ≤ 1 * |y i| :=
        mul_le_mul_of_nonneg_right (caisorad_unitDir_abs_le z i) (abs_nonneg _)
    _ = |y i| := one_mul _

private lemma caisorad_meas (lam : ℝ) (y : V4) :
    Measurable (fun z => Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2)) := by
  have h : ∀ i, Measurable fun z : V4 => unitDir z i := fun i =>
    (measurable_pi_apply i).comp caisorad_unitDir_meas
  fun_prop

private lemma caisorad_bound (lam : ℝ) (y : V4) (z : V4) :
    ‖Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2)‖ ≤
      Real.exp (Real.sqrt lam * ∑ i, |y i| - lam / 2) := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  have h1 := caisorad_sum_abs_le z y
  have h2 := Real.sqrt_nonneg lam
  have := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h1) h2
  linarith

theorem ca_iso_integrable (lam : ℝ) (y : V4) :
    Integrable (fun z => Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2)) eta4 := by
  have := ca_eta4_prob
  exact Integrable.of_bound (caisorad_meas lam y).aestronglyMeasurable _
    (Filter.Eventually.of_forall (caisorad_bound lam y))

theorem ca_iso_cont (lam : ℝ) :
    Continuous (fun y : V4 => ∫ z, Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2) ∂eta4) := by
  have := ca_eta4_prob
  rw [continuous_iff_continuousAt]
  intro y0
  refine continuousAt_of_dominated (bound := fun _ => Real.exp (Real.sqrt lam * (∑ i, |y0 i| + 4) - lam / 2))
    (Filter.Eventually.of_forall fun y => (caisorad_meas lam y).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · have hnhds : {y : V4 | dist y y0 < 1} ∈ 𝓝 y0 := Metric.ball_mem_nhds y0 one_pos
    filter_upwards [hnhds] with y hy
    refine Filter.Eventually.of_forall fun z => ?_
    refine (caisorad_bound lam y z).trans (Real.exp_le_exp.2 ?_)
    have hle : ∑ i, |y i| ≤ ∑ i, |y0 i| + 4 := by
      have : ∀ i, |y i| ≤ |y0 i| + 1 := by
        intro i
        have := (dist_le_pi_dist y y0 i)
        rw [Real.dist_eq] at this
        have h2 : |y i - y0 i| < 1 := lt_of_le_of_lt this hy
        have := abs_sub_abs_le_abs_sub (y i) (y0 i)
        linarith
      calc ∑ i, |y i| ≤ ∑ i, (|y0 i| + 1) := Finset.sum_le_sum fun i _ => this i
        _ = ∑ i, |y0 i| + 4 := by simp [Finset.sum_add_distrib]
    have := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg lam)
    linarith
  · refine Filter.Eventually.of_forall fun z => ?_
    have h : Continuous fun y : V4 => ∑ i, unitDir z i * y i :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    exact (Real.continuous_exp.comp ((continuous_const.mul h).sub continuous_const)).continuousAt

theorem ca_iso_radial (lam : ℝ) {y y' : V4} (h : twoF y = twoF y') :
    ∫ z, Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2) ∂eta4 =
      ∫ z, Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y' i - lam / 2) ∂eta4 := by
  have hR : (GwQ9.refl (y - y')) y = y' := GwQ9.refl_map (a := y) (b := y') h
  have hmap : eta4.map (GwQ9.refl (y - y')) = eta4 := GwQ9.gaussC_map_refl (D := 4) (y - y')
  have hint : ∫ z, Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2) ∂eta4 =
      ∫ z, Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2) ∂(eta4.map (GwQ9.refl (y - y'))) := by
    rw [hmap]
  rw [hint, integral_map (GwQ9.measurable_refl _).aemeasurable
    (caisorad_meas lam y).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  congr 3
  have hu : unitDir (GwQ9.refl (y - y') z) = GwQ9.refl (y - y') (unitDir z) := by
    unfold unitDir
    have : twoF (GwQ9.refl (y - y') z) = twoF z := GwQ9.nsq_refl _ _
    rw [this, GwQ9.refl_smul]
  rw [hu]
  have := GwQ9.dot_refl (y - y') (unitDir z) y
  rw [hR] at this
  -- this : dot (refl (unitDir z)) y = dot (unitDir z) y'
  have e1 : ∑ i, GwQ9.refl (y - y') (unitDir z) i * y i = GwQ9.dot (GwQ9.refl (y - y') (unitDir z)) y := rfl
  have e2 : ∑ i, unitDir z i * y' i = GwQ9.dot (unitDir z) y' := rfl
  rw [e1, e2, this]

end GwPaper.Cr
