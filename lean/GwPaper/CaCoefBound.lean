-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaCoefIBP

/-!
# Ca: `|caCoef θ n| ≤ C_R / (1 + n²)` locally uniformly; coefficient vectors are dominated by `caWeight`

**Plan.**
* `ca_coef_bound`: `caE1`, `caE2` are continuous in `(θ, t)` (CaGam), hence bounded by `B` on
  `closedBall 0 R ×ˢ Icc (-T/2) (T/2)` (`IsCompact.exists_bound_of_continuousOn`). For `n ≠ 0`, `ca_coef_ibp` and
  `intervalIntegral.norm_integral_le_of_norm_le_const` give `|caCoef θ n| ≤ (T/(πn))²/T · (2B + T B)`;
  `1/n² ≤ 2/(1+n²)` for `|n| ≥ 1`. For `n = 0`: `|caCoef θ 0| ≤ 1` (`ca_coef_cos`, `|caE| = 1`,
  `Complex.norm_exp_ofReal_mul_I`). Take `C = max 2 ((T/π)²/T (2B + TB) · 2)`.
* `ca_W_bound`: `|re z|, |im z| ≤ ‖z‖` (`Complex.abs_re_le_norm`), `fin_cases` on the four cases of `caW`.
* `ca_weight_nonneg`, `ca_weight_summable`: `Summable (fun n : ℤ => 1/(1+n²))`
  (`summable_one_div_int_add_rpow`-type or comparison with `1/n²`: `Real.summable_one_div_int_pow`), times the
  finite factor `Fin 4` (`Summable.prod`/`summable_prod_of_nonneg` or `Finite` sum: `Summable.comp_injective`,
  `tsum_prod'`). About 120 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma caCoefBound_T : 0 < Tspan := by unfold Tspan; norm_num

private lemma caCoefBound_normE (θ : Θ) (t : ℝ) : ‖caE θ t‖ = 1 := by
  unfold caE
  rw [Complex.norm_exp]
  simp

theorem ca_coef_bound (R : ℝ) : ∃ C : ℝ, ∀ θ : Θ, ‖θ‖ ≤ R → ∀ n : ℤ, ‖caCoef θ n‖ ≤ C / (1 + (n : ℝ) ^ 2) := by
  have hT := caCoefBound_T
  have hK : IsCompact (Metric.closedBall (0 : Θ) R ×ˢ Icc (-(Tspan / 2)) (Tspan / 2)) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn (f := Function.uncurry caE1)
    (ca_caE1_contDiff 0).continuous.continuousOn
  obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn (f := Function.uncurry caE2)
    (ca_caE2_contDiff 0).continuous.continuousOn
  set A : ℝ := Tspan / π ^ 2 * (2 * max B1 0 + max B2 0 * Tspan) with hA
  have hA0 : 0 ≤ A := by
    rw [hA]; positivity
  refine ⟨max 2 (2 * A), fun θ hθ n => ?_⟩
  have hθ' : θ ∈ Metric.closedBall (0 : Θ) R := by simpa using hθ
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hpos : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by linarith
  rw [le_div_iff₀ hpos]
  by_cases hn : n = 0
  · subst hn
    rw [ca_coef_cos θ 0]
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, Complex.ofReal_one, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    have : ‖∫ t in (-(Tspan / 2))..(Tspan / 2), caE θ t‖ ≤ 1 * |Tspan / 2 - -(Tspan / 2)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x _
      exact (caCoefBound_normE θ x).le
    have h2 : |Tspan / 2 - -(Tspan / 2)| = Tspan := by
      rw [abs_of_pos (by linarith)]; ring
    rw [h2] at this
    have : Tspan⁻¹ * ‖∫ t in (-(Tspan / 2))..(Tspan / 2), caE θ t‖ ≤ 1 := by
      calc _ ≤ Tspan⁻¹ * (1 * Tspan) := by gcongr
        _ = 1 := by field_simp
    calc _ ≤ 1 := this
      _ ≤ _ := by linarith [le_max_left 2 (2 * A)]
  · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ n ^ 2 := by
        have := Int.one_le_abs hn
        nlinarith [sq_abs n]
      exact_mod_cast this
    rw [ca_coef_ibp θ hn]
    set κ : ℝ := (Tspan / (π * n)) ^ 2 / Tspan with hκ
    have hκ0 : 0 ≤ κ := by positivity
    have hκn : κ * (n : ℝ) ^ 2 = Tspan / π ^ 2 := by
      rw [hκ]; field_simp
    have hE1 : ∀ t ∈ Icc (-(Tspan / 2)) (Tspan / 2), ‖caE1 θ t‖ ≤ max B1 0 := fun t ht =>
      (hB1 (θ, t) ⟨hθ', ht⟩).trans (le_max_left _ _)
    have hE2 : ∀ t ∈ Icc (-(Tspan / 2)) (Tspan / 2), ‖caE2 θ t‖ ≤ max B2 0 := fun t ht =>
      (hB2 (θ, t) ⟨hθ', ht⟩).trans (le_max_left _ _)
    have hcos1 : ‖(((Real.cos (π * n) : ℝ) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have hb1 : ‖((Real.cos (π * n) : ℝ) : ℂ) * caE1 θ (Tspan / 2) - caE1 θ (-(Tspan / 2))‖ ≤ 2 * max B1 0 := by
      have e1 := hE1 (Tspan / 2) ⟨by linarith, le_refl _⟩
      have e2 := hE1 (-(Tspan / 2)) ⟨le_refl _, by linarith⟩
      calc _ ≤ ‖((Real.cos (π * n) : ℝ) : ℂ) * caE1 θ (Tspan / 2)‖ + ‖caE1 θ (-(Tspan / 2))‖ := norm_sub_le _ _
        _ ≤ 1 * max B1 0 + max B1 0 := by
          rw [norm_mul]
          gcongr
        _ = _ := by ring
    have hb2 : ‖∫ t in (-(Tspan / 2))..(Tspan / 2), caE2 θ t * ((Real.cos (π * n * (t + Tspan / 2) / Tspan) : ℝ) : ℂ)‖
        ≤ max B2 0 * Tspan := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(Tspan / 2)) (b := Tspan / 2)
        (f := fun t => caE2 θ t * ((Real.cos (π * n * (t + Tspan / 2) / Tspan) : ℝ) : ℂ)) (C := max B2 0) (by
          intro x hx
          rw [uIoc_of_le (by linarith)] at hx
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc _ ≤ max B2 0 * 1 := by
                gcongr
                · exact hE2 x ⟨hx.1.le, hx.2⟩
                · exact Real.abs_cos_le_one _
            _ = _ := mul_one _)
      have h2 : |Tspan / 2 - -(Tspan / 2)| = Tspan := by
        rw [abs_of_pos (by linarith)]; ring
      rwa [h2] at this
    have hκC : ‖(κ : ℂ)‖ = κ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ0]
    have hnorm : ‖(κ : ℂ) * (((Real.cos (π * n) : ℝ) : ℂ) * caE1 θ (Tspan / 2) - caE1 θ (-(Tspan / 2))) -
        (κ : ℂ) * ∫ t in (-(Tspan / 2))..(Tspan / 2), caE2 θ t * ((Real.cos (π * n * (t + Tspan / 2) / Tspan) : ℝ) : ℂ)‖
        ≤ κ * (2 * max B1 0 + max B2 0 * Tspan) := by
      calc _ ≤ ‖(κ : ℂ) * (((Real.cos (π * n) : ℝ) : ℂ) * caE1 θ (Tspan / 2) - caE1 θ (-(Tspan / 2)))‖ +
          ‖(κ : ℂ) * ∫ t in (-(Tspan / 2))..(Tspan / 2), caE2 θ t * ((Real.cos (π * n * (t + Tspan / 2) / Tspan) : ℝ) : ℂ)‖ :=
            norm_sub_le _ _
        _ ≤ κ * (2 * max B1 0) + κ * (max B2 0 * Tspan) := by
          rw [norm_mul, norm_mul, hκC]
          gcongr
        _ = _ := by ring
    have hkey : κ * (2 * max B1 0 + max B2 0 * Tspan) * (1 + (n : ℝ) ^ 2) ≤ 2 * A := by
      have h1 : 1 + (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by linarith
      have hX : 0 ≤ 2 * max B1 0 + max B2 0 * Tspan := by positivity
      calc _ ≤ κ * (2 * max B1 0 + max B2 0 * Tspan) * (2 * (n : ℝ) ^ 2) := by gcongr
        _ = 2 * ((κ * (n : ℝ) ^ 2) * (2 * max B1 0 + max B2 0 * Tspan)) := by ring
        _ = 2 * A := by rw [hκn, hA]
    calc _ ≤ κ * (2 * max B1 0 + max B2 0 * Tspan) * (1 + (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hnorm hpos.le
      _ ≤ 2 * A := hkey
      _ ≤ _ := le_trans (le_max_right _ _) (le_refl _)

theorem ca_weight_nonneg (m : CaM) : 0 ≤ caWeight m := by
  unfold caWeight
  positivity

theorem ca_weight_summable : Summable caWeight := by
  have h1 : Summable (fun n : ℤ => 1 / (1 + (n : ℝ) ^ 2)) := by
    have h := Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)
    refine Summable.of_norm_bounded_eventually h ?_
    filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ n ^ 2 := by
        have := Int.one_le_abs hn
        nlinarith [sq_abs n]
      exact_mod_cast this
    have hp : (0 : ℝ) < (n : ℝ) ^ 2 := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le hp (by linarith)
  have h2 : Summable (fun m : CaM => 1 / (1 + (m.2 : ℝ) ^ 2)) := by
    rw [summable_prod_of_nonneg (fun m => by positivity)]
    exact ⟨fun c => h1, Summable.of_finite⟩
  exact h2

theorem ca_W_bound (θ : Θ) : ∃ C, ∀ m i, |caW θ m i| ≤ C * caWeight m := by
  obtain ⟨C, hC⟩ := ca_coef_bound ‖θ‖
  refine ⟨C, fun m i => ?_⟩
  have hb : ‖caCoef θ m.2‖ ≤ C * caWeight m := by
    have := hC θ le_rfl m.2
    rw [div_eq_mul_one_div] at this
    exact this
  have hre : |(caCoef θ m.2).re| ≤ C * caWeight m := (Complex.abs_re_le_norm _).trans hb
  have him : |(caCoef θ m.2).im| ≤ C * caWeight m := (Complex.abs_im_le_norm _).trans hb
  have h0 : 0 ≤ C * caWeight m := (abs_nonneg _).trans hre
  unfold caW
  split_ifs <;> fin_cases i <;> simp [hre, him, h0]

end GwPaper.Cr
