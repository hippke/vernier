-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhSBound
import GwExponent.Algebra.YhDuality

/-!
# Yh package: scaling of the times (`k = 4`, `q = 3` is scale invariant)

Source: EXTENSION.md sect. C: "rescale the time variables so `1 ≤ H ≤ 2`. The bound is scale invariant for k=4, q=3; s is
unchanged"; plan item 1 of `YhMain.lean`. With `f_R(u) = f(R u)`, `R > 0`:
`E f (λ) = R⁴ E f_R (yhDil R λ)` (`F(R u) = yhDil R (F u)`, `dx = R⁴ du`), hence
`∫_{yeBox L} |E f|³ = R^{12} R^{-6} ∫_{yhDil R (yeBox L)} |E f_R|³ ≤ R⁶ ∫_{yeBox (L (1 + R³))} |E f_R|³`
(`yhDil R (yeBox L) ⊆ yeBox (L(1+R³))` since `R ≤ 1 + R³` and `R² ≤ 1 + R³`), and `‖f_R‖₂² = R⁻⁴ ‖f‖₂²`.

* `yh_F_smul`: `yh_F4_eq` at `R • x` (`Pi.smul_apply`, `smul_eq_mul`); `yhDil`, `yeH4`; `ext <;> simp <;> ring`.
* `yh_H4_smul`: `ring` after `simp [yeH4]`.
* `yh_yeS_dil`: `unfold yeS yhDil`; `field_simp`; `ring` (case `y.1 = 0`: both sides `0`).
* `yh_dot3_dil`: `dot3 lam (yhDil R y) = dot3 (yhDil R lam) y` (`unfold dot3 yhDil; ring`).
* `yh_ext_smul`: `unfold yeExt yeExtG`; `MeasureTheory.Measure.integral_comp_smul` (for `x ↦ g (R • x)` on
  `Fin 4 → ℝ`, `finrank = 4`: `∫ g (R • x) = |R ^ 4|⁻¹ ∫ g`) applied to `g x = f x * yePhase (yhDil R lam) ... `; rearranged:
  `∫ f x · e(λ·F x) dx = R⁴ ∫ f(R u) e(λ·F(R u)) du`, then `yh_F_smul`, `yh_dot3_dil` inside `yePhase`.
* `yh_dil_mp`: the image measure: `Measure.map (yhDil R) volume = ofReal (R⁶)⁻¹ • volume` for `R > 0`
  (`Real.map_volume_mul_left` in each coordinate, `Measure.map_prod_map`, `Measure.volume_eq_prod`, `Measure.smul_prod`/
  `Measure.prod_smul_left`). State it as the lintegral identity below.
* `yh_scale`: `yh_ext_smul` gives `‖E f λ‖ₑ³ = R^{12} ‖E f_R (yhDil R λ)‖ₑ³`; `yh_lint_dil` with `Φ = 1_{yhDil R (box)} ‖E f_R‖ₑ³`
  (`yeBox L = yhDil R ⁻¹' (yhDil R '' yeBox L)`, injective for `R > 0`); `R^{12} R^{-6} = R⁶`; enlarge the set
  (`lintegral_mono_set`, image inclusion by `nlinarith`/`pow_le_pow_left`).
* `yh_scale_L2`: `MeasureTheory.Measure.map_addHaar_smul` (`Measure.map (R • ·) μ = ofReal |R^{-4}| • μ`) with
  `lintegral_map`, or `lintegral_comp_smul`-type; `ENNReal.ofReal_inv_of_pos`, `abs_of_pos`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yh_F_smul (R : ℝ) (x : Fin 4 → ℝ) : yeF yeEps4 (R • x) = yhDil R (yeF yeEps4 x) := by
  rw [yh_F4_eq, yh_F4_eq]
  ext <;> simp [yhDil, yeH4] <;> ring

theorem yh_H4_smul (R : ℝ) (x : Fin 4 → ℝ) : yeH4 (R • x) = R * yeH4 x := by
  simp only [yeH4, Pi.smul_apply, smul_eq_mul]; ring

theorem yh_yeS_dil (R : ℝ) (hR : R ≠ 0) (y : ℝ × ℝ × ℝ) : yeS (yhDil R y) = yeS y := by
  unfold yeS yhDil
  by_cases h : y.1 = 0
  · simp [h]
  · simp only
    field_simp

theorem yh_dot3_dil (R : ℝ) (lam y : ℝ × ℝ × ℝ) : dot3 lam (yhDil R y) = dot3 (yhDil R lam) y := by
  unfold dot3 yhDil; ring

theorem yh_ext_smul (f : (Fin 4 → ℝ) → ℂ) (R : ℝ) (hR : 0 < R) (lam : ℝ × ℝ × ℝ) :
    yeExt yeEps4 f lam = ((R ^ 4 : ℝ) : ℂ) * yeExt yeEps4 (fun x => f (R • x)) (yhDil R lam) := by
  unfold yeExt yeExtG
  have h := Measure.integral_comp_smul (volume : Measure (Fin 4 → ℝ))
    (fun x => f x * yePhase lam (yeF yeEps4 x)) R
  simp only [Module.finrank_fin_fun] at h
  have h1 : (fun x : Fin 4 → ℝ => f (R • x) * yePhase lam (yeF yeEps4 (R • x))) =
      fun x => f (R • x) * yePhase (yhDil R lam) (yeF yeEps4 x) := by
    funext x
    rw [yh_F_smul, yePhase, yePhase, yh_dot3_dil]
  rw [h1] at h
  rw [h, abs_of_pos (by positivity)]
  rw [Complex.real_smul, ← mul_assoc]
  have hc : ((R : ℂ)) ^ 4 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hR.ne')
  push_cast
  rw [mul_inv_cancel₀ hc, one_mul]


private theorem yh_dil_eq (R : ℝ) :
    yhDil R = Prod.map (fun x => R * x) (Prod.map (fun x => R ^ 2 * x) (fun x => R ^ 3 * x)) := rfl

private theorem yh_dil_measurable (R : ℝ) : Measurable (yhDil R) := by
  unfold yhDil; fun_prop

/-- The image of Lebesgue measure under the scaling of the times. -/
private theorem yh_dil_map (R : ℝ) (hR : 0 < R) :
    Measure.map (yhDil R) volume = ENNReal.ofReal (R ^ 6)⁻¹ • volume := by
  have h1 : R ≠ 0 := hR.ne'
  have h2 : R ^ 2 ≠ 0 := pow_ne_zero _ h1
  have h3 : R ^ 3 ≠ 0 := pow_ne_zero _ h1
  rw [yh_dil_eq, Measure.volume_eq_prod, Measure.volume_eq_prod,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Real.map_volume_mul_left h1, Real.map_volume_mul_left h2, Real.map_volume_mul_left h3]
  simp only [Measure.prod_smul_right, Measure.prod_smul_left, smul_smul]
  congr 1
  have e : ((R ^ 6)⁻¹ : ℝ) = |(R ^ 3)⁻¹| * |R⁻¹| * |(R ^ 2)⁻¹| := by
    rw [abs_of_pos (inv_pos.mpr hR), abs_of_pos (inv_pos.mpr (pow_pos hR 2)),
      abs_of_pos (inv_pos.mpr (pow_pos hR 3))]
    field_simp
  rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_right_comm]

theorem yh_lint_dil (R : ℝ) (hR : 0 < R) (Φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ lam, Φ (yhDil R lam) = ENNReal.ofReal (R ^ 6)⁻¹ * ∫⁻ y, Φ y := by
  rw [← lintegral_map hΦ (yh_dil_measurable R), yh_dil_map R hR, lintegral_smul_measure, smul_eq_mul]

/-- The dilated box lies in the enlarged box. -/
private theorem yh_dil_box (L R : ℝ) (hL : 0 ≤ L) (hR : 0 < R) (lam : ℝ × ℝ × ℝ) (h : lam ∈ yeBox L) :
    yhDil R lam ∈ yeBox (L * (1 + R ^ 3)) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := h
  have hR1 : R ≤ 1 + R ^ 3 := by nlinarith [sq_nonneg (R - 1), sq_nonneg R]
  have hR2 : R ^ 2 ≤ 1 + R ^ 3 := by nlinarith [sq_nonneg (R - 1), sq_nonneg R, pow_pos hR 3]
  have hR3 : R ^ 3 ≤ 1 + R ^ 3 := by linarith
  have hR2p : 0 < R ^ 2 := by positivity
  have hR3p : 0 < R ^ 3 := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [yhDil]
  · nlinarith [mul_le_mul_of_nonneg_left hR1 hL]
  · nlinarith [mul_le_mul_of_nonneg_left hR1 hL]
  · nlinarith [mul_le_mul_of_nonneg_left hR2 hL]
  · nlinarith [mul_le_mul_of_nonneg_left hR2 hL]
  · nlinarith [mul_le_mul_of_nonneg_left hR3 hL]
  · nlinarith [mul_le_mul_of_nonneg_left hR3 hL]

theorem yh_scale (f : (Fin 4 → ℝ) → ℂ) (hf : Integrable f) (L : ℝ) (hL : 0 ≤ L) (R : ℝ) (hR : 0 < R) :
    ∫⁻ lam in yeBox L, ‖yeExt yeEps4 f lam‖ₑ ^ (3 : ℝ) ≤
      ENNReal.ofReal (R ^ 6) *
        ∫⁻ lam in yeBox (L * (1 + R ^ 3)), ‖yeExt yeEps4 (fun x => f (R • x)) lam‖ₑ ^ (3 : ℝ) := by
  have hfR : Integrable (fun x : Fin 4 → ℝ => f (R • x)) := by
    have := (integrable_comp_smul_iff (volume : Measure (Fin 4 → ℝ)) f hR.ne').mpr hf
    exact this
  have hcont : Continuous (yeExt yeEps4 (fun x : Fin 4 → ℝ => f (R • x))) :=
    yh_ext_continuous volume (yeF yeEps4) (yh_yeF_continuous _).measurable _ hfR
  have hbox : ∀ L' : ℝ, MeasurableSet (yeBox L') := fun L' => by
    unfold yeBox; exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  set Ψ : ℝ × ℝ × ℝ → ℝ≥0∞ := (yeBox (L * (1 + R ^ 3))).indicator
    (fun y => ‖yeExt yeEps4 (fun x : Fin 4 → ℝ => f (R • x)) y‖ₑ ^ (3 : ℝ)) with hΨ
  have hΨm : Measurable Ψ := by
    refine Measurable.indicator ?_ (hbox _)
    have : Measurable (yeExt yeEps4 (fun x : Fin 4 → ℝ => f (R • x))) := hcont.measurable
    fun_prop
  rw [← lintegral_indicator (hbox _), ← lintegral_indicator (hbox _)]
  calc ∫⁻ lam, (yeBox L).indicator (fun lam => ‖yeExt yeEps4 f lam‖ₑ ^ (3 : ℝ)) lam
      ≤ ∫⁻ lam, ENNReal.ofReal (R ^ 12) * Ψ (yhDil R lam) := by
        refine lintegral_mono fun lam => ?_
        by_cases hlam : lam ∈ yeBox L
        · rw [Set.indicator_of_mem hlam, hΨ, Set.indicator_of_mem (yh_dil_box L R hL hR lam hlam)]
          rw [yh_ext_smul f R hR lam, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          refine le_of_eq ?_
          congr 1
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_natCast,
            ← Real.rpow_mul hR.le]
          norm_num
        · rw [Set.indicator_of_notMem hlam]; exact bot_le
    _ = ENNReal.ofReal (R ^ 12) * (ENNReal.ofReal (R ^ 6)⁻¹ * ∫⁻ y, Ψ y) := by
        rw [lintegral_const_mul _ (f := fun lam => Ψ (yhDil R lam)) (hΨm.comp (yh_dil_measurable R)),
          yh_lint_dil R hR Ψ hΨm]
    _ = ENNReal.ofReal (R ^ 6) * ∫⁻ y, Ψ y := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp

theorem yh_scale_L2 (f : (Fin 4 → ℝ) → ℂ) (R : ℝ) (hR : 0 < R) :
    ∫⁻ x, ‖f (R • x)‖ₑ ^ 2 = ENNReal.ofReal (R ^ 4)⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  let e : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) := Homeomorph.smulOfNeZero R hR.ne'
  have hme : MeasurableEmbedding (fun x : Fin 4 → ℝ => R • x) := e.measurableEmbedding
  have h := hme.lintegral_map (μ := (volume : Measure (Fin 4 → ℝ))) (fun x => ‖f x‖ₑ ^ 2)
  rw [← h, Measure.map_addHaar_smul _ hR.ne', lintegral_smul_measure, smul_eq_mul]
  simp [abs_of_pos, hR]

end GwExponent.Algebra
