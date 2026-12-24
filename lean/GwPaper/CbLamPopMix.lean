-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbLam4Basic
import GwPaper.CbHtr

/-!
# Cb: `Λ_pop` is the `c`-average of `Λ₄`; continuity and bounds

`LamPop D y = Σ_j w_j(D) (y/2)^j/(j+1)! = ∫_0^1 Λ₄(λ(D,c); y) dc` for `y ≥ 0` (U9 Sect. 1.1, Fubini for a
non-negative series), `Λ_pop` is continuous and `0 ≤ Λ_pop(D; y) ≤ e^{y/2}` on `y ≥ 0`.

## Proof plan
* `cbLam4_eq_poisSeries`: for `λ ≥ 0`: `Lam4 λ y = Σ' j, poisW (λ/2) j * (y/2)^j/(j+1)!`
  (unfold, `← tsum_mul_left`, `ring` termwise).
* `cbLamPop_eq_integral` (`y ≥ 0`): RHS `= ∫_0^1 Σ' j, poisW(λ_c/2) j t_j dc` with `t_j = (y/2)^j/(j+1)! ≥ 0`.
  Exchange by `intervalIntegral.tsum_intervalIntegral`-free route: pass to `Ioc 0 1`
  (`intervalIntegral.integral_of_le`), then `integral_tsum` needs `AEStronglyMeasurable` (continuity,
  `GwQ1.continuous_poisW_lamOf`) and `Σ' ∫⁻ ‖f_j‖ < ∞` (`∫⁻ = ofReal(w_j t_j)` and `Σ w_j t_j < ∞` by
  `cbLamPop_summable`); `popWeight D j * t_j = ∫_0^1 poisW(..) j * t_j` (`intervalIntegral.integral_mul_const`).
  Alternative: monotone convergence on finite partial sums (`intervalIntegral.integral_finset_sum`) +
  `tendsto` of both sides.
* `cbLamPop_nonneg`: `tsum_nonneg` with `cbPopWeight_nonneg`.
* `cbLamPop_le_exp`: termwise `w_j (y/2)^j/(j+1)! ≤ (y/2)^j/j!` (`cbPopWeight_le_one`, `(j+1)! ≥ j!`),
  `tsum_le_tsum`, `Real.exp_eq_tsum`-type identity `∑' (y/2)^j/j! = exp(y/2)` (`NormedSpace.exp_eq_tsum_div`,
  `Real.exp_eq_exp_ℝ`).
* `cbLamPop_continuous`: same pattern as `cbLam4_continuous`: on `|y - y₀| ≤ 1` the terms are bounded by
  `((|y₀|+1)/2)^j/j!`; `continuousOn_tsum`, `ContinuousOn.continuousAt`.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cbLam4_eq_poisSeries {lam : ℝ} (hlam : 0 ≤ lam) (y : ℝ) :
    Lam4 lam y = ∑' j : ℕ, GwQ1.poisW (lam / 2) j * (y / 2) ^ j / ((j + 1).factorial : ℝ) := by
  have _ := hlam
  unfold Lam4
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  unfold GwQ1.poisW
  have h1 : ((j.factorial : ℝ)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have h2 : (((j + 1).factorial : ℝ)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

theorem cbLamPop_eq_integral (D : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    LamPop D y = ∫ c in (0 : ℝ)..1, Lam4 (GwQ1.lamOf D c) y := by
  have hy2 : 0 ≤ y / 2 := div_nonneg hy (by norm_num)
  set F : ℕ → ℝ → ℝ := fun j c =>
    GwQ1.poisW (GwQ1.lamOf D c / 2) j * (y / 2) ^ j / ((j + 1).factorial : ℝ) with hF
  have hFc : ∀ j, Continuous (F j) := fun j => by
    have := (GwQ1.continuous_poisW_lamOf D j).mul_const ((y / 2) ^ j)
    exact this.div_const _
  have hFnn : ∀ j c, 0 ≤ F j c := fun j c =>
    div_nonneg (mul_nonneg (GwQ1.poisW_nonneg (div_nonneg (GwQ1.lamOf_nonneg D c) (by norm_num)) j)
      (pow_nonneg hy2 j)) (Nat.cast_nonneg _)
  have hint : ∀ j, ∫ c in (0 : ℝ)..1, F j c = popWeight D j * (y / 2) ^ j / ((j + 1).factorial : ℝ) := by
    intro j
    simp only [hF]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_mul_const]
    rfl
  have hIoc : ∀ j, ∫ c in Ioc (0 : ℝ) 1, F j c = popWeight D j * (y / 2) ^ j / ((j + 1).factorial : ℝ) := by
    intro j
    rw [← hint j, intervalIntegral.integral_of_le zero_le_one]
  have hI : ∀ j, Integrable (F j) (volume.restrict (Ioc (0 : ℝ) 1)) := fun j =>
    ((hFc j).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  have hsum : Summable fun j => ∫ c, ‖F j c‖ ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
    have : (fun j => ∫ c, ‖F j c‖ ∂(volume.restrict (Ioc (0 : ℝ) 1))) =
        fun j => popWeight D j * (y / 2) ^ j / ((j + 1).factorial : ℝ) := by
      funext j
      rw [← hIoc j]
      exact integral_congr_ae (Filter.Eventually.of_forall fun c => by
        simp only [Real.norm_eq_abs]; exact abs_of_nonneg (hFnn j c))
    rw [this]
    exact cbLamPop_summable D hy
  have key := integral_tsum_of_summable_integral_norm hI hsum
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hL : ∀ c, Lam4 (GwQ1.lamOf D c) y = ∑' j, F j c := fun c =>
    cbLam4_eq_poisSeries (GwQ1.lamOf_nonneg D c) y
  simp_rw [hL]
  rw [← key]
  unfold LamPop
  exact tsum_congr fun j => (hIoc j).symm

theorem cbLamPop_nonneg (D : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ LamPop D y := by
  have hy2 : 0 ≤ y / 2 := div_nonneg hy (by norm_num)
  exact tsum_nonneg fun j =>
    div_nonneg (mul_nonneg (cbPopWeight_nonneg D j) (pow_nonneg hy2 j)) (Nat.cast_nonneg _)

theorem cbLamPop_le_exp (D : ℝ) {y : ℝ} (hy : 0 ≤ y) : LamPop D y ≤ Real.exp (y / 2) := by
  have hy2 : 0 ≤ y / 2 := div_nonneg hy (by norm_num)
  have hexpS : Real.exp (y / 2) = ∑' n : ℕ, (y / 2) ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexpS]
  refine Summable.tsum_le_tsum (fun j => ?_) (cbLamPop_summable D hy)
    (Real.summable_pow_div_factorial (y / 2))
  have h1 := cbPopWeight_le_one D j
  have hpow : 0 ≤ (y / 2) ^ j := pow_nonneg hy2 j
  have hfac : (0 : ℝ) < ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hfac' : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hle : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ j)
  calc popWeight D j * (y / 2) ^ j / ((j + 1).factorial : ℝ)
      ≤ (y / 2) ^ j / ((j + 1).factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ hfac.le
        exact mul_le_of_le_one_left hpow h1
    _ ≤ (y / 2) ^ j / (j.factorial : ℝ) := div_le_div_of_nonneg_left hpow hfac' hle

theorem cbLamPop_continuous (D : ℝ) : Continuous (LamPop D) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  set R : ℝ := |y₀| + 1 with hR
  have hR1 : |y₀| < R := by linarith
  set U : Set ℝ := {y | |y| < R} with hU
  have hUo : IsOpen U := isOpen_lt continuous_abs continuous_const
  have hmem : y₀ ∈ U := hR1
  have hcont : ContinuousOn (fun y : ℝ => ∑' j : ℕ,
      popWeight D j * (y / 2) ^ j / ((j + 1).factorial : ℝ)) U := by
    refine continuousOn_tsum (u := fun j : ℕ => (R / 2) ^ j / (j.factorial : ℝ)) (fun j => ?_)
      (Real.summable_pow_div_factorial _) (fun j y hy => ?_)
    · fun_prop
    · have hfac : (0 : ℝ) < ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hfac' : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hle : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ j)
      have hp0 := cbPopWeight_nonneg D j
      have hp1 := cbPopWeight_le_one D j
      have hyR : |y / 2| ≤ R / 2 := by
        rw [abs_div, abs_two]; have : |y| < R := hy; linarith
      have hpow : |y / 2| ^ j ≤ (R / 2) ^ j := pow_le_pow_left₀ (abs_nonneg _) hyR j
      have hpn : 0 ≤ |y / 2| ^ j := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hfac, abs_of_nonneg hp0]
      calc popWeight D j * |y / 2| ^ j / ((j + 1).factorial : ℝ)
          ≤ |y / 2| ^ j / ((j + 1).factorial : ℝ) := by
            apply div_le_div_of_nonneg_right _ hfac.le
            exact mul_le_of_le_one_left hpn hp1
        _ ≤ |y / 2| ^ j / (j.factorial : ℝ) := div_le_div_of_nonneg_left hpn hfac' hle
        _ ≤ (R / 2) ^ j / (j.factorial : ℝ) := div_le_div_of_nonneg_right hpow hfac'.le
  exact hcont.continuousAt (hUo.mem_nhds hmem)

end GwPaper.Cr
