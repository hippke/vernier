-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbDefs
import GwQ4.Density

/-!
# Cb: the truncation `htr` and the population weights

`htr ystar what J y = 1{y ≤ y*} Σ_{j<J} ŵ_j (y/2)^j/(j+1)!` (CrDefs). With `0 ≤ ŵ_j ≤ w_j(D)`:
`0 ≤ htr ≤ Λ_pop` on `[0, ∞)` (termwise: `Λ_pop` has non-negative terms `w_j (y/2)^j/(j+1)!`), `htr` is
bounded on `[0, ∞)` by `cbHtrBound`, and `htr(2x)² x e^{-x}` is integrable on `(0, ∞)` (the `hsq` hypothesis of
the Cc interface).

## Proof plan
* `cbPopWeight_nonneg`: `intervalIntegral.integral_nonneg zero_le_one` with
  `GwQ1.poisW_nonneg (by have := GwQ1.lamOf_nonneg D c; positivity)`.
* `cbPopWeight_le_one`: `poisW μ j ≤ 1` for `μ ≥ 0` (single term of `GwQ1.hasSum_poisW`:
  `le_hasSum (GwQ1.hasSum_poisW μ) j (fun i _ => poisW_nonneg ..)`); `intervalIntegral.integral_mono_on`
  against the constant `1` (integrability: `GwQ1.continuous_poisW_lamOf D j` gives `IntervalIntegrable`),
  `∫_0^1 1 = 1`.
* `cbLamPop_summable`: comparison `Summable.of_nonneg_of_le` with `(y/2)^j/(j+1)! ≤ (y/2)^j/j!` and
  `Real.summable_pow_div_factorial (y/2)`, using `cbPopWeight_le_one`, `cbPopWeight_nonneg`.
* `cbHtr_measurable`: `htr = fun y => if y ≤ ystar then p y else 0` with `p` a polynomial (continuous);
  `Measurable.ite measurableSet_Iic p.measurable measurable_const`.
* `cbHtr_nonneg`: `split_ifs`; `Finset.sum_nonneg` with `positivity` (needs `0 ≤ y`).
* `cbHtr_le_bound`: if `y ≤ ystar` then `y ≤ max ystar 0`, `pow_le_pow_left` termwise (`0 ≤ y/2`),
  `Finset.sum_le_sum`; else `0 ≤ cbHtrBound` (`Finset.sum_nonneg`).
* `cbHtr_le_LamPop`: if `y > ystar`: `0 ≤ LamPop D y` (`tsum_nonneg`). Else
  `Σ_{j<J} ŵ_j t_j ≤ Σ_{j<J} w_j t_j` (`Finset.sum_le_sum`, `hw`, `t_j ≥ 0`) `≤ Σ' w_j t_j`
  (`sum_le_tsum _ (fun j _ => nonneg) (cbLamPop_summable D hy)`).
* `cbHtr_abs_le`: same as `cbHtr_le_bound` with `|ŵ_j|` (`Finset.abs_sum_le_sum_abs`, `abs_div`, `abs_mul`,
  `abs_pow`).
* `cbHtr_sq_integrableOn`: on `Ioi 0`, `|htr(2x)² x e^{-x}| ≤ C² · x e^{-x}` with
  `C = Σ_j |ŵ_j| (max ystar 0/2)^j/(j+1)!` (`cbHtr_abs_le` at `2x ≥ 0`); `x e^{-x}` is integrable on `Ioi 0`
  (`integrableOn_Ioi_rpow_mul_exp_neg_rpow`-type lemma or `Real.GammaIntegral_convergent` at `s = 2`:
  `x^(2-1) e^{-x}`); `Integrable.mono'` with measurability from `cbHtr_measurable`.
-/

open MeasureTheory ProbabilityTheory Real Set

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cbPopWeight_nonneg (D : ℝ) (j : ℕ) : 0 ≤ popWeight D j := by
  unfold popWeight
  refine intervalIntegral.integral_nonneg zero_le_one (fun c _ => ?_)
  exact GwQ1.poisW_nonneg (div_nonneg (GwQ1.lamOf_nonneg D c) (by norm_num)) j

theorem cbPopWeight_le_one (D : ℝ) (j : ℕ) : popWeight D j ≤ 1 := by
  unfold popWeight
  have hint : IntervalIntegrable (fun c => GwQ1.poisW (GwQ1.lamOf D c / 2) j) MeasureTheory.volume 0 1 :=
    (GwQ1.continuous_poisW_lamOf D j).intervalIntegrable 0 1
  have h := intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
    (fun c _ => GwQ1.poisW_le_one (div_nonneg (GwQ1.lamOf_nonneg D c) (by norm_num)) j)
  simpa using h

theorem cbLamPop_summable (D : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Summable fun j : ℕ => popWeight D j * (y / 2) ^ j / ((j + 1).factorial : ℝ) := by
  have hy2 : 0 ≤ y / 2 := div_nonneg hy (by norm_num)
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (Real.summable_pow_div_factorial (y / 2))
  · exact div_nonneg (mul_nonneg (cbPopWeight_nonneg D j) (pow_nonneg hy2 j)) (Nat.cast_nonneg _)
  · have h1 := cbPopWeight_le_one D j
    have hpow : 0 ≤ (y / 2) ^ j := pow_nonneg hy2 j
    have hfac : (0 : ℝ) < ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hfac' : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hle : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ j)
    calc popWeight D j * (y / 2) ^ j / ((j + 1).factorial : ℝ)
        ≤ (y / 2) ^ j / ((j + 1).factorial : ℝ) := by
          apply div_le_div_of_nonneg_right _ hfac.le
          exact mul_le_of_le_one_left hpow h1
      _ ≤ (y / 2) ^ j / (j.factorial : ℝ) := by
          apply div_le_div_of_nonneg_left hpow hfac' hle

variable {ystar : ℝ} {what : ℕ → ℝ} {J : ℕ}

theorem cbHtr_measurable : Measurable (htr ystar what J) := by
  have hfun : htr ystar what J = fun y => if y ≤ ystar then
      ∑ j ∈ Finset.range J, what j * (y / 2) ^ j / ((j + 1).factorial : ℝ) else 0 := rfl
  rw [hfun]
  refine Measurable.ite measurableSet_Iic ?_ measurable_const
  apply Finset.measurable_sum
  intro j _
  fun_prop

theorem cbHtr_nonneg (hw0 : ∀ j, 0 ≤ what j) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ htr ystar what J y := by
  have hy2 : 0 ≤ y / 2 := div_nonneg hy (by norm_num)
  unfold htr
  split_ifs
  · apply Finset.sum_nonneg
    intro j _
    exact div_nonneg (mul_nonneg (hw0 j) (pow_nonneg hy2 j)) (Nat.cast_nonneg _)
  · exact le_rfl

theorem cbHtr_le_bound (hw0 : ∀ j, 0 ≤ what j) {y : ℝ} (hy : 0 ≤ y) :
    htr ystar what J y ≤ cbHtrBound ystar what J := by
  unfold htr cbHtrBound
  split_ifs with h
  · apply Finset.sum_le_sum
    intro j _
    have hyM : y ≤ max ystar 0 := le_trans h (le_max_left _ _)
    have hy2 : 0 ≤ y / 2 := div_nonneg hy (by norm_num)
    have hpow : (y / 2) ^ j ≤ (max ystar 0 / 2) ^ j :=
      pow_le_pow_left₀ hy2 (by linarith) j
    have hfac : (0 : ℝ) < ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    apply div_le_div_of_nonneg_right _ hfac.le
    exact mul_le_mul_of_nonneg_left hpow (hw0 j)
  · apply Finset.sum_nonneg
    intro j _
    exact div_nonneg (mul_nonneg (hw0 j)
      (pow_nonneg (div_nonneg (le_max_right _ _) (by norm_num)) j)) (Nat.cast_nonneg _)

theorem cbHtr_le_LamPop (hw0 : ∀ j, 0 ≤ what j) {D : ℝ} (hw : ∀ j < J, what j ≤ popWeight D j)
    {y : ℝ} (hy : 0 ≤ y) : htr ystar what J y ≤ LamPop D y := by
  have hy2 : 0 ≤ y / 2 := div_nonneg hy (by norm_num)
  have hnn : ∀ j, 0 ≤ popWeight D j * (y / 2) ^ j / ((j + 1).factorial : ℝ) := fun j =>
    div_nonneg (mul_nonneg (cbPopWeight_nonneg D j) (pow_nonneg hy2 j)) (Nat.cast_nonneg _)
  unfold htr
  split_ifs with h
  · unfold LamPop
    calc ∑ j ∈ Finset.range J, what j * (y / 2) ^ j / ((j + 1).factorial : ℝ)
        ≤ ∑ j ∈ Finset.range J, popWeight D j * (y / 2) ^ j / ((j + 1).factorial : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (hw j (Finset.mem_range.mp hj)) (pow_nonneg hy2 j)
      _ ≤ ∑' j, popWeight D j * (y / 2) ^ j / ((j + 1).factorial : ℝ) :=
          (cbLamPop_summable D hy).sum_le_tsum _ (fun j _ => hnn j)
  · unfold LamPop
    exact tsum_nonneg hnn

theorem cbHtr_abs_le {y : ℝ} (hy : 0 ≤ y) :
    |htr ystar what J y| ≤
      ∑ j ∈ Finset.range J, |what j| * (max ystar 0 / 2) ^ j / ((j + 1).factorial : ℝ) := by
  have hy2 : 0 ≤ y / 2 := div_nonneg hy (by norm_num)
  unfold htr
  split_ifs with h
  · have hyM : y ≤ max ystar 0 := le_trans h (le_max_left _ _)
    have hM2 : 0 ≤ max ystar 0 / 2 := div_nonneg (le_max_right _ _) (by norm_num)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun j _ => ?_))
    have hpow : (y / 2) ^ j ≤ (max ystar 0 / 2) ^ j :=
      pow_le_pow_left₀ hy2 (by linarith) j
    have hfac : (0 : ℝ) < ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hy2, abs_of_pos hfac]
    apply div_le_div_of_nonneg_right _ hfac.le
    exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
  · simp only [abs_zero]
    apply Finset.sum_nonneg
    intro j _
    exact div_nonneg (mul_nonneg (abs_nonneg _)
      (pow_nonneg (div_nonneg (le_max_right _ _) (by norm_num)) j)) (Nat.cast_nonneg _)

theorem cbHtr_sq_integrableOn :
    IntegrableOn (fun x => htr ystar what J (2 * x) ^ 2 * x * Real.exp (-x)) (Ioi 0) := by
  -- integrability of `x e^{-x}` on `(0, ∞)`
  have hg : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (show (0 : ℝ) < 2 by norm_num)
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    show Real.exp (-x) * x ^ ((2 : ℝ) - 1) = x * Real.exp (-x)
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
  have hm : Measurable (htr ystar what J) := cbHtr_measurable
  have hm2 : Measurable (fun x : ℝ => htr ystar what J (2 * x)) :=
    hm.comp (measurable_const.mul measurable_id)
  refine Integrable.mono' (hg.const_mul ((∑ j ∈ Finset.range J,
      |what j| * (max ystar 0 / 2) ^ j / ((j + 1).factorial : ℝ)) ^ 2)) ?_ ?_
  · exact (((hm2.pow_const 2).mul measurable_id).mul
      (Real.continuous_exp.measurable.comp measurable_neg)).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioi).mono (fun x hx => ?_)
    have hx0 : 0 < x := hx
    have hb := cbHtr_abs_le (ystar := ystar) (what := what) (J := J) (y := 2 * x) (by linarith)
    have h1 : |htr ystar what J (2 * x)| ^ 2 ≤ (∑ j ∈ Finset.range J,
        |what j| * (max ystar 0 / 2) ^ j / ((j + 1).factorial : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hb 2
    have h2 : 0 ≤ x * Real.exp (-x) := mul_nonneg hx0.le (Real.exp_nonneg _)
    calc ‖htr ystar what J (2 * x) ^ 2 * x * Real.exp (-x)‖
        = |htr ystar what J (2 * x)| ^ 2 * (x * Real.exp (-x)) := by
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0.le, Real.abs_exp]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 h2

end GwPaper.Cr
