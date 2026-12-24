-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs

/-!
# MxKernelA — integrals of the integrated-Brownian kernel: diagonal and full square (target 5)

**Statements.** `k(s,t) = min² max/2 - min³/6` (`ibK`): `∫₀¹ k(t,t) dt = 1/12`, `∫₀¹∫₀¹ k(s,t) ds dt = 1/20`.
(Checked with sympy.)

**Proof plan.**
* Diagonal: `ibK t t = t³/3` (`min_self`, `max_self`, `ring`); `intervalIntegral.integral_congr`, `integral_pow`.
* Inner integral, for `t ∈ [0,1]`: `∫₀¹ ibK s t ds = t²/4 - t³/6 + t⁴/24`. Split at `s = t`
  (`intervalIntegral.integral_add_adjacent_intervals`, interval integrability from continuity of `ibK · t`:
  `continuous_min`, `continuous_max`, `fun_prop`). On `[0,t]`: `ibK s t = s² t/2 - s³/6` (`min_eq_left`,
  `max_eq_right`), integral `t⁴/6 - t⁴/24`; on `[t,1]`: `ibK s t = t² s/2 - t³/6`, integral
  `t²(1-t²)/4 - t³(1-t)/6` (`integral_congr` on `uIcc`, `integral_pow`, `integral_const_mul`, `ring`).
* Outer: `intervalIntegral.integral_congr` with the closed form on `uIcc 0 1`, then polynomial integration:
  `1/12 - 1/24 + 1/120 = 1/20`.


-/

noncomputable section

namespace GwPaper.Mx

private lemma mxkA_cont (t : ℝ) : Continuous fun s : ℝ => ibK s t := by
  unfold ibK
  fun_prop

theorem mx_ibK_diag : ∫ t in (0 : ℝ)..1, ibK t t = 1 / 12 := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ibK t t = (1 / 3) * t ^ 3 := by
    intro t _
    unfold ibK
    rw [min_self, max_self]
    ring
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

theorem mx_ibK_inner {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ s in (0 : ℝ)..1, ibK s t = t ^ 2 / 4 - t ^ 3 / 6 + t ^ 4 / 24 := by
  have hc := mxkA_cont t
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t 1)]
  have h1 : ∀ s ∈ Set.uIcc (0 : ℝ) t, ibK s t = (t / 2) * s ^ 2 - (1 / 6) * s ^ 3 := by
    intro s hs
    rw [Set.uIcc_of_le ht0] at hs
    unfold ibK
    rw [min_eq_left hs.2, max_eq_right hs.2]
    ring
  have h2 : ∀ s ∈ Set.uIcc t (1 : ℝ), ibK s t = (t ^ 2 / 2) * s - t ^ 3 / 6 := by
    intro s hs
    rw [Set.uIcc_of_le ht1] at hs
    unfold ibK
    rw [min_eq_right hs.1, max_eq_left hs.1]
    ring
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_id]
  · simp only [intervalIntegral.integral_const]
    simp
    ring
  all_goals exact (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem mx_ibK_full : ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ibK s t = 1 / 20 := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ∫ s in (0 : ℝ)..1, ibK s t = (1 / 4) * t ^ 2 - (1 / 6) * t ^ 3 + (1 / 24) * t ^ 4 := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mx_ibK_inner ht.1 ht.2]
    ring
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  · norm_num
  all_goals exact (Continuous.intervalIntegrable (by fun_prop) _ _)

end GwPaper.Mx
