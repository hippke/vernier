-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxKernelA

/-!
# MxKernelB — the linear-mode integral of the integrated-Brownian kernel and c₁ = 1/420 (target 5)

**Statements.** `∫₀¹∫₀¹ (2s-1)(2t-1) k(s,t) ds dt = 13/1260`, and hence
`c1Expr = 1/12 - 1/20 - 3 · 13/1260 = 1/420`.
**The source notes (the max-plus ladder notes, §7.5) state c₁ = 1/396; the correct value is 1/420** (exact sympy
integration and a Monte Carlo check:
MC 0.0023828 vs 1/420 = 0.0023810).

**Proof plan.**
* Inner integral for `t ∈ [0,1]`: `∫₀¹ (2s-1) ibK s t ds = t⁵/60 - t⁴/24 + t²/12`: split at `s = t` exactly as in
  `MxKernelA.mx_ibK_inner` (`min_eq_left`/`max_eq_right` on `[0,t]`, the other way on `[t,1]`), polynomial integrals.
  Pull out the constant factor `(2t-1)` (`intervalIntegral.integral_const_mul` after `mul_comm`/`mul_assoc`).
* Outer: `∫₀¹ (2t-1)(t⁵/60 - t⁴/24 + t²/12) dt = 13/1260` (`integral_congr`, expand, `integral_pow`, `norm_num`).
* `mx_c1Expr_eq`: unfold `c1Expr`; `mx_ibK_diag`, `mx_ibK_full`, `mx_ibK_lin`; `norm_num`.


-/

noncomputable section

namespace GwPaper.Mx

theorem mx_ibK_lin_inner {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ s in (0 : ℝ)..1, (2 * s - 1) * ibK s t = t ^ 5 / 60 - t ^ 4 / 24 + t ^ 2 / 12 := by
  have hc : Continuous fun s : ℝ => (2 * s - 1) * ibK s t := by
    unfold ibK
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t 1)]
  have h1 : ∀ s ∈ Set.uIcc (0 : ℝ) t, (2 * s - 1) * ibK s t
      = (-1 / 3) * s ^ 4 + (t + 1 / 6) * s ^ 3 - (t / 2) * s ^ 2 := by
    intro s hs
    rw [Set.uIcc_of_le ht0] at hs
    unfold ibK
    rw [min_eq_left hs.2, max_eq_right hs.2]
    ring
  have h2 : ∀ s ∈ Set.uIcc t (1 : ℝ), (2 * s - 1) * ibK s t
      = t ^ 2 * s ^ 2 - (t ^ 3 / 3 + t ^ 2 / 2) * s + t ^ 3 / 6 := by
    intro s hs
    rw [Set.uIcc_of_le ht1] at hs
    unfold ibK
    rw [min_eq_right hs.1, max_eq_left hs.1]
    ring
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow, integral_pow,
    integral_id]
  · simp only [intervalIntegral.integral_const]
    simp
    ring
  all_goals exact (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem mx_ibK_lin :
    ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, (2 * s - 1) * (2 * t - 1) * ibK s t = 13 / 1260 := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ∫ s in (0 : ℝ)..1, (2 * s - 1) * (2 * t - 1) * ibK s t
        = (1 / 30) * t ^ 6 - (1 / 12 + 1 / 60) * t ^ 5 + (1 / 24) * t ^ 4 + (1 / 6) * t ^ 3
          - (1 / 12) * t ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have : ∀ s : ℝ, (2 * s - 1) * (2 * t - 1) * ibK s t = (2 * t - 1) * ((2 * s - 1) * ibK s t) := by
      intro s; ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, mx_ibK_lin_inner ht.1 ht.2]
    ring
  rw [intervalIntegral.integral_congr h]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow, integral_pow,
    integral_pow]
  · norm_num
  all_goals exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- **`c₁ = 1/420`** (not 1/396). -/
theorem mx_c1Expr_eq : c1Expr = 1 / 420 := by
  unfold c1Expr
  rw [mx_ibK_diag, mx_ibK_full, mx_ibK_lin]
  norm_num

end GwPaper.Mx
