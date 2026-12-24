-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs

/-!
# MxRatePos — positive Chernoff exponents on both sides of the mean 4 + ν (target 4)

**Statements.** With `sigRate v ν θ = θ v + 2 log(1-2θ) - νθ/(1-2θ)` and `ν ≥ 0`:
* if `4 + ν < v`, then `θ := (v - 4 - ν)/(4v) ∈ (0, 1/2)` has `sigRate v ν θ > 0`;
* if `v < 4 + ν`, some `θ < 0` has `sigRate v ν θ > 0`.

**Proof plan (explicit, no calculus).** Use `log y ≥ 1 - 1/y` (`Real.one_sub_inv_le_log_of_pos`).
* Upper: `y = 1 - 2θ > 0`, `log(1-2θ) ≥ -2θ/(1-2θ)`, hence `sigRate ≥ θ (v - (4 + ν)/(1 - 2θ))`.
  With `θ = (v-4-ν)/(4v)`: `1 - 2θ = (v + 4 + ν)/(2v)`, `(4+ν)/(1-2θ) = 2v(4+ν)/(v+4+ν) < v`
  (since `4 + ν < v`), so the bracket is positive (`field_simp`, `nlinarith`/`div_lt_iff`).
* Lower: write `θ = -s`, `s > 0`; `log(1+2s) ≥ 2s/(1+2s)`, so `sigRate ≥ s ((4+ν)/(1+2s) - v)`.
  If `v ≤ 0` take `s = 1/2`: bracket `(4+ν)/2 - v > 0`. If `v > 0` take `s = (4 + ν - v)/(4v)`:
  `v (1 + 2s) = (v + 4 + ν)/2 < 4 + ν`. (`by_cases hv : v ≤ 0`.)


-/

noncomputable section

namespace GwPaper.Mx

open Real

theorem mx_rp_sigRate_ge {v ν θ : ℝ} (hy : 0 < 1 - 2 * θ) :
    θ * (v - (4 + ν) * (1 - 2 * θ)⁻¹) ≤ sigRate v ν θ := by
  have hL := Real.one_sub_inv_le_log_of_pos hy
  have hu1 : (1 - 2 * θ) * (1 - 2 * θ)⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
  have hdiv : ν * θ / (1 - 2 * θ) = ν * θ * (1 - 2 * θ)⁻¹ := div_eq_mul_inv _ _
  unfold sigRate
  rw [hdiv]
  nlinarith [hL, hu1]

theorem mx_sigRate_pos_upper {v ν : ℝ} (hν : 0 ≤ ν) (h : 4 + ν < v) :
    0 < (v - 4 - ν) / (4 * v) ∧ (v - 4 - ν) / (4 * v) < 1 / 2 ∧
      0 < sigRate v ν ((v - 4 - ν) / (4 * v)) := by
  have hv : 0 < v := by linarith
  have hθpos : 0 < (v - 4 - ν) / (4 * v) := div_pos (by linarith) (by linarith)
  have hθlt : (v - 4 - ν) / (4 * v) < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hy : 0 < 1 - 2 * ((v - 4 - ν) / (4 * v)) := by linarith
  have hyeq : 1 - 2 * ((v - 4 - ν) / (4 * v)) = (v + 4 + ν) / (2 * v) := by
    field_simp
    ring
  have hinv : (1 - 2 * ((v - 4 - ν) / (4 * v)))⁻¹ = 2 * v / (v + 4 + ν) := by
    rw [hyeq, inv_div]
  have hbr : 0 < v - (4 + ν) * (1 - 2 * ((v - 4 - ν) / (4 * v)))⁻¹ := by
    rw [hinv, mul_div_assoc', sub_pos, div_lt_iff₀ (by linarith)]
    nlinarith [mul_pos hv (sub_pos.mpr h)]
  refine ⟨hθpos, hθlt, ?_⟩
  exact lt_of_lt_of_le (mul_pos hθpos hbr) (mx_rp_sigRate_ge hy)

theorem mx_sigRate_pos_lower {v ν : ℝ} (hν : 0 ≤ ν) (h : v < 4 + ν) :
    ∃ θ, θ < 0 ∧ 0 < sigRate v ν θ := by
  by_cases hv : v ≤ 0
  · refine ⟨-(1 / 2), by norm_num, ?_⟩
    have h2 : (1 - 2 * -(1 / 2 : ℝ))⁻¹ = 1 / 2 := by norm_num
    have hy : (0:ℝ) < 1 - 2 * -(1 / 2 : ℝ) := by norm_num
    refine lt_of_lt_of_le ?_ (mx_rp_sigRate_ge hy)
    rw [h2]
    nlinarith
  · rw [not_le] at hv
    have hv0 : v ≠ 0 := hv.ne'
    refine ⟨-((4 + ν - v) / (4 * v)), neg_lt_zero.mpr (div_pos (by linarith) (by linarith)), ?_⟩
    have hθ : -((4 + ν - v) / (4 * v)) < 0 := neg_lt_zero.mpr (div_pos (by linarith) (by linarith))
    have hy : 1 - 2 * -((4 + ν - v) / (4 * v)) = (v + 4 + ν) / (2 * v) := by
      field_simp
      ring
    have hy0 : (0:ℝ) < 1 - 2 * -((4 + ν - v) / (4 * v)) := by rw [hy]; positivity
    have hinv : (1 - 2 * -((4 + ν - v) / (4 * v)))⁻¹ = 2 * v / (v + 4 + ν) := by
      rw [hy, inv_div]
    have hq : v < (4 + ν) * (2 * v / (v + 4 + ν)) := by
      rw [mul_div_assoc', lt_div_iff₀ (by linarith)]
      nlinarith [mul_pos hv (sub_pos.mpr h)]
    have hbr : v - (4 + ν) * (1 - 2 * -((4 + ν - v) / (4 * v)))⁻¹ < 0 := by
      rw [hinv]; linarith
    refine lt_of_lt_of_le (mul_pos_of_neg_of_neg hθ hbr) (mx_rp_sigRate_ge hy0)

end GwPaper.Mx
