-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs

/-!
# MxUnionLimit — the union bound vanishes or explodes according to I(v) vs log(2δ+1) (target 4)

**Statements.** `unionVal n δ N v = n (2δ+1)^N exp(-(N+1) I(v))`:
* if `log(2δ+1) < I(v)`, then `unionVal n δ N v → 0` as `N → ∞`;
* if `I(v) < log(2δ+1)` and `n ≥ 1`, then `unionVal n δ N v → ∞`.
So a union-bound certificate at fixed false-alarm level is possible for all long spans only with per-segment
level `v ≥ v_δ` (with `MxRateMono`: `I(v) > log(2δ+1) ↔ v > v_δ` for `v ≥ 4`).

**Proof plan.** `(2δ+1)^N = exp(N log(2δ+1))` (`Real.exp_log`, `Real.exp_nat_mul` / `Real.rpow_natCast`), so
`unionVal = n exp(-I(v)) · exp(N (log(2δ+1) - I(v)))`. With `a = log(2δ+1) - I(v)`:
`a < 0`: `Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg ...)`, times a constant
(`Tendsto.const_mul`, `mul_zero`). `a > 0`: `Real.tendsto_exp_atTop.comp (...const_mul_atTop ...)`, times the
positive constant `n exp(-I(v))` (`Tendsto.const_mul_atTop`). Rewrite with `Filter.Tendsto.congr` and `funext`.


-/

noncomputable section

namespace GwPaper.Mx

open Real Filter Topology

lemma mx_unionVal_eq (n δ N : ℕ) (v : ℝ) :
    unionVal n δ N v = ((n : ℝ) * Real.exp (-chiRate v)) *
      Real.exp ((N : ℝ) * (Real.log (2 * (δ : ℝ) + 1) - chiRate v)) := by
  have hpos : (0 : ℝ) < 2 * (δ : ℝ) + 1 := by positivity
  have hpow : (2 * (δ : ℝ) + 1) ^ N = Real.exp ((N : ℝ) * Real.log (2 * (δ : ℝ) + 1)) := by
    rw [Real.exp_natCast_mul, Real.exp_log hpos]
  have e : Real.exp ((N : ℝ) * Real.log (2 * (δ : ℝ) + 1)) *
      Real.exp (-((N : ℝ) + 1) * chiRate v) =
      Real.exp (-chiRate v) * Real.exp ((N : ℝ) * (Real.log (2 * (δ : ℝ) + 1) - chiRate v)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold unionVal
  rw [hpow]
  linear_combination (n : ℝ) * e

theorem mx_unionVal_tendsto_zero (n δ : ℕ) {v : ℝ} (h : Real.log (2 * δ + 1) < chiRate v) :
    Tendsto (fun N : ℕ => unionVal n δ N v) atTop (𝓝 0) := by
  have ha : Real.log (2 * (δ : ℝ) + 1) - chiRate v < 0 := by linarith
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) * (Real.log (2 * (δ : ℝ) + 1) - chiRate v)) atTop atBot :=
    tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg ha
  have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul ((n : ℝ) * Real.exp (-chiRate v))
  rw [mul_zero] at h2
  exact Tendsto.congr (fun N => (mx_unionVal_eq n δ N v).symm) h2

theorem mx_unionVal_tendsto_top {n : ℕ} (hn : 1 ≤ n) (δ : ℕ) {v : ℝ}
    (h : chiRate v < Real.log (2 * δ + 1)) :
    Tendsto (fun N : ℕ => unionVal n δ N v) atTop atTop := by
  have ha : 0 < Real.log (2 * (δ : ℝ) + 1) - chiRate v := by linarith
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) * (Real.log (2 * (δ : ℝ) + 1) - chiRate v)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ha
  have hC : (0 : ℝ) < (n : ℝ) * Real.exp (-chiRate v) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Real.exp_pos _)
  have h2 := (Real.tendsto_exp_atTop.comp h1).const_mul_atTop hC
  exact Tendsto.congr (fun N => (mx_unionVal_eq n δ N v).symm) h2

end GwPaper.Mx
