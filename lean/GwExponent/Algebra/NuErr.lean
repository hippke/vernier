-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSymT

/-!
# The response of an error tensor (package `NuErr`)

Source: NORMN.md Thm 4 proof: "(F) with `k = j ≥ 8` and Cauchy-Schwarz give
`E_θ |⟨E_j, μ^{⊗j}⟩| ≤ (C_0 h^{2j} ‖E_j‖²/N)^{1/2}`".

Statement `nu_err_resp`: if `FrameBound μ j K` and `K ≥ 0`, then `eθ |tEval E (μ θ)| ≤ √K ‖E‖`.

Proof plan. If `Θ` is empty, `eθ = 0` (division by `0`), and the right side is `≥ 0`. Otherwise Jensen /
Cauchy-Schwarz for the uniform average: `(eθ |X|)² ≤ eθ X²` (`inner_mul_le_norm_mul_norm` or
`Finset.sum_mul_sq_le_sq_mul_sq` with weights `1`, or `sq_sum_le_card_mul_sum_sq`); `eθ X² ≤ K ‖E‖²` is the frame
bound with `c = E` (unfold `FrameBound tEval eθ`, the sums agree with `∏ t, μ θ (w t)`); conclude with
`Real.le_sqrt`, `Real.sqrt_mul`, `Real.sqrt_sq` (`tNorm = √tNormSq`, `abs_nonneg`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] {j : ℕ}

theorem nu_err_resp (μ : Θ → ι → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ j K) (E : (Fin j → ι) → ℝ) :
    eθ (fun θ => |tEval E (μ θ)|) ≤ Real.sqrt K * tNorm E := by
  have htn : 0 ≤ tNorm E := Real.sqrt_nonneg _
  have hK2 : eθ (fun θ => tEval E (μ θ) ^ 2) ≤ K * tNormSq E := hF E
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with hn | hn
  · -- no parameters: `eθ = 0` by division by zero
    have h0 : eθ (fun θ => |tEval E (μ θ)|) = 0 := by
      simp [eθ, hn]
    rw [h0]
    exact mul_nonneg (Real.sqrt_nonneg _) htn
  · have hnpos : (0 : ℝ) < (Fintype.card Θ : ℝ) := by exact_mod_cast hn
    have hm0 : 0 ≤ eθ (fun θ => |tEval E (μ θ)|) := by
      unfold eθ
      exact div_nonneg (Finset.sum_nonneg (fun θ _ => abs_nonneg _)) (Nat.cast_nonneg _)
    -- Jensen / Cauchy-Schwarz for the uniform average: `(eθ |X|)² ≤ eθ X²`
    have hJ : eθ (fun θ => |tEval E (μ θ)|) ^ 2 ≤ eθ (fun θ => tEval E (μ θ) ^ 2) := by
      have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Θ))
        (f := fun θ => |tEval E (μ θ)|)
      simp only [sq_abs, Finset.card_univ] at hCS
      unfold eθ
      rw [div_pow, div_le_div_iff₀ (by positivity) hnpos]
      have hmul := mul_le_mul_of_nonneg_right hCS hnpos.le
      nlinarith [hmul]
    calc eθ (fun θ => |tEval E (μ θ)|)
        = Real.sqrt (eθ (fun θ => |tEval E (μ θ)|) ^ 2) := (Real.sqrt_sq hm0).symm
      _ ≤ Real.sqrt (K * tNormSq E) := Real.sqrt_le_sqrt (le_trans hJ hK2)
      _ = Real.sqrt K * tNorm E := by
        unfold tNorm
        exact Real.sqrt_mul hK _

end GwExponent.Algebra
