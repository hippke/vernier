-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdNcxProb

/-!
# TdNcxCharFun: characteristic function of `ncxD d λ`

`charFun (ncxD d λ) t = (w^d)⁻¹ · exp((λ/2)(w⁻¹ - 1))`, `w = 1 - 2 t i`, for `d ≥ 1`.

Source: `GwQ1.charFun_ncx2` (GwQ4/CharFun.lean), the case `d = 2`; copy its proof.

Proof plan. `haveI := td_ncxD_prob d lam`; `hμ : 0 ≤ (lam : ℝ)/2`.
1. Integrability of `x ↦ cexp (t x i)` for the sum measure: `Integrable.of_bound` with bound 1
   (`Complex.norm_exp_ofReal_mul_I`), exactly as in `charFun_ncx2`.
2. `charFun_apply_real`, `rw [ncxD] at hint ⊢`, `integral_sum_measure hint`, `integral_smul_measure`,
   `← charFun_apply_real`, `GwQ1.charFun_chi2`: the `j`-th term is
   `(ofReal (poisW μ j)).toReal • ((w ^ (d - 1 + j + 1))⁻¹)`; rewrite `d - 1 + j + 1 = d + j` (`omega` with `hd`),
   `ENNReal.toReal_ofReal (GwQ1.poisW_nonneg hμ j)`, `Complex.real_smul`.
3. Series: `h0 : HasSum (fun j => (μ w⁻¹)^j / j!) (cexp (μ w⁻¹))` (`Complex.exp_eq_exp_ℂ`,
   `NormedSpace.expSeries_div_hasSum_exp`); `h1 := h0.mul_left ((w^d)⁻¹ · cexp (-μ))`; `h2`: the term-wise identity
   `poisW μ j · (w^(d+j))⁻¹ = (w^d)⁻¹ e^{-μ} (μ w⁻¹)^j / j!` (`simp only [GwQ1.poisW]; push_cast;
   generalize w = w'; rw [pow_add]; ring` — `field_simp` with `w ≠ 0` if `ring` does not close it).
4. `h2.tsum_eq`, `mul_assoc`, `← Complex.exp_add`, `congr 2`, `push_cast; ring`.
-/

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_charFun_ncxD (d : ℕ) (hd : 1 ≤ d) (lam : ℝ≥0) (t : ℝ) :
    charFun (ncxD d lam) t =
      ((1 - 2 * (t : ℂ) * I) ^ d)⁻¹ * cexp (((lam : ℝ) : ℂ) / 2 * ((1 - 2 * (t : ℂ) * I)⁻¹ - 1)) := by
  have := td_ncxD_prob d lam
  have hw0 : (1 - 2 * (t : ℂ) * I) ≠ 0 := GwQ1.w_ne_zero t
  have hμ : 0 ≤ (lam : ℝ) / 2 := by positivity
  have hint : Integrable (fun x : ℝ => cexp (t * x * I)) (ncxD d lam) := by
    refine Integrable.of_bound
      (by fun_prop : Continuous fun x : ℝ => cexp (t * x * I)).aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real]
  rw [ncxD] at hint ⊢
  rw [integral_sum_measure hint]
  simp_rw [integral_smul_measure, ← charFun_apply_real, GwQ1.charFun_chi2]
  have hterm : ∀ j : ℕ, (ENNReal.ofReal (GwQ1.poisW ((lam : ℝ) / 2) j)).toReal •
      ((1 - 2 * (t : ℂ) * I) ^ (d - 1 + j + 1))⁻¹ =
      (GwQ1.poisW ((lam : ℝ) / 2) j : ℂ) * ((1 - 2 * (t : ℂ) * I) ^ (d + j))⁻¹ := by
    intro j
    rw [ENNReal.toReal_ofReal (GwQ1.poisW_nonneg hμ j), Complex.real_smul]
    have : d - 1 + j + 1 = d + j := by omega
    rw [this]
  simp_rw [hterm]
  have h0 : HasSum (fun j : ℕ => ((((lam : ℝ) / 2 : ℝ) : ℂ) * (1 - 2 * (t : ℂ) * I)⁻¹) ^ j /
      (j.factorial : ℂ)) (cexp ((((lam : ℝ) / 2 : ℝ) : ℂ) * (1 - 2 * (t : ℂ) * I)⁻¹)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have h1 := h0.mul_left (((1 - 2 * (t : ℂ) * I) ^ d)⁻¹ * cexp (-(((lam : ℝ) / 2 : ℝ) : ℂ)))
  have h2 : HasSum (fun j : ℕ => (GwQ1.poisW ((lam : ℝ) / 2) j : ℂ) * ((1 - 2 * (t : ℂ) * I) ^ (d + j))⁻¹)
      (((1 - 2 * (t : ℂ) * I) ^ d)⁻¹ * cexp (-(((lam : ℝ) / 2 : ℝ) : ℂ)) *
        cexp ((((lam : ℝ) / 2 : ℝ) : ℂ) * (1 - 2 * (t : ℂ) * I)⁻¹)) := by
    convert h1 using 1
    funext j
    simp only [GwQ1.poisW]
    push_cast
    generalize (1 - 2 * (t : ℂ) * I) = w
    rw [pow_add]
    ring
  rw [h2.tsum_eq, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end GwPaper.Ct
