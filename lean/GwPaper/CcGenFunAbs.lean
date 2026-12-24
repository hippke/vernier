-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcDefs

/-!
# CcGenFunAbs: the Laguerre generating function as a non-negative double series (package)

Statement `cc_genfun_double_nonneg`: for `y ≥ 0`, `0 ≤ t < 1`, the family over `(k, j) ∈ ℕ × ℕ`
`y^k/k! · C(j+k+1, k+1) · t^{k+j}` has sum `e^{y t/(1-t)}/(1-t)²`.
(Grouping by `m = k + j` gives `Σ_m ccLagP m y t^m`, CcGenFun; the sign-free version is needed for absolute
convergence.) Checked numerically.

## Proof plan
1. Fibre over `k`: `Σ_j C(j + (k+1), k+1) t^j = (1-t)^{-(k+2)}` by Mathlib
   `hasSum_choose_mul_geometric_of_norm_lt_one'` (`Mathlib/Analysis/SpecificLimits/Normed.lean`; `R = ℝ`, `k+1`,
   `‖t‖ < 1`; `(1 - t)⁻¹ʳ` is `Ring.inverse`, equal to `(1-t)⁻¹` as `1 - t ≠ 0`: `Ring.inverse_eq_inv'`).
   Multiply by `y^k t^k/k!` (`HasSum.mul_left`, `pow_add`).
2. Outer sum: `Σ_k (y t)^k/k! (1-t)^{-(k+2)} = (1-t)^{-2} Σ_k (y t/(1-t))^k/k! = e^{y t/(1-t)}/(1-t)²`
   (`Real.exp_eq_exp_ℝ` + `NormedSpace.expSeries_div_hasSum_exp ℝ`, or `Real.hasSum_pow_div_factorial`-type lemma;
   `div_pow`, `mul_pow`, `HasSum.mul_left`).
3. Non-negative family: `HasSum.prod_fiberwise` needs summability of the whole family; for non-negative terms use
   `summable_prod_of_nonneg` (`Summable f ↔ (∀ k, Summable (f (k, ·))) ∧ Summable (fun k => Σ' j, f (k, j))`) with steps
   1-2, then `HasSum.prod_fiberwise` / `HasSum.unique` (or `hasSum_prod` / `Summable.hasSum_iff` + `tsum_prod'`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cc_genfun_double_nonneg {y t : ℝ} (hy : 0 ≤ y) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun p : ℕ × ℕ => y ^ p.1 / (p.1.factorial : ℝ) * ((p.2 + (p.1 + 1)).choose (p.1 + 1) : ℝ) *
        t ^ (p.1 + p.2))
      (Real.exp (y * t / (1 - t)) / (1 - t) ^ 2) := by
  have h1t : (0:ℝ) < 1 - t := by linarith
  have h1ne : (1 - t) ≠ 0 := h1t.ne'
  set f : ℕ × ℕ → ℝ := fun p => y ^ p.1 / (p.1.factorial : ℝ) * ((p.2 + (p.1 + 1)).choose (p.1 + 1) : ℝ) *
        t ^ (p.1 + p.2) with hf
  have hnn : 0 ≤ f := by
    intro p
    simp only [hf, Pi.zero_apply]
    positivity
  -- fibre sums
  have hfib : ∀ k : ℕ, HasSum (fun j => f (k, j)) (y ^ k / (k.factorial : ℝ) * t ^ k / (1 - t) ^ (k + 2)) := by
    intro k
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (k + 1)
      (r := t) (by rw [Real.norm_eq_abs, abs_of_nonneg ht0]; exact ht1)).mul_left
      (y ^ k / (k.factorial : ℝ) * t ^ k)
    convert h using 1
    · funext j
      simp only [hf, pow_add]
      ring
    · field_simp
  have hout : HasSum (fun k : ℕ => y ^ k / (k.factorial : ℝ) * t ^ k / (1 - t) ^ (k + 2))
      (Real.exp (y * t / (1 - t)) / (1 - t) ^ 2) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (y * t / (1 - t))).div_const ((1 - t) ^ 2)
    rw [← Real.exp_eq_exp_ℝ] at h
    convert h using 1
    funext k
    rw [div_pow, mul_pow]
    field_simp
    ring
  have hsum : Summable f := by
    rw [summable_prod_of_nonneg hnn]
    refine ⟨fun k => (hfib k).summable, ?_⟩
    simp only [fun k => (hfib k).tsum_eq]
    exact hout.summable
  have h2 := hsum.hasSum.prod_fiberwise (fun k => (hfib k))
  have := h2.unique hout
  rw [← this]
  exact hsum.hasSum

end GwPaper.Cr
