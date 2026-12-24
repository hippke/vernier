-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScDefs

/-!
# Sc package `ScChiTail`: `0 ≤ 1 - chiSf n t ≤ (t/2)^{n+1}/(n+1)!`

`chiSf n t = e^{-x} Σ_{i ≤ n} x^i/i!` (`x = t/2`), so `1 - chiSf n t = e^{-x} Σ_{i > n} x^i/i!` and
`Σ_{i ≥ n+1} x^i/i! ≤ x^{n+1}/(n+1)! · Σ_j x^j/j! = x^{n+1}/(n+1)! · e^x` (`(n+1+j)! ≥ (n+1)! j!`).
Also `tailPoly n t ≤ e^{t/2}` (partial sums of the exponential series with nonnegative terms).

Source: the S2 certificate verifier step 4 (energy tail uses `P(k+3,x) ≤ x^{k+3}/(k+3)!`).

## Proof plan
* `sc_tailPoly_le_exp`: `Real.sum_le_exp_of_nonneg`-type lemma: `Real.exp x = ∑' x^i/i!`
  (`Real.exp_eq_exp_ℝ`, `NormedSpace.expSeries_div_hasSum_exp`) and `sum_le_hasSum` with nonneg terms
  (`x = t/2 ≥ 0`). (Mathlib may have `Real.sum_le_exp_of_nonneg`; search first.)
* `sc_one_sub_chiSf_nonneg`: `GwQ1.chiSf_le_one` (in `GwQ1/MaxTest.lean`) or from the previous item.
* `sc_one_sub_chiSf_le`: `1 - chiSf n t = e^{-x} (e^x - tailPoly n t) = e^{-x} ∑' i, x^{i+n+1}/(i+n+1)!`
  (`HasSum` of the exponential series, `sum_add_tsum_nat_add`), termwise `x^{i+n+1}/(i+n+1)! ≤
  x^{n+1}/(n+1)! · x^i/i!` (`Nat.factorial_mul_factorial_le_factorial_add` / `Nat.add_factorial_le_factorial_add`),
  so the tsum is `≤ x^{n+1}/(n+1)! e^x`; multiply by `e^{-x}`.
-/

open Real GwQ1

namespace GwPaper.Sg

theorem sc_tailPoly_le_exp (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : tailPoly n t ≤ Real.exp (t / 2) := by
  unfold tailPoly
  exact Real.sum_le_exp_of_nonneg (by linarith) (n + 1)

/-- Tail of the exponential series: `e^x - Σ_{i ≤ n} x^i/i! ≤ x^{n+1}/(n+1)! · e^x` for `x ≥ 0`. -/
theorem sc_tail_sum_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - ∑ i ∈ Finset.range (n + 1), x ^ i / (i.factorial : ℝ)
      ≤ x ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp x := by
  have hs : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hle : HasSum (fun k : ℕ => x ^ (k + (n + 1)) / ((k + (n + 1)).factorial : ℝ))
      (Real.exp x - ∑ i ∈ Finset.range (n + 1), x ^ i / (i.factorial : ℝ)) :=
    (hasSum_nat_add_iff' (n + 1)).mpr hs
  have hg := hs.mul_left (x ^ (n + 1) / ((n + 1).factorial : ℝ))
  refine hasSum_le (fun k => ?_) hle hg
  have hF : (0 : ℝ) < ((k + (n + 1)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hAB : (0 : ℝ) < ((n + 1).factorial : ℝ) * (k.factorial : ℝ) :=
    mul_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)
  have hfac : ((n + 1).factorial : ℝ) * (k.factorial : ℝ) ≤ ((k + (n + 1)).factorial : ℝ) := by
    have h : (n + 1).factorial * k.factorial ≤ (k + (n + 1)).factorial := by
      rw [add_comm k]
      exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
    exact_mod_cast h
  have hxk : 0 ≤ x ^ k * x ^ (n + 1) := mul_nonneg (pow_nonneg hx _) (pow_nonneg hx _)
  rw [div_mul_div_comm, div_le_div_iff₀ hF hAB, pow_add x k (n + 1)]
  calc x ^ k * x ^ (n + 1) * (((n + 1).factorial : ℝ) * (k.factorial : ℝ))
      ≤ x ^ k * x ^ (n + 1) * ((k + (n + 1)).factorial : ℝ) :=
        mul_le_mul_of_nonneg_left hfac hxk
    _ = x ^ (n + 1) * x ^ k * ((k + (n + 1)).factorial : ℝ) := by ring

theorem sc_one_sub_chiSf_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - chiSf n t := by
  unfold chiSf
  have h := sc_tailPoly_le_exp n ht
  have hpos : 0 < Real.exp (-(t / 2)) := Real.exp_pos _
  have he : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 := mul_le_mul_of_nonneg_left h hpos.le
  linarith

theorem sc_one_sub_chiSf_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    1 - chiSf n t ≤ (t / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have h := sc_tail_sum_le n (x := t / 2) (by linarith)
  have hpos : 0 < Real.exp (-(t / 2)) := Real.exp_pos _
  have he : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 := mul_le_mul_of_nonneg_left h hpos.le
  unfold chiSf tailPoly
  calc 1 - Real.exp (-(t / 2)) * ∑ i ∈ Finset.range (n + 1), (t / 2) ^ i / (i.factorial : ℝ)
      = Real.exp (-(t / 2)) * (Real.exp (t / 2) - ∑ i ∈ Finset.range (n + 1), (t / 2) ^ i / (i.factorial : ℝ)) := by
        rw [mul_sub, he]
    _ ≤ Real.exp (-(t / 2)) * ((t / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp (t / 2)) := h2
    _ = (t / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        linear_combination (t / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * he

end GwPaper.Sg
