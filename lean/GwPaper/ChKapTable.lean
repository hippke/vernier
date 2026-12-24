-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChLegOrth

/-!
# Ch: the Legendre triple products in closed form

`E[p_{a+1} p_{b+1} p_{j+1}] = chKap a b j = √((2a+3)(2b+3)(2j+3)) · chKapR a b j` (54 cases; table checked, max error 1e-51).

## Proof plan
`fin_cases a <;> fin_cases b <;> fin_cases j`; pull the three square roots out
(`chLegN j s = √(2j+1) * chLegP j s`, `Real.sqrt_mul`), expand `chLegP · chLegP · chLegP` into a polynomial of degree
`≤ 9` (`ring_nf`), `ch_avg_poly` (degree `≤ 12` is covered), `norm_num [chKapR]`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-- Factor the square roots of the orthonormalisation out of a triple product. -/
theorem ch_tri_split (x y z : ℕ) :
    chAvg (fun s => chLegN x s * chLegN y s * chLegN z s) =
      Real.sqrt ((2 * (x : ℝ) + 1) * (2 * (y : ℝ) + 1) * (2 * (z : ℝ) + 1)) *
        chAvg (fun s => chLegP x s * chLegP y s * chLegP z s) := by
  have hx : (0 : ℝ) ≤ 2 * (x : ℝ) + 1 := by positivity
  have hy : (0 : ℝ) ≤ 2 * (y : ℝ) + 1 := by positivity
  have hz : (0 : ℝ) ≤ 2 * (z : ℝ) + 1 := by positivity
  have hsq : Real.sqrt ((2 * (x : ℝ) + 1) * (2 * (y : ℝ) + 1) * (2 * (z : ℝ) + 1)) =
      Real.sqrt (2 * (x : ℝ) + 1) * Real.sqrt (2 * (y : ℝ) + 1) * Real.sqrt (2 * (z : ℝ) + 1) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hx]
  have hfun : (fun s => chLegN x s * chLegN y s * chLegN z s) =
      fun s => Real.sqrt ((2 * (x : ℝ) + 1) * (2 * (y : ℝ) + 1) * (2 * (z : ℝ) + 1)) *
        (chLegP x s * chLegP y s * chLegP z s) := by
    funext s
    rw [hsq]
    unfold chLegN
    ring
  rw [hfun]
  unfold chAvg
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The 54 rational Legendre triple averages `E[P_{a+1} P_{b+1} P_{j+1}] = chKapR a b j`, by expanding the
product into monomials and integrating each monomial (`ring_nf`, then `integral_pow`). -/
theorem ch_tri_rat (a b : Fin 3) (j : Fin 6) :
    chAvg (fun s => chLegP (a.val + 1) s * chLegP (b.val + 1) s * chLegP (j.val + 1) s) = (chKapR a b j : ℝ) := by
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    (unfold chAvg; norm_num [chLegP, chKapR]; ring_nf;
     simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
       [intervalIntegral.integral_add, intervalIntegral.integral_sub,
        integral_pow, intervalIntegral.integral_mul_const]
     norm_num)

theorem ch_kap_eq (a b : Fin 3) (j : Fin 6) :
    chAvg (fun s => chLegN (a.val + 1) s * chLegN (b.val + 1) s * chLegN (j.val + 1) s) = chKap a b j := by
  rw [ch_tri_split, ch_tri_rat]
  unfold chKap
  congr 2
  push_cast
  ring

end GwPaper.Cr
