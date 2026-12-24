-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfTruncInt

/-!
# CfTruncChaos: `chaosCoef h m = (e^{-65} cfProjR m)² / (m+1)`

`∫_{x>0} h(2x) L_m^{(1)}(x) x e^{-x} = Σ_{k≤m} (-1)^k C(m+1,m-k)/k! Σ_j ŵ_j/(j+1)! G_{j+k+1} = e^{-65} cfProjR m`.

## Plan
`unfold chaosCoef lagL`; the integrand is `if 2x ≤ 130 then f x else 0` with
`f x = Σ_j Σ_k (ŵ_j/(j+1)!) ((-1)^k C(m+1, m-k)/k!) x^{j+k+1} e^{-x}` (`Finset.sum_mul_sum`, `ring`);
`cf_setIntegral_trunc`, `cf_intervalIntegral_poly` twice (inner sum over `j`, outer over `k`), `Finset.sum_comm`,
`cfPp k` and `cfSx`, `exp(-65) exp 65 = 1`; finally `congr 1` on the square.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private lemma cfch_inner (J k : ℕ) : Continuous fun x : ℝ =>
    ∑ j ∈ Finset.range J, (cfWhat j / ((j + 1).factorial : ℝ)) * (x ^ (j + k + 1) * Real.exp (-x)) := by
  apply continuous_finsetSum
  intro j _
  fun_prop

private lemma cfch_cont (m J : ℕ) : Continuous fun x : ℝ => ∑ k ∈ Finset.range (m + 1),
    ((-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) / (k.factorial : ℝ)) *
      ∑ j ∈ Finset.range J, (cfWhat j / ((j + 1).factorial : ℝ)) * (x ^ (j + k + 1) * Real.exp (-x)) := by
  refine continuous_finsetSum _ fun k _ => continuous_const.mul (cfch_inner J k)

theorem cf_chaos_eq (m : ℕ) :
    chaosCoef (htr 130 cfWhat 100) m = (Real.exp (-65) * cfProjR m) ^ 2 / ((m : ℝ) + 1) := by
  have hint : (fun x : ℝ => htr 130 cfWhat 100 (2 * x) * lagL m x * x * Real.exp (-x)) =
      fun x : ℝ => if 2 * x ≤ 130 then ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) / (k.factorial : ℝ)) *
          ∑ j ∈ Finset.range 100,
            (cfWhat j / ((j + 1).factorial : ℝ)) * (x ^ (j + k + 1) * Real.exp (-x)) else 0 := by
    funext x
    rw [cf_htr_two_mul]
    split_ifs
    · unfold lagL
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show x ^ (j + k + 1) = x ^ j * x ^ k * x by ring]
      ring
    · simp
  have hcont := cfch_cont m 100
  have hexp : Real.exp (-65) * Real.exp 65 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hI : ∫ x in Ioi (0 : ℝ), htr 130 cfWhat 100 (2 * x) * lagL m x * x * Real.exp (-x) =
      Real.exp (-65) * cfProjR m := by
    rw [hint, cf_setIntegral_trunc _ hcont, intervalIntegral.integral_finsetSum]
    · have h2 : ∀ k ∈ Finset.range (m + 1),
          ∫ x in (0 : ℝ)..65, ((-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) / (k.factorial : ℝ)) *
            ∑ j ∈ Finset.range 100,
              (cfWhat j / ((j + 1).factorial : ℝ)) * (x ^ (j + k + 1) * Real.exp (-x)) =
          ((-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) / (k.factorial : ℝ)) *
            ∑ j ∈ Finset.range 100, (cfWhat j / ((j + 1).factorial : ℝ)) * cfG (j + k + 1) := by
        intro k _
        rw [intervalIntegral.integral_const_mul,
          cf_intervalIntegral_poly (Finset.range 100) (fun j => cfWhat j / ((j + 1).factorial : ℝ))
            (fun j => j + k + 1)]
      rw [Finset.sum_congr rfl h2]
      unfold cfProjR
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cfPp, cfJ, cfSx]
      have e : ∑ j ∈ Finset.range 100, cfWhat j / ((j + 1).factorial : ℝ) * (Real.exp 65 * cfG (j + k + 1)) =
          Real.exp 65 * ∑ j ∈ Finset.range 100, cfWhat j / ((j + 1).factorial : ℝ) * cfG (j + k + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      linear_combination (-((-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) / (k.factorial : ℝ) *
        ∑ j ∈ Finset.range 100, cfWhat j / ((j + 1).factorial : ℝ) * cfG (j + k + 1))) * hexp
    · intro k _
      exact (continuous_const.mul (cfch_inner 100 k)).intervalIntegrable _ _
  unfold chaosCoef
  rw [hI]

end GwPaper.Cr
