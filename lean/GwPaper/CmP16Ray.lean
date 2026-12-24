-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmDefs
import GwPaper.CjMomProd

/-!
# CmP16Ray: `cjP16` along rays (package)

Plan. `cdPhi (t • u) v = t * cdPhi u v` (`Pi.smul_apply`, ring), so `cjm k (t • u) = t^k * cjm k u` (`mul_pow`,
`intervalIntegral.integral_const_mul`), `cjDmom n (t • u) = t^n * cjDmom n u` (`Finset.mul_sum`, `pow_add`,
`k + (n - k) = n` for `k ≤ n`), and `cjP16` termwise. Also `cjDmom (2j) u ≥ 0` from `cj_Dmom_eq` (`CjMomProd`):
the double integral of an even power is `≥ 0` (`intervalIntegral.integral_nonneg` twice).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cm_Dmom_smul (n : ℕ) (t : ℝ) (u : Θ) : cjDmom n (t • u) = t ^ n * cjDmom n u := by
  have hphi : ∀ s : ℝ, cdPhi (t • u) s = t * cdPhi u s := by
    intro s
    unfold cdPhi
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hm : ∀ k : ℕ, cjm k (t • u) = t ^ k * cjm k u := by
    intro k
    unfold cjm
    simp_rw [hphi, mul_pow]
    rw [intervalIntegral.integral_const_mul]
    ring
  unfold cjDmom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : t ^ n = t ^ k * t ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [hm k, hm (n - k), hpow]
  ring

theorem cm_P16_smul (t : ℝ) (u : Θ) :
    cjP16 (t • u) = ∑ j ∈ Finset.range 9, (-1) ^ j / ((2 * j).factorial : ℝ) * (t ^ (2 * j) * cjDmom (2 * j) u) := by
  unfold cjP16
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cm_Dmom_smul]

end GwPaper.Cr
