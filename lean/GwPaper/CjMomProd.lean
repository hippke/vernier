-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjDefs

/-!
# CjMomProd: `E(φ(s) - φ(t))ⁿ` through the phase moments (package)

`(1/4)∫∫ (φ(s) - φ(t))ⁿ ds dt = Σ_k C(n,k) (-1)^k m_{n-k} m_k` with `m_k = ½∫φ^k` (`cjm`):
`add_pow` (with `-φ(t)`), `intervalIntegral.integral_finsetSum` (twice), `intervalIntegral.integral_const_mul`,
`intervalIntegral.integral_mul_const` (the integrand `φ(s)^{n-k} · φ(t)^k` separates), continuity for integrability.
Mind the order `(-1)^k m_k m_{n-k}` in `cjDmom` (commutative: `mul_comm`; `Finset.sum_range_reflect` is not needed
because `add_pow` gives `x^k y^{n-k}` with `y = -φ(t)` — choose `x, y` to match).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cj_Dmom_eq (n : ℕ) (y : Θ) :
    (1 / 4) * ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, (cdPhi y s - cdPhi y t) ^ n = cjDmom n y := by
  have hc : Continuous (cdPhi y) := by unfold cdPhi; fun_prop
  have h1 : ∀ s : ℝ, ∫ t in (-1 : ℝ)..1, (cdPhi y s - cdPhi y t) ^ n =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (-1) ^ k * (∫ t in (-1 : ℝ)..1, cdPhi y t ^ k))
        * cdPhi y s ^ (n - k) := by
    intro s
    have e : ∀ t : ℝ, (cdPhi y s - cdPhi y t) ^ n =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * (-1) ^ k * cdPhi y s ^ (n - k)) * cdPhi y t ^ k := by
      intro t
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_eq_neg_one_mul, mul_pow]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul]; ring
    · intro k _
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum]
  · unfold cjDmom
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]
    unfold cjm
    ring
  · intro k _
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)

end GwPaper.Cr
