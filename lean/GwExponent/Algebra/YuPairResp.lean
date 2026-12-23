-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuDefs

/-!
# Part Yu, package `YuPairResp`: the quadratic form of the rank-two gate matrix

Statement.
* `yu_pairMat_qf`: `xᵀ ((vvᵀ + wwᵀ)/√2) x = (⟪v,x⟫² + ⟪w,x⟫²)/√2`.

Proof plan.
* `unfold qf yuPairMat`; `simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]`.
* `⟪v, x⟫ = ∑ a, v a * x a` (`PiLp.inner_apply`, `RCLike.inner_apply`, `conj_trivial`, `mul_comm`), then
  `sq`, `Finset.sum_mul_sum` (`(∑ f)(∑ g) = ∑∑ f g`), `Finset.sum_add_distrib`, `Finset.sum_div` / `Finset.mul_sum`,
  and termwise `ring` under `Finset.sum_congr rfl` (twice).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

variable {d : ℕ}

/-- The Euclidean inner product on `Sp d` as a coordinate sum `∑ a, u a * x a`. -/
private lemma yu_inner_coord (u x : Sp d) : inner ℝ u x = ∑ a, u a * x a := by
  simp [PiLp.inner_apply, mul_comm]

theorem yu_pairMat_qf (v w x : Sp d) :
    qf (yuPairMat v w) x = (inner ℝ v x ^ 2 + inner ℝ w x ^ 2) / Real.sqrt 2 := by
  rw [yu_inner_coord v, yu_inner_coord w]
  unfold qf yuPairMat
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [sq, sq, div_eq_mul_inv, mul_comm, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end GwExponent.Algebra
