-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RspDefs

/-!
# The projection onto the span of an orthonormal family (package `RspProjNorm`)

Source: `RESPFORM.md` sect. 2.3 (`P_V`). For orthonormal `e : Fin r → ℝ^ι`:
`⟨e_a, P y⟩ = ⟨e_a, y⟩`, `P (P y) = P y`, `‖P y‖² = ∑ₐ ⟨eₐ, y⟩² = rspFormSq e y`.

Proof plan.
* `rsp_proj_dot`: unfold `rspProj`; `∑ k, e a k * ∑ b, c_b * e b k = ∑ b, c_b * ∑ k, e a k * e b k` (`Finset.mul_sum`,
  `Finset.sum_comm`, `mul_left_comm`), then `he a b` and `Finset.sum_ite_eq` (`ite_mul`, `one_mul`, `zero_mul`).
* `rsp_proj_idem`: `funext i`; unfold `rspProj` and rewrite the inner sums with `rsp_proj_dot`.
* `rsp_projNorm`: `∑ i, (P y i)² = ∑ i, P y i * ∑ a, c_a e a i = ∑ a, c_a ∑ i, e a i * P y i` (`sq`, `Finset.mul_sum`,
  `Finset.sum_comm`) `= ∑ a, c_a * c_a` by `rsp_proj_dot`; `sq`.
* `rsp_formSq_nonneg`: `Finset.sum_nonneg` + `sq_nonneg`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pairing of an orthonormal vector `e a` with the projection: `⟨e_a, P y⟩ = ⟨e_a, y⟩`. -/
theorem rsp_proj_dot {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) (y : ι → ℝ) (a : Fin r) :
    ∑ k, e a k * rspProj e y k = ∑ k, e a k * y k := by
  calc ∑ k, e a k * rspProj e y k
      = ∑ k, ∑ b, (∑ j, e b j * y j) * (e a k * e b k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold rspProj
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ b, ∑ k, (∑ j, e b j * y j) * (e a k * e b k) := Finset.sum_comm
    _ = ∑ b, (∑ j, e b j * y j) * ∑ k, e a k * e b k := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ b, (∑ j, e b j * y j) * (if a = b then 1 else 0) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [he a b]
    _ = ∑ k, e a k * y k := by
        simp [mul_ite]

/-- Projection is idempotent: `P (P y) = P y`. -/
theorem rsp_proj_idem {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) (y : ι → ℝ) :
    rspProj e (rspProj e y) = rspProj e y := by
  funext i
  show ∑ a, (∑ k, e a k * rspProj e y k) * e a i = ∑ a, (∑ k, e a k * y k) * e a i
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rsp_proj_dot he y a]

/-- Norm of the projection: `‖P y‖² = ∑ₐ ⟨eₐ, y⟩² = rspFormSq e y`. -/
theorem rsp_projNorm {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) (y : ι → ℝ) :
    ∑ i, rspProj e y i ^ 2 = rspFormSq e y := by
  have key : ∀ a, ∑ i, e a i * rspProj e y i = ∑ k, e a k * y k := fun a => rsp_proj_dot he y a
  calc ∑ i, rspProj e y i ^ 2
      = ∑ i, rspProj e y i * ∑ a, (∑ k, e a k * y k) * e a i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq]
        rfl
    _ = ∑ i, ∑ a, (∑ k, e a k * y k) * (e a i * rspProj e y i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a, ∑ i, (∑ k, e a k * y k) * (e a i * rspProj e y i) := Finset.sum_comm
    _ = ∑ a, (∑ k, e a k * y k) * ∑ i, e a i * rspProj e y i := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ a, (∑ k, e a k * y k) * ∑ k, e a k * y k := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [key a]
    _ = rspFormSq e y := by
        unfold rspFormSq
        refine Finset.sum_congr rfl fun a _ => by ring

/-- `rspFormSq` is nonnegative (a sum of squares). -/
theorem rsp_formSq_nonneg {r : ℕ} (e : Fin r → ι → ℝ) (y : ι → ℝ) : 0 ≤ rspFormSq e y := by
  unfold rspFormSq
  exact Finset.sum_nonneg fun a _ => sq_nonneg _

end GwExponent.Algebra
