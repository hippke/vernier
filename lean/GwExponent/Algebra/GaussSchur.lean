-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# The banded Schur test (package `GaussSchur`, GE L2)

Source: GE.md Thm 2.1 Step 5 and sect. 7 L2. A symmetric kernel `0 ≤ W ≤ 1` with at most `Kc` non-zero entries per row
(inside an index set `K`) satisfies `∑_{i,j ∈ K} y_i y_j W_ij ≤ Kc ∑_{i∈K} y_i²` for `y ≥ 0`; the complex Hermitian form
`|x* M x| ≤ Kc |x|²` follows for `‖M_ij‖ ≤ 1` with `≤ Kc` non-zero entries per row.

Proof plan.
* `schur_real`: `y_i y_j ≤ (y_i² + y_j²)/2` (`two_mul_le_add_sq`), so the double sum is at most
  `(1/2)∑_i y_i² ∑_j W_ij + (1/2)∑_j y_j² ∑_i W_ij` (`Finset.sum_comm`, symmetry `hsymm`). Row sums:
  `∑_{j∈K} W_ij ≤ ∑_{j ∈ K.filter (W i j ≠ 0)} 1 = card ≤ Kc` (`Finset.sum_filter_ne_zero`, `W ≤ 1`).
  Empty `K`: both sides `0`.
* `schur_herm`: expand `star x ⬝ᵥ M *ᵥ x = ∑_i ∑_j star (x i) * M i j * x j` (`Matrix.dotProduct`, `Matrix.mulVec`,
  `Finset.mul_sum`), triangle inequality (`norm_sum_le`, `norm_mul`, `norm_star`), then `schur_real` with
  `W i j = ‖M i j‖` (symmetric: `hH.apply`, `norm_star`), `y = ‖x ·‖`, `K = univ`; `M i j ≠ 0 ↔ ‖M i j‖ ≠ 0`.
-/

open Finset Matrix

namespace GwExponent.Algebra

theorem schur_real {n : ℕ} (W : Fin n → Fin n → ℝ) (K : Finset (Fin n)) {Kc : ℝ}
    (hW0 : ∀ i j, 0 ≤ W i j) (hW1 : ∀ i j, W i j ≤ 1) (hsymm : ∀ i j, W i j = W j i)
    (hrow : ∀ i ∈ K, ((K.filter (fun j => W i j ≠ 0)).card : ℝ) ≤ Kc)
    (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∑ i ∈ K, ∑ j ∈ K, y i * y j * W i j ≤ Kc * ∑ i ∈ K, y i ^ 2 := by
  -- Row sums of the kernel over `K` are at most `Kc`.
  have hrowsum : ∀ i ∈ K, ∑ j ∈ K, W i j ≤ Kc := by
    intro i hi
    calc ∑ j ∈ K, W i j = ∑ j ∈ K.filter (fun j => W i j ≠ 0), W i j :=
          (Finset.sum_filter_ne_zero _).symm
      _ ≤ ∑ j ∈ K.filter (fun j => W i j ≠ 0), (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => hW1 i j)
      _ = ((K.filter (fun j => W i j ≠ 0)).card : ℝ) := by simp
      _ ≤ Kc := hrow i hi
  -- Symmetry: the two halves of `(y_i² + y_j²)` give the same double sum.
  have hb : ∑ i ∈ K, ∑ j ∈ K, y j ^ 2 * W i j = ∑ i ∈ K, ∑ j ∈ K, y i ^ 2 * W i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hsymm i j]
  -- Pointwise `2 y_i y_j W_ij ≤ (y_i² + y_j²) W_ij`.
  have key : 2 * ∑ i ∈ K, ∑ j ∈ K, y i * y j * W i j
      ≤ ∑ i ∈ K, ∑ j ∈ K, (y i ^ 2 * W i j + y j ^ 2 * W i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have h := mul_le_mul_of_nonneg_right (two_mul_le_add_sq (y i) (y j)) (hW0 i j)
    nlinarith [h]
  have hsplit : ∑ i ∈ K, ∑ j ∈ K, (y i ^ 2 * W i j + y j ^ 2 * W i j)
      = 2 * ∑ i ∈ K, ∑ j ∈ K, y i ^ 2 * W i j := by
    simp only [Finset.sum_add_distrib, hb]
    ring
  have hrow2 : ∑ i ∈ K, ∑ j ∈ K, y i ^ 2 * W i j ≤ Kc * ∑ i ∈ K, y i ^ 2 := by
    calc ∑ i ∈ K, ∑ j ∈ K, y i ^ 2 * W i j = ∑ i ∈ K, y i ^ 2 * ∑ j ∈ K, W i j := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ i ∈ K, y i ^ 2 * Kc :=
          Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hrowsum i hi) (sq_nonneg _))
      _ = Kc * ∑ i ∈ K, y i ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  linarith

/-- GE sect. 7, L2. -/
theorem schur_herm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (Kc : ℝ) (h1 : ∀ i j, ‖M i j‖ ≤ 1)
    (hrow : ∀ i, ((univ.filter (fun j => M i j ≠ 0)).card : ℝ) ≤ Kc) (hH : M.IsHermitian)
    (x : Fin n → ℂ) :
    ‖star x ⬝ᵥ M.mulVec x‖ ≤ Kc * ∑ i, ‖x i‖ ^ 2 := by
  -- Expand the quadratic form as a double sum.
  have hexp : star x ⬝ᵥ M.mulVec x = ∑ i, ∑ j, star (x i) * M i j * x j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, Pi.star_apply]
  -- The kernel `‖M i j‖` is symmetric, bounded by `1`, with `≤ Kc` non-zero entries per row.
  have hsymm : ∀ i j, ‖M i j‖ = ‖M j i‖ := by
    intro i j
    rw [← hH.apply i j]
    exact norm_star _
  have hrow' : ∀ i ∈ (univ : Finset (Fin n)),
      ((univ.filter (fun j => ‖M i j‖ ≠ 0)).card : ℝ) ≤ Kc := by
    intro i _
    have hf : univ.filter (fun j => ‖M i j‖ ≠ 0) = univ.filter (fun j => M i j ≠ 0) :=
      Finset.filter_congr (fun j _ => norm_ne_zero_iff)
    rw [hf]
    exact hrow i
  rw [hexp]
  calc ‖∑ i, ∑ j, star (x i) * M i j * x j‖
      ≤ ∑ i, ∑ j, ‖x i‖ * ‖x j‖ * ‖M i j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, norm_star]
        ring_nf
        rfl
    _ ≤ Kc * ∑ i, ‖x i‖ ^ 2 :=
        schur_real (fun i j => ‖M i j‖) univ (fun i j => norm_nonneg _) h1 hsymm hrow'
          (fun i => ‖x i‖) (fun i => norm_nonneg _)

end GwExponent.Algebra
