-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CjdOrtho

/-!
# Cjd: correlation with a low-dimensional subspace (core inequality of CONJD Thm C)

Statement (`cjd_proj_bound`): let `x t ∈ U` (`t ∈ s`) and suppose `∑_{t∈s} (u ⬝ᵥ y t)^2 ≤ L (u ⬝ᵥ u)` for every
`u ∈ U` (operator-norm bound of the columns `y t`). Then
`(∑_{t∈s} x t ⬝ᵥ y t)^2 ≤ (∑_{t∈s} x t ⬝ᵥ x t) · (dim U · L)`.
(CONJD Thm C, steps 2-5 for one size `k`, with weights `w = 1`: `‖Π X‖_F² ≤ rank Π · ‖X‖_op²`.)

Proof plan (about 70 lines).
* `obtain ⟨e, heU, hon, hpars⟩ := cjd_orthonormal U`; `r := finrank U`.
* `x t ⬝ᵥ y t = ∑_i (x t ⬝ᵥ e i)(e i ⬝ᵥ y t)` (`hpars`); the double sum over `s ×ˢ univ`
  (`Finset.sum_product`); Cauchy-Schwarz `Finset.sum_mul_sq_le_sq_mul_sq` on `s ×ˢ univ`.
* `∑_t ∑_i (x t ⬝ᵥ e i)^2 = ∑_t x t ⬝ᵥ x t`: `hpars (x t) (hx t) (x t)` and `dotProduct_comm`.
* `∑_i ∑_t (e i ⬝ᵥ y t)^2 ≤ ∑_i L (e i ⬝ᵥ e i) = r L` (`Finset.sum_comm`, `hL (e i) (heU i)`, `dotProduct_comm`,
  `hon i i`, `Finset.sum_const`, `card_fin`).
-/

open Finset

namespace GwExponent.Algebra

theorem cjd_proj_bound {ι T : Type*} [Fintype ι] [DecidableEq ι] (U : Submodule ℝ (ι → ℝ))
    (s : Finset T) (x y : T → ι → ℝ) (hx : ∀ t ∈ s, x t ∈ U) (L : ℝ)
    (hL : ∀ u ∈ U, ∑ t ∈ s, (u ⬝ᵥ y t) ^ 2 ≤ L * (u ⬝ᵥ u)) :
    (∑ t ∈ s, x t ⬝ᵥ y t) ^ 2 ≤ (∑ t ∈ s, x t ⬝ᵥ x t) * ((Module.finrank ℝ U : ℝ) * L) := by
  obtain ⟨e, heU, hon, hpars⟩ := cjd_orthonormal U
  -- Parseval for each `t`, with the coefficients `a t i = x t ⬝ᵥ e i` and `b t i = e i ⬝ᵥ y t`.
  have hxy : ∀ t ∈ s, x t ⬝ᵥ y t = ∑ i, (x t ⬝ᵥ e i) * (e i ⬝ᵥ y t) :=
    fun t ht => hpars (x t) (hx t ht) (y t)
  have hxx : ∀ t ∈ s, x t ⬝ᵥ x t = ∑ i, (x t ⬝ᵥ e i) ^ 2 := by
    intro t ht
    rw [hpars (x t) (hx t ht) (x t)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_comm (e i) (x t), sq]
  -- Sum of squared coefficients over `s × Fin r` is the total `∑ x t ⬝ᵥ x t`.
  have hA : ∑ p ∈ s ×ˢ (univ : Finset (Fin (Module.finrank ℝ U))), (x p.1 ⬝ᵥ e p.2) ^ 2
      = ∑ t ∈ s, x t ⬝ᵥ x t := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun t ht => (hxx t ht).symm
  -- Each `e i` is a unit vector in `U`, so `hL` bounds the column sums of `b`.
  have hB : ∑ i : Fin (Module.finrank ℝ U), ∑ t ∈ s, (e i ⬝ᵥ y t) ^ 2
      ≤ ∑ _i : Fin (Module.finrank ℝ U), L := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := hL (e i) (heU i)
    rw [hon i i, if_pos rfl, mul_one] at h
    exact h
  have hC : ∑ _i : Fin (Module.finrank ℝ U), L = (Module.finrank ℝ U : ℝ) * L := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hB' : ∑ p ∈ s ×ˢ (univ : Finset (Fin (Module.finrank ℝ U))), (e p.2 ⬝ᵥ y p.1) ^ 2
      ≤ (Module.finrank ℝ U : ℝ) * L := by
    rw [Finset.sum_product, Finset.sum_comm]
    exact hB.trans hC.le
  -- Pointwise identity `∑ t ∈ s, x t ⬝ᵥ y t = ∑ p, a p * b p`.
  have hsum : ∑ t ∈ s, x t ⬝ᵥ y t
      = ∑ p ∈ s ×ˢ (univ : Finset (Fin (Module.finrank ℝ U))), (x p.1 ⬝ᵥ e p.2) * (e p.2 ⬝ᵥ y p.1) := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun t ht => hxy t ht
  -- Cauchy-Schwarz over `s × Fin r`.
  have hCS : (∑ p ∈ s ×ˢ (univ : Finset (Fin (Module.finrank ℝ U))), (x p.1 ⬝ᵥ e p.2) * (e p.2 ⬝ᵥ y p.1)) ^ 2
      ≤ (∑ p ∈ s ×ˢ (univ : Finset (Fin (Module.finrank ℝ U))), (x p.1 ⬝ᵥ e p.2) ^ 2)
        * (∑ p ∈ s ×ˢ (univ : Finset (Fin (Module.finrank ℝ U))), (e p.2 ⬝ᵥ y p.1) ^ 2) := by
    have key := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ (univ : Finset (Fin (Module.finrank ℝ U))))
      (fun p : T × Fin (Module.finrank ℝ U) => x p.1 ⬝ᵥ e p.2) (fun p => e p.2 ⬝ᵥ y p.1)
    exact key
  have hnn : 0 ≤ ∑ t ∈ s, x t ⬝ᵥ x t := by
    rw [← hA]
    exact Finset.sum_nonneg fun p _ => sq_nonneg _
  calc (∑ t ∈ s, x t ⬝ᵥ y t) ^ 2
      = (∑ p ∈ s ×ˢ (univ : Finset (Fin (Module.finrank ℝ U))), (x p.1 ⬝ᵥ e p.2) * (e p.2 ⬝ᵥ y p.1)) ^ 2 := by
        rw [hsum]
    _ ≤ (∑ p ∈ s ×ˢ (univ : Finset (Fin (Module.finrank ℝ U))), (x p.1 ⬝ᵥ e p.2) ^ 2)
        * (∑ p ∈ s ×ˢ (univ : Finset (Fin (Module.finrank ℝ U))), (e p.2 ⬝ᵥ y p.1) ^ 2) := hCS
    _ = (∑ t ∈ s, x t ⬝ᵥ x t)
        * (∑ p ∈ s ×ˢ (univ : Finset (Fin (Module.finrank ℝ U))), (e p.2 ⬝ᵥ y p.1) ^ 2) := by
        rw [hA]
    _ ≤ (∑ t ∈ s, x t ⬝ᵥ x t) * ((Module.finrank ℝ U : ℝ) * L) :=
        mul_le_mul_of_nonneg_left hB' hnn

end GwExponent.Algebra
