-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RmxRk1Dist
import GwExponent.Algebra.RmxKron
import GwExponent.Algebra.RmxMaxDir

/-!
# Rmx: the cell inequality in four-index form (package 8)

Source: `RECMIX.md` sect. 3, Thm 2T proof step (i): `tail_C(f) ≤ ‖f - g‖` for every cell `C = A_i ∩ B_j`.
Indices: `c` = the cell `C`, `z` = the rest of `A_i`, `w1` = the rest of `B_j`, `w2` = everything else.
`f(c,z,w1,w2) = H(c,z) F(w1,w2)` (product along `A`: `H` the factor of `A_i`, `F` the other factors) and
`g(c,z,w1,w2) = U(c,w1) V'(z,w2)` (rank one across `B_j | rest`). Conclusion: for the top direction `a` of `H`,
`‖(I - a aᵀ)_C f‖² ≤ ‖f - g‖²`. (Checked numerically: `rmx_numerics/check2t.py`, max ratio 0.94 over 3000 cases.)

## Proof plan
* `a` from `rmx_max_dir H`; `m := √(∑ z, (∑ c, a c * H c z)²)`, so `hm` of `rmx_kron_bound` holds (`Real.sq_sqrt`).
* Flatten: `T (x : Cc × W1) (y : Z × W2) := H x.1 y.1 * F x.2 y.2`, `u x := U x.1 x.2`, `v y := V' y.1 y.2`.
  `rmx_rank_one_dist T (m * √(∑ F²))` with `hT` from `rmx_kron_bound` gives
  `∑ T² - m² ∑ F² ≤ ∑ (T - u v)²`. Reindex both sides to the four-fold sums (`Fintype.sum_prod_type`, `Finset.sum_comm`).
* `∑ T² = (∑ H²)(∑ F²)` (`Finset.sum_mul_sum`, `mul_pow`).
* Left side of the goal: `∑_{c,z} (H c z - a c * k z)² = ∑ H² - ∑_z k z²` with `k z := ∑ c, a c * H c z`
  (expand; `∑ c, a c * H c z = k z`; `∑ c, a c² = 1`), times `∑ F²`. So goal LHS `= (∑ H² - m²)(∑ F²)`; `linarith`.
-/

open Finset

namespace GwExponent.Algebra

/-- Squared product `(f c z * g w1 w2)²` summed over the four indices factorises into the two partial sums. -/
private lemma rmx_cell4_sq_prod {C Z W1 W2 : Type*} [Fintype C] [Fintype Z] [Fintype W1] [Fintype W2]
    (f : C → Z → ℝ) (g : W1 → W2 → ℝ) :
    ∑ c, ∑ z, ∑ w1, ∑ w2, (f c z * g w1 w2) ^ 2 = (∑ c, ∑ z, f c z ^ 2) * ∑ w1, ∑ w2, g w1 w2 ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w2 _ => ?_
  ring

/-- Reorder a double sum over two product index types into the four-fold sum in the order `c, z, w1, w2`. -/
private lemma rmx_cell4_flat {C Z W1 W2 : Type*} [Fintype C] [Fintype Z] [Fintype W1] [Fintype W2]
    (g : C × W1 → Z × W2 → ℝ) :
    ∑ x : C × W1, ∑ y : Z × W2, g x y = ∑ c, ∑ z, ∑ w1, ∑ w2, g (c, w1) (z, w2) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Expansion of the residual `∑ (H - a K)²` with `K z = ∑ c, a c H c z`, for a unit vector `a`. -/
private lemma rmx_cell4_expand {Cc Z : Type*} [Fintype Cc] [Fintype Z] (H : Cc → Z → ℝ) (a : Cc → ℝ)
    (ha : ∑ c, a c ^ 2 = 1) :
    ∑ c, ∑ z, (H c z - a c * ∑ c', a c' * H c' z) ^ 2 =
      (∑ c, ∑ z, H c z ^ 2) - ∑ z, (∑ c, a c * H c z) ^ 2 := by
  have hpt : ∀ c z, (H c z - a c * ∑ c', a c' * H c' z) ^ 2 =
      H c z ^ 2 - 2 * (a c * H c z * ∑ c', a c' * H c' z) + (∑ c', a c' * H c' z) ^ 2 * a c ^ 2 := by
    intro c z; ring
  have F0 : ∑ c, ∑ z, 2 * (a c * H c z * ∑ c', a c' * H c' z) =
      2 * ∑ c, ∑ z, a c * H c z * ∑ c', a c' * H c' z := by
    simp only [Finset.mul_sum]
  have F1 : ∑ c, ∑ z, a c * H c z * ∑ c', a c' * H c' z = ∑ z, (∑ c, a c * H c z) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul]
    ring
  have F2 : ∑ c, ∑ z, (∑ c', a c' * H c' z) ^ 2 * a c ^ 2 = ∑ z, (∑ c', a c' * H c' z) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum, ha, mul_one]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [F0, F1, F2]
  ring

/-- Cell inequality, four-index form (see the header). -/
theorem rmx_cell4 {Cc Z W1 W2 : Type*} [Fintype Cc] [Nonempty Cc] [Fintype Z] [Fintype W1] [Fintype W2]
    (H : Cc → Z → ℝ) (F : W1 → W2 → ℝ) (U : Cc → W1 → ℝ) (V' : Z → W2 → ℝ) :
    ∃ a : Cc → ℝ, RmxUnit a ∧
      ∑ c, ∑ z, ∑ w1, ∑ w2, ((H c z - a c * ∑ c', a c' * H c' z) * F w1 w2) ^ 2 ≤
        ∑ c, ∑ z, ∑ w1, ∑ w2, (H c z * F w1 w2 - U c w1 * V' z w2) ^ 2 := by
  obtain ⟨a, ha, hmax⟩ := rmx_max_dir H
  refine ⟨a, ha, ?_⟩
  have hS0 : 0 ≤ ∑ z, (∑ c, a c * H c z) ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
  obtain ⟨m, hm0, hm2⟩ : ∃ m : ℝ, 0 ≤ m ∧ m ^ 2 = ∑ z, (∑ c, a c * H c z) ^ 2 :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt hS0⟩
  have hm : ∀ b : Cc → ℝ, ∑ z, (∑ c, b c * H c z) ^ 2 ≤ m ^ 2 * ∑ c, b c ^ 2 := by
    intro b
    rw [hm2]
    exact hmax b
  have hF0 : 0 ≤ ∑ w1, ∑ w2, F w1 w2 ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0 ≤ m * Real.sqrt (∑ w1, ∑ w2, F w1 w2 ^ 2) := mul_nonneg hm0 (Real.sqrt_nonneg _)
  have hs2 : (m * Real.sqrt (∑ w1, ∑ w2, F w1 w2 ^ 2)) ^ 2 =
      (∑ z, (∑ c, a c * H c z) ^ 2) * ∑ w1, ∑ w2, F w1 w2 ^ 2 := by
    rw [mul_pow, hm2, Real.sq_sqrt hF0]
  -- the Kronecker bound on the flattened tensor `T x y = H x.1 y.1 * F x.2 y.2`
  have hT : ∀ (p : Cc × W1 → ℝ) (q : Z × W2 → ℝ), RmxUnit p → RmxUnit q →
      ∑ x, ∑ y, p x * (H x.1 y.1 * F x.2 y.2) * q y ≤ m * Real.sqrt (∑ w1, ∑ w2, F w1 w2 ^ 2) :=
    fun p q hp hq => rmx_kron_bound H F m hm0 hm p q hp hq
  have hR := rmx_rank_one_dist (X := Cc × W1) (Y := Z × W2)
    (fun (x : Cc × W1) (y : Z × W2) => H x.1 y.1 * F x.2 y.2)
    (m * Real.sqrt (∑ w1, ∑ w2, F w1 w2 ^ 2)) hs hT (fun (x : Cc × W1) => U x.1 x.2)
    (fun (y : Z × W2) => V' y.1 y.2)
  rw [rmx_cell4_flat, rmx_cell4_flat] at hR
  have hTT : ∑ c, ∑ z, ∑ w1, ∑ w2, (H c z * F w1 w2) ^ 2 =
      (∑ c, ∑ z, H c z ^ 2) * ∑ w1, ∑ w2, F w1 w2 ^ 2 := rmx_cell4_sq_prod H F
  have hL : ∑ c, ∑ z, ∑ w1, ∑ w2, ((H c z - a c * ∑ c', a c' * H c' z) * F w1 w2) ^ 2 =
      (∑ c, ∑ z, (H c z - a c * ∑ c', a c' * H c' z) ^ 2) * ∑ w1, ∑ w2, F w1 w2 ^ 2 :=
    rmx_cell4_sq_prod _ F
  rw [hL, rmx_cell4_expand H a (by simpa [RmxUnit] using ha)]
  rw [hTT, hs2] at hR
  have key : ((∑ c, ∑ z, H c z ^ 2) - ∑ z, (∑ c, a c * H c z) ^ 2) * ∑ w1, ∑ w2, F w1 w2 ^ 2 =
      (∑ c, ∑ z, H c z ^ 2) * ∑ w1, ∑ w2, F w1 w2 ^ 2 -
        (∑ z, (∑ c, a c * H c z) ^ 2) * ∑ w1, ∑ w2, F w1 w2 ^ 2 := sub_mul _ _ _
  rw [key]
  exact hR

end GwExponent.Algebra
