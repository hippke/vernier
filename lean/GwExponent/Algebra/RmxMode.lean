-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RmxDefs

/-!
# Rmx: the mode operator is an orthogonal projection (part `Rmx`, package 1)

Source: `RECMIX.md` sect. 3, Thm 2T proof steps (ii)-(iii) (mode projections `P_C`).

Statements: the swap identity for sums over `(x, v)`, linearity, self-adjointness, idempotence (unit `a`),
orthogonality of `T - P T` and `P S`, Pythagoras for orthogonal tensors, contraction, nonnegativity and the triangle
inequality for `√rmxN2`.

## Proof plan
* `rmx_sum_update_swap`: the map `(x, v) ↦ (Function.update x c v, x c)` is an involution of `(∀ j, V j) × V c`
  (`Function.update_idem`, `Function.update_eq_self`, `Function.update_self` (`update_same`)). Write both sides as one
  sum over the product type (`Fintype.sum_prod_type'`) and use `Fintype.sum_equiv` with the involution as an `Equiv`
  (`Function.Involutive.toPerm`).
* `rmxMode_sub`: `funext`, unfold, `Finset.sum_sub_distrib`, `mul_sub`; `ring`.
* `rmxIn_mode_comm`: unfold; `Finset.mul_sum`; both sides are `∑ x, ∑ v, a (x c) * a v * T (update x c v) * S x`
  resp. with `T x * S (update x c v)`; apply `rmx_sum_update_swap` with `F x v := a (x c) * a v * T (update x c v) * S x`
  and simplify `update (update x c v) c (x c) = x`, `(update x c v) c = v`.
* `rmxMode_idem`: `funext x`; unfold; `Function.update_idem`, `Function.update_self`; the inner sum becomes
  `(∑ v, a v ^ 2) * ∑ w, a w * T (update x c w)`; use `ha`.
* `rmxIn_sub_mode`: `rmxIn (T - P T) (P S) = rmxIn T (P S) - rmxIn (P T) (P S)`, and
  `rmxIn (P T) (P S) = rmxIn T (P (P S)) = rmxIn T (P S)` by `rmxIn_mode_comm` and `rmxMode_idem`.
* `rmxN2_add_of_orth`: expand `(X x + Y x)^2`, `Finset.sum_add_distrib`, `Finset.mul_sum`; use `h`.
* `rmxN2_mode_le`: `T = P T + (T - P T)`, orthogonal by `rmxIn_sub_mode` (with `rmxIn` symmetric: `mul_comm`), so
  `rmxN2 T = rmxN2 (P T) + rmxN2 (T - P T) ≥ rmxN2 (P T)` (`rmxN2_nonneg`).
* `rmx_sqrt_n2_add_le`: Minkowski. Transport to `EuclideanSpace ℝ (∀ j, V j)` (`WithLp.equiv`, `EuclideanSpace.norm_eq`)
  and use `norm_add_le`; or square both sides and use Cauchy-Schwarz `Finset.sum_mul_sq_le_sq_mul_sq`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)]

/-- Swap identity: the involution `(x, v) ↦ (update x c v, x c)` of the pairs lets one exchange the roles of the
cell-`c` value `v` and the old value `x c` inside a double sum. -/
theorem rmx_sum_update_swap (c : ι) (F : (∀ j, V j) → V c → ℝ) :
    ∑ x, ∑ v, F x v = ∑ x, ∑ v, F (Function.update x c v) (x c) := by
  let φ : ((∀ j, V j) × V c) → ((∀ j, V j) × V c) := fun p => (Function.update p.1 c p.2, p.1 c)
  have hφ : Function.Involutive φ := by
    rintro ⟨x, v⟩
    simp [φ, Function.update_idem, Function.update_eq_self]
  calc ∑ x, ∑ v, F x v = ∑ p : (∀ j, V j) × V c, F p.1 p.2 :=
        (Fintype.sum_prod_type' (fun x v => F x v)).symm
    _ = ∑ p : (∀ j, V j) × V c, F (φ p).1 (φ p).2 :=
        (Equiv.sum_comp (Function.Involutive.toPerm φ hφ) (fun q => F q.1 q.2)).symm
    _ = ∑ x, ∑ v, F (Function.update x c v) (x c) :=
        Fintype.sum_prod_type' (fun x v => F (Function.update x c v) (x c))

/-- The squared Frobenius norm is nonnegative. -/
theorem rmxN2_nonneg (T : (∀ j, V j) → ℝ) : 0 ≤ rmxN2 T := by
  unfold rmxN2
  exact Finset.sum_nonneg (fun x _ => sq_nonneg _)

/-- The mode operator is linear. -/
theorem rmxMode_sub (c : ι) (a : V c → ℝ) (T S : (∀ j, V j) → ℝ) :
    rmxMode c a (T - S) = rmxMode c a T - rmxMode c a S := by
  funext x
  simp only [rmxMode, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The mode operator is self-adjoint for the inner product `rmxIn`. -/
theorem rmxIn_mode_comm (c : ι) (a : V c → ℝ) (T S : (∀ j, V j) → ℝ) :
    rmxIn (rmxMode c a T) S = rmxIn T (rmxMode c a S) := by
  have h1 : rmxIn (rmxMode c a T) S = ∑ x, ∑ v, a (x c) * a v * T (Function.update x c v) * S x := by
    unfold rmxIn rmxMode
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring
  have key := rmx_sum_update_swap c (fun x v => a (x c) * a v * T (Function.update x c v) * S x)
  have h2 : rmxIn T (rmxMode c a S)
      = ∑ x, ∑ v, a ((Function.update x c v) c) * a (x c) * T (Function.update (Function.update x c v) c (x c))
          * S (Function.update x c v) := by
    unfold rmxIn rmxMode
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring
  rw [h1, h2]
  exact key

/-- For a unit vector `a`, the mode operator is idempotent. -/
theorem rmxMode_idem (c : ι) (a : V c → ℝ) (ha : RmxUnit a) (T : (∀ j, V j) → ℝ) :
    rmxMode c a (rmxMode c a T) = rmxMode c a T := by
  have hsum : ∀ W : ℝ, ∑ v, a v * (a v * W) = W := by
    intro W
    have h : ∑ v, a v * (a v * W) = (∑ v, a v ^ 2) * W := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    rw [h, ha, one_mul]
  funext x
  simp only [rmxMode, Function.update_self, Function.update_idem]
  rw [hsum]

/-- The residual `T - P T` is orthogonal to the range of the mode operator. -/
theorem rmxIn_sub_mode (c : ι) (a : V c → ℝ) (ha : RmxUnit a) (T S : (∀ j, V j) → ℝ) :
    rmxIn (T - rmxMode c a T) (rmxMode c a S) = 0 := by
  have h1 : rmxIn (rmxMode c a T) (rmxMode c a S) = rmxIn T (rmxMode c a S) := by
    rw [rmxIn_mode_comm, rmxMode_idem c a ha]
  have h2 : rmxIn (T - rmxMode c a T) (rmxMode c a S)
      = rmxIn T (rmxMode c a S) - rmxIn (rmxMode c a T) (rmxMode c a S) := by
    unfold rmxIn
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Pi.sub_apply]
    ring
  rw [h2, h1, sub_self]

/-- Pythagoras: orthogonal tensors have additive squared norms. -/
theorem rmxN2_add_of_orth (X Y : (∀ j, V j) → ℝ) (h : rmxIn X Y = 0) :
    rmxN2 (X + Y) = rmxN2 X + rmxN2 Y := by
  have h' : ∑ x, X x * Y x = 0 := h
  have e : ∀ x, (X + Y) x ^ 2 = X x ^ 2 + Y x ^ 2 + 2 * (X x * Y x) := fun x => by
    simp only [Pi.add_apply]
    ring
  unfold rmxN2
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h', mul_zero, add_zero]

/-- The mode operator does not increase the squared norm. -/
theorem rmxN2_mode_le (c : ι) (a : V c → ℝ) (ha : RmxUnit a) (T : (∀ j, V j) → ℝ) :
    rmxN2 (rmxMode c a T) ≤ rmxN2 T := by
  have h0 := rmxIn_sub_mode c a ha T T
  have hsym : rmxIn (rmxMode c a T) (T - rmxMode c a T) = 0 := by
    rw [← h0]
    unfold rmxIn
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  have hN := rmxN2_add_of_orth (rmxMode c a T) (T - rmxMode c a T) hsym
  have hT : rmxMode c a T + (T - rmxMode c a T) = T := by abel
  rw [hT] at hN
  have := rmxN2_nonneg (T - rmxMode c a T)
  linarith

/-- Minkowski inequality for `√rmxN2`, via Cauchy-Schwarz for the inner product. -/
theorem rmx_sqrt_n2_add_le (X Y : (∀ j, V j) → ℝ) :
    Real.sqrt (rmxN2 (X + Y)) ≤ Real.sqrt (rmxN2 X) + Real.sqrt (rmxN2 Y) := by
  have hX := rmxN2_nonneg X
  have hY := rmxN2_nonneg Y
  have hA := Real.sq_sqrt hX
  have hB := Real.sq_sqrt hY
  have hA0 := Real.sqrt_nonneg (rmxN2 X)
  have hB0 := Real.sqrt_nonneg (rmxN2 Y)
  have cs : (rmxIn X Y) ^ 2 ≤ rmxN2 X * rmxN2 Y := by
    unfold rmxIn rmxN2
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hXY : rmxIn X Y ≤ Real.sqrt (rmxN2 X) * Real.sqrt (rmxN2 Y) := by
    rw [← Real.sqrt_mul hX]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt cs)
  have hexp : rmxN2 (X + Y) = rmxN2 X + rmxN2 Y + 2 * rmxIn X Y := by
    unfold rmxN2 rmxIn
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Pi.add_apply]
    ring
  rw [hexp, Real.sqrt_le_iff]
  refine ⟨add_nonneg hA0 hB0, ?_⟩
  nlinarith [hA, hB, hXY]

end GwExponent.Algebra
