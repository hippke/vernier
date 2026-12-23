-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RmxDefs

/-!
# Rmx: bilinear values of a Kronecker product (package 6)

Source: `RECMIX.md` sect. 3, Thm 2T proof step (i): `s_1(H ⊗ F) ≤ s_1(H) · ‖F‖` for the flattening
`(C × W1) | (Z × W2)` of `f(c, z, w1, w2) = H(c, z) F(w1, w2)`. Here `s_1(H) ≤ m` is given in the homogeneous
form `∑_z (∑_c b_c H_{cz})² ≤ m² ∑ b²` for every `b`.

## Proof plan
* Write the left side as `∑ w1, ∑ w2, F w1 w2 * X w1 w2` with `X w1 w2 := ∑ c, ∑ z, p (c, w1) * H c z * q (z, w2)`
  (`Fintype.sum_prod_type`, `Finset.sum_comm`, `Finset.mul_sum`; `ring_nf`).
* Cauchy-Schwarz over `(w1, w2)` (`Finset.sum_mul_sq_le_sq_mul_sq` or `Real.sum_mul_le_sqrt_mul_sqrt`):
  `≤ √(∑ F²) · √(∑ X²)`.
* For fixed `w1, w2`: `X w1 w2 = ∑ z, (∑ c, p (c,w1) * H c z) * q (z, w2)`; Cauchy-Schwarz over `z`:
  `X² ≤ (∑ z, (∑ c, p (c,w1) H c z)²) (∑ z, q (z,w2)²) ≤ m² (∑ c, p (c,w1)²) (∑ z, q (z,w2)²)` (`hm`).
* Sum over `w1, w2`: `∑ X² ≤ m² (∑ p²)(∑ q²) = m²` (`Finset.sum_mul_sum`, `hp`, `hq` via `Fintype.sum_prod_type`).
  So `√(∑ X²) ≤ m` (`Real.sqrt_le_sqrt`, `Real.sqrt_sq hm0`). Conclude with `mul_le_mul` and `mul_comm`.
-/

open Finset

namespace GwExponent.Algebra

/-- Regrouping the bilinear form by the `(w1, w2)` indices: the coefficient of `F w1 w2` is
`∑ c, ∑ z, p (c, w1) * H c z * q (z, w2)`. -/
private lemma rmx_kron_reorg {Cc Z W1 W2 : Type*} [Fintype Cc] [Fintype Z] [Fintype W1] [Fintype W2]
    (H : Cc → Z → ℝ) (F : W1 → W2 → ℝ) (p : Cc × W1 → ℝ) (q : Z × W2 → ℝ) :
    ∑ x : Cc × W1, ∑ y : Z × W2, p x * (H x.1 y.1 * F x.2 y.2) * q y =
      ∑ w1, ∑ w2, F w1 w2 * ∑ c, ∑ z, p (c, w1) * H c z * q (z, w2) := by
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w1 _ => ?_
  refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z _ => ?_
  ring

/-- Pointwise bound on the coefficient: `X² ≤ m² (∑ c, p (c, w1)²) (∑ z, q (z, w2)²)`. -/
private lemma rmx_kron_coef_sq {Cc Z W1 W2 : Type*} [Fintype Cc] [Fintype Z] [Fintype W1] [Fintype W2]
    (H : Cc → Z → ℝ) (m : ℝ)
    (hm : ∀ b : Cc → ℝ, ∑ z, (∑ c, b c * H c z) ^ 2 ≤ m ^ 2 * ∑ c, b c ^ 2)
    (p : Cc × W1 → ℝ) (q : Z × W2 → ℝ) (w1 : W1) (w2 : W2) :
    (∑ c, ∑ z, p (c, w1) * H c z * q (z, w2)) ^ 2 ≤
      m ^ 2 * ((∑ c, p (c, w1) ^ 2) * ∑ z, q (z, w2) ^ 2) := by
  have h1 : ∑ c, ∑ z, p (c, w1) * H c z * q (z, w2) =
      ∑ z, (∑ c, p (c, w1) * H c z) * q (z, w2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun z => ∑ c, p (c, w1) * H c z) (fun z => q (z, w2))
  have h3 := hm (fun c => p (c, w1))
  rw [h1]
  calc (∑ z, (∑ c, p (c, w1) * H c z) * q (z, w2)) ^ 2
      ≤ (∑ z, (∑ c, p (c, w1) * H c z) ^ 2) * ∑ z, q (z, w2) ^ 2 := h2
    _ ≤ (m ^ 2 * ∑ c, p (c, w1) ^ 2) * ∑ z, q (z, w2) ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = m ^ 2 * ((∑ c, p (c, w1) ^ 2) * ∑ z, q (z, w2) ^ 2) := by ring

theorem rmx_kron_bound {Cc Z W1 W2 : Type*} [Fintype Cc] [Fintype Z] [Fintype W1] [Fintype W2]
    (H : Cc → Z → ℝ) (F : W1 → W2 → ℝ) (m : ℝ) (hm0 : 0 ≤ m)
    (hm : ∀ b : Cc → ℝ, ∑ z, (∑ c, b c * H c z) ^ 2 ≤ m ^ 2 * ∑ c, b c ^ 2)
    (p : Cc × W1 → ℝ) (q : Z × W2 → ℝ) (hp : RmxUnit p) (hq : RmxUnit q) :
    ∑ x : Cc × W1, ∑ y : Z × W2, p x * (H x.1 y.1 * F x.2 y.2) * q y ≤
      m * Real.sqrt (∑ w1, ∑ w2, F w1 w2 ^ 2) := by
  -- unit norms of p and q, summed in the nested order
  have hpN : ∑ w1, ∑ c, p (c, w1) ^ 2 = 1 := by
    have h := hp
    unfold RmxUnit at h
    rw [Fintype.sum_prod_type] at h
    rw [Finset.sum_comm]
    exact h
  have hqN : ∑ w2, ∑ z, q (z, w2) ^ 2 = 1 := by
    have h := hq
    unfold RmxUnit at h
    rw [Fintype.sum_prod_type] at h
    rw [Finset.sum_comm]
    exact h
  set X : W1 → W2 → ℝ := fun w1 w2 => ∑ c, ∑ z, p (c, w1) * H c z * q (z, w2) with hX
  rw [rmx_kron_reorg H F p q]
  -- Cauchy-Schwarz over the pairs (w1, w2)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (W1 × W2))
    (fun x => F x.1 x.2) (fun x => X x.1 x.2)
  simp only [Fintype.sum_prod_type] at hCS
  -- the coefficient energy is at most m²
  have hT : ∑ w1, ∑ w2, X w1 w2 ^ 2 ≤ m ^ 2 := by
    calc ∑ w1, ∑ w2, X w1 w2 ^ 2
        ≤ ∑ w1, ∑ w2, m ^ 2 * ((∑ c, p (c, w1) ^ 2) * ∑ z, q (z, w2) ^ 2) :=
          Finset.sum_le_sum fun w1 _ => Finset.sum_le_sum fun w2 _ =>
            rmx_kron_coef_sq H m hm p q w1 w2
      _ = m ^ 2 * ((∑ w1, ∑ c, p (c, w1) ^ 2) * ∑ w2, ∑ z, q (z, w2) ^ 2) := by
          rw [Fintype.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w1 _ => ?_
          rw [Finset.mul_sum]
      _ = m ^ 2 := by rw [hpN, hqN]; ring
  have hS : 0 ≤ ∑ w1, ∑ w2, F w1 w2 ^ 2 :=
    Finset.sum_nonneg fun w1 _ => Finset.sum_nonneg fun w2 _ => sq_nonneg _
  have hsq : (∑ w1, ∑ w2, F w1 w2 * X w1 w2) ^ 2 ≤ (m * Real.sqrt (∑ w1, ∑ w2, F w1 w2 ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hS]
    calc (∑ w1, ∑ w2, F w1 w2 * X w1 w2) ^ 2
        ≤ (∑ w1, ∑ w2, F w1 w2 ^ 2) * ∑ w1, ∑ w2, X w1 w2 ^ 2 := hCS
      _ ≤ (∑ w1, ∑ w2, F w1 w2 ^ 2) * m ^ 2 := mul_le_mul_of_nonneg_left hT hS
      _ = m ^ 2 * ∑ w1, ∑ w2, F w1 w2 ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

end GwExponent.Algebra
