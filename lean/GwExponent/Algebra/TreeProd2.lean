-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeKron

/-!
# Response of a two-child tensor (package `TreeProd2`, TREE Lemma 2.1 (ii), Lemma 4.3 case 2)

`|⟨z, y^{⊗(k1+k2)}⟩| ≤ ‖z‖ ‖P_{V1} y^{⊗k1}‖ ‖P_{V2} y^{⊗k2}‖` for `z ∈ V1 ⊗ V2` (TREE:
`⟨ι* x, ⊗_c μ^{⊗R_c}⟩ = ⟨ι* x, ⊗_c P_{V_c} μ^{⊗R_c}⟩`).

Proof plan. `kron_expand`, then `tEval_append` (SpineWords): `tEval z y = ∑_{a,b} M_ab p_a q_b` with
`p_a = tEval (ψ1 a) y`, `q_b = tEval (ψ2 b) y`. Cauchy-Schwarz over the index set `Fin s × Fin s`
(`Finset.sum_mul_sq_le_sq_mul_sq` on `univ ×ˢ univ`, `Finset.sum_product`): `(∑ M p q)² ≤ (∑ M²)(∑ p² q²)`,
`∑_{a,b} p_a² q_b² = betaSq ψ1 y · betaSq ψ2 y` (`Finset.sum_mul_sum`), `kron_bessel`; take square roots
(`Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `abs_le_of_sq_le`... via `Real.sqrt_sq_eq_abs`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Four-fold sum exchange: `∑_c ∑_d ∑_a ∑_b f = ∑_a ∑_b ∑_c ∑_d f`. -/
private lemma sum_swap4 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    ∑ c, ∑ d, ∑ a, ∑ b, f a b c d = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  calc ∑ c, ∑ d, ∑ a, ∑ b, f a b c d = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- Expansion of the response of a two-block tensor in the matched coefficients `M_ab`. -/
private lemma tEval_kron {k1 k2 s : ℕ} {ψ1 : Fin s → (Fin k1 → ι) → ℝ} {ψ2 : Fin s → (Fin k2 → ι) → ℝ}
    (h1 : IsONZ ψ1) (h2 : IsONZ ψ2) {G1 : Fin s → (Fin k1 → ι) → ℝ} {G2 : Fin s → (Fin k2 → ι) → ℝ}
    (hG1 : ∀ g, InSpanG ψ1 (G1 g)) (hG2 : ∀ g, InSpanG ψ2 (G2 g)) {z : (Fin (k1 + k2) → ι) → ℝ}
    (hz : InSpan2 G1 G2 z) (y : ι → ℝ) :
    tEval z y = ∑ a, ∑ b, (∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι, ψ1 a v1 * ψ2 b v2 * z (Fin.append v1 v2))
      * (tEval (ψ1 a) y * tEval (ψ2 b) y) := by
  calc tEval z y = ∑ u1 : Fin k1 → ι, ∑ u2 : Fin k2 → ι,
          z (Fin.append u1 u2) * ((∏ i, y (u1 i)) * ∏ i, y (u2 i)) := tEval_append z y
    _ = ∑ u1 : Fin k1 → ι, ∑ u2 : Fin k2 → ι, ∑ a, ∑ b,
          (∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι, ψ1 a v1 * ψ2 b v2 * z (Fin.append v1 v2))
            * (ψ1 a u1 * ψ2 b u2) * ((∏ i, y (u1 i)) * ∏ i, y (u2 i)) := by
        refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
        rw [kron_expand h1 h2 hG1 hG2 hz u1 u2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = ∑ u1 : Fin k1 → ι, ∑ u2 : Fin k2 → ι, ∑ a, ∑ b,
          (∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι, ψ1 a v1 * ψ2 b v2 * z (Fin.append v1 v2))
            * (ψ1 a u1 * (∏ i, y (u1 i))) * (ψ2 b u2 * ∏ i, y (u2 i)) := by
        refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = ∑ a, ∑ b, ∑ u1 : Fin k1 → ι, ∑ u2 : Fin k2 → ι,
          (∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι, ψ1 a v1 * ψ2 b v2 * z (Fin.append v1 v2))
            * (ψ1 a u1 * (∏ i, y (u1 i))) * (ψ2 b u2 * ∏ i, y (u2 i)) :=
        sum_swap4 (fun a b u1 u2 => (∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι,
            ψ1 a v1 * ψ2 b v2 * z (Fin.append v1 v2)) * (ψ1 a u1 * (∏ i, y (u1 i)))
            * (ψ2 b u2 * ∏ i, y (u2 i)))
    _ = ∑ a, ∑ b, (∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι, ψ1 a v1 * ψ2 b v2 * z (Fin.append v1 v2))
      * (tEval (ψ1 a) y * tEval (ψ2 b) y) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        unfold tEval
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u2 _ => ?_
        ring

omit [DecidableEq ι] in
/-- `tNormSq` is a sum of squares, hence nonnegative. -/
private lemma tNormSq_nonneg' {α : Type*} [Fintype α] [DecidableEq α] (T : (α → ι) → ℝ) :
    0 ≤ tNormSq T :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
/-- `betaSq` is a sum of squares, hence nonnegative. -/
private lemma betaSq_nonneg' {n s : ℕ} (ψ : Fin s → (Fin n → ι) → ℝ) (y : ι → ℝ) :
    0 ≤ betaSq ψ y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem resp_prod2 {k1 k2 s : ℕ} {ψ1 : Fin s → (Fin k1 → ι) → ℝ} {ψ2 : Fin s → (Fin k2 → ι) → ℝ}
    (h1 : IsONZ ψ1) (h2 : IsONZ ψ2) {G1 : Fin s → (Fin k1 → ι) → ℝ} {G2 : Fin s → (Fin k2 → ι) → ℝ}
    (hG1 : ∀ g, InSpanG ψ1 (G1 g)) (hG2 : ∀ g, InSpanG ψ2 (G2 g)) {z : (Fin (k1 + k2) → ι) → ℝ}
    (hz : InSpan2 G1 G2 z) (y : ι → ℝ) :
    |tEval z y| ≤ Real.sqrt (tNormSq z) * Real.sqrt (betaSq ψ1 y) * Real.sqrt (betaSq ψ2 y) := by
  have hz0 : 0 ≤ tNormSq z := tNormSq_nonneg' z
  have hb1 : 0 ≤ betaSq ψ1 y := betaSq_nonneg' ψ1 y
  have hb2 : 0 ≤ betaSq ψ2 y := betaSq_nonneg' ψ2 y
  -- Cauchy-Schwarz over the index pairs `(a, b)`
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin s × Fin s))
    (fun p => ∑ v1 : Fin k1 → ι, ∑ v2 : Fin k2 → ι, ψ1 p.1 v1 * ψ2 p.2 v2 * z (Fin.append v1 v2))
    (fun p => tEval (ψ1 p.1) y * tEval (ψ2 p.2) y)
  simp only [Fintype.sum_prod_type] at hCS
  rw [← tEval_kron h1 h2 hG1 hG2 hz y] at hCS
  have hPQ : ∑ a, ∑ b, (tEval (ψ1 a) y * tEval (ψ2 b) y) ^ 2 = betaSq ψ1 y * betaSq ψ2 y := by
    simp only [mul_pow]
    rw [← Finset.sum_mul_sum]
    rfl
  rw [hPQ] at hCS
  have hM := kron_bessel h1 h2 z
  have hsq : tEval z y ^ 2 ≤ tNormSq z * (betaSq ψ1 y * betaSq ψ2 y) :=
    hCS.trans (mul_le_mul_of_nonneg_right hM (mul_nonneg hb1 hb2))
  calc |tEval z y| = Real.sqrt (tEval z y ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (tNormSq z * (betaSq ψ1 y * betaSq ψ2 y)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (tNormSq z) * (Real.sqrt (betaSq ψ1 y) * Real.sqrt (betaSq ψ2 y)) := by
        rw [Real.sqrt_mul hz0, Real.sqrt_mul hb1]
    _ = Real.sqrt (tNormSq z) * Real.sqrt (betaSq ψ1 y) * Real.sqrt (betaSq ψ2 y) := by ring
end GwExponent.Algebra
