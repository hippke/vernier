-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDetMono

/-!
# Ch: crude pointwise bound for lower-dimensional faces (replaces U5's Borell-TIS step)

`chDetPos(Uᵀ negS U) ≤ det(UᵀU) (r + ‖β‖_F)^k` for any `U : 3 × k`, `r > 0`.

## Proof plan
* PSD order: `negS = rI + β - (q qᵀ + c cᵀ + d dᵀ)/r ⪯ rI + β ⪯ (r + ‖β‖_F) I` because `q qᵀ + … ⪰ 0` and
  `xᵀ β x ≤ ‖β‖_F |x|²` (Cauchy-Schwarz on `Σ_{ab} β_ab x_a x_b`: `Finset.inner_mul_le_norm_mul_norm` /
  `Finset.sum_mul_sq_le_sq_mul_sq`). Congruence by `U` preserves the order (`Matrix.PosSemidef.conjTranspose_mul_mul_same`).
* If `Uᵀ negS U` is not PSD the left side is `0 ≤` right side (`det(UᵀU) ≥ 0`: `Matrix.posSemidef_conjTranspose_mul_self`
  + `det_nonneg`). Else `ch_det_mono` with `A = Uᵀ negS U`, `B = (r + ‖β‖_F) • (UᵀU)`, and `Matrix.det_smul`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma chcp_quad_le (β : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    ∑ a, ∑ b, y a * β a b * y b ≤ Real.sqrt (∑ a, ∑ b, β a b ^ 2) * ∑ a, y a ^ 2 := by
  set S := ∑ a, ∑ b, β a b ^ 2 with hS
  set Y := ∑ a, y a ^ 2 with hY
  have hY0 : 0 ≤ Y := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  set T := ∑ a, ∑ b, y a * β a b * y b with hT
  have h1 : T = ∑ p : Fin 3 × Fin 3, β p.1 p.2 * (y p.1 * y p.2) := by
    rw [hT, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => β p.1 p.2) (fun p => y p.1 * y p.2)
  have h3 : ∑ p : Fin 3 × Fin 3, β p.1 p.2 ^ 2 = S := by
    rw [hS, Fintype.sum_prod_type]
  have h4 : ∑ p : Fin 3 × Fin 3, (y p.1 * y p.2) ^ 2 = Y ^ 2 := by
    rw [hY, Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [← h1, h3, h4] at h2
  have h5 : T ≤ |T| := le_abs_self T
  have h6 : |T| ≤ Real.sqrt S * Y := by
    have : |T| = Real.sqrt (T ^ 2) := (Real.sqrt_sq_eq_abs T).symm
    rw [this]
    calc Real.sqrt (T ^ 2) ≤ Real.sqrt (S * Y ^ 2) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt S * Y := by
          rw [Real.sqrt_mul' _ (sq_nonneg Y), Real.sqrt_sq hY0]
  linarith

private lemma chcp_form_le {r : ℝ} (hr : 0 < r) (ξ' : Noise' → ℝ) (y : Fin 3 → ℝ) :
    y ⬝ᵥ (chNegS r ξ' *ᵥ y) ≤
      (r + Real.sqrt (∑ a, ∑ b, chBeta ξ' a b ^ 2)) * (y ⬝ᵥ y) := by
  have hq := chcp_quad_le (chBeta ξ') y
  have e : y ⬝ᵥ (chNegS r ξ' *ᵥ y) =
      r * ∑ a, y a ^ 2 + ∑ a, ∑ b, y a * chBeta ξ' a b * y b -
        ((∑ a, chQ ξ' a * y a) ^ 2 + (∑ a, chCc ξ' a * y a) ^ 2 + (∑ a, chDd ξ' a * y a) ^ 2) / r := by
    simp only [dotProduct, Matrix.mulVec, chNegS, Fin.sum_univ_three, Fin.isValue]
    simp only [Fin.reduceEq, ite_true, ite_false]
    field_simp
    ring
  have e2 : y ⬝ᵥ y = ∑ a, y a ^ 2 := by simp [dotProduct, sq]
  have hn : 0 ≤ ((∑ a, chQ ξ' a * y a) ^ 2 + (∑ a, chCc ξ' a * y a) ^ 2 + (∑ a, chDd ξ' a * y a) ^ 2) / r :=
    div_nonneg (by positivity) hr.le
  rw [e, e2]
  nlinarith

theorem ch_crude_pt {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix (Fin 3) n ℝ) {r : ℝ} (hr : 0 < r)
    (ξ' : Noise' → ℝ) :
    chDetPos (Uᵀ * chNegS r ξ' * U) ≤
      (Uᵀ * U).det * (r + Real.sqrt (∑ a, ∑ b, chBeta ξ' a b ^ 2)) ^ Fintype.card n := by
  set c := r + Real.sqrt (∑ a, ∑ b, chBeta ξ' a b ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hG : (Uᵀ * U).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self U
  have hG0 : 0 ≤ (Uᵀ * U).det := hG.det_nonneg
  unfold chDetPos
  split_ifs with hM
  · have hBA : (c • (Uᵀ * U) - Uᵀ * chNegS r ξ' * U).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · have h1 := hG.isHermitian
        have h2 := hM.isHermitian
        unfold Matrix.IsHermitian at *
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, h1, h2]
        simp
      · intro x
        have h := chcp_form_le hr ξ' (U *ᵥ x)
        have e1 : star x ⬝ᵥ (Uᵀ * chNegS r ξ' * U) *ᵥ x = (U *ᵥ x) ⬝ᵥ (chNegS r ξ' *ᵥ (U *ᵥ x)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose]
          simp
        have e2 : star x ⬝ᵥ (Uᵀ * U) *ᵥ x = (U *ᵥ x) ⬝ᵥ (U *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          simp
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, e1, e2]
        simp only [smul_eq_mul]
        linarith
    have h := ch_det_mono hM hBA
    rw [Matrix.det_smul] at h
    linarith [mul_comm (Uᵀ * U).det (c ^ Fintype.card n)]
  · exact mul_nonneg hG0 (pow_nonneg hc0 _)

end GwPaper.Cr
