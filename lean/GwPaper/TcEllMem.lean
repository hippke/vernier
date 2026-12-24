-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TcEllSum

/-!
# TcEllMem: support form and inverse form of an ellipsoid agree (package of sub-part Tc, group Ct)

Statement `tc_ellipsoid_mem_aux` (restated as `tc_ellipsoid_mem` in `TcMain`): for positive definite `Q`,
`(∀ a, ⟨a, z⟩² ≤ aᵀ Q a) ↔ zᵀ Q⁻¹ z ≤ 1` (the executor stores the enclosure `E_c` and tests `zᵀ E_c⁻¹ z ≤ 1`,
`children.c` `Mi = inv_sym(Ec)`).

Proof plan (40-80 lines). Write `b = Q⁻¹ *ᵥ z`; `hQ.isUnit` (or `isUnit_iff_ne_zero.2 hQ.det_pos.ne'`) gives
`Q * Q⁻¹ = 1` (`Matrix.mul_nonsing_inv`), so `Q *ᵥ b = z` (`Matrix.mulVec_mulVec`, `Matrix.one_mulVec`). Rewrite every
`qform` with `tc_qform_eq_dot` and `∑ i, a i * z i = a ⬝ᵥ z` (`dotProduct`).
* (→): take `a = b`: `(b ⬝ᵥ z)² ≤ b ⬝ᵥ (Q *ᵥ b) = b ⬝ᵥ z`, and `b ⬝ᵥ z = z ⬝ᵥ (Q⁻¹ *ᵥ z) = qform Q⁻¹ z`
  (`dotProduct_comm`); from `s² ≤ s` get `s ≤ 1` (`nlinarith`; if `s ≤ 0` trivially `s ≤ 1`).
* (←): Cauchy-Schwarz for the positive semidefinite bilinear form `⟨u, v⟩_Q = u ⬝ᵥ (Q *ᵥ v)` (symmetric since
  `hQ.isHermitian` gives `Qᵀ = Q` over `ℝ`, `Matrix.IsHermitian` + `star_trivial`): for every real `r`,
  `0 ≤ (a - r b) ⬝ᵥ Q *ᵥ (a - r b)` (`hQ.posSemidef`, `Matrix.PosSemidef.dotProduct_mulVec_nonneg` or `hQ.2`), i.e.
  `0 ≤ A - 2 r C + r² B` with `A = a⬝Qa`, `C = a⬝Qb = a ⬝ᵥ z`, `B = b⬝Qb = qform Q⁻¹ z ≤ 1`. If `B = 0` then `b = 0`
  (positive definite), `z = Q b = 0` and the claim is `0 ≤ A`. Else take `r = C / B`: `C² ≤ A B ≤ A`
  (`B ≤ 1`, `A ≥ 0`). Alternatively avoid the case split: `nlinarith` on the discriminant with `r := C`:
  `0 ≤ A - 2C² + C² B ≤ A - C²` using `B ≤ 1`.
-/

open Matrix

namespace GwPaper.Ct

theorem tc_ellipsoid_mem_aux (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosDef) (z : Fin 3 → ℝ) :
    (∀ a : Fin 3 → ℝ, (∑ i, a i * z i) ^ 2 ≤ qform Q a) ↔ qform Q⁻¹ z ≤ 1 := by
  have hdet : IsUnit Q.det := (isUnit_iff_ne_zero.2 hQ.det_pos.ne')
  have hQi : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet
  set b : Fin 3 → ℝ := Q⁻¹ *ᵥ z with hb
  have hQb : Q *ᵥ b = z := by
    rw [hb, Matrix.mulVec_mulVec, hQi, Matrix.one_mulVec]
  have hsym : Qᵀ = Q := by
    exact hQ.isHermitian.isSymm
  have hdot : ∀ a : Fin 3 → ℝ, (∑ i, a i * z i) = a ⬝ᵥ z := fun a => rfl
  have hB : qform Q⁻¹ z = b ⬝ᵥ z := by
    rw [tc_qform_eq_dot, hb, dotProduct_comm]
  have hBq : qform Q b = b ⬝ᵥ z := by
    rw [tc_qform_eq_dot, hQb]
  constructor
  · intro h
    have h1 := h b
    rw [hdot, hBq, dotProduct_comm] at h1
    rw [hB]
    set s := b ⬝ᵥ z
    have h2 : z ⬝ᵥ b = s := dotProduct_comm _ _
    rw [h2] at h1
    by_contra hs
    push Not at hs
    nlinarith
  · intro hB1 a
    rw [hdot]
    have hsymm : b ⬝ᵥ (Q *ᵥ a) = a ⬝ᵥ (Q *ᵥ b) := by
      rw [dotProduct_mulVec, ← hsym, Matrix.vecMul_transpose, hsym, dotProduct_comm]
    have hpsd : ∀ r : ℝ, 0 ≤ (a - r • b) ⬝ᵥ (Q *ᵥ (a - r • b)) := fun r => hQ.posSemidef.dotProduct_mulVec_nonneg _
    have hA : 0 ≤ qform Q a := by
      have := hpsd 0
      simpa [tc_qform_eq_dot] using this
    set C := a ⬝ᵥ z with hC
    have hexp : ∀ r : ℝ, (a - r • b) ⬝ᵥ (Q *ᵥ (a - r • b)) = qform Q a - 2 * r * C + r ^ 2 * (b ⬝ᵥ z) := by
      intro r
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hQb, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, tc_qform_eq_dot, ← hQb, hsymm, hQb]
      simp only [smul_eq_mul]
      rw [← hBq, tc_qform_eq_dot, hQb]
      ring
    have h3 := hpsd C
    rw [hexp] at h3
    rw [hB] at hB1
    nlinarith [sq_nonneg C]

end GwPaper.Ct
