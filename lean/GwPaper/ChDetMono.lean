-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: the determinant is monotone in the Loewner order on PSD matrices

`0 ⪯ A ⪯ B ⇒ det A ≤ det B` (real symmetric matrices, any finite index type).

## Proof plan
* `B = A + (B - A)` is PSD (`Matrix.PosSemidef.add`), so `0 ≤ det B` (`Matrix.PosSemidef.det_nonneg`).
* Case `det B = 0`: there is `v ≠ 0` with `B v = 0` (`Matrix.exists_mulVec_eq_zero_iff`); then
  `0 ≤ vᵀ A v ≤ vᵀ B v = 0`, so `vᵀ A v = 0` and `A v = 0` for PSD `A` (`Matrix.PosSemidef.dotProduct_mulVec_zero_iff`),
  hence `det A = 0`.
* Case `det B > 0`: `B` is positive definite (`Matrix.PosSemidef.posDef_iff_det_ne_zero`); let `S = CFC.sqrt B`
  (PD, `S² = B`, `det S² = det B`; `Matrix.det_sqrt`) and `C = S⁻¹ A S⁻¹`: `C` and `1 - C = S⁻¹ (B - A) S⁻¹` are PSD
  (`Matrix.PosSemidef.conjTranspose_mul_mul_same`). The eigenvalues of the Hermitian `C` lie in `[0, 1]`
  (`Matrix.IsHermitian.eigenvalues_eq`, Rayleigh quotient with the eigenvector basis), so
  `det C = Π λ_i ≤ 1` (`Matrix.IsHermitian.det_eq_prod_eigenvalues`, `Finset.prod_le_one`), and
  `det A = det B · det C ≤ det B` (`Matrix.det_mul`, `Matrix.det_nonsing_inv`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder

noncomputable section

namespace GwPaper.Cr

private lemma ch_det_le_one_aux {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) (h1C : (1 - C).PosSemidef) : C.det ≤ 1 := by
  have hH := hC.isHermitian
  rw [hH.det_eq_prod_eigenvalues]
  apply Finset.prod_le_one₀
  · intro i _; simpa using hC.eigenvalues_nonneg i
  · intro i _
    have he := hH.eigenvalues_eq i
    have hn : ‖hH.eigenvectorBasis i‖ = 1 := (hH.eigenvectorBasis).orthonormal.1 i
    have h2 := h1C.dotProduct_mulVec_nonneg (⇑(hH.eigenvectorBasis i))
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h2
    have hv : star (⇑(hH.eigenvectorBasis i)) ⬝ᵥ (⇑(hH.eigenvectorBasis i)) = 1 := by
      have h := real_inner_self_eq_norm_sq (hH.eigenvectorBasis i)
      rw [hn, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      simpa using h
    simp only [RCLike.re_to_real] at he
    simp only [RCLike.ofReal_real_eq_id, id]
    linarith

theorem ch_det_mono {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) : A.det ≤ B.det := by
  have hB : B.PosSemidef := by simpa using hA.add hBA
  rcases eq_or_ne B.det 0 with h0 | h0
  · obtain ⟨v, hv0, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := hA.dotProduct_mulVec_nonneg v
    have h2 := hBA.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, hBv, dotProduct_sub] at h2
    simp only [dotProduct_zero] at h2
    have h3 : star v ⬝ᵥ A *ᵥ v = 0 := le_antisymm (by linarith) h1
    have hAv := hA.dotProduct_mulVec_zero_iff.mp h3
    have : A.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hAv⟩
    rw [this, h0]
  · set S := CFC.sqrt B with hSdef
    have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
    have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
    have hdS : S.det * S.det = B.det := by rw [← Matrix.det_mul, hSS]
    have hdS0 : S.det ≠ 0 := by
      intro h; apply h0; rw [← hdS, h, zero_mul]
    have hU : IsUnit S.det := isUnit_iff_ne_zero.mpr hdS0
    set Si := S⁻¹ with hSi
    have hSiH : Siᴴ = Si := by
      rw [hSi, Matrix.conjTranspose_nonsing_inv, hS.isHermitian.eq]
    have hC : (Si * A * Si).PosSemidef := by
      have h := hA.mul_mul_conjTranspose_same Si
      rwa [hSiH] at h
    have h1C : (1 - Si * A * Si).PosSemidef := by
      have h := hBA.mul_mul_conjTranspose_same Si
      rw [hSiH] at h
      have e : Si * (B - A) * Si = 1 - Si * A * Si := by
        rw [Matrix.mul_sub, Matrix.sub_mul, ← hSS, ← Matrix.mul_assoc, hSi,
          Matrix.nonsing_inv_mul _ hU, Matrix.one_mul, Matrix.mul_nonsing_inv _ hU]
      rwa [e] at h
    have hle := ch_det_le_one_aux hC h1C
    rw [Matrix.det_mul, Matrix.det_mul, hSi, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hle
    have hpos : 0 < S.det * S.det := mul_self_pos.mpr hdS0
    rw [← hdS]
    have : (S.det)⁻¹ * A.det * (S.det)⁻¹ = A.det / (S.det * S.det) := by field_simp
    rw [this, div_le_one hpos] at hle
    exact hle

end GwPaper.Cr
