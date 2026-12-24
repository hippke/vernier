-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: the interior face in whitened coordinates

For the interior `J = (1,1,1)`: `faceDim = 3`, `U = Mwᵀ` (tangents are the unit vectors), `det(UᵀU) = det(Mw)²` and
`det(Uᵀ N U) 1{⪰ 0} = det(Mw)² det(N) 1{N ⪰ 0}`.

## Proof plan
* `FreeIdx chJint ≃ Fin 3` (`Equiv.subtypeUnivEquiv`, every `J i = 1`); `faceTan chJint i = Pi.single i 1` (the
  `i = 0` case: `J 1 = 1 ≠ 0`, `J 2 = 1 ≠ 2`), so `chV chJint` is the identity after reindexing and `chU = Mwᵀ`.
* `Matrix.det_reindex_self`/`Matrix.det_submatrix_equiv_self`, `Matrix.det_mul`, `Matrix.det_transpose`.
* PSD: `Mw N Mwᵀ ⪰ 0 ↔ N ⪰ 0` for invertible `Mw` (`Matrix.PosSemidef.conjTranspose_mul_mul_same` both ways with
  `Mw⁻¹`; `det Mw = π³T⁶/(360√105) ≠ 0`: `Matrix.det_fin_three`, positivity).
* `ch_intFace`: pointwise equality of the integrands, `ENNReal.ofReal_mul` (`det(Mw)² ≥ 0`), `lintegral_const_mul`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma chif_det_ne : chMw.det ≠ 0 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have h5 : (0 : ℝ) < Real.sqrt 5 := by positivity
  have h7 : (0 : ℝ) < Real.sqrt 7 := by positivity
  have hT : (0 : ℝ) < Tspan := by unfold Tspan; norm_num
  rw [chMw, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const]
  have : π * Tspan / Real.sqrt 3 * (π * Tspan ^ 2 / (6 * Real.sqrt 5)) * (π * Tspan ^ 3 / (60 * Real.sqrt 7)) ≠ 0 := by
    positivity
  intro h
  apply this
  linarith

private def chifE : FreeIdx chJint ≃ Fin 3 := Equiv.subtypeUnivEquiv (fun i => by simp [chJint])

private lemma chif_tan (i : Fin 3) : faceTan chJint i = Pi.single i 1 := by
  by_cases h : i = 0
  · subst h
    ext k
    fin_cases k <;> simp [faceTan, chJint]
  · simp [faceTan, h]

private lemma chif_V : chV chJint = (1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix id (fun i : FreeIdx chJint => i.1) := by
  ext k i
  simp [chV, chif_tan, Matrix.one_apply, Pi.single_apply]

private lemma chif_U : chU chJint = chMwᵀ.submatrix id (fun i : FreeIdx chJint => i.1) := by
  rw [chU, chif_V]
  ext k i
  simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]

private lemma chif_cong (N : Matrix (Fin 3) (Fin 3) ℝ) :
    (chU chJint)ᵀ * N * chU chJint = (chMw * N * chMwᵀ).submatrix chifE chifE := by
  rw [chif_U]
  ext i j
  simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, chifE]
  rfl

theorem ch_faceDim_int : faceDim chJint = 3 := by
  unfold faceDim
  rw [Fintype.card_congr chifE]
  simp

private lemma chif_det (N : Matrix (Fin 3) (Fin 3) ℝ) :
    ((chU chJint)ᵀ * N * chU chJint).det = chMw.det ^ 2 * N.det := by
  rw [chif_cong, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

private lemma chif_psd (N : Matrix (Fin 3) (Fin 3) ℝ) :
    ((chU chJint)ᵀ * N * chU chJint).PosSemidef ↔ N.PosSemidef := by
  rw [chif_cong, Matrix.posSemidef_submatrix_equiv]
  have hu : IsUnit chMw := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 chif_det_ne)
  constructor
  · intro h
    have := h.conjTranspose_mul_mul_same ((chMwᵀ)⁻¹)
    have e : ((chMwᵀ)⁻¹)ᴴ * (chMw * N * chMwᵀ) * (chMwᵀ)⁻¹ = N := by
      have hu' : IsUnit chMwᵀ := (Matrix.isUnit_iff_isUnit_det _).2 (by
        rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 chif_det_ne)
      have e1 : ((chMwᵀ)⁻¹)ᵀ = chMw⁻¹ := by
        rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, e1]
      calc _ = (chMw⁻¹ * chMw) * N * (chMwᵀ * (chMwᵀ)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = N := by
              rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.1 hu),
                Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.1 hu'), Matrix.one_mul, Matrix.mul_one]
    rwa [e] at this
  · intro h
    have := h.conjTranspose_mul_mul_same chMwᵀ
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at this

theorem ch_gram_int : chGram chJint = chMw.det ^ 2 := by
  have := chif_det 1
  simpa [chGram] using this

theorem ch_intFace (v : ℝ) : chFaceE chJint v = ENNReal.ofReal (chMw.det ^ 2) * chIntE v := by
  unfold chFaceE chIntE
  have hpt : ∀ x ξ', ENNReal.ofReal (chDetPos ((chU chJint)ᵀ * chNegS (chRad x) ξ' * chU chJint)) =
      ENNReal.ofReal (chMw.det ^ 2) * ENNReal.ofReal (chDetPos (chNegS (chRad x) ξ')) := by
    intro x ξ'
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    unfold chDetPos
    by_cases h : (chNegS (chRad x) ξ').PosSemidef
    · simp [h, (chif_psd _).2 h, chif_det]
    · have h' : ¬ ((chU chJint)ᵀ * chNegS (chRad x) ξ' * chU chJint).PosSemidef := fun h2 => h ((chif_psd _).1 h2)
      simp [h, h']
  simp_rw [hpt, mul_assoc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end GwPaper.Cr
