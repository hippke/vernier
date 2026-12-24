-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChRadial
import GwPaper.ChJn

/-!
# Ch: vertices (k = 0): the χ²₄ tail

## Proof plan
`FreeIdx J` is empty (`Fintype.card_eq_zero_iff`), so `(chU J)ᵀ * N * chU J` is the empty matrix: it is PSD
(`Matrix.PosSemidef` of a matrix over an empty type: `IsEmpty` simp) with determinant `1` (`Matrix.det_isEmpty`);
hence `chDetPos = 1`, the inner integral is `1` (`chStd Noise'` is a probability measure: `Measure.pi` of probability
measures). The outer integral is `ch_radial` with `h = 1`, `y = √v` (`Real.sq_sqrt`), and
`chChiTail 1 y = √(2π)/2 · J₃(y) = e^{-y²/2}(1 + y²/2)` (`ch_chiTail_poly` with `a₀ = 1`; unfold `chJc 3`, `chJc 1`,
`chPhi`; `Real.sqrt_mul_self`, `field_simp`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ch_vertex (J : Face) (hJ : faceDim J = 0) {v : ℝ} (hv : 0 < v) :
    chFaceE J v = ENNReal.ofReal (Real.exp (-v / 2) * (1 + v / 2)) := by
  classical
  have hempty : IsEmpty (FreeIdx J) := by
    rw [← Fintype.card_eq_zero_iff]; exact hJ
  -- the determinant over an empty index type is 1 and the matrix is PSD
  have hdet : ∀ M : Matrix (FreeIdx J) (FreeIdx J) ℝ, chDetPos M = 1 := by
    intro M
    have hM : M = 0 := Subsingleton.elim _ _
    have hps : M.PosSemidef := by
      rw [hM]; exact Matrix.PosSemidef.zero
    unfold chDetPos
    simp only [hps, ite_true, Matrix.det_isEmpty]
  have hprob : IsProbabilityMeasure (chStd Noise') := by
    unfold chStd; infer_instance
  -- inner integral over the rotated noise is the indicator
  have hinner : ∀ x : Fin 4 → ℝ,
      (∫⁻ ξ', ENNReal.ofReal (chDetPos ((chU J)ᵀ * chNegS (chRad x) ξ' * chU J)) *
        (if v ≤ twoF x then 1 else 0) ∂(chStd Noise')) = if v ≤ twoF x then 1 else 0 := by
    intro x
    simp only [hdet, ENNReal.ofReal_one, one_mul]
    rw [lintegral_const, measure_univ, mul_one]
  have hy : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hrad := ch_radial (fun _ => 1) hy.le continuousOn_const (fun _ _ => zero_le_one)
    ((ch_chiTail_integrable 0 0 0 1 0 hy).congr_fun (fun r _ => by simp) measurableSet_Ioi)
  rw [Real.sq_sqrt hv.le] at hrad
  simp only [ENNReal.ofReal_one, one_mul] at hrad
  unfold chFaceE
  simp_rw [hinner]
  rw [hrad]
  congr 1
  have hfun : (fun _ : ℝ => (1 : ℝ)) = fun r => 0 * r ^ 3 + 0 * r ^ 2 + 0 * r + 1 + 0 / r := by
    funext r; simp
  rw [hfun, ch_chiTail_poly 0 0 0 1 0 hy]
  have h3 : chJc 3 (Real.sqrt v) = (Real.sqrt v) ^ 2 * chPhi (Real.sqrt v) + 2 * chPhi (Real.sqrt v) := by
    simp [chJc]
    norm_num
  have hphi : chPhi (Real.sqrt v) = (Real.sqrt (2 * π))⁻¹ * Real.exp (-(Real.sqrt v) ^ 2 / 2) := by
    simp [chPhi, gaussianPDFReal]
  have hs : Real.sqrt (2 * π) ≠ 0 := by positivity
  rw [h3, hphi, Real.sq_sqrt hv.le]
  field_simp
  ring

end GwPaper.Cr
