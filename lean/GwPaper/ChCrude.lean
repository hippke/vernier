-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChCrudePt
import GwPaper.ChBetaF
import GwPaper.ChRadial
import GwPaper.ChJn

/-!
# Ch: edges and facets (k = 1, 2)

`chFaceE J (y²) ≤ det(UᵀU) · chChiTail (r ↦ (r + √(1202/91))^k) y`.

## Proof plan
For each `x` with `v ≤ twoF x` (so `r = chRad x ≥ y > 0`): `ch_crude_pt` under the inner integral
(`lintegral_mono`, `ENNReal.ofReal_le_ofReal`), `chGram J ≥ 0` out of the integral (`lintegral_const_mul'`), then
`ch_beta_frob_moment` (`k ≤ 2`). The outer integral is `ch_radial` with `h r = (r + √(1202/91))^k` (continuous,
nonnegative; integrable by `ch_chiTail_integrable` after expanding the power, `k ≤ 2`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma chcr_int (k : ℕ) (hk : k ≤ 2) {y : ℝ} (hy : 0 < y) (c : ℝ) :
    IntegrableOn (fun r : ℝ => (r + c) ^ k * (r ^ 3 * Real.exp (-(r ^ 2) / 2) / 2)) (Ioi y) := by
  interval_cases k
  · refine (ch_chiTail_integrable 0 0 0 1 0 hy).congr_fun (fun r _ => ?_) measurableSet_Ioi
    ring
  · refine (ch_chiTail_integrable 0 0 1 c 0 hy).congr_fun (fun r _ => ?_) measurableSet_Ioi
    ring
  · refine (ch_chiTail_integrable 0 1 (2 * c) (c ^ 2) 0 hy).congr_fun (fun r _ => ?_) measurableSet_Ioi
    ring

theorem ch_crude (J : Face) (hk : faceDim J ≤ 2) {y : ℝ} (hy : 0 < y) :
    chFaceE J (y ^ 2) ≤
      ENNReal.ofReal (chGram J * chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ faceDim J) y) := by
  have hc0 : 0 ≤ Real.sqrt (1202 / 91) := Real.sqrt_nonneg _
  have hG : ((chU J)ᵀ * chU J).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (chU J)
  have hG0 : 0 ≤ chGram J := hG.det_nonneg
  -- pointwise in the value `x`: the inner `ξ'`-integral against the indicator
  have hkey : ∀ x : Fin 4 → ℝ,
      ∫⁻ ξ', ENNReal.ofReal (chDetPos ((chU J)ᵀ * chNegS (chRad x) ξ' * chU J)) *
          (if y ^ 2 ≤ twoF x then 1 else 0) ∂(chStd Noise') ≤
        ENNReal.ofReal (chGram J * (chRad x + Real.sqrt (1202 / 91)) ^ faceDim J) *
          (if y ^ 2 ≤ twoF x then 1 else 0) := by
    intro x
    by_cases hx : y ^ 2 ≤ twoF x
    · have hr : 0 < chRad x := Real.sqrt_pos.2 (lt_of_lt_of_le (pow_pos hy 2) hx)
      simp only [hx, ↓reduceIte, mul_one]
      calc ∫⁻ ξ', ENNReal.ofReal (chDetPos ((chU J)ᵀ * chNegS (chRad x) ξ' * chU J)) ∂(chStd Noise')
          ≤ ∫⁻ ξ', ENNReal.ofReal (chGram J) *
              ENNReal.ofReal ((chRad x + Real.sqrt (∑ a, ∑ b, chBeta ξ' a b ^ 2)) ^ faceDim J)
              ∂(chStd Noise') := by
            refine lintegral_mono fun ξ' => ?_
            rw [← ENNReal.ofReal_mul hG0]
            exact ENNReal.ofReal_le_ofReal (ch_crude_pt (chU J) hr ξ')
        _ = ENNReal.ofReal (chGram J) * ∫⁻ ξ', ENNReal.ofReal
              ((chRad x + Real.sqrt (∑ a, ∑ b, chBeta ξ' a b ^ 2)) ^ faceDim J) ∂(chStd Noise') :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (chGram J) * ENNReal.ofReal ((chRad x + Real.sqrt (1202 / 91)) ^ faceDim J) :=
            by gcongr; exact ch_beta_frob_moment hr.le (faceDim J) hk
        _ = ENNReal.ofReal (chGram J * (chRad x + Real.sqrt (1202 / 91)) ^ faceDim J) :=
            (ENNReal.ofReal_mul hG0).symm
    · simp [hx]
  have hh : ContinuousOn (fun r : ℝ => (r + Real.sqrt (1202 / 91)) ^ faceDim J) (Ici y) :=
    ((continuous_id.add continuous_const).pow _).continuousOn
  have hpos : ∀ r : ℝ, y ≤ r → 0 ≤ (fun r : ℝ => (r + Real.sqrt (1202 / 91)) ^ faceDim J) r := by
    intro r hr
    exact pow_nonneg (by linarith) _
  have hrad : ∫⁻ x, ENNReal.ofReal ((chRad x + Real.sqrt (1202 / 91)) ^ faceDim J) *
      (if y ^ 2 ≤ twoF x then 1 else 0) ∂(chStd (Fin 4)) =
      ENNReal.ofReal (chChiTail (fun r : ℝ => (r + Real.sqrt (1202 / 91)) ^ faceDim J) y) :=
    ch_radial (fun r : ℝ => (r + Real.sqrt (1202 / 91)) ^ faceDim J) hy.le hh hpos
      (chcr_int (faceDim J) hk hy (Real.sqrt (1202 / 91)))
  unfold chFaceE
  calc ∫⁻ x, ∫⁻ ξ', ENNReal.ofReal (chDetPos ((chU J)ᵀ * chNegS (chRad x) ξ' * chU J)) *
          (if y ^ 2 ≤ twoF x then 1 else 0) ∂(chStd Noise') ∂(chStd (Fin 4))
      ≤ ∫⁻ x, ENNReal.ofReal (chGram J * (chRad x + Real.sqrt (1202 / 91)) ^ faceDim J) *
          (if y ^ 2 ≤ twoF x then 1 else 0) ∂(chStd (Fin 4)) := lintegral_mono fun x => hkey x
    _ = ∫⁻ x, ENNReal.ofReal (chGram J) *
          (ENNReal.ofReal ((chRad x + Real.sqrt (1202 / 91)) ^ faceDim J) *
            (if y ^ 2 ≤ twoF x then 1 else 0)) ∂(chStd (Fin 4)) :=
          lintegral_congr fun x => by rw [ENNReal.ofReal_mul hG0, mul_assoc]
    _ = ENNReal.ofReal (chGram J) * ∫⁻ x, ENNReal.ofReal ((chRad x + Real.sqrt (1202 / 91)) ^ faceDim J) *
          (if y ^ 2 ≤ twoF x then 1 else 0) ∂(chStd (Fin 4)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (chGram J) * ENNReal.ofReal (chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ faceDim J) y) := by
          rw [hrad]
    _ = ENNReal.ofReal (chGram J * chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ faceDim J) y) :=
          (ENNReal.ofReal_mul hG0).symm

end GwPaper.Cr
