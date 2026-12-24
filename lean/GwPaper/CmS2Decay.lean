-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjPiece

/-!
# CmS2Decay: `‖G(a,b,c)‖² (2b - 6c) ≤ 4` for `0 ≤ c`, `3c < b` (package)

Plan. One root piece on `[-1, 1]`: `λ = 2b - 6c > 0`, `cjDDPhi y v = 2b + 6cv ≥ λ` for `v ≥ -1` (`c ≥ 0`), `ℓ = 4/√λ`
(`λ ℓ² = 16`); `cj_pieces_bound` with `n = 1`, `p = ![-1, 1]`-style function (`fun k => if k = 0 then -1 else 1`) gives
`‖G‖ ≤ ℓ/2 = 2/√λ`; square (`Real.sq_sqrt`, `div_pow`), `field_simp`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cm_S2_decay (a b c : ℝ) (hc : 0 ≤ c) (hb : 3 * c < b) :
    ‖cdG ![a, b, c]‖ ^ 2 * (2 * b - 6 * c) ≤ 4 := by
  have hlam : 0 < 2 * b - 6 * c := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = 4 / Real.sqrt (2 * b - 6 * c) := ⟨_, rfl⟩
  have hsq : Real.sqrt (2 * b - 6 * c) ^ 2 = 2 * b - 6 * c := Real.sq_sqrt hlam.le
  have hsqpos : 0 < Real.sqrt (2 * b - 6 * c) := Real.sqrt_pos.2 hlam
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; positivity
  have hℓsq : (2 * b - 6 * c) * ℓ ^ 2 = 16 := by
    rw [hℓ, div_pow, hsq]; field_simp; norm_num
  have hpiece : CjPieceOK ![a, b, c] (-1) 1 ℓ := by
    refine ⟨by norm_num, hℓ0, ?_⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨2 * b - 6 * c, hlam, le_of_eq hℓsq.symm, Or.inl ?_⟩))))
    intro v hv
    obtain ⟨hv1, _⟩ := hv
    simp only [cjDDPhi, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith [mul_nonneg hc (by linarith : (0 : ℝ) ≤ v + 1)]
  have hbound := cj_pieces_bound ![a, b, c] 1 (fun k => if k = 0 then -1 else 1) (fun _ => ℓ)
    (by simp) (by simp) (fun k hk => by
      obtain rfl : k = 0 := by omega
      simpa using hpiece)
  simp only [Finset.sum_range_one] at hbound
  have h0 : 0 ≤ ‖cdG ![a, b, c]‖ := norm_nonneg _
  have hsq2 : ‖cdG ![a, b, c]‖ ^ 2 ≤ (1 / 2 * ℓ) ^ 2 := pow_le_pow_left₀ h0 hbound 2
  calc ‖cdG ![a, b, c]‖ ^ 2 * (2 * b - 6 * c) ≤ (1 / 2 * ℓ) ^ 2 * (2 * b - 6 * c) :=
        mul_le_mul_of_nonneg_right hsq2 hlam.le
    _ = (2 * b - 6 * c) * ℓ ^ 2 / 4 := by ring
    _ = 4 := by rw [hℓsq]; norm_num

end GwPaper.Cr
