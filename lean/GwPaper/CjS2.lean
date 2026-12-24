-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjPiece

/-!
# CjS2: large `b` (U6 S2) (package)

If `c ≥ 0` and `b ≥ 3c + 3` then `φ'' = 2b + 6cv ≥ 2(b - 3c) ≥ 6 =: λ` on `[-1,1]`; one root piece with
`λ ℓ² ≥ 16` for `ℓ = 5/3` (`6 · 25/9 = 16.67`): `‖∫_{-1}^{1}‖ ≤ 5/3`, `‖G‖ ≤ 5/6 ≤ 43/50`
(`cj_piece_bound` with the root case, `cj_pieces_bound` with `n = 1`).
(U6's sharper `√(2/(b-3c))` is not needed.)
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cj_sup_S2 (a b c : ℝ) (hc : 0 ≤ c) (hb : 3 * c + 3 ≤ b) : ‖cdG ![a, b, c]‖ ≤ 5 / 6 := by
  have hok : ∀ k < 1, CjPieceOK ![a, b, c] ((fun k : ℕ => if k = 0 then (-1 : ℝ) else 1) k)
      ((fun k : ℕ => if k = 0 then (-1 : ℝ) else 1) (k + 1)) ((fun _ : ℕ => (5 / 3 : ℝ)) k) := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [ite_true, Nat.zero_add, one_ne_zero, ite_false]
    refine ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
    refine ⟨6, by norm_num, by norm_num, Or.inl fun v hv => ?_⟩
    obtain ⟨h1, h2⟩ := hv
    unfold cjDDPhi
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith
  have := cj_pieces_bound ![a, b, c] 1 (fun k : ℕ => if k = 0 then (-1 : ℝ) else 1)
    (fun _ : ℕ => (5 / 3 : ℝ)) (by simp) (by simp) hok
  simpa using this.trans (by norm_num)

end GwPaper.Cr
