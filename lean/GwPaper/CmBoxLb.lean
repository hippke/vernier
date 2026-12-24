-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmBoxPiece
import GwPaper.CjPiece

/-!
# CmBoxLb: box-uniform Lemma S (package)

Plan. For `y ∈ cmBox lo hi`: `cm_box_piece_ok` gives `CjPieceOK y (p k) (p (k+1)) (ℓ k)` for all `k < n`; apply
`cj_pieces_bound y n p ℓ h0 hn`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cm_box_sup_pieces (lo hi : Θ) (n : ℕ) (p ℓ : ℕ → ℝ) (h0 : p 0 = -1) (hn : p n = 1)
    (hok : ∀ k < n, CmBoxPiece lo hi (p k) (p (k + 1)) (ℓ k)) :
    CmBoxSup lo hi ((1 / 2) * ∑ k ∈ Finset.range n, ℓ k) := by
  intro y hy
  exact cj_pieces_bound y n p ℓ h0 hn
    (fun k hk => cm_box_piece_ok lo hi (p k) (p (k + 1)) (ℓ k) (hok k hk) y hy)

end GwPaper.Cr
