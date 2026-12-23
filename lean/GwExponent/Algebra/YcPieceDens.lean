-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcDefs
import GwExponent.Algebra.YbMain

/-!
# Yc package `YcPieceDens`: Yb's piece bounds in the uniform form `ycD`, `ycV`

Statements (`3 ≤ k ≤ 5`, `yeNet ε ≠ 0`, distinct `a, b, m`, `R > 0`, `0 < δ ≤ 1/2`):
* `yc_piece_density`: `∫⁻_{piece} φ(yeF ε x) ≤ ycD k R δ · ∫⁻ φ` (`ycD = 1000/R` for `k = 5`, `36 R^{k-6}/δ` else).
* `yc_piece_vol`: `volume (piece) ≤ ycV k R δ = 2·4^{k-3} R^k δ^{k-2}`.
* `ycD_nonneg`, `ycV_nonneg`.

Source: EXTENSION.md B1 via `YbMain` (`yb_piece_density`, `yb_piece_density5`, `yb_piece_volume`).

Proof plan:
* `yc_piece_density`: `by_cases h5 : k = 5`.
  `k = 5`: `subst h5`; `rw [ycD, if_pos rfl]`; `exact yb_piece_density5 ε hε hab ham hbm hR hδ hδ2 φ hφ`.
  `k ≠ 5`: `k ≤ 4` (`omega`); `rw [ycD, if_neg h5]`; `exact yb_piece_density hk3 (by omega) ε hab ham hbm hR hδ hδ2 φ hφ`.
* `yc_piece_vol`: `exact yb_piece_volume hk3 hk5 hab ham hbm hR hδ hδ2` (`ycV` unfolds to the same expression).
* `ycD_nonneg`: `unfold ycD; split_ifs` then `positivity` (`Real.rpow_nonneg`). `ycV_nonneg`: `unfold ycV; positivity`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_piece_density {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) (ε : Fin k → Bool) (hε : yeNet ε ≠ 0)
    {a b m : Fin k} (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in yePiece a b m R c δ, φ (yeF ε x) ≤ ENNReal.ofReal (ycD k R δ) * ∫⁻ y, φ y := by
  by_cases h5 : k = 5
  · subst h5
    rw [ycD, if_pos rfl]
    exact yb_piece_density5 ε hε hab ham hbm hR hδ hδ2 φ hφ
  · have hk4 : k ≤ 4 := by omega
    rw [ycD, if_neg h5]
    exact yb_piece_density hk3 hk4 ε hab ham hbm hR hδ hδ2 φ hφ

theorem yc_piece_vol {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) {a b m : Fin k} (hab : a ≠ b) (ham : a ≠ m)
    (hbm : b ≠ m) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    volume (yePiece a b m R c δ) ≤ ENNReal.ofReal (ycV k R δ) := by
  unfold ycV
  exact yb_piece_volume hk3 hk5 hab ham hbm hR hδ hδ2

theorem ycD_nonneg (k : ℕ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) : 0 ≤ ycD k R δ := by
  unfold ycD
  split_ifs
  · positivity
  · exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hR.le _)) hδ.le

theorem ycV_nonneg (k : ℕ) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) : 0 ≤ ycV k R δ := by
  unfold ycV
  positivity

end GwExponent.Algebra
