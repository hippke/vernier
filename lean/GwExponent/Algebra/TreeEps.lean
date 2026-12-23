-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeDefs

/-!
# The constants ε and τ of Thm B (package `TreeEps`)

`treeEps c jhi = min 1 (c / (8 (jhi - 7)))` (window `[8, jhi]` of `jhi - 7` degrees),
`treeTau b jhi Ns H ε = (ε^{(3b+16)/8} / (2 b jhi N_s H²))²`; for `b = 8`: `ε^{10} / (256 jhi² N_s² H⁴)`.

Proof plan. `lt_min`, `div_pos` (`jhi - 7 ≥ 1`); `min_le_left`; window: `min_le_right` and `mul_div_cancel₀`;
`treeTau_pos`: `pow_pos`, `Real.rpow_pos_of_pos`, `div_pos`; `b = 8`: `(3·8+16)/8 = 5`, `Real.rpow_natCast`,
`ring`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem treeEps_pos {c : ℝ} (hc : 0 < c) {jhi : ℕ} (hj : 8 ≤ jhi) : 0 < treeEps c jhi := by
  have h8 : (8 : ℝ) ≤ (jhi : ℝ) := by exact_mod_cast hj
  have hpos : (0 : ℝ) < 8 * ((jhi : ℝ) - 7) := mul_pos (by norm_num) (by linarith)
  unfold treeEps
  exact lt_min one_pos (div_pos hc hpos)

theorem treeEps_le_one (c : ℝ) (jhi : ℕ) : treeEps c jhi ≤ 1 := by
  unfold treeEps
  exact min_le_left _ _

theorem treeEps_window {c : ℝ} (hc : 0 < c) {jhi : ℕ} (hj : 8 ≤ jhi) :
    ((jhi : ℝ) - 7) * treeEps c jhi ≤ c / 8 := by
  have h8 : (8 : ℝ) ≤ (jhi : ℝ) := by exact_mod_cast hj
  have hpos : (0 : ℝ) < (jhi : ℝ) - 7 := by linarith
  unfold treeEps
  calc ((jhi : ℝ) - 7) * min 1 (c / (8 * ((jhi : ℝ) - 7)))
      ≤ ((jhi : ℝ) - 7) * (c / (8 * ((jhi : ℝ) - 7))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
    _ = c / 8 := by field_simp

theorem treeTau_pos {b jhi : ℕ} (hb : 1 ≤ b) (hj : 1 ≤ jhi) {Ns H eps : ℝ} (hNs : 0 < Ns) (hH : 0 < H)
    (he : 0 < eps) : 0 < treeTau b jhi Ns H eps := by
  have hb0 : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj0 : (0 : ℝ) < (jhi : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold treeTau
  apply pow_pos
  apply div_pos
  · exact Real.rpow_pos_of_pos he _
  · exact mul_pos (mul_pos (mul_pos (mul_pos two_pos hb0) hj0) hNs) (pow_pos hH 2)

theorem treeTau_eight (jhi : ℕ) (Ns H : ℝ) {eps : ℝ} (he : 0 ≤ eps) :
    treeTau 8 jhi Ns H eps = eps ^ 10 / (256 * (jhi : ℝ) ^ 2 * Ns ^ 2 * H ^ 4) := by
  have hexp : ((3 * 8 + 16 : ℕ) : ℝ) / 8 = ((5 : ℕ) : ℝ) := by norm_num
  unfold treeTau
  rw [hexp, Real.rpow_natCast]
  rw [div_pow]
  ring

end GwExponent.Algebra
