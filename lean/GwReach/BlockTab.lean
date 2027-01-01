-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Block table with a random cell offset: the read offset is stochastically monotone in the child's offset

Shared block table (`combine.blocktab`, src/combine/coh_segcomb.c): in block `g` a child reads the block statistic of the cell
nearest to its own frequency on the grid `(c + u_g) / (P T)`, `u_g ~ U[0, 1)` per block. Seen from the signal, the read
template's offset (in cycles) is `x + R` with `x` the child's offset and `R ~ U[-w, w]`, `w = 1 / (2 P)`.
The certificate (offline certification tool, mode `rand`) bounds the block's retained power by a function `f` that is
non-increasing in the absolute offset, evaluated at the cell's worst offset `xm ≥ |x|`. It needs:

  `P(|x + R| ≤ s) ≥ P(|xm + R| ≤ s)` for all `s ≥ 0` when `|x| ≤ |xm|`,

i.e. `|x + R|` is stochastically smaller than `|xm + R|`; then `f(|x + R|)` dominates `f(|xm + R|)` (quantile
coupling, independent across blocks) and the Hoeffding bound on `Σ_g f(|xm_g + R_g|)` is a valid lower bound.
Since `P(|y + R| ≤ s) = vol([y - w, y + w] ∩ [-s, s]) / (2 w)`, the statement is `overlap_antitone` below.

* `overlap_antitone`: `vol([y - w, y + w] ∩ [-s, s]) ≤ vol([x - w, x + w] ∩ [-s, s])` whenever `|x| ≤ |y|`.
-/

open MeasureTheory Set

namespace GwReach

/-- The overlap length of a window of half-width `w` centred at `x` with `[-s, s]`, as a real expression. -/
lemma overlap_len_antitone {w s x y : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) (hxy : |x| ≤ |y|) :
    min (y + w) s - max (y - w) (-s) ≤ max 0 (min (x + w) s - max (x - w) (-s)) := by
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

/-- **Window overlap is antitone in the absolute centre.** For `w, s ≥ 0` and `|x| ≤ |y|`:
`vol([y - w, y + w] ∩ [-s, s]) ≤ vol([x - w, x + w] ∩ [-s, s])`. -/
theorem overlap_antitone {w s x y : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) (hxy : |x| ≤ |y|) :
    volume (Icc (y - w) (y + w) ∩ Icc (-s) s) ≤ volume (Icc (x - w) (x + w) ∩ Icc (-s) s) := by
  rw [Icc_inter_Icc, Icc_inter_Icc, Real.volume_Icc, Real.volume_Icc]
  calc ENNReal.ofReal (min (y + w) s - max (y - w) (-s))
      ≤ ENNReal.ofReal (max 0 (min (x + w) s - max (x - w) (-s))) :=
        ENNReal.ofReal_le_ofReal (overlap_len_antitone hw hs hxy)
    _ = ENNReal.ofReal (min (x + w) s - max (x - w) (-s)) := by
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]

end GwReach
