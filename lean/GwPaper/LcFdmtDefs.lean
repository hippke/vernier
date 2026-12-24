-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Part Lc: the Brady FDMT tree of Vernier and its tracks — definitions (package `LcFdmtDefs`, no sorry)

Source: paper Sect. 3.2 ("grid-wide incoherent merging over linear frequency drift is the fast dispersion-measure
transform (FDMT) tree, which we render exact for cubic phases by pre-shifting segment rows along the `f̈` parabola");
Vernier `src/combine/incoh_tree.c`:
* `run_brady_df` (depth-first Brady recursion): a node of level `l + 1` with drift `d` is
  `out_d[j] = L_{d >> 1}[j] + R_{d >> 1}[j - ((d + 1) >> 1)]` where `L`, `R` are the two child nodes (left half and
  right half of the leaves) and `>>` is the arithmetic shift (floor division by 2, also for negative `d`).
  Here `d >> 1 = d / 2` and `(d + 1) >> 1 = (d + 1) / 2` with Lean's `Int` division (`Int.ediv`, floor for the divisor 2).
* `tree_collapse_leaf`: a leaf is the sum of `G_inc` consecutive segment rows at the same bin (no shift).
* segment row offsets (`g_offs`): `off_s = floor(ν(t_s)/df - u_s + 0.5) - k0_s + pad` with
  `ν(t) = f0 + fḋ t + f̈ t²/2` the base template's frequency track (the `f̈` parabola), `u_s` the sub-bin offset and
  `k0_s` the first bin of segment `s`. The tree reads row `s` at bin `j + off_s` (`seg_offs[s] + k0 - halo` in the tile
  preparation), i.e. it runs on the pre-shifted rows `j ↦ x_s(j + off_s)`.
* leaf order reversal (`rev_seg`) and the root label shift (`msh = floor(d·mid_slope + 0.5)`) are relabellings: the
  first is a map from tree leaves to physical segments (any map `π` below), the second a shift of the output label.

Objects (rows are functions `ℤ → ℝ`; out-of-range bins are zeros in Vernier, any values here):
* `fdmtAt L x o d j`: the value of the Brady node with `2^L` leaves `x o, …, x (o + 2^L - 1)` at drift `d`, bin `j`.
* `bradyTrack L d s`: the shift (in bins, subtracted) at which leaf `s < 2^L` is read by the node of drift `d`
  (recursive definition mirroring the tree); `bradyClosed L d s` its closed form
  `∑_{k < L, bit k of s set} (d / 2^(L-1-k) - d / 2^(L-k))`.
* `lcRound x = ⌊x + 1/2⌋` (Vernier's `floor(x + 0.5)`).
* `lcGroupRows G x t j = ∑_{g < G} x (t G + g) j` (leaf collapse of `G` segments).
* `lcPreRows x off s j = x s (j + off s)` (pre-shifted rows).
* `lcBaseBin f0 fd fdd df u t s = (f0 + fd t_s + fdd t_s²/2)/df - u_s`: real bin position of the base cubic-phase
  template in segment `s` (frequency track of a cubic phase is the parabola `f0 + fd t + fdd t²/2`).
-/

namespace GwPaper.Lc

/-- The Brady FDMT node with `2^L` leaves `x o, …, x (o + 2^L - 1)` at drift `d` and bin `j`:
leaf value `x o j`; a level-`(L+1)` node adds its left child at drift `d / 2` and its right child at drift `d / 2`,
read `(d + 1) / 2` bins earlier (`run_brady_df` in `incoh_tree.c`). -/
def fdmtAt : ℕ → (ℕ → ℤ → ℝ) → ℕ → ℤ → ℤ → ℝ
  | 0, x, o, _, j => x o j
  | L + 1, x, o, d, j => fdmtAt L x o (d / 2) j + fdmtAt L x (o + 2 ^ L) (d / 2) (j - (d + 1) / 2)

/-- The Brady track: the bin shift at which leaf `s` (`s < 2^L`) enters the node of drift `d`. -/
def bradyTrack : ℕ → ℤ → ℕ → ℤ
  | 0, _, _ => 0
  | L + 1, d, s =>
    if s < 2 ^ L then bradyTrack L (d / 2) s else (d + 1) / 2 + bradyTrack L (d / 2) (s - 2 ^ L)

/-- Closed form of the Brady track: bit `k` of the leaf index contributes `d / 2^(L-1-k) - d / 2^(L-k)`. -/
def bradyClosed (L : ℕ) (d : ℤ) (s : ℕ) : ℤ :=
  ∑ k ∈ Finset.range L, if s.testBit k then d / 2 ^ (L - 1 - k) - d / 2 ^ (L - k) else 0

/-- Vernier's rounding `floor(x + 0.5)`. -/
noncomputable def lcRound (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

/-- Leaf collapse: leaf `t` is the sum of the `G` segment rows `t G, …, t G + G - 1` at the same bin. -/
def lcGroupRows (G : ℕ) (x : ℕ → ℤ → ℝ) (t : ℕ) (j : ℤ) : ℝ :=
  ∑ g ∈ Finset.range G, x (t * G + g) j

/-- Pre-shifted rows: row `s` read at bin `j + off s`. -/
def lcPreRows (x : ℕ → ℤ → ℝ) (off : ℕ → ℤ) (s : ℕ) (j : ℤ) : ℝ := x s (j + off s)

/-- Real bin position of the base cubic-phase template (frequency `f0 + fd t + fdd t²/2`) in segment `s`
(segment mid-time `t s`, bin width `df`, sub-bin offset `u s`). -/
noncomputable def lcBaseBin (f0 fd fdd df : ℝ) (u t : ℕ → ℝ) (s : ℕ) : ℝ :=
  (f0 + fd * t s + fdd * t s ^ 2 / 2) / df - u s

end GwPaper.Lc
