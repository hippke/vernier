-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcFdmtGroup
import GwPaper.LcBradyShape

/-!
# Part Lc: pre-shifting segment rows along the `f̈` parabola makes the FDMT exact for cubic phases
(package `LcFdmtPreshift`)

Paper Sect. 3.2: "the FDMT tree, which we render exact for cubic phases by pre-shifting segment rows along the `f̈`
parabola". Vernier (`incoh_tree.c`): row `s` is read at bin `j + off_s`, `off_s = lcRound(ν(t_s)/df - u_s) - k0_s`
with `ν(t) = f0 + fḋ t + f̈ t²/2` (the base template's frequency track); the tree then adds the drift track of
`LcFdmtTrack`. The label `c` below is the output bin (Vernier's root label shift `msh(d)` and the tile origin are
absorbed in `c`); `π` maps tree leaves to physical segments (Vernier's leaf reversal).

Statements:
* `lc_fdmt_preshift` (identity on index maps): the tree on the pre-shifted rows `s ↦ x (π s) (· + off s)` computes
  `∑_{s < 2^L} x (π s) (j + off s - bradyTrack L d s)`: segment `π s` is read at bin
  `off s + j - bradyTrack L d s` = (rounded parabola) + (label) - (Brady drift track).
* `lc_fdmt_preshift_group`: the same with leaf collapse `G`: segment `s` read at `j + off s - bradyTrack L d (s / G)`.
* `lc_cs_two_half` (CS-FDMT top level): two half trees at independent drifts `u, v` and offsets `a, b` sum along the
  two-piece track (`left half: j + a - τ_L(u, s)`, `right half: j + b - τ_L(v, s)`); Vernier's cubic sharing uses
  `u = q + 2m`, `v = q - 2m`, `a = msh + m + fsh`, `b = msh - q - m + fsh` for the fine `f̈` layer `m`.
* `lc_round_err`: `-1/2 < lcRound x - x ≤ 1/2`.
* `lc_preshift_bin_error` (exact decomposition): for the template with exact real bin positions
  `p_s = a_s - k0_s + c - ℓ_s` (base track `a_s`, any intended drift `ℓ_s`), the bin actually read,
  `lcRound a_s - k0_s + c - bradyTrack L d s`, differs from `p_s` by
  `(lcRound a_s - a_s) - (bradyTrack L d s - ℓ_s)`: one rounding of the base track and the Brady track error;
  no term depends on the curvature of the base track.
* `lc_preshift_cubic_exact`: for the cubic-phase base track `a_s = lcBaseBin f0 fd fdd df u t s` and the linear drift
  `ℓ_s = d s / 2^L`, the bin read is within `(L + 1)/2` bins of the template's exact track for EVERY `f0, fd, fdd`,
  every segment time `t_s` and every `s < 2^L`. (Without the pre-shift the parabola's deviation from a line,
  `fdd t_s²/(2 df)` minus its chord, would enter instead; it is unbounded in `fdd`.)

Proof plans.
* `lc_fdmt_preshift`: `lc_fdmt_eq_track L _ 0 d j`, `zero_add`, then `Finset.sum_congr rfl` and `ring_nf`
  (`j - τ + off s = j + off s - τ`, `add_sub_right_comm`).
* `lc_fdmt_preshift_group`: `lc_fdmt_group L G (lcPreRows y off) d j`; unfold `lcPreRows`; `sub_add_eq_add_sub`.
* `lc_cs_two_half`: `lc_fdmt_eq_track` twice (offsets `0` and `2^L`), `zero_add`, `Finset.sum_congr`, `ring_nf`.
* `lc_round_err`: `Int.floor_le (x + 1/2)` and `Int.lt_floor_add_one (x + 1/2)`; `linarith`.
* `lc_preshift_bin_error`: `push_cast; ring`.
* `lc_preshift_cubic_exact`: rewrite with `lc_preshift_bin_error` (`ℓ s = d s/2^L`), `abs_sub` ≤ sum of
  `|lcRound a - a| ≤ 1/2` (`lc_round_err`, `abs_le`) and `|τ - d s/2^L| ≤ L/2` (`lc_brady_dev`); `linarith`.
-/

namespace GwPaper.Lc

theorem lc_fdmt_preshift (L : ℕ) (x : ℕ → ℤ → ℝ) (π : ℕ → ℕ) (off : ℕ → ℤ) (d j : ℤ) :
    fdmtAt L (fun s i => x (π s) (i + off s)) 0 d j =
      ∑ s ∈ Finset.range (2 ^ L), x (π s) (j + off s - bradyTrack L d s) := by
  rw [lc_fdmt_eq_track]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [zero_add]
  congr 1
  ring

theorem lc_fdmt_preshift_group (L G : ℕ) (y : ℕ → ℤ → ℝ) (off : ℕ → ℤ) (d j : ℤ) :
    fdmtAt L (lcGroupRows G (lcPreRows y off)) 0 d j =
      ∑ s ∈ Finset.range (2 ^ L * G), y s (j + off s - bradyTrack L d (s / G)) := by
  rw [lc_fdmt_group]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [lcPreRows]
  congr 1
  ring

theorem lc_cs_two_half (L : ℕ) (x : ℕ → ℤ → ℝ) (u v a b j : ℤ) :
    fdmtAt L x 0 u (j + a) + fdmtAt L x (2 ^ L) v (j + b) =
      ∑ s ∈ Finset.range (2 ^ L), x s (j + a - bradyTrack L u s) +
        ∑ s ∈ Finset.range (2 ^ L), x (2 ^ L + s) (j + b - bradyTrack L v s) := by
  rw [lc_fdmt_eq_track, lc_fdmt_eq_track]
  simp only [zero_add]

theorem lc_round_err (x : ℝ) : -(1 / 2 : ℝ) < (lcRound x : ℝ) - x ∧ (lcRound x : ℝ) - x ≤ 1 / 2 := by
  unfold lcRound
  have h1 := Int.floor_le (x + 1 / 2)
  have h2 := Int.lt_floor_add_one (x + 1 / 2)
  constructor <;> linarith

theorem lc_preshift_bin_error (L : ℕ) (a ℓ : ℕ → ℝ) (k0 : ℕ → ℤ) (c d : ℤ) (s : ℕ) :
    ((lcRound (a s) - k0 s + c - bradyTrack L d s : ℤ) : ℝ) - (a s - k0 s + c - ℓ s) =
      ((lcRound (a s) : ℝ) - a s) - ((bradyTrack L d s : ℝ) - ℓ s) := by
  push_cast
  ring

theorem lc_preshift_cubic_exact (L : ℕ) (f0 fd fdd df : ℝ) (u t : ℕ → ℝ) (k0 : ℕ → ℤ) (c d : ℤ)
    {s : ℕ} (hs : s < 2 ^ L) :
    |((lcRound (lcBaseBin f0 fd fdd df u t s) - k0 s + c - bradyTrack L d s : ℤ) : ℝ) -
        (lcBaseBin f0 fd fdd df u t s - k0 s + c - (d : ℝ) * s / 2 ^ L)| ≤ ((L : ℝ) + 1) / 2 := by
  have h := lc_preshift_bin_error L (lcBaseBin f0 fd fdd df u t) (fun s => (d : ℝ) * s / 2 ^ L) k0 c d s
  have e1 := lc_round_err (lcBaseBin f0 fd fdd df u t s)
  have e2 := abs_le.mp (lc_brady_dev L d hs)
  rw [abs_le]
  constructor <;> linarith [h, e1.1, e1.2, e2.1, e2.2]

end GwPaper.Lc
