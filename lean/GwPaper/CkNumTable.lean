-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDefs

/-!
# CkNumTable (kernel leaf): the running-minimum table is below the cell weights, Abel weights

All statements are about rational numbers computed from the tables in `CkData` and `ckLev` (1853 non-zero cells of
121 x 120) (asserts `WT[a] ≤ W[a]`, `OM ≥ 0`, `Σ OM = 1`).

## Plan
`decide +kernel` (bounded `∀ a < n` is decidable). MEASURED: `∀ a < 4, ckWt (a+96) ≤ ckW (a+96)` and
`ck_om_nonneg` together pass in 10 s; the full `∀ a < 121` in one theorem is KILLED by the 6 GB cap. Split `ck_wt_le` into
blocks of at most 8 rows (`∀ a < 8, ckWt (a + 8i) ≤ ckW (a + 8i)`, 16 theorems), and if one file still exceeds the cap move
blocks into separate files `CkNumTable1..3` (prefix Ck); combine with `interval_cases`/`omega`.
`ck_wt_mono`, `ck_wt_nonneg`, `ck_om_nonneg` are cheap (table entries only).
Expected 20-60 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ck_wt_blk0 : ∀ r < 8, ckWt (r + 8 * 0) ≤ ckW (r + 8 * 0) := by
  decide +kernel

theorem ck_wt_blk1 : ∀ r < 8, ckWt (r + 8 * 1) ≤ ckW (r + 8 * 1) := by
  decide +kernel

theorem ck_wt_blk2 : ∀ r < 8, ckWt (r + 8 * 2) ≤ ckW (r + 8 * 2) := by
  decide +kernel

theorem ck_wt_blk3 : ∀ r < 8, ckWt (r + 8 * 3) ≤ ckW (r + 8 * 3) := by
  decide +kernel

theorem ck_wt_blk4 : ∀ r < 8, ckWt (r + 8 * 4) ≤ ckW (r + 8 * 4) := by
  decide +kernel

theorem ck_wt_blk5 : ∀ r < 8, ckWt (r + 8 * 5) ≤ ckW (r + 8 * 5) := by
  decide +kernel

theorem ck_wt_blk6 : ∀ r < 8, ckWt (r + 8 * 6) ≤ ckW (r + 8 * 6) := by
  decide +kernel

theorem ck_wt_blk7 : ∀ r < 8, ckWt (r + 8 * 7) ≤ ckW (r + 8 * 7) := by
  decide +kernel

theorem ck_wt_blk8 : ∀ r < 8, ckWt (r + 8 * 8) ≤ ckW (r + 8 * 8) := by
  decide +kernel

theorem ck_wt_blk9 : ∀ r < 8, ckWt (r + 8 * 9) ≤ ckW (r + 8 * 9) := by
  decide +kernel

theorem ck_wt_blk10 : ∀ r < 8, ckWt (r + 8 * 10) ≤ ckW (r + 8 * 10) := by
  decide +kernel

theorem ck_wt_blk11 : ∀ r < 8, ckWt (r + 8 * 11) ≤ ckW (r + 8 * 11) := by
  decide +kernel

theorem ck_wt_blk12 : ∀ r < 8, ckWt (r + 8 * 12) ≤ ckW (r + 8 * 12) := by
  decide +kernel

theorem ck_wt_blk13 : ∀ r < 8, ckWt (r + 8 * 13) ≤ ckW (r + 8 * 13) := by
  decide +kernel

theorem ck_wt_blk14 : ∀ r < 8, ckWt (r + 8 * 14) ≤ ckW (r + 8 * 14) := by
  decide +kernel

theorem ck_wt_blk15 : ∀ r < 8, ckWt (r + 8 * 15) ≤ ckW (r + 8 * 15) := by
  decide +kernel

theorem ck_wt_le : ∀ a < 121, ckWt a ≤ ckW a := by
  intro a ha
  have h : a % 8 + 8 * (a / 8) = a := Nat.mod_add_div a 8
  have hq : a / 8 < 16 := by omega
  have hr : a % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have key : ∀ q < 16, ∀ r < 8, ckWt (r + 8 * q) ≤ ckW (r + 8 * q) := by
    intro q hq' r hr'
    interval_cases q
    · exact ck_wt_blk0 r hr'
    · exact ck_wt_blk1 r hr'
    · exact ck_wt_blk2 r hr'
    · exact ck_wt_blk3 r hr'
    · exact ck_wt_blk4 r hr'
    · exact ck_wt_blk5 r hr'
    · exact ck_wt_blk6 r hr'
    · exact ck_wt_blk7 r hr'
    · exact ck_wt_blk8 r hr'
    · exact ck_wt_blk9 r hr'
    · exact ck_wt_blk10 r hr'
    · exact ck_wt_blk11 r hr'
    · exact ck_wt_blk12 r hr'
    · exact ck_wt_blk13 r hr'
    · exact ck_wt_blk14 r hr'
    · exact ck_wt_blk15 r hr'
  have := key (a / 8) hq (a % 8) hr
  rw [h] at this
  exact this

theorem ck_wt_mono : ∀ a < 120, ckWt a ≤ ckWt (a + 1) := by
  decide +kernel

theorem ck_wt_nonneg : 0 ≤ ckWt 0 ∧ ckWt 120 ≤ 1 := by
  decide +kernel

theorem ck_om_nonneg : ∀ a < 122, 0 ≤ ckOm a := by
  decide +kernel

end GwPaper.Cr
