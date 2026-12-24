-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfGrid
import GwPaper.CfWBlockSound
import GwPaper.CfKerW0
import GwPaper.CfKerW1
import GwPaper.CfKerW2
import GwPaper.CfKerW3
import GwPaper.CfNumExpS0

/-!
# CfWeights: the lower Poisson weights `cfWhat j ≤ popWeight 143 j`

## Plan
* `cfWhat_nonneg`: `unfold cfWhat; positivity`.
* `cfWhat_le`: start `he0 : cfEbl.getD 0 0 / 2^512 ≤ exp(-cfA 0/cfB)` from `cf_exp_s0` (`cfEbl.getD 0 0 = …` and
  `cfA 0 / cfB = 1182600/20449` by `norm_num [cfEbl, cfA, cfB, cfN]` / `decide`; `cfsW = 2^512` by `norm_num [cfsW]`).
  Chain `cfWCheck_sound cfKerW0 he0`, then blocks 1, 2, 3 (each gives the next start bound; `0 + 300 = 300` etc.).
  `cfWn j = T0_j + T1_j + T2_j + T3_j` (`rfl`), so `cfWhat j ≤ cfLow j 0 300 + cfLow j 300 300 + cfLow j 600 300 +
  cfLow j 900 300 = cfLow j 0 1200` (`cfLow_add` three times), then `cf_popWeight_ge`. `cfJ = 100` by `rfl`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfWhat_nonneg (j : ℕ) : 0 ≤ cfWhat j := by
  unfold cfWhat
  positivity

set_option exponentiation.threshold 600 in
/-- Start bound of block 0: `cfEbl 0 / 2^512 ≤ exp(-s(0))`, from `cf_exp_s0`. -/
private lemma cfw_start0 :
    ((cfEbl.getD 0 0 : ℕ) : ℝ) / (cfsW : ℝ) ≤ Real.exp (-((cfA 0 : ℝ) / cfB)) := by
  have hv : cfEbl.getD 0 0 = 1026546791280389524241831505592391887240312400751078882874223221667491225818498503285634917740782444232230756468802582983573766144 := rfl
  have hs : (cfA 0 : ℝ) / cfB = 1182600 / 20449 := by
    norm_num [cfA, cfB, cfN]
  have hW : (cfsW : ℝ) = 2 ^ 512 := by
    rw [show cfsW = 2 ^ 512 from rfl, Nat.cast_pow, Nat.cast_ofNat]
  rw [hv, hs, hW]
  exact_mod_cast cf_exp_s0

theorem cfWhat_le (j : ℕ) (hj : j < 100) : cfWhat j ≤ popWeight 143 j := by
  have hjJ : j < cfJ := hj
  -- block 0 (cells 0..299); its end bound is the start bound of block 1
  obtain ⟨s1, b0⟩ := cfWCheck_sound cfKerW0 cfw_start0
  rw [Nat.zero_add] at s1
  -- block 1 (cells 300..599)
  obtain ⟨s2, b1⟩ := cfWCheck_sound cfKerW1 s1
  rw [show (300 + 300 : ℕ) = 600 from rfl] at s2
  -- block 2 (cells 600..899)
  obtain ⟨s3, b2⟩ := cfWCheck_sound cfKerW2 s2
  rw [show (600 + 300 : ℕ) = 900 from rfl] at s3
  -- block 3 (cells 900..1199)
  obtain ⟨_, b3⟩ := cfWCheck_sound cfKerW3 s3
  -- cell-block splitting of the lower Riemann sums: cfLow j 0 1200 = sum of the four blocks
  have l1 := cfLow_add j 0 300 900
  have l2 := cfLow_add j 300 300 600
  have l3 := cfLow_add j 600 300 300
  simp only [Nat.reduceAdd, zero_add] at l1 l2 l3
  have hb0 := b0 j hjJ
  have hb1 := b1 j hjJ
  have hb2 := b2 j hjJ
  have hb3 := b3 j hjJ
  have hP := cf_popWeight_ge j
  unfold cfWhat cfWn
  push_cast
  rw [add_div, add_div, add_div]
  linarith

end GwPaper.Cr
