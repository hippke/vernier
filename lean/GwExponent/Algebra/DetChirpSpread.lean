-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetChirpGap
import GwExponent.Algebra.DetChirpArith
import GwExponent.Algebra.DetScanSpread

/-!
# The chirp scan statistic is a (1, 4)-spread detector (package `DetChirpSpread`), finite form

For `m ≥ 1`, `0 ≤ h`, `8 log(4 m⁶) ≤ h² ≤ m³` (satisfiable for every `m ≥ 5`, e.g. `h² = m³`; see
`det_numerics/out_test_det.txt`): `gap ≥ 1/2`, `nullVar (scanChirp m h) > 0` and
`IsSpread (chirpMean m h) (scanChirp m h) 1 4`.

Source: brief of part Det, item 1. In terms of `n = m³`: `8 log(4m⁶) = 16 log n + 8 log 4`, i.e. the condition is
`h² ≥ 16 log n + 11.1`.

Proof plan.
* `scan_chirp_gap m hm (tScan_nonneg m) (tScan_planted …).1 hhigh` gives
  `gap ≥ 1 - e^{-(h-t)²/2} - m⁶ e^{-t²/2}`; `(tScan_planted …).2` bounds the second term by `1/4`, `tScan_null` makes
  the third exactly `1/4`; `linarith` gives `gap ≥ 1/2` (unfold `scanChirp`).
* `|chirpMean| ≤ 1`: `chirp_abs_le_one m hm hhigh` (SQChirp); then `scan_spread_of_gap`.
-/

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem scan_chirp_spread (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh0 : 0 ≤ h)
    (hlow : 8 * Real.log (4 * (m : ℝ) ^ 6) ≤ h ^ 2) (hhigh : h ^ 2 ≤ (m : ℝ) ^ 3) :
    1 / 2 ≤ gap (chirpMean m h) (scanChirp m h) ∧ 0 < nullVar (scanChirp m h) ∧
      IsSpread (chirpMean m h) (scanChirp m h) 1 4 := by
  have hsc : scanChirp m h = scanFun (chirpMean m h) (tScan m) := rfl
  rw [hsc]
  obtain ⟨hth, hexp⟩ := tScan_planted m hm hh0 hlow
  have hgap := scan_chirp_gap m hm (tScan_nonneg m) hth hhigh
  have hnull := tScan_null m hm
  have hg : 1 / 2 ≤ gap (chirpMean m h) (scanFun (chirpMean m h) (tScan m)) := by
    linarith
  obtain ⟨hpos, hspread⟩ := scan_spread_of_gap (chirpMean m h)
    (fun θ i => chirp_abs_le_one m hm hhigh θ i) hg
  exact ⟨hg, hpos, hspread⟩

end GwExponent.Algebra
