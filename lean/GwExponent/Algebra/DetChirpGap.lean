-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetGap
import GwExponent.Algebra.ChirpOneSlot
import GwExponent.Algebra.SQChirp

/-!
# Mean shift of the chirp scan statistic (package `DetChirpGap`)

* (`card_label`, `|Θ| = m⁶`, is already proved in `ValChirpBasics`, imported via SQChirp.)
* `chirp_norm`: `‖μ_θ‖ = √(∑ μ_θ²) = h` for `h ≥ 0` (`chirp_normSq`).
* `scan_chirp_gap`: for `m ≥ 1`, `0 ≤ t ≤ h`, `h² ≤ m³`:
  `gap ≥ 1 - e^{-(h - t)²/2} - m⁶ e^{-t²/2}`.
Checked by exact enumeration at `m = 2` (16 signs, 64 labels) for several `(h, t)`: `det_numerics/out_test_det.txt`.

Proof plan.
* `chirp_norm`: `rw [chirp_normSq m hm h θ]`, `Real.sqrt_sq hh0`.
* `scan_chirp_gap`: `Nonempty (Label m)` from `⟨(⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩)⟩` (`pow_pos`, `m ≥ 1`); apply
  `scan_gap_ge (chirpMean m h) hμ ht0 hth (fun θ => (chirp_norm …).ge)` with
  `hμ θ i := chirp_abs_le_one m hm hhm θ i` (SQChirp); rewrite `card_label`, `Nat.cast_pow`.
-/

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem chirp_norm (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh0 : 0 ≤ h) (θ : Label m) :
    Real.sqrt (∑ i, chirpMean m h θ i ^ 2) = h := by
  rw [chirp_normSq m hm h θ, Real.sqrt_sq hh0]

theorem scan_chirp_gap (m : ℕ) (hm : 1 ≤ m) {h t : ℝ} (ht0 : 0 ≤ t) (hth : t ≤ h)
    (hhm : h ^ 2 ≤ (m : ℝ) ^ 3) :
    1 - Real.exp (-(h - t) ^ 2 / 2) - (m : ℝ) ^ 6 * Real.exp (-t ^ 2 / 2) ≤
      gap (chirpMean m h) (scanFun (chirpMean m h) t) := by
  have hm0 : 0 < m := by omega
  have hh0 : 0 ≤ h := le_trans ht0 hth
  have : Nonempty (Label m) :=
    ⟨(⟨0, hm0⟩, ⟨0, pow_pos hm0 2⟩, ⟨0, pow_pos hm0 3⟩)⟩
  have key := scan_gap_ge (chirpMean m h) (fun θ i => chirp_abs_le_one m hm hhm θ i) ht0 hth
    (fun θ => (chirp_norm m hm hh0 θ).ge)
  rw [card_label, Nat.cast_pow] at key
  exact key

end GwExponent.Algebra
