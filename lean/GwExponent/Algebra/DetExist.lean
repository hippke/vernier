-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetChirpSpread
import GwExponent.Algebra.DetAsymp

/-!
# Spread detectors for the chirp exist (package `DetExist`)

* `scan_chirp_asymp`: for `a > 1/2` and all large `m`, the scan statistic at `h = (log n)^a` has gap `≥ 1/2`, positive
  null variance and is `(1, 4)`-spread.
* `spread_detector_exists`: for `a > 1/2` and all large `m`, for every `c ≤ 1` and `K ≥ 4` the premise
  "`0 < nullVar f` and `IsSpread (chirpMean m (hPow a m)) f c K`" of the lower-bound theorems is satisfiable.

Source: brief of part Det, item 1; LOWER.md (existence of spread detectors at `a > 1/2`).

Proof plan.
* `scan_chirp_asymp`: `obtain ⟨N0, hN0⟩ := hPow_window ha`; for `m ≥ N0` apply `scan_chirp_spread m h1 h0 hlow hhigh`.
* `spread_detector_exists`: same `N0`; `f = scanChirp m (hPow a m)`; `isSpread_mono` (DetSpreadAux) from `(1, 4)` to
  `(c, K)`.
-/

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem scan_chirp_asymp {a : ℝ} (ha : 1 / 2 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      1 / 2 ≤ gap (chirpMean m (hPow a m)) (scanChirp m (hPow a m)) ∧
        0 < nullVar (scanChirp m (hPow a m)) ∧
        IsSpread (chirpMean m (hPow a m)) (scanChirp m (hPow a m)) 1 4 := by
  obtain ⟨N0, hN0⟩ := hPow_window ha
  refine ⟨N0, fun m hm => ?_⟩
  obtain ⟨hm1, hh0, hlow, hhigh⟩ := hN0 m hm
  exact scan_chirp_spread m hm1 hh0 hlow hhigh

theorem spread_detector_exists {a : ℝ} (ha : 1 / 2 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ c K : ℝ, c ≤ 1 → 4 ≤ K →
      ∃ f : (CIdx m → Bool) → ℝ, 0 < nullVar f ∧ IsSpread (chirpMean m (hPow a m)) f c K := by
  obtain ⟨N0, hN0⟩ := hPow_window ha
  refine ⟨N0, fun m hm c K hc hK => ?_⟩
  obtain ⟨hm1, hh0, hlow, hhigh⟩ := hN0 m hm
  obtain ⟨_, hnull, hsp⟩ := scan_chirp_spread m hm1 hh0 hlow hhigh
  exact ⟨scanChirp m (hPow a m), hnull, isSpread_mono hsp hc hK⟩

end GwExponent.Algebra
