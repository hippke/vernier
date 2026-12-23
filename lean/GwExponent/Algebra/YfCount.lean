-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfDefs
import GwExponent.Algebra.YtCount

/-!
# Part Yf, package `YfCount`: consequences of the regime `yeRegime L T B t`

Source: EXTENSION.md sect. D (`n ≤ 2TB + 1` injective lattice points in `[-T, T]`), Yt's `yt_card_le` (proof pending
in part Yt).

Statements.
* `yf_regime_B`: `1 ≤ B`, `0 < B` and `4 L (1 + T)² ≤ B` (from `8 L (1+T)² ≤ B`, `L ≥ 1`, `T ≥ 2`).
* `yf_card`: `n ≤ 2 T B + 1`.

Plan.
* `yf_regime_B`: `obtain ⟨hL, hT, hB, -⟩ := h`; `(1 + T)² ≥ 9` (`nlinarith`), so `B ≥ 72`; `nlinarith`/`linarith`
  with `0 ≤ L * (1+T)²` (`positivity`).
* `yf_card`: `obtain ⟨hL, hT, hB, ht, t₀, m, hm, htm⟩ := h`;
  `have := yt_card_le (B := B) (T := 2 * T) (t₀ := t₀) hB0 (by linarith) m hm (fun j => by
     simpa [ytTimes, ← htm j, mul_div_cancel_left₀] using ht j)` (`|ytTimes t₀ B m j| = |t j| ≤ T = 2T/2`);
  then `linarith` after `B * (2 * T) = 2 * T * B` (`ring`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- In the regime, `(1 + T)² ≥ 9`, hence `B ≥ 8 L (1 + T)² ≥ 72`; the `4 L (1 + T)²` bound follows from `8 L (1 + T)² ≤ B`
and `L (1 + T)² ≥ 0`. -/
theorem yf_regime_B {n : ℕ} {L T B : ℝ} {t : Fin n → ℝ} (h : yeRegime L T B t) :
    1 ≤ B ∧ 0 < B ∧ 4 * L * (1 + T) ^ 2 ≤ B := by
  obtain ⟨hL, hT, hB, -⟩ := h
  have hT1 : (9 : ℝ) ≤ (1 + T) ^ 2 := by nlinarith
  have hLT : (0 : ℝ) ≤ L * (1 + T) ^ 2 := by positivity
  have hLT9 : (1 : ℝ) * 9 ≤ L * (1 + T) ^ 2 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Injective lattice points in `[-T, T]` with spacing `1 / B` are at most `2 T B + 1` in number; this is
`yt_card_le` applied with the window `2 T` (the points lie in `[-(2T)/2, (2T)/2]`). -/
theorem yf_card {n : ℕ} {L T B : ℝ} {t : Fin n → ℝ} (h : yeRegime L T B t) :
    (n : ℝ) ≤ 2 * T * B + 1 := by
  obtain ⟨hL, hT, hB, ht, t₀, m, hm, htm⟩ := h
  have hB0 : 0 < B := by
    have h9 : (9 : ℝ) ≤ (1 + T) ^ 2 := by nlinarith
    have hLT : (1 : ℝ) * 9 ≤ L * (1 + T) ^ 2 := mul_le_mul hL h9 (by norm_num) (by linarith)
    linarith
  have hcard := yt_card_le (B := B) (T := 2 * T) (t₀ := t₀) hB0 (by linarith) m hm (fun j => by
    have h1 := ht j
    have h2 : ytTimes t₀ B m j = t j := by
      simp only [ytTimes]
      rw [htm j]
    rw [h2]
    linarith)
  have e : B * (2 * T) = 2 * T * B := by ring
  linarith

end GwExponent.Algebra
