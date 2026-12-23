-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshReadOnce

/-!
# Part `Fresh`: headline theorems (FRESH.md)

Source: `FRESH.md`.

1. `fresh_epoch_gap` (generic, FRESH.md proof): any epoch machine that never reads a bit twice (no cross-epoch
   re-reads; epochs are arbitrary adaptive decision trees of depth `≤ q`), with product means `|μ_θ| ≤ β ≤ 1/2`,
   `q β² ≤ 1/4`, label-averaged second-moment operator norm `≤ Λ`, has
   `(gap)² ≤ 4 Λ p log |St| + 608 q β⁴ |ι|`.
2. `fresh_chirp_epoch` (FRESH.md claim, second paragraph): for the Boolean chirp, `c = freshC Δ`:
   `c n / h⁶ ≤ p log₂ |St|` whenever `1 ≤ q`, `q h⁴ ≤ c n`, `1 ≤ h`, `h⁴ ≤ c n` and the gap is `≥ Δ`.
3. `fresh_chirp_read_once` (FRESH.md claim, first paragraph): every adaptive machine that reads each bit at most
   once (on every input, any horizon) and has gap `≥ Δ` has `c² n/(5 h¹⁰) ≤ log₂ |St| + 1`.
4. `fresh_chirp_read_once_exists`: the same in the style of `Streaming.streaming_bound` (`∃ c > 0`).

No hypothesis on the chirp remains (`Streaming.chirp_lambda`, `Streaming.trunc_tv`). The theorems are closed by
`exact` from the packages; nothing to prove in this file except the existential repackaging (positivity of
`freshC Δ`: all three entries of the `min` are positive for `Δ > 0`; `lt_min`, `positivity`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem fresh_epoch_gap {ι St : Type*} [Fintype ι] [DecidableEq ι] [Fintype St] [DecidableEq St]
    (M : EpochMachine ι St) {p q : ℕ} (hF : M.Fresh p) (hD : M.EpochDepth q) (hq1 : 1 ≤ q)
    {Θ : Type*} [Fintype Θ] [Nonempty Θ] (μ : Θ → ι → ℝ) {β : ℝ} (hμ : ∀ θ j, |μ θ j| ≤ β)
    (hβ : β ≤ 1 / 2) (hqβ : (q : ℝ) * β ^ 2 ≤ 1 / 4) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2) :
    (mixExpect μ (M.acc p) - expect nullLaw (M.acc p)) ^ 2 ≤
      4 * Λ * p * Real.log (Fintype.card St) + 608 * q * β ^ 4 * Fintype.card ι := by
  exact M.epoch_gap hF hD hq1 μ hμ hβ hqβ hΛ0 hΛ

theorem fresh_chirp_epoch {Δ : ℝ} (hΔ : 0 < Δ) (m : ℕ) (h : ℝ) (hh : 1 ≤ h)
    (hn : h ^ 4 ≤ freshC Δ * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (M : EpochMachine (CIdx m) St) (p q : ℕ) (hq1 : 1 ≤ q)
    (hq : (q : ℝ) * h ^ 4 ≤ freshC Δ * (m : ℝ) ^ 3) (hF : M.Fresh p) (hD : M.EpochDepth q)
    (hgap : Δ ≤ mixExpect (chirpMean m h) (M.acc p) - expect nullLaw (M.acc p)) :
    freshC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤ p * Real.logb 2 (Fintype.card St) := by
  exact chirp_epoch_bound hΔ m h hh hn M p q hq1 hq hF hD hgap

theorem fresh_chirp_read_once {Δ : ℝ} (hΔ : 0 < Δ) (m : ℕ) (h : ℝ) (hh : 1 ≤ h)
    (hn : h ^ 4 ≤ freshC Δ * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (M : AMachine (CIdx m) St) (T : ℕ) (hR : M.ReadOnce T)
    (hgap : Δ ≤ mixExpect (chirpMean m h) (M.acc T) - expect nullLaw (M.acc T)) :
    freshC Δ ^ 2 / 5 * (m : ℝ) ^ 3 / h ^ 10 ≤ Real.logb 2 (Fintype.card St) + 1 := by
  exact chirp_read_once_bound hΔ m h hh hn M T hR hgap

/-- The constant `freshC Δ` is positive for `Δ > 0`: each of the three entries of the `min` is positive. -/
private lemma freshC_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < freshC Δ := by
  unfold freshC
  have hc : 0 < min (Δ ^ 2 / 128) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
  exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))

/-- The constant `freshC Δ` is at most `1/4`. -/
private lemma freshC_le_quarter (Δ : ℝ) : freshC Δ ≤ 1 / 4 := min_le_left _ _

theorem fresh_chirp_read_once_exists {Δ : ℝ} (hΔ : 0 < Δ) : ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (h : ℝ), 1 ≤ h → h ^ 4 ≤ c * (m : ℝ) ^ 3 →
      ∀ {St : Type} [Fintype St] [DecidableEq St] (M : AMachine (CIdx m) St) (T : ℕ),
        M.ReadOnce T → Δ ≤ mixExpect (chirpMean m h) (M.acc T) - expect nullLaw (M.acc T) →
          c * (m : ℝ) ^ 3 / h ^ 10 ≤ Real.logb 2 (Fintype.card St) + 1 := by
  have hpos : 0 < freshC Δ := freshC_pos hΔ
  have hle : freshC Δ ^ 2 / 5 ≤ freshC Δ := by
    nlinarith [freshC_le_quarter Δ]
  refine ⟨freshC Δ ^ 2 / 5, by positivity, ?_⟩
  intro m h hh hn St _ _ M T hR hgap
  have hm : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  have hn' : h ^ 4 ≤ freshC Δ * (m : ℝ) ^ 3 :=
    le_trans hn (mul_le_mul_of_nonneg_right hle hm)
  exact fresh_chirp_read_once hΔ m h hh hn' M T hR hgap

end GwExponent.Algebra
