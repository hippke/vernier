-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussCube
import GwExponent.Algebra.GaussSpacing

/-!
# The separation count (package `GaussSepCount`, GE L1)

Source: GE.md Thm 2.1 Step 4 and sect. 7 L1. If all times of an index set `K` satisfy `|t_k| ≥ w > 0` and the times
are `1/B`-separated, then for `i ∈ K` at most `1 + 2aB/w²` indices `j ∈ K` have `|t_i³ - t_j³| < a`.

Proof plan. For `j` in the filter, `cube_sep` gives `w² |t_i - t_j| ≤ |t_i³ - t_j³| < a`, so
`t_j ∈ (t_i - a/w², t_i + a/w²)` (`div` by `w² > 0`, `abs_sub_lt_iff`). Apply `spaced_index_card_le` with
`δ = 1/B`, `lo = t_i - a/w²`, `hi = t_i + a/w²`: `(2a/w²)/(1/B) + 1 = 1 + 2aB/w²` (`field_simp; ring`).
`sep_count` (GE's exact form) is `sep_count_finset` with `K = univ`.
-/

open Finset

namespace GwExponent.Algebra

theorem sep_count_finset {N : ℕ} (t : Fin N → ℝ) (K : Finset (Fin N)) {B w a : ℝ} (hB : 0 < B)
    (hw : 0 < w) (ha : 0 < a) (hK : ∀ k ∈ K, w ≤ |t k|)
    (hsep : ∀ i j, i ≠ j → 1 / B ≤ |t i - t j|) (i : Fin N) (hi : i ∈ K) :
    ((K.filter (fun j => |t i ^ 3 - t j ^ 3| < a)).card : ℝ) ≤ 1 + 2 * a * B / w ^ 2 := by
  have hw2 : 0 < w ^ 2 := pow_pos hw 2
  have hdiv : 0 < a / w ^ 2 := div_pos ha hw2
  -- every counted index lies in the window `(t i - a/w², t i + a/w²)`
  have hloc : ∀ j ∈ K.filter (fun j => |t i ^ 3 - t j ^ 3| < a),
      t i - a / w ^ 2 < t j ∧ t j < t i + a / w ^ 2 := by
    intro j hj
    rw [mem_filter] at hj
    obtain ⟨hjK, hjlt⟩ := hj
    have hcube := cube_sep hw.le (hK i hi) (hK j hjK)
    have hsmall : |t i - t j| < a / w ^ 2 := by
      rw [lt_div_iff₀ hw2]
      have h := lt_of_le_of_lt hcube hjlt
      linarith [mul_comm (w ^ 2) |t i - t j|]
    rw [abs_sub_lt_iff] at hsmall
    constructor <;> linarith [hsmall.1, hsmall.2]
  have hlohi : t i - a / w ^ 2 ≤ t i + a / w ^ 2 := by linarith
  have key := spaced_index_card_le t (K.filter (fun j => |t i ^ 3 - t j ^ 3| < a))
    (lo := t i - a / w ^ 2) (hi := t i + a / w ^ 2) (δ := 1 / B) (one_div_pos.mpr hB) hlohi
    hloc hsep
  have h2 : (t i + a / w ^ 2 - (t i - a / w ^ 2)) / (1 / B) = 2 * a * B / w ^ 2 := by
    field_simp
    ring
  rw [h2] at key
  linarith

/-- GE sect. 7, L1, verbatim. -/
theorem sep_count (N : ℕ) (t : Fin N → ℝ) (B w a : ℝ) (hB : 0 < B) (hw : 0 < w) (ha : 0 < a)
    (hwt : ∀ i, w ≤ |t i|) (hsep : ∀ i j, i ≠ j → 1 / B ≤ |t i - t j|) (i : Fin N) :
    ((univ.filter (fun j => |t i ^ 3 - t j ^ 3| < a)).card : ℝ) ≤ 1 + 2 * a * B / w ^ 2 := by
  exact sep_count_finset t univ hB hw ha (fun k _ => hwt k) hsep i (mem_univ i)

end GwExponent.Algebra
