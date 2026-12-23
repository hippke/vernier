-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# Arithmetic: from the single-cut bound to a size bound; window pigeonhole (package `CutSize`)

(1) `size_of_bound`: `E ≤ c √R N σ` with `σ > 0` gives `(E/σ)² ≤ c² N² R`. With `R = 2^{c_H j}(s+1)` and
    `c = e^j C_0 2^{j/2} √λ_j / n` this is DEGREE Thm 3.3:
    `s + 1 ≥ n² (E|F_j|/σ)² / (C_1^{2j} λ_j N²)`.
(2) `window_pigeonhole`: if `Δ ≤ err + ∑_{j0 ≤ j ≤ j1} g_j`, `c σ ≤ Δ` and `err ≤ c σ/2`, some window degree has
    `g_j ≥ c σ / (2 (j1 - j0 + 1))` (LOWER Thm 3.2 proof, "the window has at most η J_crit + 1 degrees").
    Note: by the correction of part A (LOWER Lemma 1.5) the window must start at `j0 = J_crit - 1`.

Proof plan.
1. `size_of_bound`: `N ≥ 0`, `R ≥ 0` given; `E/σ ≤ c √R N` (`div_le_iff₀`), both sides `≥ 0`, square
   (`pow_le_pow_left`), `Real.sq_sqrt`, `ring_nf`.
2. `window_pigeonhole`: by contradiction (`by_contra`, `push_neg`): all `g_j < c σ / (2 L)` with
   `L = j1 - j0 + 1 = (Icc j0 j1).card` (`Nat.card_Icc`); `Finset.sum_lt_sum_of_nonempty` gives
   `∑ g < L · c σ/(2L) = c σ / 2` (needs `j0 ≤ j1` for nonemptiness and `L > 0`), so `Δ < c σ`.
-/

open Finset

namespace GwExponent.Algebra

/-- Dividing by `σ > 0` and squaring: `E ≤ c √R (N σ)` gives `(E/σ)² ≤ c² N² R`. -/
theorem size_of_bound {E σ c N R : ℝ} (hE : 0 ≤ E) (hσ : 0 < σ) (hc : 0 ≤ c) (hN : 0 ≤ N) (hR : 0 ≤ R)
    (h : E ≤ c * Real.sqrt R * (N * σ)) : (E / σ) ^ 2 ≤ c ^ 2 * N ^ 2 * R := by
  have h1 : E / σ ≤ c * Real.sqrt R * N := by
    rw [div_le_iff₀ hσ]
    have e : c * Real.sqrt R * N * σ = c * Real.sqrt R * (N * σ) := by ring
    linarith [e, h]
  have h0 : 0 ≤ E / σ := div_nonneg hE hσ.le
  have h2 : (E / σ) ^ 2 ≤ (c * Real.sqrt R * N) ^ 2 := pow_le_pow_left₀ h0 h1 2
  calc (E / σ) ^ 2 ≤ (c * Real.sqrt R * N) ^ 2 := h2
    _ = c ^ 2 * N ^ 2 * (Real.sqrt R) ^ 2 := by ring
    _ = c ^ 2 * N ^ 2 * R := by rw [Real.sq_sqrt hR]

/-- Window pigeonhole: if the total gap `G` is at least `cσ` and the error is at most `cσ/2`, then
some degree `j` in the window `[j0, j1]` carries at least `cσ / (2 L)` of the gap, `L = j1 - j0 + 1`. -/
theorem window_pigeonhole {j0 j1 : ℕ} (hj : j0 ≤ j1) (g : ℕ → ℝ) {G err c σ : ℝ}
    (hG : G ≤ err + ∑ j ∈ Icc j0 j1, g j) (hgap : c * σ ≤ G) (herr : err ≤ c * σ / 2) :
    ∃ j ∈ Icc j0 j1, c * σ / (2 * ((j1 : ℝ) - j0 + 1)) ≤ g j := by
  by_contra hcon
  push_neg at hcon
  have hL : (0 : ℝ) < (j1 : ℝ) - j0 + 1 := by
    have : (j0 : ℝ) ≤ j1 := by exact_mod_cast hj
    linarith
  have hsum : ∑ j ∈ Icc j0 j1, g j < ∑ j ∈ Icc j0 j1, c * σ / (2 * ((j1 : ℝ) - j0 + 1)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hj) (fun j hj' => hcon j hj')
  have hcard : ((Icc j0 j1).card : ℝ) = (j1 : ℝ) - j0 + 1 := by
    rw [Nat.card_Icc, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hconst : ∑ j ∈ Icc j0 j1, c * σ / (2 * ((j1 : ℝ) - j0 + 1)) = c * σ / 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
  linarith [hG, hgap, herr, hsum, hconst]

end GwExponent.Algebra
