-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetExist
import GwExponent.Algebra.SrMain

/-!
# The split-rank theorem of part Sr has a satisfying instance (package `DetSr`)

Part Sr's headline (`sr_lower_asymp`, `srRank_lower_asymp`; frozen, the design report) assumes only `σ > 0` and
`(c, K)`-spread. With the scan statistic (`(1, 4)`-spread for `a > 1/2`, `DetExist`) it gives, for every `a > 1/2` and
`ε > 0` and all large `m`:
* `scan_srRank_asymp`: `n^{2-ε} < 4 · sr(scanChirp)`, `n = m³`, `sr = srRank 8 (jHi h m)`;
* `scan_srDim_asymp`: `n^{2-ε} < 4 · sr_δ(scanChirp)` for every admissible rule `δ`;
* `sr_premise_nonvacuous`: the premise of `srRank_lower_asymp` (with `c = 1`, `K = 4`) holds for some `f`.
So the split-rank lower bound is a statement about a nonempty class, and the scan statistic has split rank at least
`n^{2-ε}/4`.

Proof plan.
* `obtain ⟨N1, h1⟩ := scan_chirp_asymp ha` and `obtain ⟨N2, h2⟩ := srRank_lower_asymp (by linarith : 0 < a)
  (one_pos) hε` (resp. `sr_lower_asymp`); `N0 = max N1 N2` (`le_of_max_le_left`, `le_of_max_le_right`); apply `h2 m _ f 4`
  with `(h1 m _).2.1`, `(h1 m _).2.2`.
* `sr_premise_nonvacuous`: `⟨scanChirp m (hPow a m), (h1 m hm).2⟩`.
-/

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The scan statistic at `h = (log n)^a` is `(1, 4)`-spread with positive null variance for large `m`
(`scan_chirp_asymp`). It is used as the witness for the three statements below. -/
theorem scan_srRank_asymp {a ε : ℝ} (ha : 1 / 2 < a) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ((m : ℝ) ^ 3) ^ (2 - ε) < 4 * srRank 8 (jHi (hPow a m) m) (scanChirp m (hPow a m)) := by
  obtain ⟨N1, h1⟩ := scan_chirp_asymp ha
  obtain ⟨N2, h2⟩ := srRank_lower_asymp (a := a) (c := 1) (ε := ε) (by linarith : 0 < a) one_pos hε
  refine ⟨max N1 N2, fun m hm => ?_⟩
  have hm1 : N1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : N2 ≤ m := le_trans (le_max_right _ _) hm
  exact h2 m hm2 (scanChirp m (hPow a m)) 4 (h1 m hm1).2.1 (h1 m hm1).2.2

/-- The split dimension of the Walsh transform of the scan statistic, for every admissible split rule `δ`, is
at least `n^{2-ε}/4` for large `m` (`sr_lower_asymp` applied to the `(1, 4)`-spread scan statistic). -/
theorem scan_srDim_asymp {a ε : ℝ} (ha : 1 / 2 < a) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ∀ δ : Finset (CIdx m) → SrDatum (CIdx m), IsSrRule 8 (jHi (hPow a m) m) δ →
        ((m : ℝ) ^ 3) ^ (2 - ε) < 4 * srDim δ 8 (jHi (hPow a m) m) (walshT (scanChirp m (hPow a m))) := by
  obtain ⟨N1, h1⟩ := scan_chirp_asymp ha
  obtain ⟨N2, h2⟩ := sr_lower_asymp (a := a) (c := 1) (ε := ε) (by linarith : 0 < a) one_pos hε
  refine ⟨max N1 N2, fun m hm δ hδ => ?_⟩
  have hm1 : N1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : N2 ≤ m := le_trans (le_max_right _ _) hm
  exact h2 m hm2 (scanChirp m (hPow a m)) 4 (h1 m hm1).2.1 (h1 m hm1).2.2 δ hδ

/-- The premise of `srRank_lower_asymp` (with `c = 1`, `K = 4`) is satisfied by the scan statistic for large `m`,
so the split-rank lower bound is a statement about a nonempty class. -/
theorem sr_premise_nonvacuous {a : ℝ} (ha : 1 / 2 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ∃ f : (CIdx m → Bool) → ℝ, 0 < nullVar f ∧ IsSpread (chirpMean m (hPow a m)) f 1 4 := by
  obtain ⟨N0, h0⟩ := scan_chirp_asymp ha
  exact ⟨N0, fun m hm => ⟨scanChirp m (hPow a m), (h0 m hm).2.1, (h0 m hm).2.2⟩⟩

end GwExponent.Algebra
