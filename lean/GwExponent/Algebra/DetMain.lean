-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetSr
import GwExponent.Algebra.DetRo
import GwExponent.Algebra.DetCCSpread

/-!
# Part Det: headline theorems (non-vacuity of the lower bounds)

For every `a > 1/2` and all large `m` (`n = m³`, `h = (log n)^a`):
* `det_nonvacuous`: (i) the scan statistic is a `(1, 4)`-spread detector with positive null variance, so the common
  premise "`0 < nullVar f ∧ IsSpread (chirpMean m h) f c K`" is satisfiable for every `c ≤ 1`, `K ≥ 4` (headlines of
  parts Sr, and the cube-function premise of all other parts); (ii) the premise of `roabp_chirp_asymp_uncond`
  (a well-formed ROABP with spread cube function) is satisfiable.
* `det_scan_lower`: the scan statistic itself obeys the lower bounds: split rank `> n^{2-ε}/4` (part Sr) and every
  well-formed ROABP computing it has `≥ m⁶/(16·729·Cbox8·4·h¹⁶) - 1` vertices.
The finite form with explicit constants is `scan_chirp_spread` (DetChirpSpread): `8 log(4m⁶) ≤ h² ≤ m³`, `h ≥ 0`.
For part Str's colour-coded products only the closed form of the criterion is proved (`cc_isSpread_iff`); see the
report for the open inequality.

Proof plan.
* `det_nonvacuous`: `spread_detector_exists ha` and `roabp_premise_nonvacuous ha` (forget the equation
  `P.cubeFun = scanChirp …`); `N0 = max`.
* `det_scan_lower`: `scan_srRank_asymp ha hε` and `scan_roabp_lower ha`; `N0 = max`.
-/

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem det_nonvacuous {a : ℝ} (ha : 1 / 2 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      (∀ c K : ℝ, c ≤ 1 → 4 ≤ K →
        ∃ f : (CIdx m → Bool) → ℝ, 0 < nullVar f ∧ IsSpread (chirpMean m (hPow a m)) f c K) ∧
      (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : ROABP (CIdx m) V),
        P.WF ∧ 0 < nullVar P.cubeFun ∧ IsSpread (chirpMean m (hPow a m)) P.cubeFun 1 4) := by
  obtain ⟨N1, h1⟩ := spread_detector_exists ha
  obtain ⟨N2, h2⟩ := roabp_premise_nonvacuous ha
  refine ⟨max N1 N2, fun m hm => ?_⟩
  have hm1 : N1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : N2 ≤ m := le_trans (le_max_right _ _) hm
  refine ⟨fun c K hc hK => h1 m hm1 c K hc hK, ?_⟩
  obtain ⟨V, hV, hDec, P, hWF, _, hnull, hsp⟩ := h2 m hm2
  exact ⟨V, hV, hDec, P, hWF, hnull, hsp⟩

theorem det_scan_lower {a ε : ℝ} (ha : 1 / 2 < a) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ((m : ℝ) ^ 3) ^ (2 - ε) < 4 * srRank 8 (jHi (hPow a m) m) (scanChirp m (hPow a m)) ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (P : ROABP (CIdx m) V), P.WF →
        P.cubeFun = scanChirp m (hPow a m) →
        (m : ℝ) ^ 6 ≤ 16 * 729 * (Cbox8 : ℝ) * 4 * (hPow a m) ^ 16 * ((Fintype.card V : ℝ) + 1) := by
  obtain ⟨N1, h1⟩ := scan_srRank_asymp ha hε
  obtain ⟨N2, h2⟩ := scan_roabp_lower ha
  refine ⟨max N1 N2, fun m hm => ?_⟩
  have hm1 : N1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : N2 ≤ m := le_trans (le_max_right _ _) hm
  refine ⟨h1 m hm1, ?_⟩
  intro V _ _ P hP hEq
  exact h2 m hm2 P hP hEq

end GwExponent.Algebra
