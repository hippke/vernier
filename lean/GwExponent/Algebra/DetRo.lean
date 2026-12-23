-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetExist
import GwExponent.Algebra.DetLift
import GwExponent.Algebra.DetROABPWF
import GwExponent.Algebra.DetROABPEval
import GwExponent.Algebra.Unconditional

/-!
# Satisfying instances of the ROABP and ordered-lift theorems (package `DetRo`)

For `a > 1/2` and all large `m` (`h = (log n)^a`, `f = scanChirp m h`, `(1, 4)`-spread by `DetExist`):
* `roabp_premise_nonvacuous`: there is a well-formed ROABP (the universal one) whose cube function has `σ > 0` and is
  `(1, 4)`-spread: the premise of `roabp_chirp_asymp_uncond` is satisfiable.
* `scan_roabp_lower`: every well-formed ROABP computing the scan statistic has
  `m⁶ ≤ 16 · 729 · Cbox8 · 4 · h¹⁶ · (|V| + 1)`.
* `scan_lift_lower`: there is `b` such that for all large `m` and every injective order `pos`, the sorted lift of the
  scan statistic has `m⁶ ≤ 4 · 729 · Cbox8 · 4 · L^{2b+16a} · hankelRank` (`ordered_lift_chirp_asymp_uncond` with
  `B = 2`, `κ = 0`, `k₀ = 1`, `D = card (CIdx m) = 2 m³`).

Source: brief of part Det, item 2 (b).

Proof plan.
* `roabp_premise_nonvacuous`: `N0` from `scan_chirp_asymp ha`; take `m ≥ max N0 1` (so `CIdx m` is nonempty:
  `i0 = (⟨0, pow_pos _ _⟩, 0)`), `V = UnivV (CIdx m)`, `P = univROABP (scanChirp m (hPow a m)) i0`;
  `univROABP_WF`, `univROABP_cubeFun` rewrites `P.cubeFun`.
* `scan_roabp_lower`: `N0 = max` of `scan_chirp_asymp ha` and `roabp_chirp_asymp_uncond (a > 0) one_pos`; rewrite
  `P.cubeFun` by the hypothesis, apply with `K = 4` (`hPow` unfolds to `Real.log ((m:ℝ)^3) ^ a`: `rfl`).
* `scan_lift_lower`: `obtain ⟨b, N1, h1⟩ := ordered_lift_chirp_asymp_uncond (a > 0) (B := 2) (κ := 0) (by norm_num)
  le_rfl one_pos`; `N0 = max N1 (max N2 2)`; apply with `g = sortedLift pos f`, `D = Fintype.card (CIdx m)`, `k0 = 1`,
  `K = 4`: `sortedLift_supported`, `sortedLift_isLift pos hpos`, `(D:ℝ) = 2 m³ ≤ (m³)^(2:ℝ)` (`Fintype.card_prod`,
  `Real.rpow_two`/`Real.rpow_natCast`, `m ≥ 2`), `1 ≤ (m³)^(0:ℝ) = 1` (`Real.rpow_zero`), the norm bound from
  `sortedLift_lenNormSq_le` and `1 ≤ ((m³)^(2:ℝ) · 1^j)²` (`one_pow`, `Real.one_le_rpow`), `σ ≥ 0`. The conclusion
  `(m³)^(2 - 16·0) = m⁶` (`Real.rpow_natCast`, `norm_num`).
-/

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem roabp_premise_nonvacuous {a : ℝ} (ha : 1 / 2 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : ROABP (CIdx m) V),
        P.WF ∧ P.cubeFun = scanChirp m (hPow a m) ∧ 0 < nullVar P.cubeFun ∧
          IsSpread (chirpMean m (hPow a m)) P.cubeFun 1 4 := by
  obtain ⟨N0, hN0⟩ := scan_chirp_asymp ha
  refine ⟨max N0 1, fun m hm => ?_⟩
  have hm1 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N0 1) hm)
  have hN : N0 ≤ m := le_trans (le_max_left N0 1) hm
  obtain ⟨_, hnull, hsp⟩ := hN0 m hN
  -- a base point of `CIdx m` (nonempty since `m ≥ 1`)
  let i0 : CIdx m := (⟨0, pow_pos hm1 3⟩, 0)
  refine ⟨UnivV (CIdx m), inferInstance, inferInstance, univROABP (scanChirp m (hPow a m)) i0,
    univROABP_WF _ i0, univROABP_cubeFun _ i0, ?_, ?_⟩
  · rw [univROABP_cubeFun]
    exact hnull
  · rw [univROABP_cubeFun]
    exact hsp

theorem scan_roabp_lower {a : ℝ} (ha : 1 / 2 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (P : ROABP (CIdx m) V), P.WF →
        P.cubeFun = scanChirp m (hPow a m) →
        (m : ℝ) ^ 6 ≤ 16 * 729 * (Cbox8 : ℝ) * 4 * (hPow a m) ^ 16 * ((Fintype.card V : ℝ) + 1) := by
  have ha0 : (0 : ℝ) < a := lt_trans (by norm_num) ha
  obtain ⟨N1, h1⟩ := roabp_chirp_asymp_uncond (c := 1) ha0 one_pos
  obtain ⟨N2, h2⟩ := scan_chirp_asymp ha
  refine ⟨max N1 N2, fun m hm V _ _ P hP hcube => ?_⟩
  have hm1 : N1 ≤ m := le_trans (le_max_left N1 N2) hm
  have hm2 : N2 ≤ m := le_trans (le_max_right N1 N2) hm
  obtain ⟨_, hnull, hsp⟩ := h2 m hm2
  have hnull' : 0 < nullVar P.cubeFun := by rw [hcube]; exact hnull
  have hsp' : IsSpread (chirpMean m (Real.log ((m : ℝ) ^ 3) ^ a)) P.cubeFun 1 4 := by
    rw [hcube]; exact hsp
  exact h1 m hm1 P hP 4 hnull' hsp'

theorem scan_lift_lower {a : ℝ} (ha : 1 / 2 < a) :
    ∃ b N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ pos : CIdx m → ℕ, Function.Injective pos →
      (m : ℝ) ^ 6 ≤ 4 * 729 * (Cbox8 : ℝ) * 4 * Real.log ((m : ℝ) ^ 3) ^ (2 * b + 16 * a) *
        hankelRank (sortedLift pos (scanChirp m (hPow a m))) := by
  have ha0 : (0 : ℝ) < a := lt_trans (by norm_num) ha
  obtain ⟨b, N1, h1⟩ := ordered_lift_chirp_asymp_uncond (B := 2) (κ := 0) (c := 1) ha0
    (by norm_num) le_rfl one_pos
  obtain ⟨N2, h2⟩ := scan_chirp_asymp ha
  refine ⟨b, max N1 (max N2 2), fun m hm pos hpos => ?_⟩
  have hm1 : N1 ≤ m := le_trans (le_max_left N1 (max N2 2)) hm
  have hm2 : N2 ≤ m := le_trans (le_trans (le_max_left N2 2) (le_max_right N1 (max N2 2))) hm
  have hm3 : 2 ≤ m := le_trans (le_trans (le_max_right N2 2) (le_max_right N1 (max N2 2))) hm
  obtain ⟨_, hnull, hsp⟩ := h2 m hm2
  set f := scanChirp m (hPow a m) with hf
  set D := Fintype.card (CIdx m) with hD
  -- the cardinality bound `D ≤ (m³)²`
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hx : (8 : ℝ) ≤ (m : ℝ) ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (m : ℝ) ^ 3 := by gcongr
  have hDR : (D : ℝ) ≤ ((m : ℝ) ^ 3) ^ (2 : ℝ) := by
    rw [Real.rpow_two, hD, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    nlinarith
  have hbase : (1 : ℝ) ≤ ((m : ℝ) ^ 3) ^ (2 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hnorm : ∀ j, lenNormSq (sortedLift pos f) j ≤
      (((m : ℝ) ^ 3) ^ (2 : ℝ) * (1 : ℝ) ^ j) ^ 2 * nullVar f := by
    intro j
    have hK : (1 : ℝ) ≤ (((m : ℝ) ^ 3) ^ (2 : ℝ) * (1 : ℝ) ^ j) ^ 2 := by
      rw [one_pow, mul_one]
      exact one_le_pow₀ hbase
    calc lenNormSq (sortedLift pos f) j ≤ nullVar f := sortedLift_lenNormSq_le pos hpos f j
      _ ≤ (((m : ℝ) ^ 3) ^ (2 : ℝ) * (1 : ℝ) ^ j) ^ 2 * nullVar f :=
        le_mul_of_one_le_left (nullVar_nonneg f) hK
  have hk0 : (1 : ℝ) ≤ ((m : ℝ) ^ 3) ^ (0 : ℝ) := by rw [Real.rpow_zero]
  have key := h1 m hm1 f (sortedLift pos f) D 1 4 (sortedLift_supported pos f) hDR
    (sortedLift_isLift pos hpos f) one_pos hk0 hnull hsp hnorm
  have hexp : ((m : ℝ) ^ 3) ^ ((2 : ℝ) - 16 * 0) = (m : ℝ) ^ 6 := by
    rw [mul_zero, sub_zero, Real.rpow_two]
    ring
  rw [hexp] at key
  exact key

end GwExponent.Algebra
