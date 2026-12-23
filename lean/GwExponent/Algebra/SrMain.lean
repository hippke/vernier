-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrChirp
import GwExponent.Algebra.SrTailHigh
import GwExponent.Algebra.SrTailLow
import GwExponent.Algebra.SrBasic
import GwExponent.Algebra.SrSpreadK
import GwExponent.Algebra.TreeParams

/-!
# Headline of part `Sr`: every spread detector of the chirp has split rank `n^{2-o(1)}/K` (package `SrMain`)

Source: BLOCKSYS.md sect. 0 item 2, sect. 2 Cor 2 (`sr(p) ≥ n²/(K L^{150a+O(1)})` for every fixed `a > 1/2`) and
sect. 8 Thm 9 (special case `T_j = {1}`, asymptotic form).

Statements (`n = m³`, `L = log n`, labels `chirpMean m (hPow a m)`, `h = L^a`, window `jhi = jHi h m =
⌊e² h²⌋ + ⌊L⌋`, `b = 8`). For every `a > 0` (in particular every `a > 1/2`), `c > 0`, `ε > 0` there is `N0` such that
for all `m ≥ N0`, every cube function `f : (CIdx m → Bool) → ℝ` and every `K`:
* `sr_lower_asymp`: if `nullVar f > 0` and `f` is `(c, K)`-spread, then `n^{2-ε} < K · sr_δ(f)` for EVERY admissible
  split rule `δ`;
* `srRank_lower_asymp`: under the same two hypotheses, `n^{2-ε} < K · sr(f)` (`sr = srRank 8 jhi`).
NO other hypothesis: no circuit, no multilinearity assumption (automatic for cube functions), no norm or
conditioning hypothesis, no degree bound, no tail hypothesis (both tails are discharged: `sr_low_tail`,
`sr_high_tail`), and `K > 0` follows from spread (`sr_spread_K_ge_one`).

Proof plan.
* `sr_lower_asymp`: `N0 := max` of the `N0`s of `tree_params (A := 2a + 2)` (TreeParams), `sr_window`,
  `sr_low_tail`, `sr_high_tail` (all at the given `a`, `c`, `ε`). For `m ≥ N0`: `1 ≤ m`, `1 ≤ hPow a m`, `8 ≤ jhi`,
  `jhi ≤ L^(2a+2)` (window), (L8) and (U) from the tails, `1 ≤ K` from `sr_spread_K_ge_one`. Then follow the body of
  `tree_lower_asymp` (TreeMain) verbatim with `H = hPow a m ^ 31`, `sr_size_bound_chirp8 … hδ` in place of
  `tree_size_bound_chirp8`, `Ns = 1` (`one_pow`), `C.size` replaced by `srDim δ 8 jhi (walshT f)`:
  `m⁶ ε_T^{10} < K sr (4·729·256 Cbox8 h^{124} jhi² (7 jhi + 32)) ≤ K sr ε_T^{10} n^ε`, cancel `ε_T^{10} > 0`, and
  `n^{2-ε} = m⁶ / n^ε` (`Real.rpow_sub`, `Real.rpow_natCast`).
* `srRank_lower_asymp`: `obtain ⟨δ, hδ, hEq⟩ := srRank_spec (b := 8) (by norm_num) f`, rewrite `← hEq`, apply
  `sr_lower_asymp` (same `N0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem sr_lower_asymp {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (f : (CIdx m → Bool) → ℝ) (K : ℝ),
      0 < nullVar f → IsSpread (chirpMean m (hPow a m)) f c K →
      ∀ δ : Finset (CIdx m) → SrDatum (CIdx m), IsSrRule 8 (jHi (hPow a m) m) δ →
        ((m : ℝ) ^ 3) ^ (2 - ε) < K * srDim δ 8 (jHi (hPow a m) m) (walshT f) := by
  obtain ⟨N1, hN1⟩ := tree_params (a := a) (A := 2 * a + 2) (c := c) (ε := ε) ha (by linarith) hc hε
  obtain ⟨N2, hN2⟩ := sr_window ha
  obtain ⟨N3, hN3⟩ := sr_low_tail ha hc
  obtain ⟨N4, hN4⟩ := sr_high_tail a hc
  refine ⟨max (max N1 N2) (max N3 N4), fun m hm f K hσ hsp δ hδ => ?_⟩
  have hN1m : N1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hN2m : N2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hN3m : N3 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hN4m : N4 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  obtain ⟨hm1, hhpow, hpar⟩ := hN1 m hN1m
  obtain ⟨-, hj8, hjL⟩ := hN2 m hN2m
  have hL8 := hN3 m hN3m f
  have hU := hN4 m hN4m f
  have hK1 : 1 ≤ K := sr_spread_K_ge_one (chirpMean m (hPow a m)) f hc hσ hsp
  have hK0 : 0 < K := by linarith
  have hh0 : 0 < hPow a m := by linarith
  have hpar' := hpar (jHi (hPow a m) m) hj8 hjL
  -- `H = h ^ 31` covers every factorial moment `h ^ k`, `k < 32`
  have hH1 : 1 ≤ hPow a m ^ 31 := one_le_pow₀ hhpow
  have hHk : ∀ k : ℕ, k < 32 → hPow a m ^ k ≤ hPow a m ^ 31 * Real.sqrt (k.factorial : ℝ) := by
    intro k hk
    have h1 : hPow a m ^ k ≤ hPow a m ^ 31 := pow_le_pow_right₀ hhpow (by omega)
    have h2 : (1 : ℝ) ≤ Real.sqrt (k.factorial : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.factorial_pos k)
    calc hPow a m ^ k ≤ hPow a m ^ 31 := h1
      _ = hPow a m ^ 31 * 1 := (mul_one _).symm
      _ ≤ hPow a m ^ 31 * Real.sqrt (k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
  have hT := sr_size_bound_chirp8 m hm1 hh0 hc hK0 f hσ hsp hj8 hH1 hHk hL8 hU hδ
  have hH4 : (hPow a m ^ 31) ^ 4 = hPow a m ^ 124 := by rw [← pow_mul]
  have hTeps : 0 < treeEps c (jHi (hPow a m) m) := treeEps_pos hc hj8
  have hT10 : 0 < treeEps c (jHi (hPow a m) m) ^ 10 := pow_pos hTeps 10
  have hn : (0 : ℝ) < ((m : ℝ) ^ 3) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    exact pow_pos (by linarith) 3
  have hX : 0 ≤ K * (srDim δ 8 (jHi (hPow a m) m) (walshT f) : ℝ) :=
    mul_nonneg hK0.le (Nat.cast_nonneg _)
  have key : (m : ℝ) ^ 6 * treeEps c (jHi (hPow a m) m) ^ 10 <
      (K * (srDim δ 8 (jHi (hPow a m) m) (walshT f) : ℝ)) *
        (treeEps c (jHi (hPow a m) m) ^ 10 * ((m : ℝ) ^ 3) ^ ε) := by
    calc (m : ℝ) ^ 6 * treeEps c (jHi (hPow a m) m) ^ 10
        < 4 * 729 * 256 * (Cbox8 : ℝ) * K * (srDim δ 8 (jHi (hPow a m) m) (walshT f) : ℝ) *
            (hPow a m ^ 31) ^ 4 * ((jHi (hPow a m) m : ℕ) : ℝ) ^ 2 *
            (7 * ((jHi (hPow a m) m : ℕ) : ℝ) + 32) := hT
      _ = (K * (srDim δ 8 (jHi (hPow a m) m) (walshT f) : ℝ)) *
            (4 * 729 * 256 * (Cbox8 : ℝ) * hPow a m ^ 124 * ((jHi (hPow a m) m : ℕ) : ℝ) ^ 2 *
              (7 * ((jHi (hPow a m) m : ℕ) : ℝ) + 32)) := by
          rw [hH4]; ring
      _ ≤ (K * (srDim δ 8 (jHi (hPow a m) m) (walshT f) : ℝ)) *
            (treeEps c (jHi (hPow a m) m) ^ 10 * ((m : ℝ) ^ 3) ^ ε) :=
          mul_le_mul_of_nonneg_left hpar' hX
  -- cancel `treeEps ^ 10 > 0`: `m⁶ < K · sr · n^ε`
  have h2 : (m : ℝ) ^ 6 < K * (srDim δ 8 (jHi (hPow a m) m) (walshT f) : ℝ) * ((m : ℝ) ^ 3) ^ ε := by
    refine lt_of_mul_lt_mul_right ?_ hT10.le
    calc (m : ℝ) ^ 6 * treeEps c (jHi (hPow a m) m) ^ 10
        < (K * (srDim δ 8 (jHi (hPow a m) m) (walshT f) : ℝ)) *
            (treeEps c (jHi (hPow a m) m) ^ 10 * ((m : ℝ) ^ 3) ^ ε) := key
      _ = (K * (srDim δ 8 (jHi (hPow a m) m) (walshT f) : ℝ) * ((m : ℝ) ^ 3) ^ ε) *
            treeEps c (jHi (hPow a m) m) ^ 10 := by ring
  -- `n^{2-ε} = m⁶ / n^ε`
  have hεpos : (0 : ℝ) < ((m : ℝ) ^ 3) ^ ε := Real.rpow_pos_of_pos hn ε
  rw [Real.rpow_sub hn, div_lt_iff₀ hεpos, Real.rpow_two]
  calc ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 := by ring
    _ < K * (srDim δ 8 (jHi (hPow a m) m) (walshT f) : ℝ) * ((m : ℝ) ^ 3) ^ ε := h2

theorem srRank_lower_asymp {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (f : (CIdx m → Bool) → ℝ) (K : ℝ),
      0 < nullVar f → IsSpread (chirpMean m (hPow a m)) f c K →
        ((m : ℝ) ^ 3) ^ (2 - ε) < K * srRank 8 (jHi (hPow a m) m) f := by
  obtain ⟨N0, hN0⟩ := sr_lower_asymp ha hc hε
  refine ⟨N0, fun m hm f K hσ hsp => ?_⟩
  obtain ⟨δ, hδ, hEq⟩ := srRank_spec (b := 8) (jhi := jHi (hPow a m) m) (by norm_num) f
  rw [← hEq]
  exact hN0 m hm f K hσ hsp δ hδ

end GwExponent.Algebra
