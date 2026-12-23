-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrChirp
import GwExponent.Algebra.SrTailHigh
import GwExponent.Algebra.SrTailLow
import GwExponent.Algebra.SrBasic
import GwExponent.Algebra.SrSpreadK
import GwExponent.Algebra.TreeParams

/-!
# Thm R, asymptotic form: junk of small window response is discarded for free (package `FrRespAsymp`)

Source: MSR.md sect. 5, Thm R and sect. 7 ("any of the above plus arbitrary junk of small label response"),
asymptotic form of BLOCKSYS Cor 2.

Statements (`n = m³`, labels `chirpMean m (hPow a m)`, `h = L^a`, `jhi = jHi h m = ⌊e² h²⌋ + ⌊L⌋`, `b = 8`). For every
`a > 0`, `c > 0`, `ε > 0` there is `N0'` such that for all `m ≥ N0'`, every detector `f`, every comparison function
`q` (both cube functions on `CIdx m`), every `K` and every `N0 ≥ 1`:
if `nullVar f > 0`, `f` is `(c, K)`-spread, `‖q_j‖² ≤ N0² σ_f²` for `8 ≤ j ≤ jhi`, and
`E_θ |∑_{j=8}^{jhi} (f_j - q_j)(μ_θ)| ≤ c σ_f / 16`, then
* `fr_lower_asymp`: `n^{2-ε} < K · N0^{10} · sr_δ(q)` for EVERY admissible rule `δ`;
* `frRank_lower_asymp`: `n^{2-ε} < K · N0^{10} · sr(q)` (`sr = srRank 8 jhi`).
Explicit `K' = K N0^{10}`. Nothing is assumed on `f - q` outside the window, on `q`'s tails, or on circuits.

Proof plan.
* `fr_lower_asymp`: verbatim the proof of `sr_lower_asymp` (SrMain.lean) with
  `fr_size_bound_chirp8 m hm1 hh0 hc hK0 f q hσ hsp hj8 hH1 hHk hL8 hU hclose hN0 hnorm hδ` in place of
  `sr_size_bound_chirp8` (tails (L8), (U) for `f` from `sr_low_tail`, `sr_high_tail`; `1 ≤ K` from
  `sr_spread_K_ge_one`; `N0`s from `tree_params (A := 2a+2)`, `sr_window`, `sr_low_tail`, `sr_high_tail`).
  Replace `K` by `K' := K * N0^10` in `hX`, `key`, `h2` (`0 < K'`: `pow_pos`); the chirp bound reads
  `m⁶ ε_T^{10} < 4·729·256·Cbox8·K'·sr·H⁴·jhi²(7jhi+32)` after `ring_nf`/a `calc` step reordering factors.
* `frRank_lower_asymp`: `srRank_spec (b := 8) (by norm_num) q` gives a minimising `δ`; rewrite; apply
  `fr_lower_asymp`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem fr_lower_asymp {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0' : ℕ, ∀ m : ℕ, N0' ≤ m → ∀ (f q : (CIdx m → Bool) → ℝ) (K N0 : ℝ),
      0 < nullVar f → IsSpread (chirpMean m (hPow a m)) f c K → 1 ≤ N0 →
      (∀ j ∈ Icc 8 (jHi (hPow a m) m), degNormSq q j ≤ N0 ^ 2 * nullVar f) →
      eθ (fun θ => |∑ j ∈ Icc 8 (jHi (hPow a m) m),
          (degPart f j (chirpMean m (hPow a m) θ) - degPart q j (chirpMean m (hPow a m) θ))|) ≤
        c * Real.sqrt (nullVar f) / 16 →
      ∀ δ : Finset (CIdx m) → SrDatum (CIdx m), IsSrRule 8 (jHi (hPow a m) m) δ →
        ((m : ℝ) ^ 3) ^ (2 - ε) < K * N0 ^ 10 * srDim δ 8 (jHi (hPow a m) m) (walshT q) := by
  obtain ⟨N1, hN1⟩ := tree_params (a := a) (A := 2 * a + 2) (c := c) (ε := ε) ha (by linarith) hc hε
  obtain ⟨N2, hN2⟩ := sr_window ha
  obtain ⟨N3, hN3⟩ := sr_low_tail ha hc
  obtain ⟨N4, hN4⟩ := sr_high_tail a hc
  refine ⟨max (max N1 N2) (max N3 N4), fun m hm f q K N0 hσ hsp hN0 hnorm hclose δ hδ => ?_⟩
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
  have hN0pos : 0 < N0 := by linarith
  have hK'0 : 0 < K * N0 ^ 10 := mul_pos hK0 (pow_pos hN0pos 10)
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
  have hT := fr_size_bound_chirp8 m hm1 hh0 hc hK0 f q hσ hsp hj8 hH1 hHk hL8 hU hclose hN0 hnorm hδ
  have hH4 : (hPow a m ^ 31) ^ 4 = hPow a m ^ 124 := by rw [← pow_mul]
  have hTeps : 0 < treeEps c (jHi (hPow a m) m) := treeEps_pos hc hj8
  have hT10 : 0 < treeEps c (jHi (hPow a m) m) ^ 10 := pow_pos hTeps 10
  have hn : (0 : ℝ) < ((m : ℝ) ^ 3) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    exact pow_pos (by linarith) 3
  have hX : 0 ≤ (K * N0 ^ 10) * (srDim δ 8 (jHi (hPow a m) m) (walshT q) : ℝ) :=
    mul_nonneg hK'0.le (Nat.cast_nonneg _)
  -- `K' = K * N0 ^ 10` plays the role of `K` in `sr_lower_asymp`
  have key : (m : ℝ) ^ 6 * treeEps c (jHi (hPow a m) m) ^ 10 <
      ((K * N0 ^ 10) * (srDim δ 8 (jHi (hPow a m) m) (walshT q) : ℝ)) *
        (treeEps c (jHi (hPow a m) m) ^ 10 * ((m : ℝ) ^ 3) ^ ε) := by
    calc (m : ℝ) ^ 6 * treeEps c (jHi (hPow a m) m) ^ 10
        < 4 * 729 * 256 * (Cbox8 : ℝ) * K * N0 ^ 10 * (srDim δ 8 (jHi (hPow a m) m) (walshT q) : ℝ) *
            (hPow a m ^ 31) ^ 4 * ((jHi (hPow a m) m : ℕ) : ℝ) ^ 2 *
            (7 * ((jHi (hPow a m) m : ℕ) : ℝ) + 32) := hT
      _ = ((K * N0 ^ 10) * (srDim δ 8 (jHi (hPow a m) m) (walshT q) : ℝ)) *
            (4 * 729 * 256 * (Cbox8 : ℝ) * hPow a m ^ 124 * ((jHi (hPow a m) m : ℕ) : ℝ) ^ 2 *
              (7 * ((jHi (hPow a m) m : ℕ) : ℝ) + 32)) := by
          rw [hH4]; ring
      _ ≤ ((K * N0 ^ 10) * (srDim δ 8 (jHi (hPow a m) m) (walshT q) : ℝ)) *
            (treeEps c (jHi (hPow a m) m) ^ 10 * ((m : ℝ) ^ 3) ^ ε) :=
          mul_le_mul_of_nonneg_left hpar' hX
  -- cancel `treeEps ^ 10 > 0`: `m⁶ < K' · sr · n^ε`
  have h2 : (m : ℝ) ^ 6 < (K * N0 ^ 10) * (srDim δ 8 (jHi (hPow a m) m) (walshT q) : ℝ) * ((m : ℝ) ^ 3) ^ ε := by
    refine lt_of_mul_lt_mul_right ?_ hT10.le
    calc (m : ℝ) ^ 6 * treeEps c (jHi (hPow a m) m) ^ 10
        < ((K * N0 ^ 10) * (srDim δ 8 (jHi (hPow a m) m) (walshT q) : ℝ)) *
            (treeEps c (jHi (hPow a m) m) ^ 10 * ((m : ℝ) ^ 3) ^ ε) := key
      _ = ((K * N0 ^ 10) * (srDim δ 8 (jHi (hPow a m) m) (walshT q) : ℝ) * ((m : ℝ) ^ 3) ^ ε) *
            treeEps c (jHi (hPow a m) m) ^ 10 := by ring
  -- `n^{2-ε} = m⁶ / n^ε`
  have hεpos : (0 : ℝ) < ((m : ℝ) ^ 3) ^ ε := Real.rpow_pos_of_pos hn ε
  rw [Real.rpow_sub hn, div_lt_iff₀ hεpos, Real.rpow_two]
  calc ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 := by ring
    _ < (K * N0 ^ 10) * (srDim δ 8 (jHi (hPow a m) m) (walshT q) : ℝ) * ((m : ℝ) ^ 3) ^ ε := h2

theorem frRank_lower_asymp {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0' : ℕ, ∀ m : ℕ, N0' ≤ m → ∀ (f q : (CIdx m → Bool) → ℝ) (K N0 : ℝ),
      0 < nullVar f → IsSpread (chirpMean m (hPow a m)) f c K → 1 ≤ N0 →
      (∀ j ∈ Icc 8 (jHi (hPow a m) m), degNormSq q j ≤ N0 ^ 2 * nullVar f) →
      eθ (fun θ => |∑ j ∈ Icc 8 (jHi (hPow a m) m),
          (degPart f j (chirpMean m (hPow a m) θ) - degPart q j (chirpMean m (hPow a m) θ))|) ≤
        c * Real.sqrt (nullVar f) / 16 →
        ((m : ℝ) ^ 3) ^ (2 - ε) < K * N0 ^ 10 * srRank 8 (jHi (hPow a m) m) q := by
  obtain ⟨N0', hN0'⟩ := fr_lower_asymp ha hc hε
  refine ⟨N0', fun m hm f q K N0 hσ hsp hN0 hnorm hclose => ?_⟩
  obtain ⟨δ, hδ, hEq⟩ := srRank_spec (b := 8) (jhi := jHi (hPow a m) m) (by norm_num) q
  rw [← hEq]
  exact hN0' m hm f q K N0 hσ hsp hN0 hnorm hclose δ hδ

end GwExponent.Algebra
