-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineChirp
import GwExponent.Algebra.SpineParams

/-!
# General circuits with reuse: headline theorem (package `SpineMain`, MLS Cor 4.4)

For `a > 1/2`, `B ≥ 0`, `c > 0`, `ε > 0` there are `δ > 0` and `N0` such that for all `m ≥ N0`
(`n = m³`, `L = log n`, `h = L^a`, chirp labels): every circuit with multilinear output (H1), `σ > 0`, that is
`(c, K)`-spread (`K > 0`), with Fourier tails (L) below `J_crit - 1` and (U) above `j_hi ≤ δ L` of at most `cσ/8`
each, and with chain norms (N) `∑_c ‖T^(j)_c‖ ≤ n^B ‖P_j‖` on the window, satisfies `K · s > n^{2 - ε}`.
Equivalently (MLS's form): for `j_hi = o(L)`, `s ≥ n^{2 - o(1)}/K`.

Proof plan. `δ, N0` from `spine_params`; `spine_size_bound_chirp` with `j_lo = J_crit - 1`, `N = n^B > 0`
(`Real.rpow_pos_of_pos`), `h = hPow a m > 0`; chain the two inequalities: `m⁶ < K s · n^ε`; then
`n^{2-ε} = m⁶ / n^ε` (`Real.rpow_sub`, `Real.rpow_natCast`, `(m³)² = m⁶`), `div_lt_iff₀`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem spine_lower_asymp {a B c ε : ℝ} (ha : 1 / 2 < a) (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (C : Circuit (CIdx m)) (K : ℝ) (jhi : ℕ),
      Jcrit m (hPow a m) - 1 ≤ jhi → (jhi : ℝ) ≤ δ * Real.log ((m : ℝ) ^ 3) → 0 < K →
      IsML (toPoly C) → 0 < nullVar (cubeFn C) →
      IsSpread (chirpMean m (hPow a m)) (cubeFn C) c K →
      eθ (fun θ => ∑ j ∈ Ico 1 (Jcrit m (hPow a m) - 1),
          |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 →
      eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)),
          |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 →
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, polTensor C j ≠ 0 →
        ∑ ch ∈ chains j (dSp j), tNorm (chainTerm C ch) ≤ ((m : ℝ) ^ 3) ^ B * tNorm (polTensor C j)) →
      ((m : ℝ) ^ 3) ^ (2 - ε) < K * C.size := by
  obtain ⟨δ, hδ, N0, hN0⟩ := spine_params (a := a) (B := B) (c := c) (ε := ε) ha hB hc hε
  refine ⟨δ, hδ, N0, fun m hm C K jhi hjhi hjδ hK hML hσ hsp hL hU hNorm => ?_⟩
  obtain ⟨hm1, hpos, h24, hsum⟩ := hN0 m hm jhi hjhi hjδ
  have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hNpos : (0 : ℝ) < ((m : ℝ) ^ 3) ^ B := Real.rpow_pos_of_pos hn B
  have key := spine_size_bound_chirp m hm1 hpos hc hK hNpos C hML hσ hsp h24 hjhi hL hU hNorm
  have hKs : (0 : ℝ) ≤ K * C.size := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsum hKs
  have h2 : (m : ℝ) ^ 6 < K * C.size * ((m : ℝ) ^ 3) ^ ε := by
    calc (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * K * C.size *
          ∑ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, ((j : ℝ) + 1) ^ dSp j * dSp j /
            tauJ c ((jhi : ℝ) - ((Jcrit m (hPow a m) - 1 : ℕ) : ℝ) + 1) (((m : ℝ) ^ 3) ^ B)
              (hPow a m) j (dSp j) := key
      _ = K * C.size * (4 * 729 * (Cbox8 : ℝ) *
          ∑ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, ((j : ℝ) + 1) ^ dSp j * dSp j /
            tauJ c ((jhi : ℝ) - ((Jcrit m (hPow a m) - 1 : ℕ) : ℝ) + 1) (((m : ℝ) ^ 3) ^ B)
              (hPow a m) j (dSp j)) := by ring
      _ ≤ K * C.size * ((m : ℝ) ^ 3) ^ ε := h1
  have hεpos : (0 : ℝ) < ((m : ℝ) ^ 3) ^ ε := Real.rpow_pos_of_pos hn ε
  rw [Real.rpow_sub hn, div_lt_iff₀ hεpos, Real.rpow_two]
  calc ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 := by ring
    _ < K * C.size * ((m : ℝ) ^ 3) ^ ε := h2

end GwExponent.Algebra
