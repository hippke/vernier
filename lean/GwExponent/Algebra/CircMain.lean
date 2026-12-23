-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircWindow
import GwExponent.Algebra.CircParams

/-!
# Circuits with reuse: headline theorems (package `CircMain`)

Headline results of part `Circ` (all for the Boolean chirp, no hypothesis on the chirp; `σ² = nullVar f`,
`f = cubeFn C`, `s = C.size` gates, `n = m³`, `λ_j = lamJ m h j`, `C_0 = 729 Cbox8`):
* `circ_decomp` (CircDecomp): **hamilton Lemma 3.3** — the colourful coefficient tensor of the output is a sum of
  at most `2^j` canonical terms, at most one per balanced cut, each of flattening rank `≤ s` (explicit `c = 0`).
* `circ_degree_bound`, `circ_size_bound`, `circ_size_bound_explicit`, `circ_efficiency` (CircBound):
  **DEGREE Thm 3.3 / Cor 3.4 (a) / Thm 5.1 (i)** at every degree `j ≥ 24` under H1 and H2_j, e.g.
  `(E|F_j|/σ)² m¹² j! ≤ C_0² (2e²)^j h^{2j} N² s`, i.e. `s ≥ n² (E|F_j|/σ)² / (C_0² (2e²)^j λ_j N²)`;
  `circ_degree_bound_nu`: the same with the atomic cut norm `ν_{s+1}` in place of H2.
* `circ_window`, `circ_window_crit` (CircWindow): **LOWER Thm 3.2, finite form**, window `[J_crit - 1, j1]`.
* This file: `circ_lower_asymp`, **LOWER Thm 3.2, asymptotic form**: for fixed `a > 1/2`, `η ∈ (0, 1]`, `c > 0`,
  `ε > 0` and all large `m`, every circuit satisfying H1, `σ > 0`, `Δ ≥ c σ`, H3 on `[J_crit - 1, ⌊(1+η) J_crit⌋]`
  and H2 with constant `N` at the window degrees has `N² s ≥ n^{2 - 2η - ε}`.

Proof plan for `circ_lower_asymp`: `N0` from `circ_params` (CircParams), also `N0 ≥ 1`. For `m ≥ N0` with
`J = Jcrit m h`, `j1 = jTop η J`, `D = j1 - J + 2 > 0`: `circ_window_crit` (CircWindow) gives
`(c/(2D))² m⁶ ≤ K N² s` with `K` the constant of `circ_params`' fourth conjunct divided by `(2D/c)²`. Multiply by
`(2D/c)²` (`div_pow`, `field_simp`): `m⁶ ≤ n^{2η+ε} N² s`. Then `n^{2-2η-ε} = m⁶ / n^{2η+ε}`
(`Real.rpow_sub`, `Real.rpow_natCast`, `(m³)² = m⁶`; `n > 0`), `div_le_iff₀`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- **LOWER Thm 3.2** (asymptotic form, window starting at `J_crit - 1`, `σ > 0`). -/
theorem circ_lower_asymp {a η c ε : ℝ} (ha : 1 / 2 < a) (hη : 0 < η) (hη1 : η ≤ 1) (hc : 0 < c)
    (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (C : Circuit (CIdx m)) (N : ℝ),
      IsML (toPoly C) → 0 < nullVar (cubeFn C) →
      c * Real.sqrt (nullVar (cubeFn C)) ≤ gap (chirpMean m (hPow a m)) (cubeFn C) →
      gap (chirpMean m (hPow a m)) (cubeFn C) / 2 ≤
        ∑ j ∈ Icc (Jcrit m (hPow a m) - 1) (jTop η (Jcrit m (hPow a m))),
          eθ (fun θ => |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) →
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) (jTop η (Jcrit m (hPow a m))), ∀ χ : CIdx m → Fin j,
        ∑ A ∈ balList j, tNorm (canonTerm C χ A) ≤ N * Real.sqrt (nullVar (cubeFn C))) →
      ((m : ℝ) ^ 3) ^ (2 - 2 * η - ε) ≤ N ^ 2 * C.size := by
  obtain ⟨N1, hN1⟩ := circ_params ha hη hη1 hc hε
  refine ⟨max N1 1, fun m hm C N hC hσ hgap hH3 hH2 => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmN : N1 ≤ m := le_trans (le_max_left _ _) hm
  obtain ⟨hJ, hJh, hjt, hK⟩ := hN1 m hmN
  have hwin := circ_window_crit (j1 := jTop η (Jcrit m (hPow a m))) m hm1 (hPow a m) C hC hσ hc hgap hJ hJh
    hjt hH3 hH2
  set J := Jcrit m (hPow a m) with hJdef
  set j1 := jTop η J with hj1def
  -- real degree window length `D = j1 - J + 2 ≥ 1`
  have hJ1 : (J : ℝ) ≤ (j1 : ℝ) + 1 := by
    have : J ≤ j1 + 1 := by omega
    exact_mod_cast this
  have hD : 0 < (j1 : ℝ) - J + 2 := by linarith
  have hq : 0 < (2 * ((j1 : ℝ) - J + 2) / c) ^ 2 := by
    have : 0 < 2 * ((j1 : ℝ) - J + 2) / c := div_pos (by linarith) hc
    positivity
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  -- multiply the window bound by `(2D/c)²`
  have key : (m : ℝ) ^ 6 ≤ ((m : ℝ) ^ 3) ^ (2 * η + ε) * (N ^ 2 * C.size) := by
    have e : (c / (2 * ((j1 : ℝ) - J + 2))) ^ 2 * (m : ℝ) ^ 6 * (2 * ((j1 : ℝ) - J + 2) / c) ^ 2 =
        (m : ℝ) ^ 6 := by
      have hc' : c ≠ 0 := hc.ne'
      have hD' : (j1 : ℝ) - J + 2 ≠ 0 := hD.ne'
      field_simp
    calc (m : ℝ) ^ 6
        = (c / (2 * ((j1 : ℝ) - J + 2))) ^ 2 * (m : ℝ) ^ 6 * (2 * ((j1 : ℝ) - J + 2) / c) ^ 2 := e.symm
      _ ≤ ((729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ j1 * (hPow a m ^ 2 / (J : ℝ)) ^ (j1 + 1 - J) *
            N ^ 2 * C.size) * (2 * ((j1 : ℝ) - J + 2) / c) ^ 2 :=
          mul_le_mul_of_nonneg_right hwin hq.le
      _ = ((729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ j1 * (hPow a m ^ 2 / (J : ℝ)) ^ (j1 + 1 - J) *
            (2 * ((j1 : ℝ) - J + 2) / c) ^ 2) * (N ^ 2 * C.size) := by ring
      _ ≤ ((m : ℝ) ^ 3) ^ (2 * η + ε) * (N ^ 2 * C.size) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
  -- `n^(2-2η-ε) · n^(2η+ε) = n² = m⁶`
  have hsplit : ((m : ℝ) ^ 3) ^ (2 - 2 * η - ε) * ((m : ℝ) ^ 3) ^ (2 * η + ε) = (m : ℝ) ^ 6 := by
    rw [← Real.rpow_add hm0, show (2 - 2 * η - ε) + (2 * η + ε) = (2 : ℝ) by ring, Real.rpow_two,
      ← pow_mul]
  have hP : 0 < ((m : ℝ) ^ 3) ^ (2 * η + ε) := Real.rpow_pos_of_pos hm0 _
  have hle : ((m : ℝ) ^ 3) ^ (2 - 2 * η - ε) * ((m : ℝ) ^ 3) ^ (2 * η + ε) ≤
      (N ^ 2 * C.size) * ((m : ℝ) ^ 3) ^ (2 * η + ε) := by
    rw [hsplit]
    exact key.trans_eq (mul_comm _ _)
  exact le_of_mul_le_mul_right hle hP

end GwExponent.Algebra
