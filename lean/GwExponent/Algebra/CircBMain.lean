-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBWindow
import GwExponent.Algebra.CircBParamsA
import GwExponent.Algebra.CircBParamsE
import GwExponent.Algebra.CircBParamsK

/-!
# Circuits without multilinear output: headline theorems (package `CircBMain`, CANCEL Thm B)

All for the Boolean chirp, no hypothesis on the chirp; `σ² = nullVar f`, `f = cubeFn C`, `s = C.size`, `n = m³`
(the circuit has `2n` input variables `CIdx m`), `λ_j = lamJ m h j`, `C_0 = 729 Cbox8`. No multilinearity (H1) and
no window hypothesis (H3): the circuit may have arbitrary real constants, unrestricted fan-out, internal
cancellation and a non-multilinear formal polynomial; only its formal degree `totalDegree (toPoly C)` is bounded.
* `polar_colEval` (CircBPolarId): polarisation, `tEval (colCoef (polar D C) Prod.snd) (y ∘ fst) = D! p_D(y)`.
* `polar_diag_sum`, `degPart_cubeFn_polar` (CircBCube): `F_j = ∑_{j ≤ D ≤ D_max} (1/D!) ∑_A [B_{D,A}(x,x)]_j`,
  with `B_{D,A}` the diagonal two-point forms of the copy circuit's own Lemma-3.3 terms.
* `diag_transfer_chirp` (CircBTransfer): Lemma X + orthonormalisation for one low-rank two-point form.
* `circB_degree_bound` (CircBBound): `E|F_j| ≤ (1 + C_0) 12^{D_max} (D_max + 1) √(s + 2n D_max) (√λ_j / n) h2Sum`.
* `circB_h3` (CircBH3): H3 is automatic. `circB_window`, `circB_window_crit` (CircBWindow): Thm B, finite form.
* This file: `circB_lower_asymp`, **CANCEL Thm B, asymptotic form**: for fixed `a > 1/2`, `0 < η < 1/2`,
  `c > 0`, `ε > 0` and all large `m`, every circuit of formal degree `≤ ⌊(1+η) J_crit⌋` with `σ > 0`, `Δ ≥ c σ`
  and H2' (`h2Sum C (J_crit - 1) ⌊(1+η) J_crit⌋ ≤ N σ`) has `N² (s + 2 n ⌊(1+η) J_crit⌋) ≥ n^{2 - 2η - ε}`.
  (CANCEL states `s ≥ n^{2-2η-o(1)}/N'²` and calls the `n D_max` term negligible; that needs `N'` bounded, so the
  term is kept here.)

Proof plan for `circB_lower_asymp`: `N0 = max` of the thresholds of `circB_params_order` (CircBParamsA),
`circB_params_err` (CircBParamsE), `circB_params_const` (CircBParamsK, with `η ≤ 1` from `η < 1/2`) and `1`.
For `m ≥ N0`: `circB_window_crit` (CircBWindow) with `D_max = jTop η J` gives `(c/(2Dw))² m⁶ ≤ K' N² X` with
`Dw = D_max - J + 2 > 0`, `X = s + 2 m³ D_max`. Multiply by `(2Dw/c)²` and use the constant bound:
`m⁶ ≤ n^{2η+ε} N² X`. Then `n^{2-2η-ε} · n^{2η+ε} = m⁶` (`Real.rpow_add`, `Real.rpow_two`, `← pow_mul`) and
`le_of_mul_le_mul_right`, exactly as in `circ_lower_asymp` (CircMain).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- **CANCEL Thm B** (asymptotic form; no multilinearity, no window hypothesis; H2' on the copy-level terms). -/
theorem circB_lower_asymp {a η c ε : ℝ} (ha : 1 / 2 < a) (hη : 0 < η) (hη2 : η < 1 / 2) (hc : 0 < c)
    (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (C : Circuit (CIdx m)) (N : ℝ),
      (toPoly C).totalDegree ≤ jTop η (Jcrit m (hPow a m)) →
      0 < nullVar (cubeFn C) →
      c * Real.sqrt (nullVar (cubeFn C)) ≤ gap (chirpMean m (hPow a m)) (cubeFn C) →
      h2Sum C (Jcrit m (hPow a m) - 1) (jTop η (Jcrit m (hPow a m))) ≤
        N * Real.sqrt (nullVar (cubeFn C)) →
      ((m : ℝ) ^ 3) ^ (2 - 2 * η - ε) ≤
        N ^ 2 * ((C.size : ℝ) + 2 * (m : ℝ) ^ 3 * jTop η (Jcrit m (hPow a m))) := by
  obtain ⟨N1, hN1⟩ := circB_params_order (η := η) ha hη hη2
  obtain ⟨N2, hN2⟩ := circB_params_err (a := a) (c := c) ha hc
  obtain ⟨N3, hN3⟩ := circB_params_const (η := η) (c := c) (ε := ε) ha hη (by linarith) hc hε
  refine ⟨max (max (max N1 N2) N3) 1, fun m hm C N hdeg hσ hgap hH2 => ?_⟩
  have hm' : max (max N1 N2) N3 ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have h1 : N1 ≤ m := le_trans (le_trans (le_max_left N1 N2) (le_max_left _ N3)) hm'
  have h2 : N2 ≤ m := le_trans (le_trans (le_max_right N1 N2) (le_max_left _ N3)) hm'
  have h3 : N3 ≤ m := le_trans (le_max_right _ N3) hm'
  obtain ⟨hJ25, hJh, hjJ, hwin, hn⟩ := hN1 m h1
  have herr := hN2 m h2
  have hK := hN3 m h3
  have hw := circB_window_crit m hm1 (hPow a m) C hc hσ hgap hJ25 hJh hjJ hdeg hwin hn herr hH2
  set J := Jcrit m (hPow a m) with hJdef
  set j := jTop η J with hjdef
  set h := hPow a m with hhdef
  set M : ℝ := (m : ℝ) ^ 3 with hMdef
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hMpos : 0 < M := by rw [hMdef]; exact pow_pos (by linarith) 3
  have hm6 : (m : ℝ) ^ 6 = M ^ 2 := by rw [hMdef]; ring
  -- real degree window length `j - J + 2 ≥ 1`
  have hD : (0 : ℝ) < (j : ℝ) - J + 2 := by
    have hJj : J ≤ j + 1 := by omega
    have : (J : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hJj
    linarith
  have hc' : c ≠ 0 := hc.ne'
  have hD' : (j : ℝ) - J + 2 ≠ 0 := hD.ne'
  have e : (c / (2 * ((j : ℝ) - J + 2))) ^ 2 * (m : ℝ) ^ 6 * (2 * ((j : ℝ) - J + 2) / c) ^ 2 =
      (m : ℝ) ^ 6 := by
    field_simp
  have hX : 0 ≤ N ^ 2 * ((C.size : ℝ) + 2 * M * j) :=
    mul_nonneg (sq_nonneg N)
      (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hMpos.le) (Nat.cast_nonneg _)))
  -- multiply the window bound by `(2D/c)²` and use the constant bound
  have key : (m : ℝ) ^ 6 ≤ M ^ (2 * η + ε) * (N ^ 2 * ((C.size : ℝ) + 2 * M * j)) := by
    calc (m : ℝ) ^ 6
        = (c / (2 * ((j : ℝ) - J + 2))) ^ 2 * (m : ℝ) ^ 6 * (2 * ((j : ℝ) - J + 2) / c) ^ 2 := e.symm
      _ ≤ ((1 + 729 * (Cbox8 : ℝ)) ^ 2 * 144 ^ j * ((j : ℝ) + 1) ^ 2 * (h ^ 2 / (J : ℝ)) ^ (j + 1 - J) *
            N ^ 2 * ((C.size : ℝ) + 2 * M * j)) * (2 * ((j : ℝ) - J + 2) / c) ^ 2 :=
          mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = ((1 + 729 * (Cbox8 : ℝ)) ^ 2 * 144 ^ j * ((j : ℝ) + 1) ^ 2 * (h ^ 2 / (J : ℝ)) ^ (j + 1 - J) *
            (2 * ((j : ℝ) - J + 2) / c) ^ 2) * (N ^ 2 * ((C.size : ℝ) + 2 * M * j)) := by ring
      _ ≤ M ^ (2 * η + ε) * (N ^ 2 * ((C.size : ℝ) + 2 * M * j)) :=
          mul_le_mul_of_nonneg_right hK hX
  -- `M^(2-2η-ε) · M^(2η+ε) = M² = m⁶ ≤ M^(2η+ε) · N² X`
  have hpow : M ^ (2 - 2 * η - ε) * M ^ (2 * η + ε) = M ^ 2 := by
    rw [← Real.rpow_add hMpos, show (2 - 2 * η - ε) + (2 * η + ε) = (2 : ℝ) by ring, Real.rpow_two]
  have hmain : M ^ (2 - 2 * η - ε) * M ^ (2 * η + ε) ≤
      (N ^ 2 * ((C.size : ℝ) + 2 * M * j)) * M ^ (2 * η + ε) := by
    rw [hpow]
    calc M ^ 2 = (m : ℝ) ^ 6 := hm6.symm
      _ ≤ M ^ (2 * η + ε) * (N ^ 2 * ((C.size : ℝ) + 2 * M * j)) := key
      _ = (N ^ 2 * ((C.size : ℝ) + 2 * M * j)) * M ^ (2 * η + ε) := by ring
  exact le_of_mul_le_mul_right hmain (Real.rpow_pos_of_pos hMpos _)

end GwExponent.Algebra
