-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# The streaming algebra (package `GaussStreamAlg`, GE L5 and the main-regime constant)

Source: GE.md Thm 3.2/3.3 proofs and sect. 7 L5. With `w = ζ/(6Bβ²)`, the certificate
`ζ ≤ (2Bw+1)β²/2 + 8Cβ²(1 + 12B/(l3 w²)) H + 17 ℓ Nt β⁴`, `ℓ ≥ ζ/(204 Nt β⁴)`, `17 ℓ Nt β⁴ ≤ ζ/6`, `β² ≤ ζ/3` and
`H ≤ ln 2 · (pS) (1 + N/ℓ)` give `pS ≥ ζ²/(16 ln2 C β² Γ (ζ + 204 N Nt β⁴))`, `Γ = 1 + 432 B³β⁴/(l3 ζ²)`.

Proof plan.
* `gamma_id`: `12B/(l3 w²) = 432 B³ β⁴/(l3 ζ²)` at `w = ζ/(6Bβ²)`: `field_simp; ring`.
* `stream_alg`: `(2Bw+1)β²/2 = ζ/6 + β²/2 ≤ ζ/3`; with `hℓhi` the certificate gives
  `ζ/2 ≤ 8 C β² Γ H` (rewrite with `gamma_id`). Then `H ≤ ln2 (pS)(1 + N/ℓ)` and
  `1 + N/ℓ ≤ (ζ + 204 N Nt β⁴)/ζ` (from `hℓlo`: `N/ℓ ≤ 204 N Nt β⁴/ζ`, `div_le_div_of_nonneg_left`).
  If `pS ≤ 0` the two inequalities contradict `ζ > 0`; otherwise combine: `ζ/2 ≤ 8Cβ²Γ ln2 (pS)(ζ + 204NNtβ⁴)/ζ`,
  rearrange with `div_le_iff₀` (all factors positive).
* `stream_alg_main`: `Γ ≤ 2·432B³β⁴/(l3ζ²)` and `ζ + 204NNtβ⁴ ≤ 2·204NNtβ⁴` in the main regime, so the RHS of
  `stream_alg` is `≥ l3 ζ⁴/(16·864·408·ln2 · C B³ N Nt β¹⁰)`; `const_main : 16·864·408·log 2 ≤ 3.91e6`
  (`Real.log_two_lt_d9`, `norm_num`). Monotonicity in the denominator: `div_le_div_of_nonneg_left`.
-/

namespace GwExponent.Algebra

theorem gamma_id {ζ β B l3 : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) (hB : 0 < B) (hl3 : 0 < l3) :
    12 * B / (l3 * (ζ / (6 * B * β ^ 2)) ^ 2) = 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2) := by
  have hβ2 : β ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- GE sect. 7, L5. -/
theorem stream_alg {ζ β C B l3 Nt N pS H ℓ : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) (hC : 0 < C) (hB : 0 < B)
    (hl3 : 0 < l3) (hNt : 0 < Nt) (hN : 0 ≤ N) (hℓ : 0 < ℓ) (hβζ : β ^ 2 ≤ ζ / 3)
    (hcert : ζ ≤ (2 * B * (ζ / (6 * B * β ^ 2)) + 1) * β ^ 2 / 2 +
      8 * C * β ^ 2 * (1 + 12 * B / (l3 * (ζ / (6 * B * β ^ 2)) ^ 2)) * H + 17 * ℓ * Nt * β ^ 4)
    (hℓlo : ζ / (204 * Nt * β ^ 4) ≤ ℓ) (hℓhi : 17 * ℓ * Nt * β ^ 4 ≤ ζ / 6)
    (hH : H ≤ Real.log 2 * pS * (1 + N / ℓ)) :
    ζ ^ 2 / (16 * Real.log 2 * C * β ^ 2 * (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) *
      (ζ + 204 * N * Nt * β ^ 4)) ≤ pS := by
  -- Step 1: the certificate, with the Gamma factor and the `w`-term simplified.
  have hw : (2 * B * (ζ / (6 * B * β ^ 2)) + 1) * β ^ 2 / 2 = ζ / 6 + β ^ 2 / 2 := by
    have hβ2 : β ^ 2 ≠ 0 := by positivity
    have hB0 : B ≠ 0 := hB.ne'
    field_simp
  rw [gamma_id hζ hβ hB hl3, hw] at hcert
  -- Step 2: `ζ/2 ≤ 8 C β² Γ H`, using `β²/2 ≤ ζ/6` and `17 ℓ Nt β⁴ ≤ ζ/6`.
  have hhalf : ζ / 2 ≤ 8 * C * β ^ 2 * (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) * H := by
    linarith
  -- Step 3: `1 + N/ℓ ≤ (ζ + 204 N Nt β⁴)/ζ`.
  have hNℓ : N / ℓ ≤ 204 * N * Nt * β ^ 4 / ζ := by
    rw [div_le_div_iff₀ hℓ hζ]
    have hζℓ : ζ ≤ 204 * Nt * β ^ 4 * ℓ := by
      have h := (div_le_iff₀ (by positivity : (0:ℝ) < 204 * Nt * β ^ 4)).mp hℓlo
      linarith
    have := mul_le_mul_of_nonneg_left hζℓ hN
    nlinarith
  have hone : 1 + N / ℓ ≤ (ζ + 204 * N * Nt * β ^ 4) / ζ := by
    rw [add_div, div_self hζ.ne']
    linarith
  -- Step 4: `pS > 0`, since `H > 0`.
  have hΓ : 0 < 1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2) := by positivity
  have hM : 0 < 8 * C * β ^ 2 * (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hHpos : 0 < H := by
    by_contra h
    have h' : H ≤ 0 := not_lt.mp h
    have : 8 * C * β ^ 2 * (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) * H ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hM.le h'
    linarith
  have hpS : 0 < pS := by
    by_contra h
    have h' : pS ≤ 0 := not_lt.mp h
    have h1 : Real.log 2 * pS * (1 + N / ℓ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlog.le h')
        (by positivity)
    linarith
  -- Step 5: combine.
  have hH2 : H ≤ Real.log 2 * pS * ((ζ + 204 * N * Nt * β ^ 4) / ζ) :=
    hH.trans (mul_le_mul_of_nonneg_left hone (mul_nonneg hlog.le hpS.le))
  have hchain := mul_le_mul_of_nonneg_left (hhalf.trans
    (mul_le_mul_of_nonneg_left hH2 hM.le)) (by positivity : (0:ℝ) ≤ 2 * ζ)
  have e1 : 2 * ζ * (ζ / 2) = ζ ^ 2 := by ring
  have e2 : 2 * ζ * (8 * C * β ^ 2 * (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) *
      (Real.log 2 * pS * ((ζ + 204 * N * Nt * β ^ 4) / ζ))) =
      2 * (8 * C * β ^ 2 * (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2))) * Real.log 2 * pS *
        (ζ + 204 * N * Nt * β ^ 4) := by
    field_simp
  rw [e1, e2] at hchain
  have hD : 0 < 16 * Real.log 2 * C * β ^ 2 * (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) *
      (ζ + 204 * N * Nt * β ^ 4) := by positivity
  rw [div_le_iff₀ hD]
  nlinarith [hchain]

theorem const_main : 16 * 864 * 408 * Real.log 2 ≤ 3.91e6 := by
  have h := Real.log_two_lt_d9
  norm_num
  linarith

/-- Main regime of GE Thm 3.3: `432 B³ β⁴ ≥ l3 ζ²` and `204 N Nt β⁴ ≥ ζ`. -/
theorem stream_alg_main {ζ β C B l3 Nt N : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) (hC : 0 < C) (hB : 0 < B)
    (hl3 : 0 < l3) (hNt : 0 < Nt) (hN : 0 < N)
    (hreg1 : l3 * ζ ^ 2 ≤ 432 * B ^ 3 * β ^ 4) (hreg2 : ζ ≤ 204 * N * Nt * β ^ 4) :
    l3 * ζ ^ 4 / (3.91e6 * C * B ^ 3 * N * Nt * β ^ 10) ≤
      ζ ^ 2 / (16 * Real.log 2 * C * β ^ 2 * (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) *
        (ζ + 204 * N * Nt * β ^ 4)) := by
  have hΓeq : (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) * (l3 * ζ ^ 2) =
      l3 * ζ ^ 2 + 432 * B ^ 3 * β ^ 4 := by
    have hz : ζ ^ 2 ≠ 0 := by positivity
    field_simp
  have hG : (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) * (l3 * ζ ^ 2) ≤ 864 * B ^ 3 * β ^ 4 := by
    rw [hΓeq]
    linarith
  have hΓpos : 0 ≤ 1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2) := by positivity
  have hZ : (ζ + 204 * N * Nt * β ^ 4) ≤ 2 * (204 * N * Nt * β ^ 4) := by linarith
  have hGprod : (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) * (ζ + 204 * N * Nt * β ^ 4) * (l3 * ζ ^ 2) ≤
      864 * B ^ 3 * β ^ 4 * (2 * (204 * N * Nt * β ^ 4)) := by
    have h1 : (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) * (ζ + 204 * N * Nt * β ^ 4) * (l3 * ζ ^ 2) =
        ((1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) * (l3 * ζ ^ 2)) * (ζ + 204 * N * Nt * β ^ 4) := by
      ring
    rw [h1]
    exact mul_le_mul hG hZ (by positivity) (by positivity)
  have hb : 0 < 3.91e6 * C * B ^ 3 * N * Nt * β ^ 10 := by positivity
  have hd : 0 < 16 * Real.log 2 * C * β ^ 2 * (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) *
      (ζ + 204 * N * Nt * β ^ 4) := by positivity
  rw [div_le_div_iff₀ hb hd]
  have hpos : 0 ≤ C * B ^ 3 * N * Nt * β ^ 10 := by positivity
  calc l3 * ζ ^ 4 * (16 * Real.log 2 * C * β ^ 2 * (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) *
        (ζ + 204 * N * Nt * β ^ 4))
      = (ζ ^ 2 * (16 * Real.log 2 * C * β ^ 2)) *
          ((1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) * (ζ + 204 * N * Nt * β ^ 4) * (l3 * ζ ^ 2)) := by
        ring
    _ ≤ (ζ ^ 2 * (16 * Real.log 2 * C * β ^ 2)) * (864 * B ^ 3 * β ^ 4 * (2 * (204 * N * Nt * β ^ 4))) :=
        mul_le_mul_of_nonneg_left hGprod (by positivity)
    _ = ζ ^ 2 * ((16 * 864 * 408 * Real.log 2) * (C * B ^ 3 * N * Nt * β ^ 10)) := by ring
    _ ≤ ζ ^ 2 * (3.91e6 * (C * B ^ 3 * N * Nt * β ^ 10)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right const_main hpos) (by positivity)
    _ = ζ ^ 2 * (3.91e6 * C * B ^ 3 * N * Nt * β ^ 10) := by ring

end GwExponent.Algebra
