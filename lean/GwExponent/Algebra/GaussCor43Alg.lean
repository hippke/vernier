-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussStreamAlg

/-!
# Arithmetic of the hybrid bound Rn -> S (package `GaussCor43Alg`, GE L7)

Source: GE.md Cor. 4.3. `Q = R d K₂²` (readouts × degree × squared readout ratio), `c = Δ²/(16 Q)`, `ζ = Δ²/8`,
`β_A² = β²/c = 16 Q β²/Δ²`.

* `cor43_delta`: Thm 4.2's inequality `3Δ/4 ≤ η_N + √(cQ) + δ` with `η_N ≤ Δ/4` gives `δ ≥ Δ/4` (`√(cQ) = Δ/4`).
* `cor43_zeta`: `Δ/4 ≤ δ ≤ √(F/2)` gives `F ≥ Δ²/8 = ζ`.
* `cor43_c_le_one`: `c ≤ 1` iff `Δ² ≤ 16Q` (the hypothesis GE leaves implicit).
* `const_cor43`: `3.91e6 · 4096 · 16⁵ ≤ 1.68e16`.
* `cor43_main_regime`: the main-regime form `p_max S' ≥ l3 Δ¹⁸/(1.68e16 C B³ N Nt Q⁵ β¹⁰)`.
* `cor43_time_form`: `p_max ≤ 4E₀p₂/Δ + 1`, `E₀p₂ ≤ E₀W₂/N + 1`, `Δ ≤ 4` give `(ΔN/4) Y ≤ (E₀W₂ + 2N) S'` from `Y ≤ p_max S'`.

Proof plan.
* `cor43_delta`: `c Q = Δ²/16` (`field_simp`), `Real.sqrt_sq` for `Δ/4 ≥ 0`; `linarith`.
* `cor43_zeta`: square `Δ/4 ≤ √(F/2)` (`Real.le_sqrt`, `F/2 ≥ 0` follows since `√` of a negative is `0 < Δ/4`); `nlinarith`.
* `cor43_main_regime`: `stream_alg_main` at `β = βA`, `ζ = Δ²/8`, then rewrite `βA¹⁰ = (βA²)⁵ = 16⁵ Q⁵ β¹⁰/Δ¹⁰`,
  `ζ⁴ = Δ⁸/4096`, and `const_cor43` (`div_le_div_of_nonneg_left`); `field_simp`/`ring_nf`.
* `cor43_time_form`: `mul_le_mul_of_nonneg_left`, `nlinarith`.
-/

namespace GwExponent.Algebra

theorem cor43_delta {Δ ηN Q c δ : ℝ} (hΔ : 0 < Δ) (hQ : 0 < Q) (hc : c = Δ ^ 2 / (16 * Q))
    (hη : ηN ≤ Δ / 4) (h42 : 3 * Δ / 4 ≤ ηN + Real.sqrt (c * Q) + δ) : Δ / 4 ≤ δ := by
  have hQ0 : Q ≠ 0 := hQ.ne'
  have hcQ : c * Q = (Δ / 4) ^ 2 := by
    rw [hc]
    field_simp
    ring
  have hs : Real.sqrt (c * Q) = Δ / 4 := by
    rw [hcQ]
    exact Real.sqrt_sq (by linarith)
  rw [hs] at h42
  linarith

theorem cor43_zeta {Δ δ F : ℝ} (hΔ : 0 < Δ) (hδ : Δ / 4 ≤ δ) (hF : δ ≤ Real.sqrt (F / 2)) :
    Δ ^ 2 / 8 ≤ F := by
  have hpos : 0 < Real.sqrt (F / 2) := by linarith
  have hF2 : 0 < F / 2 := Real.sqrt_pos.mp hpos
  have hsq : Real.sqrt (F / 2) * Real.sqrt (F / 2) = F / 2 := Real.mul_self_sqrt hF2.le
  have h1 : Δ / 4 * (Δ / 4) ≤ Real.sqrt (F / 2) * Real.sqrt (F / 2) :=
    mul_self_le_mul_self (by linarith) (le_trans hδ hF)
  nlinarith [h1, hsq]

theorem cor43_c_le_one {Δ Q : ℝ} (hQ : 0 < Q) : Δ ^ 2 / (16 * Q) ≤ 1 ↔ Δ ^ 2 ≤ 16 * Q := by
  exact div_le_one (by linarith)

theorem const_cor43 : (3.91e6 : ℝ) * 4096 * 16 ^ 5 ≤ 1.68e16 := by
  norm_num

theorem cor43_main_regime {Δ Q β βA C B l3 Nt N X : ℝ} (hΔ : 0 < Δ) (hQ : 0 < Q) (hβ : 0 < β)
    (hβA : 0 < βA) (hβAdef : βA ^ 2 = 16 * Q * β ^ 2 / Δ ^ 2) (hC : 0 < C) (hB : 0 < B) (hl3 : 0 < l3)
    (hNt : 0 < Nt) (hN : 0 < N)
    (hreg1 : l3 * (Δ ^ 2 / 8) ^ 2 ≤ 432 * B ^ 3 * βA ^ 4) (hreg2 : Δ ^ 2 / 8 ≤ 204 * N * Nt * βA ^ 4)
    (hX : (Δ ^ 2 / 8) ^ 2 / (16 * Real.log 2 * C * βA ^ 2 *
      (1 + 432 * B ^ 3 * βA ^ 4 / (l3 * (Δ ^ 2 / 8) ^ 2)) * (Δ ^ 2 / 8 + 204 * N * Nt * βA ^ 4)) ≤ X) :
    l3 * Δ ^ 18 / (1.68e16 * C * Q ^ 5 * B ^ 3 * N * Nt * β ^ 10) ≤ X := by
  have hζ : 0 < Δ ^ 2 / 8 := div_pos (pow_pos hΔ 2) (by norm_num)
  have hmain := stream_alg_main hζ hβA hC hB hl3 hNt hN hreg1 hreg2
  have hX' := hmain.trans hX
  -- βA^10 = (βA^2)^5 = 16^5 Q^5 β^10 / Δ^10
  have hβA10 : βA ^ 10 = 16 ^ 5 * Q ^ 5 * β ^ 10 / Δ ^ 10 := by
    have h : βA ^ 10 = (βA ^ 2) ^ 5 := by ring
    rw [h, hβAdef]
    ring
  have hζ4 : (Δ ^ 2 / 8) ^ 4 = Δ ^ 8 / 4096 := by ring
  have hD : 0 < C * Q ^ 5 * B ^ 3 * N * Nt * β ^ 10 :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hC (pow_pos hQ 5)) (pow_pos hB 3)) hN) hNt)
      (pow_pos hβ 10)
  have hKey : l3 * Δ ^ 18 / (1.68e16 * C * Q ^ 5 * B ^ 3 * N * Nt * β ^ 10) ≤
      l3 * (Δ ^ 2 / 8) ^ 4 / (3.91e6 * C * B ^ 3 * N * Nt * βA ^ 10) := by
    rw [hβA10, hζ4]
    have hΔ0 : Δ ≠ 0 := hΔ.ne'
    have hQ0 : Q ≠ 0 := hQ.ne'
    have hβ0 : β ≠ 0 := hβ.ne'
    have hC0 : C ≠ 0 := hC.ne'
    have hB0 : B ≠ 0 := hB.ne'
    have hN0 : N ≠ 0 := hN.ne'
    have hNt0 : Nt ≠ 0 := hNt.ne'
    have eq : l3 * (Δ ^ 8 / 4096) / (3.91e6 * C * B ^ 3 * N * Nt * (16 ^ 5 * Q ^ 5 * β ^ 10 / Δ ^ 10))
        = l3 * Δ ^ 18 / ((3.91e6 * 4096 * 16 ^ 5) * (C * Q ^ 5 * B ^ 3 * N * Nt * β ^ 10)) := by
      field_simp
    rw [eq]
    apply div_le_div_of_nonneg_left (mul_nonneg hl3.le (pow_nonneg hΔ.le 18))
    · exact mul_pos (by norm_num) hD
    · have h := mul_le_mul_of_nonneg_right const_cor43 hD.le
      linarith
  exact hKey.trans hX'

theorem cor43_time_form {pmax E0p2 E0W2 N Δ S' Y : ℝ} (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 4) (hN : 0 < N)
    (hS : 0 ≤ S') (hp : pmax ≤ 4 * E0p2 / Δ + 1) (hE : E0p2 ≤ E0W2 / N + 1) (hY : Y ≤ pmax * S') :
    Δ * N / 4 * Y ≤ (E0W2 + 2 * N) * S' := by
  have hN0 : 0 ≤ N := hN.le
  have hA : 0 ≤ Δ * N / 4 := by
    have := mul_pos hΔ hN
    linarith
  have hS1 : Δ * N / 4 * Y ≤ Δ * N / 4 * (pmax * S') := mul_le_mul_of_nonneg_left hY hA
  have hS2 : Δ * N / 4 * (pmax * S') ≤ Δ * N / 4 * ((4 * E0p2 / Δ + 1) * S') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hS) hA
  have hS3 : Δ * N / 4 * ((4 * E0p2 / Δ + 1) * S') = (N * E0p2 + Δ * N / 4) * S' := by
    have hΔ0 : Δ ≠ 0 := hΔ.ne'
    field_simp
  have hS4a : N * E0p2 ≤ E0W2 + N := by
    have h1 : N * E0p2 ≤ N * (E0W2 / N + 1) := mul_le_mul_of_nonneg_left hE hN0
    have h2 : N * (E0W2 / N + 1) = E0W2 + N := by
      have hN0' : N ≠ 0 := hN.ne'
      field_simp
    linarith
  have hS4b : Δ * N / 4 ≤ N := by nlinarith
  have hS4 : N * E0p2 + Δ * N / 4 ≤ E0W2 + 2 * N := by linarith
  have hS5 : (N * E0p2 + Δ * N / 4) * S' ≤ (E0W2 + 2 * N) * S' :=
    mul_le_mul_of_nonneg_right hS4 hS
  linarith [hS1, hS2, hS3, hS5]

end GwExponent.Algebra
