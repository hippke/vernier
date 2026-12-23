-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfConstA

/-!
# Part Yf, package `YfConstB`: the total error is `≤ yfC3 k · B^{k/2}` per unit of `‖A‖_F` (this is where `k ≤ 5` is used)

Source: EXTENSION.md sect. D ("the error contributes `≤ C B⁶ ‖A‖^{12/k}` ... since `3q > 6`"). Numerics:
`check_yf.py`.

Statements.
* `yf_sqrt_pow_le`: `k ≤ 6`, `x ≥ 1` ⇒ `(√x)^k ≤ x³`.
* `yf_err_final`: `k ≤ 5`, `L ≥ 1`, `T ≥ 0`, `8L(1+T)² ≤ B`, `n ≤ 2TB + 1` ⇒ `(√n)^k yfErrE k L T B ≤ yfC3 k (√B)^k`.
* `yf_cf_ge`: `2^{12/k-1} (C 2^a X + 8 L³ yfC3^{12/k}) ≤ yfCf k L a · (C X + 1)` for `C, X, L ≥ 0`.

Plan.
* `yf_sqrt_pow_le`: `1 ≤ √x` (`Real.one_le_sqrt.2`), `pow_le_pow_right₀ h1 hk : (√x)^k ≤ (√x)^6`,
  `(√x)^6 = ((√x)²)³ = x³` (`← pow_mul`, `Real.sq_sqrt`).
* `yf_err_final`: `B ≥ 1`; `n ≤ 2(1+T) B` (`linarith`); `√n ≤ √(2(1+T)) √B` (`Real.sqrt_le_sqrt`, `Real.sqrt_mul`);
  `(√n)^k ≤ (√(2(1+T)))^k (√B)^k ≤ (2(1+T))³ (√B)^k` (`pow_le_pow_left₀`, `mul_pow`, `yf_sqrt_pow_le (by omega)`).
  With `yf_errE_le` and `yfErrE_nonneg`: product `≤ (2(1+T))³ (√B)^k yfC2 L(1+T)/B²`; and
  `8 (1+T)⁴ L / B² ≤ 1/8` from `B² ≥ 64 L² (1+T)⁴ ≥ 64 L (1+T)⁴` (`div_le_iff₀`, `nlinarith`); unfold `yfC3`;
  `yfC2_nonneg`, `mul_le_mul`, `nlinarith`.
* `yf_cf_ge`: unfold `yfCf`; put `P = 2^{12/k-1} ≥ 0` (`Real.rpow_nonneg`), `Q = 8 L³ yfC3^{12/k} ≥ 0`
  (`Real.rpow_nonneg (yfC3_nonneg k)`), `Y = C X ≥ 0`, `2^a ≥ 1`: `P (2^a Y + Q) ≤ P (2^a + Q)(Y + 1)` since
  `(2^a + Q)(Y + 1) - (2^a Y + Q) = 2^a + Q Y ≥ 0`; `mul_le_mul_of_nonneg_left`, `nlinarith`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- For `1 ≤ x` and `k ≤ 6`, `(√x)^k ≤ x³`: the square root is at least one, so `(√x)^k ≤ (√x)^6 = x³`. -/
theorem yf_sqrt_pow_le {k : ℕ} (hk : k ≤ 6) {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ^ k ≤ x ^ 3 := by
  have h1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have h6 : Real.sqrt x ^ 6 = x ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt (by linarith)]
  calc Real.sqrt x ^ k ≤ Real.sqrt x ^ 6 := pow_le_pow_right₀ h1 hk
    _ = x ^ 3 := h6

/-- Pointwise error bound of the `k`-fold tensor entry: `(√n)^k · yfErrE ≤ yfC3 k · (√B)^k` for `k ≤ 5`.
The factor `(√n)^k ≤ (2(1+T))³ (√B)^k` and `(2(1+T))³ L(1+T)/B² ≤ 1/8` (from `64 L (1+T)⁴ ≤ B²`). -/
theorem yf_err_final {k n : ℕ} (hk5 : k ≤ 5) {L T B : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T)
    (hB : 8 * L * (1 + T) ^ 2 ≤ B) (hn : (n : ℝ) ≤ 2 * T * B + 1) :
    Real.sqrt n ^ k * yfErrE k L T B ≤ yfC3 k * Real.sqrt B ^ k := by
  have hT1 : 1 ≤ 1 + T := by linarith
  have hu : 1 ≤ L * (1 + T) := by nlinarith
  have hB8 : 8 * (L * (1 + T)) ≤ B := by nlinarith
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  -- `(√n)^k ≤ (2(1+T))³ (√B)^k`
  have hn' : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * (1 + T)) * Real.sqrt B := by
    rw [← Real.sqrt_mul (by linarith)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hN1 : Real.sqrt (n : ℝ) ^ k ≤ (Real.sqrt (2 * (1 + T)) * Real.sqrt B) ^ k :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hn' k
  rw [mul_pow] at hN1
  have hN2 : Real.sqrt (2 * (1 + T)) ^ k ≤ (2 * (1 + T)) ^ 3 :=
    yf_sqrt_pow_le (by omega) (by linarith)
  have hN : Real.sqrt (n : ℝ) ^ k ≤ (2 * (1 + T)) ^ 3 * Real.sqrt B ^ k :=
    hN1.trans (mul_le_mul_of_nonneg_right hN2 (pow_nonneg (Real.sqrt_nonneg _) _))
  -- `(2(1+T))³ · L(1+T)/B² ≤ 1/8`, since `64 L (1+T)⁴ ≤ 64 L² (1+T)⁴ ≤ B²`
  have hBsq : (8 * L * (1 + T) ^ 2) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hB 2
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hq : (2 * (1 + T)) ^ 3 * (L * (1 + T) / B ^ 2) ≤ 1 / 8 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 + T by linarith) 4]
  have hE : yfErrE k L T B ≤ yfC2 k * (L * (1 + T) / B ^ 2) := yf_errE_le k hL hT hB
  have hE0 : 0 ≤ yfErrE k L T B := yfErrE_nonneg k hL hT hB
  have hS : 0 ≤ Real.sqrt B ^ k := pow_nonneg (Real.sqrt_nonneg _) _
  calc Real.sqrt n ^ k * yfErrE k L T B
      ≤ ((2 * (1 + T)) ^ 3 * Real.sqrt B ^ k) * (yfC2 k * (L * (1 + T) / B ^ 2)) :=
        mul_le_mul hN hE hE0 (by positivity)
    _ = Real.sqrt B ^ k * yfC2 k * ((2 * (1 + T)) ^ 3 * (L * (1 + T) / B ^ 2)) := by ring
    _ ≤ Real.sqrt B ^ k * yfC2 k * (1 / 8) :=
        mul_le_mul_of_nonneg_left hq (mul_nonneg hS (yfC2_nonneg k))
    _ = yfC3 k * Real.sqrt B ^ k := by unfold yfC3; ring

/-- The constant absorbs the two summands: with `P = 2^{12/k-1}`, `Q = 8L³ yfC3^{12/k}`, `Y = CX`,
`P (2^a Y + Q) ≤ P (2^a + Q)(Y + 1)`, since the difference is `P (2^a + QY) ≥ 0`. -/
theorem yf_cf_ge {k : ℕ} (a : ℕ) {L C X : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hX : 0 ≤ X) :
    2 ^ ((12 : ℝ) / k - 1) * (C * 2 ^ a * X + 8 * L ^ 3 * yfC3 k ^ ((12 : ℝ) / k)) ≤
      yfCf k L a * (C * X + 1) := by
  unfold yfCf
  have hP : 0 ≤ (2 : ℝ) ^ ((12 : ℝ) / k - 1) := Real.rpow_nonneg (by norm_num) _
  have hQ : 0 ≤ 8 * L ^ 3 * yfC3 k ^ ((12 : ℝ) / k) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL 3))
      (Real.rpow_nonneg (yfC3_nonneg k) _)
  have hA : 1 ≤ (2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
  have hY : 0 ≤ C * X := mul_nonneg hC hX
  have key : (2 : ℝ) ^ a * (C * X) + 8 * L ^ 3 * yfC3 k ^ ((12 : ℝ) / k)
      ≤ ((2 : ℝ) ^ a + 8 * L ^ 3 * yfC3 k ^ ((12 : ℝ) / k)) * (C * X + 1) := by
    nlinarith [mul_nonneg hQ hY, mul_nonneg (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ a) hY]
  calc (2 : ℝ) ^ ((12 : ℝ) / k - 1) * (C * 2 ^ a * X + 8 * L ^ 3 * yfC3 k ^ ((12 : ℝ) / k))
      = (2 : ℝ) ^ ((12 : ℝ) / k - 1) * ((2 : ℝ) ^ a * (C * X)
          + 8 * L ^ 3 * yfC3 k ^ ((12 : ℝ) / k)) := by ring
    _ ≤ (2 : ℝ) ^ ((12 : ℝ) / k - 1) * (((2 : ℝ) ^ a
          + 8 * L ^ 3 * yfC3 k ^ ((12 : ℝ) / k)) * (C * X + 1)) :=
        mul_le_mul_of_nonneg_left key hP
    _ = (2 : ℝ) ^ ((12 : ℝ) / k - 1) * ((2 : ℝ) ^ a
          + 8 * L ^ 3 * yfC3 k ^ ((12 : ℝ) / k)) * (C * X + 1) := by ring

end GwExponent.Algebra
