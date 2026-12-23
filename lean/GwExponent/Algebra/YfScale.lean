-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfDefs

/-!
# Part Yf, package `YfScale`: the log factor at `T' = T + 1` and the normalisation `B^{k/2·12/k} = B⁶`

Source: `YfMain` docstring (iv); brief step 5 (`(1 + log(T+1))^a ≤ 2^a (1 + log T)^a`, `B^{k/2 · 12/k} = B⁶`).

Statements.
* `yf_log_le`: `T ≥ 2` ⇒ `(1 + log (T + 1))^a ≤ 2^a (1 + log T)^a`.
* `yf_enorm_scale`: `1 ≤ k`, `B > 0` ⇒ `‖(√B)^k z‖ₑ^{12/k} = ofReal (B⁶) ‖z‖ₑ^{12/k}`.

Plan.
* `yf_log_le`: `log (T+1) ≤ log (2T) = log 2 + log T` (`Real.log_le_log`, `Real.log_mul`), `log 2 < 1`
  (`Real.log_two_lt_d9`), `0 ≤ log T` (`Real.log_nonneg`), so `0 ≤ 1 + log (T+1) ≤ 2 (1 + log T)`; then
  `← mul_pow`, `pow_le_pow_left₀`.
* `yf_enorm_scale`: `enorm_mul`, `enorm_pow`, `‖(√B : ℂ)‖ₑ = ENNReal.ofReal (√B)` (`Complex.enorm_real`/
  `← ofReal_norm`, `Complex.norm_real`, `Real.norm_of_nonneg`); `ENNReal.mul_rpow_of_nonneg _ _ (q ≥ 0)`;
  `(ofReal (√B) ^ k) ^ (12/k : ℝ) = ofReal (√B) ^ (12 : ℕ)` (`← ENNReal.rpow_natCast`, `← ENNReal.rpow_mul`,
  `k * (12 / k) = 12` by `field_simp` with `(k : ℝ) ≠ 0`, `ENNReal.rpow_natCast`); `← ENNReal.ofReal_pow`,
  `(√B)^12 = B^6` (`pow_mul`, `Real.sq_sqrt hB.le`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yf_log_le {T : ℝ} (hT : 2 ≤ T) (a : ℕ) :
    (1 + Real.log (T + 1)) ^ a ≤ 2 ^ a * (1 + Real.log T) ^ a := by
  have hT0 : 0 < T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h1 : Real.log (T + 1) ≤ Real.log (2 * T) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) hT0.ne'] at h1
  have h0 : 0 ≤ 1 + Real.log (T + 1) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  rw [← mul_pow]
  exact pow_le_pow_left₀ h0 (by linarith) a

theorem yf_enorm_scale {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 0 < B) (z : ℂ) :
    ‖(Real.sqrt B : ℂ) ^ k * z‖ₑ ^ ((12 : ℝ) / k) = ENNReal.ofReal (B ^ 6) * ‖z‖ₑ ^ ((12 : ℝ) / k) := by
  have hkR : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hq : (0 : ℝ) ≤ 12 / k := by positivity
  have hs : ‖(Real.sqrt B : ℂ)‖ₑ = ENNReal.ofReal (Real.sqrt B) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [eNorm_mul, eNorm_pow, hs, ENNReal.mul_rpow_of_nonneg _ _ hq]
  congr 1
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have : (k : ℝ) * (12 / k) = ((12 : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [this, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  congr 1
  rw [show (12 : ℕ) = 2 * 6 from rfl, pow_mul, Real.sq_sqrt hB.le]

end GwExponent.Algebra
