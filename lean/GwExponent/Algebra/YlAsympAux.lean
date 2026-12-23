-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircDefs

/-!
# Polylogarithms are eventually below every power (package `YlAsympAux`)

Helpers for the asymptotic corollaries of part `Yl` (`h = hPow a m = (log m³)^a`, `CircDefs`).

Statements.
* `yl_polylog_le`: for `A ≥ 0`, `ε > 0`, `K ≥ 0` there is `N0` such that for `m ≥ N0`: `1 ≤ log(m³)` and
  `K (log m³)^A ≤ (m³)^ε`.
* `yl_hPow_pow`: `hPow a m ^ k = (log m³)^(a k)` for `log m³ ≥ 0` and `k : ℕ`.
* `yl_hPow_ge_one`: `1 ≤ hPow a m` when `1 ≤ log m³` and `0 ≤ a`.

Proof plan.
* `yl_polylog_le`: `isLittleO_log_rpow_rpow_atTop A hε` (Mathlib: `(fun x => log x ^ A) =o[atTop] (fun x => x ^ ε)`)
  gives eventually `log x ^ A ≤ (1/(K+1)) x^ε` (`Asymptotics.IsLittleO.bound` with `c = 1/(K+1)`,
  `Real.norm_of_nonneg` for `x ≥ 1`). Compose with `m ↦ (m : ℝ)^3 → ∞` (`tendsto_natCast_atTop_atTop`,
  `Filter.tendsto_pow_atTop`, `Filter.Tendsto.eventually`), add `eventually_ge_atTop` for `log (m³) ≥ 1`
  (`Real.log_le_log_iff`, `Real.exp_one_lt_d9`, or `Real.add_one_le_exp` with `m³ ≥ 3 > e`); extract `N0` with
  `Filter.eventually_atTop`. Multiply by `K + 1 > 0` (`K ≤ K + 1`, `rpow_nonneg`).
* `yl_hPow_pow`: `hPow`, `← Real.rpow_natCast`, `← Real.rpow_mul hL`.
* `yl_hPow_ge_one`: `Real.one_le_rpow`.
-/

open Finset

namespace GwExponent.Algebra

/-- Polylogarithms are eventually below every power, in the form needed for `m ↦ m³`. -/
theorem yl_polylog_le {A ε K : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      1 ≤ Real.log ((m : ℝ) ^ 3) ∧ K * Real.log ((m : ℝ) ^ 3) ^ A ≤ ((m : ℝ) ^ 3) ^ ε := by
  have hlo := isLittleO_log_rpow_rpow_atTop A hε
  have hc : (0 : ℝ) < 1 / (K + 1) := by positivity
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x ^ A‖ ≤ 1 / (K + 1) * ‖x ^ ε‖ := hlo.bound hc
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x := Filter.eventually_ge_atTop 1
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, 3 ≤ x := Filter.eventually_ge_atTop 3
  have hT : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 3) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N0, hN⟩ := Filter.eventually_atTop.mp ((hT.eventually h1).and ((hT.eventually h2).and
    (hT.eventually h3)))
  refine ⟨N0, fun m hm => ?_⟩
  obtain ⟨hb, hx1, hx3⟩ := hN m hm
  have hxe : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hlog1 : 1 ≤ Real.log ((m : ℝ) ^ 3) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨hlog1, ?_⟩
  have hL0 : 0 ≤ Real.log ((m : ℝ) ^ 3) := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 A),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) ε)] at hb
  have hP : 0 ≤ Real.log ((m : ℝ) ^ 3) ^ A := Real.rpow_nonneg hL0 A
  have hK1 : (K + 1) * Real.log ((m : ℝ) ^ 3) ^ A ≤ ((m : ℝ) ^ 3) ^ ε := by
    have : (K + 1) * (1 / (K + 1) * ((m : ℝ) ^ 3) ^ ε) = ((m : ℝ) ^ 3) ^ ε := by
      field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  nlinarith

/-- `hPow a m ^ k = (log m³)^(a k)`. -/
theorem yl_hPow_pow (a : ℝ) (m k : ℕ) (hL : 0 ≤ Real.log ((m : ℝ) ^ 3)) :
    hPow a m ^ k = Real.log ((m : ℝ) ^ 3) ^ (a * k) := by
  unfold hPow
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]

/-- `1 ≤ hPow a m` once `1 ≤ log m³` and `a ≥ 0`. -/
theorem yl_hPow_ge_one {a : ℝ} (ha : 0 ≤ a) (m : ℕ) (hL : 1 ≤ Real.log ((m : ℝ) ^ 3)) : 1 ≤ hPow a m := by
  exact Real.one_le_rpow hL ha

end GwExponent.Algebra
