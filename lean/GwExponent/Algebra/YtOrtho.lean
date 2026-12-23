-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtDefs

/-!
# Part Yt, package `YtOrtho`: Parseval for trigonometric polynomials on one period

Source: THEOREM.md sect. 2 ("a contraction by Parseval on one period").

Statements.
* `yt_exp_int`: `∫_{-1/2}^{1/2} e(m ξ) dξ = [m = 0]` for `m ∈ ℤ`.
* `yt_parseval_period`: for distinct integers `m j`,
  `∫_{-1/2}^{1/2} |∑ⱼ cⱼ e(-mⱼ ξ)|² dξ = ∑ⱼ |cⱼ|²`.

Plan.
* `yt_exp_int`: case `m = 0`: integrand is `1` (`Int.cast_zero`, `zero_mul`, `Complex.exp_zero`),
  `intervalIntegral.integral_const`, `sub_neg_eq_add`, `norm_num`. Case `m ≠ 0`: rewrite the integrand as
  `Complex.exp (c * ξ)` with `c = 2π i m ≠ 0` (`push_cast; ring_nf`), `integral_exp_mul_complex hc`
  (`Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean`); then `exp (c/2) = exp (-c/2) * exp c` and
  `exp c = 1` (`Complex.exp_int_mul_two_pi_mul_I` after `ring_nf`), so the numerator vanishes.
* `yt_parseval_period`: work with complex values: `(‖z‖ ^ 2 : ℂ) = z * conj z` (`Complex.mul_conj`,
  `Complex.normSq_eq_norm_sq`). Expand `P ξ * conj (P ξ) = ∑ⱼ ∑ₖ cⱼ conj cₖ e((mₖ - mⱼ) ξ)`
  (`map_sum`, `Finset.sum_mul_sum`, conj of exp as in `ytPhase_pair`, `Complex.exp_add`, push_cast; ring).
  Integrate termwise (`intervalIntegral.integral_finset_sum`, each term continuous hence interval integrable,
  `intervalIntegral.integral_const_mul`), apply `yt_exp_int (m k - m j)`; `sub_eq_zero`, `hm.eq_iff` turn the
  indicator into `j = k`, `Finset.sum_ite_eq`. Return to reals by `intervalIntegral.integral_ofReal` and
  `Complex.ofReal_injective` (or take `Complex.re` of both sides).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yt_exp_int (m : ℤ) :
    ∫ ξ in (-(1 / 2) : ℝ)..(1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * ξ : ℝ) : ℂ)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
    have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
    have h : ∀ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * ξ : ℝ) : ℂ)) =
        Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (ξ : ℂ)) := by
      intro ξ; congr 1; push_cast; ring
    simp_rw [h]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * ((1/2 : ℝ) : ℂ)) =
        Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * ((-(1/2) : ℝ) : ℂ)) := by
      have : (2 * Real.pi * Complex.I * (m : ℂ)) * ((1/2 : ℝ) : ℂ) =
          (2 * Real.pi * Complex.I * (m : ℂ)) * ((-(1/2) : ℝ) : ℂ) + m * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h1]; simp

theorem yt_parseval_period {n : ℕ} (c : Fin n → ℂ) (m : Fin n → ℤ) (hm : Function.Injective m) :
    ∫ ξ in (-(1 / 2) : ℝ)..(1 / 2),
      ‖∑ j, c j * Complex.exp (-(2 * Real.pi * Complex.I * (((m j : ℝ) * ξ : ℝ) : ℂ)))‖ ^ 2 =
      ∑ j, ‖c j‖ ^ 2 := by
  apply Complex.ofReal_injective
  have key : ∀ ξ : ℝ, (((‖∑ j, c j * Complex.exp (-(2 * Real.pi * Complex.I * (((m j : ℝ) * ξ : ℝ) : ℂ)))‖ ^ 2 : ℝ)) : ℂ) =
      ∑ j, ∑ k, (c j * (starRingEnd ℂ) (c k)) *
        Complex.exp (2 * Real.pi * Complex.I * ((((m k - m j : ℤ) : ℝ) * ξ : ℝ) : ℂ)) := by
    intro ξ
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    have : Complex.exp (-(2 * Real.pi * Complex.I * (((m j : ℝ) * ξ : ℝ) : ℂ))) *
        Complex.exp (-(2 * ↑Real.pi * -Complex.I * (((m k : ℝ) * ξ : ℝ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((((m k - m j : ℤ) : ℝ) * ξ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [show ∀ a b d e : ℂ, a * d * (b * e) = (a * b) * (d * e) from fun a b d e => by ring, this]
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [key]
  have hint : ∀ j k : Fin n, IntervalIntegrable (fun ξ : ℝ => (c j * (starRingEnd ℂ) (c k)) *
        Complex.exp (2 * Real.pi * Complex.I * ((((m k - m j : ℤ) : ℝ) * ξ : ℝ) : ℂ)))
        MeasureTheory.volume (-(1/2)) (1/2) := by
    intro j k
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
  have hint2 : ∀ j : Fin n, IntervalIntegrable (fun ξ : ℝ => ∑ k : Fin n, (c j * (starRingEnd ℂ) (c k)) *
        Complex.exp (2 * Real.pi * Complex.I * ((((m k - m j : ℤ) : ℝ) * ξ : ℝ) : ℂ)))
        MeasureTheory.volume (-(1/2)) (1/2) := by
    intro j
    have := IntervalIntegrable.sum (Finset.univ : Finset (Fin n)) (fun k _ => hint j k)
    simpa [Finset.sum_fn] using this
  rw [intervalIntegral.integral_finsetSum (fun j _ => hint2 j)]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun k _ => hint j k)]
  simp_rw [intervalIntegral.integral_const_mul, yt_exp_int]
  have : ∀ k, (m k - m j = 0) ↔ k = j := fun k => by
    rw [sub_eq_zero]; exact hm.eq_iff
  simp_rw [this]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Complex.mul_conj', Complex.ofReal_pow]
end GwExponent.Algebra
