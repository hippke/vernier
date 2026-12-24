-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpBesselCos

/-!
# OpBessel: `∫₀^{2π} e^{x cos(α − θ)} dα = 2π I₀(x)` and `ell2 λ u = e^{-λ/2} I₀(√(λu))`

## Proof plan
* `op_besI0_summable`: terms `≤ (|x|/2)^{2k}/k!` (as `(k!)² ≥ k!`), `Real.summable_pow_div_factorial`.
* `op_besI0_integral`: `exp (x cos α) = ∑' n, (x cos α)^n / n!` (`Real.exp_eq_exp_ℝ`, `NormedSpace.exp_eq_tsum_div`); swap sum and
  integral (`intervalIntegral.tsum_intervalIntegral`-type lemma, or `MeasureTheory.integral_tsum` on `Ioc 0 (2π)` with the summable
  bound `|x|^n/n! · 2π`: `intervalIntegral.hasSum_integral_of_dominated_convergence`); odd terms vanish
  (`op_integral_cos_pow_odd`), even terms give `x^{2k}/(2k)! · 2π C(2k,k)/4^k = 2π (x/2)^{2k}/(k!)²`
  (`Nat.choose_eq_factorial_div_factorial`, `Nat.factorial` casts); reindex the even subsequence
  (`tsum_even_add_odd`).
* `op_besI0_integral_shift`: `α ↦ exp (x cos (α - θ))` is `2π`-periodic; `Function.Periodic.intervalIntegral_add_eq` and
  `intervalIntegral.integral_comp_sub_right` reduce to `op_besI0_integral`.
* `op_ell2_eq`: `(√(λu)/2)^{2k} = (λu/4)^k` (`pow_mul`, `Real.sq_sqrt (mul_nonneg hλ hu)`), `tsum_congr`.
* `op_besI0_ge_one`: first term is `1`, all terms `≥ 0` (`le_tsum`/`Summable.le_tsum` at `k = 0`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_besI0_summable (x : ℝ) :
    Summable (fun k : ℕ => (x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) := by
  have h := Real.summable_pow_div_factorial ((x / 2) ^ 2)
  refine Summable.of_norm_bounded h (fun k => ?_)
  have hk : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero
  have hpos : (0 : ℝ) < k.factorial := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) ^ 2),
    pow_mul, abs_pow, abs_of_nonneg (sq_nonneg _)]
  apply div_le_div_of_nonneg_left (by positivity) hpos
  nlinarith

private theorem opbessel_term (x : ℝ) (n : ℕ) :
    ∫ α in (0 : ℝ)..(2 * π), (x * Real.cos α) ^ n / (n.factorial : ℝ) =
      x ^ n / (n.factorial : ℝ) * ∫ α in (0 : ℝ)..(2 * π), Real.cos α ^ n := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext α; rw [mul_pow]; ring

theorem op_besI0_integral (x : ℝ) :
    ∫ α in (0 : ℝ)..(2 * π), Real.exp (x * Real.cos α) = 2 * π * besI0 x := by
  have hexp : ∀ α : ℝ, HasSum (fun n : ℕ => (x * Real.cos α) ^ n / (n.factorial : ℝ))
      (Real.exp (x * Real.cos α)) := by
    intro α
    have := NormedSpace.expSeries_div_hasSum_exp (x * Real.cos α)
    rwa [← Real.exp_eq_exp_ℝ] at this
  have hsum : HasSum (fun n : ℕ => ∫ α in (0 : ℝ)..(2 * π), (x * Real.cos α) ^ n / (n.factorial : ℝ))
      (∫ α in (0 : ℝ)..(2 * π), Real.exp (x * Real.cos α)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => |x| ^ n / (n.factorial : ℝ)) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (by fun_prop : Continuous fun α : ℝ => (x * Real.cos α) ^ n / (n.factorial : ℝ)).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall (fun t _ => ?_)
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, Nat.abs_cast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      calc |x| * |Real.cos t| ≤ |x| * 1 := by
            apply mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg _)
        _ = |x| := mul_one _
    · exact Filter.Eventually.of_forall (fun t _ => Real.summable_pow_div_factorial |x|)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall (fun t _ => hexp t)
  have hodd : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k) →
      (∫ α in (0 : ℝ)..(2 * π), (x * Real.cos α) ^ n / (n.factorial : ℝ)) = 0 := by
    intro n hn
    have : ∃ k, n = 2 * k + 1 := by
      rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
      · exact absurd ⟨k, hk.symm⟩ hn
      · exact ⟨k, hk⟩
    obtain ⟨k, rfl⟩ := this
    rw [opbessel_term, op_integral_cos_pow_odd, mul_zero]
  have hev := ((Function.Injective.hasSum_iff (g := fun k : ℕ => 2 * k)
    (fun a b h => by simpa using h) hodd).mpr hsum)
  have hterm : ∀ k : ℕ, (∫ α in (0 : ℝ)..(2 * π), (x * Real.cos α) ^ (2 * k) / ((2 * k).factorial : ℝ)) =
      2 * π * ((x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) := by
    intro k
    rw [opbessel_term, op_integral_cos_pow_even]
    have hC := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at hC
    have hC' : ((2 * k).choose k : ℝ) * ((k.factorial : ℝ)) * (k.factorial : ℝ) = ((2 * k).factorial : ℝ) := by
      exact_mod_cast hC
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have h3 : (((2 * k).choose k : ℕ) : ℝ) ≠ 0 := by
      have := Nat.choose_pos (show k ≤ 2 * k by omega)
      positivity
    rw [div_pow, ← hC']
    field_simp
    rw [pow_mul, pow_mul]
    ring
  have h2 := ((op_besI0_summable x).hasSum.mul_left (2 * π))
  have h3 : HasSum (fun k : ℕ => 2 * π * ((x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)))
      (∫ α in (0 : ℝ)..(2 * π), Real.exp (x * Real.cos α)) := by
    have hf : (fun k : ℕ => 2 * π * ((x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2))) =
        ((fun n : ℕ => ∫ α in (0 : ℝ)..(2 * π), (x * Real.cos α) ^ n / (n.factorial : ℝ)) ∘
          fun k : ℕ => 2 * k) := funext fun k => (hterm k).symm
    rw [hf]; exact hev
  rw [h3.unique h2]; rfl

theorem op_besI0_integral_shift (x θ : ℝ) :
    ∫ α in (0 : ℝ)..(2 * π), Real.exp (x * Real.cos (α - θ)) = 2 * π * besI0 x := by
  have hper : Function.Periodic (fun u : ℝ => Real.exp (x * Real.cos u)) (2 * π) := by
    intro u
    simp [Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => Real.exp (x * Real.cos u)) θ,
    zero_sub, show 2 * π - θ = -θ + 2 * π by ring, hper.intervalIntegral_add_eq (-θ) 0, zero_add]
  · exact op_besI0_integral x

theorem op_ell2_eq {lam u : ℝ} (hlam : 0 ≤ lam) (hu : 0 ≤ u) :
    ell2 lam u = Real.exp (-lam / 2) * besI0 (Real.sqrt (lam * u)) := by
  unfold ell2 besI0
  congr 1
  refine tsum_congr (fun k => ?_)
  rw [pow_mul (_ / 2), div_pow (Real.sqrt _), Real.sq_sqrt (mul_nonneg hlam hu)]
  norm_num

theorem op_besI0_ge_one (x : ℝ) : 1 ≤ besI0 x := by
  unfold besI0
  have hnn : ∀ k : ℕ, 0 ≤ (x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2) := fun k => by
    rw [pow_mul]; positivity
  have := (op_besI0_summable x).le_tsum 0 (fun k _ => hnn k)
  simpa using this

end GwPaper.Op
