-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmDefs

/-!
# Tm: I₀(lam) ≤ exp(lam²/4)

`circAvg lam = (2π)⁻¹ ∫₀^{2π} exp(lam cos θ) dθ ≤ exp(lam²/4)` for every real `lam`, and `circAvg lam > 0`.

Proof plan (about 200 lines; the hardest analytic leaf of the group).
1. Symmetry θ ↦ θ + π (periodicity, `Real.cos_add_pi`): ∫ exp(lam cos θ) = ∫ exp(−lam cos θ), so
   circAvg lam = (2π)⁻¹ ∫₀^{2π} cosh(lam cos θ) dθ.
2. Even moments: ∫₀^{2π} cos θ ^ (2k) dθ = 2π · C(2k, k) / 4^k. From Mathlib's reduction formula `integral_cos_pow`
   (∫₀^π cos^(n+2) = (n+1)/(n+2) ∫₀^π cos^n), induction on k, plus ∫₀^{2π} = 2 ∫₀^π (periodicity/symmetry). Only the
   inequality ∫₀^{2π} cos^(2k) ≤ 2π · (2k)! / (4^k k! k!) is needed.
3. cosh(x) = ∑ x^(2k)/(2k)! (`Real.cosh_eq_tsum` / `Real.hasSum_cosh`); exchange sum and integral for nonnegative
   terms (`integral_tsum` with summable integrals, or monotone convergence on partial sums:
   `intervalIntegral.integral_finset_sum` and a limit argument), giving
   circAvg lam = ∑ lam^(2k) / (2k)! · C(2k,k)/4^k = ∑ (lam²/4)^k / (k!)².
4. (k!)² ≥ k! gives ≤ ∑ (lam²/4)^k / k! = exp(lam²/4) (`Real.exp_eq_tsum`/`NormedSpace.exp_eq_tsum`).
   Alternative to 3-4 that avoids the exchange: bound every partial sum and use
   `cosh x ≤ ∑_{k ≤ K} x^(2k)/(2k)! + remainder` with `Real.exp_bound`, letting K → ∞.
* `circAvg_pos`: integral of a positive continuous function over [0, 2π].
-/

open MeasureTheory
open scoped Real Nat

noncomputable section

namespace GwPaper.Tm

private def cI (n : ℕ) : ℝ := ∫ θ in (0:ℝ)..2*π, Real.cos θ ^ n

private lemma cI_rec (n : ℕ) : cI (n+2) = (n+1)/(n+2) * cI n := by
  unfold cI
  rw [integral_cos_pow]
  simp [Real.sin_two_pi]

private lemma cI_odd (k : ℕ) : cI (2*k+1) = 0 := by
  induction k with
  | zero => simp [cI, integral_cos, Real.sin_two_pi]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by ring, cI_rec, ih, mul_zero]

private lemma cI_even (k : ℕ) : cI (2*k) = 2*π * (2*k)! / (4^k * (k ! : ℝ)^2) := by
  induction k with
  | zero => simp [cI]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by ring, cI_rec, ih, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    field_simp
    ring

private lemma exp_hasSum (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n !) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

theorem circAvg_pos (lam : ℝ) : 0 < circAvg lam := by
  unfold circAvg
  apply mul_pos (by positivity)
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (by fun_prop : Continuous fun θ => Real.exp (lam * Real.cos θ)).intervalIntegrable _ _
  · intro x _; positivity
  · positivity

private lemma hasSum_int (lam : ℝ) :
    HasSum (fun n : ℕ => lam ^ n / n ! * cI n) (∫ θ in (0:ℝ)..2*π, Real.exp (lam * Real.cos θ)) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
    (a := 0) (b := 2*π)
    (F := fun (n : ℕ) θ => (lam * Real.cos θ) ^ n / n !) (f := fun θ => Real.exp (lam * Real.cos θ))
    (fun n _ => |lam| ^ n / n !) ?_ ?_ ?_ ?_ ?_
  · convert h using 1
    funext n
    unfold cI
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext θ; rw [mul_pow]; ring
  · intro n; exact (by fun_prop : Continuous fun θ => (lam * Real.cos θ) ^ n / n !).aestronglyMeasurable
  · intro n
    refine Filter.Eventually.of_forall (fun θ _ => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, Nat.abs_cast]
    gcongr
    calc |lam| * |Real.cos θ| ≤ |lam| * 1 := by gcongr; exact Real.abs_cos_le_one θ
      _ = |lam| := mul_one _
  · exact Filter.Eventually.of_forall (fun θ _ => (exp_hasSum |lam|).summable)
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun θ _ => exp_hasSum _)

theorem circAvg_le_exp_sq (lam : ℝ) : circAvg lam ≤ Real.exp (lam ^ 2 / 4) := by
  set g : ℕ → ℝ := fun n => if Even n then 2*π * ((lam^2/4) ^ (n/2) / (n/2) !) else 0 with hg
  have hgs : HasSum g (2*π * Real.exp (lam ^ 2 / 4)) := by
    have hinj : Function.Injective (fun k : ℕ => 2*k) := fun a b h => by simpa using h
    rw [← hinj.hasSum_iff]
    · convert (exp_hasSum (lam^2/4)).mul_left (2*π) using 1
      funext k
      simp [hg, Function.comp]
    · intro n hn
      simp only [hg]
      rw [ite_eq_right_iff]
      rintro ⟨k, rfl⟩
      exact absurd ⟨k, by ring⟩ hn
  have hle := hasSum_le (fun n => ?_) (hasSum_int lam) hgs
  · unfold circAvg
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hle
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp only [hg, even_two_mul, ite_true, cI_even]
      rw [Nat.mul_div_cancel_left k two_pos, div_pow, pow_mul]
      have h1 : (0:ℝ) < (2*k)! := by positivity
      have h2 : (0:ℝ) < k ! := by positivity
      have h3 : (1:ℝ) ≤ k ! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [show lam ^ 2 = (lam^2) by rfl]
      have hl : 0 ≤ (lam^2) ^ k := by positivity
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h3 hl]
    · simp [hg, cI_odd]

end GwPaper.Tm
