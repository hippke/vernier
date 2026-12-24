-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmQuad

/-!
# PmGenPos: the coherent metric is positive definite, any `s`

Source: paper Sect. 6.2 (polynomial phase with `s` frequency derivatives); needed so that `det G > 0` (the template count is
not degenerate). For `x ≠ 0` the phase `φ_x(t) = 2π Σ x_i t^(i+1)/(i+1)!` is a nonconstant polynomial (zero constant term,
some nonzero higher coefficient), so its variance over `[0, 1]` is positive.

Proof plan:
* `covOn_phase_pos`: by `PmQuad.covOn_self_eq` (with `a = 0 ≠ 1 = b`) it suffices that `∫_0^1 (φ_x(t) - m)² > 0`, `m = avg φ_x`.
  - Polynomial view: `φ_x(t) - m = (P.eval t)` with `P = Polynomial.C (-m) + Σ_i C(2π x_i/(i+1)!) * X^(i+1)`
    (`Polynomial.eval_finsetSum`, `PmPhase.phaseGrad_eq`). `P ≠ 0`: its coefficient of `X^(i+1)` is `2π x_i/(i+1)! ≠ 0`
    for an `i` with `x i ≠ 0` (`Polynomial.coeff_C`, `Polynomial.coeff_X_pow`, `Finset.sum_eq_single`).
  - A nonzero polynomial has finitely many roots (`Polynomial.finite_setOfPred_isRoot`), `Set.Ioo 0 1` is infinite
    (`Set.Ioo_infinite`), so some `t₀ ∈ (0,1)` has `P.eval t₀ ≠ 0`.
  - The integrand `(P.eval t)^2` is continuous, nonnegative and positive at `t₀`: `intervalIntegral.intervalIntegral_pos_of_pos_on`
    does not apply directly; use `intervalIntegral.integral_pos_iff_support_of_nonneg_ae'` or
    `MeasureTheory.integral_pos_iff_support_of_nonneg` with the open set `{t | P.eval t ≠ 0} ∩ Ioo 0 1` of positive measure
    (`IsOpen.measure_pos`, nonempty), or `Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`-style lemmas.
  - Divide by `1 - 0 = 1`.
* `posDef_Gcoh_one`: `Matrix.PosDef` = Hermitian (symmetry: `covOn` is symmetric, `mul_comm`) and
  `0 < star x ⬝ᵥ (G *ᵥ x)` for `x ≠ 0` (`star x = x` over `ℝ`; `PmQuad.quad_metricOn`; `covOn_phase_pos`).
* `det_Gcoh_one_pos`: `Matrix.PosDef.det_pos`.

Helper lemmas: `private` or prefix `pmPos_`.
-/

open Real MeasureTheory Matrix

noncomputable section

namespace GwPaper.Pm

private theorem pmPos_poly (s : ℕ) (x : Fin (s + 1) → ℝ) (m : ℝ) :
    ∃ Q : Polynomial ℝ, (∀ t, phase s 0 x t - m = Q.eval t) ∧ (x ≠ 0 → Q ≠ 0) := by
  refine ⟨∑ i : Fin (s + 1), Polynomial.C (2 * π * x i / ((i.val + 1).factorial : ℝ)) * Polynomial.X ^ (i.val + 1)
      - Polynomial.C m, ?_, ?_⟩
  · intro t
    have hp : phase s 0 x t = ∑ i : Fin (s + 1), x i * phaseGrad s 0 i t := phase_eq_sum_grad s 0 x t
    rw [hp]
    simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, phaseGrad_eq, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro hx
    obtain ⟨i0, hi0⟩ : ∃ i0, x i0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    intro hQ
    have h1 := congrArg (fun Q : Polynomial ℝ => Q.coeff (i0.val + 1)) hQ
    simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single i0] at h1
    · rw [if_pos rfl, if_neg (by omega), mul_one, sub_zero] at h1
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hi0)
        (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) h1
    · intro j _ hj
      have : ¬ (i0.val + 1 = j.val + 1) := fun h => hj (Fin.ext (by omega))
      rw [if_neg this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem covOn_phase_pos (s : ℕ) (x : Fin (s + 1) → ℝ) (hx : x ≠ 0) :
    0 < covOn 0 1 (phase s 0 x) (phase s 0 x) := by
  rw [covOn_self_eq 0 1 (by norm_num) _ (continuous_phase s 0 x)]
  obtain ⟨Q, hQ, hQ0⟩ := pmPos_poly s x (avg 0 1 (phase s 0 x))
  have hQ0 := hQ0 hx
  have hfun : (fun t => (phase s 0 x t - avg 0 1 (phase s 0 x)) ^ 2) = fun t => (Q.eval t) ^ 2 := by
    funext t; rw [hQ]
  have hav : avg 0 1 (fun t => (phase s 0 x t - avg 0 1 (phase s 0 x)) ^ 2) = ∫ t in (0:ℝ)..1, (Q.eval t) ^ 2 := by
    rw [show avg 0 1 (fun t => (phase s 0 x t - avg 0 1 (phase s 0 x)) ^ 2) = (∫ t in (0:ℝ)..1, (phase s 0 x t - avg 0 1 (phase s 0 x)) ^ 2) / (1 - 0) from rfl, sub_zero, div_one]
    exact intervalIntegral.integral_congr fun t _ => by simp only [hQ]
  rw [hav]
  have hc : Continuous (fun t => (Q.eval t) ^ 2) := (Polynomial.continuous Q).pow 2
  have hfin : {t : ℝ | Q.IsRoot t}.Finite := Polynomial.finite_setOfPred_isRoot hQ0
  obtain ⟨t0, ht0, hroot⟩ : ∃ t0 ∈ Set.Ioo (0 : ℝ) 1, t0 ∉ {t : ℝ | Q.IsRoot t} :=
    (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).exists_notMem_finite hfin
  have hne : Q.eval t0 ≠ 0 := hroot
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' (Filter.Eventually.of_forall fun t => sq_nonneg _)
    (hc.intervalIntegrable 0 1)]
  refine ⟨by norm_num, ?_⟩
  have hopen : IsOpen (Function.support (fun t => (Q.eval t) ^ 2) ∩ Set.Ioo (0 : ℝ) 1) :=
    hc.isOpen_support.inter isOpen_Ioo
  have hpos := hopen.measure_pos volume ⟨t0, by simpa [Function.mem_support] using hne, ht0⟩
  exact lt_of_lt_of_le hpos (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))

theorem posDef_Gcoh_one (s : ℕ) : (Gcoh s 1).PosDef := by
  have hsymm : (Gcoh s 1).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Gcoh, metricOn, star_trivial, covOn]
    rw [mul_comm]
    simp only [mul_comm (avg 0 1 (phaseGrad s 0 i))]
    simp [mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have h := quad_metricOn s 0 0 1 x
  have hpos := covOn_phase_pos s x hx
  rw [← h] at hpos
  simpa [Gcoh, star_trivial] using hpos

theorem det_Gcoh_one_pos (s : ℕ) : 0 < (Gcoh s 1).det := by
  exact (posDef_Gcoh_one s).det_pos

end GwPaper.Pm
