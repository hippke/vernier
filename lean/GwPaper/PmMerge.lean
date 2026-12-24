-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmPhase

/-!
# PmMerge: the coherent merge adds amplitudes; a matched signal doubles

Source: paper Sect. 3.1 ("A coherent merge adds the complex amplitudes of adjacent intervals,
Z_{I∪I'}(λ) = Z_I(λ) + Z_{I'}(λ), retaining phase so that signal amplitude doubles") and Fig. 2a caption.
The noise half (`√2`) is `PmNoise`.

Proof plan:
* `ampZ_merge`: `unfold ampZ; rw [intervalIntegral.integral_add_adjacent_intervals]`; integrability of `x · e^{-iφ}`:
  `IntervalIntegrable.mul_continuousOn` with `(Complex.continuous_exp.comp ...).continuousOn` (`PmPhase.continuous_phase`,
  `Complex.continuous_ofReal`).
* `ampZ_matched`: the integrand is `A · e^{iφ} e^{-iφ} = A` (`← Complex.exp_add`, `add_neg_cancel`, `Complex.exp_zero`, `mul_one`);
  `intervalIntegral.integral_const`, `smul_eq_mul`, `Complex.ofReal_sub`, `mul_comm`.
* `merge_matched_doubles`: `ampZ_matched` on both sides; `push_cast; ring`.

Helper lemmas: `private` or prefix `pmMerge_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

theorem ampZ_merge (x : ℝ → ℂ) (lam : Fin 3 → ℝ) (a b c : ℝ) (hab : IntervalIntegrable x volume a b)
    (hbc : IntervalIntegrable x volume b c) :
    ampZ x lam a c = ampZ x lam a b + ampZ x lam b c := by
  have hc : Continuous (fun t : ℝ => Complex.exp (-(Complex.I * (phase 2 0 lam t : ℂ)))) := by
    apply Complex.continuous_exp.comp
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_phase 2 0 lam))).neg
  have h1 : IntervalIntegrable (fun t => x t * Complex.exp (-(Complex.I * (phase 2 0 lam t : ℂ))))
      volume a b :=
    hab.mul_continuousOn hc.continuousOn
  have h2 : IntervalIntegrable (fun t => x t * Complex.exp (-(Complex.I * (phase 2 0 lam t : ℂ))))
      volume b c :=
    hbc.mul_continuousOn hc.continuousOn
  unfold ampZ
  exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

theorem ampZ_matched (A : ℂ) (lam : Fin 3 → ℝ) (a b : ℝ) :
    ampZ (fun t => A * Complex.exp (Complex.I * (phase 2 0 lam t : ℂ))) lam a b = A * ((b - a : ℝ) : ℂ) := by
  have h : ∀ t : ℝ, (A * Complex.exp (Complex.I * (phase 2 0 lam t : ℂ))) *
      Complex.exp (-(Complex.I * (phase 2 0 lam t : ℂ))) = A := by
    intro t
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  unfold ampZ
  simp only [h]
  rw [intervalIntegral.integral_const, Complex.real_smul, mul_comm]

theorem merge_matched_doubles (A : ℂ) (lam : Fin 3 → ℝ) (c ℓ : ℝ) :
    ampZ (fun t => A * Complex.exp (Complex.I * (phase 2 0 lam t : ℂ))) lam (c - ℓ) (c + ℓ) =
      2 * ampZ (fun t => A * Complex.exp (Complex.I * (phase 2 0 lam t : ℂ))) lam (c - ℓ) c := by
  rw [ampZ_matched, ampZ_matched]
  push_cast
  ring

end GwPaper.Pm
