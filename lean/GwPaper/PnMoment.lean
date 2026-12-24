-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnMom1

/-!
# PnMoment: first and second moments of `flipDens a` under `gaussPi k`

Statements.
* `pn_flipDens_nonneg`, `pn_measurable_flipDens`.
* `pn_integrable_flipDens`, `pn_integrable_flipDens_sq`.
* `pn_integral_flipDens`: `∫ flipDens a d gaussPi = 1`.
* `pn_integral_flipDens_sq`: `∫ (flipDens a)² d gaussPi = Π_j cosh(a_j²)`.

Proof plan. `flipDens a y = Π_j h (a j) (y j)` with `h b t = cosh(b t) e^{-b²/2}` (definitional; `unfold flipDens`), and
`(flipDens a y)² = Π_j (h (a j) (y j))²` (`Finset.prod_pow`).
* nonneg: `Finset.prod_nonneg` with `Real.cosh_pos`/`(Real.cosh_pos _).le` and `Real.exp_nonneg`; measurable: `unfold flipDens;
  fun_prop` (or `Finset.measurable_prod` + `Real.measurable_cosh`, `measurable_pi_apply`).
* integrable: `unfold gaussPi`; `MeasureTheory.Integrable.fintype_prod (f := fun j t => h (a j) t)` with
  `PnMom1.pn_integrable_flipFactor (a j)` (resp. `_sq`).
* integrals: `MeasureTheory.integral_fintype_prod_eq_prod (fun j t => h (a j) t)` (`∫ Π_i f i (x i) ∂Measure.pi μ = Π_i ∫ f i ∂μ i`),
  then `PnMom1.pn_integral_flipFactor` (product of ones: `Finset.prod_const_one`) resp. `PnMom1.pn_integral_flipFactor_sq`.

Helper lemmas: `private` or prefix `pnMoment_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

private theorem pnMoment_sq {k : ℕ} (a y : Fin k → ℝ) :
    flipDens a y ^ 2 = ∏ j, (Real.cosh (a j * y j) * Real.exp (-(a j) ^ 2 / 2)) ^ 2 := by
  unfold flipDens
  rw [← Finset.prod_pow]

theorem pn_flipDens_nonneg {k : ℕ} (a y : Fin k → ℝ) : 0 ≤ flipDens a y := by
  unfold flipDens
  exact Finset.prod_nonneg fun j _ => mul_nonneg (Real.cosh_pos _).le (Real.exp_nonneg _)

theorem pn_measurable_flipDens {k : ℕ} (a : Fin k → ℝ) : Measurable (flipDens a) := by
  unfold flipDens
  fun_prop

theorem pn_integrable_flipDens {k : ℕ} (a : Fin k → ℝ) : Integrable (flipDens a) (gaussPi k) := by
  unfold gaussPi flipDens
  exact Integrable.fintype_prod (f := fun j t => Real.cosh (a j * t) * Real.exp (-(a j) ^ 2 / 2))
    (μ := fun _ => gaussianReal 0 1) fun j => pn_integrable_flipFactor (a j)

theorem pn_integrable_flipDens_sq {k : ℕ} (a : Fin k → ℝ) :
    Integrable (fun y => flipDens a y ^ 2) (gaussPi k) := by
  simp_rw [pnMoment_sq]
  unfold gaussPi
  exact Integrable.fintype_prod
    (f := fun j t => (Real.cosh (a j * t) * Real.exp (-(a j) ^ 2 / 2)) ^ 2)
    (μ := fun _ => gaussianReal 0 1) fun j => pn_integrable_flipFactor_sq (a j)

theorem pn_integral_flipDens {k : ℕ} (a : Fin k → ℝ) : ∫ y, flipDens a y ∂(gaussPi k) = 1 := by
  unfold gaussPi flipDens
  rw [integral_fintype_prod_eq_prod (f := fun j t => Real.cosh (a j * t) * Real.exp (-(a j) ^ 2 / 2))
    (μ := fun _ => gaussianReal 0 1)]
  simp_rw [pn_integral_flipFactor]
  simp

theorem pn_integral_flipDens_sq {k : ℕ} (a : Fin k → ℝ) :
    ∫ y, flipDens a y ^ 2 ∂(gaussPi k) = ∏ j, Real.cosh (a j ^ 2) := by
  simp_rw [pnMoment_sq]
  unfold gaussPi
  rw [integral_fintype_prod_eq_prod
    (f := fun j t => (Real.cosh (a j * t) * Real.exp (-(a j) ^ 2 / 2)) ^ 2)
    (μ := fun _ => gaussianReal 0 1)]
  simp_rw [pn_integral_flipFactor_sq]

end GwPaper.Pm
