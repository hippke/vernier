-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmDefs
import GwPaper.NvMain

/-!
# Tm: final numeric leaves (Nmin, the θ conditions and the three node-work numbers)

All checked at 50 digits:
Nmin = 5.48594389…e7; D = 100: bound 2.36889e9 (claimed 2.3e9); D = 135: 8.34968e10 (claimed 8.2e10);
floor: 4.88194e7 (claimed 4.87e7); e^{8.9} = 7332 ≤ 1.4e-4 Nmin = 7680; e^{8.6} = 5432 ≤ 1.1e-4 Nmin = 6034;
e^{1e-6} ≤ 2e-8 Nmin = 1.097.

Proof plan.
* `Nmin_bounds`: unfold `Nmin`, `cellsReal`, `VOLc`, `TAUs`, `Tobs`, `Ppoly`; `Real.pi_gt_d6`, `Real.pi_lt_d6` for π³;
  √(1728/40824000) between two rationals by squaring (`Real.le_sqrt`, `Real.sqrt_le'`); `norm_num`. Relative
  precision needed: 2e-5 (floor) — π to 3e-7 suffices.
* θ leaves: `Real.exp_le_exp`-free route: `Real.exp_bound`-type upper bounds (`Real.exp_one_lt_d9` and
  `Real.exp_add`, e.g. e^{8.9} = (e^1)^8 · e^{0.9}, e^{0.9} ≤ 2.46 by `Real.exp_bound'`/Taylor) and `Nmin_bounds`.
* final leaves: lower bounds of `exp(-x)` (`Real.add_one_le_exp` gives e^{-x} ≥ 1 − x, too weak for x = 4.9; use
  `exp(-x) = 1/exp(x)` with an upper bound of `exp x`), upper bounds of `exp(-y0)`, `exp(-50) ≤ 1e-20`, `Real.sqrt`
  of rationals (`Real.sqrt_le_sqrt`, `Real.sqrt_le_left`), `Nmin_bounds`; then `nlinarith`/`norm_num`.
-/

open scoped Real

noncomputable section

namespace GwPaper.Tm

open GwPaper.Nv GwPaper.Nv.NvExpr

/-- Expression of `Nmin`. -/
private def nminE : NvExpr :=
  .mul (.mul (.mul (.div (.mul (.div (.rat 5 1) (.npow (.mul (.mul (.rat 330 1) (.rat 36525 100)) (.rat 86400 1)) 3))
    (.rat (1500 ^ 3 - 20 ^ 3) 1)) (.rat 3 1)) (.npow .pi 3)) (.npow (.div (.rat 31536000 1) (.rat 512 1)) 6))
    (.sqrt (.rat 1728 40824000))

private lemma nminE_eval : nminE.eval = Nmin := by
  simp only [nminE, NvExpr.eval, Nmin, cellsReal, VOLc, TAUs, Tobs, Ppoly]
  norm_num

theorem Nmin_bounds : (5.4859e7 : ℝ) ≤ Nmin ∧ Nmin ≤ 5.486e7 := by
  rw [← nminE_eval]
  have h1 := nv_ge (p := 128) (e := nminE) (n := 54859000) (d := 1) (by decide +kernel)
  have h2 := nv_le (p := 128) (e := nminE) (n := 54860000) (d := 1) (by decide +kernel)
  constructor
  · norm_num at h1 ⊢; linarith
  · norm_num at h2 ⊢; linarith

theorem one_lt_Nmin : (1 : ℝ) < Nmin := by
  have := Nmin_bounds.1
  linarith

theorem theta_d100 : Real.exp (4.9 + 4) ≤ 1.4e-4 * Nmin := by
  have h := nv_le (p := 64) (e := .exp (.rat 89 10)) (n := 7680) (d := 1) (by decide +kernel)
  have hN := Nmin_bounds.1
  simp only [NvExpr.eval] at h
  norm_num at h ⊢
  linarith

theorem theta_d135 : Real.exp (4.6 + 4) ≤ 1.1e-4 * Nmin := by
  have h := nv_le (p := 64) (e := .exp (.rat 86 10)) (n := 6030) (d := 1) (by decide +kernel)
  have hN := Nmin_bounds.1
  simp only [NvExpr.eval] at h
  norm_num at h ⊢
  linarith

theorem theta_floor : Real.exp (1e-6 + 0) ≤ 2e-8 * Nmin := by
  have h := nv_le (p := 64) (e := .exp (.rat 1 1000000)) (n := 10001) (d := 10000) (by decide +kernel)
  have hN := Nmin_bounds.1
  simp only [NvExpr.eval] at h
  norm_num at h ⊢
  linarith

/-- Expression of the bracket of `final_d100`, `final_d135`, `final_floor`. -/
private def finE (_a _nn : ℤ) (_dd : ℕ) (frac : NvExpr) (er sq : NvExpr) (ex4 : NvExpr) : NvExpr :=
  .sub (.sub (.sub (.sub (.rat 1 1) frac) (.rat 1 100)) er) (.add (.mul er ex4) (.div sq (.rat 2 1)))

theorem final_d100 :
    (2.3e9 : ℝ) ≤ (1 - (1 - 0.9) / (1 / 5) - 0.01 - Real.exp (-1.4) -
        (Real.exp (-1.4) * Real.exp (-(1 * 4)) + Real.sqrt (2 * 1.4e-4) / 2)) * 1.38e12 * Real.exp (-4.9) := by
  have h := nv_ge (p := 64)
    (e := .mul (.mul (finE 0 0 1 (.div (.sub (.rat 1 1) (.rat 9 10)) (.div (.rat 1 1) (.rat 5 1)))
      (.exp (.rat (-14) 10)) (.sqrt (.mul (.rat 2 1) (.rat 14 100000))) (.exp (.neg (.mul (.rat 1 1) (.rat 4 1)))))
      (.rat 1380000000000 1)) (.exp (.rat (-49) 10))) (n := 2300000000) (d := 1) (by decide +kernel)
  simp only [finE, NvExpr.eval] at h
  norm_num at h ⊢
  linarith

theorem final_d135 :
    (8.2e10 : ℝ) ≤ (1 - (1 - 0.9) / (1 / 5) - 0.01 - Real.exp (-1.35) -
        (Real.exp (-1.35) * Real.exp (-(1 * 4)) + Real.sqrt (2 * 1.1e-4) / 2)) * 3.8e13 * Real.exp (-4.6) := by
  have h := nv_ge (p := 64)
    (e := .mul (.mul (finE 0 0 1 (.div (.sub (.rat 1 1) (.rat 9 10)) (.div (.rat 1 1) (.rat 5 1)))
      (.exp (.rat (-135) 100)) (.sqrt (.mul (.rat 2 1) (.rat 11 100000))) (.exp (.neg (.mul (.rat 1 1) (.rat 4 1)))))
      (.rat 38000000000000 1)) (.exp (.rat (-46) 10))) (n := 82000000000) (d := 1) (by decide +kernel)
  simp only [finE, NvExpr.eval] at h
  norm_num at h ⊢
  linarith

theorem final_floor :
    (4.87e7 : ℝ) ≤ (1 - (1 - 0.9) / 1 - 0.01 - Real.exp (-50) -
        (Real.exp (-50) * Real.exp (-(1 * 0)) + Real.sqrt (2 * 2e-8) / 2)) * Nmin * Real.exp (-1e-6) := by
  have h := nv_ge (p := 128)
    (e := .mul (.mul (finE 0 0 1 (.div (.sub (.rat 1 1) (.rat 9 10)) (.rat 1 1))
      (.exp (.rat (-50) 1)) (.sqrt (.mul (.rat 2 1) (.rat 2 100000000))) (.exp (.neg (.mul (.rat 1 1) (.rat 0 1)))))
      (.rat 54859000 1)) (.exp (.rat (-1) 1000000))) (n := 48700000) (d := 1) (by decide +kernel)
  have hN := Nmin_bounds.1
  have hE : 0 < Real.exp (-1e-6) := Real.exp_pos _
  simp only [finE, NvExpr.eval] at h
  norm_num at h hE ⊢
  generalize (89 / 100 - Real.exp (-50) - (Real.exp (-50) + 1 / 10000)) = B at h ⊢
  generalize Real.exp (-(1 / 1000000)) = E at h hE ⊢
  have hBE : 0 ≤ B * E := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hN hBE]

end GwPaper.Tm
