-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDefs
import GwPaper.NvMain

/-!
# CkNumPhi (numeric leaf): `L_k ≤ Φ(k/4)`, `k = 0..16`

Values (`L_k` = exact CDF rounded down at `1e-5`, minus `1e-5`; checked with mpmath `ncdf` at 50
digits there). `k = 0`: `Φ(0) = 1/2` (symmetry).

## Plan
* Through the toolkit `GwPaper.Nv*` (normal CDF / chi-square(1) survival `P(N² > y²) = 2(1 - Φ(y))`), or directly:
  `Φ(y) = 1/2 + ∫_0^y φ` with a lower Riemann sum of the decreasing density `φ` on `[0, y]` with step `1/400`
  (error `≤ φ(0) y/800 < 2·10⁻³`... too coarse for `1e-5`: use the trapezoid rule on the concave part `[0, 1]` and
  monotone lower sums with `exp` lower bounds (`Real.exp_bound`/Taylor) and `√(2π) ≤ 2.5066283`, in a kernel check
  with a soundness lemma (pattern GwQ5/Sound.lean). Margin per entry ≥ 1e-5.
Expected 100-250 lines (split into two files if a kernel check is used).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

open GwPaper.Nv GwPaper.Nv.NvExpr

private theorem ckphi_cell (a h : ℝ) (hh : 0 ≤ h) :
    h * (1 - h^2/24) * gaussianPDFReal 0 1 (a + h/2) ≤ Phi (a+h) - Phi a := by
  rw [Phi_sub (by linarith)]
  set m := a + h/2 with hm
  have hc : ∀ x, gaussianPDFReal 0 1 x = (Real.sqrt (2*π))⁻¹ * Real.exp (-(x^2)/2) := by
    intro x; simp [gaussianPDFReal]
  set c := (Real.sqrt (2*π))⁻¹ with hcdef
  have hc0 : 0 ≤ c := by positivity
  have key : ∀ x, gaussianPDFReal 0 1 m * (1 - (x^2 - m^2)/2) ≤ gaussianPDFReal 0 1 x := by
    intro x
    rw [hc, hc]
    have : Real.exp (-(x^2)/2) = Real.exp (-(m^2)/2) * Real.exp (-(x^2-m^2)/2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    have h1 := Real.add_one_le_exp (-(x^2-m^2)/2)
    have h2 : 0 ≤ c * Real.exp (-(m^2)/2) := by positivity
    calc c * Real.exp (-(m^2)/2) * (1 - (x^2-m^2)/2) = (c * Real.exp (-(m^2)/2)) * (-(x^2-m^2)/2 + 1) := by ring
      _ ≤ (c * Real.exp (-(m^2)/2)) * Real.exp (-(x^2-m^2)/2) := by gcongr
      _ = _ := by ring
  have hint : IntervalIntegrable (gaussianPDFReal 0 1) volume a (a+h) :=
    (by unfold gaussianPDFReal; fun_prop : Continuous (gaussianPDFReal 0 1)).intervalIntegrable _ _
  have hp : IntervalIntegrable (fun x : ℝ => gaussianPDFReal 0 1 m * (1 - (x^2 - m^2)/2)) volume a (a+h) :=
    (by fun_prop : Continuous fun x : ℝ => gaussianPDFReal 0 1 m * (1 - (x^2 - m^2)/2)).intervalIntegrable _ _
  have := intervalIntegral.integral_mono_on (by linarith) hp hint (fun x _ => key x)
  refine le_trans (le_of_eq ?_) this
  have e : ∫ x in a..a+h, gaussianPDFReal 0 1 m * (1 - (x^2 - m^2)/2) =
      gaussianPDFReal 0 1 m * ∫ x in a..a+h, (1 - (x^2 - m^2)/2) := by
    rw [intervalIntegral.integral_const_mul]
  rw [e]
  have e2 : ∫ x in a..a+h, (1 - (x^2 - m^2)/2) = h*(1-h^2/24) := by
    rw [intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by simp)]
    simp [integral_pow, hm]
    ring
  rw [e2]; ring

private theorem ckphi_sum_lb (h : ℝ) (hh : 0 ≤ h) (N : ℕ) :
    1/2 + h * (1 - h^2/24) * ∑ i ∈ Finset.range N, gaussianPDFReal 0 1 (((i:ℝ) + 1/2) * h) ≤ Phi (N * h) := by
  induction N with
  | zero => simp [Phi_zero]
  | succ n ih =>
    have := ckphi_cell (n * h) h hh
    rw [Finset.sum_range_succ, mul_add]
    have e1 : (n:ℝ) * h + h / 2 = ((n:ℝ) + 1/2) * h := by ring
    rw [e1] at this
    have e2 : (((n+1:ℕ):ℝ)) * h = n * h + h := by push_cast; ring
    rw [e2]
    linarith

private theorem ckphi_chk_eval (N : ℕ) :
    (NvExpr.add (.rat 1 2) (.mul (.rat 153599 12288000)
      (sumE (fun i => gaussPdfE (.rat (2 * (i : ℤ) + 1) 160)) N))).eval =
    1/2 + (1/80) * (1 - (1/80:ℝ)^2/24) *
      ∑ i ∈ Finset.range N, gaussianPDFReal 0 1 (((i:ℝ) + 1/2) * (1/80)) := by
  have e : ∀ i : ℕ, (((2 * (i : ℤ) + 1 : ℤ) : ℝ) / ((160 : ℕ) : ℝ)) = ((i : ℝ) + 1/2) * (1/80) := by
    intro i; push_cast; ring
  simp only [NvExpr.eval, eval_sumE, eval_gaussPdfE, e]
  norm_num

/-- checker: lower bound of `Phi (k/4)` by the midpoint sum with 20 cells per quarter -/
private theorem ckphi_chk (k : ℕ) (n : ℤ) (d : ℕ)
    (hc : checkGe 64 (.add (.rat 1 2) (.mul (.rat 153599 12288000)
      (sumE (fun i => gaussPdfE (.rat (2 * (i : ℤ) + 1) 160)) (20 * k)))) n d = true) :
    (n : ℝ) / d ≤ Phi ((k : ℝ) / 4) := by
  have h := ge_of_checkGe hc
  rw [ckphi_chk_eval] at h
  refine le_trans h (le_trans (ckphi_sum_lb (1/80) (by norm_num) (20 * k)) (le_of_eq ?_))
  congr 1
  push_cast; ring

set_option maxHeartbeats 4000000 in
theorem ck_num_phi : ∀ k < 17, ((ckL k : ℚ) : ℝ) ≤ (gaussianReal 0 1).real (Iic ((ckY k : ℚ) : ℝ)) := by
  intro k hk
  rw [← Phi_eq_real]
  have hy : ((ckY k : ℚ) : ℝ) = (k : ℝ) / 4 := by simp [ckY]
  rw [hy]
  interval_cases k
  · have h := ckphi_chk 0 1 2 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 1 59869 100000 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 2 13829 20000 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 3 9667 12500 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 4 84133 100000 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 5 44717 50000 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 6 46659 50000 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 7 95993 100000 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 8 97723 100000 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 9 12347 12500 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 10 49689 50000 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 11 99701 100000 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 12 12483 12500 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 13 99941 100000 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 14 3999 4000 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 15 9999 10000 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h
  · have h := ckphi_chk 16 19999 20000 (by decide +kernel)
    simp only [ckL, ckLtab]
    norm_num at h ⊢
    exact h

end GwPaper.Cr
