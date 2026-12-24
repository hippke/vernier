-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmAvgPoly

/-!
# PmCohEntries: the coherent metric of the cubic phase over `[0, L]`

Source: paper Sect. 2.2. The coherent metric (covariance of `2π(t, t²/2, t³/6)` for `t` uniform on `[0, L]`) is
`π² [[L²/3, L³/6, L⁴/20], [L³/6, 4L⁴/45, L⁵/36], [L⁴/20, L⁵/36, L⁶/112]]` (checked with sympy).

Proof plan: `ext i j; fin_cases i <;> fin_cases j`; in each case `simp only [Gcoh, metricOn, covOn]`, rewrite the integrands
with `PmPhase.phaseGrad_eq` (`Nat.factorial`: `1! = 1, 2! = 2, 3! = 6`), turn products into single monomials
(`(2π t^a/a!) (2π t^b/b!) = (4π²/(a! b!)) t^(a+b)`, `funext; ring`), pull constants out with `PmAvgPoly.avg_const_mul`,
evaluate `avg 0 L (fun t => t^n)` with `PmAvgPoly.avg_sub_pow` (`t0 = 0`, `sub_zero`), then `field_simp; ring`.
Matrix literal entries: `Matrix.of_apply`, `Matrix.cons_val'`, `Matrix.cons_val_zero`, `Matrix.cons_val_one`, `Matrix.head_cons`.

Helper lemmas: `private` or prefix `pmCoh_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

theorem pmCoh_avg_pow (L : ℝ) (hL : 0 < L) (n : ℕ) : avg 0 L (fun t => t ^ n) = L ^ n / ((n : ℝ) + 1) := by
  have h := avg_sub_pow 0 L 0 n
  simp only [sub_zero] at h
  rw [h, zero_pow (Nat.succ_ne_zero n), sub_zero]
  field_simp
  ring

theorem pmCoh_cov (L : ℝ) (hL : 0 < L) (p q : ℕ) (c d : ℝ) :
    covOn 0 L (fun t => c * t ^ p) (fun t => d * t ^ q)
      = c * d * (L ^ (p + q) / ((p + q : ℕ) + 1) - L ^ p / ((p : ℝ) + 1) * (L ^ q / ((q : ℝ) + 1))) := by
  unfold covOn
  have h1 : (fun t : ℝ => (c * t ^ p) * (d * t ^ q)) = fun t => (c * d) * t ^ (p + q) :=
    funext fun t => by ring
  rw [h1, avg_const_mul, avg_const_mul, avg_const_mul, pmCoh_avg_pow L hL, pmCoh_avg_pow L hL, pmCoh_avg_pow L hL]
  ring

theorem Gcoh_two (L : ℝ) (hL : 0 < L) :
    Gcoh 2 L = !![π ^ 2 * L ^ 2 / 3, π ^ 2 * L ^ 3 / 6, π ^ 2 * L ^ 4 / 20;
                  π ^ 2 * L ^ 3 / 6, 4 * π ^ 2 * L ^ 4 / 45, π ^ 2 * L ^ 5 / 36;
                  π ^ 2 * L ^ 4 / 20, π ^ 2 * L ^ 5 / 36, π ^ 2 * L ^ 6 / 112] := by
  have hg : ∀ i : Fin 3, phaseGrad 2 0 i = fun t => (2 * π / ((i.val + 1).factorial : ℝ)) * t ^ (i.val + 1) := by
    intro i
    funext t
    simp only [phaseGrad_eq, sub_zero]
    ring
  ext i j
  rw [show Gcoh 2 L i j = covOn 0 L (phaseGrad 2 0 i) (phaseGrad 2 0 j) from rfl, hg i, hg j, pmCoh_cov L hL]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.of_apply, Nat.factorial] <;> field_simp <;> ring

end GwPaper.Pm
