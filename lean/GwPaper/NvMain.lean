-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvCheck
import GwPaper.NvBuild
import GwPaper.NvOrient
import GwPaper.NvLipschitz
import GwPaper.NvGaussBracket

/-!
# Nv: interface of the verified numeric toolkit

## How to prove a numeric leaf `lhs ≤ rhs` (plain real inequality)
1. Write `lhs` and `rhs` as `NvExpr` terms (constructors `rat n d`, `pi`, `add`, `sub`, `mul`, `div`, `neg`,
   `npow e k`, `exp`, `log`, `sqrt`, `rpow` (base `> 0`), `qtail`/`bnd`/`ubnd` (noncentral chi-square tail
   at rational arguments); builders `sumE`, `sumFromE`, `natE`, `chiSfE`, `poisWE`, `gaussPdfE`).
2. `have h := nv_leE (p := 128) (e₁ := …) (e₂ := …) (by decide +kernel)` (or `nv_le`, `nv_ge`, `nv_lt`, `nv_gt`
   against a rational `n/d`). `p` is the fixed-point precision (`2^-p` absolute): `p = 64` for numbers of
   moderate size, `p = 128` for `exp(-60)`-size numbers (`1e-26 ≈ 2^-86`), `p = 256` or more for Poisson
   weights `e^{-μ}` with `μ ≳ 60` (the `qtail` node needs `e^{-λ/2}` and `e^{-t/2}` well above `2^-p`).
3. `simp only [NvExpr.eval] at h` (plus `eval_sumE`, `eval_gaussPdfE`, … for builders), then `norm_num at h ⊢`
   and `exact h` / `linarith`. See `NvDemo.lean` for complete examples.
If the kernel reports `application type mismatch … decide (…) = true`, the check failed: either the inequality
is false, the margin is below the precision (raise `p`), or the evaluator hit a side condition (`log`/`rpow`
of an interval not `> 0`, division by an interval containing `0`, `rat n 0`): `#eval NvExpr.iv p e` shows the
enclosure.

## Kernel cost (measured, `NvDemo.lean`)
The seven demonstration checks (including 200 normal densities and a 150-term noncentral chi-square tail at
`p = 256`) compile in about 8 s above the import time, 0.5 GB above the import footprint. For thousands of
nodes, split the sum with `sumFromE` over several files and add the pieces (`Finset.sum_range_add`), as GwQ5
did; the specialised checkers `GwQ5.nodeValG`/`GwQ5.Bnd_lowerG` (lower bound of `Bnd J tThr λ`) and
`GwQ9.nodeU` (upper bound) remain available and are faster for 10^4-node orientation sums at `tThr`.

## Analytic brackets
Riemann sums for monotone integrands (`nv_riemann_*`), the midpoint rule for Lipschitz integrands
(`nv_midpoint`), orientation averages in the `ℝ≥0∞` form of GwQ1/GwQ9 (`nv_orient_*`), the noncentral
chi-square truncation bracket (`nv_qtail_trunc`), the normal law (`nv_Phi_*`).
-/

open Real Finset MeasureTheory Set GwQ1 ProbabilityTheory
open scoped ENNReal

namespace GwPaper.Nv

open NvExpr

/-! ## Checkers -/

/-- **Upper bound by a rational.** If `checkLe p e n d` evaluates to `true` (`by decide +kernel`), then
`e.eval ≤ n/d`.
Usage: `nv_le (p := 128) (e := .mul (.exp (.rat (-65) 2)) (.add (.rat 1 1) (.rat 65 2))) (n := 3) (d := 10^13) (by decide +kernel)`
proves `exp(-65/2)·(1 + 65/2) ≤ 3·10^-13` (after `simp only [NvExpr.eval]; norm_num`). -/
theorem nv_le {p : ℕ} {e : NvExpr} {n : ℤ} {d : ℕ} (h : checkLe p e n d = true) : e.eval ≤ (n : ℝ) / d :=
  le_of_checkLe h

/-- **Strict upper bound by a rational.** -/
theorem nv_lt {p : ℕ} {e : NvExpr} {n : ℤ} {d : ℕ} (h : checkLt p e n d = true) : e.eval < (n : ℝ) / d :=
  lt_of_checkLt h

/-- **Lower bound by a rational.**
Usage: `nv_ge (p := 64) (e := .log (.rat 3 1)) (n := 1098) (d := 1000) (by decide +kernel)` gives `1.098 ≤ log 3`. -/
theorem nv_ge {p : ℕ} {e : NvExpr} {n : ℤ} {d : ℕ} (h : checkGe p e n d = true) : (n : ℝ) / d ≤ e.eval :=
  ge_of_checkGe h

/-- **Strict lower bound by a rational.** -/
theorem nv_gt {p : ℕ} {e : NvExpr} {n : ℤ} {d : ℕ} (h : checkGt p e n d = true) : (n : ℝ) / d < e.eval :=
  gt_of_checkGt h

/-- **Comparison of two expressions** `e₁ ≤ e₂` (upper end of `e₁` below lower end of `e₂`).
Usage: `nv_leE (p := 64) (e₁ := .mul (.rat 5 3) (.sqrt (.rat 21 1))) (e₂ := .rat 764 100) (by decide +kernel)`. -/
theorem nv_leE {p : ℕ} {e₁ e₂ : NvExpr} (h : checkLeE p e₁ e₂ = true) : e₁.eval ≤ e₂.eval :=
  le_of_checkLeE h

/-- **Strict comparison of two expressions.** -/
theorem nv_ltE {p : ℕ} {e₁ e₂ : NvExpr} (h : checkLtE p e₁ e₂ = true) : e₁.eval < e₂.eval :=
  lt_of_checkLtE h

/-- **Soundness of the evaluator**: every enclosure it returns contains the real value. -/
theorem nv_iv_sound (p : ℕ) (e : NvExpr) {I : Iv} (h : NvExpr.iv p e = some I) : Mem p I e.eval :=
  iv_sound p e h

/-! ## Builders -/

/-- `sumE f n` evaluates to `Σ_{i<n} (f i).eval`. -/
theorem nv_eval_sumE (f : ℕ → NvExpr) (n : ℕ) : (sumE f n).eval = ∑ i ∈ range n, (f i).eval :=
  eval_sumE f n

/-- `sumFromE f s n` evaluates to `Σ_{i<n} (f (s+i)).eval` (for splitting long sums over files). -/
theorem nv_eval_sumFromE (f : ℕ → NvExpr) (s n : ℕ) :
    (sumFromE f s n).eval = ∑ i ∈ range n, (f (s + i)).eval :=
  eval_sumFromE f s n

/-- `chiSfE n t` evaluates to the chi-square survival function with `2n+2` degrees of freedom,
`GwQ1.chiSf n t = e^{-t/2} Σ_{i ≤ n} (t/2)^i/i!` (`= P(χ²_{2n+2} > t)` for `t ≥ 0`, `GwQ1.chi2_Ioi`). -/
theorem nv_eval_chiSfE (n : ℕ) (t : NvExpr) : (chiSfE n t).eval = chiSf n t.eval :=
  eval_chiSfE n t

/-- `poisWE μ j` evaluates to the Poisson weight `GwQ1.poisW μ j = e^{-μ} μ^j/j!`. -/
theorem nv_eval_poisWE (μ : NvExpr) (j : ℕ) : (poisWE μ j).eval = poisW μ.eval j :=
  eval_poisWE μ j

/-- `gaussPdfE x` evaluates to the standard normal density. -/
theorem nv_eval_gaussPdfE (x : NvExpr) : (gaussPdfE x).eval = gaussianPDFReal 0 1 x.eval :=
  eval_gaussPdfE x

/-! ## Noncentral chi-square (4 degrees of freedom) -/

/-- **Truncation bracket** of the tail `Qtail t λ = P(ncx2_4(λ) > t)` (`GwQ1.ncx2_Ioi`):
`Σ_{j<J} p_j S_{j+1}(t) ≤ Bnd J t λ ≤ Qtail t λ ≤ UBnd J t λ = Σ_{j<J} p_j S_{j+1}(t) + 1 - Σ_{j<J} p_j`.
The `qtail`/`bnd`/`ubnd` nodes of `NvExpr` evaluate both ends with directed rounding. -/
theorem nv_qtail_trunc (J : ℕ) {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    ∑ j ∈ range J, poisW (lam / 2) j * chiSf (j + 1) t ≤ Bnd J t lam ∧ Bnd J t lam ≤ Qtail t lam ∧
      Qtail t lam ≤ GwQ9.UBnd J t lam ∧
      GwQ9.UBnd J t lam = ∑ j ∈ range J, poisW (lam / 2) j * chiSf (j + 1) t +
        (1 - ∑ j ∈ range J, poisW (lam / 2) j) :=
  ⟨trunc_le_Bnd J ht hlam, Bnd_le_Qtail J ht hlam, GwQ9.Qtail_le_UBnd J ht hlam, UBnd_eq J t lam⟩

/-! ## Riemann sums -/

/-- **Antitone integrand**: right sum `≤ ∫_a^b f ≤` left sum, `M` cells of width `(b-a)/M`. -/
theorem nv_riemann_antitone {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    (hf : AntitoneOn f (Icc a b)) :
    (b - a) / M * ∑ k ∈ range M, f (a + (k + 1) * ((b - a) / M)) ≤ ∫ x in a..b, f x ∧
      ∫ x in a..b, f x ≤ (b - a) / M * ∑ k ∈ range M, f (a + k * ((b - a) / M)) :=
  ⟨right_sum_le_integral_of_antitoneOn hab hM hf, integral_le_left_sum_of_antitoneOn hab hM hf⟩

/-- **Monotone integrand**: left sum `≤ ∫_a^b f ≤` right sum. -/
theorem nv_riemann_monotone {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    (hf : MonotoneOn f (Icc a b)) :
    (b - a) / M * ∑ k ∈ range M, f (a + k * ((b - a) / M)) ≤ ∫ x in a..b, f x ∧
      ∫ x in a..b, f x ≤ (b - a) / M * ∑ k ∈ range M, f (a + (k + 1) * ((b - a) / M)) :=
  ⟨left_sum_le_integral_of_monotoneOn hab hM hf, integral_le_right_sum_of_monotoneOn hab hM hf⟩

/-- **Midpoint rule** for an `L`-Lipschitz integrand: error `≤ L (b-a)²/(4M)`. -/
theorem nv_midpoint {f : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    (hL : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|) :
    |(∫ x in a..b, f x) - (b - a) / M * ∑ k ∈ range M, f (a + (k + 1 / 2) * ((b - a) / M))| ≤
      L * (b - a) ^ 2 / (4 * M) :=
  abs_integral_sub_midpoint_le hab hM hL

/-! ## Orientation averages (`c = cos ι` uniform on `[0, 1]`) -/

/-- **Monotone in `c`**: left sum `≤ ∫⁻_0^1 ≤` right sum (the second needs `b ≥ 0`). -/
theorem nv_orient_monotone (b : ℝ → ℝ) (hb : MonotoneOn b (Icc 0 1)) (hb0 : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ b c)
    (M : ℕ) (hM : 0 < M) :
    ENNReal.ofReal ((∑ k ∈ range M, b ((k : ℕ) / M)) / M) ≤ ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (b c) ∧
      ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (b c) ≤
        ENNReal.ofReal ((∑ k ∈ range M, b ((k + 1 : ℕ) / M)) / M) :=
  ⟨orient_ge_left_of_monotoneOn b hb M hM, orient_le_right_of_monotoneOn b hb hb0 M hM⟩

/-- **Antitone in `c`**: right sum `≤ ∫⁻_0^1 ≤` left sum. -/
theorem nv_orient_antitone (b : ℝ → ℝ) (hb : AntitoneOn b (Icc 0 1)) (hb0 : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ b c)
    (M : ℕ) (hM : 0 < M) :
    ENNReal.ofReal ((∑ k ∈ range M, b ((k + 1 : ℕ) / M)) / M) ≤
        ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (b c) ∧
      ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (b c) ≤ ENNReal.ofReal ((∑ k ∈ range M, b ((k : ℕ) / M)) / M) :=
  ⟨orient_ge_right_of_antitoneOn b hb M hM, orient_le_left_of_antitoneOn b hb hb0 M hM⟩

/-- **Even integrands**: the average over `c ∈ [-1, 1]` (density `1/2`) equals the average over `[0, 1]`. -/
theorem nv_orient_even (g : ℝ → ℝ) (heven : ∀ c, g (-c) = g c) (hg : IntervalIntegrable g volume 0 1) :
    (1 / 2) * ∫ c in (-1 : ℝ)..1, g c = ∫ c in (0 : ℝ)..1, g c := by
  rw [integral_symm_of_even g heven hg]; ring

/-! ## The normal law -/

/-- **`Φ` as an integral**: `Φ w - Φ z = ∫_z^w φ`, `Φ 0 = 1/2`, `Φ(-z) = 1 - Φ z`, `1 - Φ z = ∫_{(z,∞)} φ`. -/
theorem nv_Phi_basic (z w : ℝ) (hzw : z ≤ w) :
    Phi w - Phi z = ∫ x in z..w, gaussianPDFReal 0 1 x ∧ Phi 0 = 1 / 2 ∧ Phi (-z) = 1 - Phi z ∧
      1 - Phi z = ∫ x in Ioi z, gaussianPDFReal 0 1 x :=
  ⟨Phi_sub hzw, Phi_zero, Phi_neg z, one_sub_Phi z⟩

/-- **Certified bracket of `Φ(z)`**, `z ≥ 0`, `M` cells (evaluate the sums with `gaussPdfE`). -/
theorem nv_Phi_bracket {z : ℝ} (hz : 0 ≤ z) {M : ℕ} (hM : 0 < M) :
    1 / 2 + z / M * ∑ k ∈ range M, gaussianPDFReal 0 1 ((k + 1) * (z / M)) ≤ Phi z ∧
      Phi z ≤ 1 / 2 + z / M * ∑ k ∈ range M, gaussianPDFReal 0 1 (k * (z / M)) :=
  ⟨Phi_ge_riemann hz hM, Phi_le_riemann hz hM⟩

/-- **Certified bracket of the normal tail** `1 - Φ(z)`, `z > 0`, window `[z, z+W]` plus the Mills bound
`φ(z+W)/(z+W)` beyond it. -/
theorem nv_tail_bracket {z W : ℝ} (hz : 0 < z) (hW : 0 ≤ W) {M : ℕ} (hM : 0 < M) :
    W / M * ∑ k ∈ range M, gaussianPDFReal 0 1 (z + (k + 1) * (W / M)) ≤ 1 - Phi z ∧
      1 - Phi z ≤ W / M * ∑ k ∈ range M, gaussianPDFReal 0 1 (z + k * (W / M)) +
        gaussianPDFReal 0 1 (z + W) / (z + W) :=
  ⟨tail_ge_riemann hz hW hM, tail_le_riemann hz hW hM⟩

/-- **Mills-ratio bound** `1 - Φ(z) ≤ φ(z)/z` for `z > 0`. -/
theorem nv_mills {z : ℝ} (hz : 0 < z) : 1 - Phi z ≤ gaussianPDFReal 0 1 z / z :=
  one_sub_Phi_le_mills hz

/-! ## Usage examples (compiled) -/

example : Real.exp (-(65 : ℝ) / 2) * (1 + 65 / 2) ≤ 3e-13 := by
  have h := nv_le (p := 128) (e := .mul (.exp (.rat (-65) 2)) (.add (.rat 1 1) (.rat 65 2)))
    (n := 3) (d := 10 ^ 13) (by decide +kernel)
  simp only [NvExpr.eval] at h
  norm_num at h ⊢
  linarith

example : Real.log (41177 * 10 ^ 18) < 5208 / 100 := by
  have h := nv_lt (p := 128) (e := .log (.rat (41177 * 10 ^ 18) 1)) (n := 5208) (d := 100) (by decide +kernel)
  simp only [NvExpr.eval] at h
  norm_num at h ⊢
  exact h

example : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 126 / 100 := by
  have h := nv_le (p := 64) (e := .rpow (.rat 2 1) (.rat 1 3)) (n := 126) (d := 100) (by decide +kernel)
  simp only [NvExpr.eval] at h
  norm_num at h ⊢
  exact h

example : chiSf 1 (1215926 / 10000) ≤ 25 / 10 ^ 26 := by
  have h := nv_le (p := 128) (e := chiSfE 1 (.rat 1215926 10000)) (n := 25) (d := 10 ^ 26) (by decide +kernel)
  rw [eval_chiSfE] at h
  simp only [NvExpr.eval] at h
  norm_num at h ⊢
  exact h

example : Real.pi ^ 3 / (360 * Real.sqrt 105) < 841 / 10 ^ 5 := by
  have h := nv_lt (p := 64) (e := .div (.npow .pi 3) (.mul (.rat 360 1) (.sqrt (.rat 105 1))))
    (n := 841) (d := 10 ^ 5) (by decide +kernel)
  simp only [NvExpr.eval] at h
  norm_num at h ⊢
  exact h

end GwPaper.Nv
