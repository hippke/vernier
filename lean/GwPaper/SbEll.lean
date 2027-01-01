-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbBesDeriv

/-!
# SbEll: basic facts on `ell` and its derivative `sbEll1`

Source: SgDefs (`ell`), the design notes of part Sb step 2; the U4 smooth-cap notes, sect. 2 (`Λ₄' = e^{-λ/2} I₂(√(λy))/y`).

## Proof plan
* `sbEll_eq`: `unfold ell sbBesF`; the two `tsum`s are syntactically equal up to `mul_div_assoc`/`rfl`
  (`(k + 1).factorial` appears on both sides); try `rfl`, else `congr 1`.
* `sbEll_hasDerivAt`: `rw [show ell lam = fun y => exp(-lam/2) * sbBesF 1 (lam*y/4) from funext (sbEll_eq lam)]`;
  chain rule `(sbBesF_hasDerivAt 1 (lam*y/4)).comp y (((hasDerivAt_id y).const_mul lam).div_const 4)`
  then `.const_mul (exp (-lam/2))`; close with `unfold sbEll1; ring` (via `HasDerivAt.congr_deriv`).
* `sbEll_deriv`: `funext y; exact (sbEll_hasDerivAt lam y).deriv`.
* `sbEll_continuous`, `sbEll1_continuous`: from `sbBesF_continuous` composed with continuous linear maps
  (`continuity`/`fun_prop` after `funext`/`sbEll_eq`).
* `sbEll_zero`: `sbEll_eq`, `mul_zero`, `zero_div`, `sbBesF_zero 1`, `Nat.factorial_one`, `div_one`, `mul_one`.
* `sbEll_ge`: `sbEll_eq`; `sbBesF_ge 1 (by positivity)` gives `1 ≤ sbBesF 1 _`; `le_mul_of_one_le_right`.
* `sbEll1_nonneg`, `sbEll1_pos`: `sbBesF_nonneg 2` / `sbBesF_ge 2` (`1/2 ≤ ...`), `mul_nonneg`, `mul_pos`, `exp_pos`.
* `sbEll1_mono`: `sbBesF_mono 2` with `lam*y/4 ≤ lam*y'/4` (`mul_le_mul_of_nonneg_left`), times the
  nonnegative factor `exp(-lam/2) * (lam/4)`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbEll_eq (lam y : ℝ) : ell lam y = Real.exp (-lam / 2) * sbBesF 1 (lam * y / 4) := by
  unfold ell sbBesF
  rfl

theorem sbEll_hasDerivAt (lam y : ℝ) : HasDerivAt (ell lam) (sbEll1 lam y) y := by
  have hf : ell lam = fun z => Real.exp (-lam / 2) * sbBesF 1 (lam * z / 4) :=
    funext (sbEll_eq lam)
  have h1 : HasDerivAt (fun z : ℝ => lam * z / 4) (lam / 4) y := by
    have h := ((hasDerivAt_id' y).const_mul lam).div_const 4
    rw [mul_one] at h
    exact h
  have h2 : HasDerivAt (fun z => Real.exp (-lam / 2) * sbBesF 1 (lam * z / 4))
      (Real.exp (-lam / 2) * (sbBesF 2 (lam * y / 4) * (lam / 4))) y :=
    ((sbBesF_hasDerivAt 1 (lam * y / 4)).comp y h1).const_mul (Real.exp (-lam / 2))
  rw [hf]
  convert h2 using 1
  unfold sbEll1
  ring

theorem sbEll_deriv (lam : ℝ) : deriv (ell lam) = sbEll1 lam := by
  funext y
  exact (sbEll_hasDerivAt lam y).deriv

theorem sbEll_continuous (lam : ℝ) : Continuous (ell lam) := by
  have hc : Continuous fun z : ℝ => lam * z / 4 := by fun_prop
  have hf : ell lam = fun z => Real.exp (-lam / 2) * sbBesF 1 (lam * z / 4) :=
    funext (sbEll_eq lam)
  rw [hf]
  exact continuous_const.mul ((sbBesF_continuous 1).comp hc)

theorem sbEll1_continuous (lam : ℝ) : Continuous (sbEll1 lam) := by
  have hc : Continuous fun z : ℝ => lam * z / 4 := by fun_prop
  show Continuous fun z => Real.exp (-lam / 2) * (lam / 4) * sbBesF 2 (lam * z / 4)
  exact continuous_const.mul ((sbBesF_continuous 2).comp hc)

theorem sbEll_zero (lam : ℝ) : ell lam 0 = Real.exp (-lam / 2) := by
  rw [sbEll_eq, mul_zero, zero_div, sbBesF_zero]
  simp

theorem sbEll_ge {lam y : ℝ} (hlam : 0 ≤ lam) (hy : 0 ≤ y) : Real.exp (-lam / 2) ≤ ell lam y := by
  have hz : 0 ≤ lam * y / 4 := div_nonneg (mul_nonneg hlam hy) (by norm_num)
  have h1 : (1 : ℝ) ≤ sbBesF 1 (lam * y / 4) := by
    have h := sbBesF_ge 1 hz
    simpa using h
  rw [sbEll_eq]
  exact le_mul_of_one_le_right (Real.exp_pos _).le h1

theorem sbEll1_nonneg {lam y : ℝ} (hlam : 0 ≤ lam) (hy : 0 ≤ y) : 0 ≤ sbEll1 lam y := by
  have hz : 0 ≤ lam * y / 4 := div_nonneg (mul_nonneg hlam hy) (by norm_num)
  unfold sbEll1
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hlam (by norm_num)))
    (sbBesF_nonneg 2 hz)

theorem sbEll1_pos {lam y : ℝ} (hlam : 0 < lam) (hy : 0 ≤ y) : 0 < sbEll1 lam y := by
  have hz : 0 ≤ lam * y / 4 := div_nonneg (mul_nonneg hlam.le hy) (by norm_num)
  have h2 : (0 : ℝ) < sbBesF 2 (lam * y / 4) := by
    have h := sbBesF_ge 2 hz
    have h0 : (0 : ℝ) < 1 / ((Nat.factorial 2 : ℕ) : ℝ) := by
      norm_num [Nat.factorial]
    exact lt_of_lt_of_le h0 h
  unfold sbEll1
  exact mul_pos (mul_pos (Real.exp_pos _) (div_pos hlam (by norm_num))) h2

theorem sbEll1_mono {lam y y' : ℝ} (hlam : 0 ≤ lam) (hy : 0 ≤ y) (hyy : y ≤ y') :
    sbEll1 lam y ≤ sbEll1 lam y' := by
  have hz : 0 ≤ lam * y / 4 := div_nonneg (mul_nonneg hlam hy) (by norm_num)
  have hzw : lam * y / 4 ≤ lam * y' / 4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hyy hlam) (by norm_num)
  unfold sbEll1
  exact mul_le_mul_of_nonneg_left (sbBesF_mono 2 hz hzw)
    (mul_nonneg (Real.exp_pos _).le (div_nonneg hlam (by norm_num)))

end GwPaper.Sg
