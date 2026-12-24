-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScSerFun

/-!
# Sc package `ScEllDeriv`: `ℓ' = scEllD`, continuity of `ℓ` and `ℓ'`

`ell λ y = e^{-λ/2} scSerFun 1 (λy/4)` (definitional), so by the chain rule
`HasDerivAt (ell λ) (e^{-λ/2} · scSerFun 2 (λy/4) · (λ/4)) y`, i.e. `scEllD λ y`.

Source: `ScDefs.lean` header; SgDefs `ell`, `sTan`, `capProfD` (all use `deriv (ell lam)`).

## Proof plan
* `sc_ell_eq`: `rfl` (or `unfold ell scSerFun; rfl`).
* `sc_hasDerivAt_ell`: `((sc_hasDerivAt_serFun 1 (lam*y/4)).comp y
  ((hasDerivAt_id y).const_mul (lam) |>.div_const 4)).const_mul (Real.exp (-lam/2))`, then
  `HasDerivAt.congr_deriv` with `unfold scEllD; ring` (note `1 + 1 = 2` in the index).
  Use `funext` + `sc_ell_eq` to identify the function.
* `sc_deriv_ell`: `(sc_hasDerivAt_ell lam y).deriv`.
* continuity: `sc_continuous_serFun` composed with continuous affine maps, times constants.
* `sc_ellD_nonneg`: product of nonneg factors (`sc_serFun_nonneg`, needs `0 ≤ λ`, `0 ≤ y`).
-/

open Real

namespace GwPaper.Sg

theorem sc_ell_eq (lam y : ℝ) : ell lam y = Real.exp (-lam / 2) * scSerFun 1 (lam * y / 4) := by
  unfold ell scSerFun
  rfl

theorem sc_hasDerivAt_ell (lam y : ℝ) : HasDerivAt (ell lam) (scEllD lam y) y := by
  have h1 : HasDerivAt (fun z : ℝ => lam * z / 4) (lam / 4) y := by
    have h := ((hasDerivAt_id y).const_mul lam).div_const 4
    convert h using 1
    simp
    ring
  have h2 := (sc_hasDerivAt_serFun 1 (lam * y / 4)).comp y h1
  have h3 := h2.const_mul (Real.exp (-lam / 2))
  have hf : ell lam = fun z => Real.exp (-lam / 2) * (scSerFun 1 ∘ fun z : ℝ => lam * z / 4) z :=
    funext fun z => sc_ell_eq lam z
  rw [hf]
  refine h3.congr_deriv ?_
  unfold scEllD
  rw [show (1 : ℕ) + 1 = 2 from rfl]
  ring

theorem sc_deriv_ell (lam y : ℝ) : deriv (ell lam) y = scEllD lam y := by
  exact (sc_hasDerivAt_ell lam y).deriv

theorem sc_continuous_ell (lam : ℝ) : Continuous (ell lam) := by
  exact continuous_iff_continuousAt.2 fun y => (sc_hasDerivAt_ell lam y).continuousAt

theorem sc_continuous_ellD (lam : ℝ) : Continuous (scEllD lam) := by
  have hc : Continuous (fun z : ℝ => lam * z / 4) :=
    (continuous_const.mul continuous_id).div_const 4
  have h : Continuous (fun z : ℝ => Real.exp (-lam / 2) * (lam / 4) * scSerFun 2 (lam * z / 4)) :=
    (continuous_const.mul continuous_const).mul ((sc_continuous_serFun 2).comp hc)
  exact h

theorem sc_ellD_nonneg {lam y : ℝ} (hlam : 0 ≤ lam) (hy : 0 ≤ y) : 0 ≤ scEllD lam y := by
  unfold scEllD
  have h4 : 0 ≤ lam / 4 := div_nonneg hlam (by norm_num)
  have hz : 0 ≤ lam * y / 4 := div_nonneg (mul_nonneg hlam hy) (by norm_num)
  exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) h4) (sc_serFun_nonneg 2 hz)

end GwPaper.Sg
