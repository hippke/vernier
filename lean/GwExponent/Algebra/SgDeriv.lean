-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SgAux

/-!
# Sg package 2: the derivative of `F(u) = μu + u²/2 - log D(u)` is monotone

Source: G2PREC.md sect. 2, Lemma H, direct proof (`f'' = 1 - f'^2 ≤ 1`, with `f = log D`).
Here `D u = cosh u + μ sinh u`, `D' u = sinh u + μ cosh u`, `D'' = D`, and
`G u := μ + u - D' u / D u` is `F'`. Its derivative is
  `1 - (D·D - D'·D')/D^2 = 1 - (1-μ^2)/D^2 = (D'/D)^2 ≥ 0`   (by `sg_D_sq_sub`).

Statements.
* `sg_G_hasDerivAt`: `HasDerivAt G (((sinh u + μ cosh u)/(cosh u + μ sinh u))^2) u` for `|μ| ≤ 1`.
* `sg_G_mono`: `Monotone G` for `|μ| ≤ 1`.

Proof plan.
* hasDerivAt: `have hD := (Real.hasDerivAt_cosh u).add ((Real.hasDerivAt_sinh u).const_mul μ)` (derivative `sinh u + μ * cosh u`),
  `have hD' := (Real.hasDerivAt_sinh u).add ((Real.hasDerivAt_cosh u).const_mul μ)` (derivative `cosh u + μ * sinh u`),
  `have h := ((hasDerivAt_id u).const_add μ).sub (hD'.div hD (sg_D_pos μ u hμ).ne')`, then `convert h using 1`;
  goal is a field identity: `field_simp`, then `linear_combination` / `ring_nf` using `sg_D_sq_sub μ u`
  (the quotient-rule numerator is `D·D - D'·D'`, which equals `1 - μ^2`; the target `(D'/D)^2 = 1 - (D^2 - D'^2)/D^2`).
  Watch `simp` normal forms of `id`/`fun x => x`; use `HasDerivAt.congr_of_eventuallyEq` or `funext` if the function shape differs.
* mono: `monotone_of_deriv_nonneg` (needs `Differentiable ℝ G`: from `(sg_G_hasDerivAt ..).differentiableAt`) with
  `deriv G u = ((..)/(..))^2` from `(sg_G_hasDerivAt ..).deriv` and `sq_nonneg`.
-/

namespace GwExponent.Algebra

theorem sg_G_hasDerivAt (μ u : ℝ) (hμ : |μ| ≤ 1) :
    HasDerivAt (fun v : ℝ => μ + v - (Real.sinh v + μ * Real.cosh v) / (Real.cosh v + μ * Real.sinh v))
      (((Real.sinh u + μ * Real.cosh u) / (Real.cosh u + μ * Real.sinh u)) ^ 2) u := by
  have hB : HasDerivAt (fun v : ℝ => Real.cosh v + μ * Real.sinh v) (Real.sinh u + μ * Real.cosh u) u :=
    (Real.hasDerivAt_cosh u).add ((Real.hasDerivAt_sinh u).const_mul μ)
  have hA : HasDerivAt (fun v : ℝ => Real.sinh v + μ * Real.cosh v) (Real.cosh u + μ * Real.sinh u) u :=
    (Real.hasDerivAt_sinh u).add ((Real.hasDerivAt_cosh u).const_mul μ)
  have h := ((hasDerivAt_id' u).const_add μ).sub (hA.div hB (sg_D_pos μ u hμ).ne')
  convert h using 1
  have hne : Real.cosh u + μ * Real.sinh u ≠ 0 := (sg_D_pos μ u hμ).ne'
  have key : (Real.cosh u + μ * Real.sinh u) * (Real.cosh u + μ * Real.sinh u)
      - (Real.sinh u + μ * Real.cosh u) * (Real.sinh u + μ * Real.cosh u) = 1 - μ ^ 2 := by
    linear_combination sg_D_sq_sub μ u
  rw [key]
  clear h hA hB
  generalize Real.cosh u + μ * Real.sinh u = D at *
  generalize Real.sinh u + μ * Real.cosh u = E at *
  field_simp
  linear_combination (-1 : ℝ) * key

theorem sg_G_mono (μ : ℝ) (hμ : |μ| ≤ 1) :
    Monotone (fun v : ℝ => μ + v - (Real.sinh v + μ * Real.cosh v) / (Real.cosh v + μ * Real.sinh v)) := by
  apply monotone_of_deriv_nonneg
  · exact fun x => (sg_G_hasDerivAt μ x hμ).differentiableAt
  · intro x
    rw [(sg_G_hasDerivAt μ x hμ).deriv]
    exact sq_nonneg _

end GwExponent.Algebra
