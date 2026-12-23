-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): derivative and Jacobian determinant of `G3 ε`

Difficulty: hard (calculus API plumbing).

Statements.
* `G3_hasFDerivAt`: `HasFDerivAt (G3 ε) (G3deriv ε x) x`.
* `G3deriv_det`: `(G3deriv ε x).det = -6 ε₀ ε₁ ε₂ (x0 - x1)(x0 - x2)(x1 - x2)` (sympy-checked).

Plan.
* Derivative: `hasFDerivAt_pi` reduces to the components `fun x => ∑ i, esgn (ε i) * x i ^ (d+1)`.
  Each is a finite sum (`HasFDerivAt.sum`) of constants times `(hasFDerivAt_apply i x).pow (d+1)`
  (`HasFDerivAt.pow`, `HasFDerivAt.const_mul`). Identify the resulting continuous linear map with
  `(ContinuousLinearMap.proj d).comp (G3deriv ε x)` by `ContinuousLinearMap.ext`; evaluate
  `G3deriv ε x v d = ∑ i, G3jac ε x d i * v i` (`LinearMap.coe_toContinuousLinearMap'`,
  `Matrix.toLin'_apply`, `Matrix.mulVec`, `dotProduct`) and match term by term (`Finset.sum_congr`,
  `ring`; `pow_succ`, cast of `d + 1`).
  Alternative if `hasFDerivAt_pi` is awkward: `HasStrictFDerivAt` of a polynomial map via
  `(G3 ε) = fun x => fun d => ...` and `hasFDerivAt_pi'`.
* Determinant: `ContinuousLinearMap.det` unfolds to `LinearMap.det` of the underlying linear map
  (`LinearMap.coe_toContinuousLinearMap`), `LinearMap.det_toLin'`, `Matrix.det_fin_three`,
  `simp [G3jac]`, `ring`.
-/

namespace GwExponent.Algebra

/-- Each component `x ↦ ∑ᵢ ε_i x_i^{d+1}` is a finite sum of scaled coordinate powers; its derivative
is the sum of `ε_i (d+1) x_i^d • proj i`. -/
private theorem G3comp_hasFDerivAt (ε : Fin 3 → Bool) (x : Fin 3 → ℝ) (d : Fin 3) :
    HasFDerivAt (fun y : Fin 3 → ℝ => ∑ i ∈ (univ : Finset (Fin 3)), esgn (ε i) * y i ^ ((d : ℕ) + 1))
      (∑ i ∈ (univ : Finset (Fin 3)), esgn (ε i) •
        ((((d : ℕ) + 1) • x i ^ ((d : ℕ) + 1 - 1)) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ))) x := by
  apply HasFDerivAt.fun_sum
  intro i _
  exact ((hasFDerivAt_apply i x).pow ((d : ℕ) + 1)).const_mul (esgn (ε i))

/-- The derivative of `G3 ε` at `x` is the Jacobian `G3jac ε x`. -/
theorem G3_hasFDerivAt (ε : Fin 3 → Bool) (x : Fin 3 → ℝ) :
    HasFDerivAt (G3 ε) (G3deriv ε x) x := by
  rw [hasFDerivAt_pi']
  intro d
  refine (G3comp_hasFDerivAt ε x d).congr_fderiv ?_
  ext v
  simp only [G3deriv, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, sum_apply, smul_apply,
    smul_eq_mul, nsmul_eq_mul, Matrix.mulVec, dotProduct, G3jac, Matrix.of_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

theorem G3deriv_det (ε : Fin 3 → Bool) (x : Fin 3 → ℝ) :
    (G3deriv ε x).det = -6 * esgn (ε 0) * esgn (ε 1) * esgn (ε 2) *
      ((x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2)) := by
  rw [ContinuousLinearMap.det, G3deriv, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin',
    Matrix.det_fin_three]
  simp only [G3jac, Matrix.of_apply]
  simp
  ring

end GwExponent.Algebra
