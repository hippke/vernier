-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XeDefs
import GwExponent.Algebra.StrCC
import GwExponent.Algebra.StrExprOK
import GwExponent.Algebra.CircCube
import GwExponent.Algebra.CircInterp

/-!
# The canonical circuit computes `P_m` (package `XeRun`)

Statements.
* `toCirc_run I e`: for every interpretation `I`, `I.run e.toCirc = e.evalI I` (the circuit of a formula computes
  the formula in every semantics; `toCirc_evalR` of StrExprOK is the real case).
* `evalR_eq_eval C y`: `evalR C y = eval y (toPoly C)` at every real point.
* `pmCirc_eval a m y`: `evalR (PmCirc a m) y = eval y (PmPoly a m)`.
* `pmCirc_toPoly a m`: `toPoly (PmCirc a m) = PmPoly a m` (the circuit computes `P_m` as a polynomial identity).
* `pmCirc_cube a m`: `cubeFn (PmCirc a m) = PmCube a m`.
* `pmCube_eq_eval a m x`: `PmCube a m x = eval (sgn ∘ x) (PmPoly a m)`.

All for every `a` and `m` (no largeness needed).

Proof plan.
* `toCirc_run`: as `toCirc_evalR`: `have h := compileE_opd I e [] [] (compileE e []).1.length le_rfl (by simp)`,
  `simp only [List.append_nil] at h`, `exact h` (`Interp.run` and `SExpr.toCirc` unfold definitionally; use
  `show I.opd (I.pre (compileE e []).1 (compileE e []).1.length) (compileE e []).2 = _` if needed).
* `evalR_eq_eval`: as `cubeFn_eq_eval` (CircCube) with `y` in place of `sgn ∘ x`: `unfold evalR toPoly`,
  `exact Interp.run_map polyI (realI y) (MvPolynomial.eval y) (fun a b => map_add _ a b) (fun a b => map_mul _ a b)
  (fun i => MvPolynomial.eval_X i) (fun c => MvPolynomial.eval_C c) (map_zero _) C`.
* `pmCirc_eval` (checked to compile): `unfold PmCirc ccsCirc`, `rw [cc_eval, Finset.sum_map_toList]`;
  `simp only [PmPoly, map_sum, map_prod, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, one_mul]`; `rfl`
  (`addrStar a m = colAddr m (colStar a m) (eSel m)` by definition).
* `pmCirc_toPoly`: `MvPolynomial.funext fun y => by rw [← evalR_eq_eval, pmCirc_eval]`.
* `pmCirc_cube`: `funext x`; `unfold cubeFn`; `rw [pmCirc_eval]`; `simp only [PmPoly, PmCube, ccLin, map_sum, map_prod,
  map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]`.
* `pmCube_eq_eval`: `rw [← pmCirc_cube, cubeFn_eq_eval, pmCirc_toPoly]`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem toCirc_run {V : Type*} (I : Interp ι V) (e : SExpr ι) : I.run e.toCirc = e.evalI I := by
  have h := compileE_opd I e [] [] (compileE e []).1.length le_rfl (by simp)
  simp only [List.append_nil] at h
  exact h

theorem evalR_eq_eval (C : Circuit ι) (y : ι → ℝ) : evalR C y = MvPolynomial.eval y (toPoly C) := by
  unfold evalR toPoly
  exact Interp.run_map polyI (realI y) (MvPolynomial.eval y) (fun a b => map_add _ a b)
    (fun a b => map_mul _ a b) (fun i => MvPolynomial.eval_X i) (fun c => MvPolynomial.eval_C c) (map_zero _) C

end General

theorem pmCirc_eval (a : ℝ) (m : ℕ) (y : CIdx m → ℝ) :
    evalR (PmCirc a m) y = MvPolynomial.eval y (PmPoly a m) := by
  unfold PmCirc ccsCirc
  rw [cc_eval, Finset.sum_map_toList]
  simp only [PmPoly, map_sum, map_prod, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, one_mul]
  rfl

theorem pmCirc_toPoly (a : ℝ) (m : ℕ) : toPoly (PmCirc a m) = PmPoly a m := by
  apply MvPolynomial.funext
  intro y
  rw [← evalR_eq_eval, pmCirc_eval]

theorem pmCirc_cube (a : ℝ) (m : ℕ) : cubeFn (PmCirc a m) = PmCube a m := by
  funext x
  unfold cubeFn
  rw [pmCirc_eval]
  simp only [PmPoly, PmCube, ccLin, map_sum, map_prod, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

theorem pmCube_eq_eval (a : ℝ) (m : ℕ) (x : CIdx m → Bool) :
    PmCube a m x = MvPolynomial.eval (fun i => sgn (x i)) (PmPoly a m) := by
  rw [← pmCirc_cube, cubeFn_eq_eval, pmCirc_toPoly]

end GwExponent.Algebra
