-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwExponent.Algebra.NegDefs

/-!
# Part `Neg`, package 1: the degree-two monomials `negMon i j`

Source: `LSH3.md` sect. 1 (bookkeeping for Thm CE).
NOTE: in this Mathlib the coefficient is written `p.coeff m` (polynomial first).

Plan.
* `negMon_apply`: unfold `negMon`, `Finsupp.add_apply`, `Finsupp.single_apply` (then `split_ifs`/`simp`; mind the
  orientation `if i = y` of `Finsupp.single_apply`).
* `negMon_comm`: `add_comm`.
* `negMon_eq_iff`: (←) `rcases` and `rfl` / `negMon_comm`. (→) apply `congrArg (fun f => f t)` for `t = i`, `t = j`, `t = y`, `t = z`,
  rewrite with `negMon_apply`, and finish by `split_ifs at * <;> omega`-style case analysis (all values are `0, 1, 2`);
  alternatively `revert y z i j; decide` is NOT expected to work (Finsupp), use the evaluation argument.
* `neg_monomial_eq`: `monomial (single i 1 + single j 1) c = C c * monomial (single i 1) 1 * monomial (single j 1) 1`
  by `MvPolynomial.monomial_add`-type lemmas: `simp [negMon, X, C_mul_monomial, monomial_mul]`.
* `negMon_ne_13_14` etc.: `intro h; have := congrArg (fun f => f 3) h; simp [negMon_apply] at this`.
-/

open MvPolynomial

namespace GwExponent.Algebra

/-- Evaluation of the exponent `negMon i j` at a letter `y`: it counts the occurrences of `y` among `i, j`. -/
theorem negMon_apply (i j y : Fin 5) :
    negMon i j y = (if y = i then 1 else 0) + (if y = j then 1 else 0) := by
  simp only [negMon, Finsupp.add_apply, Finsupp.single_apply, eq_comm]

/-- The monomial exponent is symmetric in its two letters. -/
theorem negMon_comm (i j : Fin 5) : negMon i j = negMon j i := by
  exact add_comm _ _

/-- Two exponents `negMon y z` and `negMon i j` with `i ≠ j` agree iff the letter pairs coincide up to order.
Proved by evaluating the (ℕ-valued) equation at the four letters and a finite case split. -/
theorem negMon_eq_iff {i j y z : Fin 5} (hij : i ≠ j) :
    negMon y z = negMon i j ↔ (y = i ∧ z = j) ∨ (y = j ∧ z = i) := by
  constructor
  · intro h
    have hy := congrArg (fun f => f y) h
    have hz := congrArg (fun f => f z) h
    have hi := congrArg (fun f => f i) h
    have hj := congrArg (fun f => f j) h
    simp only [negMon_apply] at hy hz hi hj
    clear h
    revert hy hz hi hj hij
    fin_cases i <;> fin_cases j <;> fin_cases y <;> fin_cases z <;> decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact negMon_comm _ _

/-- The monomial `X i * X j` with a coefficient, written as a product of a constant and two variables. -/
theorem neg_monomial_eq (i j : Fin 5) (c : ℝ) :
    monomial (negMon i j) c = C c * X i * X j := by
  simp [negMon, X, C_mul_monomial]

/-- `X 1 * X 3` and `X 1 * X 4` have different exponents (evaluate at the letter `3`). -/
theorem negMon_13_ne_14 : negMon 1 3 ≠ negMon 1 4 := by
  intro h
  have := congrArg (fun f => f 3) h
  simp [negMon_apply] at this

/-- `X 0 * X 3` and `X 0 * X 4` have different exponents (evaluate at the letter `4`). -/
theorem negMon_03_ne_04 : negMon 0 3 ≠ negMon 0 4 := by
  intro h
  have := congrArg (fun f => f 4) h
  simp [negMon_apply] at this

end GwExponent.Algebra
