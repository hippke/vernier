-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabDefs

/-!
# First-order expansion of a substitution (package `StabTaylor`, generic part of STABLE Lemma 1.1)

Source: STABLE.md Lemma 1.1 ("p^(ε) = p + Σ ε_g g Q_g + O(ε²)"), one gate, homogeneous perturbation.
For `F ∈ ℝ[y, x]` (`y = none`) and `u, e ∈ ℝ[x]`, substitute `y ↦ u + ε e`, `x_i ↦ x_i` into `F`, giving a polynomial in `ε` with
coefficients in `ℝ[x]`. Then the constant coefficient is `F(u, x)` and the linear coefficient is `e · (∂F/∂y)(u, x)`.

Proof plan. `MvPolynomial.induction_on F`: constants (`aeval_C`, `Polynomial.coeff_C`, `pderiv_C`), sums (`map_add`,
`Polynomial.coeff_add`, `pderiv` additive), products with a variable `p * X o` (`map_mul`, `aeval_X`; `Polynomial.coeff_mul` restricted to
degrees 0 and 1: `coeff 0 (PQ) = coeff 0 P coeff 0 Q`, `coeff 1 (PQ) = coeff 0 P coeff 1 Q + coeff 1 P coeff 0 Q`
(`Polynomial.coeff_mul`, `Finset.Nat.antidiagonal_succ`); `Derivation.leibniz` for `pderiv none (p * X o)`, `pderiv_X`; for
`o = some i` the substituted value `C (X i)` has `coeff 1 = 0`; for `o = none` it is `C u + X C e` with `coeff 0 = u`, `coeff 1 = e`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coefficient 1 of a product of two univariate polynomials, in terms of the coefficients 0 and 1 of the factors. -/
private lemma coeff_one_mul_aux {R : Type*} [CommSemiring R] (P Q : Polynomial R) :
    (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]

omit [Fintype ι] in
/-- The substituted value of a variable: `y ↦ u + X e` has coefficients `(u, e)`, and `x_i ↦ C x_i` has coefficients `(x_i, 0)`. -/
private lemma subst_X_coeffs (u e : MvPolynomial ι ℝ) (o : Option ι) :
    (o.elim (Polynomial.C u + Polynomial.X * Polynomial.C e)
        (fun i => Polynomial.C (MvPolynomial.X i))).coeff 0 = o.elim u MvPolynomial.X ∧
    (o.elim (Polynomial.C u + Polynomial.X * Polynomial.C e)
        (fun i => Polynomial.C (MvPolynomial.X i))).coeff 1 =
      e * MvPolynomial.aeval (fun o : Option ι => o.elim u MvPolynomial.X)
        (MvPolynomial.pderiv none (MvPolynomial.X o : MvPolynomial (Option ι) ℝ)) := by
  cases o with
  | none => simp
  | some i => simp

theorem stab_taylor (F : MvPolynomial (Option ι) ℝ) (u e : MvPolynomial ι ℝ) :
    (MvPolynomial.aeval (fun o : Option ι => o.elim (Polynomial.C u + Polynomial.X * Polynomial.C e)
        (fun i => Polynomial.C (MvPolynomial.X i))) F).coeff 0 =
      MvPolynomial.aeval (fun o : Option ι => o.elim u MvPolynomial.X) F ∧
    (MvPolynomial.aeval (fun o : Option ι => o.elim (Polynomial.C u + Polynomial.X * Polynomial.C e)
        (fun i => Polynomial.C (MvPolynomial.X i))) F).coeff 1 =
      e * MvPolynomial.aeval (fun o : Option ι => o.elim u MvPolynomial.X) (MvPolynomial.pderiv none F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    refine ⟨?_, ?_⟩
    · simp only [map_add, Polynomial.coeff_add, hp.1, hq.1]
    · simp only [map_add, Polynomial.coeff_add, hp.2, hq.2, mul_add]
  | mul_X p n hp =>
    have hX := subst_X_coeffs u e n
    refine ⟨?_, ?_⟩
    · simp only [map_mul, MvPolynomial.aeval_X, Polynomial.mul_coeff_zero, hp.1, hX.1]
    · simp only [map_mul, map_add, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, coeff_one_mul_aux,
        hp.1, hp.2, hX.1, hX.2]
      ring

end GwExponent.Algebra
