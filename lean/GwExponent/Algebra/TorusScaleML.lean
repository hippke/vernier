-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusScaleT

/-!
# Multilinearity is the same for `C1` and `C1(λ(δ) x)`, `δ ≠ 0` (package `TorusScaleML`)

Source: DEBORDER.md Thm F (T): "`p_{C1}` need not be multilinear, but `p_{C1} ∘ λ(δ)` must have multilinear degree-`j`
parts". Since `λ(δ)` is diagonal and invertible, `p_{C1} ∘ λ(δ)` is multilinear iff `p_{C1}` is; this links H1 for the
circuit (`scaleCirc`) with the multilinearity of the template `C1` used by `torus_G_own` (non-vacuity of (G)).

Statements.
* `torus_coeff_scale`: `coeff m (aeval (fun i => C (a i) * X i) p) = (∏_{i ∈ m.support} a i ^ m i) · coeff m p`.
* `torus_isML_scale_iff`: `δ ≠ 0 → (IsML (toPoly (scaleCirc C1 ω δ)) ↔ IsML (toPoly C1))`.

Proof plan.
* `coeff_scale`: `MvPolynomial.induction_on'` on `p` (monomials and sums). Monomial `monomial n c`:
  `MvPolynomial.aeval_monomial`, `Finsupp.prod`, `mul_pow`, `Finset.prod_mul_distrib`, `MvPolynomial.C_pow`,
  `← MvPolynomial.map_prod`, `MvPolynomial.prod_X_pow_eq_monomial`-type rewriting to `C (c ∏ a_i^{n_i}) * monomial n 1`,
  then `MvPolynomial.coeff_C_mul`, `MvPolynomial.coeff_monomial`, split on `n = m`. Sum: `map_add`, `coeff_add`, `mul_add`.
* `isML_scale_iff`: `torus_toPoly_scale`; `IsML`, `MvPolynomial.mem_support_iff`; by `torus_coeff_scale` the two
  coefficients differ by the factor `∏ (δ^{ω_i})^{m_i} ≠ 0` (`Finset.prod_ne_zero_iff`, `pow_ne_zero`), so the supports
  coincide (`mul_ne_zero_iff`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Substituting `x_i ↦ a_i x_i` in a monomial `c x^u` multiplies its coefficient by `∏_{i ∈ u} a_i^{u_i}`. -/
private lemma aeval_scale_monomial (a : ι → ℝ) (u : ι →₀ ℕ) (c : ℝ) :
    MvPolynomial.aeval (fun i => MvPolynomial.C (a i) * MvPolynomial.X i) (MvPolynomial.monomial u c) =
      MvPolynomial.monomial u (c * ∏ i ∈ u.support, a i ^ u i) := by
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
  simp only [Finsupp.prod, mul_pow, ← MvPolynomial.C_pow, Finset.prod_mul_distrib, ← map_prod, map_mul]
  ring

/-- Coefficient of the scaled polynomial: the coefficient of `m` is multiplied by `∏_{i ∈ m} a_i^{m_i}`. -/
theorem torus_coeff_scale (a : ι → ℝ) (p : MvPolynomial ι ℝ) (m : ι →₀ ℕ) :
    (MvPolynomial.aeval (fun i => MvPolynomial.C (a i) * MvPolynomial.X i) p).coeff m =
      (∏ i ∈ m.support, a i ^ m i) * p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [aeval_scale_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h
      ring
    · ring
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]

omit [Fintype ι] [DecidableEq ι] in
/-- Nonvanishing of the scale factor `∏_{i ∈ m} (δ^{ω_i})^{m_i}` for `δ ≠ 0`. -/
private lemma scale_factor_ne_zero (ω : ι → ℕ) {δ : ℝ} (hδ : δ ≠ 0) (m : ι →₀ ℕ) :
    (∏ i ∈ m.support, (δ ^ ω i) ^ m i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (pow_ne_zero _ hδ))

theorem torus_isML_scale_iff (C1 : Circuit ι) (ω : ι → ℕ) {δ : ℝ} (hδ : δ ≠ 0) :
    IsML (toPoly (scaleCirc C1 ω δ)) ↔ IsML (toPoly C1) := by
  rw [torus_toPoly_scale]
  unfold IsML
  constructor
  · intro h m hm i
    apply h m _ i
    rw [MvPolynomial.mem_support_iff, torus_coeff_scale]
    exact mul_ne_zero (scale_factor_ne_zero ω hδ m) (MvPolynomial.mem_support_iff.mp hm)
  · intro h m hm i
    apply h m _ i
    rw [MvPolynomial.mem_support_iff, torus_coeff_scale] at hm
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)

end GwExponent.Algebra
