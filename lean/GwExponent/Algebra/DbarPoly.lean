-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarGraph

/-!
# Dbar: `detCoef` is the coefficient of Mathlib's determinant polynomial

Statement (`dbar_coeff_det`): for every letter set `M`, the coefficient of the squarefree monomial
`∏_{l ∈ M} X_l` in `det (X_(a,c))_(a,c) ∈ ℚ[X_l : l ∈ Fin j × Fin j]` is `detCoef M`.
So all flattening statements of part `Dbar` are statements about `Matrix.det` as a multilinear polynomial.

Proof plan (about 80 lines). NOTE: in this Mathlib `coeff` takes the polynomial first (`p.coeff m`,
`MvPolynomial.coeff_monomial : (monomial n a).coeff m = if n = m then a else 0`); check names with `#check`.
* `Matrix.det_apply`: `det X = ∑ σ, sign σ • ∏ i, X (σ i, i)`; `MvPolynomial.coeff_sum`.
* `sign σ • p = ((sign σ : ℤ) : MvPolynomial _ ℚ) * p` (`Units.smul_def`, `zsmul_eq_mul`), then
  `MvPolynomial.coeff_intCast_mul` or `MvPolynomial.coeff_C_mul` after `Int.cast` to `C`.
* `∏ i, X (σ i, i) = monomial (∑ i, Finsupp.single (σ i, i) 1) 1`
  (`MvPolynomial.monomial_sum_index` / `MvPolynomial.prod_X_pow_eq_monomial` / induction with `monomial_mul`).
* `∑ i, single (σ i, i) 1 = ∑ l ∈ dbarGraph σ, single l 1` (`Finset.sum_image`, injectivity as in `dbarGraph_card`).
* `MvPolynomial.coeff_monomial`; the map `M ↦ ∑ l ∈ M, single l 1` is injective (evaluate at `l`:
  `Finsupp.finset_sum_apply`, `Finsupp.single_apply`, value `1` iff `l ∈ M`), so the `if` matches
  `dbarGraph σ = M` termwise; finish with `detCoef`, `Int.cast_sum`, `Int.cast_ite`.
-/

open Finset MvPolynomial

namespace GwExponent.Algebra

variable {j : ℕ}

/-- A sum of singletons `∑ l ∈ S, single l 1` determines the finset `S` (evaluate at each letter). -/
private theorem sum_single_inj (S T : Finset (DLet j)) :
    (∑ l ∈ S, Finsupp.single l (1 : ℕ)) = ∑ l ∈ T, Finsupp.single l (1 : ℕ) ↔ S = T := by
  constructor
  · intro h
    ext l
    have := congrArg (fun f : DLet j →₀ ℕ => f l) h
    simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq'] at this
    split_ifs at this with h1 h2 h2 <;> simp_all
  · rintro rfl; rfl

/-- The product `∏ i, X (σ i, i)` is the monomial of the letter set `dbarGraph σ`. -/
private theorem prod_X_eq_monomial (σ : Equiv.Perm (Fin j)) :
    (∏ i, (MvPolynomial.X (σ i, i) : MvPolynomial (DLet j) ℚ)) =
      MvPolynomial.monomial (∑ l ∈ dbarGraph σ, Finsupp.single l (1 : ℕ)) 1 := by
  unfold dbarGraph
  rw [Finset.sum_image (fun a _ b _ h => (Prod.ext_iff.1 h).2)]
  rw [MvPolynomial.monomial_sum_one]
  simp [MvPolynomial.X]

/-- Leibniz term-by-term: the coefficient of `∏ X_l` in the `σ`-term is `sign σ` when `dbarGraph σ = M`. -/
private theorem coeff_term (M : Finset (DLet j)) (σ : Equiv.Perm (Fin j)) :
    ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial (DLet j) ℚ) *
        ∏ i, (MvPolynomial.X (σ i, i) : MvPolynomial (DLet j) ℚ)).coeff
        (∑ l ∈ M, Finsupp.single l 1) =
      if dbarGraph σ = M then (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ) else 0 := by
  rw [prod_X_eq_monomial, ← map_intCast (C : ℚ →+* MvPolynomial (DLet j) ℚ), MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_monomial]
  by_cases h : dbarGraph σ = M
  · subst h; simp
  · have h' : ¬ (∑ l ∈ dbarGraph σ, Finsupp.single l (1 : ℕ)) = ∑ l ∈ M, Finsupp.single l (1 : ℕ) :=
      fun e => h ((sum_single_inj _ _).1 e)
    simp [h, h']

/-- Coefficient of the squarefree monomial `∏_{l ∈ M} X_l` in `det (X_(a,c))`, which is `detCoef M`. -/
theorem dbar_coeff_det (M : Finset (DLet j)) :
    (Matrix.det (Matrix.of fun a c => (MvPolynomial.X (a, c) : MvPolynomial (DLet j) ℚ))).coeff
        (∑ l ∈ M, Finsupp.single l 1) =
      ((detCoef M : ℤ) : ℚ) := by
  rw [Matrix.det_apply', MvPolynomial.coeff_sum]
  unfold detCoef
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  exact coeff_term M σ

end GwExponent.Algebra
