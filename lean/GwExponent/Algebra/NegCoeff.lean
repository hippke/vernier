-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwExponent.Algebra.NegMon

/-!
# Part `Neg`, package 2: coefficients of a product of two linear forms

Source: `LSH3.md` sect. 1, proof of Thm CE (c): "a monomial coefficient of a term is a product of one
coefficient per cell".

Statement: for `i ≠ j`, the coefficient of `X i * X j` in `qtLin a * qtLin b` is `a i * b j + a j * b i`.
Corollaries: for a term along `{A | Aᶜ}` the coefficient vanishes when `i, j` lie in the same cell; it is `a i * b j` when `i ∈ A`, `j ∉ A`.

Plan.
* `neg_qtLin_mul`: `qtLin a * qtLin b = ∑ y, ∑ z, monomial (negMon y z) (a y * b z)`: unfold `qtLin`, `Finset.sum_mul_sum`,
  then termwise `C (a y) * X y * (C (b z) * X z) = monomial (negMon y z) (a y * b z)` via `neg_monomial_eq` and `ring`.
* `neg_coeff_qtLin_mul`: rewrite with `neg_qtLin_mul`, `MvPolynomial.coeff_sum` (twice), `coeff_monomial`, then
  `negMon_eq_iff hij` turns the condition into `(y = i ∧ z = j) ∨ (y = j ∧ z = i)`; split the `if` of a disjunction into a sum of two
  `if`s (the two cases are exclusive since `i ≠ j`: `ite_or`-style or `Finset.sum_ite_eq` after `Finset.sum_add_distrib`), giving
  `a i * b j + a j * b i`.
* `neg_along_coeff_same`: obtain `⟨a, b, ha, hb, rfl⟩`, rewrite with `neg_coeff_qtLin_mul`; in the case `i, j ∈ A` use `hb i`, `hb j`;
  in the case `i, j ∉ A` use `ha i`, `ha j`; `simp`.
* `neg_along_coeff_cross`: rewrite with `neg_coeff_qtLin_mul`; `a j = 0` (`ha j hj`), so the second summand vanishes.
-/

open MvPolynomial

namespace GwExponent.Algebra

/-- Expansion of a product of two linear forms as a sum of degree-two monomials. -/
theorem neg_qtLin_mul (a b : Fin 5 → ℝ) :
    qtLin a * qtLin b = ∑ y, ∑ z, monomial (negMon y z) (a y * b z) := by
  unfold qtLin
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [neg_monomial_eq, map_mul]
  ring

/-- For `i ≠ j`, the coefficient of `X i * X j` in `qtLin a * qtLin b` is `a i * b j + a j * b i`. -/
theorem neg_coeff_qtLin_mul (a b : Fin 5 → ℝ) {i j : Fin 5} (hij : i ≠ j) :
    (qtLin a * qtLin b).coeff (negMon i j) = a i * b j + a j * b i := by
  rw [neg_qtLin_mul]
  simp only [coeff_sum, coeff_monomial, negMon_eq_iff hij]
  have key : ∀ y z : Fin 5,
      (if (y = i ∧ z = j) ∨ (y = j ∧ z = i) then a y * b z else 0) =
        (if y = i then (if z = j then a i * b j else 0) else 0) +
        (if y = j then (if z = i then a j * b i else 0) else 0) := by
    intro y z
    by_cases h1 : y = i
    · by_cases h2 : z = j
      · simp [h1, h2, hij]
      · simp [h1, h2, hij]
    · by_cases h2 : y = j
      · by_cases h3 : z = i
        · simp [h2, h3, hij, Ne.symm hij]
        · simp [h2, h3, Ne.symm hij]
      · simp [h1, h2]
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- A term along `{A | Aᶜ}` has zero coefficient at `X i * X j` when `i, j` lie in the same cell. -/
theorem neg_along_coeff_same {A : Finset (Fin 5)} {p : MvPolynomial (Fin 5) ℝ} (hp : NegAlong A p)
    {i j : Fin 5} (hij : i ≠ j) (hA : (i ∈ A ∧ j ∈ A) ∨ (i ∉ A ∧ j ∉ A)) :
    p.coeff (negMon i j) = 0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hp
  rw [neg_coeff_qtLin_mul a b hij]
  rcases hA with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · simp [hb i hi, hb j hj]
  · simp [ha i hi, ha j hj]

/-- A term along `{A | Aᶜ}` with `i ∈ A`, `j ∉ A` has coefficient `a i * b j` at `X i * X j`. -/
theorem neg_along_coeff_cross {A : Finset (Fin 5)} (a b : Fin 5 → ℝ) (ha : ∀ y, y ∉ A → a y = 0)
    {i j : Fin 5} (hi : i ∈ A) (hj : j ∉ A) :
    (qtLin a * qtLin b).coeff (negMon i j) = a i * b j := by
  have hij : i ≠ j := by
    rintro rfl
    exact hj hi
  rw [neg_coeff_qtLin_mul a b hij, ha j hj]
  ring

end GwExponent.Algebra
