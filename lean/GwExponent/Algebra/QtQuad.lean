-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QtTermBasic

/-!
# The quadratic three-term identity along three pairings (part `Qt`)

Source: QTERM.md sect. 0 item 1 and Lemma E3: `(x1+x2)(x3+x4) - (x1+x3)(x2+x4) = (x1-x4)(x3-x2)`.

Plan.
* `qt_quad_identity`: `ring`.
* `qt_quad_sum`: unfold `qtProd`, `Fin.prod_univ_two`, `qtLin`, `Fin.sum_univ_four`, `qtQ1`/`qtQ2`/`qtQ3`
  (`Matrix.cons_val_zero`, `Matrix.cons_val_one`, `Matrix.head_cons`, ... via `simp [qtQ1, qtQ2, qtQ3]`), `map_one`, `map_neg`,
  `map_zero` (`C_0`, `C_1`, `C_neg`), then `ring`.
* `qt_quad_term1/2/3`: `QtTerm`: nonzero (evaluate at a coordinate with entry `±1`: `funext`/`congrFun` at `0` or `1`, `one_ne_zero`,
  `neg_ne_zero`); disjointness: `fin_cases i <;> fin_cases j <;> fin_cases y <;> simp [qtQ1]`.
* `qt_quad_supports`: the support (letters with nonzero coefficient) of each of the six factors, `fin_cases y <;> simp [qtQ1, qtQ2, qtQ3]` (entries `1`, `-1`, `0`; `one_ne_zero`, `neg_ne_zero`).
  This shows that the three terms lie along the three pairwise different pairings `{01|23}`, `{02|13}`, `{03|12}` of `Fin 4`.
-/

open MvPolynomial

namespace GwExponent.Algebra

variable {k : Type*} [Field k]

theorem qt_quad_identity (x1 x2 x3 x4 : MvPolynomial (Fin 4) k) :
    (x1 + x2) * (x3 + x4) - (x1 + x3) * (x2 + x4) = (x1 - x4) * (x3 - x2) := by
  ring

theorem qt_quad_sum : qtProd (qtQ1 (k := k)) + qtProd qtQ2 + qtProd qtQ3 = 0 := by
  simp [qtProd, qtLin, Fin.prod_univ_two, Fin.sum_univ_four, qtQ1, qtQ2, qtQ3]
  ring

theorem qt_quad_term1 : QtTerm (qtQ1 (k := k)) := by
  refine ⟨fun i => ?_, fun i j hij y hy => ?_⟩
  · fin_cases i <;> intro h <;>
      simp_all [qtQ1]
  · fin_cases i <;> fin_cases j <;> fin_cases y <;> simp_all [qtQ1]

theorem qt_quad_term2 : QtTerm (qtQ2 (k := k)) := by
  refine ⟨fun i => ?_, fun i j hij y hy => ?_⟩
  · fin_cases i <;> intro h <;>
      simp_all [qtQ2]
  · fin_cases i <;> fin_cases j <;> fin_cases y <;> simp_all [qtQ2]

theorem qt_quad_term3 : QtTerm (qtQ3 (k := k)) := by
  refine ⟨fun i => ?_, fun i j hij y hy => ?_⟩
  · fin_cases i <;> intro h <;>
      simp_all [qtQ3]
  · fin_cases i <;> fin_cases j <;> fin_cases y <;> simp_all [qtQ3]

theorem qt_quad_supports (y : Fin 4) :
    (qtQ1 (k := k) 0 y ≠ 0 ↔ y = 0 ∨ y = 1) ∧ (qtQ1 (k := k) 1 y ≠ 0 ↔ y = 2 ∨ y = 3) ∧
    (qtQ2 (k := k) 0 y ≠ 0 ↔ y = 0 ∨ y = 2) ∧ (qtQ2 (k := k) 1 y ≠ 0 ↔ y = 1 ∨ y = 3) ∧
    (qtQ3 (k := k) 0 y ≠ 0 ↔ y = 0 ∨ y = 3) ∧ (qtQ3 (k := k) 1 y ≠ 0 ↔ y = 1 ∨ y = 2) := by
  fin_cases y <;> simp [qtQ1, qtQ2, qtQ3]

end GwExponent.Algebra
