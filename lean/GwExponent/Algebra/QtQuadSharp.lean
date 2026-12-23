-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QtQuad
import GwExponent.Algebra.QtLinPrime

/-!
# The quadratic identity has no common linear factor (sharpness of Lemma E3) (part `Qt`)

Source: QTERM.md Lemma E3 (b), case d = 2 (the bound `m <= 2` is attained).

Plan for `qt_quad_free`: assume `qtLin v` divides all three products, `v ≠ 0`. By `qt_prime_dvd_prod` with `qtLin_prime hv`
there are `i, j : Fin 2` with `qtLin v ∣ qtLin (qtQ1 i)` and `qtLin v ∣ qtLin (qtQ2 j)`. `qtLin_dvd_lin` (`qt_quad_term1.1 i ≠ 0`)
gives `qtQ1 i = r • v` and `qtQ2 j = r' • v`. `fin_cases i <;> fin_cases j`; in each of the 4 cases evaluate at two letters
(`congrFun`, `simp [qtQ1, qtQ2]`): e.g. `i = 0, j = 0`: letter 2 gives `0 = r * v 2`, and `1 = r * v 0` forces `r ≠ 0`, so `v 2 = 0`;
then letter 2 of `qtQ2 0` gives `-1 = r' * v 2 = 0`, contradiction (`neg_ne_zero`, `one_ne_zero`). The other cases are symmetric.
Only the first two terms are needed.
-/

open MvPolynomial

namespace GwExponent.Algebra

variable {k : Type*} [Field k]

theorem qt_quad_free : ∀ v : Fin 4 → k, v ≠ 0 →
    ¬ (qtLin v ∣ qtProd (qtQ1 (k := k)) ∧ qtLin v ∣ qtProd qtQ2 ∧ qtLin v ∣ qtProd qtQ3) := by
  rintro v hv ⟨h1, h2, -⟩
  obtain ⟨i, hi⟩ := qt_prime_dvd_prod _ (qtLin_prime hv) h1
  obtain ⟨j, hj⟩ := qt_prime_dvd_prod _ (qtLin_prime hv) h2
  obtain ⟨r, hr⟩ := qtLin_dvd_lin hv (qt_quad_term1.1 i) hi
  obtain ⟨s, hs⟩ := qtLin_dvd_lin hv (qt_quad_term2.1 j) hj
  fin_cases i <;> fin_cases j <;>
  · have A0 := congrFun hr 0
    have A1 := congrFun hr 1
    have A2 := congrFun hr 2
    have A3 := congrFun hr 3
    have B0 := congrFun hs 0
    have B1 := congrFun hs 1
    have B2 := congrFun hs 2
    have B3 := congrFun hs 3
    simp [qtQ1, qtQ2] at A0 A1 A2 A3 B0 B1 B2 B3
    grind

end GwExponent.Algebra
