-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): splitting an 8-tuple into the triple `(l 0, l 7, l p)` and the five others

Difficulty: medium.

Statements (for a pivot position `p ∉ {0, 7}`).
* `mom8_split`: `mom8 n e l d = G3 ![e 0, e 7, e p] ![tq (l 0), tq (l 7), tq (l p)] d
    + ∑_s esgn (e (oth p s)) tq (l (oth p s))^(d+1)`.
* `eq_of_split`: `l` is determined by `l 0`, `l 7`, `l p` and `l ∘ oth p`.

Plan: `fin_cases p` (the cases `p = 0, 7` are excluded by hypothesis; six cases remain), then
`simp [mom8, G3, oth, Fin.sum_univ_eight, Fin.sum_univ_five, Fin.sum_univ_three]` and `ring` for
`mom8_split`. For `eq_of_split`: `funext k; fin_cases k`, using `congrFun ho s` at the appropriate
`s` (`simp [oth]` evaluates `oth p s` for concrete `p`, `s`).
-/

open Finset

namespace GwExponent.Algebra

theorem mom8_split (n : ℕ) (e : Fin 8 → Bool) (l : Fin 8 → ℕ) (p : Fin 8) (hp0 : p ≠ 0)
    (hp7 : p ≠ 7) (d : Fin 3) :
    mom8 n e l d = G3 ![e 0, e 7, e p] ![tq n (l 0), tq n (l 7), tq n (l p)] d
      + ∑ s : Fin 5, esgn (e (oth p s)) * tq n (l (oth p s)) ^ ((d : ℕ) + 1) := by
  unfold mom8 G3
  fin_cases p <;> first
    | exact absurd rfl hp0
    | exact absurd rfl hp7
    | (simp [oth, Fin.sum_univ_eight, Fin.sum_univ_five, Fin.sum_univ_three]; ring)

theorem eq_of_split (p : Fin 8) (hp0 : p ≠ 0) (hp7 : p ≠ 7) (l l' : Fin 8 → ℕ) (h0 : l 0 = l' 0)
    (h7 : l 7 = l' 7) (hp : l p = l' p) (ho : l ∘ oth p = l' ∘ oth p) : l = l' := by
  funext k
  fin_cases p <;> fin_cases k <;> first
    | exact absurd rfl hp0
    | exact absurd rfl hp7
    | exact h0
    | exact h7
    | exact hp
    | exact congrFun ho 0
    | exact congrFun ho 1
    | exact congrFun ho 2
    | exact congrFun ho 3
    | exact congrFun ho 4

end GwExponent.Algebra
