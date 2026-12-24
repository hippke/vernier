-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SjDefs

/-!
# SjCatFin: `catFin` over `2n` operands, and `flatMap` over `catFin`

Statements (Q13's `catFin n g = g 0 ++ … ++ g (n-1)`):
* `catFin_two_mul`: `catFin (2n) g = catFin n (fun i => g (2i) ++ g (2i + 1))`.
* `catFin_flatMap`: `(catFin n g).flatMap h = catFin n (fun i => (g i).flatMap h)`.

## Proof plan
* `catFin_two_mul`: induction on `n` (`induction n with`; state it with `g` universally quantified).
  `zero`: both sides `[]` (`rfl`; `catFin 0 _ = []`).
  `succ n ih`: `2 * (n + 1)` is definitionally `2 * n + 1 + 1`, so the following holds by `rfl`
  (checked on a scratch file):
  `catFin (2 * (n + 1)) g = g ⟨0, _⟩ ++ (g ⟨1, _⟩ ++ catFin (2 * n) (fun i => g ⟨i.val + 2, _⟩))`.
  Rewrite with it, apply `ih` to `fun i => g ⟨i.val + 2, _⟩`; the right side unfolds by
  `catFin` (`simp only [catFin]` or `rfl`) to `(g 0 ++ g 1) ++ catFin n (fun i => g (2 (i+1)) ++ g (2 (i+1) + 1))`.
  Close with `List.append_assoc` and `congr`/`funext i` plus `Fin.ext` arithmetic
  (`2 * (i + 1) = 2 * i + 2`, `by omega`): use `congrArg g (Fin.ext (by simp; omega))`.
  Check (compiled): with arms `| 0, g => rfl` and
  `| n + 1, g => by have h1 : catFin (2 * (n + 1)) g = g ⟨0, by omega⟩ ++ (g ⟨1, by omega⟩ ++
  catFin (2 * n) (fun i => g ⟨i.val + 2, by omega⟩)) := rfl; rw [h1, catFin_two_mul n,
  ← List.append_assoc]; simp only [catFin]; congr 1` the goal closes.
* `catFin_flatMap`: induction on `n`; `simp only [catFin, List.flatMap_append]`, `ih`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

theorem catFin_two_mul {α : Type} : ∀ (n : ℕ) (g : Fin (2 * n) → List α),
    catFin (2 * n) g =
      catFin n (fun i => g ⟨2 * i.val, by have := i.isLt; omega⟩ ++
        g ⟨2 * i.val + 1, by have := i.isLt; omega⟩) := by
  intro n
  induction n with
  | zero => intro g; rfl
  | succ n ih =>
    intro g
    have h1 : catFin (2 * (n + 1)) g = g ⟨0, by omega⟩ ++ (g ⟨1, by omega⟩ ++
        catFin (2 * n) (fun i => g ⟨i.val + 2, by omega⟩)) := rfl
    rw [h1, ih (fun i => g ⟨i.val + 2, by omega⟩), ← List.append_assoc]
    simp only [catFin]
    congr 1

theorem catFin_flatMap {α β : Type} (h : α → List β) : ∀ (n : ℕ) (g : Fin n → List α),
    (catFin n g).flatMap h = catFin n (fun i => (g i).flatMap h) := by
  intro n
  induction n with
  | zero => intro g; rfl
  | succ n ih =>
    intro g
    simp only [catFin, List.flatMap_append]
    rw [ih (fun i => g i.succ)]

end GwPaper.Sg
