-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrDefs
import GwExponent.Algebra.CircInterp

/-!
# Operands and gate steps in the squarefree semantics (package `StrOpd`)

Proof plan. All from part `Circ`'s `Interp` lemmas: `Interp.opd_pre_gate`, `Interp.val_eq_step`, `Interp.val_of_le`.
- `sqVal_of_ge`: `val_of_le`, `sqI.zero = fun _ => 0`.
- `sqOpd_var`, `sqOpd_const`: `rfl` (`sqI.var`, `sqI.const`).
- `sqOpd_gate`: `opd_pre_gate`.
- `sqOpd_big`: cases on `o`; `var`: `T = {i}` contradicts `2 ≤ |T|` (`Finset.card_singleton`), sum of `opdG = 0`
  terms; `const`: `T = ∅` contradicts; `gate k`: `opdG` is the indicator of `k`, `Finset.sum_ite_eq'` with
  membership `k ∈ range t ↔ k < t`, matching `sqOpd_gate`.
- `sqVal_add`, `sqVal_mul`: `g < C.gates.length` from `List.getElem?_eq_some_iff`; `val_eq_step`; unfold `Interp.step`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sqVal_of_ge (C : Circuit ι) {g : ℕ} (hg : C.size ≤ g) (T : Finset ι) : sqVal C g T = 0 := by
  unfold sqVal
  rw [Interp.val_of_le sqI C.gates hg]
  rfl

theorem sqOpd_var (C : Circuit ι) (t : ℕ) (i : ι) (T : Finset ι) :
    sqOpd C t (.var i) T = if T = {i} then 1 else 0 := by
  rfl

theorem sqOpd_const (C : Circuit ι) (t : ℕ) (c : ℝ) (T : Finset ι) :
    sqOpd C t (.const c) T = if T = ∅ then c else 0 := by
  rfl

theorem sqOpd_gate (C : Circuit ι) (t k : ℕ) (T : Finset ι) :
    sqOpd C t (.gate k) T = if k < t then sqVal C k T else 0 := by
  unfold sqOpd sqVal
  rw [Interp.opd_pre_gate]
  split_ifs <;> rfl

theorem sqOpd_big (C : Circuit ι) (t : ℕ) (o : Opd ι) {T : Finset ι} (hT : 2 ≤ T.card) :
    sqOpd C t o T = ∑ g ∈ range t, opdG o g * sqVal C g T := by
  have hne : ∀ x : ι, T ≠ {x} := fun x h => by
    rw [h, Finset.card_singleton] at hT; omega
  cases o with
  | var i => simp [sqOpd_var, hne i, opdG]
  | const c =>
    have hT0 : T ≠ ∅ := by
      intro h; rw [h, Finset.card_empty] at hT; omega
    simp [sqOpd_const, hT0, opdG]
  | gate k => simp [sqOpd_gate, opdG, Finset.sum_ite_eq, Finset.mem_range]

theorem sqVal_add {C : Circuit ι} {g : ℕ} {a b : Opd ι} (hg : C.gates[g]? = some (Gate.add a b))
    (T : Finset ι) : sqVal C g T = sqOpd C g a T + sqOpd C g b T := by
  have hlt : g < C.gates.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hg
    cases hg
  have hgs : C.gates[g] = Gate.add a b := by
    rw [List.getElem?_eq_getElem hlt] at hg
    exact Option.some.inj hg
  unfold sqVal sqOpd
  rw [Interp.val_eq_step sqI C.gates hlt, hgs]
  rfl

theorem sqVal_mul {C : Circuit ι} {g : ℕ} {a b : Opd ι} (hg : C.gates[g]? = some (Gate.mul a b))
    (T : Finset ι) : sqVal C g T = sconv (sqOpd C g a) (sqOpd C g b) T := by
  have hlt : g < C.gates.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hg
    cases hg
  have hgs : C.gates[g] = Gate.mul a b := by
    rw [List.getElem?_eq_getElem hlt] at hg
    exact Option.some.inj hg
  unfold sqVal sqOpd
  rw [Interp.val_eq_step sqI C.gates hlt, hgs]
  rfl

end GwExponent.Algebra
