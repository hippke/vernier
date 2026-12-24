-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgDefs

/-!
# Classical reversible gates: involution, reversal, frame (package `QgCGate`)

Statements.
* every classical gate is an involution on bit strings (`CGate.act_act`);
* `(C ++ D).act = D.act ∘ C.act`; the reversed circuit inverts the circuit (`act_reverse_act`, `act_act_reverse`);
* frame: a gate changes at most its target, which is one of its wires; a circuit leaves every wire it does not
  mention unchanged, and commutes with setting such a wire.

Source: standard; used by Bennett's construction (the quantum-search notes, sect. 2, "Keep discarded bits or compute-copy-uncompute").

Proof plan.
1. `act_act`: `cases g`; for `not`: `Function.update_idem`, `Function.update_eq_self`, `Bool.not_not`
   (`funext w; by_cases w = a; simp [Function.update_apply, *]`). For `cnot a b`: `split_ifs`; if `a ≠ b`, the value on `a`
   is unchanged by the update (`Function.update_of_ne`), so the second toggle cancels (`Bool.xor_assoc`,
   `Bool.xor_self`, `Bool.xor_false`). Same for `tof` with `c ≠ a`, `c ≠ b`.
2. `act_append`: `List.foldl_append`. `act_nil`, `act_cons`: `List.foldl`.
3. `act_reverse_act`: induction on `C` (`List.reverse_cons`, `act_append`, `act_act`); `act_act_reverse` from it applied to
   `C.reverse` (`List.reverse_reverse`).
4. `act_of_ne_target`: `cases g; simp [CGate.act, CGate.target]; split_ifs; simp [Function.update_of_ne, *]`.
5. `target_mem_wires`: `cases g <;> simp [CGate.target, CGate.wires]`.
6. `act_of_not_mem`: induction on `C` generalising `x`, using 4 and 5.
7. `act_update_of_not_mem` (gate): `cases g`, `funext`, `Function.update_apply`, the hypothesis gives `w ≠` each wire;
   circuit version by induction.
-/

namespace GwPaper.Qg

variable {α : Type*} [DecidableEq α]

theorem CGate.act_act (g : CGate α) (x : α → Bool) : g.act (g.act x) = x := by
  cases g with
  | not a =>
    funext w
    by_cases h : w = a
    · subst h; simp [CGate.act, Function.update_apply]
    · simp [CGate.act, Function.update_apply, h]
  | cnot a b =>
    by_cases hab : a = b
    · subst hab; simp [CGate.act]
    · have h1 : ∀ y : α → Bool, (CGate.cnot a b).act y = Function.update y b (xor (y b) (y a)) := by
        intro y; simp [CGate.act, hab]
      rw [h1, h1]
      funext w
      by_cases hw : w = b
      · subst hw
        simp [Function.update_apply, hab, Bool.xor_assoc]
      · simp [Function.update_apply, hw]
  | tof a b c =>
    by_cases h : c = a ∨ c = b
    · simp [CGate.act, h]
    · have ha : c ≠ a := fun e => h (Or.inl e)
      have hb : c ≠ b := fun e => h (Or.inr e)
      have h1 : ∀ y : α → Bool, (CGate.tof a b c).act y = Function.update y c (xor (y c) (y a && y b)) := by
        intro y; simp [CGate.act, h]
      rw [h1, h1]
      funext w
      by_cases hw : w = c
      · subst hw
        simp [Function.update_apply, ha.symm, hb.symm, Bool.xor_assoc]
      · simp [Function.update_apply, hw]

theorem CCircuit.act_nil (x : α → Bool) : CCircuit.act ([] : CCircuit α) x = x := by
  simp [CCircuit.act]

theorem CCircuit.act_cons (g : CGate α) (C : CCircuit α) (x : α → Bool) :
    CCircuit.act (g :: C) x = C.act (g.act x) := by
  rfl

theorem CCircuit.act_append (C D : CCircuit α) (x : α → Bool) :
    CCircuit.act (C ++ D) x = D.act (C.act x) := by
  simp [CCircuit.act, List.foldl_append]

theorem CCircuit.act_reverse_act (C : CCircuit α) (x : α → Bool) :
    CCircuit.act C.reverse (C.act x) = x := by
  induction C generalizing x with
  | nil => simp [CCircuit.act]
  | cons g C ih =>
    rw [List.reverse_cons, CCircuit.act_cons, CCircuit.act_append, ih (g.act x)]
    exact CGate.act_act g x

theorem CCircuit.act_act_reverse (C : CCircuit α) (x : α → Bool) :
    C.act (CCircuit.act C.reverse x) = x := by
  have h := CCircuit.act_reverse_act C.reverse x
  rwa [List.reverse_reverse] at h

theorem CGate.target_mem_wires (g : CGate α) : g.target ∈ g.wires := by
  cases g <;> simp [CGate.target, CGate.wires]

theorem CGate.act_of_ne_target (g : CGate α) (x : α → Bool) (w : α) (hw : w ≠ g.target) :
    g.act x w = x w := by
  cases g with
  | not a =>
    simp only [CGate.target] at hw
    simp [CGate.act, Function.update_apply, hw]
  | cnot a b =>
    simp only [CGate.target] at hw
    by_cases hab : a = b
    · simp [CGate.act, hab]
    · simp [CGate.act, hab, Function.update_apply, hw]
  | tof a b c =>
    simp only [CGate.target] at hw
    by_cases h : c = a ∨ c = b
    · simp [CGate.act, h]
    · simp [CGate.act, h, Function.update_apply, hw]

theorem CCircuit.act_of_not_mem (C : CCircuit α) (x : α → Bool) (w : α) (hw : ∀ g ∈ C, w ∉ g.wires) :
    C.act x w = x w := by
  induction C generalizing x with
  | nil => simp [CCircuit.act]
  | cons g C ih =>
    rw [CCircuit.act_cons, ih (g.act x) (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg'))]
    have hne : w ≠ g.target := fun e =>
      hw g List.mem_cons_self (e ▸ CGate.target_mem_wires g)
    exact CGate.act_of_ne_target g x w hne

theorem CCircuit.act_of_ne_targets (C : CCircuit α) (x : α → Bool) (w : α) (hw : ∀ g ∈ C, w ≠ g.target) :
    C.act x w = x w := by
  induction C generalizing x with
  | nil => simp [CCircuit.act]
  | cons g C ih =>
    rw [CCircuit.act_cons, ih (g.act x) (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg'))]
    exact CGate.act_of_ne_target g x w (hw g List.mem_cons_self)

theorem CGate.act_update_of_not_mem (g : CGate α) (x : α → Bool) (w : α) (b : Bool) (hw : w ∉ g.wires) :
    g.act (Function.update x w b) = Function.update (g.act x) w b := by
  funext y
  cases g <;> simp only [CGate.wires, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at hw <;>
    by_cases hy : y = w <;>
    simp_all [CGate.act, Function.update_apply] <;> split_ifs <;> simp_all [Function.update_apply]

theorem CCircuit.act_update_of_not_mem (C : CCircuit α) (x : α → Bool) (w : α) (b : Bool)
    (hw : ∀ g ∈ C, w ∉ g.wires) :
    C.act (Function.update x w b) = Function.update (C.act x) w b := by
  induction C generalizing x with
  | nil => simp [CCircuit.act]
  | cons g C ih =>
    rw [CCircuit.act_cons, CCircuit.act_cons, CGate.act_update_of_not_mem g x w b (hw g List.mem_cons_self),
      ih (g.act x) (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg'))]

end GwPaper.Qg
