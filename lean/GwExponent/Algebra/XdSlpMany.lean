-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdSlpBase

/-!
# Xd: straight-line programs, many targets one after another (package `XdSlpMany`)

Source: bookkeeping for the circuit model of `CircDefs`. If every target `F t` can be computed with at most `c`
further gates after ANY extension of `gs`, then all targets of a list (or a finite type) can be computed together
with `c` gates each.

Statements.
* `xd_reach_many` (list `L`): `(∀ t ∈ L, ∀ hs0, ∃ hs, |hs| ≤ c ∧ XdReach (gs ++ hs0 ++ hs) (F t)) →
  ∃ hs, |hs| ≤ c · |L| ∧ ∀ t ∈ L, XdReach (gs ++ hs) (F t)`.
* `xd_reach_fintype` (finite type `T`): the same with `|T|` and all `t : T`.

Proof plan (about 70 lines).
* `xd_reach_many`: induction on `L` generalizing nothing but with the statement strengthened to an arbitrary prefix
  extension: prove `∀ hs0, ∃ hs, |hs| ≤ c · |L| ∧ ∀ t ∈ L, XdReach (gs ++ hs0 ++ hs) (F t)` by induction on `L`
  (`List.mem_cons`, `List.length_cons`). Step `t :: L`: `h t _ hs0` gives `hs1`; IH at the prefix `hs0 ++ hs1`
  gives `hs2`; take `hs1 ++ hs2` (`List.append_assoc`); the target `t` stays reachable by `xd_reach_mono`;
  `c + c · |L| = c · (|L| + 1)` (`Nat.mul_succ`, `omega`/`ring`). Finally `hs0 = []` (`List.append_nil`).
* `xd_reach_fintype`: `xd_reach_many` with `L := (Finset.univ : Finset T).toList`
  (`Finset.length_toList`, `Finset.card_univ`, `Finset.mem_toList`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Strengthened form of `xd_reach_many` with an arbitrary prefix `hs0` appended before the new gates.
Induction on the list: the head target is reached from `gs ++ hs0` by `h`, the tail from `gs ++ (hs0 ++ hs1)`. -/
private theorem xd_reach_many_aux {T : Type*} (gs : List (Gate ι)) (F : T → (ι → ℝ) → ℝ) (c : ℕ)
    (L : List T) : (∀ t ∈ L, ∀ hs0 : List (Gate ι), ∃ hs : List (Gate ι), hs.length ≤ c ∧
      XdReach (gs ++ hs0 ++ hs) (F t)) →
    ∀ hs0 : List (Gate ι), ∃ hs : List (Gate ι), hs.length ≤ c * L.length ∧
      ∀ t ∈ L, XdReach (gs ++ hs0 ++ hs) (F t) := by
  induction L with
  | nil => intro _ hs0; exact ⟨[], by simp, by simp⟩
  | cons t L ih =>
    intro h hs0
    obtain ⟨hs1, h1len, h1⟩ := h t (by simp) hs0
    obtain ⟨hs2, h2len, h2⟩ :=
      ih (fun t' ht' => h t' (by simp [ht'])) (hs0 ++ hs1)
    refine ⟨hs1 ++ hs2, ?_, ?_⟩
    · rw [List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
    · intro t' ht'
      rcases List.mem_cons.mp ht' with rfl | ht'
      · simpa [List.append_assoc] using xd_reach_mono h1 hs2
      · simpa [List.append_assoc] using h2 t' ht'

theorem xd_reach_many {T : Type*} (gs : List (Gate ι)) (L : List T) (F : T → (ι → ℝ) → ℝ) (c : ℕ)
    (h : ∀ t ∈ L, ∀ hs0 : List (Gate ι), ∃ hs : List (Gate ι), hs.length ≤ c ∧
      XdReach (gs ++ hs0 ++ hs) (F t)) :
    ∃ hs : List (Gate ι), hs.length ≤ c * L.length ∧ ∀ t ∈ L, XdReach (gs ++ hs) (F t) := by
  obtain ⟨hs, hl, hr⟩ := xd_reach_many_aux gs F c L h []
  exact ⟨hs, hl, by simpa using hr⟩

theorem xd_reach_fintype {T : Type*} [Fintype T] (gs : List (Gate ι)) (F : T → (ι → ℝ) → ℝ) (c : ℕ)
    (h : ∀ t, ∀ hs0 : List (Gate ι), ∃ hs : List (Gate ι), hs.length ≤ c ∧
      XdReach (gs ++ hs0 ++ hs) (F t)) :
    ∃ hs : List (Gate ι), hs.length ≤ c * Fintype.card T ∧ ∀ t, XdReach (gs ++ hs) (F t) := by
  obtain ⟨hs, hl, hr⟩ := xd_reach_many gs (Finset.univ : Finset T).toList F c (fun t _ => h t)
  refine ⟨hs, ?_, fun t => hr t (Finset.mem_toList.mpr (Finset.mem_univ t))⟩
  rw [Finset.length_toList, Finset.card_univ] at hl
  exact hl

end GwExponent.Algebra
