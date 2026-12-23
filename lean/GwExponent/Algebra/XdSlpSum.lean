-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdSlpMany

/-!
# Xd: straight-line programs for sums and dot products (package `XdSlpSum`)

Source: bookkeeping for the circuit model of `CircDefs`.

Statements.
* `xd_reach_sum` (`m` functions reachable after `gs`): `∃ hs, |hs| = m ∧ XdReach (gs ++ hs) (∑_i F i)`
  (`m` addition gates, starting from the constant `0`).
* `xd_reach_dot`: `∃ hs, |hs| ≤ 2m ∧ XdReach (gs ++ hs) (∑_i F i · G i)`.

Proof plan (about 90 lines).
* `xd_reach_sum`: induction on `m` with `Fin.sum_univ_castSucc`. `m = 0`: `hs = []`, operand `const 0`
  (`xd_comp_const`, `Finset.univ_eq_empty`, `List.append_nil`). Step: IH for `F ∘ Fin.castSucc` gives `hs` and an
  operand `o` for `∑_{i<m} F i`; the last summand has an operand `o'` after `gs` (`h (Fin.last m)`), still valid after
  `gs ++ hs` (`xd_comp_mono`); append `add o o'` (`xd_comp_add`), `hs ++ [add o o']` of length `m + 1`
  (`List.append_assoc`).
* `xd_reach_dot`: first the `m` products: `xd_reach_fintype gs (fun i y => F i y * G i y) 1`, per target one
  `mul` gate (`xd_comp_mul` with operands from `xd_comp_mono` of the operands of `F i`, `G i` after `gs ++ hs0`);
  this gives `hs1`, `|hs1| ≤ m`. Then `xd_reach_sum` after `gs ++ hs1` gives `hs2`, `|hs2| = m`; take `hs1 ++ hs2`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `m` addition gates compute the sum of `m` functions that are each reachable after `gs`. -/
theorem xd_reach_sum (gs : List (Gate ι)) {m : ℕ} (F : Fin m → (ι → ℝ) → ℝ)
    (h : ∀ i, XdReach gs (F i)) :
    ∃ hs : List (Gate ι), hs.length = m ∧ XdReach (gs ++ hs) (fun y => ∑ i, F i y) := by
  induction m with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    rw [List.append_nil]
    have e : (fun y => ∑ i : Fin 0, F i y) = fun _ => (0 : ℝ) := by
      funext y
      simp
    rw [e]
    exact ⟨_, xd_comp_const gs 0⟩
  | succ n ih =>
    obtain ⟨hs, hlen, hR⟩ := ih (fun i => F i.castSucc) (fun i => h i.castSucc)
    obtain ⟨o, ho⟩ := hR
    obtain ⟨o', ho'⟩ := xd_reach_mono (h (Fin.last n)) hs
    refine ⟨hs ++ [Gate.add o o'], ?_, ?_⟩
    · simp [hlen]
    · rw [← List.append_assoc]
      have e : (fun y => ∑ i : Fin (n + 1), F i y)
          = fun y => (∑ i : Fin n, F i.castSucc y) + F (Fin.last n) y := by
        funext y
        exact Fin.sum_univ_castSucc _
      rw [e]
      exact ⟨_, xd_comp_add ho ho'⟩

/-- `2m` gates compute the dot product `∑ i, F i y * G i y`: `m` products, then `m` additions. -/
theorem xd_reach_dot (gs : List (Gate ι)) {m : ℕ} (F G : Fin m → (ι → ℝ) → ℝ)
    (hF : ∀ i, XdReach gs (F i)) (hG : ∀ i, XdReach gs (G i)) :
    ∃ hs : List (Gate ι), hs.length ≤ 2 * m ∧ XdReach (gs ++ hs) (fun y => ∑ i, F i y * G i y) := by
  -- one product gate per index, computed after any extension of `gs`
  have hprod : ∃ hs1 : List (Gate ι), hs1.length ≤ 1 * m ∧
      ∀ i, XdReach (gs ++ hs1) (fun y => F i y * G i y) := by
    obtain ⟨hs1, hl1, hr1⟩ := xd_reach_fintype gs (fun i y => F i y * G i y) 1 (by
      intro i hs0
      obtain ⟨oF, hoF⟩ := hF i
      obtain ⟨oG, hoG⟩ := hG i
      exact ⟨[Gate.mul oF oG], by simp, _,
        xd_comp_mul (xd_comp_mono hoF hs0) (xd_comp_mono hoG hs0)⟩)
    refine ⟨hs1, ?_, fun i => hr1 i⟩
    simpa [Fintype.card_fin] using hl1
  obtain ⟨hs1, hl1, hr1⟩ := hprod
  obtain ⟨hs2, hl2, hr2⟩ := xd_reach_sum (gs ++ hs1) (fun i y => F i y * G i y) hr1
  refine ⟨hs1 ++ hs2, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · rw [← List.append_assoc]
    exact hr2

end GwExponent.Algebra
