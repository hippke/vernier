-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdSlpSum

/-!
# Xd: straight-line program for a matrix product (package `XdSlpMat`)

Source: bookkeeping for the circuit model of `CircDefs` (schoolbook product, `2n³` gates).

Statement (`xd_reach_matmul`): if all entries `A a c`, `B a c` (functions `(ι → ℝ) → ℝ`) are reachable after `gs`,
then `∃ hs, |hs| ≤ 2 n³` such that every entry `∑_l A a l · B l c` is reachable after `gs ++ hs`.

Proof plan (about 40 lines). `xd_reach_fintype gs (fun p y => ∑ l, A p.1 l y * B l p.2 y) (2 * n)` over
`T = Fin n × Fin n` (`Fintype.card_prod`, `Fintype.card_fin`, `2n · n² = 2 n³` by `ring`); per target
`xd_reach_dot (gs ++ hs0)` with the entries reachable after `gs ++ hs0` (`xd_reach_mono`), then
`List.append_assoc` is already in the form `gs ++ hs0 ++ hs`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem xd_reach_matmul (gs : List (Gate ι)) {n : ℕ} (A B : Fin n → Fin n → (ι → ℝ) → ℝ)
    (hA : ∀ a c, XdReach gs (A a c)) (hB : ∀ a c, XdReach gs (B a c)) :
    ∃ hs : List (Gate ι), hs.length ≤ 2 * n ^ 3 ∧
      ∀ a c, XdReach (gs ++ hs) (fun y => ∑ l, A a l y * B l c y) := by
  -- one entry of the product, after any prefix `hs0` of extra gates: a dot product with `n` terms
  have h : ∀ t : Fin n × Fin n, ∀ hs0 : List (Gate ι), ∃ hs : List (Gate ι), hs.length ≤ 2 * n ∧
      XdReach (gs ++ hs0 ++ hs) (fun y => ∑ l, A t.1 l y * B l t.2 y) := by
    intro t hs0
    obtain ⟨hs, hlen, hreach⟩ := xd_reach_dot (gs ++ hs0) (fun l => A t.1 l) (fun l => B l t.2)
      (fun l => xd_reach_mono (hA t.1 l) hs0) (fun l => xd_reach_mono (hB l t.2) hs0)
    exact ⟨hs, hlen, hreach⟩
  -- all `n * n` entries at once: `2n` gates each
  obtain ⟨hs, hlen, hreach⟩ := xd_reach_fintype gs
    (fun t : Fin n × Fin n => fun y => ∑ l, A t.1 l y * B l t.2 y) (2 * n) h
  refine ⟨hs, hlen.trans_eq ?_, fun a c => hreach (a, c)⟩
  rw [Fintype.card_prod, Fintype.card_fin]
  ring

end GwExponent.Algebra
