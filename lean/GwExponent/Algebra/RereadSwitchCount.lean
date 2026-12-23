-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadDefs

/-!
# Counting block switches along lists (package `RereadSwitchCount`)

Source: PIPE2.md Cor. 2.2 and TWOPASS.md Prop. A4 ("every row crosses k squares, so c_i ≤ k q"; "each residue sweep
crosses K intervals"), REREAD.md Thm 2 (epochs are visited in increasing order).

Statements (`switches blk L` = number of adjacent pairs of `L` in different blocks, `Streaming/Defs.lean`).
* `switches_nil`, `switches_singleton`, `switches_cons_cons` (the recursion).
* `switches_le_of_fiber`: if `f a = f b → blk a = blk b` for `a, b ∈ L`, then `switches blk L ≤ switches f L`.
* `switches_mono_le`: if `f : ι → ℕ` is non-decreasing along `L` (`L.Pairwise (fun a b => f a ≤ f b)`), takes values
  `< K` on `L`, and `L ≠ []`, then `switches f L + 1 ≤ K`.
* `switches_flatMap_bothBits`: if `blk (l, 0) = blk (l, 1)` for all `l`, then
  `switches blk (L.flatMap bothBits) = switches (fun l => blk (l, 0)) L`.

Proof plan.
* `switches_cons_cons`: unfold `switches`; `List.zip_cons_cons`, `List.tail_cons`, `List.filter_cons`, `split_ifs`
  (copy the private lemma of `Streaming/Simulation.lean` l. 99).
* `switches_le_of_fiber`: induction on `L` with `switches_cons_cons`: each counted pair for `blk` is counted for `f`
  (contrapositive of the hypothesis), `split_ifs`, `omega`.
* `switches_mono_le`: strengthen to `switches f L + f (L.head) + 1 ≤ f (L.getLast) + 1` ... simplest:
  prove `switches f (a :: L) + f a ≤ f (last)` for non-decreasing lists by induction (each switch raises `f` by
  `≥ 1`: `f a < f b` when `f a ≠ f b` and `f a ≤ f b`), then `f last < K` (copy the private
  `switches_add_le` of `Streaming/Main.lean` l. 35, which is the same with `Fin K` labels).
* `switches_flatMap_bothBits`: induction on `L`: `(l :: L).flatMap bothBits = (l,0) :: (l,1) :: L.flatMap bothBits`;
  the pair `((l,0),(l,1))` is never counted; the pair `((l,1),(l',0))` is counted iff `blk (l,0) ≠ blk (l',0)`.
  `switches_cons_cons` twice, case `L = []` separately.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [DecidableEq κ]

/-- The empty word has no switches. -/
theorem switches_nil (blk : ι → κ) : switches blk ([] : List ι) = 0 := by
  simp [switches]

/-- A one-letter word has no switches. -/
theorem switches_singleton (blk : ι → κ) (a : ι) : switches blk [a] = 0 := by
  simp [switches]

/-- Switching blocks at the head of a word counts one switch exactly when the blocks differ. -/
theorem switches_cons_cons (blk : ι → κ) (a b : ι) (t : List ι) :
    switches blk (a :: b :: t) = (if blk a = blk b then 0 else 1) + switches blk (b :: t) := by
  unfold switches
  by_cases h : blk a = blk b
  · simp [h]
  · simp [h, Nat.add_comm]

/-- A partition finer than `f` (equal `f`-values force equal blocks) has no more switches than `f`. -/
theorem switches_le_of_fiber {κ' : Type*} [DecidableEq κ'] (blk : ι → κ) (f : ι → κ') (L : List ι)
    (hf : ∀ a ∈ L, ∀ b ∈ L, f a = f b → blk a = blk b) : switches blk L ≤ switches f L := by
  induction L with
  | nil => simp [switches_nil]
  | cons a t ih =>
    cases t with
    | nil => simp [switches_singleton]
    | cons b s =>
      rw [switches_cons_cons, switches_cons_cons]
      have ih' := ih (fun x hx y hy h => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h)
      have key : (if blk a = blk b then 0 else 1) ≤ (if f a = f b then 0 else 1) := by
        by_cases h : f a = f b
        · rw [if_pos h, if_pos (hf a (by simp) b (by simp) h)]
        · rw [if_neg h]
          split_ifs <;> simp
      omega

/-- Auxiliary: for a non-decreasing word `a :: t` bounded by `M`, its switch count plus `f a` is at most `M`. -/
private theorem switches_add_le_of_mono (f : ι → ℕ) :
    ∀ (t : List ι) (a : ι) (M : ℕ),
      (a :: t).Pairwise (fun x y => f x ≤ f y) → (∀ x ∈ a :: t, f x ≤ M) →
      switches f (a :: t) + f a ≤ M
  | [], a, M, _, hM => by
    simpa [switches] using hM a (by simp)
  | b :: u, a, M, hP, hM => by
    have hP' := List.pairwise_cons.1 hP
    have hab : f a ≤ f b := hP'.1 b (by simp)
    have ih := switches_add_le_of_mono f u b M hP'.2 (fun x hx => hM x (by simp [hx]))
    have hbM : f b ≤ M := hM b (by simp)
    rw [switches_cons_cons]
    by_cases h : f a = f b
    · rw [if_pos h]
      omega
    · rw [if_neg h]
      have hlt : f a + 1 ≤ f b := by omega
      omega

/-- A non-decreasing `f` with values `< K` on a nonempty word forces at most `K - 1` switches. -/
theorem switches_mono_le (f : ι → ℕ) (L : List ι) (K : ℕ) (hne : L ≠ [])
    (hmono : L.Pairwise (fun a b => f a ≤ f b)) (hK : ∀ a ∈ L, f a < K) :
    switches f L + 1 ≤ K := by
  obtain ⟨a, t, rfl⟩ : ∃ a t, L = a :: t := by
    cases L with
    | nil => exact absurd rfl hne
    | cons a t => exact ⟨a, t, rfl⟩
  have key := switches_add_le_of_mono f t a (K - 1) hmono (fun x hx => by
    have := hK x hx
    omega)
  have := hK a (by simp)
  omega

/-- Expanding each letter into its two bit-coordinates does not change the switch count, provided the
two coordinates of a letter lie in the same block. -/
theorem switches_flatMap_bothBits {m : ℕ} (blk : CIdx m → κ) (hblk : ∀ l, blk (l, 0) = blk (l, 1))
    (L : List (Fin (m ^ 3))) :
    switches blk (L.flatMap bothBits) = switches (fun l => blk (l, 0)) L := by
  induction L with
  | nil => simp [switches_nil]
  | cons l t ih =>
    cases t with
    | nil =>
      simp [bothBits, switches, hblk]
    | cons l' s =>
      have e1 : ((l :: l' :: s).flatMap bothBits)
          = (l, 0) :: (l, 1) :: (l', 0) :: (l', 1) :: (s.flatMap bothBits) := by
        simp [bothBits]
      have e2 : ((l' :: s).flatMap bothBits) = (l', 0) :: (l', 1) :: (s.flatMap bothBits) := by
        simp [bothBits]
      rw [e2] at ih
      rw [e1, switches_cons_cons, switches_cons_cons, ih, switches_cons_cons, ← hblk l]
      simp

end GwExponent.Algebra
