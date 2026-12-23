-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSketchDefs
import GwExponent.Algebra.RereadSwitchCount

/-!
# Chunk blocks of an order (package `NuSketchChunk`)

Source: TL.md Cor 2.3 proof step 2 ("cut `π_*` into `k ≤ ⌈2n/q⌉` consecutive chunks of at most `q` coordinates").

Statements (for `π` without duplicates and containing every coordinate, `1 ≤ q`):
* `nus_chunk_card`: every chunk has at most `q` coordinates.
* `nus_chunk_switches`: `switches (chunk π q) π ≤ |π| / q`.
* `nus_length_eq`: `|π| = |ι|`.

Proof plan.
* For `j ∈ π`, `π.idxOf j < |π|` (`List.idxOf_lt_length_iff`), so the clamp in `chunk` is inactive
  (`Nat.div_le_div_right`, `min_eq_left`). `nus_chunk_card`: `j ↦ π.idxOf j` is injective on `ι` (every `j ∈ π`;
  `List.idxOf_inj`), and maps the chunk `b` into `[b q, b q + q)` (`Nat.div_eq_iff`-type bounds), so the card is
  `≤ q` (`Finset.card_le_card_of_injOn` into `Finset.Ico (b*q) (b*q+q)`, `Nat.card_Ico`).
* `nus_chunk_switches`: `π = []` gives `0`; otherwise apply `switches_mono_le` (RereadSwitchCount) with
  `f j = (chunk π q j : ℕ)` and `K = |π|/q + 1`: monotone along `π` because `idxOf (π[i]) = i` for a duplicate-free
  list (`List.Nodup.idxOf_getElem`, `List.pairwise_iff_getElem`, `Nat.div_le_div_right`); `switches_le_of_fiber` may
  be needed to pass from `chunk` (a `Fin`) to its value (fibres coincide: `Fin.val_injective`).
* `nus_length_eq`: `List.Nodup.length_le_card` and `π.toFinset = univ` (`Finset.card_le_card`, `List.toFinset_card_of_nodup`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- For a duplicate-free list, the position function `idxOf` is strictly increasing along the list. -/
private theorem idxOf_pairwise_lt (π : List ι) (hnd : π.Nodup) :
    π.Pairwise (fun a b => π.idxOf a < π.idxOf b) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [hnd.idxOf_getElem _ hi, hnd.idxOf_getElem _ hj]
  exact hij

theorem nus_chunk_card (π : List ι) (hnd : π.Nodup) (hall : ∀ j, j ∈ π) {q : ℕ} (hq : 1 ≤ q)
    (b : Fin (π.length / q + 1)) : (univ.filter (fun j => chunk π q j = b)).card ≤ q := by
  have hqpos : 0 < q := by omega
  have hmaps : Set.MapsTo (fun j => π.idxOf j) (univ.filter (fun j => chunk π q j = b) : Set ι)
      (Finset.Ico ((b : ℕ) * q) ((b : ℕ) * q + q) : Set ℕ) := by
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hlt : π.idxOf j < π.length := List.idxOf_lt_length_iff.2 (hall j)
    have hval : π.idxOf j / q = (b : ℕ) := by
      have h := congrArg Fin.val hj
      simp only [chunk, Fin.val_mk] at h
      rwa [min_eq_left (Nat.div_le_div_right hlt.le)] at h
    simp only [Finset.mem_coe, Finset.mem_Ico]
    constructor
    · rw [← hval]
      exact Nat.div_mul_le_self _ _
    · rw [← hval]
      have h2 := Nat.lt_mul_div_succ (π.idxOf j) hqpos
      rw [mul_add, mul_one] at h2
      have h3 : q * (π.idxOf j / q) = π.idxOf j / q * q := Nat.mul_comm _ _
      linarith
  have hinj : Set.InjOn (fun j => π.idxOf j) (univ.filter (fun j => chunk π q j = b) : Set ι) := by
    intro j1 _ j2 _ h
    exact (List.idxOf_inj (hall j1)).1 h
  have hcard := Finset.card_le_card_of_injOn (fun j => π.idxOf j) hmaps hinj
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
  exact hcard

theorem nus_chunk_switches (π : List ι) (hnd : π.Nodup) (hall : ∀ j, j ∈ π) {q : ℕ} (hq : 1 ≤ q) :
    switches (chunk π q) π ≤ π.length / q := by
  by_cases hne : π = []
  · subst hne
    simp [switches_nil]
  · have hmono : π.Pairwise (fun a b => (chunk π q a : ℕ) ≤ (chunk π q b : ℕ)) := by
      refine (idxOf_pairwise_lt π hnd).imp ?_
      intro a b h
      simp only [chunk, Fin.val_mk]
      exact min_le_min (Nat.div_le_div_right h.le) le_rfl
    have hK : ∀ a ∈ π, (chunk π q a : ℕ) < π.length / q + 1 := fun a _ => (chunk π q a).isLt
    have h1 := switches_mono_le (fun j => (chunk π q j : ℕ)) π (π.length / q + 1) hne hmono hK
    have h2 := switches_le_of_fiber (chunk π q) (fun j => (chunk π q j : ℕ)) π
      (fun a _ b _ h => Fin.ext h)
    omega

theorem nus_length_eq (π : List ι) (hnd : π.Nodup) (hall : ∀ j, j ∈ π) : π.length = Fintype.card ι := by
  have htf : π.toFinset = univ := by
    ext j
    simp [hall j]
  have h2 := List.toFinset_card_of_nodup hnd
  rw [htf, card_univ] at h2
  exact h2.symm

end GwExponent.Algebra
