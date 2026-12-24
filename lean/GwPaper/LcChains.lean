-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcLadderBasic

/-!
# Part Lc: ancestor chains — structure, number and width (package `LcChains`)

Statements (ladder `L`):
* `lc_mem_anc_zero`: `cl ∈ L.lcAnc 0 v ↔ v ∈ L.bank 0 ∧ cl = ∅`.
* `lc_mem_anc_succ`: `cl ∈ L.lcAnc (k+1) v ↔ ∃ p ∈ L.bank k, v ∈ L.ch k p ∧ ∃ cl' ∈ L.lcAnc k p,
  cl = insert (lcGi k p false) cl'`.
* `lc_anc_members`: every member of a chain in `L.lcAnc k v` is `lcGi j p false` for some `j < k`, `p ∈ L.bank j`.
* `lc_anc_card`: with at most `P` parents per template (`L.ParentsLE P`), `#(L.lcAnc k v) ≤ P ^ k`.
* `lc_anc_width`: every chain in `L.lcAnc k v` has at most `k` members.
* `lc_full_card`, `lc_full_width`: `#(L.lcFull k v) ≤ P ^ k`, members of chains `≤ k + 1`;
  `lc_efull_card`, `lc_efull_width`: the same for `L.lcEFull k v`.

Proof plans.
* `lc_mem_anc_zero`, `lc_mem_anc_succ`: unfold `Ladder.lcAnc` (`simp [Ladder.lcAnc, Finset.mem_biUnion,
  Finset.mem_image, Finset.mem_filter]`, `split_ifs`); reorder the existentials.
* `lc_anc_members`: induction on `k` with `lc_mem_anc_zero` (empty chain) / `lc_mem_anc_succ`
  (`Finset.mem_insert`: the new member is `lcGi k p false` with `k < k + 1`, `p ∈ bank k`; old members by IH, `j < k`).
* `lc_anc_card`: induction on `k`. `k = 0`: card `≤ 1` (`Finset.card_singleton`, `Finset.card_empty`). Step:
  `Finset.card_biUnion_le` then `Finset.card_image_le`, the IH and `L.ParentsLE P` (`Finset.sum_le_card_nsmul` /
  `Finset.sum_le_sum` with `Finset.card_filter` bound): `∑_{p ∈ filter} P^k ≤ P · P^k = P^(k+1)` (`pow_succ`).
* `lc_anc_width`: induction, `Finset.card_insert_le`.
* `lc_full_*`, `lc_efull_*`: `Finset.card_image_le` with `lc_anc_card`; `Finset.card_insert_le` with `lc_anc_width`;
  for `lcEFull` split on `(L.egate k v).isSome` (`if_pos`/`if_neg`, `Finset.card_empty`).
-/

open GwExponent

namespace GwPaper.Lc

namespace Ladder

variable {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)

theorem lc_mem_anc_zero (v : V) (cl : Finset (LcIdx K V)) :
    cl ∈ L.lcAnc 0 v ↔ v ∈ L.bank 0 ∧ cl = ∅ := by
  classical
  unfold Ladder.lcAnc
  split_ifs with h <;> simp [h]

theorem lc_mem_anc_succ (k : ℕ) (v : V) (cl : Finset (LcIdx K V)) :
    cl ∈ L.lcAnc (k + 1) v ↔ ∃ p ∈ L.bank k, v ∈ L.ch k p ∧ ∃ cl' ∈ L.lcAnc k p,
      cl = insert (lcGi k p false) cl' := by
  classical
  simp only [Ladder.lcAnc, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hv⟩, cl', hcl', rfl⟩
    exact ⟨p, hp, hv, cl', hcl', rfl⟩
  · rintro ⟨p, hp, hv, cl', hcl', rfl⟩
    exact ⟨p, ⟨hp, hv⟩, cl', hcl', rfl⟩

theorem lc_anc_members (k : ℕ) (v : V) {cl : Finset (LcIdx K V)} (hcl : cl ∈ L.lcAnc k v) :
    ∀ i ∈ cl, ∃ j < k, ∃ p ∈ L.bank j, i = lcGi j p false := by
  induction k generalizing v cl with
  | zero =>
    obtain ⟨_, rfl⟩ := (L.lc_mem_anc_zero v cl).1 hcl
    simp
  | succ k ih =>
    obtain ⟨p, hp, _, cl', hcl', rfl⟩ := (L.lc_mem_anc_succ k v cl).1 hcl
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨k, Nat.lt_succ_self k, p, hp, rfl⟩
    · obtain ⟨j, hj, q, hq, rfl⟩ := ih p hcl' i hi
      exact ⟨j, Nat.lt_succ_of_lt hj, q, hq, rfl⟩

theorem lc_anc_card {P : ℕ} (hP : L.ParentsLE P) (k : ℕ) (v : V) : (L.lcAnc k v).card ≤ P ^ k := by
  classical
  induction k generalizing v with
  | zero =>
    unfold Ladder.lcAnc
    split_ifs <;> simp
  | succ k ih =>
    unfold Ladder.lcAnc
    refine (Finset.card_biUnion_le).trans ?_
    calc _ ≤ ∑ p ∈ (L.bank k).filter (fun p => v ∈ L.ch k p), P ^ k := by
          refine Finset.sum_le_sum fun p _ => ?_
          exact (Finset.card_image_le).trans (ih p)
      _ = ((L.bank k).filter (fun p => v ∈ L.ch k p)).card * P ^ k := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ P * P ^ k := Nat.mul_le_mul_right _ (hP k v)
      _ = P ^ (k + 1) := by ring

theorem lc_anc_width (k : ℕ) (v : V) : ∀ cl ∈ L.lcAnc k v, cl.card ≤ k := by
  induction k generalizing v with
  | zero =>
    intro cl hcl
    obtain ⟨_, rfl⟩ := (L.lc_mem_anc_zero v cl).1 hcl
    simp
  | succ k ih =>
    intro cl hcl
    obtain ⟨p, hp, _, cl', hcl', rfl⟩ := (L.lc_mem_anc_succ k v cl).1 hcl
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih p cl' hcl'))

theorem lc_full_card {P : ℕ} (hP : L.ParentsLE P) (k : ℕ) (v : V) : (L.lcFull k v).card ≤ P ^ k := by
  classical
  unfold Ladder.lcFull
  exact Finset.card_image_le.trans (L.lc_anc_card hP k v)

theorem lc_full_width (k : ℕ) (v : V) : ∀ cl ∈ L.lcFull k v, cl.card ≤ k + 1 := by
  classical
  intro cl hcl
  unfold Ladder.lcFull at hcl
  obtain ⟨cl', hcl', rfl⟩ := Finset.mem_image.1 hcl
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (L.lc_anc_width k v cl' hcl'))

theorem lc_efull_card {P : ℕ} (hP : L.ParentsLE P) (k : ℕ) (v : V) : (L.lcEFull k v).card ≤ P ^ k := by
  classical
  unfold Ladder.lcEFull
  split_ifs
  · exact Finset.card_image_le.trans (L.lc_anc_card hP k v)
  · simp

theorem lc_efull_width (k : ℕ) (v : V) : ∀ cl ∈ L.lcEFull k v, cl.card ≤ k + 1 := by
  classical
  intro cl hcl
  unfold Ladder.lcEFull at hcl
  split_ifs at hcl
  · obtain ⟨cl', hcl', rfl⟩ := Finset.mem_image.1 hcl
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (L.lc_anc_width k v cl' hcl'))
  · simp at hcl

end Ladder

end GwPaper.Lc
