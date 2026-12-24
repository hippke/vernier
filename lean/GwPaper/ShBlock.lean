-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShDefs

/-!
# ShBlock: lists of instants expanded into blocks (`flatMap (blockOf r)`)


`blockOf r b = List.ofFn (fun a : Fin r => (b, a))`. Statements: `length_blockOf`, `mem_blockOf`,
`nodup_blockOf`, `mem_flatMap_block`, `nodup_flatMap_block`, `length_flatMap_block`,
`take_flatMap_block`, `getElem?_flatMap_block`.

## Proof plan
* `length_blockOf`: `List.length_ofFn`.
* `mem_blockOf`: `List.mem_ofFn` (`t ∈ ofFn f ↔ ∃ a, f a = t`); `t = (t.1, t.2)`.
* `nodup_blockOf`: `List.nodup_ofFn_ofInjective` with injectivity of `a ↦ (b, a)`
  (`Prod.mk.inj_left`).
* `mem_flatMap_block`: `List.mem_flatMap` + `mem_blockOf`.
* `nodup_flatMap_block`: `List.nodup_flatMap`: blocks are nodup; for `b ≠ b'` blocks are disjoint
  (`mem_blockOf`); pairwise from `List.Nodup` (`List.Pairwise.imp` on `hl : List.Pairwise (· ≠ ·) l`).
* `length_flatMap_block`: induction on `l` (`List.flatMap_cons`, `List.length_append`,
  `length_blockOf`, `Nat.mul_succ`), or `List.length_flatMap` + `List.sum_map_const`-type lemma.
* `take_flatMap_block`: induction on `l` generalising `n`; `n = 0`: both sides `[]`;
  `l = b :: l'`, `n = n' + 1`: `r * (n'+1) = r + r * n'`, `List.take_append_eq_append_take`
  (or `List.take_append` with `length_blockOf`): `take (r + r n') (blockOf b ++ rest) =
  blockOf b ++ take (r n') rest`; `l = []`: both sides `[]`.
* `getElem?_flatMap_block`: induction on `l` generalising `k`; for `b :: l'`:
  `List.getElem?_append_left` if `k < r` (then `k / r = 0`, `k % r = k`, `List.getElem?_ofFn`),
  else `List.getElem?_append_right` with index `k - r` and `(k - r) / r = k / r - 1`,
  `(k - r) % r = k % r` (`Nat.sub_mod_eq…`/`Nat.div_sub…`; or write `k = r + k'` first).
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

variable {B : Type} [DecidableEq B] {r : ℕ}

theorem length_blockOf (b : B) : (blockOf r b).length = r := by
  simp [blockOf]

theorem mem_blockOf (b : B) (t : B × Fin r) : t ∈ blockOf r b ↔ t.1 = b := by
  unfold blockOf
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro h
    exact ⟨t.2, Prod.ext h.symm rfl⟩

theorem nodup_blockOf (b : B) : (blockOf r b).Nodup := by
  unfold blockOf
  rw [List.nodup_ofFn]
  intro a a' h
  simpa using h

theorem mem_flatMap_block (l : List B) (t : B × Fin r) : t ∈ l.flatMap (blockOf r) ↔ t.1 ∈ l := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨b, hb, ht⟩
    rw [mem_blockOf] at ht
    rw [ht]
    exact hb
  · intro h
    exact ⟨t.1, h, (mem_blockOf t.1 t).2 rfl⟩

theorem nodup_flatMap_block {l : List B} (hl : l.Nodup) : (l.flatMap (blockOf r)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => nodup_blockOf x, ?_⟩
  refine List.Pairwise.imp (fun {a b} hne => ?_) hl
  show List.Disjoint (blockOf r a) (blockOf r b)
  intro t h1 h2
  exact hne (((mem_blockOf a t).1 h1).symm.trans ((mem_blockOf b t).1 h2))

theorem length_flatMap_block (l : List B) : (l.flatMap (blockOf r)).length = r * l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.flatMap_cons, List.length_append, ih, length_blockOf, List.length_cons]
    ring

theorem take_flatMap_block (l : List B) (n : ℕ) :
    (l.flatMap (blockOf r)).take (r * n) = (l.take n).flatMap (blockOf r) := by
  induction l generalizing n with
  | nil => simp
  | cons b l ih =>
    cases n with
    | zero => simp
    | succ n =>
      have h : r * (n + 1) = (blockOf r b).length + r * n := by
        rw [length_blockOf]; ring
      have hb : (blockOf r b).take ((blockOf r b).length + r * n) = blockOf r b :=
        List.take_of_length_le (Nat.le_add_right _ _)
      rw [List.flatMap_cons, h, List.take_append, hb, Nat.add_sub_cancel_left, ih n,
        List.take_succ_cons, List.flatMap_cons]

theorem getElem?_flatMap_block (hr : 0 < r) (l : List B) (k : ℕ) :
    (l.flatMap (blockOf r))[k]? = (l[k / r]?).map (fun b => (b, ⟨k % r, Nat.mod_lt k hr⟩)) := by
  induction l generalizing k with
  | nil => simp
  | cons b l ih =>
    by_cases hk : k < r
    · have h1 : k < (blockOf r b).length := by
        rw [length_blockOf]; exact hk
      rw [List.flatMap_cons, List.getElem?_append_left h1, Nat.div_eq_of_lt hk]
      simp [blockOf, hk, Nat.mod_eq_of_lt hk]
    · obtain ⟨k', rfl⟩ : ∃ k', k = r + k' := ⟨k - r, by omega⟩
      have h2 : (blockOf r b).length ≤ r + k' := by
        rw [length_blockOf]; exact Nat.le_add_right _ _
      rw [List.flatMap_cons, List.getElem?_append_right h2, length_blockOf,
        Nat.add_sub_cancel_left, ih k']
      simp [Nat.add_div_left _ hr, Nat.add_mod_left]

end GwPaper.Sg
