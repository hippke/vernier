-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcChains

/-!
# Part Lc: unions of one full chain per member (package `LcUnionChains`)

`L.lcUnionChains k C = C.toList.foldr (fun v acc => image₂ (· ∪ ·) (L.lcFull k v) acc) {∅}`.

Statements:
* `lc_mem_unionChains`: if `f v ∈ L.lcFull k v` for every `v ∈ C`, then `C.biUnion f ∈ L.lcUnionChains k C`.
* `lc_unionChains_mem`: every `cl ∈ L.lcUnionChains k C` is `C.biUnion f` for some `f` with `f v ∈ L.lcFull k v`
  for all `v ∈ C`.
* `lc_unionChains_card`: `#(L.lcUnionChains k C) ≤ (P ^ k) ^ #C` under `L.ParentsLE P`.
* `lc_unionChains_width`: every `cl ∈ L.lcUnionChains k C` has `#cl ≤ #C · (k + 1)`.

Proof plans. Prove list versions by induction on a list `l` with `l.Nodup` (instantiate `l = C.toList`,
`Finset.nodup_toList`, `Finset.mem_toList`, `Finset.length_toList`), for
`F l := l.foldr (fun v acc => Finset.image₂ (· ∪ ·) (L.lcFull k v) acc) {∅}` (`List.foldr_cons`, `List.foldr_nil`):
* membership: `F (v :: l) ∋ f v ∪ (l.toFinset.biUnion f)` by `Finset.mem_image₂_of_mem`; and
  `(v :: l).toFinset.biUnion f = f v ∪ l.toFinset.biUnion f` (`List.toFinset_cons`, `Finset.biUnion_insert`);
  `C.toList.toFinset = C` (`Finset.toList_toFinset`).
* converse: `Finset.mem_image₂` gives `a ∈ lcFull k v`, `b ∈ F l`; IH gives `f` on `l`; extend by `Function.update`
  (or `fun w => if w = v then a else f w`; on `l` the update does not change values since `v ∉ l` by nodup).
* card: `Finset.card_image₂_le` and `lc_full_card`, `pow_succ` / `List.length_cons`.
* width: `Finset.card_union_le`, `lc_full_width`, `Nat.succ_mul`.
-/

open GwExponent

namespace GwPaper.Lc

namespace Ladder

variable {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)

private theorem lcu_list_mem (k : ℕ) (f : V → Finset (LcIdx K V)) :
    ∀ l : List V, (∀ v ∈ l, f v ∈ L.lcFull k v) →
      l.toFinset.biUnion f ∈
        l.foldr (fun v acc => Finset.image₂ (· ∪ ·) (L.lcFull k v) acc) {∅} := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons v l ih =>
    intro h
    rw [List.foldr_cons, List.toFinset_cons, Finset.biUnion_insert]
    exact Finset.mem_image₂_of_mem (h v (by simp)) (ih (fun w hw => h w (by simp [hw])))

private theorem lcu_list_conv (k : ℕ) :
    ∀ l : List V, l.Nodup → ∀ {cl : Finset (LcIdx K V)},
      cl ∈ l.foldr (fun v acc => Finset.image₂ (· ∪ ·) (L.lcFull k v) acc) {∅} →
      ∃ f : V → Finset (LcIdx K V), (∀ v ∈ l, f v ∈ L.lcFull k v) ∧ cl = l.toFinset.biUnion f := by
  intro l
  induction l with
  | nil =>
    intro _ cl hcl
    simp only [List.foldr_nil, Finset.mem_singleton] at hcl
    exact ⟨fun _ => ∅, by simp, by simp [hcl]⟩
  | cons v l ih =>
    intro hnd cl hcl
    rw [List.foldr_cons, Finset.mem_image₂] at hcl
    obtain ⟨a, ha, b, hb, rfl⟩ := hcl
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨g, hg, rfl⟩ := ih hnd'.2 hb
    refine ⟨fun w => if w = v then a else g w, ?_, ?_⟩
    · intro w hw
      by_cases hwv : w = v
      · subst hwv; simpa using ha
      · have : w ∈ l := by simpa [hwv] using hw
        simpa [hwv] using hg w this
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      congr 1
      · simp
      · apply Finset.biUnion_congr rfl
        intro w hw
        have : w ≠ v := fun h => hnd'.1 (h ▸ List.mem_toFinset.mp hw)
        simp [this]

private theorem lcu_list_card {P : ℕ} (hP : L.ParentsLE P) (k : ℕ) :
    ∀ l : List V,
      (l.foldr (fun v acc => Finset.image₂ (· ∪ ·) (L.lcFull k v) acc)
        ({∅} : Finset (Finset (LcIdx K V)))).card ≤ (P ^ k) ^ l.length := by
  intro l
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.foldr_cons, List.length_cons, pow_succ]
    calc _ ≤ (L.lcFull k v).card * _ := Finset.card_image₂_le _ _ _
      _ ≤ (P ^ k) * ((P ^ k) ^ l.length) := Nat.mul_le_mul (L.lc_full_card hP k v) ih
      _ = _ := by ring

private theorem lcu_list_width (k : ℕ) :
    ∀ l : List V, ∀ cl ∈ l.foldr (fun v acc => Finset.image₂ (· ∪ ·) (L.lcFull k v) acc)
        ({∅} : Finset (Finset (LcIdx K V))), cl.card ≤ l.length * (k + 1) := by
  intro l
  induction l with
  | nil => intro cl hcl; simp at hcl; simp [hcl]
  | cons v l ih =>
    intro cl hcl
    rw [List.foldr_cons, Finset.mem_image₂] at hcl
    obtain ⟨a, ha, b, hb, rfl⟩ := hcl
    calc (a ∪ b).card ≤ a.card + b.card := Finset.card_union_le _ _
      _ ≤ (k + 1) + l.length * (k + 1) := Nat.add_le_add (L.lc_full_width k v a ha) (ih b hb)
      _ = (l.length + 1) * (k + 1) := by ring

theorem lc_mem_unionChains (k : ℕ) (C : Finset V) (f : V → Finset (LcIdx K V))
    (hf : ∀ v ∈ C, f v ∈ L.lcFull k v) : C.biUnion f ∈ L.lcUnionChains k C := by
  have := L.lcu_list_mem k f C.toList (fun v hv => hf v (Finset.mem_toList.mp hv))
  rwa [Finset.toList_toFinset] at this

theorem lc_unionChains_mem (k : ℕ) (C : Finset V) {cl : Finset (LcIdx K V)}
    (hcl : cl ∈ L.lcUnionChains k C) :
    ∃ f : V → Finset (LcIdx K V), (∀ v ∈ C, f v ∈ L.lcFull k v) ∧ cl = C.biUnion f := by
  obtain ⟨f, hf, h⟩ := L.lcu_list_conv k C.toList (Finset.nodup_toList C) hcl
  exact ⟨f, fun v hv => hf v (Finset.mem_toList.mpr hv), by rwa [Finset.toList_toFinset] at h⟩

theorem lc_unionChains_card {P : ℕ} (hP : L.ParentsLE P) (k : ℕ) (C : Finset V) :
    (L.lcUnionChains k C).card ≤ (P ^ k) ^ C.card := by
  have := L.lcu_list_card hP k C.toList
  rwa [Finset.length_toList] at this

theorem lc_unionChains_width (k : ℕ) (C : Finset V) :
    ∀ cl ∈ L.lcUnionChains k C, cl.card ≤ C.card * (k + 1) := by
  intro cl hcl
  have := L.lcu_list_width k C.toList cl hcl
  rwa [Finset.length_toList] at this

end Ladder

end GwPaper.Lc
