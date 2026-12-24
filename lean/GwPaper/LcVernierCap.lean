-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcDefs

/-!
# Part Lc: Vernier's survivor caps satisfy the cap rule (package `LcVernierCap`)

Vernier `src/select/select.c`, policy `declare`: an overflowing cluster (more than `cap_per_cluster` members) is
declared (flagged, reported as a candidate, its members are not parents); then, while a tile holds more than
`cap_per_tile` undeclared survivors, whole clusters are declared (largest first). Clusters are connected components of
"Chebyshev distance `≤` radius" among the survivors of a tile. `lcVernierDecl` models this with an arbitrary choice
`pick` for the second step (any order is allowed).

Statements:
* `lc_cluster_sub`: `lcCluster adj S v ⊆ S`.
* `lc_optMin_le_left`, `lc_optMin_le_right`: `lcOptMin a b = some c` is `≤` each present cap; `lc_optMin_some`:
  `lcOptMin a b` is `some _` whenever `a` or `b` is.
* `lc_vernierDecl_sub`: `lcVernierDecl adj tile capC capT pick S ⊆ S`.
* `lc_vernierDecl_spec`: if it is nonempty, some tile holds more than `c` survivors where `lcOptMin capC capT = some c`.
* `lc_vernier_capRule`: a ladder whose declaration rule is Vernier's (`capC k`, `capT k` per stage, any `pick k`),
  with cap `lcOptMin (capC k) (capT k)` and children in the next bank, satisfies `L.CapRule`.
* `lc_vernier_capLE`: if both caps are `≤ w` at every stage, `L.CapLE w`.

Proof plans.
* `lc_cluster_sub`: `Finset.filter_subset`.
* `lcOptMin` lemmas: `cases a <;> cases b <;> simp [lcOptMin]` (`min_le_left`, `min_le_right`).
* `lc_vernierDecl_sub`: unfold; `Finset.union_subset` (`Finset.filter_subset`; `split_ifs`:
  `Finset.inter_subset_right` then `Finset.sdiff_subset`; `Finset.empty_subset`).
* `lc_vernierDecl_spec`: `Finset.Nonempty` of a union: (i) a `v ∈ D1`: `c < #(lcCluster adj (S.filter (tile · = tile v)) v)
  ≤ #(S.filter (tile · = tile v))` (`lc_cluster_sub`, `Finset.card_le_card`), tile `t = tile v`, and the minimum
  `c' ≤ c` (`lc_optMin_some`, `lc_optMin_le_left`); (ii) the `if` branch: `c < #((S \ D1).filter _) ≤ #(S.filter _)`
  (`Finset.filter_subset_filter`, `Finset.sdiff_subset`), minimum `≤ c`. In both cases `lt_of_le_of_lt`.
* `lc_vernier_capRule`: `⟨hch, fun k S st => hdecl ▸ lc_vernierDecl_sub .., fun k S st h => …spec…⟩`
  (rewrite with `hdecl`, `hcap`).
* `lc_vernier_capLE`: `hcap`, `lc_optMin_le_left` (if `capC k = some a`, `c ≤ a ≤ w`) or the right one.
-/

open GwExponent

namespace GwPaper.Lc

theorem lc_cluster_sub {V : Type} [DecidableEq V] (adj : V → V → Prop) (S : Finset V) (v : V) :
    lcCluster adj S v ⊆ S := by
  unfold lcCluster
  classical
  exact Finset.filter_subset _ _


theorem lc_optMin_le_left {a b : Option ℕ} {c ca : ℕ} (h : lcOptMin a b = some c) (ha : a = some ca) :
    c ≤ ca := by
  subst ha
  cases b <;> simp [lcOptMin] at h
  · omega
  · omega

theorem lc_optMin_le_right {a b : Option ℕ} {c cb : ℕ} (h : lcOptMin a b = some c) (hb : b = some cb) :
    c ≤ cb := by
  subst hb
  cases a <;> simp [lcOptMin] at h
  · omega
  · omega

theorem lc_optMin_some {a b : Option ℕ} (h : a.isSome ∨ b.isSome) : ∃ c, lcOptMin a b = some c := by
  cases a <;> cases b <;> simp [lcOptMin] at h ⊢

theorem lc_vernierDecl_sub {V : Type} [DecidableEq V] (adj : V → V → Prop) (tile : V → ℕ)
    (capC capT : Option ℕ) (pick : Finset V → Finset V) (S : Finset V) :
    lcVernierDecl adj tile capC capT pick S ⊆ S := by
  unfold lcVernierDecl
  intro x hx
  simp only [Finset.mem_union, Finset.mem_filter] at hx
  rcases hx with hx | hx
  · exact hx.1
  · split_ifs at hx with h
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).1
    · simp at hx

/-- helper: the minimum of the caps is at most any present cap, and is present. -/
private lemma lcvc_min_le {capC capT : Option ℕ} {c : ℕ} (h : capC = some c ∨ capT = some c) :
    ∃ c', lcOptMin capC capT = some c' ∧ c' ≤ c := by
  have hs : capC.isSome ∨ capT.isSome := by
    rcases h with h | h <;> simp [h]
  obtain ⟨c', hc'⟩ := lc_optMin_some hs
  refine ⟨c', hc', ?_⟩
  rcases h with h | h
  · exact lc_optMin_le_left hc' h
  · exact lc_optMin_le_right hc' h

theorem lc_vernierDecl_spec {V : Type} [DecidableEq V] (adj : V → V → Prop) (tile : V → ℕ)
    (capC capT : Option ℕ) (pick : Finset V → Finset V) (S : Finset V)
    (h : (lcVernierDecl adj tile capC capT pick S).Nonempty) :
    ∃ c, lcOptMin capC capT = some c ∧ ∃ t, c < (S.filter (fun v => tile v = t)).card := by
  obtain ⟨x, hx⟩ := h
  unfold lcVernierDecl at hx
  simp only [Finset.mem_union] at hx
  rcases hx with hx | hx
  · simp only [Finset.mem_filter] at hx
    obtain ⟨hxS, c, hc, hlt⟩ := hx
    obtain ⟨c', hc', hle⟩ := lcvc_min_le (capC := capC) (capT := capT) (Or.inl hc)
    refine ⟨c', hc', tile x, ?_⟩
    have hsub : lcCluster adj (S.filter (fun w => tile w = tile x)) x ⊆ S.filter (fun w => tile w = tile x) :=
      lc_cluster_sub _ _ _
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt (Finset.card_le_card hsub))
  · split_ifs at hx with hif
    · obtain ⟨c, hc, t, hlt⟩ := hif
      obtain ⟨c', hc', hle⟩ := lcvc_min_le (capC := capC) (capT := capT) (Or.inr hc)
      refine ⟨c', hc', t, ?_⟩
      have hsub : ((S \ S.filter (fun v => ∃ c, capC = some c ∧
          c < (lcCluster adj (S.filter (fun w => tile w = tile v)) v).card)).filter (fun w => tile w = t)) ⊆
          S.filter (fun v => tile v = t) :=
        Finset.filter_subset_filter _ Finset.sdiff_subset
      exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt (Finset.card_le_card hsub))
    · simp at hx

theorem lc_vernier_capRule {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)
    (adj : V → V → Prop) (capC capT : ℕ → Option ℕ) (pick : ℕ → Finset V → Finset V)
    (hch : ∀ k v, L.ch k v ⊆ L.bank (k + 1))
    (hdecl : ∀ k S st, L.decl k S st = lcVernierDecl adj L.tile (capC k) (capT k) (pick k) S)
    (hcap : ∀ k, L.cap k = lcOptMin (capC k) (capT k)) : L.CapRule := by
  refine ⟨hch, fun k S st => ?_, fun k S st h => ?_⟩
  · rw [hdecl]
    exact lc_vernierDecl_sub _ _ _ _ _ _
  · rw [hdecl] at h
    obtain ⟨c, hc, t, ht⟩ := lc_vernierDecl_spec _ _ _ _ _ _ h
    exact ⟨c, by rw [hcap]; exact hc, t, ht⟩

theorem lc_vernier_capLE {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)
    (capC capT : ℕ → Option ℕ) (hcap : ∀ k, L.cap k = lcOptMin (capC k) (capT k)) {w : ℕ}
    (hC : ∀ k a, capC k = some a → a ≤ w) (hT : ∀ k b, capT k = some b → b ≤ w) : L.CapLE w := by
  intro k c hc
  rw [hcap] at hc
  cases ha : capC k with
  | some a => exact (lc_optMin_le_left hc ha).trans (hC k a ha)
  | none =>
    cases hb : capT k with
    | some b => exact (lc_optMin_le_right hc hb).trans (hT k b hb)
    | none => simp [ha, hb, lcOptMin] at hc

end GwPaper.Lc
