-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabInterp

/-!
# Uniqueness of root paths under fan-out one (package `StabWalk`, STABLE Thm 3.1 proof step (ii))

Source: STABLE.md Thm 3.1 (ii): "Its root path γ_v is unique (fan-out 1)". Two full down-paths from the output (every step lands on a
valid gate) that visit only gates of formal degree `> k0` and end at the same gate are equal.

Proof plan. Auxiliary facts: `walk` visits strictly decreasing gate indices (each step goes to a valid reference `k' < k`), its head is the
output gate. Induction on `ρ.length + ρ'.length` from the end (or reverse both walks): let `v` be the common last gate. If one path is
`[]`, `v` is the output gate; the other path's last step is a valid reference to `v` from a gate `t > v`, so `fanout C v ≥ 2`
(output use + that use; `fanout` counts per operand slot), contradicting `TFC` (`v ∈ Vset`). Otherwise both last steps are uses of `v`
by gates `t, t'` through slots `s, s'`; `fanout C v ≤ 1` forces `t = t'` and `s = s'` (two distinct (gate, slot) uses, or a use
by both slots of one gate, would give `fanout ≥ 2`: split the sum in `fanout` with `Finset.add_sum_erase`/`Finset.single_le_sum`).
Remove the last step (`List.dropLast`; `walk` of the prefix = `dropLast` of the walk) and recurse (the prefixes end at `t ∈ Vset`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operand that the bit `s` selects in a gate (the same choice as in `walk`). -/
private def selOpd : Gate ι → Bool → Opd ι
  | .add a b, s => if s then b else a
  | .mul a b, s => if s then b else a

/-- Unfolding of `walk` at a valid gate reference after a step. -/
private theorem walk_cons_gate (C : Circuit ι) (s : Bool) (ρ : List Bool) {pos k : ℕ} {G : Gate ι}
    (hk : k < pos) (hG : C.gates[k]? = some G) :
    walk C (s :: ρ) pos (.gate k) = k :: walk C ρ k (selOpd G s) := by
  cases G <;> simp [walk, hk, hG, selOpd]

/-- Unfolding of `walk` with an empty path. -/
private theorem walk_nil_gate (C : Circuit ι) {pos k : ℕ} (hk : k < pos) :
    walk C [] pos (.gate k) = [k] := by
  simp [walk, hk]

/-- Unfolding of `walk` at a gate index that is not a gate of the circuit. -/
private theorem walk_gate_none (C : Circuit ι) (s : Bool) (ρ : List Bool) {pos k : ℕ}
    (hG : C.gates[k]? = none) : walk C (s :: ρ) pos (.gate k) = if k < pos then [k] else [] := by
  simp [walk, hG]

/-- Every gate of a down-path lies below the position it is read at. -/
private theorem walk_lt (C : Circuit ι) : ∀ (ρ : List Bool) (pos : ℕ) (o : Opd ι) {g : ℕ},
    g ∈ walk C ρ pos o → g < pos := by
  intro ρ
  induction ρ with
  | nil =>
    intro pos o g hg
    cases o with
    | gate k =>
      by_cases hk : k < pos
      · rw [walk_nil_gate C hk] at hg
        simp at hg
        omega
      · simp [walk, hk] at hg
    | var i => simp [walk] at hg
    | const c => simp [walk] at hg
  | cons s ρ ih =>
    intro pos o g hg
    cases o with
    | gate k =>
      by_cases hk : k < pos
      · cases hG : C.gates[k]? with
        | none =>
          rw [walk_gate_none C s ρ hG, if_pos hk] at hg
          simp at hg
          omega
        | some G =>
          rw [walk_cons_gate C s ρ hk hG] at hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact hk
          · exact lt_trans (ih _ _ hg) hk
      · simp [walk, hk] at hg
    | var i => simp [walk] at hg
    | const c => simp [walk] at hg

/-- Splitting off the last step of a down-path: the walk of `ρ ++ [s]` is the walk of `ρ` followed by one more gate
reference, and the last gate of the walk of `ρ` uses that reference through the slot selected by `s`. -/
private theorem walk_snoc (C : Circuit ι) : ∀ (ρ : List Bool) (pos : ℕ) (o : Opd ι) (s : Bool),
    (walk C (ρ ++ [s]) pos o).length = ρ.length + 2 →
    ∃ g G x, walk C (ρ ++ [s]) pos o = walk C ρ pos o ++ [x] ∧ (walk C ρ pos o).getLast? = some g ∧
      C.gates[g]? = some G ∧ selOpd G s = .gate x ∧ x < g := by
  intro ρ
  induction ρ with
  | nil =>
    intro pos o s hlen
    cases o with
    | gate k =>
      by_cases hk : k < pos
      · cases hG : C.gates[k]? with
        | none =>
          simp only [List.nil_append, List.length_nil] at hlen
          rw [walk_gate_none C s [] hG, if_pos hk] at hlen
          simp at hlen
        | some G =>
          simp only [List.nil_append, List.length_nil] at hlen
          rw [walk_cons_gate C s [] hk hG] at hlen
          cases hs : selOpd G s with
          | var i => simp [walk, hs] at hlen
          | const c => simp [walk, hs] at hlen
          | gate x =>
            have hxk : x < k := by
              by_contra h
              simp [walk, hs, h] at hlen
            refine ⟨k, G, x, ?_, ?_, hG, hs, hxk⟩
            · rw [List.nil_append, walk_cons_gate C s [] hk hG, hs, walk_nil_gate C hk]
              simp [walk, hxk]
            · rw [walk_nil_gate C hk]
              simp
      · simp [walk, hk] at hlen
    | var i => simp [walk] at hlen
    | const c => simp [walk] at hlen
  | cons s0 ρ1 ih =>
    intro pos o s hlen
    simp only [List.cons_append, List.length_cons] at hlen ⊢
    cases o with
    | gate k =>
      by_cases hk : k < pos
      · cases hG : C.gates[k]? with
        | none =>
          rw [walk_gate_none C s0 (ρ1 ++ [s]) hG, if_pos hk] at hlen
          simp at hlen
        | some G =>
          rw [walk_cons_gate C s0 (ρ1 ++ [s]) hk hG] at hlen ⊢
          rw [walk_cons_gate C s0 ρ1 hk hG]
          have hin : (walk C (ρ1 ++ [s]) k (selOpd G s0)).length = ρ1.length + 2 := by
            simp only [List.length_cons] at hlen
            omega
          obtain ⟨g, G', x, heq, hgl, hG', hsel, hxg⟩ := ih k (selOpd G s0) s hin
          refine ⟨g, G', x, ?_, ?_, hG', hsel, hxg⟩
          · rw [heq]
            simp
          · obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hgl
            exact List.getLast?_eq_some_iff.2 ⟨k :: ys, by simp [hys]⟩
      · simp [walk, hk] at hlen
    | var i => simp [walk] at hlen
    | const c => simp [walk] at hlen

/-- A path of length one from the output is the output gate itself. -/
private theorem walk_nil_len (C : Circuit ι) {pos : ℕ} (o : Opd ι)
    (h : (walk C [] pos o).length = 1) : ∃ k, o = .gate k ∧ k < pos := by
  cases o with
  | var i => simp [walk] at h
  | const c => simp [walk] at h
  | gate k =>
    by_cases hk : k < pos
    · exact ⟨k, rfl, hk⟩
    · simp [walk, hk] at h

/-- A gate that uses gate `k` through an operand slot gives fan-out at least one to `k`. -/
private theorem fanout_ge_use (C : Circuit ι) {k g : ℕ} {G : Gate ι} (hkg : k < g) (hgs : g < C.size)
    (hG : C.gates[g]? = some G) : gateRefs k G ≤ fanout C k := by
  unfold fanout
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hgs))
  simp [hkg, hG]

/-- Two uses of gate `k` by distinct gates give fan-out at least two. -/
private theorem fanout_ge_two (C : Circuit ι) {k g g' : ℕ} {G G' : Gate ι} (hne : g ≠ g') (hkg : k < g)
    (hkg' : k < g') (hgs : g < C.size) (hgs' : g' < C.size) (hG : C.gates[g]? = some G)
    (hG' : C.gates[g']? = some G') : gateRefs k G + gateRefs k G' ≤ fanout C k := by
  unfold fanout
  have hsub : ({g, g'} : Finset ℕ) ⊆ range C.size := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [*]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  rw [Finset.sum_pair hne]
  simp [hkg, hkg', hG, hG']

/-- Fan-out at the output gate: a use by a later gate plus the output reference. -/
private theorem fanout_ge_use_out (C : Circuit ι) {k g : ℕ} {G : Gate ι} (hks : k < C.size)
    (hO : C.out = .gate k) (hkg : k < g) (hgs : g < C.size) (hG : C.gates[g]? = some G) :
    1 + gateRefs k G ≤ fanout C k := by
  have hO1 : isRef k C.out = 1 := by simp [hO, isRef]
  unfold fanout
  rw [if_pos hks, hO1, Nat.add_comm 1]
  refine Nat.add_le_add_right ?_ 1
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hgs))
  simp [hkg, hG]

/-- A gate reference through the selected slot is a use. -/
private theorem one_le_gateRefs {k : ℕ} {G : Gate ι} {s : Bool} (h : selOpd G s = .gate k) :
    1 ≤ gateRefs k G := by
  cases G <;> cases s <;> simp_all [selOpd, gateRefs, isRef]

/-- Both slots of one gate referring to `k` give two uses. -/
private theorem two_le_gateRefs {k : ℕ} {G : Gate ι} (h1 : selOpd G true = .gate k)
    (h2 : selOpd G false = .gate k) : 2 ≤ gateRefs k G := by
  cases G <;> simp_all [selOpd, gateRefs, isRef]

/-- Two different slots of one gate referring to `k` give two uses. -/
private theorem two_le_of_bits {k : ℕ} {G : Gate ι} {s s' : Bool} (h : selOpd G s = .gate k)
    (h' : selOpd G s' = .gate k) (hne : s ≠ s') : 2 ≤ gateRefs k G := by
  cases s <;> cases s' <;> simp at hne
  · exact two_le_gateRefs h' h
  · exact two_le_gateRefs h h'

/-- Path ending at the output gate `k` with the output itself as the only use: contradiction with fan-out one. -/
private theorem nil_case (C : Circuit ι) {k0 : ℕ} (hTF : TFC C k0) (ρ0 : List Bool) (s : Bool)
    (hV : ∀ g ∈ walk C (ρ0 ++ [s]) C.size C.out, g ∈ Vset C k0)
    (hl : (walk C (ρ0 ++ [s]) C.size C.out).length = ρ0.length + 2) {k : ℕ}
    (hO : C.out = .gate k) (hks : k < C.size) (he : pathEnd C (ρ0 ++ [s]) = some k) : False := by
  obtain ⟨g, G, x, heq, hgl, hG, hsel, hxg⟩ := walk_snoc C ρ0 C.size C.out s hl
  have hxk : x = k := by
    have h1 : pathEnd C (ρ0 ++ [s]) = some x := by simp [pathEnd, heq]
    rw [h1] at he
    exact Option.some.inj he
  subst hxk
  have hmem : x ∈ Vset C k0 := hV x (by rw [heq]; simp)
  have hxS : x < C.size := Finset.mem_range.1 (Finset.mem_filter.1 hmem).1
  have hfd : k0 < fdeg C x := (Finset.mem_filter.1 hmem).2
  have hT := (hTF x hxS hfd).1
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hgl
  have hgS : g < C.size := walk_lt C ρ0 C.size C.out (by rw [hys]; simp)
  have h := fanout_ge_use_out C hxS hO hxg hgS hG
  have h1 := one_le_gateRefs hsel
  omega

/-- Common core of the uniqueness statement, by strong induction on the total length of the two paths. -/
private theorem walk_inj_aux (C : Circuit ι) {k0 : ℕ} (hTF : TFC C k0) :
    ∀ (N : ℕ) (ρ ρ' : List Bool), ρ.length + ρ'.length = N →
      (∀ g ∈ walk C ρ C.size C.out, g ∈ Vset C k0) → (∀ g ∈ walk C ρ' C.size C.out, g ∈ Vset C k0) →
      (walk C ρ C.size C.out).length = ρ.length + 1 → (walk C ρ' C.size C.out).length = ρ'.length + 1 →
      pathEnd C ρ = pathEnd C ρ' → ρ = ρ' := by
  intro N
  refine Nat.strong_induction_on N ?_
  intro N ih ρ ρ' hN hV hV' hl hl' he
  have decomp : ∀ l : List Bool, l = [] ∨ ∃ l' b, l = l' ++ [b] := fun l => by
    rcases List.eq_nil_or_concat l with h | ⟨l', b, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨l', b, by simpa using h⟩
  rcases decomp ρ with rfl | ⟨ρ0, s, rfl⟩ <;> rcases decomp ρ' with rfl | ⟨ρ0', s', rfl⟩
  · rfl
  · -- the empty path ends at the output gate, the other path has an extra use of it
    exfalso
    have hl0 : (walk C [] C.size C.out).length = 1 := by simpa using hl
    obtain ⟨k, hO, hks⟩ := walk_nil_len C C.out hl0
    have hend : pathEnd C [] = some k := by simp [pathEnd, hO, walk_nil_gate C hks]
    have hlen' : (walk C (ρ0' ++ [s']) C.size C.out).length = ρ0'.length + 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hl'
      omega
    exact nil_case C hTF ρ0' s' hV' hlen' hO hks (by rw [← hend]; exact he.symm)
  · exfalso
    have hl0 : (walk C [] C.size C.out).length = 1 := by simpa using hl'
    obtain ⟨k, hO, hks⟩ := walk_nil_len C C.out hl0
    have hend : pathEnd C [] = some k := by simp [pathEnd, hO, walk_nil_gate C hks]
    have hlen : (walk C (ρ0 ++ [s]) C.size C.out).length = ρ0.length + 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      omega
    exact nil_case C hTF ρ0 s hV hlen hO hks (by rw [← hend]; exact he)
  · -- both paths end with a step
    obtain ⟨g, G, x, heq, hgl, hG, hsel, hxg⟩ := walk_snoc C ρ0 C.size C.out s (by
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      omega)
    obtain ⟨g', G', x', heq', hgl', hG', hsel', hxg'⟩ := walk_snoc C ρ0' C.size C.out s' (by
      simp only [List.length_append, List.length_cons, List.length_nil] at hl'
      omega)
    have hxx : x = x' := by
      have h1 : pathEnd C (ρ0 ++ [s]) = some x := by simp [pathEnd, heq]
      have h2 : pathEnd C (ρ0' ++ [s']) = some x' := by simp [pathEnd, heq']
      rw [h1, h2] at he
      exact Option.some.inj he
    subst hxx
    have hmem : x ∈ Vset C k0 := hV x (by rw [heq]; simp)
    have hxS : x < C.size := Finset.mem_range.1 (Finset.mem_filter.1 hmem).1
    have hfd : k0 < fdeg C x := (Finset.mem_filter.1 hmem).2
    have hT := (hTF x hxS hfd).1
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hgl
    obtain ⟨ys', hys'⟩ := List.getLast?_eq_some_iff.1 hgl'
    have hgS : g < C.size := walk_lt C ρ0 C.size C.out (by rw [hys]; simp)
    have hgS' : g' < C.size := walk_lt C ρ0' C.size C.out (by rw [hys']; simp)
    have hgg : g = g' := by
      by_contra hne
      have h := fanout_ge_two C hne hxg hxg' hgS hgS' hG hG'
      have h1 := one_le_gateRefs hsel
      have h2 := one_le_gateRefs hsel'
      omega
    subst hgg
    have hGG : G = G' := Option.some.inj (hG.symm.trans hG')
    subst hGG
    have hss : s = s' := by
      by_contra hne
      have h2 := two_le_of_bits hsel hsel' hne
      have h := fanout_ge_use C hxg hgS hG
      omega
    subst hss
    have hV0 : ∀ y ∈ walk C ρ0 C.size C.out, y ∈ Vset C k0 := fun y hy =>
      hV y (by rw [heq]; simp [hy])
    have hV0' : ∀ y ∈ walk C ρ0' C.size C.out, y ∈ Vset C k0 := fun y hy =>
      hV' y (by rw [heq']; simp [hy])
    have hl0 : (walk C ρ0 C.size C.out).length = ρ0.length + 1 := by
      have h := hl
      rw [heq] at h
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have hl0' : (walk C ρ0' C.size C.out).length = ρ0'.length + 1 := by
      have h := hl'
      rw [heq'] at h
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have he0 : pathEnd C ρ0 = pathEnd C ρ0' := by
      simp only [pathEnd]
      rw [hys, hys']
      simp
    have hlt : ρ0.length + ρ0'.length < N := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hN
      omega
    have hρ : ρ0 = ρ0' := ih _ hlt ρ0 ρ0' rfl hV0 hV0' hl0 hl0' he0
    subst hρ
    rfl

theorem stab_walk_inj (C : Circuit ι) {k0 : ℕ} (hTF : TFC C k0) (ρ ρ' : List Bool)
    (hV : ∀ g ∈ walk C ρ C.size C.out, g ∈ Vset C k0) (hV' : ∀ g ∈ walk C ρ' C.size C.out, g ∈ Vset C k0)
    (hl : (walk C ρ C.size C.out).length = ρ.length + 1) (hl' : (walk C ρ' C.size C.out).length = ρ'.length + 1)
    (he : pathEnd C ρ = pathEnd C ρ') : ρ = ρ' := by
  exact walk_inj_aux C hTF _ ρ ρ' rfl hV hV' hl hl' he

end GwExponent.Algebra
