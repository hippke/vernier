-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabFdeg
import GwExponent.Algebra.StabPathSum
import GwExponent.Algebra.SpineBlocks

/-!
# Contributing paths stay above degree k0 (package `StabPathRows`, STABLE Thm 3.1 (i))

If the path `ρ` contributes to some chain term of depth `d` (`2·3^d ≤ j`) and `k0·3^d ≤ j`, then the path is fully used (one visited gate per
step plus the output gate) and every visited gate has formal degree `> k0`.

Proof plan. Induction along `ρ` mirroring `pc` (generalised to an operand `o` at position `pos`, row set `I`, threshold `n0`, chain
`S :: rest` with `S ⊆ I`, sizes as in `chainsFrom`): a nonzero `pc` value forces (a) the operand to be a valid gate, (b) the recursion or the
stop to be nonzero. At the last stop the component `compO C j k a S` of the end gate on `S = S_d` is nonzero, so `|S_d| ≤ fdeg`
(`stab_comp_fdeg`); every visited node's row set contains `S_d`, and formal degrees increase towards the root
(`stab_fdeg_opd_add/_mul`), so all visited gates have `fdeg ≥ |S_d|`. `shape_lower` (SpineBlocks) with `t = d - 1`:
`j < 3^d · |S_d|`; with `k0 · 3^d ≤ j` this gives `k0 < |S_d|`. Validity of every step gives membership in `range size`. Exhaustion: at
the last stop `pc` requires `ρ = []`, and each consumed step adds one gate to `walk`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first visited gate of a walk is the operand that was read there. -/
private theorem walk_head_gate (C : Circuit ι) (ρ : List Bool) (pos : ℕ) (o : Opd ι) (g : ℕ) (l : List ℕ)
    (h : walk C ρ pos o = g :: l) : o = .gate g := by
  cases o with
  | var i => cases ρ <;> simp [walk] at h
  | const c => cases ρ <;> simp [walk] at h
  | gate k =>
    cases ρ with
    | nil =>
      by_cases hk : k < pos
      · simp only [walk, hk, ↓reduceIte, List.cons.injEq] at h
        rw [h.1]
      · simp [walk, hk] at h
    | cons s ρ' =>
      by_cases hk : k < pos
      · simp only [walk, hk, ↓reduceIte, List.cons.injEq] at h
        rw [h.1]
      · simp [walk, hk] at h

/-- Unfolding the walk at a gate `k < pos` with a valid add or mul gate. -/
private theorem walk_gate_cons (C : Circuit ι) (s : Bool) (ρ : List Bool) {pos k : ℕ} {a b : Opd ι}
    (hk : k < pos) (hG : C.gates[k]? = some (.add a b) ∨ C.gates[k]? = some (.mul a b)) :
    walk C (s :: ρ) pos (.gate k) = k :: walk C ρ k (if s then b else a) := by
  rcases hG with h | h <;> simp [walk, hk, h]

/-- Formal degree increases from an operand gate to the gate that reads it. -/
private theorem fdeg_le_of_opd (C : Circuit ι) {k g : ℕ} {a b : Opd ι}
    (hG : C.gates[k]? = some (.add a b) ∨ C.gates[k]? = some (.mul a b)) (hgk : g < k)
    (hab : a = .gate g ∨ b = .gate g) : fdeg C g ≤ fdeg C k := by
  rcases hG with h | h
  · exact stab_fdeg_opd_add C h hgk hab
  · exact stab_fdeg_opd_mul C h hgk hab

/-- A walk of length `n + 1` is nonempty. -/
private theorem ne_nil_of_len {l : List ℕ} {n : ℕ} (h : l.length = n + 1) : l ≠ [] := by
  rintro rfl; simp at h

/-- If the walk continuation of gate `k` through operand `H` has all its gates above `T.card`, so does `k`. -/
private theorem fdeg_of_walk {j : ℕ} (C : Circuit ι) {k : ℕ} {a b H : Opd ι} {ρ : List Bool}
    {T : Finset (Fin j)} (hG : C.gates[k]? = some (.add a b) ∨ C.gates[k]? = some (.mul a b))
    (hH : H = a ∨ H = b) (hlt : ∀ g ∈ walk C ρ k H, g < k) (hfd : ∀ g ∈ walk C ρ k H, T.card ≤ fdeg C g)
    (hne : walk C ρ k H ≠ []) : T.card ≤ fdeg C k := by
  obtain ⟨g, l, hgl⟩ := List.exists_cons_of_ne_nil hne
  have hopd : H = .gate g := walk_head_gate C ρ k H g l hgl
  have hg : g ∈ walk C ρ k H := by rw [hgl]; exact List.mem_cons_self
  have hab : a = .gate g ∨ b = .gate g := by
    rcases hH with h | h
    · exact Or.inl (h.symm.trans hopd)
    · exact Or.inr (h.symm.trans hopd)
  exact le_trans (hfd g hg) (fdeg_le_of_opd C hG (hlt g hg) hab)

/-- A nonzero polarised component of an operand on a row set of size `≥ 2` is a valid gate reference `g < k`
with formal degree at least the row count. -/
private theorem compO_gate_of_ne (C : Circuit ι) {j k : ℕ} (H : Opd ι) {S : Finset (Fin j)} (hS : 2 ≤ S.card)
    (w : Fin j → ι) (h : polMap j (opdP C k H) S w ≠ 0) :
    ∃ g, H = .gate g ∧ g < k ∧ S.card ≤ fdeg C g := by
  cases H with
  | var i =>
    exfalso; apply h
    show polMap j (MvPolynomial.X i) S w = 0
    rw [polMap_X]; exact polVar_eq_zero i hS w
  | const c =>
    exfalso; apply h
    show polMap j (MvPolynomial.C c) S w = 0
    rw [polMap_C]; exact polConst_eq_zero c (Finset.card_pos.1 (by omega)) w
  | gate g =>
    by_cases hg : g < k
    · refine ⟨g, rfl, hg, ?_⟩
      by_contra hlt
      push_neg at hlt
      apply h
      have hop : opdP C k (.gate g) = gpoly C g := by
        unfold opdP gpoly; rw [Interp.opd_pre_gate, if_pos hg]
      rw [hop]
      exact congrFun (stab_comp_fdeg C g S hlt) w
    · exfalso; apply h
      have hop : opdP C k (.gate g) = 0 := by
        unfold opdP; rw [Interp.opd_pre_gate, if_neg hg]; rfl
      rw [hop]
      simp [polMap]

/-- Heavy-factor step of a product gate on a path: the path continues into the heavy operand `H` on some row set `J`
(recursion), or stops at `J = S` with the rest of the chain, or stops at the last set with an exhausted path. -/
private theorem pc_mul_heavy (C : Circuit ι) {j : ℕ} (s : Bool) (ρ : List Bool) {pos k : ℕ} (a b : Opd ι)
    (I : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j)) (rest : List (Finset (Fin j))) (w : Fin j → ι)
    (hk : k < pos) (hG : C.gates[k]? = some (.mul a b))
    (h : pc C (s :: ρ) pos (.gate k) I n0 (S :: rest) w ≠ 0) :
    ∃ (H : Opd ι) (J : Finset (Fin j)), H = (if s then b else a) ∧
      (pc C ρ k H J n0 (S :: rest) w ≠ 0 ∨
        (J = S ∧ pc C ρ k H S S.card rest w ≠ 0) ∨
        (J = S ∧ rest = [] ∧ ρ = [] ∧ compO C j k H S w ≠ 0)) := by
  simp only [pc, hk, hG, ↓reduceIte] at h
  obtain ⟨I1, -, hI1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rcases rest with _ | ⟨R, R'⟩ <;> cases s
  · -- heavy operand `a`, recursion or stop with an exhausted path
    by_cases hc : (I \ I1).card ≤ I1.card
    · simp only [hc, ↓reduceIte, Bool.false_eq_true] at hI1
      by_cases h2 : 2 * n0 < 3 * I1.card
      · simp only [h2, ↓reduceIte] at hI1
        exact ⟨a, I1, by simp, Or.inl (left_ne_zero_of_mul hI1)⟩
      · simp only [h2, ↓reduceIte] at hI1
        by_cases h3 : I1 = S
        · simp only [h3, ↓reduceIte] at hI1
          by_cases hρ : ρ = []
          · simp only [hρ, ↓reduceIte] at hI1
            exact ⟨a, I1, by simp, Or.inr (Or.inr ⟨h3, rfl, hρ, left_ne_zero_of_mul hI1⟩)⟩
          · simp [hρ] at hI1
        · simp [h3] at hI1
    · simp [hc] at hI1
  · -- heavy operand `b` on the complement, recursion or stop with an exhausted path
    by_cases hc : (I \ I1).card ≤ I1.card
    · simp [hc] at hI1
    · simp only [hc, ↓reduceIte, Bool.true_eq_false, if_true] at hI1
      by_cases h2 : 2 * n0 < 3 * (I \ I1).card
      · simp only [h2, ↓reduceIte] at hI1
        exact ⟨b, I \ I1, by simp, Or.inl (right_ne_zero_of_mul hI1)⟩
      · simp only [h2, ↓reduceIte] at hI1
        by_cases h3 : I \ I1 = S
        · simp only [h3, ↓reduceIte] at hI1
          by_cases hρ : ρ = []
          · simp only [hρ, ↓reduceIte] at hI1
            exact ⟨b, I \ I1, by simp, Or.inr (Or.inr ⟨h3, rfl, hρ, right_ne_zero_of_mul hI1⟩)⟩
          · simp [hρ] at hI1
        · simp [h3] at hI1
  · -- heavy operand `a`, nonempty rest
    by_cases hc : (I \ I1).card ≤ I1.card
    · simp only [hc, ↓reduceIte, Bool.false_eq_true] at hI1
      by_cases h2 : 2 * n0 < 3 * I1.card
      · simp only [h2, ↓reduceIte] at hI1
        exact ⟨a, I1, by simp, Or.inl (left_ne_zero_of_mul hI1)⟩
      · simp only [h2, ↓reduceIte] at hI1
        by_cases h3 : I1 = S
        · simp only [h3, ↓reduceIte] at hI1
          exact ⟨a, I1, by simp, Or.inr (Or.inl ⟨h3, left_ne_zero_of_mul hI1⟩)⟩
        · simp [h3] at hI1
    · simp [hc] at hI1
  · -- heavy operand `b`, nonempty rest
    by_cases hc : (I \ I1).card ≤ I1.card
    · simp [hc] at hI1
    · simp only [hc, ↓reduceIte, Bool.true_eq_false, if_true] at hI1
      by_cases h2 : 2 * n0 < 3 * (I \ I1).card
      · simp only [h2, ↓reduceIte] at hI1
        exact ⟨b, I \ I1, by simp, Or.inl (right_ne_zero_of_mul hI1)⟩
      · simp only [h2, ↓reduceIte] at hI1
        by_cases h3 : I \ I1 = S
        · simp only [h3, ↓reduceIte] at hI1
          exact ⟨b, I \ I1, by simp, Or.inr (Or.inl ⟨h3, right_ne_zero_of_mul hI1⟩)⟩
        · simp [h3] at hI1

/-- Path contributions force the walk to be exhausted and to stay above the last chain set. -/
private theorem pc_walk_aux (C : Circuit ι) {j : ℕ} : ∀ (ρ : List Bool) (pos : ℕ) (o : Opd ι) (I : Finset (Fin j))
    (n0 : ℕ) (ch : List (Finset (Fin j))) (w : Fin j → ι), (∀ T ∈ ch, 2 ≤ T.card) →
    pc C ρ pos o I n0 ch w ≠ 0 →
    (walk C ρ pos o).length = ρ.length + 1 ∧ (∀ g ∈ walk C ρ pos o, g < pos) ∧
      ∀ T, ch.getLast? = some T → ∀ g ∈ walk C ρ pos o, T.card ≤ fdeg C g := by
  intro ρ
  induction ρ with
  | nil =>
    intro pos o I n0 ch w _ h
    exact absurd (by simp [pc]) h
  | cons s ρ ih =>
    intro pos o I n0 ch w hch h
    cases ch with
    | nil => simp [pc] at h
    | cons S rest =>
    cases o with
    | var i => simp [pc] at h
    | const c => simp [pc] at h
    | gate k =>
    by_cases hk : k < pos
    swap
    · simp [pc, hk] at h
    cases hG : C.gates[k]? with
    | none => simp [pc, hk, hG] at h
    | some G =>
    cases G with
    | add a b =>
      have hG' : C.gates[k]? = some (.add a b) := hG
      have hpc : pc C ρ k (if s then b else a) I n0 (S :: rest) w ≠ 0 := by
        simpa [pc, hk, hG] using h
      obtain ⟨hlen, hlt, hfd⟩ := ih k (if s then b else a) I n0 (S :: rest) w hch hpc
      have hw := walk_gate_cons C s ρ hk (Or.inl hG')
      have hab : (if s then b else a) = a ∨ (if s then b else a) = b := by cases s <;> simp
      rw [hw]
      refine ⟨by simp only [List.length_cons, hlen], ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact hk
        · exact lt_trans (hlt g hg) hk
      · intro T hT g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact fdeg_of_walk C (Or.inl hG') hab hlt (hfd T hT) (ne_nil_of_len hlen)
        · exact hfd T hT g hg
    | mul a b =>
      obtain ⟨H, J, hH, hcase⟩ := pc_mul_heavy C s ρ a b I n0 S rest w hk hG h
      have hHab : H = a ∨ H = b := by rw [hH]; cases s <;> simp
      have hw : walk C (s :: ρ) pos (.gate k) = k :: walk C ρ k H := by
        rw [walk_gate_cons C s ρ hk (Or.inr hG), hH]
      rw [hw]
      rcases hcase with h1 | ⟨hJ, h2⟩ | ⟨hJ, hrest, hρ, h3⟩
      · obtain ⟨hlen, hlt, hfd⟩ := ih k H J n0 (S :: rest) w hch h1
        refine ⟨by simp only [List.length_cons, hlen], ?_, ?_⟩
        · intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact hk
          · exact lt_trans (hlt g hg) hk
        · intro T hT g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact fdeg_of_walk C (Or.inr hG) hHab hlt (hfd T hT) (ne_nil_of_len hlen)
          · exact hfd T hT g hg
      · -- stop at `S` with a nonempty rest: the chain continues below `S`
        have hrest : rest ≠ [] := by
          rintro rfl
          cases ρ <;> simp [pc] at h2
        obtain ⟨R, R', rfl⟩ := List.exists_cons_of_ne_nil hrest
        have hch' : ∀ T ∈ R :: R', 2 ≤ T.card := fun T hT => hch T (List.mem_cons_of_mem _ hT)
        obtain ⟨hlen, hlt, hfd⟩ := ih k H S S.card (R :: R') w hch' h2
        refine ⟨by simp only [List.length_cons, hlen], ?_, ?_⟩
        · intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact hk
          · exact lt_trans (hlt g hg) hk
        · intro T hT g hg
          have hT' : (R :: R').getLast? = some T := by simpa [List.getLast?_cons_cons] using hT
          rcases List.mem_cons.1 hg with rfl | hg
          · exact fdeg_of_walk C (Or.inr hG) hHab hlt (hfd T hT') (ne_nil_of_len hlen)
          · exact hfd T hT' g hg
      · -- stop at the last set `S` with an exhausted path: the operand is a valid gate `g < k`
        subst hrest hρ
        obtain ⟨g, hHg, hgk, hSg⟩ := compO_gate_of_ne C H (hch S (by simp)) w h3
        subst hHg
        have hwn : walk C [] k (.gate g) = [g] := by simp [walk, hgk]
        have hlt' : ∀ y ∈ walk C [] k (.gate g), y < k := by
          intro y hy
          rw [hwn, List.mem_singleton] at hy
          rw [hy]; exact hgk
        refine ⟨by simp [hwn], ?_, ?_⟩
        · intro x hx
          rw [hwn] at hx
          simp at hx
          rcases hx with rfl | rfl
          · exact hk
          · exact lt_trans hgk hk
        · intro T hT x hx
          have hTS : T = S := by
            have hT2 : S = T := by simpa using hT
            exact hT2.symm
          have hfd' : ∀ y ∈ walk C [] k (.gate g), T.card ≤ fdeg C y := by
            intro y hy
            rw [hwn, List.mem_singleton] at hy
            rw [hy, hTS]; exact hSg
          rw [hwn] at hx
          simp at hx
          rcases hx with rfl | rfl
          · exact fdeg_of_walk C (Or.inr hG) hHab hlt' hfd' (by simp [hwn])
          · rw [hTS]; exact hSg

theorem stab_path_rows (C : Circuit ι) {k0 j d : ℕ} (hd : 1 ≤ d) (hj : 2 * 3 ^ d ≤ j) (hk0 : k0 * 3 ^ d ≤ j)
    (ρ : List Bool) {c : List (Finset (Fin j))} (hc : c ∈ chains j d) (hnz : pcOut C ρ c ≠ 0) :
    (∀ g ∈ walk C ρ C.size C.out, g ∈ Vset C k0) ∧ (walk C ρ C.size C.out).length = ρ.length + 1 := by
  -- some polarised component of the path is nonzero
  have hw : ∃ w, pc C ρ C.size C.out univ j c w ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hnz (funext fun w => hcon w)
  obtain ⟨w, hpc⟩ := hw
  have hlen_c : c.length = d := chains_length hc
  have hc_ne : c ≠ [] := by
    rintro rfl
    simp at hlen_c
    omega
  -- the last chain set `T = S_d` has `j < 3^d |T|`
  obtain ⟨T, hT⟩ : ∃ T, c.getLast? = some T := by
    cases hl : c.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 hl) hc_ne
    | some T => exact ⟨T, rfl⟩
  obtain ⟨hlen, hlt, hfd⟩ :=
    pc_walk_aux C ρ C.size C.out univ j c w (fun S hS => chain_sets_two hc hj S hS) hpc
  have hd1 : d - 1 < d := by omega
  have hlow := shape_lower hc (d - 1) hd1
  have hcT : (shapeOf c).getD (d - 1) 0 = T.card := by
    have hidx : (c)[d - 1]? = some T := by
      have h' := hT
      rw [List.getLast?_eq_getElem?, hlen_c] at h'
      exact h'
    simp only [shapeOf, List.getD_eq_getElem?_getD, List.getElem?_map, hidx, Option.map_some,
      Option.getD_some]
  have e : d - 1 + 1 = d := by omega
  rw [e, hcT] at hlow
  have key : 3 ^ d * k0 < 3 ^ d * T.card := by
    rw [mul_comm (3 ^ d) k0]
    exact lt_of_le_of_lt hk0 hlow
  have hk0T : k0 < T.card := Nat.lt_of_mul_lt_mul_left key
  refine ⟨fun g hg => ?_, hlen⟩
  simp only [Vset, Finset.mem_filter, Finset.mem_range]
  exact ⟨hlt g hg, lt_of_lt_of_le hk0T (hfd T hT g hg)⟩

end GwExponent.Algebra
