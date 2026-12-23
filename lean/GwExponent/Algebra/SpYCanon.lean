-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYPerm

/-!
# Equal local types are conjugate (package `SpYCanon`, SPINE2 Lemma 2.6, orbit part)

Source: SPINE2.md Lemma 2.6 ("the data that determine E_t for all t ... are given, up to the action of S_D, by: D; the
chain shape (|S_t|, w(S_t))_t; and, for each of the d + 1 blocks, ... multisets of pairs (size, weight)"), and the
SpX designer's check (the design report sect. 4 item 9: "a block-preserving matching of pieces with equal
(size, weight) gives σ"). If two well-formed configurations on `Fin D` with weighted chains of the same depth have the
same `locType`, a permutation `σ` maps the weight and the chain of the first onto those of the second and makes the
local restrictions equal (the gluing of the bond pieces may still differ: that is absorbed by the uniformity of
`chain_bridge` over `SameLocal`).
Numerical test: `spy_numerics/test_spy.py` (4): `D = 6`, 129 types, 381 pairs with equal `locType`, brute force over
all `720` permutations, no failure.

Proof plan.
1. Train blocks: `cblk univ c = [X_0, …, X_d]` pairwise disjoint with union `univ` (induction on the chain;
   `chainsFromW` gives `S ⊆ U`); the same for `c'`; `locType` equal ⇒ `|X_i| = |X'_i|`, `w(X_i) = w(X'_i)` and equal
   piece multisets (`List.map` injective on indices: `List.ext_get`).
2. Inside one block `X_i`: the pieces `B ∩ X_i` (blocks meeting `X_i`) partition `X_i`; equal multisets of
   `(flag, size, weight)` give a bijection `φ_i` between the pieces of `P` in `X_i` and those of `P'` in `X'_i` preserving
   the triple (`Multiset.map` equality ⇒ a bijection of the underlying lists up to permutation: `List.Perm`,
   `Multiset.coe_eq_coe`, then `List.Perm` gives an index bijection). For matched pieces choose a bijection mapping
   weighted positions to weighted positions (`Finset.equivOfCardEq` on the weighted parts and on the unweighted parts,
   `Equiv.sumCongr`-style gluing via `Finset.filter` complements).
3. Glue all piece bijections into `σ : Perm (Fin D)` (disjoint union of the pieces over all blocks is `univ`;
   `Equiv.ofBijective` on `Fin D` from an injective map, `Finite.injective_iff_bijective`).
4. Check: `wt' = wt ∘ σ.symm` (weights preserved position-wise), `permChain σ c = c'` (each `S_t` is the union of the
   blocks `X_{≥ t}`, `cblk_permChain`), `locPart (permPat σ P) X'_i = locPart P' X'_i` (image of the pieces, flags
   preserved since `σ X_i = X'_i`).
-/

open Finset

namespace GwExponent.Algebra

variable {D : ℕ}

section Glue

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Cardinality of a subtype of a finset. -/
theorem card_sub_finset (S : Finset α) (p : α → Prop) [DecidablePred p] :
    Fintype.card {x : S // p x} = (S.filter p).card := by
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S) p)]
  exact Fintype.card_of_subtype (S.filter p) (fun x => by simp)

/-- Weight-preserving bijection between two pieces, given equal weighted and unweighted cardinalities. -/
theorem piece_equiv (wt wt' : α → ℕ) (hw : ∀ a, wt a ≤ 1) (hw' : ∀ a, wt' a ≤ 1) (S S' : Finset α)
    (hS : (S.filter (fun a => wt a = 1)).card = (S'.filter (fun a => wt' a = 1)).card)
    (hT : (S.filter (fun a => ¬ wt a = 1)).card = (S'.filter (fun a => ¬ wt' a = 1)).card) :
    ∃ e : S ≃ S', ∀ x : S, wt' (e x : α) = wt x := by
  classical
  have c1 : Fintype.card {x : S // wt x = 1} = Fintype.card {y : S' // wt' y = 1} := by
    have a1 := card_sub_finset S (fun a => wt a = 1)
    have a2 := card_sub_finset S' (fun a => wt' a = 1)
    rw [a1, a2]; exact hS
  have c0 : Fintype.card {x : S // ¬ wt x = 1} = Fintype.card {y : S' // ¬ wt' y = 1} := by
    have a1 := card_sub_finset S (fun a => ¬ wt a = 1)
    have a2 := card_sub_finset S' (fun a => ¬ wt' a = 1)
    rw [a1, a2]; exact hT
  let e1 := Fintype.equivOfCardEq c1
  let e0 := Fintype.equivOfCardEq c0
  refine ⟨((Equiv.sumCompl (fun x : S => wt x = 1)).symm.trans
    (Equiv.sumCongr e1 e0)).trans (Equiv.sumCompl (fun y : S' => wt' y = 1)), ?_⟩
  intro x
  by_cases h : wt x = 1
  · have hx := Equiv.sumCompl_symm_apply_of_pos (p := fun x : S => wt x = 1) h
    have hy := (e1 ⟨x, h⟩).2
    simp only [Equiv.trans_apply]
    rw [hx]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    rw [hy, h]
  · have hx := Equiv.sumCompl_symm_apply_of_neg (p := fun x : S => wt x = 1) h
    have hy := (e0 ⟨x, h⟩).2
    simp only [Equiv.trans_apply]
    rw [hx]
    simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    have h1 := hw' (e0 ⟨x, h⟩ : S')
    have h2 := hw x
    omega

/-- Gluing weight-preserving bijections of the pieces of two partitions of `α` along a bijection of the index sets
gives a permutation of `α` mapping each piece onto its partner. -/
theorem glue_perm {β β' : Type*} [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    (wt wt' : α → ℕ) (S : β → Finset α) (S' : β' → Finset α) (g : β ≃ β')
    (hS : ∀ a, ∃! b, a ∈ S b) (hS' : ∀ a, ∃! b, a ∈ S' b)
    (e : ∀ b, S b ≃ S' (g b)) (hw : ∀ b (x : S b), wt' ((e b x : S' (g b)) : α) = wt (x : α)) :
    ∃ σ : Equiv.Perm α, (∀ b a, a ∈ S b ↔ σ a ∈ S' (g b)) ∧ ∀ a, wt' (σ a) = wt a := by
  classical
  choose pb hpb using fun a => (hS a).exists
  have hu : ∀ a b, a ∈ S b → b = pb a := fun a b h => (hS a).unique h (hpb a)
  let ψ : β → α → α := fun b x => if h : x ∈ S b then ((e b ⟨x, h⟩ : S' (g b)) : α) else x
  have f1 : ∀ b x (h : x ∈ S b), ψ b x = ((e b ⟨x, h⟩ : S' (g b)) : α) := fun b x h => dif_pos h
  have f2 : ∀ b x (h : x ∈ S b), ψ b x ∈ S' (g b) := fun b x h => by
    rw [f1 b x h]; exact (e b ⟨x, h⟩).2
  have f3 : ∀ b x (h : x ∈ S b), wt' (ψ b x) = wt x := fun b x h => by
    rw [f1 b x h]; exact hw b ⟨x, h⟩
  have f4 : ∀ b x y (hx : x ∈ S b) (hy : y ∈ S b), ψ b x = ψ b y → x = y := by
    intro b x y hx hy h
    rw [f1 b x hx, f1 b y hy] at h
    have := (e b).injective (Subtype.ext h)
    exact congrArg Subtype.val this
  let F : α → α := fun a => ψ (pb a) a
  have hF_mem : ∀ a, F a ∈ S' (g (pb a)) := fun a => f2 _ _ (hpb a)
  have hinj : Function.Injective F := by
    intro a a' h
    have h1 := hF_mem a
    have h2 := hF_mem a'
    have hg : g (pb a) = g (pb a') := (hS' (F a)).unique h1 (by rw [h]; exact h2)
    have hb : pb a = pb a' := g.injective hg
    have h' : ψ (pb a) a = ψ (pb a) a' := by
      have h3 : F a' = ψ (pb a) a' := by
        show ψ (pb a') a' = ψ (pb a) a'
        rw [hb]
      rw [← h3]; exact h
    exact f4 (pb a) a a' (hpb a) (by rw [hb]; exact hpb a') h'
  have hbij : Function.Bijective F := Finite.injective_iff_bijective.1 hinj
  refine ⟨Equiv.ofBijective F hbij, ?_, ?_⟩
  · intro b a
    show a ∈ S b ↔ F a ∈ S' (g b)
    constructor
    · intro h
      have hb : pb a = b := (hu a b h).symm
      have : F a = ψ b a := by
        show ψ (pb a) a = ψ b a
        rw [hb]
      rw [this]
      exact f2 b a h
    · intro h
      have hg : g (pb a) = g b := (hS' (F a)).unique (hF_mem a) h
      have hb : pb a = b := g.injective hg
      have := hpb a
      rw [hb] at this
      exact this
  · intro a
    exact f3 (pb a) a (hpb a)

end Glue


variable {D : ℕ}

/-- Unfolding of the weighted chains of depth `d + 1`. -/
private theorem mem_chainsFromW_succ' {wt : Fin D → ℕ} {d n0 : ℕ} {U : Finset (Fin D)}
    {c : List (Finset (Fin D))} :
    c ∈ chainsFromW wt (d + 1) n0 U ↔ ∃ S : Finset (Fin D),
      (S ⊆ U ∧ n0 < 3 * wsum wt S ∧ 3 * wsum wt S ≤ 2 * n0) ∧
      ∃ c' : List (Finset (Fin D)), c' ∈ chainsFromW wt d (wsum wt S) S ∧ S :: c' = c := by
  simp [chainsFromW]

/-- Structure of weighted chains: length `d`, sets inside `U`, pairwise nested. -/
theorem chainsFromW_spec' (wt : Fin D → ℕ) : ∀ (d n0 : ℕ) (U : Finset (Fin D))
    (c : List (Finset (Fin D))), c ∈ chainsFromW wt d n0 U →
      c.length = d ∧ (∀ A ∈ c, A ⊆ U) ∧ List.Pairwise (fun A B : Finset (Fin D) => B ⊆ A) c := by
  intro d
  induction d with
  | zero =>
    intro n0 U c hc
    rw [chainsFromW, Finset.mem_singleton] at hc
    subst hc
    simp
  | succ d ih =>
    intro n0 U c hc
    obtain ⟨S, ⟨hSU, -, -⟩, c', hc', rfl⟩ := mem_chainsFromW_succ'.1 hc
    obtain ⟨hlen, hsub, hpw⟩ := ih _ _ _ hc'
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro A hA
      rcases List.mem_cons.1 hA with rfl | hA
      · exact hSU
      · exact (hsub A hA).trans hSU
    · exact List.pairwise_cons.2 ⟨fun B hB => hsub B hB, hpw⟩

/-- Train blocks of a chain below `U` are the blocks `U \ S_1, S_1 \ S_2, …` (never empty list). -/
theorem cblk_ne_nil (U : Finset (Fin D)) (c : List (Finset (Fin D))) : cblk U c ≠ [] := by
  cases c with
  | nil => simp [cblk]
  | cons S r => simp [cblk]

/-- The number of train blocks is the chain length plus one. -/
theorem cblk_length (U : Finset (Fin D)) : ∀ c : List (Finset (Fin D)), (cblk U c).length = c.length + 1 := by
  intro c
  induction c generalizing U with
  | nil => simp [cblk]
  | cons S r ih => simp [cblk, ih]

/-- Train blocks of a nested chain lie in the ambient set. -/
theorem cblk_sub (U : Finset (Fin D)) : ∀ c : List (Finset (Fin D)),
    (∀ A ∈ c, A ⊆ U) → List.Pairwise (fun A B : Finset (Fin D) => B ⊆ A) c →
    ∀ X ∈ cblk U c, X ⊆ U := by
  intro c
  induction c generalizing U with
  | nil => intro _ _ X hX; simp [cblk] at hX; subst hX; exact Subset.refl _
  | cons S r ih =>
    intro hsub hpw X hX
    have hSU : S ⊆ U := hsub S (by simp)
    have hr : ∀ A ∈ r, A ⊆ S := fun A hA => (List.pairwise_cons.1 hpw).1 A hA
    simp only [cblk, List.mem_cons] at hX
    rcases hX with rfl | hX
    · exact sdiff_subset
    · exact (ih S (fun A hA => (hr A hA)) (List.pairwise_cons.1 hpw).2 X hX).trans hSU

/-- Train blocks of a nested chain are pairwise disjoint. -/
theorem cblk_pairwise_disjoint (U : Finset (Fin D)) : ∀ c : List (Finset (Fin D)),
    (∀ A ∈ c, A ⊆ U) → List.Pairwise (fun A B : Finset (Fin D) => B ⊆ A) c →
    (cblk U c).Pairwise Disjoint := by
  intro c
  induction c generalizing U with
  | nil => intro _ _; simp [cblk]
  | cons S r ih =>
    intro hsub hpw
    have hSU : S ⊆ U := hsub S (by simp)
    have hr : ∀ A ∈ r, A ⊆ S := fun A hA => (List.pairwise_cons.1 hpw).1 A hA
    have hrsub : ∀ A ∈ r, A ⊆ S := hr
    simp only [cblk]
    refine List.pairwise_cons.2 ⟨fun X hX => ?_, ih S (fun A hA => (hrsub A hA)) (List.pairwise_cons.1 hpw).2⟩
    have := cblk_sub S r (fun A hA => hrsub A hA) (List.pairwise_cons.1 hpw).2 X hX
    exact Finset.disjoint_of_subset_right this sdiff_disjoint

/-- Every point of `U` lies in some train block of a nested chain. -/
theorem cblk_cover (U : Finset (Fin D)) : ∀ c : List (Finset (Fin D)),
    (∀ A ∈ c, A ⊆ U) → List.Pairwise (fun A B : Finset (Fin D) => B ⊆ A) c →
    ∀ a ∈ U, ∃ X ∈ cblk U c, a ∈ X := by
  intro c
  induction c generalizing U with
  | nil => intro _ _ a ha; exact ⟨U, by simp [cblk], ha⟩
  | cons S r ih =>
    intro hsub hpw a ha
    have hSU : S ⊆ U := hsub S (by simp)
    have hr : ∀ A ∈ r, A ⊆ S := fun A hA => (List.pairwise_cons.1 hpw).1 A hA
    by_cases haS : a ∈ S
    · obtain ⟨X, hX, haX⟩ := ih S (fun A hA => hr A hA) (List.pairwise_cons.1 hpw).2 a haS
      exact ⟨X, by simp only [cblk]; exact List.mem_cons_of_mem _ hX, haX⟩
    · exact ⟨U \ S, by simp [cblk], Finset.mem_sdiff.2 ⟨ha, haS⟩⟩

/-- Chains are determined by their train blocks (nested chains with the same ambient set). -/
theorem cblk_inj (U : Finset (Fin D)) : ∀ c₁ c₂ : List (Finset (Fin D)),
    (∀ A ∈ c₁, A ⊆ U) → List.Pairwise (fun A B : Finset (Fin D) => B ⊆ A) c₁ →
    (∀ A ∈ c₂, A ⊆ U) → List.Pairwise (fun A B : Finset (Fin D) => B ⊆ A) c₂ →
    cblk U c₁ = cblk U c₂ → c₁ = c₂ := by
  intro c₁
  induction c₁ generalizing U with
  | nil =>
    intro c₂ _ _ _ _ h
    cases c₂ with
    | nil => rfl
    | cons S r =>
      exfalso
      have hlen := congrArg List.length h
      rw [cblk_length, cblk_length] at hlen
      simp at hlen
  | cons S r ih =>
    intro c₂ h1 p1 h2 p2 h
    cases c₂ with
    | nil =>
      exfalso
      have hlen := congrArg List.length h
      rw [cblk_length, cblk_length] at hlen
      simp at hlen
    | cons S' r' =>
      have hSU : S ⊆ U := h1 S (by simp)
      have hSU' : S' ⊆ U := h2 S' (by simp)
      simp only [cblk, List.cons.injEq] at h
      have hSS : S = S' := by
        obtain ⟨he, _⟩ := h
        have h3 : U \ (U \ S) = U \ (U \ S') := by rw [he]
        rw [Finset.sdiff_sdiff_eq_self hSU, Finset.sdiff_sdiff_eq_self hSU'] at h3
        exact h3
      subst hSS
      have hr1 : ∀ A ∈ r, A ⊆ S := fun A hA => (List.pairwise_cons.1 p1).1 A hA
      have hr2 : ∀ A ∈ r', A ⊆ S := fun A hA => (List.pairwise_cons.1 p2).1 A hA
      have := ih S r' (fun A hA => hr1 A hA) (List.pairwise_cons.1 p1).2
        (fun A hA => hr2 A hA) (List.pairwise_cons.1 p2).2 h.2
      rw [this]


section Pieces

variable {D : ℕ}

/-- Train block number `i` of a chain (`∅` beyond the list). -/
def trainAt (c : List (Finset (Fin D))) (i : ℕ) : Finset (Fin D) := (cblk univ c).getD i ∅

theorem trainAt_eq_empty (c : List (Finset (Fin D))) {i : ℕ} (h : (cblk univ c).length ≤ i) :
    trainAt c i = ∅ := List.getD_eq_default _ _ h

theorem trainAt_cover {c : List (Finset (Fin D))} (hc : List.Pairwise (fun A B : Finset (Fin D) => B ⊆ A) c)
    (a : Fin D) : ∃ i, i < (cblk univ c).length ∧ a ∈ trainAt c i := by
  obtain ⟨X, hX, haX⟩ := cblk_cover univ c (fun A _ => subset_univ A) hc a (mem_univ a)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hX
  refine ⟨i, hi, ?_⟩
  unfold trainAt
  rw [List.getD_eq_getElem _ _ hi]
  exact haX

theorem trainAt_unique {c : List (Finset (Fin D))} (hc : List.Pairwise (fun A B : Finset (Fin D) => B ⊆ A) c)
    {i j : ℕ} (hi : i < (cblk univ c).length) (hj : j < (cblk univ c).length) {a : Fin D}
    (hai : a ∈ trainAt c i) (haj : a ∈ trainAt c j) : i = j := by
  by_contra hne
  have hd := cblk_pairwise_disjoint univ c (fun A _ => subset_univ A) hc
  rw [List.pairwise_iff_getElem] at hd
  have key : ∀ i j (hi : i < (cblk univ c).length) (hj : j < (cblk univ c).length), i < j →
      Disjoint (trainAt c i) (trainAt c j) := by
    intro i j hi hj hlt
    unfold trainAt
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact hd i j hi hj hlt
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Finset.disjoint_left.1 (key i j hi hj h) hai haj).elim
  · exact (Finset.disjoint_left.1 (key j i hj hi h) haj hai).elim

/-- Nonempty pieces `B ∩ X_i` of a pattern relative to a chain, as index pairs (train index, block). -/
def pieceIdx (P : List (Finset (Fin D) × ℕ)) (c : List (Finset (Fin D))) : Finset (ℕ × Finset (Fin D)) :=
  ((range (cblk univ c).length) ×ˢ (P.map Prod.fst).toFinset).filter
    (fun p => (p.2 ∩ trainAt c p.1).Nonempty)

/-- The piece of an index pair. -/
def pieceOf (c : List (Finset (Fin D))) (p : ℕ × Finset (Fin D)) : Finset (Fin D) := p.2 ∩ trainAt c p.1

/-- Label of a piece: train index, flag `B ⊆ X`, size, weight. -/
def pieceLab (wt : Fin D → ℕ) (c : List (Finset (Fin D))) (p : ℕ × Finset (Fin D)) :
    ℕ × Bool × ℕ × ℕ :=
  (p.1, decide (p.2 ⊆ trainAt c p.1), (pieceOf c p).card, wsum wt (pieceOf c p))

theorem mem_pieceIdx (P : List (Finset (Fin D) × ℕ)) (c : List (Finset (Fin D)))
    (p : ℕ × Finset (Fin D)) :
    p ∈ pieceIdx P c ↔ p.1 < (cblk univ c).length ∧ p.2 ∈ P.map Prod.fst ∧ (pieceOf c p).Nonempty := by
  simp [pieceIdx, pieceOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range, List.mem_toFinset,
    and_assoc]

theorem blocks_nodup {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt) :
    (P.map Prod.fst).Nodup := by
  obtain ⟨h1, h2, -, -, -⟩ := hP
  refine h2.imp_of_mem ?_
  intro A B hA hB hdis heq
  subst heq
  obtain ⟨Be, hBe, hA'⟩ := List.mem_map.1 hA
  have hne := h1 Be hBe
  rw [hA'] at hne
  exact hne.ne_empty ((Finset.disjoint_self_iff_empty _).1 hdis)

theorem block_unique {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt)
    {B B' : Finset (Fin D)} (hB : B ∈ P.map Prod.fst) (hB' : B' ∈ P.map Prod.fst) {a : Fin D}
    (ha : a ∈ B) (ha' : a ∈ B') : B = B' := by
  by_contra hne
  have : Std.Symm (Disjoint : Finset (Fin D) → Finset (Fin D) → Prop) := ⟨fun _ _ h => h.symm⟩
  have := hP.2.1.forall hB hB' hne
  exact Finset.disjoint_left.1 this ha ha'

theorem pieces_cover {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt)
    {c : List (Finset (Fin D))} (hc : List.Pairwise (fun A B : Finset (Fin D) => B ⊆ A) c) (a : Fin D) :
    ∃! b : ↥(pieceIdx P c), a ∈ pieceOf c b.1 := by
  obtain ⟨i, hi, hai⟩ := trainAt_cover hc a
  obtain ⟨Be, hBe, haB⟩ := hP.2.2.1 a
  have hBL : Be.1 ∈ P.map Prod.fst := List.mem_map.2 ⟨Be, hBe, rfl⟩
  have haP : a ∈ pieceOf c (i, Be.1) := Finset.mem_inter.2 ⟨haB, hai⟩
  have hmem : (i, Be.1) ∈ pieceIdx P c :=
    (mem_pieceIdx P c _).2 ⟨hi, hBL, ⟨a, haP⟩⟩
  refine ⟨⟨(i, Be.1), hmem⟩, haP, ?_⟩
  rintro ⟨⟨j, B⟩, hbmem⟩ hb
  obtain ⟨hj, hBL', -⟩ := (mem_pieceIdx P c _).1 hbmem
  have hb' := Finset.mem_inter.1 hb
  have hji : j = i := trainAt_unique hc hj hi hb'.2 hai
  have hBB : B = Be.1 := block_unique hP hBL' hBL hb'.1 haB
  subst hji
  subst hBB
  rfl

theorem wsum_eq_card_filter (wt : Fin D → ℕ) (hw : ∀ a, wt a ≤ 1) (S : Finset (Fin D)) :
    wsum wt S = (S.filter (fun a => wt a = 1)).card := by
  unfold wsum
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have := hw a
  split_ifs with h
  · omega
  · omega

theorem count_filter_map {β : Type*} [DecidableEq β] (m : Finset (Fin D) → Bool)
    (f : Finset (Fin D) → β) (v : β) : ∀ L : List (Finset (Fin D)),
    ((L.filter m).map f).count v = (L.filter (fun B => m B && decide (f B = v))).length := by
  intro L
  induction L with
  | nil => simp
  | cons B L ih =>
    by_cases hm : m B = true <;> by_cases hf : f B = v <;> simp [List.filter_cons, List.count_cons, hm, hf, ih]

theorem card_filter_list (L : List (Finset (Fin D))) (hnd : L.Nodup) (q : Finset (Fin D) → Bool) :
    (L.toFinset.filter (fun B => q B = true)).card = (L.filter q).length := by
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hnd.filter q)]

theorem count_blkType {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hnd : (P.map Prod.fst).Nodup)
    (X : Finset (Fin D)) (v : Bool × ℕ × ℕ) :
    Multiset.count v (blkType P wt X).2.2 =
      ((P.map Prod.fst).toFinset.filter (fun B => (B ∩ X).Nonempty ∧
        (decide (B ⊆ X), (B ∩ X).card, wsum wt (B ∩ X)) = v)).card := by
  unfold blkType
  rw [Multiset.coe_count, count_filter_map, ← card_filter_list _ hnd]
  congr 1

end Pieces

section Fiber

variable {D : ℕ}

/-- The fibre of a piece label over `(i0, f, n, w)` is in bijection with the blocks `B` meeting `X_{i0}` whose
flag, size and weight are `(f, n, w)`. -/
theorem card_fiber (wt : Fin D → ℕ) (P : List (Finset (Fin D) × ℕ)) (c : List (Finset (Fin D)))
    (i0 : ℕ) (f : Bool) (n w : ℕ) :
    Fintype.card {b : ↥(pieceIdx P c) // pieceLab wt c b.1 = (i0, f, n, w)} =
      ((P.map Prod.fst).toFinset.filter (fun B => (B ∩ trainAt c i0).Nonempty ∧
        (decide (B ⊆ trainAt c i0), (B ∩ trainAt c i0).card, wsum wt (B ∩ trainAt c i0)) = (f, n, w))).card := by
  classical
  rw [Fintype.card_subtype]
  apply Finset.card_bij (fun b _ => b.1.2)
  · intro b hb
    rw [Finset.mem_filter] at hb
    obtain ⟨-, hb⟩ := hb
    obtain ⟨⟨j, B⟩, hbm⟩ := b
    obtain ⟨hj, hBL, hne⟩ := (mem_pieceIdx P c _).1 hbm
    simp only [pieceLab, pieceOf, Prod.mk.injEq] at hb hne
    obtain ⟨h1, h2, h3, h4⟩ := hb
    subst h1
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨hBL, hne, by simp only [Prod.mk.injEq]; exact ⟨h2, h3, h4⟩⟩
  · intro b1 hb1 b2 hb2 h
    rw [Finset.mem_filter] at hb1 hb2
    obtain ⟨-, hb1⟩ := hb1
    obtain ⟨-, hb2⟩ := hb2
    have e1 := congrArg (fun p => p.1) hb1
    have e2 := congrArg (fun p => p.1) hb2
    simp only [pieceLab, Prod.mk.injEq] at hb1 hb2
    exact Subtype.ext (Prod.ext (hb1.1.trans hb2.1.symm) h)
  · intro B hB
    rw [Finset.mem_filter, List.mem_toFinset] at hB
    obtain ⟨hBL, hne, heq⟩ := hB
    have hlt : i0 < (cblk univ c).length := by
      by_contra hlt
      rw [not_lt] at hlt
      rw [trainAt_eq_empty c hlt, Finset.inter_empty] at hne
      exact Finset.not_nonempty_empty hne
    have hmem : (i0, B) ∈ pieceIdx P c := (mem_pieceIdx P c _).2 ⟨hlt, hBL, hne⟩
    refine ⟨⟨(i0, B), hmem⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [pieceLab, pieceOf, Prod.mk.injEq]
    simp only [Prod.mk.injEq] at heq
    exact ⟨trivial, heq.1, heq.2.1, heq.2.2⟩

end Fiber

section Main

variable {D : ℕ}

theorem trainAt_eq_getElem (c : List (Finset (Fin D))) {i : ℕ} (h : i < (cblk univ c).length) :
    trainAt c i = (cblk univ c)[i] := by
  unfold trainAt
  rw [List.getD_eq_getElem _ _ h]

theorem trainAt_lt (c : List (Finset (Fin D))) {i : ℕ} (h : (trainAt c i).Nonempty) :
    i < (cblk univ c).length := by
  by_contra hlt
  rw [not_lt] at hlt
  rw [trainAt_eq_empty c hlt] at h
  exact Finset.not_nonempty_empty h

/-- Matching of the nonempty pieces of two patterns with equal local types. -/
theorem piece_match (wt wt' : Fin D → ℕ) (P P' : List (Finset (Fin D) × ℕ))
    (c c' : List (Finset (Fin D))) (hnd : (P.map Prod.fst).Nodup) (hnd' : (P'.map Prod.fst).Nodup)
    (hloc : ∀ i, blkType P wt (trainAt c i) = blkType P' wt' (trainAt c' i)) :
    ∃ g : ↥(pieceIdx P c) ≃ ↥(pieceIdx P' c'), ∀ b, pieceLab wt' c' (g b).1 = pieceLab wt c b.1 := by
  classical
  have hfib : ∀ θ : ℕ × Bool × ℕ × ℕ,
      Fintype.card {b : ↥(pieceIdx P c) // pieceLab wt c b.1 = θ} =
        Fintype.card {b : ↥(pieceIdx P' c') // pieceLab wt' c' b.1 = θ} := by
    rintro ⟨i0, f, n, w⟩
    rw [card_fiber, card_fiber, ← count_blkType hnd (trainAt c i0) (f, n, w),
      ← count_blkType hnd' (trainAt c' i0) (f, n, w), hloc i0]
  refine ⟨Equiv.ofFiberEquiv (f := fun b : ↥(pieceIdx P c) => pieceLab wt c b.1)
      (g := fun b' : ↥(pieceIdx P' c') => pieceLab wt' c' b'.1)
      (fun θ => Fintype.equivOfCardEq (hfib θ)), fun b => ?_⟩
  exact Equiv.ofFiberEquiv_map (f := fun b : ↥(pieceIdx P c) => pieceLab wt c b.1)
      (g := fun b' : ↥(pieceIdx P' c') => pieceLab wt' c' b'.1)
      (fun θ => Fintype.equivOfCardEq (hfib θ)) b

theorem mem_locPart {P : List (Finset (Fin D) × ℕ)} {X : Finset (Fin D)} {x : Finset (Fin D) × Bool} :
    x ∈ locPart P X ↔ ∃ B ∈ P.map Prod.fst, (B ∩ X).Nonempty ∧ (B ∩ X, decide (B ⊆ X)) = x := by
  unfold locPart
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨B, ⟨hB, hne⟩, rfl⟩
    exact ⟨B, hB, hne, rfl⟩
  · rintro ⟨B, hB, hne, rfl⟩
    exact ⟨B, ⟨hB, hne⟩, rfl⟩

theorem map_fst_permPat (σ : Equiv.Perm (Fin D)) (P : List (Finset (Fin D) × ℕ)) :
    (permPat σ P).map Prod.fst = (P.map Prod.fst).map (fun B => B.map σ.toEmbedding) := by
  unfold permPat
  simp [List.map_map, Function.comp_def]

theorem locType_conj {d : ℕ} {P P' : List (Finset (Fin D) × ℕ)} {wt wt' : Fin D → ℕ}
    {c c' : List (Finset (Fin D))} (hP : PatWF P wt) (hP' : PatWF P' wt') (hc : c ∈ chainsW wt d)
    (hc' : c' ∈ chainsW wt' d) (heq : locType P wt c = locType P' wt' c') :
    ∃ σ : Equiv.Perm (Fin D), wt' = wt ∘ σ.symm ∧ c' = permChain σ c ∧ SameLocal (permPat σ P) P' c' := by
  classical
  unfold chainsW at hc hc'
  obtain ⟨hlen, -, hpw⟩ := chainsFromW_spec' wt _ _ _ c hc
  obtain ⟨hlen', -, hpw'⟩ := chainsFromW_spec' wt' _ _ _ c' hc'
  have hn : (cblk univ c).length = (cblk univ c').length := by
    have := congrArg List.length heq
    simpa [locType] using this
  have hloc : ∀ i, blkType P wt (trainAt c i) = blkType P' wt' (trainAt c' i) := by
    intro i
    by_cases hi : i < (cblk univ c).length
    · have hi' : i < (cblk univ c').length := hn ▸ hi
      have hq : (cblk univ c).map (blkType P wt) = (cblk univ c').map (blkType P' wt') := heq
      have := congrArg (fun l => l[i]?) hq
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
        Option.map_some, Option.some.injEq] at this
      rw [trainAt_eq_getElem c hi, trainAt_eq_getElem c' hi']
      exact this
    · have hi' : ¬ i < (cblk univ c').length := by omega
      rw [trainAt_eq_empty c (by omega), trainAt_eq_empty c' (by omega)]
      simp [blkType, wsum]
  have hS : ∀ a, ∃! b : ↥(pieceIdx P c), a ∈ (fun b : ↥(pieceIdx P c) => pieceOf c b.1) b :=
    fun a => pieces_cover hP hpw a
  have hS' : ∀ a, ∃! b : ↥(pieceIdx P' c'), a ∈ (fun b : ↥(pieceIdx P' c') => pieceOf c' b.1) b :=
    fun a => pieces_cover hP' hpw' a
  obtain ⟨g, hg⟩ := piece_match wt wt' P P' c c' (blocks_nodup hP) (blocks_nodup hP') hloc
  have hE : ∀ b : ↥(pieceIdx P c), ∃ e : pieceOf c b.1 ≃ pieceOf c' (g b).1,
      ∀ x : pieceOf c b.1, wt' (e x : Fin D) = wt x := by
    intro b
    have hcard := congrArg (fun x => x.2.2.1) (hg b)
    have hws := congrArg (fun x => x.2.2.2) (hg b)
    simp only [pieceLab] at hcard hws
    have h1 := wsum_eq_card_filter wt hP.2.2.2.1 (pieceOf c b.1)
    have h2 := wsum_eq_card_filter wt' hP'.2.2.2.1 (pieceOf c' (g b).1)
    have h3 := Finset.card_filter_add_card_filter_not (s := pieceOf c b.1) (fun a => wt a = 1)
    have h4 := Finset.card_filter_add_card_filter_not (s := pieceOf c' (g b).1) (fun a => wt' a = 1)
    exact piece_equiv wt wt' hP.2.2.2.1 hP'.2.2.2.1 _ _ (by omega) (by omega)
  choose e he using hE
  obtain ⟨σ, hσ, hwσ⟩ := glue_perm wt wt' (fun b : ↥(pieceIdx P c) => pieceOf c b.1)
    (fun b' : ↥(pieceIdx P' c') => pieceOf c' b'.1) g hS hS' e (fun b x => he b x)
  have hwEq : wt' = wt ∘ σ.symm := by
    funext a
    have := hwσ (σ.symm a)
    rw [Equiv.apply_symm_apply] at this
    exact this
  have hpiece : ∀ b : ↥(pieceIdx P c), pieceOf c' (g b).1 = (pieceOf c b.1).map σ.toEmbedding := by
    intro b
    ext y
    rw [Finset.mem_map_equiv]
    have := hσ b (σ.symm y)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have hF2 : ∀ b : ↥(pieceIdx P c), (g b).1.1 = b.1.1 := by
    intro b
    have := congrArg (fun x => x.1) (hg b)
    simpa [pieceLab] using this
  have hF3 : ∀ b : ↥(pieceIdx P c), ((g b).1.2 ⊆ trainAt c' (g b).1.1 ↔ b.1.2 ⊆ trainAt c b.1.1) := by
    intro b
    have := congrArg (fun x => x.2.1) (hg b)
    exact decide_eq_decide.1 this
  have hX : ∀ i a, a ∈ trainAt c i ↔ σ a ∈ trainAt c' i := by
    intro i a
    constructor
    · intro ha
      have hi : i < (cblk univ c).length := trainAt_lt c ⟨a, ha⟩
      obtain ⟨b, hab, -⟩ := pieces_cover hP hpw a
      have hab' : a ∈ trainAt c b.1.1 := (Finset.mem_inter.1 hab).2
      have hbi : b.1.1 = i := trainAt_unique hpw ((mem_pieceIdx P c b.1).1 b.2).1 hi hab' ha
      have h1 : σ a ∈ (g b).1.2 ∩ trainAt c' (g b).1.1 := (hσ b a).1 hab
      have h2 := (Finset.mem_inter.1 h1).2
      rw [hF2 b, hbi] at h2
      exact h2
    · intro ha
      have hi' : i < (cblk univ c').length := trainAt_lt c' ⟨σ a, ha⟩
      obtain ⟨b', hb', -⟩ := pieces_cover hP' hpw' (σ a)
      have hbi' : b'.1.1 = i := trainAt_unique hpw' ((mem_pieceIdx P' c' b'.1).1 b'.2).1 hi'
        (Finset.mem_inter.1 hb').2 ha
      set b := g.symm b' with hb_def
      have hgb : g b = b' := g.apply_symm_apply b'
      have hab : a ∈ pieceOf c b.1 := by
        apply (hσ b a).2
        show σ a ∈ pieceOf c' (g b).1
        rw [hgb]
        exact hb'
      have hbb : b.1.1 = i := by
        have h := hF2 b
        rw [hgb] at h
        rw [← h]
        exact hbi'
      have h2 := (Finset.mem_inter.1 hab).2
      rw [hbb] at h2
      exact h2
  have hmapX : ∀ i, trainAt c' i = (trainAt c i).map σ.toEmbedding := by
    intro i
    ext x
    rw [Finset.mem_map_equiv]
    have := hX i (σ.symm x)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have hcperm : cblk univ c' = cblk univ (permChain σ c) := by
    rw [cblk_permChain]
    apply List.ext_getElem
    · simp [cblk_length, hn]
    · intro i h1 h2
      rw [List.getElem_map]
      have hi : i < (cblk univ c).length := by simpa [cblk_length] using h2
      rw [← trainAt_eq_getElem c' h1, hmapX i, trainAt_eq_getElem c hi]
  have hpermpw : List.Pairwise (fun A B : Finset (Fin D) => B ⊆ A) (permChain σ c) := by
    unfold permChain
    exact List.pairwise_map.2 (hpw.imp fun h => Finset.map_subset_map.2 h)
  have hpermc : c' = permChain σ c :=
    cblk_inj univ c' (permChain σ c) (fun A _ => subset_univ A) hpw' (fun A _ => subset_univ A)
      hpermpw hcperm
  refine ⟨σ, hwEq, hpermc, ?_⟩
  intro X hX'
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hX'
  rw [← trainAt_eq_getElem c' hi]
  have hinterX : ∀ B : Finset (Fin D), B.map σ.toEmbedding ∩ trainAt c' i = (B ∩ trainAt c i).map σ.toEmbedding := by
    intro B
    rw [hmapX i, ← Finset.map_inter]
  have hsubX : ∀ B : Finset (Fin D), B.map σ.toEmbedding ⊆ trainAt c' i ↔ B ⊆ trainAt c i := by
    intro B
    rw [hmapX i, Finset.map_subset_map]
  ext x
  rw [mem_locPart, mem_locPart, map_fst_permPat]
  constructor
  · rintro ⟨B', hB', hne, rfl⟩
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hB'
    rw [hinterX] at hne
    have hne' : (B ∩ trainAt c i).Nonempty := Finset.map_nonempty.1 hne
    have hmem : (i, B) ∈ pieceIdx P c := (mem_pieceIdx P c _).2 ⟨trainAt_lt c (hne'.mono Finset.inter_subset_right), hB, hne'⟩
    obtain ⟨b, hb⟩ : ∃ b : ↥(pieceIdx P c), b.1 = (i, B) := ⟨⟨(i, B), hmem⟩, rfl⟩
    have hgi : (g b).1.1 = i := by rw [hF2 b, hb]
    have hA : (g b).1.2 ∩ trainAt c' i = (B ∩ trainAt c i).map σ.toEmbedding := by
      have h := hpiece b
      unfold pieceOf at h
      rw [hgi, hb] at h
      exact h
    have hF : (g b).1.2 ⊆ trainAt c' i ↔ B ⊆ trainAt c i := by
      have h := hF3 b
      rw [hgi, hb] at h
      exact h
    refine ⟨(g b).1.2, ((mem_pieceIdx P' c' (g b).1).1 (g b).2).2.1, ?_, ?_⟩
    · rw [hA]
      exact Finset.map_nonempty.2 hne'
    · refine Prod.ext ?_ ?_
      · rw [hA, hinterX]
      · apply decide_eq_decide.2
        rw [hsubX]
        exact hF
  · rintro ⟨B'', hB'', hne, rfl⟩
    have hmem : (i, B'') ∈ pieceIdx P' c' := (mem_pieceIdx P' c' _).2 ⟨trainAt_lt c' (hne.mono Finset.inter_subset_right), hB'', hne⟩
    obtain ⟨b, hb⟩ : ∃ b : ↥(pieceIdx P c), g b = ⟨(i, B''), hmem⟩ :=
      ⟨g.symm ⟨(i, B''), hmem⟩, g.apply_symm_apply _⟩
    have hgi : (g b).1.1 = i := by rw [hb]
    have hbi : b.1.1 = i := by rw [← hF2 b]; exact hgi
    have hB2 : (g b).1.2 = B'' := by rw [hb]
    have hBmem : b.1.2 ∈ P.map Prod.fst := ((mem_pieceIdx P c b.1).1 b.2).2.1
    have hpn : (b.1.2 ∩ trainAt c i).Nonempty := by
      have h := ((mem_pieceIdx P c b.1).1 b.2).2.2
      unfold pieceOf at h
      rw [hbi] at h
      exact h
    have hA : (g b).1.2 ∩ trainAt c' i = (b.1.2 ∩ trainAt c i).map σ.toEmbedding := by
      have h := hpiece b
      unfold pieceOf at h
      rw [hgi, hbi] at h
      exact h
    have hF : (g b).1.2 ⊆ trainAt c' i ↔ b.1.2 ⊆ trainAt c i := by
      have h := hF3 b
      rw [hgi, hbi] at h
      exact h
    refine ⟨b.1.2.map σ.toEmbedding, List.mem_map.2 ⟨b.1.2, hBmem, rfl⟩, ?_, ?_⟩
    · rw [hinterX]
      exact Finset.map_nonempty.2 hpn
    · refine Prod.ext ?_ ?_
      · rw [hinterX, ← hB2, hA]
      · apply decide_eq_decide.2
        rw [← hB2, hsubX]
        exact hF.symm

end Main


end GwExponent.Algebra
