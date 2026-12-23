-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineSym

/-!
# Chains of one shape are conjugate; counting shapes (package `SpineConj`)

Every chain `c ∈ Ch_d(j)` is the image of the initial-segment chain of its shape under a row permutation;
the initial-segment chain of a realised shape is itself a chain; there are at most `(j+1)^d` shapes.
(MLS sect. 3, "One exceptional set per chain shape"; the count `(j/3+1)^d` of the notes is replaced by the cruder
`(j+1)^d`, which changes nothing asymptotically.)

Proof plan.
* `chainsFrom_spec` (induction on `d`): a chain `[S_1, …, S_d] ∈ chainsFrom d n0 U` has length `d`,
  `S_1 ⊆ U`, `S_{t+1} ⊆ S_t`, `n0 < 3|S_1| ≤ 2 n0`, `|S_t| < 3|S_{t+1}| ≤ 2|S_t|` (`Finset.mem_biUnion`,
  `Finset.mem_image`, `Finset.mem_filter`, `Finset.mem_powerset`).
* `shape_mem_lists`: entries are cards `≤ j` (`Finset.card_le_univ`), length `d`; induction on `d` with `lists`.
* `card_lists`: induction, `Finset.card_biUnion_le`, `Finset.card_image_le`, `Finset.card_range`, `pow_succ`.
* `canonChain_mem`: `Finset.card` of `iseg j n` is `n` for `n ≤ j` (`Fin.card_filter_lt`-type lemma), and the
  initial segments are nested, so the same size conditions hold; induction along `chainsFrom`.
* `chain_conj`: layer function `r x = #{t : x ∈ S_t}` for `c` and `r'` for the canonical chain; fibres have equal
  sizes (`|S_t| - |S_{t+1}|`); glue fibrewise bijections (`Fintype.equivOfCardEq` on the fibre subtypes,
  `Equiv.sigmaFiberEquiv`, `Equiv.sigmaCongrRight`); then `S_t = {x : r x ≥ t}` is the image of `iseg j |S_t|`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-! ### Helpers on `chainsFrom`, `iseg` and `canonChain` -/

/-- Unfolding of `chainsFrom` at depth `0`. -/
private theorem mem_chainsFrom_zero {n0 : ℕ} {U : Finset (Fin j)} {c : List (Finset (Fin j))} :
    c ∈ chainsFrom 0 n0 U ↔ c = [] := by
  simp [chainsFrom]

/-- Unfolding of `chainsFrom` at depth `d + 1`: the first set `S` lies in `U`, obeys the size window, and the
rest of the chain lies in `chainsFrom d |S| S`. -/
private theorem mem_chainsFrom_succ {d n0 : ℕ} {U : Finset (Fin j)} {c : List (Finset (Fin j))} :
    c ∈ chainsFrom (d + 1) n0 U ↔ ∃ S : Finset (Fin j), (S ⊆ U ∧ n0 < 3 * S.card ∧ 3 * S.card ≤ 2 * n0) ∧
      ∃ c' : List (Finset (Fin j)), c' ∈ chainsFrom d S.card S ∧ S :: c' = c := by
  simp [chainsFrom]

/-- A subset of `Fin j` has at most `j` elements. -/
private theorem card_le_j (S : Finset (Fin j)) : S.card ≤ j := by
  simpa using Finset.card_le_univ S

/-- Structure of chains: length `d`, every set inside `U`, and the sets are pairwise nested (later ones inside
earlier ones). -/
private theorem chainsFrom_spec : ∀ (d n0 : ℕ) (U : Finset (Fin j)) (c : List (Finset (Fin j))),
    c ∈ chainsFrom d n0 U →
      c.length = d ∧ (∀ A ∈ c, A ⊆ U) ∧ List.Pairwise (fun A B : Finset (Fin j) => B ⊆ A) c := by
  intro d
  induction d with
  | zero =>
    intro n0 U c hc
    rw [mem_chainsFrom_zero] at hc
    subst hc
    simp
  | succ d ih =>
    intro n0 U c hc
    obtain ⟨S, ⟨hSU, -, -⟩, c', hc', rfl⟩ := mem_chainsFrom_succ.1 hc
    obtain ⟨hlen, hsub, hpw⟩ := ih _ _ _ hc'
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro A hA
      rcases List.mem_cons.1 hA with rfl | hA
      · exact hSU
      · exact (hsub A hA).trans hSU
    · exact List.pairwise_cons.2 ⟨fun B hB => hsub B hB, hpw⟩

/-- The initial segment `{c : c < m}` has `m` elements when `m ≤ j`. -/
private theorem card_iseg {m : ℕ} (hm : m ≤ j) : (iseg j m).card = m := by
  unfold iseg
  rw [Fin.card_filter_val_lt, min_eq_right hm]

/-- Initial segments are monotone in their length. -/
private theorem iseg_mono {m m' : ℕ} (h : m ≤ m') : iseg j m ⊆ iseg j m' := by
  intro x hx
  simp only [iseg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  omega

/-- The initial segment of full length is everything. -/
private theorem iseg_full : iseg j j = univ := by
  ext x
  simp [iseg, Fin.is_lt]

/-- Shape of the canonical chain with entries `≤ j`. -/
private theorem shapeOf_canon_of_le (σ : List ℕ) : (∀ m ∈ σ, m ≤ j) → shapeOf (canonChain j σ) = σ := by
  induction σ with
  | nil => intro _; rfl
  | cons m σ ih =>
    intro h
    have hm : m ≤ j := h m (by simp)
    have hσ : ∀ k ∈ σ, k ≤ j := fun k hk => h k (by simp [hk])
    show (iseg j m).card :: shapeOf (canonChain j σ) = m :: σ
    rw [card_iseg hm, ih hσ]

/-- The canonical chain of a chain-shape stays in the chain class: general form with an ambient set `U`. -/
private theorem canonChain_mem_gen : ∀ (d n0 : ℕ) (U : Finset (Fin j)) (c : List (Finset (Fin j))),
    c ∈ chainsFrom d n0 U → canonChain j (shapeOf c) ∈ chainsFrom d n0 (iseg j U.card) := by
  intro d
  induction d with
  | zero =>
    intro n0 U c hc
    rw [mem_chainsFrom_zero] at hc
    subst hc
    exact (mem_chainsFrom_zero).2 rfl
  | succ d ih =>
    intro n0 U c hc
    obtain ⟨S, ⟨hSU, h1, h2⟩, c', hc', rfl⟩ := mem_chainsFrom_succ.1 hc
    have hS : S.card ≤ j := card_le_j S
    have hU : S.card ≤ U.card := Finset.card_le_card hSU
    have hmem := ih _ _ _ hc'
    rw [mem_chainsFrom_succ]
    refine ⟨iseg j S.card, ⟨iseg_mono hU, ?_, ?_⟩, canonChain j (shapeOf c'), ?_, rfl⟩
    · rw [card_iseg hS]; exact h1
    · rw [card_iseg hS]; exact h2
    · rw [card_iseg hS]; exact hmem

/-- Shapes of chains are lists of length `d` with entries `≤ j`. -/
private theorem shape_lists_gen : ∀ (d n0 : ℕ) (U : Finset (Fin j)) (c : List (Finset (Fin j))),
    c ∈ chainsFrom d n0 U → shapeOf c ∈ lists d j := by
  intro d
  induction d with
  | zero =>
    intro n0 U c hc
    rw [mem_chainsFrom_zero] at hc
    subst hc
    simp [lists, shapeOf]
  | succ d ih =>
    intro n0 U c hc
    obtain ⟨S, ⟨hSU, -, -⟩, c', hc', rfl⟩ := mem_chainsFrom_succ.1 hc
    have hS : S.card ≤ j := card_le_j S
    show S.card :: shapeOf c' ∈ lists (d + 1) j
    rw [lists, Finset.mem_biUnion]
    exact ⟨S.card, Finset.mem_range.2 (by omega),
      Finset.mem_image.2 ⟨shapeOf c', ih _ _ _ hc', rfl⟩⟩

/-- A subset `A ⊆ S` keeps its cardinality when restricted to the subtype `{x // x ∈ S}`. -/
private theorem card_subtype_sub {α : Type} [DecidableEq α] {S A : Finset α} (h : A ⊆ S) :
    (A.subtype (fun x => x ∈ S)).card = A.card := by
  rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx => h hx)]

/-- Restricting a nested list of sets to a subtype keeps it nested. -/
private theorem pw_subtype {α : Type} [DecidableEq α] (S : Finset α) (cs : List (Finset α))
    (h : List.Pairwise (fun A B : Finset α => B ⊆ A) cs) :
    List.Pairwise (fun A B : Finset {x // x ∈ S} => B ⊆ A)
      (cs.map (fun A => A.subtype (fun x => x ∈ S))) := by
  rw [List.pairwise_map]
  refine h.imp ?_
  intro A B hBA x hx
  rw [Finset.mem_subtype] at hx ⊢
  exact hBA hx

/-- Subtype of a set inside `S` maps back to the set. -/
private theorem subtype_back {α : Type} [DecidableEq α] (S B : Finset α) (h : B ⊆ S) :
    (B.subtype (fun x => x ∈ S)).map (Function.Embedding.subtype _) = B := by
  rw [Finset.subtype_map, Finset.filter_true_of_mem (fun x hx => h hx)]

/-- Transport of a set through a two-block equivalence that restricts to `e0` on `S`. -/
private theorem map_pass {α β : Type} [DecidableEq α] [DecidableEq β] (S : Finset α) (T : Finset β)
    (e0 : {x // x ∈ S} ≃ {y // y ∈ T}) (ef : α ≃ β)
    (he : ∀ x (hx : x ∈ S), ef x = (e0 ⟨x, hx⟩ : β)) (A : Finset α) (hA : A ⊆ S) :
    ((A.subtype (fun x => x ∈ S)).map e0.toEmbedding).map (Function.Embedding.subtype (fun y => y ∈ T))
      = A.map ef.toEmbedding := by
  ext y
  simp only [Finset.mem_map, Finset.mem_subtype, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x.1, hx, ?_⟩
    rw [he x.1 (hA hx)]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨e0 ⟨x, hA hx⟩, ⟨⟨x, hA hx⟩, by simpa using hx, rfl⟩, ?_⟩
    rw [he x (hA hx)]

/-- Two nested chains of equal shape over types of equal size are carried onto each other by an equivalence.
Induction on the length; the tail lives on the subtypes `S` and `T` of the heads. -/
private theorem conj_gen : ∀ (n : ℕ) {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (c : List (Finset α)) (c' : List (Finset β)), c.length = n →
    List.Pairwise (fun A B : Finset α => B ⊆ A) c →
    List.Pairwise (fun A B : Finset β => B ⊆ A) c' →
    c.map Finset.card = c'.map Finset.card → Fintype.card α = Fintype.card β →
    ∃ e : α ≃ β, c.map (fun A => A.map e.toEmbedding) = c' := by
  intro n
  induction n with
  | zero =>
    intro α β _ _ _ _ c c' hn _ _ hsh hcard
    cases c with
    | nil =>
      cases c' with
      | nil => exact ⟨Fintype.equivOfCardEq hcard, rfl⟩
      | cons T ct => simp at hsh
    | cons S cs => simp at hn
  | succ n ih =>
    intro α β _ _ _ _ c c' hn hc hc' hsh hcard
    cases c with
    | nil => simp at hn
    | cons S cs =>
      cases c' with
      | nil => simp at hsh
      | cons T ct =>
        simp only [List.map_cons, List.cons.injEq] at hsh
        obtain ⟨hST, hsh'⟩ := hsh
        have hcs : cs.length = n := by simpa using hn
        obtain ⟨hcS, hcs_pw⟩ := List.pairwise_cons.1 hc
        obtain ⟨hcT, hct_pw⟩ := List.pairwise_cons.1 hc'
        have hcS' : Fintype.card {x // x ∈ S} = S.card := by simp
        have hcT' : Fintype.card {y // y ∈ T} = T.card := by simp
        have hcc : Fintype.card {x // x ∉ S} = Fintype.card {y // y ∉ T} := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard, hcS', hcT', hST]
        have hsub_sh : (cs.map (fun A => A.subtype (fun x => x ∈ S))).map Finset.card
            = cs.map Finset.card := by
          rw [List.map_map]
          exact List.map_congr_left (fun A hA => card_subtype_sub (hcS A hA))
        have hsub_sh' : (ct.map (fun B => B.subtype (fun y => y ∈ T))).map Finset.card
            = ct.map Finset.card := by
          rw [List.map_map]
          exact List.map_congr_left (fun B hB => card_subtype_sub (hcT B hB))
        obtain ⟨e0, he0⟩ := ih (cs.map (fun A => A.subtype (fun x => x ∈ S)))
          (ct.map (fun B => B.subtype (fun y => y ∈ T)))
          (by simpa using hcs) (pw_subtype S cs hcs_pw) (pw_subtype T ct hct_pw)
          (hsub_sh.trans (hsh'.trans hsub_sh'.symm)) (by rw [hcS', hcT', hST])
        let e1 : {x // x ∉ S} ≃ {y // y ∉ T} := Fintype.equivOfCardEq hcc
        let ef : α ≃ β := (Equiv.sumCompl (fun x => x ∈ S)).symm.trans
          ((e0.sumCongr e1).trans (Equiv.sumCompl (fun y => y ∈ T)))
        have he : ∀ x (hx : x ∈ S), ef x = (e0 ⟨x, hx⟩ : β) := by
          intro x hx
          simp [ef, Equiv.sumCompl_symm_apply_of_pos hx]
        refine ⟨ef, ?_⟩
        have hhead : S.map ef.toEmbedding = T := by
          ext y
          constructor
          · intro hy
            obtain ⟨x, hx, hxy⟩ := Finset.mem_map.1 hy
            rw [← hxy, Equiv.coe_toEmbedding, he x hx]
            exact (e0 ⟨x, hx⟩).2
          · intro hy
            have hmem : (e0.symm ⟨y, hy⟩).1 ∈ S := (e0.symm ⟨y, hy⟩).2
            refine Finset.mem_map.2 ⟨(e0.symm ⟨y, hy⟩).1, hmem, ?_⟩
            rw [Equiv.coe_toEmbedding, he _ hmem]
            simp
        have htail : cs.map (fun A => A.map ef.toEmbedding) = ct := by
          calc cs.map (fun A => A.map ef.toEmbedding)
              = ((cs.map (fun A => A.subtype (fun x => x ∈ S))).map (fun A => A.map e0.toEmbedding)).map
                  (fun X => X.map (Function.Embedding.subtype (fun y => y ∈ T))) := by
                rw [List.map_map, List.map_map]
                exact List.map_congr_left (fun A hA => (map_pass S T e0 ef he A (hcS A hA)).symm)
            _ = (ct.map (fun B => B.subtype (fun y => y ∈ T))).map
                  (fun X => X.map (Function.Embedding.subtype (fun y => y ∈ T))) := by
                rw [he0]
            _ = ct := by
                rw [List.map_map]
                exact (List.map_congr_left (fun B hB => subtype_back T B (hcT B hB))).trans
                  (List.map_id ct)
        simp only [List.map_cons]
        rw [hhead, htail]

/-! ### Statements -/

theorem chains_length {d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) : c.length = d := by
  exact (chainsFrom_spec d j univ c hc).1

theorem shape_mem_lists {d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) : shapeOf c ∈ lists d j := by
  exact shape_lists_gen d j univ c hc

theorem card_lists (d N : ℕ) : (lists d N).card ≤ (N + 1) ^ d := by
  induction d with
  | zero => simp [lists]
  | succ d ih =>
    rw [lists, pow_succ']
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum (fun m _ => (Finset.card_image_le.trans ih : _))).trans ?_
    simp

theorem canonChain_mem {d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) :
    canonChain j (shapeOf c) ∈ chains j d := by
  have h := canonChain_mem_gen d j univ c hc
  rw [Finset.card_univ, Fintype.card_fin, iseg_full] at h
  exact h

theorem shapeOf_canonChain {d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) :
    shapeOf (canonChain j (shapeOf c)) = shapeOf c := by
  apply shapeOf_canon_of_le
  intro m hm
  simp only [shapeOf, List.mem_map] at hm
  obtain ⟨A, -, rfl⟩ := hm
  exact card_le_j A

theorem chain_conj {d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) :
    ∃ π : Equiv.Perm (Fin j), c = permChain π (canonChain j (shapeOf c)) := by
  obtain ⟨-, -, hpw⟩ := chainsFrom_spec d j univ c hc
  have hcanon : canonChain j (shapeOf c) = c.map (fun A => iseg j A.card) := by
    simp only [canonChain, shapeOf, List.map_map]
    rfl
  have hcpw : List.Pairwise (fun A B : Finset (Fin j) => B ⊆ A) (canonChain j (shapeOf c)) := by
    rw [hcanon, List.pairwise_map]
    exact hpw.imp (fun h => iseg_mono (Finset.card_le_card h))
  obtain ⟨e, he⟩ := conj_gen _ (canonChain j (shapeOf c)) c rfl hcpw hpw
    (shapeOf_canonChain hc) rfl
  exact ⟨e, he.symm⟩

end GwExponent.Algebra
