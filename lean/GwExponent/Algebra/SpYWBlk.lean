-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXWChainSum
import GwExponent.Algebra.SpineConj
import GwExponent.Algebra.SpYDefs

/-!
# Weighted chains: block weights and conjugation to an initial-segment chain (package `SpYWBlk`)

Source: SPINE2.md Lemma 2.3 (a) (`w(S_t) > W/3^t`, `w(S_{t-1} \ S_t) > W/3^t`) and Thm 2.5 proof ("k_t = w(X_t) ≥ 8
for t ≤ d"); part Spine's `chain_conj` (every chain is a row permutation of the initial-segment chain of its shape),
here for weighted chains and in the prefix-layout form `prefChain` used by the bridge.
- `wchain_blocks_ge`: if `c ∈ chainsW wt d` and `8·3^d ≤ w(univ)`, every train block except the context
  (`(cblk univ c).tail` = `[S_1 \ S_2, …, S_{d-1} \ S_d, S_d]`) has weight `≥ 8`.
- `wchain_conj`: for `c ∈ chainsW wt d`, `d ≥ 1`: `c = permChain π (prefChain D ℓ (d-1))` for some layout with
  `pl ℓ (d-1) + b = D`.
Proof plan.
1. From the filter of `chainsFromW` (`n0 < 3 w(S) ≤ 2 n0`, `S ⊆ U`), by induction on `d` (as `chainsW_weights`):
   `w(S_t) · 3^t > W` and `w(S_{t-1} \ S_t) = w(S_{t-1}) - w(S_t) ≥ w(S_{t-1})/3` (`Finset.sum_sdiff`), so
   `3^t · w(S_{t-1} \ S_t) > W ≥ 8·3^d`, i.e. `w > 8·3^{d-t} ≥ 8` (`Nat.pow_le_pow_right`, `omega`/`nlinarith`).
2. `wchain_conj`: the chain is pairwise nested (`S ⊆ U` in every step); `ℓ := blk (shapeOf c)` (SpineDefs) and
   `pl (blk σ) t = σ_{d-1-t}` (as `pl_blk`, SpineBlocks); the conjugating permutation is built as in SpineConj's
   `conj_gen` (fibrewise bijections `S_{t} \ S_{t+1} ≃ iseg-differences` of equal cardinality, glued; `Equiv.Perm`
   from `Finset.equivOfCardEq`-type lemmas). `prefChain D ℓ (d-1) = canonChain D (shapeOf c)` by `List.map` over
   `List.range` (reverse) and `pl_blk`.
-/

open Finset

namespace GwExponent.Algebra

variable {D : ℕ}

/-! ### Helpers on weighted chains -/

/-- Unfolding of the weighted chains of depth `d + 1`: the first set `S` lies in `U`, passes the weight filter, and the
rest is a weighted chain of depth `d` below `S` with threshold `w(S)`. -/
private theorem mem_chainsFromW_succ {wt : Fin D → ℕ} {d n0 : ℕ} {U : Finset (Fin D)}
    {c : List (Finset (Fin D))} :
    c ∈ chainsFromW wt (d + 1) n0 U ↔ ∃ S : Finset (Fin D),
      (S ⊆ U ∧ n0 < 3 * wsum wt S ∧ 3 * wsum wt S ≤ 2 * n0) ∧
      ∃ c' : List (Finset (Fin D)), c' ∈ chainsFromW wt d (wsum wt S) S ∧ S :: c' = c := by
  simp [chainsFromW]

/-- Depth-zero weighted chains: only the empty chain. -/
private theorem chainsFromW_zero' (wt : Fin D → ℕ) (n0 : ℕ) (U : Finset (Fin D)) :
    chainsFromW wt 0 n0 U = {[]} := by
  rw [chainsFromW]

/-- Structure of weighted chains: length `d`, every set inside `U`, and the sets are pairwise nested. -/
private theorem chainsFromW_spec (wt : Fin D → ℕ) : ∀ (d n0 : ℕ) (U : Finset (Fin D))
    (c : List (Finset (Fin D))), c ∈ chainsFromW wt d n0 U →
      c.length = d ∧ (∀ A ∈ c, A ⊆ U) ∧ List.Pairwise (fun A B : Finset (Fin D) => B ⊆ A) c := by
  intro d
  induction d with
  | zero =>
    intro n0 U c hc
    rw [chainsFromW_zero', Finset.mem_singleton] at hc
    subst hc
    simp
  | succ d ih =>
    intro n0 U c hc
    obtain ⟨S, ⟨hSU, -, -⟩, c', hc', rfl⟩ := mem_chainsFromW_succ.1 hc
    obtain ⟨hlen, hsub, hpw⟩ := ih _ _ _ hc'
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro A hA
      rcases List.mem_cons.1 hA with rfl | hA
      · exact hSU
      · exact (hsub A hA).trans hSU
    · exact List.pairwise_cons.2 ⟨fun B hB => hsub B hB, hpw⟩

/-- Weighted-chain block weights: every train block of `cblk U c` has weight `≥ 8` when `8·3^d ≤ n0 = w(U)`.
The context block `U \ S_1` has weight `≥ n0/3`, the other blocks are controlled by the recursion. -/
private theorem cblk_ge (wt : Fin D → ℕ) : ∀ (d n0 : ℕ) (U : Finset (Fin D)) (c : List (Finset (Fin D))),
    c ∈ chainsFromW wt d n0 U → wsum wt U = n0 → 8 * 3 ^ d ≤ n0 → ∀ X ∈ cblk U c, 8 ≤ wsum wt X := by
  intro d
  induction d with
  | zero =>
    intro n0 U c hc hU hn X hX
    rw [chainsFromW_zero', Finset.mem_singleton] at hc
    subst hc
    simp only [cblk, List.mem_singleton] at hX
    subst hX
    simp only [pow_zero, mul_one] at hn
    omega
  | succ d ih =>
    intro n0 U c hc hU hn X hX
    obtain ⟨S, ⟨hSU, h1, h2⟩, c', hc', rfl⟩ := mem_chainsFromW_succ.1 hc
    simp only [cblk, List.mem_cons] at hX
    rw [pow_succ] at hn
    have hpow : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    rcases hX with rfl | hX
    · have hsum : wsum wt (U \ S) + wsum wt S = wsum wt U := by
        unfold wsum
        exact Finset.sum_sdiff hSU
      omega
    · exact ih (wsum wt S) S c' hc' rfl (by omega) X hX

/-- The weights of the context and of the train blocks of a weighted chain are at least `8` (pointwise form of
`wchain_blocks_ge`, here with the full list `cblk univ c`). -/
private theorem wchain_cblk_ge (wt : Fin D → ℕ) {d : ℕ} {c : List (Finset (Fin D))} (hc : c ∈ chainsW wt d)
    (hW : 8 * 3 ^ d ≤ wsum wt univ) : ∀ X ∈ cblk univ c, 8 ≤ wsum wt X :=
  cblk_ge wt d (wsum wt univ) univ c hc rfl hW

/-- Adjacent entries of a sequence that is antitone (as a pairwise relation) decrease weakly, with `getD`. -/
private theorem getD_anti_of_pw {σ : List ℕ} (h : σ.Pairwise (fun a b => b ≤ a)) {k : ℕ} (hk : k + 1 < σ.length) :
    σ.getD (k + 1) 0 ≤ σ.getD k 0 := by
  rw [List.getD_eq_getElem σ 0 (show k + 1 < σ.length by omega),
    List.getD_eq_getElem σ 0 (show k < σ.length by omega)]
  exact List.pairwise_iff_getElem.1 h k (k + 1) (by omega) hk (by omega)

/-- The shape of a nested chain is pairwise antitone. -/
private theorem shape_pw {c : List (Finset (Fin D))} (hpw : List.Pairwise (fun A B : Finset (Fin D) => B ⊆ A) c) :
    (c.map Finset.card).Pairwise (fun a b => b ≤ a) :=
  List.pairwise_map.2 (hpw.imp fun h => Finset.card_le_card h)

/-- Prefix sums of the block lengths of an antitone shape telescope to its entries:
`pl (blk σ) t = σ_{n-1-t}` (with `n = |σ|`, `σ` pairwise antitone). -/
private theorem pl_blk_of_pw : ∀ (σ : List ℕ), σ.Pairwise (fun a b => b ≤ a) →
    ∀ t < σ.length, pl (blk σ) t = σ.getD (σ.length - 1 - t) 0 := by
  intro σ hpw t
  induction t with
  | zero =>
    intro ht
    show blk σ 0 = _
    simp [blk]
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    show pl (blk σ) t + blk σ (t + 1) = _
    rw [ih']
    have e1 : σ.length - (t + 1) = σ.length - 1 - t := by omega
    have e2 : σ.length - 1 - (t + 1) = σ.length - 2 - t := by omega
    have e3 : σ.length - 2 - t + 1 = σ.length - 1 - t := by omega
    have hanti : σ.getD (σ.length - 2 - t + 1) 0 ≤ σ.getD (σ.length - 2 - t) 0 :=
      getD_anti_of_pw hpw (by omega)
    rw [e3] at hanti
    unfold blk
    rw [e1, e2]
    omega

/-- Restricting a nested list of sets to a subtype keeps it nested. -/
private theorem wpw_subtype {α : Type} [DecidableEq α] (S : Finset α) (cs : List (Finset α))
    (h : List.Pairwise (fun A B : Finset α => B ⊆ A) cs) :
    List.Pairwise (fun A B : Finset {x // x ∈ S} => B ⊆ A)
      (cs.map (fun A => A.subtype (fun x => x ∈ S))) := by
  rw [List.pairwise_map]
  refine h.imp ?_
  intro A B hBA x hx
  rw [Finset.mem_subtype] at hx ⊢
  exact hBA hx

/-- A subset `A ⊆ S` keeps its cardinality when restricted to the subtype `{x // x ∈ S}`. -/
private theorem wcard_subtype_sub {α : Type} [DecidableEq α] {S A : Finset α} (h : A ⊆ S) :
    (A.subtype (fun x => x ∈ S)).card = A.card := by
  rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx => h hx)]

/-- Subtype of a set inside `S` maps back to the set. -/
private theorem wsubtype_back {α : Type} [DecidableEq α] (S B : Finset α) (h : B ⊆ S) :
    (B.subtype (fun x => x ∈ S)).map (Function.Embedding.subtype _) = B := by
  rw [Finset.subtype_map, Finset.filter_true_of_mem (fun x hx => h hx)]

/-- Transport of a set through a two-block equivalence that restricts to `e0` on `S`. -/
private theorem wmap_pass {α β : Type} [DecidableEq α] [DecidableEq β] (S : Finset α) (T : Finset β)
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
(Copy of the private `conj_gen` of SpineConj, with the helpers renamed `w…`.) -/
private theorem wconj_gen : ∀ (n : ℕ) {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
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
          exact List.map_congr_left (fun A hA => wcard_subtype_sub (hcS A hA))
        have hsub_sh' : (ct.map (fun B => B.subtype (fun y => y ∈ T))).map Finset.card
            = ct.map Finset.card := by
          rw [List.map_map]
          exact List.map_congr_left (fun B hB => wcard_subtype_sub (hcT B hB))
        obtain ⟨e0, he0⟩ := ih (cs.map (fun A => A.subtype (fun x => x ∈ S)))
          (ct.map (fun B => B.subtype (fun y => y ∈ T)))
          (by simpa using hcs) (wpw_subtype S cs hcs_pw) (wpw_subtype T ct hct_pw)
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
                exact List.map_congr_left (fun A hA => (wmap_pass S T e0 ef he A (hcS A hA)).symm)
            _ = (ct.map (fun B => B.subtype (fun y => y ∈ T))).map
                  (fun X => X.map (Function.Embedding.subtype (fun y => y ∈ T))) := by
                rw [he0]
            _ = ct := by
                rw [List.map_map]
                exact (List.map_congr_left (fun B hB => wsubtype_back T B (hcT B hB))).trans
                  (List.map_id ct)
        simp only [List.map_cons]
        rw [hhead, htail]

/-- Initial segment `{c : c < m}` of `Fin D` has `m` elements when `m ≤ D`. -/
private theorem wcard_iseg {m : ℕ} (hm : m ≤ D) : (iseg D m).card = m := by
  unfold iseg
  rw [Fin.card_filter_val_lt, min_eq_right hm]

/-- Initial segments are monotone in their length. -/
private theorem wiseg_mono {m m' : ℕ} (h : m ≤ m') : iseg D m ⊆ iseg D m' := by
  intro x hx
  simp only [iseg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  omega

/-- Shape of the canonical chain with entries `≤ D`. -/
private theorem wshape_canon : ∀ (σ : List ℕ), (∀ m ∈ σ, m ≤ D) → shapeOf (canonChain D σ) = σ := by
  intro σ
  induction σ with
  | nil => intro _; rfl
  | cons m σ ih =>
    intro h
    have hm : m ≤ D := h m (by simp)
    have hσ : ∀ k ∈ σ, k ≤ D := fun k hk => h k (by simp [hk])
    show (iseg D m).card :: shapeOf (canonChain D σ) = m :: σ
    rw [wcard_iseg hm, ih hσ]

/-- The prefix chain of the layout of an antitone shape of length `n + 1` is the canonical chain of the shape. -/
private theorem prefChain_blk (σ : List ℕ) (hpw : σ.Pairwise (fun a b => b ≤ a)) (n : ℕ)
    (hn : σ.length = n + 1) : prefChain D (blk σ) n = canonChain D σ := by
  unfold prefChain canonChain
  apply List.ext_getElem
  · simp [hn]
  · intro i h1 h2
    have hi : i < n + 1 := by simpa using h1
    have hi' : i < σ.length := by omega
    simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
    have e0 : n + 1 - 1 - i = n - i := by omega
    rw [e0]
    congr 1
    rw [pl_blk_of_pw σ hpw (n - i) (by omega)]
    have e : σ.length - 1 - (n - i) = i := by omega
    rw [e, List.getD_eq_getElem σ 0 hi']

/-! ### Statements -/

theorem wchain_blocks_ge (wt : Fin D → ℕ) {d : ℕ} {c : List (Finset (Fin D))} (hc : c ∈ chainsW wt d)
    (hW : 8 * 3 ^ d ≤ wsum wt univ) : ∀ X ∈ (cblk univ c).tail, 8 ≤ wsum wt X := by
  intro X hX
  exact wchain_cblk_ge wt hc hW X (List.mem_of_mem_tail hX)

theorem wchain_conj (wt : Fin D → ℕ) {d : ℕ} (hd : 1 ≤ d) {c : List (Finset (Fin D))} (hc : c ∈ chainsW wt d) :
    ∃ (π : Equiv.Perm (Fin D)) (ℓ : ℕ → ℕ) (b : ℕ), pl ℓ (d - 1) + b = D ∧
      c = permChain π (prefChain D ℓ (d - 1)) := by
  obtain ⟨hlen, hsub, hpw⟩ := chainsFromW_spec wt d (wsum wt univ) univ c hc
  have hσpw : (shapeOf c).Pairwise (fun a b => b ≤ a) := shape_pw hpw
  have hlenσ : (shapeOf c).length = d := by simp [shapeOf, hlen]
  have hle : ∀ A ∈ c, A.card ≤ D := fun A _ => by simpa using Finset.card_le_univ A
  have hσle : ∀ m ∈ shapeOf c, m ≤ D := by
    intro m hm
    simp only [shapeOf, List.mem_map] at hm
    obtain ⟨A, hA, rfl⟩ := hm
    exact hle A hA
  obtain ⟨n, hn⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hdn : d - 1 = n := by omega
  -- the canonical chain of the shape is a nested chain with the same shape as `c`
  have hKpw : (canonChain D (shapeOf c)).Pairwise (fun A B : Finset (Fin D) => B ⊆ A) := by
    unfold canonChain
    rw [List.pairwise_map]
    exact hσpw.imp (fun h => wiseg_mono h)
  obtain ⟨e, he⟩ := wconj_gen _ (canonChain D (shapeOf c)) c rfl hKpw hpw
    (wshape_canon (shapeOf c) hσle) rfl
  have hpref : prefChain D (blk (shapeOf c)) n = canonChain D (shapeOf c) :=
    prefChain_blk (shapeOf c) hσpw n (by omega)
  have hpl : pl (blk (shapeOf c)) (d - 1) = (shapeOf c).getD 0 0 := by
    rw [hdn, pl_blk_of_pw _ hσpw n (by omega)]
    congr 1
    omega
  have h0 : (shapeOf c).getD 0 0 ≤ D := by
    have hlt : 0 < (shapeOf c).length := by omega
    rw [List.getD_eq_getElem _ _ hlt]
    exact hσle _ (List.getElem_mem hlt)
  refine ⟨e, blk (shapeOf c), D - pl (blk (shapeOf c)) (d - 1), ?_, ?_⟩
  · rw [hpl]
    omega
  · rw [hdn, hpref]
    exact he.symm

end GwExponent.Algebra
