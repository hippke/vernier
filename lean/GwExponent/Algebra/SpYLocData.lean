-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYDefs

/-!
# Local data of a configuration on a prefix layout (package `SpYLocData`)

Source: SPINE2.md Lemma 2.4 (classification of blocks: internal traces, active internal blocks, bonds = active blocks
meeting two or more train blocks; "E_t depends only on ... the local type of the pattern in X_t ... not on how the
bonds connect different train blocks"). Positions `Fin n` with `n = pl ℓ D' + b`, chain `c = prefChain n ℓ D'`:
train block `t ≤ D'` = positions `[pl ℓ t - ℓ t, pl ℓ t)`, final block `[pl ℓ D', n)`. For a well-formed configuration:
- `sameLocal_data`: the local data `kdN`, `rpN` depend on `P` only through its local restrictions (`SameLocal`);
- `bondId_injOn` / `bondId_injOn_fin`: the gluing `bondId P` is injective on the used slots of every block;
- `bond_cover`: every global bond index meets at least two blocks (a bond is not inside one train block);
- `local_hin` / `local_hinF`: every internal block with `e ≥ 1` has a weighted position (hypothesis of SpYLocal);
- `blk_mem_tail`, `blk_wsum`, `blk_wsum_fin`, `wsum_blocks`: train block `t` is an entry of `(cblk univ c).tail`, the
  local weight sums are `w(X_t)`, and they add up to `w(univ)`.
Proof plan. `cblk univ (prefChain n ℓ D')` = `[univ \ iseg (pl D'), iseg (pl D') \ iseg (pl (D'-1)), …, iseg (pl 0)]`
(induction on `D'`, `List.range_succ`, `List.reverse_append`); the train block containing `k` is found from
`pl ℓ t - ℓ t ≤ k < pl ℓ t` (`tblkOf` via `List.find?_eq_some`, blocks pairwise disjoint). The block of `P` containing
`a` (`blkOf`, `List.find?`) is the unique one by `PatWF` (pairwise disjoint, covering). `sameLocal_data`: the piece
`(blkOf P a ∩ X, blkOf P a ⊆ X)` lies in `locPart P X = locPart P0 X`, pieces of one block are disjoint and cover `X`,
so `P0`'s piece containing `a` is the same set with the same flag; for internal pieces `piece = block`, so
`wsum wt (blkOf · a)` agrees; `repP` is the least element of the piece. `bondId_injOn`: distinct used slots are
representatives of distinct pieces of `X_t`, hence of distinct blocks; `bondId` = least element of the block, and
distinct disjoint blocks have distinct least elements. `bond_cover`: a bond block `B ⊄ X_t` meets `X_t` and some other
train block `X_{t'}` (covering by `cblk`); in both its piece representative is a used slot with `bondId = min B`.
`blk_wsum`: `Finset.sum_bij` between `Fin (ℓ t)` and `X_t` via `p ↦ pl ℓ t - ℓ t + p` (`natF` unfolds); `wsum_blocks`:
`Finset.sum_range_succ`, `iseg` differences telescoping (`Finset.sum_sdiff`).
-/

open Finset

namespace GwExponent.Algebra

variable {ℓ : ℕ → ℕ} {D' b : ℕ}

/-! ### Prefix layout arithmetic -/

/-- Removing the block length of level `t + 1` leaves the prefix length of level `t`. -/
private theorem pl_succ_sub (ℓ : ℕ → ℕ) (t : ℕ) : pl ℓ (t + 1) - ℓ (t + 1) = pl ℓ t := by
  simp [pl]

/-- A block length is at most the prefix length. -/
private theorem ell_le_pl (ℓ : ℕ → ℕ) (t : ℕ) : ℓ t ≤ pl ℓ t := by
  cases t with
  | zero => simp [pl]
  | succ t => simp only [pl]; omega

/-- Prefix lengths are monotone. -/
private theorem pl_mono (ℓ : ℕ → ℕ) {s t : ℕ} (h : s ≤ t) : pl ℓ s ≤ pl ℓ t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => simp only [pl]; omega

/-- Membership in an initial segment. -/
private theorem mem_iseg' {j n : ℕ} (x : Fin j) : x ∈ iseg j n ↔ x.val < n := by
  simp [iseg]

/-- The prefix chain one level up. -/
private theorem prefChain_succ (D : ℕ) (ℓ : ℕ → ℕ) (k : ℕ) :
    prefChain D ℓ (k + 1) = iseg D (pl ℓ (k + 1)) :: prefChain D ℓ k := by
  simp [prefChain, List.range_succ]

/-- The train blocks `cblk` of the prefix chain: the context, then `X_{D'}, …, X_0`. -/
private theorem cblk_prefChain (D : ℕ) (ℓ : ℕ → ℕ) (D' : ℕ) (U : Finset (Fin D)) :
    cblk U (prefChain D ℓ D') = (U \ iseg D (pl ℓ D')) ::
      (List.range (D' + 1)).reverse.map (fun t => iseg D (pl ℓ t) \ iseg D (pl ℓ t - ℓ t)) := by
  induction D' generalizing U with
  | zero =>
    have h0 : iseg D 0 = ∅ := by ext x; simp [iseg]
    simp [prefChain, cblk, pl, h0]
  | succ k ih =>
    rw [prefChain_succ]
    simp only [cblk]
    rw [ih]
    simp [List.range_succ, pl_succ_sub]

/-- Every train block `X_t` with `t ≤ D'` is a tail entry of `cblk`. -/
private theorem mem_train_tail (D : ℕ) (ℓ : ℕ → ℕ) (D' t : ℕ) (ht : t ≤ D') :
    iseg D (pl ℓ t) \ iseg D (pl ℓ t - ℓ t) ∈ (cblk univ (prefChain D ℓ D')).tail := by
  rw [cblk_prefChain, List.tail_cons]
  exact List.mem_map.mpr ⟨t, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), rfl⟩

/-- `find?` over the train blocks returns the block `X_t` of a position in `t`. -/
private theorem find_train (D : ℕ) (ℓ : ℕ → ℕ) (a : Fin D) (D' : ℕ) : ∀ t : ℕ, t ≤ D' →
    pl ℓ t - ℓ t ≤ a.val → a.val < pl ℓ t →
    ((List.range (D' + 1)).reverse.map (fun t => iseg D (pl ℓ t) \ iseg D (pl ℓ t - ℓ t))).find?
      (fun X => decide (a ∈ X)) = some (iseg D (pl ℓ t) \ iseg D (pl ℓ t - ℓ t)) := by
  induction D' with
  | zero =>
    intro t ht h1 h2
    obtain rfl : t = 0 := by omega
    simp [mem_sdiff, mem_iseg', pl] at h1 h2 ⊢
    simp [h1, h2, mem_sdiff, mem_iseg']
  | succ k ih =>
    intro t ht h1 h2
    have hlist : (List.range (k + 1 + 1)).reverse.map
        (fun t => iseg D (pl ℓ t) \ iseg D (pl ℓ t - ℓ t)) =
        (iseg D (pl ℓ (k + 1)) \ iseg D (pl ℓ (k + 1) - ℓ (k + 1))) ::
          (List.range (k + 1)).reverse.map (fun t => iseg D (pl ℓ t) \ iseg D (pl ℓ t - ℓ t)) := by
      simp [List.range_succ]
    rw [hlist]
    by_cases htk : t = k + 1
    · subst htk
      apply List.find?_cons_of_pos (p := fun X => decide (a ∈ X))
      simp only [decide_eq_true_eq, mem_sdiff, mem_iseg']
      omega
    · have htk' : t ≤ k := by omega
      have hmono := pl_mono ℓ htk'
      have hn : ¬ ((fun X => decide (a ∈ X)) (iseg D (pl ℓ (k + 1)) \ iseg D (pl ℓ (k + 1) - ℓ (k + 1))) = true) := by
        simp only [decide_eq_true_eq, mem_sdiff, mem_iseg', pl_succ_sub]
        omega
      rw [List.find?_cons_of_neg (p := fun X => decide (a ∈ X)) hn]
      exact ih t htk' h1 h2

/-- Final block of the prefix chain. -/
private theorem tblkOf_fin {D : ℕ} (ℓ : ℕ → ℕ) (D' : ℕ) (a : Fin D) (ha : pl ℓ D' ≤ a.val) :
    tblkOf (prefChain D ℓ D') a = univ \ iseg D (pl ℓ D') := by
  have hp : (fun X => decide (a ∈ X)) (univ \ iseg D (pl ℓ D')) = true := by
    simp only [decide_eq_true_eq, mem_sdiff, mem_univ, true_and, mem_iseg']
    omega
  unfold tblkOf
  rw [cblk_prefChain, List.find?_cons_of_pos (p := fun X => decide (a ∈ X)) hp]
  all_goals rfl

/-- Train block `t` of the prefix chain. -/
private theorem tblkOf_train {D : ℕ} (ℓ : ℕ → ℕ) (D' t : ℕ) (a : Fin D) (ht : t ≤ D')
    (h1 : pl ℓ t - ℓ t ≤ a.val) (h2 : a.val < pl ℓ t) :
    tblkOf (prefChain D ℓ D') a = iseg D (pl ℓ t) \ iseg D (pl ℓ t - ℓ t) := by
  have hpl := pl_mono ℓ ht
  have hn : ¬ ((fun X => decide (a ∈ X)) (univ \ iseg D (pl ℓ D')) = true) := by
    simp only [decide_eq_true_eq, mem_sdiff, mem_univ, true_and, mem_iseg', not_not]
    omega
  unfold tblkOf
  rw [cblk_prefChain, List.find?_cons_of_neg (p := fun X => decide (a ∈ X)) hn, find_train D ℓ a D' t ht h1 h2]
  all_goals rfl

/-- Every position below `pl ℓ D'` lies in some train block `t ≤ D'`. -/
private theorem exists_train (ℓ : ℕ → ℕ) (D' : ℕ) {D : ℕ} (a : Fin D) (ha : a.val < pl ℓ D') :
    ∃ t, t ≤ D' ∧ pl ℓ t - ℓ t ≤ a.val ∧ a.val < pl ℓ t := by
  induction D' with
  | zero => exact ⟨0, le_rfl, by simp [pl], by simpa [pl] using ha⟩
  | succ k ih =>
    by_cases h : a.val < pl ℓ k
    · obtain ⟨t, ht, h1, h2⟩ := ih h
      exact ⟨t, by omega, h1, h2⟩
    · exact ⟨k + 1, le_rfl, by rw [pl_succ_sub]; omega, ha⟩

/-- Block of a position of the prefix chain: it lies in `cblk`, and contains the position. -/
private theorem tblk_mem {D : ℕ} (ℓ : ℕ → ℕ) (D' : ℕ) (a : Fin D) :
    tblkOf (prefChain D ℓ D') a ∈ cblk univ (prefChain D ℓ D') ∧
      a ∈ tblkOf (prefChain D ℓ D') a := by
  by_cases ha : pl ℓ D' ≤ a.val
  · rw [tblkOf_fin ℓ D' a ha]
    refine ⟨?_, ?_⟩
    · rw [cblk_prefChain]; exact List.mem_cons_self
    · simp only [mem_sdiff, mem_univ, true_and, mem_iseg']; omega
  · obtain ⟨t, ht, h1, h2⟩ := exists_train ℓ D' a (by omega)
    rw [tblkOf_train ℓ D' t a ht h1 h2]
    refine ⟨List.mem_of_mem_tail (mem_train_tail D ℓ D' t ht), ?_⟩
    simp only [mem_sdiff, mem_iseg']
    omega

/-! ### Pattern facts -/

/-- `natF` at a position is the value at that position. -/
private theorem natF_fin {D : ℕ} (f : Fin D → ℕ) (a : Fin D) : natF f a.val = f a := by
  simp [natF]

private theorem kdN_fin {D : ℕ} (P : List (Finset (Fin D) × ℕ)) (wt : Fin D → ℕ)
    (c : List (Finset (Fin D))) (a : Fin D) : kdN P wt c a.val = kindP P wt c a :=
  natF_fin _ a

private theorem rpN_fin {D : ℕ} (P : List (Finset (Fin D) × ℕ)) (c : List (Finset (Fin D))) (a : Fin D) :
    rpN P c a.val = repP P c a :=
  natF_fin _ a

/-- Two blocks of a well-formed pattern that share a point are equal. -/
private theorem blocks_eq {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt)
    {B B' : Finset (Fin D)} (hB : B ∈ P.map Prod.fst) (hB' : B' ∈ P.map Prod.fst) {x : Fin D}
    (hx : x ∈ B) (hx' : x ∈ B') : B = B' := by
  by_contra hne
  have hd : Disjoint B B' := hP.2.1.forall hB hB' hne
  exact Finset.disjoint_left.mp hd hx hx'

/-- The block of `P` containing a position is a block of `P` containing it. -/
private theorem blkOf_mem {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt)
    (a : Fin D) : blkOf P a ∈ P.map Prod.fst ∧ a ∈ blkOf P a := by
  obtain ⟨Be, hBe, ha⟩ := hP.2.2.1 a
  have hsome : ((P.map Prod.fst).find? (fun B => decide (a ∈ B))).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨Be.1, List.mem_map_of_mem hBe, by simpa using ha⟩
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp hsome
  have hBm : B ∈ P.map Prod.fst := List.mem_of_find?_eq_some hB
  have haB : a ∈ B := by simpa using List.find?_some hB
  have e : blkOf P a = B := by simp [blkOf, hB]
  rw [e]
  exact ⟨hBm, haB⟩

/-- The block of `P` containing a point of a block `B` of `P` is `B`. -/
private theorem blkOf_eq {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt)
    {B : Finset (Fin D)} (hB : B ∈ P.map Prod.fst) {a : Fin D} (ha : a ∈ B) : blkOf P a = B :=
  blocks_eq hP (blkOf_mem hP a).1 hB (blkOf_mem hP a).2 ha

/-- The representative of a position is the least position of its piece. -/
private theorem repP_mem {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt)
    (c : List (Finset (Fin D))) (a : Fin D) (ha : a ∈ tblkOf c a) :
    ∃ x ∈ blkOf P a ∩ tblkOf c a, x.val = repP P c a := by
  have hne : (blkOf P a ∩ tblkOf c a).Nonempty := ⟨a, mem_inter.mpr ⟨(blkOf_mem hP a).2, ha⟩⟩
  have hI : ((blkOf P a ∩ tblkOf c a).image (fun x : Fin D => x.val)).Nonempty := hne.image _
  have hrep : repP P c a = ((blkOf P a ∩ tblkOf c a).image (fun x : Fin D => x.val)).min' hI := by
    unfold repP
    rw [← Finset.coe_min' hI]
    rfl
  rw [hrep]
  obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp (Finset.min'_mem _ hI)
  exact ⟨x, hx, hxv⟩

/-- The bond index of a point is the least point of its block. -/
private theorem bondId_eq {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt)
    {B : Finset (Fin D)} (hB : B ∈ P.map Prod.fst) {x : Fin D} (hx : x ∈ B) (hne : B.Nonempty) :
    bondId P x = B.min' hne := by
  have e : blkOf P x = B := blkOf_eq hP hB hx
  have key : ∀ (S : Finset (Fin D)) (h : S.Nonempty), S = B → S.min' h = B.min' hne := by
    rintro S h rfl; rfl
  have h1 : (blkOf P x).Nonempty := by rw [e]; exact hne
  unfold bondId
  rw [dif_pos h1]
  exact key _ h1 e

/-- Distinct used slots of the same train block have distinct bond indices. -/
private theorem rep_inj {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt)
    {c : List (Finset (Fin D))} {a a' : Fin D} (ha : a ∈ tblkOf c a) (ha' : a' ∈ tblkOf c a')
    (hX : tblkOf c a = tblkOf c a') {r r' : Fin D} (hr : r.val = repP P c a)
    (hr' : r'.val = repP P c a') (hb : bondId P r = bondId P r') : r = r' := by
  obtain ⟨x, hx, hxv⟩ := repP_mem hP c a ha
  obtain ⟨x', hx', hxv'⟩ := repP_mem hP c a' ha'
  have hxr : x = r := Fin.ext (hxv.trans hr.symm)
  have hxr' : x' = r' := Fin.ext (hxv'.trans hr'.symm)
  rw [← hxr, ← hxr'] at hb
  have hxB : x ∈ blkOf P a := (mem_inter.mp hx).1
  have hx'B : x' ∈ blkOf P a' := (mem_inter.mp hx').1
  have hBa := blkOf_mem hP a
  have hBa' := blkOf_mem hP a'
  have hne1 : (blkOf P a).Nonempty := ⟨x, hxB⟩
  have hne2 : (blkOf P a').Nonempty := ⟨x', hx'B⟩
  rw [bondId_eq hP hBa.1 hxB hne1, bondId_eq hP hBa'.1 hx'B hne2] at hb
  have hm1 : (blkOf P a).min' hne1 ∈ blkOf P a := Finset.min'_mem _ _
  have hm2 : (blkOf P a).min' hne1 ∈ blkOf P a' := by
    have := Finset.min'_mem (blkOf P a') hne2
    rw [← hb] at this
    exact this
  have hBeq : blkOf P a = blkOf P a' := blocks_eq hP hBa.1 hBa'.1 hm1 hm2
  have hrep : repP P c a = repP P c a' := by
    unfold repP
    rw [hBeq, hX]
  exact Fin.ext (hr.trans (hrep.trans hr'.symm))
/-! ### Local data of a configuration -/

/-- A piece of `X` cut out by a block of `P` is a piece of `locPart P X`. -/
private theorem mem_locPart {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {X B : Finset (Fin D)}
    (hB : B ∈ P.map Prod.fst) (hne : (B ∩ X).Nonempty) :
    (B ∩ X, decide (B ⊆ X)) ∈ locPart P X := by
  unfold locPart
  refine Finset.mem_image.mpr ⟨B, ?_, rfl⟩
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨hB, hne⟩

/-- Equal local restrictions give the same block data at each point of `X`. -/
private theorem piece_transfer {D : ℕ} {P P0 : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ}
    (hP : PatWF P wt) (hP0 : PatWF P0 wt) {X : Finset (Fin D)} (hS : locPart P X = locPart P0 X)
    {a : Fin D} (haX : a ∈ X) :
    blkOf P0 a ∩ X = blkOf P a ∩ X ∧ (blkOf P0 a ⊆ X ↔ blkOf P a ⊆ X) := by
  obtain ⟨hBm, haB⟩ := blkOf_mem hP a
  have hne : (blkOf P a ∩ X).Nonempty := ⟨a, mem_inter.mpr ⟨haB, haX⟩⟩
  have hmem := mem_locPart hBm hne
  rw [hS] at hmem
  unfold locPart at hmem
  obtain ⟨C, hC, heq⟩ := Finset.mem_image.mp hmem
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hC
  obtain ⟨hCm, _⟩ := hC
  rw [Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  have hiff : C ⊆ X ↔ blkOf P a ⊆ X := decide_eq_decide.mp h2
  have haC : a ∈ C := by
    have : a ∈ C ∩ X := by rw [h1]; exact mem_inter.mpr ⟨haB, haX⟩
    exact (mem_inter.mp this).1
  have e0 : blkOf P0 a = C := blkOf_eq hP0 hCm haC
  rw [e0]
  exact ⟨h1, hiff⟩

/-- Kind and representative of a position depend on `P` only through `SameLocal`. -/
private theorem kind_rep_local (ℓ : ℕ → ℕ) (D' : ℕ) {D : ℕ} {P P0 : List (Finset (Fin D) × ℕ)}
    {wt : Fin D → ℕ} (hP : PatWF P wt) (hP0 : PatWF P0 wt)
    (hS : SameLocal P P0 (prefChain D ℓ D')) (a : Fin D) :
    kindP P wt (prefChain D ℓ D') a = kindP P0 wt (prefChain D ℓ D') a ∧
      repP P (prefChain D ℓ D') a = repP P0 (prefChain D ℓ D') a := by
  obtain ⟨hm, ha⟩ := tblk_mem ℓ D' a
  obtain ⟨h1, h2⟩ := piece_transfer hP hP0 (hS _ hm) ha
  constructor
  · unfold kindP
    by_cases hBX : blkOf P a ⊆ tblkOf (prefChain D ℓ D') a
    · have hCX : blkOf P0 a ⊆ tblkOf (prefChain D ℓ D') a := h2.mpr hBX
      have hBC : blkOf P a = blkOf P0 a := by
        calc blkOf P a = blkOf P a ∩ tblkOf (prefChain D ℓ D') a := (inter_eq_left.mpr hBX).symm
          _ = blkOf P0 a ∩ tblkOf (prefChain D ℓ D') a := h1.symm
          _ = blkOf P0 a := inter_eq_left.mpr hCX
      rw [if_pos hBX, if_pos hCX, hBC]
    · have hCX : ¬ blkOf P0 a ⊆ tblkOf (prefChain D ℓ D') a := fun h => hBX (h2.mp h)
      rw [if_neg hBX, if_neg hCX]
  · unfold repP
    rw [h1]

/-- Equal local types give equal kind and representative data. -/
theorem sameLocal_data {P P0 : List (Finset (Fin (pl ℓ D' + b)) × ℕ)} {wt : Fin (pl ℓ D' + b) → ℕ}
    (hP : PatWF P wt) (hP0 : PatWF P0 wt) (hS : SameLocal P P0 (prefChain _ ℓ D')) :
    kdN P wt (prefChain _ ℓ D') = kdN P0 wt (prefChain _ ℓ D') ∧
      rpN P (prefChain _ ℓ D') = rpN P0 (prefChain _ ℓ D') := by
  have hk : kindP P wt (prefChain _ ℓ D') = kindP P0 wt (prefChain _ ℓ D') := by
    funext a
    exact (kind_rep_local ℓ D' hP hP0 hS a).1
  have hr : repP P (prefChain _ ℓ D') = repP P0 (prefChain _ ℓ D') := by
    funext a
    exact (kind_rep_local ℓ D' hP hP0 hS a).2
  exact ⟨by unfold kdN; rw [hk], by unfold rpN; rw [hr]⟩

/-- A position of kind `1` has a weighted position of the same block in the same train block. -/
private theorem kind_one_witness {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ}
    (hP : PatWF P wt) (c : List (Finset (Fin D))) (a : Fin D) (ha : kindP P wt c a = 1)
    (hT : ∀ z : Fin D, z ∈ tblkOf c a → tblkOf c z = tblkOf c a) :
    ∃ a' : Fin D, a' ∈ tblkOf c a ∧ wt a' = 1 ∧ kindP P wt c a' = 1 ∧
      repP P c a' = repP P c a ∧ tblkOf c a' = tblkOf c a := by
  unfold kindP at ha
  by_cases h1 : blkOf P a ⊆ tblkOf c a
  · rw [if_pos h1] at ha
    by_cases h2 : wsum wt (blkOf P a) = 0
    · rw [if_pos h2] at ha
      exact absurd ha (by decide)
    · obtain ⟨a', ha'B, ha'w⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f := wt) (s := blkOf P a) h2
      have hw : wt a' = 1 := by
        have := hP.2.2.2.1 a'
        omega
      have e1 : blkOf P a' = blkOf P a := blkOf_eq hP (blkOf_mem hP a).1 ha'B
      have hT' : tblkOf c a' = tblkOf c a := hT a' (h1 ha'B)
      refine ⟨a', h1 ha'B, hw, ?_, ?_, hT'⟩
      · unfold kindP
        rw [e1, hT', if_pos h1, if_neg h2]
      · unfold repP
        rw [e1, hT']
  · rw [if_neg h1] at ha
    exact absurd ha (by decide)

/-- Used slots are the representatives of the bond pieces of the block. -/
private theorem mem_usedSlots {nD o ℓ' : ℕ} {kd rp : ℕ → ℕ} {r : Fin nD} :
    r ∈ usedSlots nD o ℓ' kd rp ↔ ∃ p : Fin ℓ', kd (o + p) = 2 ∧ rp (o + p) = r.val := by
  unfold usedSlots
  simp

/-- The bond indices of the used slots of one train block are distinct. -/
theorem bondId_injOn {P : List (Finset (Fin (pl ℓ D' + b)) × ℕ)} {wt : Fin (pl ℓ D' + b) → ℕ}
    (hP : PatWF P wt) {t : ℕ} (ht : t ≤ D') :
    Set.InjOn (bondId P) (usedSlots (pl ℓ D' + b) (pl ℓ t - ℓ t) (ℓ t)
      (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D'))) := by
  intro r hr r' hr' hb
  obtain ⟨p, hp, hrp⟩ := mem_usedSlots.mp (Finset.mem_coe.mp hr)
  obtain ⟨p', hp', hrp'⟩ := mem_usedSlots.mp (Finset.mem_coe.mp hr')
  have hpl := pl_mono ℓ ht
  have hell := ell_le_pl ℓ t
  have hA : pl ℓ t - ℓ t + p.val < pl ℓ D' + b := by have := p.isLt; omega
  have hA' : pl ℓ t - ℓ t + p'.val < pl ℓ D' + b := by have := p'.isLt; omega
  let a : Fin (pl ℓ D' + b) := ⟨pl ℓ t - ℓ t + p.val, hA⟩
  let a' : Fin (pl ℓ D' + b) := ⟨pl ℓ t - ℓ t + p'.val, hA'⟩
  have ka : kindP P wt (prefChain _ ℓ D') a = 2 := by rw [← kdN_fin]; exact hp
  have ka' : kindP P wt (prefChain _ ℓ D') a' = 2 := by rw [← kdN_fin]; exact hp'
  have hra : r.val = repP P (prefChain _ ℓ D') a := by rw [← rpN_fin]; exact hrp.symm
  have hra' : r'.val = repP P (prefChain _ ℓ D') a' := by rw [← rpN_fin]; exact hrp'.symm
  have hta : tblkOf (prefChain _ ℓ D') a = iseg _ (pl ℓ t) \ iseg _ (pl ℓ t - ℓ t) :=
    tblkOf_train ℓ D' t a ht (Nat.le_add_right _ _)
      (by have := p.isLt; show pl ℓ t - ℓ t + p.val < pl ℓ t; omega)
  have hta' : tblkOf (prefChain _ ℓ D') a' = iseg _ (pl ℓ t) \ iseg _ (pl ℓ t - ℓ t) :=
    tblkOf_train ℓ D' t a' ht (Nat.le_add_right _ _)
      (by have := p'.isLt; show pl ℓ t - ℓ t + p'.val < pl ℓ t; omega)
  exact rep_inj hP (tblk_mem ℓ D' a).2 (tblk_mem ℓ D' a').2 (hta.trans hta'.symm) hra hra' hb

/-- The bond indices of the used slots of the final block are distinct. -/
theorem bondId_injOn_fin {P : List (Finset (Fin (pl ℓ D' + b)) × ℕ)} {wt : Fin (pl ℓ D' + b) → ℕ}
    (hP : PatWF P wt) :
    Set.InjOn (bondId P) (usedSlots (pl ℓ D' + b) (pl ℓ D') b
      (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D'))) := by
  intro r hr r' hr' hb
  obtain ⟨p, hp, hrp⟩ := mem_usedSlots.mp (Finset.mem_coe.mp hr)
  obtain ⟨p', hp', hrp'⟩ := mem_usedSlots.mp (Finset.mem_coe.mp hr')
  have hA : pl ℓ D' + p.val < pl ℓ D' + b := by have := p.isLt; omega
  have hA' : pl ℓ D' + p'.val < pl ℓ D' + b := by have := p'.isLt; omega
  let a : Fin (pl ℓ D' + b) := ⟨pl ℓ D' + p.val, hA⟩
  let a' : Fin (pl ℓ D' + b) := ⟨pl ℓ D' + p'.val, hA'⟩
  have ka : kindP P wt (prefChain _ ℓ D') a = 2 := by rw [← kdN_fin]; exact hp
  have ka' : kindP P wt (prefChain _ ℓ D') a' = 2 := by rw [← kdN_fin]; exact hp'
  have hra : r.val = repP P (prefChain _ ℓ D') a := by rw [← rpN_fin]; exact hrp.symm
  have hra' : r'.val = repP P (prefChain _ ℓ D') a' := by rw [← rpN_fin]; exact hrp'.symm
  have hta : tblkOf (prefChain _ ℓ D') a = univ \ iseg _ (pl ℓ D') :=
    tblkOf_fin ℓ D' a (Nat.le_add_right _ _)
  have hta' : tblkOf (prefChain _ ℓ D') a' = univ \ iseg _ (pl ℓ D') :=
    tblkOf_fin ℓ D' a' (Nat.le_add_right _ _)
  exact rep_inj hP (tblk_mem ℓ D' a).2 (tblk_mem ℓ D' a').2 (hta.trans hta'.symm) hra hra' hb

/-- Every weighted position of a kind-`1` block of the train block `t` has a partner `q` in the block. -/
theorem local_hin {P : List (Finset (Fin (pl ℓ D' + b)) × ℕ)} {wt : Fin (pl ℓ D' + b) → ℕ} (hP : PatWF P wt)
    {t : ℕ} (ht : t ≤ D') (p : Fin (ℓ t)) (hp : kdN P wt (prefChain _ ℓ D') (pl ℓ t - ℓ t + p) = 1) :
    ∃ q : Fin (ℓ t), kdN P wt (prefChain _ ℓ D') (pl ℓ t - ℓ t + q) = 1 ∧
      rpN P (prefChain _ ℓ D') (pl ℓ t - ℓ t + q) = rpN P (prefChain _ ℓ D') (pl ℓ t - ℓ t + p) ∧
      natF wt (pl ℓ t - ℓ t + q) = 1 := by
  have hpl := pl_mono ℓ ht
  have hell := ell_le_pl ℓ t
  have hA : pl ℓ t - ℓ t + p.val < pl ℓ D' + b := by have := p.isLt; omega
  let a : Fin (pl ℓ D' + b) := ⟨pl ℓ t - ℓ t + p.val, hA⟩
  have ha : kindP P wt (prefChain _ ℓ D') a = 1 := by rw [← kdN_fin]; exact hp
  have hta : tblkOf (prefChain _ ℓ D') a = iseg _ (pl ℓ t) \ iseg _ (pl ℓ t - ℓ t) :=
    tblkOf_train ℓ D' t a ht (Nat.le_add_right _ _)
      (by have := p.isLt; show pl ℓ t - ℓ t + p.val < pl ℓ t; omega)
  have hT : ∀ z : Fin (pl ℓ D' + b), z ∈ tblkOf (prefChain _ ℓ D') a →
      tblkOf (prefChain _ ℓ D') z = tblkOf (prefChain _ ℓ D') a := by
    intro z hz
    rw [hta] at hz ⊢
    simp only [mem_sdiff, mem_iseg'] at hz
    exact tblkOf_train ℓ D' t z ht (by omega) (by omega)
  obtain ⟨a', ha'X, hw, hka', hrp', -⟩ := kind_one_witness hP _ a ha hT
  rw [hta] at ha'X
  simp only [mem_sdiff, mem_iseg'] at ha'X
  let q : Fin (ℓ t) := ⟨a'.val - (pl ℓ t - ℓ t), by omega⟩
  have hq : pl ℓ t - ℓ t + q.val = a'.val := by
    show pl ℓ t - ℓ t + (a'.val - (pl ℓ t - ℓ t)) = a'.val
    omega
  have hpa : rpN P (prefChain _ ℓ D') (pl ℓ t - ℓ t + p.val) = repP P (prefChain _ ℓ D') a :=
    rpN_fin _ _ a
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [hq, kdN_fin]
    exact hka'
  · rw [hq, rpN_fin, hpa]
    exact hrp'
  · rw [hq, natF_fin]
    exact hw

/-- The same for the final block: a weighted partner `q` in the final block. -/
theorem local_hinF {P : List (Finset (Fin (pl ℓ D' + b)) × ℕ)} {wt : Fin (pl ℓ D' + b) → ℕ} (hP : PatWF P wt)
    (p : Fin b) (hp : kdN P wt (prefChain _ ℓ D') (pl ℓ D' + p) = 1) :
    ∃ q : Fin b, kdN P wt (prefChain _ ℓ D') (pl ℓ D' + q) = 1 ∧
      rpN P (prefChain _ ℓ D') (pl ℓ D' + q) = rpN P (prefChain _ ℓ D') (pl ℓ D' + p) ∧
      natF wt (pl ℓ D' + q) = 1 := by
  have hA : pl ℓ D' + p.val < pl ℓ D' + b := by have := p.isLt; omega
  let a : Fin (pl ℓ D' + b) := ⟨pl ℓ D' + p.val, hA⟩
  have ha : kindP P wt (prefChain _ ℓ D') a = 1 := by rw [← kdN_fin]; exact hp
  have hta : tblkOf (prefChain _ ℓ D') a = univ \ iseg _ (pl ℓ D') :=
    tblkOf_fin ℓ D' a (Nat.le_add_right _ _)
  have hT : ∀ z : Fin (pl ℓ D' + b), z ∈ tblkOf (prefChain _ ℓ D') a →
      tblkOf (prefChain _ ℓ D') z = tblkOf (prefChain _ ℓ D') a := by
    intro z hz
    rw [hta] at hz ⊢
    simp only [mem_sdiff, mem_univ, true_and, mem_iseg'] at hz
    exact tblkOf_fin ℓ D' z (by omega)
  obtain ⟨a', ha'X, hw, hka', hrp', -⟩ := kind_one_witness hP _ a ha hT
  rw [hta] at ha'X
  simp only [mem_sdiff, mem_univ, true_and, mem_iseg'] at ha'X
  let q : Fin b := ⟨a'.val - pl ℓ D', by omega⟩
  have hq : pl ℓ D' + q.val = a'.val := by
    show pl ℓ D' + (a'.val - pl ℓ D') = a'.val
    omega
  have hpa : rpN P (prefChain _ ℓ D') (pl ℓ D' + p.val) = repP P (prefChain _ ℓ D') a :=
    rpN_fin _ _ a
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [hq, kdN_fin]
    exact hka'
  · rw [hq, rpN_fin, hpa]
    exact hrp'
  · rw [hq, natF_fin]
    exact hw

/-! ### Block sums -/

/-- The train block `t` is a tail entry of the block list. -/
theorem blk_mem_tail {t : ℕ} (ht : t ≤ D') :
    iseg (pl ℓ D' + b) (pl ℓ t) \ iseg (pl ℓ D' + b) (pl ℓ t - ℓ t) ∈
      (cblk univ (prefChain (pl ℓ D' + b) ℓ D')).tail := by
  exact mem_train_tail _ ℓ D' t ht

/-- Weight of an initial-segment difference as a sum of `natF` over an interval. -/
private theorem wsum_Ico {D : ℕ} (wt : Fin D → ℕ) {m M : ℕ} (hM : M ≤ D) :
    wsum wt (iseg D M \ iseg D m) = ∑ k ∈ Ico m M, natF wt k := by
  have hset : (iseg D M \ iseg D m).map Fin.valEmbedding = Ico m M := by
    ext k
    simp only [mem_map, mem_sdiff, mem_iseg', mem_Ico, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩
      have hkD : k < D := lt_of_lt_of_le h2 hM
      refine ⟨⟨k, hkD⟩, ?_, rfl⟩
      refine ⟨?_, ?_⟩
      · show k < M
        exact h2
      · show ¬ k < m
        omega
  calc wsum wt (iseg D M \ iseg D m) = ∑ x ∈ iseg D M \ iseg D m, natF wt x.val :=
        sum_congr rfl (fun x _ => (natF_fin wt x).symm)
    _ = ∑ k ∈ (iseg D M \ iseg D m).map Fin.valEmbedding, natF wt k :=
          (sum_map (iseg D M \ iseg D m) Fin.valEmbedding (natF wt)).symm
    _ = ∑ k ∈ Ico m M, natF wt k := by rw [hset]

/-- A train block as a sum over its interval. -/
private theorem blk_sum_Ico {D : ℕ} (ℓ : ℕ → ℕ) (wt : Fin D → ℕ) (t : ℕ) :
    ∑ p : Fin (ℓ t), natF wt (pl ℓ t - ℓ t + p) = ∑ k ∈ Ico (pl ℓ t - ℓ t) (pl ℓ t), natF wt k := by
  have hpl : pl ℓ t - ℓ t + ℓ t = pl ℓ t := Nat.sub_add_cancel (ell_le_pl ℓ t)
  calc ∑ p : Fin (ℓ t), natF wt (pl ℓ t - ℓ t + p)
      = ∑ k ∈ range (ℓ t), natF wt (pl ℓ t - ℓ t + k) :=
        Fin.sum_univ_eq_sum_range (fun k => natF wt (pl ℓ t - ℓ t + k)) (ℓ t)
    _ = ∑ k ∈ Ico (pl ℓ t - ℓ t) (pl ℓ t - ℓ t + ℓ t), natF wt k := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    _ = ∑ k ∈ Ico (pl ℓ t - ℓ t) (pl ℓ t), natF wt k := by rw [hpl]

/-- The weight of train block `t` is the sum of its positions. -/
theorem blk_wsum (wt : Fin (pl ℓ D' + b) → ℕ) {t : ℕ} (ht : t ≤ D') :
    ∑ p : Fin (ℓ t), natF wt (pl ℓ t - ℓ t + p) =
      wsum wt (iseg (pl ℓ D' + b) (pl ℓ t) \ iseg (pl ℓ D' + b) (pl ℓ t - ℓ t)) := by
  rw [wsum_Ico wt (by have := pl_mono ℓ ht; omega), blk_sum_Ico]

/-- The train blocks and the final block together exhaust the total weight. -/
theorem wsum_blocks (wt : Fin (pl ℓ D' + b) → ℕ) :
    ∑ t ∈ range (D' + 1), ∑ p : Fin (ℓ t), natF wt (pl ℓ t - ℓ t + p) + ∑ p : Fin b, natF wt (pl ℓ D' + p) =
      wsum wt univ := by
  have htel : ∀ K : ℕ, ∑ t ∈ range (K + 1), ∑ k ∈ Ico (pl ℓ t - ℓ t) (pl ℓ t), natF wt k =
      ∑ k ∈ range (pl ℓ K), natF wt k := by
    intro K
    induction K with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, pl, Nat.sub_self]
      rw [Finset.range_eq_Ico]
    | succ K ih =>
      rw [sum_range_succ, ih, pl_succ_sub]
      exact sum_range_add_sum_Ico _ (pl_mono ℓ (Nat.le_succ K))
  have hblk : ∑ t ∈ range (D' + 1), ∑ p : Fin (ℓ t), natF wt (pl ℓ t - ℓ t + p) =
      ∑ k ∈ range (pl ℓ D'), natF wt k := by
    rw [← htel D']
    exact sum_congr rfl (fun t _ => blk_sum_Ico ℓ wt t)
  have hfin : ∑ p : Fin b, natF wt (pl ℓ D' + p) = ∑ k ∈ Ico (pl ℓ D') (pl ℓ D' + b), natF wt k := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact Fin.sum_univ_eq_sum_range (fun k => natF wt (pl ℓ D' + k)) b
  have hall : wsum wt univ = ∑ k ∈ range (pl ℓ D' + b), natF wt k := by
    calc wsum wt univ = ∑ x : Fin (pl ℓ D' + b), natF wt x.val :=
          sum_congr rfl (fun x _ => (natF_fin wt x).symm)
      _ = ∑ k ∈ range (pl ℓ D' + b), natF wt k := Fin.sum_univ_eq_sum_range (natF wt) _
  rw [hblk, hfin, sum_range_add_sum_Ico _ (Nat.le_add_right _ _), hall]

/-- Block identity: a position of the block of `a` has the same train block as `a`. -/
private theorem tblk_self {D : ℕ} (ℓ : ℕ → ℕ) (D' : ℕ) (a z : Fin D)
    (h : z ∈ tblkOf (prefChain D ℓ D') a) : tblkOf (prefChain D ℓ D') z = tblkOf (prefChain D ℓ D') a := by
  by_cases ha : pl ℓ D' ≤ a.val
  · rw [tblkOf_fin ℓ D' a ha] at h ⊢
    rw [tblkOf_fin ℓ D' z]
    simp only [mem_sdiff, mem_univ, true_and, mem_iseg'] at h
    omega
  · obtain ⟨t, ht, h1, h2⟩ := exists_train ℓ D' a (by omega)
    rw [tblkOf_train ℓ D' t a ht h1 h2] at h ⊢
    simp only [mem_sdiff, mem_iseg'] at h
    exact tblkOf_train ℓ D' t z ht (by omega) (by omega)

/-! ### Counting bond indices -/

/-- Every bond index of the layout is met by at least two blocks. -/
theorem bond_cover {P : List (Finset (Fin (pl ℓ D' + b)) × ℕ)} {wt : Fin (pl ℓ D' + b) → ℕ} (hP : PatWF P wt) :
    ∀ bd ∈ bondIdx (pl ℓ D' + b) ℓ D' b (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D')) (bondId P),
      2 ≤ ((range (D' + 1)).filter (fun t => bd ∈ (usedSlots (pl ℓ D' + b) (pl ℓ t - ℓ t) (ℓ t)
            (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D'))).image (bondId P))).card +
        (if bd ∈ (usedSlots (pl ℓ D' + b) (pl ℓ D') b (kdN P wt (prefChain _ ℓ D'))
            (rpN P (prefChain _ ℓ D'))).image (bondId P) then 1 else 0) := by
  intro bd hbd
  obtain ⟨z0, r0, hk0, hr0, hb0⟩ : ∃ z0 r0 : Fin (pl ℓ D' + b),
      kindP P wt (prefChain _ ℓ D') z0 = 2 ∧ r0.val = repP P (prefChain _ ℓ D') z0 ∧
        bondId P r0 = bd := by
    simp only [bondIdx, mem_union, mem_biUnion, mem_image, mem_range] at hbd
    rcases hbd with ⟨t, ht, r0, hr0, hb0⟩ | ⟨r0, hr0, hb0⟩
    · obtain ⟨p, hp, hrp⟩ := mem_usedSlots.mp hr0
      have hA : pl ℓ t - ℓ t + p.val < pl ℓ D' + b := by
        have := pl_mono ℓ (show t ≤ D' by omega)
        have := p.isLt
        have := ell_le_pl ℓ t
        omega
      refine ⟨⟨pl ℓ t - ℓ t + p.val, hA⟩, r0, ?_, ?_, hb0⟩
      · rw [← kdN_fin]; exact hp
      · rw [← rpN_fin]; exact hrp.symm
    · obtain ⟨p, hp, hrp⟩ := mem_usedSlots.mp hr0
      have hA : pl ℓ D' + p.val < pl ℓ D' + b := by have := p.isLt; omega
      refine ⟨⟨pl ℓ D' + p.val, hA⟩, r0, ?_, ?_, hb0⟩
      · rw [← kdN_fin]; exact hp
      · rw [← rpN_fin]; exact hrp.symm
  have hB := blkOf_mem hP z0
  have hne : (blkOf P z0).Nonempty := ⟨z0, hB.2⟩
  -- the block of `z0` is not inside its train block: some point `y` of it lies outside
  have hnsub : ¬ blkOf P z0 ⊆ tblkOf (prefChain _ ℓ D') z0 := by
    intro h
    unfold kindP at hk0
    rw [if_pos h] at hk0
    split_ifs at hk0 <;> omega
  obtain ⟨y, hyB, hyX⟩ := Finset.not_subset.mp hnsub
  obtain ⟨x0, hx0, hx0v⟩ := repP_mem hP _ z0 (tblk_mem ℓ D' z0).2
  have hr0' : r0 ∈ blkOf P z0 ∩ tblkOf (prefChain _ ℓ D') z0 := by
    have hx : x0 = r0 := Fin.ext (hx0v.trans hr0.symm)
    rw [← hx]
    exact hx0
  have hr0B : r0 ∈ blkOf P z0 := (mem_inter.mp hr0').1
  have hBy : blkOf P y = blkOf P z0 := blkOf_eq hP hB.1 hyB
  have hty : tblkOf (prefChain _ ℓ D') y ≠ tblkOf (prefChain _ ℓ D') z0 := fun h => hyX (by
    have := (tblk_mem ℓ D' y).2
    rw [h] at this
    exact this)
  have hky : kindP P wt (prefChain _ ℓ D') y = 2 := by
    unfold kindP
    have hnot : ¬ blkOf P y ⊆ tblkOf (prefChain _ ℓ D') y := by
      intro hsub
      have hr0y : r0 ∈ tblkOf (prefChain _ ℓ D') y := hsub (by rw [hBy]; exact hr0B)
      have e1 := tblk_self ℓ D' y r0 hr0y
      have e2 := tblk_self ℓ D' z0 r0 (mem_inter.mp hr0').2
      exact hty (e1.symm.trans e2)
    rw [if_neg hnot]
  obtain ⟨xy, hxy, hxyv⟩ := repP_mem hP _ y (tblk_mem ℓ D' y).2
  have hxyB : xy ∈ blkOf P z0 := by
    rw [← hBy]
    exact (mem_inter.mp hxy).1
  have hbxy : bondId P xy = bd := by
    rw [bondId_eq hP hB.1 hxyB hne, ← hb0, bondId_eq hP hB.1 hr0B hne]
  -- the two witnesses give two distinct blocks through which `bd` is met
  have hitT : ∀ (z r : Fin (pl ℓ D' + b)), kindP P wt (prefChain _ ℓ D') z = 2 →
      r.val = repP P (prefChain _ ℓ D') z → z.val < pl ℓ D' →
      ∃ t, t ≤ D' ∧ tblkOf (prefChain _ ℓ D') z = iseg _ (pl ℓ t) \ iseg _ (pl ℓ t - ℓ t) ∧
        bondId P r ∈ (usedSlots (pl ℓ D' + b) (pl ℓ t - ℓ t) (ℓ t)
          (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D'))).image (bondId P) := by
    intro z r hk hr hz
    obtain ⟨t, ht, h1, h2⟩ := exists_train ℓ D' z hz
    have hel := ell_le_pl ℓ t
    refine ⟨t, ht, tblkOf_train ℓ D' t z ht h1 h2, ?_⟩
    refine Finset.mem_image.mpr ⟨r, mem_usedSlots.mpr ⟨⟨z.val - (pl ℓ t - ℓ t), by omega⟩, ?_, ?_⟩, rfl⟩
    · show kdN P wt (prefChain _ ℓ D') (pl ℓ t - ℓ t + (z.val - (pl ℓ t - ℓ t))) = 2
      rw [show pl ℓ t - ℓ t + (z.val - (pl ℓ t - ℓ t)) = z.val by omega, kdN_fin]
      exact hk
    · show rpN P (prefChain _ ℓ D') (pl ℓ t - ℓ t + (z.val - (pl ℓ t - ℓ t))) = r.val
      rw [show pl ℓ t - ℓ t + (z.val - (pl ℓ t - ℓ t)) = z.val by omega, rpN_fin]
      exact hr.symm
  have hitF : ∀ (z r : Fin (pl ℓ D' + b)), kindP P wt (prefChain _ ℓ D') z = 2 →
      r.val = repP P (prefChain _ ℓ D') z → pl ℓ D' ≤ z.val →
      tblkOf (prefChain _ ℓ D') z = univ \ iseg _ (pl ℓ D') ∧
        bondId P r ∈ (usedSlots (pl ℓ D' + b) (pl ℓ D') b
          (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D'))).image (bondId P) := by
    intro z r hk hr hz
    have hzb := z.isLt
    refine ⟨tblkOf_fin ℓ D' z hz, Finset.mem_image.mpr ⟨r, mem_usedSlots.mpr ⟨⟨z.val - pl ℓ D', by omega⟩, ?_, ?_⟩, rfl⟩⟩
    · show kdN P wt (prefChain _ ℓ D') (pl ℓ D' + (z.val - pl ℓ D')) = 2
      rw [show pl ℓ D' + (z.val - pl ℓ D') = z.val by omega, kdN_fin]
      exact hk
    · show rpN P (prefChain _ ℓ D') (pl ℓ D' + (z.val - pl ℓ D')) = r.val
      rw [show pl ℓ D' + (z.val - pl ℓ D') = z.val by omega, rpN_fin]
      exact hr.symm
  rcases lt_or_ge z0.val (pl ℓ D') with hz0 | hz0 <;>
    rcases lt_or_ge y.val (pl ℓ D') with hy | hy
  · obtain ⟨t0, ht0, e0, m0⟩ := hitT z0 r0 hk0 hr0 hz0
    obtain ⟨t1, ht1, e1, m1⟩ := hitT y xy hky hxyv hy
    have hne01 : t0 ≠ t1 := by
      rintro rfl
      exact hty (by rw [e1, e0])
    have hsub : ({t0, t1} : Finset ℕ) ⊆ (range (D' + 1)).filter (fun t =>
        bd ∈ (usedSlots (pl ℓ D' + b) (pl ℓ t - ℓ t) (ℓ t)
          (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D'))).image (bondId P)) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [← hb0]; exact m0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [← hbxy]; exact m1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne01] at hc
    split_ifs <;> omega
  · obtain ⟨t0, ht0, e0, m0⟩ := hitT z0 r0 hk0 hr0 hz0
    obtain ⟨e1, m1⟩ := hitF y xy hky hxyv hy
    have hm0 : t0 ∈ (range (D' + 1)).filter (fun t => bd ∈ (usedSlots (pl ℓ D' + b) (pl ℓ t - ℓ t) (ℓ t) (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D'))).image (bondId P)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [← hb0]; exact m0⟩
    have hpos := Finset.card_pos.mpr ⟨t0, hm0⟩
    split_ifs with hF
    · omega
    · exact absurd (by rw [← hbxy]; exact m1) hF
  · obtain ⟨e0, m0⟩ := hitF z0 r0 hk0 hr0 hz0
    obtain ⟨t1, ht1, e1, m1⟩ := hitT y xy hky hxyv hy
    have hm1 : t1 ∈ (range (D' + 1)).filter (fun t => bd ∈ (usedSlots (pl ℓ D' + b) (pl ℓ t - ℓ t) (ℓ t) (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D'))).image (bondId P)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [← hbxy]; exact m1⟩
    have hpos := Finset.card_pos.mpr ⟨t1, hm1⟩
    split_ifs with hF
    · omega
    · exact absurd (by rw [← hb0]; exact m0) hF
  · exfalso
    obtain ⟨e0, -⟩ := hitF z0 r0 hk0 hr0 hz0
    obtain ⟨e1, -⟩ := hitF y xy hky hxyv hy
    exact hty (e1.trans e0.symm)

end GwExponent.Algebra
