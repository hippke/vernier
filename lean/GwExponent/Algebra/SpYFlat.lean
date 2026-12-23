-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYGen
import GwExponent.Algebra.SpYLocData

/-!
# A pattern term with bond letters, flat form (package `SpYFlat`)

Source: SPINE2.md Lemma 2.4, proof ("Λ is linear and C acts only on summed letters that occur nowhere else, so
Λ_{π,e}(T) = Λ'(T')"; positions of one block share a letter, bond positions carry their letter, each weighted
position contributes μ at its letter). Exact identity on the prefix layout `c = prefChain n ℓ D'`, `n = pl ℓ D' + b`,
before splitting into train blocks: the global test function is `blockG` at offset `0` over all `n` positions,
`Λ_P(T)(μ) = ∑_{bond letters} ∑_v (C_{P,c} T)(v) · blockG μ i0 0 kd rp wt (asg ∘ bondId P) v`.
(The block split is `blockG_split`, SpYFactor.)

Proof plan.
1. Contraction: `contrPC_eq` (SpYGen); for each trace set `Z` of `traceSets P c` (nonempty: it is a block of `P`,
   `PatWF`) apply `contr1_lam` (SpXContract) with `trace_factor`: `blkF μ v Z 0 = [v constant on Z]` is replaced by
   `[v = i0 on Z]` (the kind-0 constraint of `blockG`); the remaining factors do not look at `Z` (blocks disjoint).
   Induct over the trace list (`List.foldr`).
2. Bonds (`kindP = 2`): `blkF μ v B e = ∑_l [v ≡ l on B] μ_l^e`; the letter `l` becomes `asg (min B)`; the product over
   the bond blocks of `∑_l` is `sumOn i0 (bond indices)` of a product (`Finset.prod_univ_sum`/`Finset.prod_sum` over
   `Fintype.piFinset`, indices outside the bond set carry `i0` and are not read). The bond index set is `bondIdx`
   (the least elements of the bond blocks: every bond block has a piece in some block, whose representative is a used
   slot with `bondId = min B`). `μ_l^e = ∏_{a ∈ B} μ(v a)^{wt a}` on `{v ≡ l on B}` (`∑_{a ∈ B} wt a = e`,
   `Finset.prod_pow_eq_pow_sum`); `v ≡ l on B` ⇔ `v a = asg (bondId P (rep a))` for `a ∈ B` (kind-2 constraint).
3. Internal blocks with `e ≥ 1` (`kindP = 1`): `blkF μ v B e = [v constant on B] ∏_{a ∈ B} μ(v a)^{wt a}`, and
   `v constant on B` ⇔ the kind-1 constraint (positions with a common representative are those of `B`).
4. Collect: `patF μ v P = ∏_{blocks}` regrouped as one product over positions (`Finset.prod_biUnion` over the disjoint
   blocks) and one conjunction of constraints (`Finset.prod_ite`-style `if` manipulation, `Finset.prod_boole`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ : ℕ → ℕ} {D' b : ℕ}

/-! ### The constraint form of `blockG` (copy of `SpYLocal.Cnd` and `SpYLocal.blockG_eq`) -/

/-- The constraint part of `blockG`. -/
def flCnd (i0 : ι) (o : ℕ) {ℓ nD : ℕ} (kd rp : ℕ → ℕ) (a : Fin nD → ι) (u : Fin ℓ → ι) : Prop :=
  (∀ p : Fin ℓ, kd (o + p) = 0 → u p = i0) ∧ (∀ p : Fin ℓ, kd (o + p) = 2 → u p = aN i0 a (rp (o + p))) ∧
      (∀ p q : Fin ℓ, kd (o + p) = 1 → rp (o + p) = rp (o + q) → u p = u q)

open Classical in
/-- `blockG` as constraint indicator times the weighted product. -/
theorem fl_blockG_eq (μ : ι → ℝ) (i0 : ι) (o : ℕ) {ℓ nD : ℕ} (kd rp wt : ℕ → ℕ) (a : Fin nD → ι)
    (u : Fin ℓ → ι) :
    blockG μ i0 o kd rp wt a u = if flCnd i0 o kd rp a u then ∏ p, μ (u p) ^ wt (o + p) else 0 := by
  by_cases h : flCnd i0 o kd rp a u
  · rw [if_pos h]
    unfold blockG
    exact if_pos h
  · rw [if_neg h]
    unfold blockG
    exact if_neg h

/-! ### Chains of initial segments (copies of the SpYShGen helpers) -/

private theorem fl_iseg_mono {D m m' : ℕ} (h : m ≤ m') : iseg D m ⊆ iseg D m' := by
  intro x hx
  simp only [iseg, mem_filter, mem_univ, true_and] at hx ⊢
  omega

private theorem fl_pl_mono (ℓ : ℕ → ℕ) {s t : ℕ} (h : s ≤ t) : pl ℓ s ≤ pl ℓ t := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp only [pl]; omega)

private theorem fl_prefChain_cons (D : ℕ) (ℓ : ℕ → ℕ) (t : ℕ) :
    prefChain D ℓ t = iseg D (pl ℓ t) :: prefRest D ℓ t := by
  cases t with
  | zero => simp [prefChain, prefRest]
  | succ t => simp [prefChain, prefRest, List.range_succ, List.reverse_append]

private theorem fl_prefChain_mem (D : ℕ) (ℓ : ℕ → ℕ) (t : ℕ) :
    ∀ B ∈ prefChain D ℓ t, ∃ s ≤ t, B = iseg D (pl ℓ s) := by
  induction t with
  | zero =>
    intro B hB
    rw [fl_prefChain_cons] at hB
    simp [prefRest] at hB
    exact ⟨0, le_rfl, hB⟩
  | succ t ih =>
    intro B hB
    rw [fl_prefChain_cons, List.mem_cons] at hB
    rcases hB with rfl | hB
    · exact ⟨t + 1, le_rfl, rfl⟩
    · have hB' : B ∈ prefChain D ℓ t := hB
      obtain ⟨s, hs, rfl⟩ := ih B hB'
      exact ⟨s, hs.trans (Nat.le_succ t), rfl⟩

private theorem fl_prefChain_pw (D : ℕ) (ℓ : ℕ → ℕ) (t : ℕ) :
    (prefChain D ℓ t).Pairwise (fun A B => B ⊆ A) := by
  induction t with
  | zero => simp [prefChain]
  | succ t ih =>
    rw [fl_prefChain_cons, List.pairwise_cons]
    refine ⟨fun B hB => ?_, ih⟩
    have hB' : B ∈ prefChain D ℓ t := hB
    obtain ⟨s, hs, rfl⟩ := fl_prefChain_mem D ℓ t B hB'
    exact fl_iseg_mono (fl_pl_mono ℓ (hs.trans (Nat.le_succ t)))

/-! ### Prefix layout arithmetic and value helpers -/

private theorem fl_pl_succ_sub (ℓ : ℕ → ℕ) (t : ℕ) : pl ℓ (t + 1) - ℓ (t + 1) = pl ℓ t := by
  simp [pl]

private theorem fl_ell_le_pl (ℓ : ℕ → ℕ) (t : ℕ) : ℓ t ≤ pl ℓ t := by
  cases t with
  | zero => simp [pl]
  | succ t => simp only [pl]; omega

private theorem fl_exists_train (ℓ : ℕ → ℕ) (D' : ℕ) {D : ℕ} (a : Fin D) (ha : a.val < pl ℓ D') :
    ∃ t, t ≤ D' ∧ pl ℓ t - ℓ t ≤ a.val ∧ a.val < pl ℓ t := by
  induction D' with
  | zero => exact ⟨0, le_rfl, by simp [pl], by simpa [pl] using ha⟩
  | succ k ih =>
    by_cases h : a.val < pl ℓ k
    · obtain ⟨t, ht, h1, h2⟩ := ih h
      exact ⟨t, by omega, h1, h2⟩
    · exact ⟨k + 1, le_rfl, by rw [fl_pl_succ_sub]; omega, ha⟩

private theorem fl_natF_fin {D : ℕ} (f : Fin D → ℕ) (a : Fin D) : natF f a.val = f a := by
  simp [natF]

private theorem fl_kdN_fin {D : ℕ} (P : List (Finset (Fin D) × ℕ)) (wt : Fin D → ℕ)
    (c : List (Finset (Fin D))) (a : Fin D) : kdN P wt c a.val = kindP P wt c a :=
  fl_natF_fin _ a

private theorem fl_rpN_fin {D : ℕ} (P : List (Finset (Fin D) × ℕ)) (c : List (Finset (Fin D))) (a : Fin D) :
    rpN P c a.val = repP P c a :=
  fl_natF_fin _ a

private theorem fl_aN_val {nD : ℕ} (i0 : ι) (g : Fin nD → ι) (x : Fin nD) : aN i0 g x.val = g x := by
  simp [aN]

/-! ### Lookups of blocks and train blocks -/

section Generic

variable {D : ℕ}

private theorem fl_cblk_sub (c : List (Finset (Fin D))) : ∀ (U : Finset (Fin D)),
    c.Pairwise (fun A B => B ⊆ A) → (∀ S ∈ c, S ⊆ U) → ∀ X ∈ cblk U c, X ⊆ U := by
  induction c with
  | nil =>
    intro U _ _ X hX
    simp only [cblk, List.mem_singleton] at hX
    exact hX ▸ Finset.Subset.refl U
  | cons S rest ih =>
    intro U hpw hsub X hX
    rw [List.pairwise_cons] at hpw
    simp only [cblk, List.mem_cons] at hX
    rcases hX with rfl | hX
    · exact Finset.sdiff_subset
    · exact (ih S hpw.2 hpw.1 X hX).trans (hsub S (by simp))

private theorem fl_cblk_pw : ∀ (c : List (Finset (Fin D))) (U : Finset (Fin D)),
    c.Pairwise (fun A B => B ⊆ A) → (∀ S ∈ c, S ⊆ U) → (cblk U c).Pairwise Disjoint
  | [], U, _, _ => by simp [cblk]
  | S :: rest, U, hpw, hsub => by
    rw [List.pairwise_cons] at hpw
    have h1 := fl_cblk_pw rest S hpw.2 hpw.1
    simp only [cblk]
    rw [List.pairwise_cons]
    exact ⟨fun X hX => Disjoint.mono_right (fl_cblk_sub rest S hpw.2 hpw.1 X hX) Finset.sdiff_disjoint, h1⟩

private theorem fl_cblk_cov : ∀ (c : List (Finset (Fin D))) (U : Finset (Fin D)),
    c.Pairwise (fun A B => B ⊆ A) → (∀ S ∈ c, S ⊆ U) → ∀ a ∈ U, ∃ X ∈ cblk U c, a ∈ X
  | [], U, _, _, a, ha => ⟨U, by simp [cblk], ha⟩
  | S :: rest, U, hpw, hsub, a, ha => by
    rw [List.pairwise_cons] at hpw
    by_cases haS : a ∈ S
    · obtain ⟨X, hX, haX⟩ := fl_cblk_cov rest S hpw.2 hpw.1 a haS
      exact ⟨X, by simp only [cblk]; exact List.mem_cons_of_mem _ hX, haX⟩
    · exact ⟨U \ S, by simp [cblk], Finset.mem_sdiff.mpr ⟨ha, haS⟩⟩

private theorem fl_find_unique : ∀ (l : List (Finset (Fin D))), l.Pairwise Disjoint →
    ∀ X ∈ l, ∀ p ∈ X, (l.find? (fun B => decide (p ∈ B))).getD ∅ = X
  | [], _, X, hX, _, _ => by simp at hX
  | Y :: rest, hd, X, hX, p, hp => by
    rw [List.pairwise_cons] at hd
    by_cases hpY : p ∈ Y
    · have h1 : (Y :: rest).find? (fun B => decide (p ∈ B)) = some Y := by
        simp [List.find?_cons, hpY]
      rw [h1, Option.getD_some]
      rcases List.mem_cons.1 hX with rfl | hXr
      · rfl
      · exact (Finset.disjoint_left.mp (hd.1 X hXr) hpY hp).elim
    · have h1 : (Y :: rest).find? (fun B => decide (p ∈ B)) =
          rest.find? (fun B => decide (p ∈ B)) := by
        simp [List.find?_cons, hpY]
      rw [h1]
      rcases List.mem_cons.1 hX with rfl | hXr
      · exact (hpY hp).elim
      · exact fl_find_unique rest hd.2 X hXr p hp

private theorem fl_min'_congr {S T : Finset (Fin D)} (hS : S.Nonempty) (hT : T.Nonempty) (h : S = T) :
    S.min' hS = T.min' hT := by
  subst h; rfl

variable {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} {c : List (Finset (Fin D))}

private theorem fl_blkOf_eq (hP : PatWF P wt) {B : Finset (Fin D)} (hB : B ∈ P.map Prod.fst)
    {a : Fin D} (ha : a ∈ B) : blkOf P a = B := by
  unfold blkOf
  exact fl_find_unique (P.map Prod.fst) hP.2.1 B hB a ha

private theorem fl_tblkOf_eq (hc : c.Pairwise (fun A B => B ⊆ A)) {X : Finset (Fin D)}
    (hX : X ∈ cblk univ c) {a : Fin D} (ha : a ∈ X) : tblkOf c a = X := by
  unfold tblkOf
  exact fl_find_unique (cblk univ c) (fl_cblk_pw c univ hc (fun S _ => Finset.subset_univ S)) X hX a ha

private theorem fl_blk_mem (hP : PatWF P wt) (a : Fin D) :
    blkOf P a ∈ P.map Prod.fst ∧ a ∈ blkOf P a := by
  obtain ⟨Be, hBe, ha⟩ := hP.2.2.1 a
  have hm : Be.1 ∈ P.map Prod.fst := List.mem_map.2 ⟨Be, hBe, rfl⟩
  rw [fl_blkOf_eq hP hm ha]
  exact ⟨hm, ha⟩

private theorem fl_tblk_mem (hc : c.Pairwise (fun A B => B ⊆ A)) (a : Fin D) :
    tblkOf c a ∈ cblk univ c ∧ a ∈ tblkOf c a := by
  obtain ⟨X, hX, haX⟩ := fl_cblk_cov c univ hc (fun S _ => Finset.subset_univ S) a (Finset.mem_univ a)
  rw [fl_tblkOf_eq hc hX haX]
  exact ⟨hX, haX⟩

/-- Points `y` of a block `B` inside the train block of `x` have the same train block. -/
private theorem fl_tblk_same (hc : c.Pairwise (fun A B => B ⊆ A)) {B : Finset (Fin D)} {x y : Fin D}
    (hy : y ∈ B) (hB : B ⊆ tblkOf c x) : tblkOf c y = tblkOf c x :=
  fl_tblkOf_eq hc (fl_tblk_mem hc x).1 (hB hy)

private theorem fl_kind_eq (a : Fin D) : kindP P wt c a =
    if blkOf P a ⊆ tblkOf c a then (if wsum wt (blkOf P a) = 0 then 0 else 1) else 2 := rfl

/-- The kind of a position depends only on its block. -/
private theorem fl_kind_same (hP : PatWF P wt) (hc : c.Pairwise (fun A B => B ⊆ A)) {x y : Fin D}
    (hxy : blkOf P x = blkOf P y) : kindP P wt c x = kindP P wt c y := by
  have hx : x ∈ blkOf P x := (fl_blk_mem hP x).2
  have hy : y ∈ blkOf P x := hxy ▸ (fl_blk_mem hP y).2
  rw [fl_kind_eq, fl_kind_eq, ← hxy]
  by_cases h : blkOf P x ⊆ tblkOf c x
  · have hty : tblkOf c y = tblkOf c x := fl_tblk_same hc hy h
    have h' : blkOf P x ⊆ tblkOf c y := by rw [hty]; exact h
    rw [if_pos h, if_pos h']
  · have h' : ¬ blkOf P x ⊆ tblkOf c y := by
      intro h2
      have hxy' : tblkOf c x = tblkOf c y := fl_tblk_same hc hx h2
      exact h (by rw [hxy']; exact h2)
    rw [if_neg h, if_neg h']

/-- A representative is a point of the block and of the train block of the position. -/
private theorem fl_rep_exists (hP : PatWF P wt) (hc : c.Pairwise (fun A B => B ⊆ A)) (a : Fin D) :
    ∃ x : Fin D, x.val = repP P c a ∧ x ∈ blkOf P a ∧ x ∈ tblkOf c a := by
  have ha : a ∈ tblkOf c a := (fl_tblk_mem hc a).2
  have hne : (blkOf P a ∩ tblkOf c a).Nonempty := ⟨a, mem_inter.mpr ⟨(fl_blk_mem hP a).2, ha⟩⟩
  have hI : ((blkOf P a ∩ tblkOf c a).image (fun x : Fin D => x.val)).Nonempty := hne.image _
  have hrep : repP P c a = ((blkOf P a ∩ tblkOf c a).image (fun x : Fin D => x.val)).min' hI := by
    unfold repP
    rw [← Finset.coe_min' hI]
    rfl
  obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp (Finset.min'_mem _ hI)
  refine ⟨x, ?_, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
  rw [hrep]
  exact hxv

private theorem fl_bondId_mem (hP : PatWF P wt) (a : Fin D) : bondId P a ∈ blkOf P a := by
  have h1 : (blkOf P a).Nonempty := ⟨a, (fl_blk_mem hP a).2⟩
  unfold bondId
  rw [dif_pos h1]
  exact Finset.min'_mem _ _

private theorem fl_bondId_eq (hP : PatWF P wt) {x a : Fin D} (hx : x ∈ blkOf P a) :
    bondId P x = bondId P a := by
  have hB := (fl_blk_mem hP a).1
  have e : blkOf P x = blkOf P a := fl_blkOf_eq hP hB hx
  have h1 : (blkOf P x).Nonempty := ⟨x, by rw [e]; exact hx⟩
  have h2 : (blkOf P a).Nonempty := ⟨x, hx⟩
  unfold bondId
  rw [dif_pos h1, dif_pos h2]
  exact fl_min'_congr _ _ e

/-- Points with the same representative lie in the same block. -/
private theorem fl_blkOf_of_rep (hP : PatWF P wt) (hc : c.Pairwise (fun A B => B ⊆ A)) {p q : Fin D}
    (hpq : repP P c p = repP P c q) : blkOf P p = blkOf P q := by
  obtain ⟨x, hxv, hxB, -⟩ := fl_rep_exists hP hc p
  obtain ⟨y, hyv, hyB, -⟩ := fl_rep_exists hP hc q
  have hxy : x = y := Fin.ext (hxv.trans (hpq.trans hyv.symm))
  have e1 : blkOf P x = blkOf P p := fl_blkOf_eq hP (fl_blk_mem hP p).1 hxB
  have e2 : blkOf P y = blkOf P q := fl_blkOf_eq hP (fl_blk_mem hP q).1 hyB
  rw [← e1, ← e2, hxy]

/-- A position is a trace position iff its kind is `0`. -/
private theorem fl_trc_iff (hP : PatWF P wt) (hc : c.Pairwise (fun A B => B ⊆ A)) (a : Fin D) :
    (∃ Z ∈ traceSets P c, a ∈ Z) ↔ kindP P wt c a = 0 := by
  classical
  constructor
  · rintro ⟨Z, hZ, haZ⟩
    unfold traceSets at hZ
    obtain ⟨Be, hBe', rfl⟩ := List.mem_map.1 hZ
    rw [List.mem_filter] at hBe'
    obtain ⟨hBe, hT⟩ := hBe'
    rw [decide_eq_true_eq] at hT
    unfold IsTrace at hT
    obtain ⟨h0, X, hX, hsub⟩ := hT
    have hw := hP.2.2.2.2 Be hBe
    have hblk : blkOf P a = Be.1 := fl_blkOf_eq hP (List.mem_map.2 ⟨Be, hBe, rfl⟩) haZ
    have htb : tblkOf c a = X := fl_tblkOf_eq hc hX (hsub haZ)
    rw [fl_kind_eq, hblk, htb, if_pos hsub]
    have h0' : wsum wt Be.1 = 0 := by rw [hw, h0]
    rw [if_pos h0']
  · intro hk
    rw [fl_kind_eq] at hk
    by_cases h1 : blkOf P a ⊆ tblkOf c a
    · rw [if_pos h1] at hk
      by_cases h2 : wsum wt (blkOf P a) = 0
      · obtain ⟨Be, hBe, hBeq⟩ := List.mem_map.1 (fl_blk_mem hP a).1
        have hw : Be.2 = 0 := by
          rw [← hP.2.2.2.2 Be hBe, hBeq]
          exact h2
        refine ⟨blkOf P a, ?_, (fl_blk_mem hP a).2⟩
        unfold traceSets
        refine List.mem_map.2 ⟨Be, List.mem_filter.2 ⟨hBe, ?_⟩, hBeq⟩
        rw [decide_eq_true_eq]
        refine ⟨hw, tblkOf c a, (fl_tblk_mem hc a).1, ?_⟩
        rw [hBeq]
        exact h1
      · rw [if_neg h2] at hk
        exact absurd hk one_ne_zero
    · rw [if_neg h1] at hk
      exact absurd hk (by norm_num)

/-- Trace sets are blocks of `P`, pairwise disjoint and nonempty. -/
private theorem fl_tr_sub (hP : PatWF P wt) : traceSets P c ⊆ P.map Prod.fst := by
  intro Z hZ
  unfold traceSets at hZ
  obtain ⟨Be, hBe, rfl⟩ := List.mem_map.1 hZ
  exact List.mem_map.2 ⟨Be, (List.mem_filter.1 hBe).1, rfl⟩

private theorem fl_tr_pw (hP : PatWF P wt) : (traceSets P c).Pairwise Disjoint := by
  have hs : (traceSets P c).Sublist (P.map Prod.fst) := by
    unfold traceSets
    exact (List.filter_sublist).map _
  exact List.Pairwise.sublist hs hP.2.1

private theorem fl_tr_ne (hP : PatWF P wt) {Z : Finset (Fin D)} (hZ : Z ∈ traceSets P c) : Z.Nonempty := by
  unfold traceSets at hZ
  obtain ⟨Be, hBe, rfl⟩ := List.mem_map.1 hZ
  exact hP.1 Be (List.mem_filter.1 hBe).1

/-- Weights vanish on trace positions. -/
private theorem fl_wt_trace (hP : PatWF P wt) {a : Fin D} (ha : ∃ Z ∈ traceSets P c, a ∈ Z) : wt a = 0 := by
  classical
  obtain ⟨Z, hZ, haZ⟩ := ha
  unfold traceSets at hZ
  obtain ⟨Be, hBe, rfl⟩ := List.mem_map.1 hZ
  have hI := List.mem_filter.1 hBe
  have h0 : Be.2 = 0 := by
    have := hI.2
    rw [decide_eq_true_eq] at this
    exact this.1
  have hw := hP.2.2.2.2 Be hI.1
  have hs : ∑ x ∈ Be.1, wt x = 0 := by
    unfold wsum at hw
    omega
  exact (Finset.sum_eq_zero_iff.1 hs) a haZ

end Generic

/-! ### Representatives and bond indices -/

section Word

variable {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} {c : List (Finset (Fin D))}

/-- The bond letter read at the representative of a position is the letter of its bond index. -/
private theorem fl_aN_rep (hP : PatWF P wt) (hc : c.Pairwise (fun A B => B ⊆ A)) (i0 : ι)
    (asg : Fin D → ι) (a : Fin D) :
    aN i0 (asg ∘ bondId P) (rpN P c a.val) = asg (bondId P a) := by
  obtain ⟨x, hxv, hxB, -⟩ := fl_rep_exists hP hc a
  rw [fl_rpN_fin, ← hxv, fl_aN_val]
  exact congrArg asg (fl_bondId_eq hP hxB)

end Word

section Layout

variable {P : List (Finset (Fin (pl ℓ D' + b)) × ℕ)} {wt : Fin (pl ℓ D' + b) → ℕ}

/-- Used slots are representatives of bond pieces of the prefix layout. -/
private theorem fl_used_pos (o ℓ' : ℕ) (r : Fin (pl ℓ D' + b))
    (hr : r ∈ usedSlots (pl ℓ D' + b) o ℓ' (kdN P wt (prefChain (pl ℓ D' + b) ℓ D'))
      (rpN P (prefChain (pl ℓ D' + b) ℓ D'))) :
    ∃ p : Fin (pl ℓ D' + b), kindP P wt (prefChain (pl ℓ D' + b) ℓ D') p = 2 ∧
      repP P (prefChain (pl ℓ D' + b) ℓ D') p = r.val := by
  simp only [usedSlots, mem_filter, mem_univ, true_and] at hr
  obtain ⟨q, hk, hrq⟩ := hr
  have hlt : o + q.val < pl ℓ D' + b := by
    by_contra h
    simp [kdN, natF, h] at hk
  refine ⟨⟨o + q.val, hlt⟩, ?_, ?_⟩
  · have e : kdN P wt (prefChain (pl ℓ D' + b) ℓ D') (o + q.val) =
        kindP P wt (prefChain (pl ℓ D' + b) ℓ D') ⟨o + q.val, hlt⟩ := by
      simp [kdN, natF, hlt]
    rw [← e]
    exact hk
  · have e : rpN P (prefChain (pl ℓ D' + b) ℓ D') (o + q.val) =
        repP P (prefChain (pl ℓ D' + b) ℓ D') ⟨o + q.val, hlt⟩ := by
      simp [rpN, natF, hlt]
    rw [← e]
    exact hrq

/-- Every kind-2 position has its bond index among the bond indices of the layout. -/
private theorem fl_D1 (hP : PatWF P wt) (a : Fin (pl ℓ D' + b))
    (ha : kindP P wt (prefChain (pl ℓ D' + b) ℓ D') a = 2) :
    bondId P a ∈ bondIdx (pl ℓ D' + b) ℓ D' b (kdN P wt (prefChain (pl ℓ D' + b) ℓ D'))
      (rpN P (prefChain (pl ℓ D' + b) ℓ D')) (bondId P) := by
  have hc := fl_prefChain_pw (pl ℓ D' + b) ℓ D'
  obtain ⟨x, hxv, hxB, -⟩ := fl_rep_exists hP hc a
  have hbx : bondId P x = bondId P a := fl_bondId_eq hP hxB
  have hal := a.isLt
  by_cases hctx : pl ℓ D' ≤ a.val
  · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, ?_, hbx⟩)
    simp only [usedSlots, mem_filter, mem_univ, true_and]
    have e : pl ℓ D' + (a.val - pl ℓ D') = a.val := by omega
    refine ⟨⟨a.val - pl ℓ D', by omega⟩, ?_, ?_⟩
    · simp only [Fin.val_mk, e, fl_kdN_fin, ha]
    · simp only [Fin.val_mk, e, fl_rpN_fin, hxv]
  · obtain ⟨t, ht, h1, h2⟩ := fl_exists_train ℓ D' a (by omega)
    have hl := fl_ell_le_pl ℓ t
    refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨t, Finset.mem_range.2 (by omega),
      Finset.mem_image.2 ⟨x, ?_, hbx⟩⟩)
    simp only [usedSlots, mem_filter, mem_univ, true_and]
    have e : pl ℓ t - ℓ t + (a.val - (pl ℓ t - ℓ t)) = a.val := by omega
    refine ⟨⟨a.val - (pl ℓ t - ℓ t), by omega⟩, ?_, ?_⟩
    · simp only [Fin.val_mk, e, fl_kdN_fin, ha]
    · simp only [Fin.val_mk, e, fl_rpN_fin, hxv]

/-- Every bond index of the layout is the bond index of a kind-2 position. -/
private theorem fl_D2 (hP : PatWF P wt) (q0 : Fin (pl ℓ D' + b))
    (hq0 : q0 ∈ bondIdx (pl ℓ D' + b) ℓ D' b (kdN P wt (prefChain (pl ℓ D' + b) ℓ D'))
      (rpN P (prefChain (pl ℓ D' + b) ℓ D')) (bondId P)) :
    ∃ p : Fin (pl ℓ D' + b), kindP P wt (prefChain (pl ℓ D' + b) ℓ D') p = 2 ∧ bondId P p = q0 := by
  have hc := fl_prefChain_pw (pl ℓ D' + b) ℓ D'
  unfold bondIdx at hq0
  rw [Finset.mem_union] at hq0
  rcases hq0 with h | h
  · obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨p, hp2, hpr⟩ := fl_used_pos _ _ r hr
    obtain ⟨x, hxv, hxB, -⟩ := fl_rep_exists hP hc p
    have hxr : x = r := Fin.ext (hxv.trans hpr)
    exact ⟨p, hp2, by rw [← fl_bondId_eq hP hxB, hxr]⟩
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨p, hp2, hpr⟩ := fl_used_pos _ _ r hr
    obtain ⟨x, hxv, hxB, -⟩ := fl_rep_exists hP hc p
    have hxr : x = r := Fin.ext (hxv.trans hpr)
    exact ⟨p, hp2, by rw [← fl_bondId_eq hP hxB, hxr]⟩

end Layout

/-! ### Contraction of the trace sets -/

section Contr

variable {D : ℕ}

open Classical in
/-- Replace the positions of the trace sets `Zs` by the dummy letter `i0`. -/
def flV0 (i0 : ι) (Zs : List (Finset (Fin D))) (w : Fin D → ι) : Fin D → ι :=
  fun a => if ∃ Z ∈ Zs, a ∈ Z then i0 else w a

/-- Successive contraction of pairwise disjoint nonempty trace sets against a Z-free test function. -/
theorem fl_contr_sum (i0 : ι) : ∀ (Zs : List (Finset (Fin D))), Zs.Pairwise Disjoint →
    (∀ Z ∈ Zs, Z.Nonempty) → ∀ (T X : (Fin D → ι) → ℝ),
    ∑ v, contrList i0 Zs T v * X v =
      ∑ w, T w * (if (∀ Z ∈ Zs, ∃ l, ∀ a ∈ Z, w a = l) then X (flV0 i0 Zs w) else 0)
  | [], _, _, T, X => by
    have hv : ∀ w : Fin D → ι, flV0 i0 [] w = w := fun w => funext fun a => by simp [flV0]
    simp [contrList, hv]
  | Z :: Zs, hd, hne, T, X => by
    have hd' := List.pairwise_cons.1 hd
    have hZne : Z.Nonempty := hne Z (by simp)
    have hZne' : ∀ Z' ∈ Zs, Z'.Nonempty := fun Z' h => hne Z' (by simp [h])
    have hcons : contrList i0 (Z :: Zs) T = contr1 i0 Z (contrList i0 Zs T) := rfl
    rw [hcons]
    have step1 : ∑ v, contr1 i0 Z (contrList i0 Zs T) v * X v =
        ∑ v, contr1 i0 Z (contrList i0 Zs T) v * X (fun a => if a ∈ Z then i0 else v a) := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      unfold contr1
      split_ifs with h
      · have hv : (fun a => if a ∈ Z then i0 else v a) = v := funext fun a => by
          by_cases ha : a ∈ Z
          · simp only [ha, if_true]
            exact (h a ha).symm
          · simp [ha]
        rw [hv]
      · simp
    have hg : ∀ w w' : Fin D → ι, (∀ a ∉ Z, w a = w' a) →
        X (fun a => if a ∈ Z then i0 else w a) = X (fun a => if a ∈ Z then i0 else w' a) := by
      intro w w' h
      congr 1
      funext a
      by_cases ha : a ∈ Z
      · simp [ha]
      · simp [ha, h a ha]
    have step2 := contr1_lam i0 hZne (contrList i0 Zs T)
      (fun w => X (fun a => if a ∈ Z then i0 else w a)) hg
    rw [step1, ← step2]
    have ih := fl_contr_sum i0 Zs hd'.2 hZne' T
      (fun w => if (∃ l, ∀ a ∈ Z, w a = l) then X (fun a => if a ∈ Z then i0 else w a) else 0)
    have hrw : ∑ w, contrList i0 Zs T w *
        ((if ∃ l, ∀ a ∈ Z, w a = l then (1 : ℝ) else 0) *
          X (fun a => if a ∈ Z then i0 else w a)) =
        ∑ w, contrList i0 Zs T w *
          (if (∃ l, ∀ a ∈ Z, w a = l) then X (fun a => if a ∈ Z then i0 else w a) else 0) :=
      Finset.sum_congr rfl (fun w _ => by
        by_cases h : ∃ l, ∀ a ∈ Z, w a = l <;> simp [h])
    rw [hrw, ih]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    congr 1
    have hagree : ∀ a ∈ Z, flV0 i0 Zs u a = u a := by
      intro a ha
      unfold flV0
      rw [if_neg]
      rintro ⟨Z', hZ', haZ'⟩
      exact Finset.disjoint_left.mp (hd'.1 Z' hZ') ha haZ'
    have hsplit : (fun a => if a ∈ Z then i0 else flV0 i0 Zs u a) = flV0 i0 (Z :: Zs) u := by
      funext a
      unfold flV0
      by_cases ha : a ∈ Z
      · simp [ha]
      · simp [ha]
    have hcond : (∃ l, ∀ a ∈ Z, flV0 i0 Zs u a = l) ↔ (∃ l, ∀ a ∈ Z, u a = l) :=
      ⟨fun ⟨l, hl⟩ => ⟨l, fun a ha => (hagree a ha).symm.trans (hl a ha)⟩,
        fun ⟨l, hl⟩ => ⟨l, fun a ha => (hagree a ha).trans (hl a ha)⟩⟩
    have hall : (∀ Z' ∈ Z :: Zs, ∃ l, ∀ a ∈ Z', u a = l) ↔
        ((∃ l, ∀ a ∈ Z, u a = l) ∧ ∀ Z' ∈ Zs, ∃ l, ∀ a ∈ Z', u a = l) := List.forall_mem_cons
    simp only [hcond, hsplit, hall]
    by_cases hA : ∀ Z' ∈ Zs, ∃ l, ∀ a ∈ Z', u a = l <;>
      by_cases hB : ∃ l, ∀ a ∈ Z, u a = l <;> simp [hA, hB]

end Contr

/-! ### Products over the blocks of a pattern -/

section Prod

/-- Product over a finite set regrouped by the blocks of a pairwise disjoint covering list. -/
theorem fl_prod_partition {M : Type*} [CommMonoid M] {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → M) : ∀ (L : List (Finset α × ℕ)) (s : Finset α), (L.map Prod.fst).Pairwise Disjoint →
      (∀ p ∈ s, ∃ Be ∈ L, p ∈ Be.1) → (∀ Be ∈ L, Be.1 ⊆ s) →
      ∏ p ∈ s, g p = (L.map (fun Be => ∏ p ∈ Be.1, g p)).prod
  | [], s, _, hcov, _ => by
    have hs : s = ∅ := Finset.subset_empty.1 (fun p hp => by
      obtain ⟨Be, hBe, _⟩ := hcov p hp
      simp at hBe)
    simp [hs]
  | Be :: L', s, hd, hcov, hsub => by
    have hsB : Be.1 ⊆ s := hsub Be (by simp)
    rw [List.map_cons] at hd
    rw [List.pairwise_cons] at hd
    rw [List.map_cons, List.prod_cons, ← Finset.prod_sdiff hsB, mul_comm]
    congr 1
    have hcov' : ∀ p ∈ s \ Be.1, ∃ Be' ∈ L', p ∈ Be'.1 := by
      intro p hp
      obtain ⟨Be', hBe', hpB⟩ := hcov p (Finset.mem_sdiff.1 hp).1
      rcases List.mem_cons.1 hBe' with rfl | h
      · exact absurd hpB (Finset.mem_sdiff.1 hp).2
      · exact ⟨Be', h, hpB⟩
    have hsub' : ∀ Be' ∈ L', Be'.1 ⊆ s \ Be.1 := by
      intro Be' hBe'
      refine Finset.subset_sdiff.2 ⟨hsub Be' (List.mem_cons_of_mem _ hBe'), ?_⟩
      exact (hd.1 Be'.1 (List.mem_map.2 ⟨Be', hBe', rfl⟩)).symm
    exact fl_prod_partition g L' (s \ Be.1) hd.2 hcov' hsub'

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ} {P : List (Finset (Fin D) × ℕ)}
  {wt : Fin D → ℕ}

/-- The weighted product over positions equals the product of the block factors when `w` is constant on blocks. -/
theorem fl_prod_blocks (μ : ι → ℝ) (hP : PatWF P wt) (w : Fin D → ι)
    (hC : ∀ B ∈ P.map Prod.fst, ∀ a ∈ B, ∀ b ∈ B, w a = w b) :
    ∏ p, μ (w p) ^ wt p = (P.map (fun Be => blkF μ w Be.1 Be.2)).prod := by
  rw [fl_prod_partition (fun p => μ (w p) ^ wt p) P univ hP.2.1 (fun p _ => hP.2.2.1 p)
    (fun _ _ => Finset.subset_univ _)]
  congr 1
  apply List.map_congr_left
  intro Be hBe
  obtain ⟨x, hx⟩ := hP.1 Be hBe
  have hconst : ∀ p ∈ Be.1, w p = w x := fun p hp =>
    hC Be.1 (List.mem_map.2 ⟨Be, hBe, rfl⟩) p hp x hx
  have hprod : ∏ p ∈ Be.1, μ (w p) ^ wt p = ∏ p ∈ Be.1, μ (w x) ^ wt p :=
    Finset.prod_congr rfl (fun p hp => by rw [hconst p hp])
  have hsum : ∑ p ∈ Be.1, wt p = Be.2 := by
    have := hP.2.2.2.2 Be hBe
    unfold wsum at this
    exact this
  rw [hprod, Finset.prod_pow_eq_pow_sum, hsum]
  unfold blkF
  rw [Finset.sum_eq_single (w x)]
  · rw [if_pos (fun a ha => hconst a ha)]
  · intro l _ hl
    rw [if_neg]
    intro h
    exact hl (h x hx).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

end Prod

/-- `contrPC` is the contraction of the trace sets. -/
theorem fl_contrPC_eq {D : ℕ} (i0 : ι) (P : List (Finset (Fin D) × ℕ)) (c : List (Finset (Fin D)))
    (T : (Fin D → ι) → ℝ) : contrPC i0 P c T = contrList i0 (traceSets P c) T := by
  classical
  unfold contrPC contrList traceSets
  rw [List.foldr_map]

/-! ### The per-word identity and the main theorem -/

section Final

variable {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} {c : List (Finset (Fin D))}

/-- At a word `w`, the contracted bond sum with the trace constraints equals the block product `patF`. -/
theorem fl_word (μ : ι → ℝ) (i0 : ι) (hP : PatWF P wt) (hc : c.Pairwise (fun A B => B ⊆ A))
    (M : Finset (Fin D))
    (hM1 : ∀ p, kindP P wt c p = 2 → bondId P p ∈ M)
    (hM2 : ∀ q ∈ M, ∃ p, kindP P wt c p = 2 ∧ bondId P p = q) (w : Fin D → ι) :
    (if ∀ Z ∈ traceSets P c, ∃ l, ∀ a ∈ Z, w a = l then
      sumOn i0 M (fun asg => blockG μ i0 0 (kdN P wt c) (rpN P c) (natF wt) (asg ∘ bondId P)
        (flV0 i0 (traceSets P c) w)) else 0) = patF μ w P := by
  have hu_trc : ∀ p, (∃ Z ∈ traceSets P c, p ∈ Z) → flV0 i0 (traceSets P c) w p = i0 := by
    intro p h
    unfold flV0
    rw [if_pos h]
  have hu_not : ∀ p, ¬ (∃ Z ∈ traceSets P c, p ∈ Z) → flV0 i0 (traceSets P c) w p = w p := by
    intro p h
    unfold flV0
    rw [if_neg h]
  have hprod : ∏ p : Fin D, μ (flV0 i0 (traceSets P c) w p) ^ natF wt (0 + p.val) =
      ∏ p, μ (w p) ^ wt p := by
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [zero_add, fl_natF_fin]
    by_cases h : ∃ Z ∈ traceSets P c, p ∈ Z
    · rw [fl_wt_trace hP h]
      simp
    · rw [hu_not p h]
  by_cases hC : ∀ B ∈ P.map Prod.fst, ∀ a ∈ B, ∀ b ∈ B, w a = w b
  · have hind : ∀ Z ∈ traceSets P c, ∃ l, ∀ a ∈ Z, w a = l := by
      intro Z hZ
      obtain ⟨x, hx⟩ := fl_tr_ne hP hZ
      exact ⟨w x, fun a ha => hC Z (fl_tr_sub hP hZ) a ha x hx⟩
    rw [if_pos hind]
    have hterm : ∀ asg : Fin D → ι,
        blockG μ i0 0 (kdN P wt c) (rpN P c) (natF wt) (asg ∘ bondId P) (flV0 i0 (traceSets P c) w) =
          if (∀ q ∈ M, asg q = w q) then ∏ p, μ (w p) ^ wt p else 0 := by
      intro asg
      rw [fl_blockG_eq]
      by_cases hQ : ∀ q ∈ M, asg q = w q
      · have hcnd : flCnd i0 0 (kdN P wt c) (rpN P c) (asg ∘ bondId P)
            (flV0 i0 (traceSets P c) w) := by
          unfold flCnd
          refine ⟨fun p hp => ?_, fun p hp => ?_, fun p q hp hpq => ?_⟩
          · rw [zero_add, fl_kdN_fin] at hp
            exact hu_trc p ((fl_trc_iff hP hc p).2 hp)
          · rw [zero_add, fl_kdN_fin] at hp
            have hnt : ¬ (∃ Z ∈ traceSets P c, p ∈ Z) := fun h => by
              have h0 := (fl_trc_iff hP hc p).1 h
              rw [h0] at hp
              exact absurd hp (by norm_num)
            have hbl : w (bondId P p) = w p :=
              hC (blkOf P p) (fl_blk_mem hP p).1 _ (fl_bondId_mem hP p) p (fl_blk_mem hP p).2
            rw [zero_add, fl_aN_rep hP hc i0 asg p, hu_not p hnt, hQ _ (hM1 p hp), hbl]
          · simp only [zero_add, fl_kdN_fin] at hp ⊢
            simp only [zero_add, fl_rpN_fin] at hpq
            have hblk : blkOf P p = blkOf P q := fl_blkOf_of_rep hP hc hpq
            have hkq : kindP P wt c q = 1 := by
              rw [← fl_kind_same hP hc hblk]
              exact hp
            have hnp : ¬ (∃ Z ∈ traceSets P c, p ∈ Z) := fun h => by
              have h0 := (fl_trc_iff hP hc p).1 h
              rw [h0] at hp
              exact absurd hp (by norm_num)
            have hnq : ¬ (∃ Z ∈ traceSets P c, q ∈ Z) := fun h => by
              have h0 := (fl_trc_iff hP hc q).1 h
              rw [h0] at hkq
              exact absurd hkq (by norm_num)
            rw [hu_not p hnp, hu_not q hnq]
            exact hC (blkOf P p) (fl_blk_mem hP p).1 p (fl_blk_mem hP p).2 q
              (by rw [hblk]; exact (fl_blk_mem hP q).2)
        rw [if_pos hcnd, if_pos hQ]
        exact hprod
      · have hcnd : ¬ flCnd i0 0 (kdN P wt c) (rpN P c) (asg ∘ bondId P)
            (flV0 i0 (traceSets P c) w) := by
          intro hcnd
          apply hQ
          obtain ⟨-, C2, -⟩ := hcnd
          intro q hq
          obtain ⟨p, hp, hpq⟩ := hM2 q hq
          have h2 := C2 p (by rw [zero_add, fl_kdN_fin]; exact hp)
          have hnt : ¬ (∃ Z ∈ traceSets P c, p ∈ Z) := fun h => by
            have h0 := (fl_trc_iff hP hc p).1 h
            rw [h0] at hp
            exact absurd hp (by norm_num)
          rw [zero_add, fl_aN_rep hP hc i0 asg p, hu_not p hnt] at h2
          have hbl : w q = w p := by
            rw [← hpq]
            exact hC (blkOf P p) (fl_blk_mem hP p).1 _ (fl_bondId_mem hP p) p (fl_blk_mem hP p).2
          rw [hbl, ← hpq, h2]
        rw [if_neg hcnd, if_neg hQ]
    unfold sumOn
    simp only [hterm]
    have hmem0 : (fun q : Fin D => if q ∈ M then w q else i0) ∈
        Fintype.piFinset (fun b : Fin D => if b ∈ M then (univ : Finset ι) else {i0}) := by
      rw [Fintype.mem_piFinset]
      intro q
      by_cases hq : q ∈ M <;> simp [hq]
    rw [Finset.sum_eq_single (fun q : Fin D => if q ∈ M then w q else i0)]
    · rw [if_pos (fun q hq => by simp [hq])]
      rw [fl_prod_blocks μ hP w hC]
      rfl
    · intro asg hS hne
      rw [if_neg]
      intro hQ
      apply hne
      funext q
      have hq' := Fintype.mem_piFinset.1 hS q
      by_cases hq : q ∈ M
      · simp [hq, hQ q hq]
      · simp [hq] at hq'
        simp [hq, hq']
    · intro h
      exact absurd hmem0 h
  · push_neg at hC
    obtain ⟨B, hB, a, ha, b, hb, hab⟩ := hC
    have hpat : patF μ w P = 0 := by
      obtain ⟨Be, hBe, rfl⟩ := List.mem_map.1 hB
      have hz : blkF μ w Be.1 Be.2 = 0 := by
        unfold blkF
        apply Finset.sum_eq_zero
        intro l _
        rw [if_neg]
        intro h
        exact hab ((h a ha).trans (h b hb).symm)
      unfold patF
      exact List.prod_eq_zero (List.mem_map.2 ⟨Be, hBe, hz⟩)
    rw [hpat]
    by_cases hind : ∀ Z ∈ traceSets P c, ∃ l, ∀ a ∈ Z, w a = l
    · rw [if_pos hind]
      have hk_ne : kindP P wt c a ≠ 0 := by
        intro h0
        obtain ⟨Z, hZ, haZ⟩ := (fl_trc_iff hP hc a).2 h0
        have hZm := fl_tr_sub hP hZ
        have hZB : Z = B := (fl_blkOf_eq hP hZm haZ).symm.trans (fl_blkOf_eq hP hB ha)
        obtain ⟨l, hl⟩ := hind Z hZ
        exact hab ((hl a haZ).trans (hl b (by rw [hZB]; exact hb)).symm)
      have hkb : kindP P wt c b = kindP P wt c a :=
        fl_kind_same hP hc ((fl_blkOf_eq hP hB hb).trans (fl_blkOf_eq hP hB ha).symm)
      have hk3 : ∀ x, kindP P wt c x = 0 ∨ kindP P wt c x = 1 ∨ kindP P wt c x = 2 := by
        intro x
        rw [fl_kind_eq]
        split_ifs <;> simp
      have hnta : ¬ (∃ Z ∈ traceSets P c, a ∈ Z) := fun h => hk_ne ((fl_trc_iff hP hc a).1 h)
      have hntb : ¬ (∃ Z ∈ traceSets P c, b ∈ Z) := fun h =>
        hk_ne (by rw [← hkb]; exact (fl_trc_iff hP hc b).1 h)
      unfold sumOn
      apply Finset.sum_eq_zero
      intro asg _
      rw [fl_blockG_eq]
      by_cases hcnd : flCnd i0 0 (kdN P wt c) (rpN P c) (asg ∘ bondId P)
          (flV0 i0 (traceSets P c) w)
      · exfalso
        obtain ⟨-, C2, C3⟩ := hcnd
        rcases hk3 a with h0 | h1 | h2
        · exact hk_ne h0
        · have hsubA : blkOf P a ⊆ tblkOf c a := by
            by_contra hn
            rw [fl_kind_eq, if_neg hn] at h1
            exact absurd h1 (by norm_num)
          rw [fl_blkOf_eq hP hB ha] at hsubA
          have hrep : repP P c a = repP P c b := by
            unfold repP
            rw [fl_blkOf_eq hP hB ha, fl_blkOf_eq hP hB hb, fl_tblk_same hc hb hsubA]
          have h3 := C3 a b (by rw [zero_add, fl_kdN_fin]; exact h1)
            (by simp only [zero_add, fl_rpN_fin]; exact hrep)
          rw [hu_not a hnta, hu_not b hntb] at h3
          exact hab h3
        · have h3a := C2 a (by rw [zero_add, fl_kdN_fin]; exact h2)
          have h3b := C2 b (by rw [zero_add, fl_kdN_fin, hkb]; exact h2)
          rw [zero_add, fl_aN_rep hP hc i0 asg a, hu_not a hnta] at h3a
          rw [zero_add, fl_aN_rep hP hc i0 asg b, hu_not b hntb] at h3b
          have hba : bondId P b = bondId P a :=
            fl_bondId_eq hP (by rw [fl_blkOf_eq hP hB ha]; exact hb)
          apply hab
          rw [h3a, h3b, hba]
      · rw [if_neg hcnd]
    · rw [if_neg hind]

end Final

/-- The flat form of the pattern term: the contraction of the internal traces and the bond sum on the prefix layout. -/
theorem patLam_flat (i0 : ι) (P : List (Finset (Fin (pl ℓ D' + b)) × ℕ)) (wt : Fin (pl ℓ D' + b) → ℕ)
    (hP : PatWF P wt) (T : (Fin (pl ℓ D' + b) → ι) → ℝ) (μ : ι → ℝ) :
    patLam P T μ =
      sumOn i0 (bondIdx (pl ℓ D' + b) ℓ D' b (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D')) (bondId P))
        (fun asg => ∑ v, contrPC i0 P (prefChain _ ℓ D') T v *
          blockG μ i0 0 (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D')) (natF wt) (asg ∘ bondId P) v) := by
  have hc := fl_prefChain_pw (pl ℓ D' + b) ℓ D'
  have hsw : sumOn i0 (bondIdx (pl ℓ D' + b) ℓ D' b (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D')) (bondId P))
        (fun asg => ∑ v, contrPC i0 P (prefChain _ ℓ D') T v *
          blockG μ i0 0 (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D')) (natF wt) (asg ∘ bondId P) v) =
      ∑ v, contrPC i0 P (prefChain _ ℓ D') T v *
        sumOn i0 (bondIdx (pl ℓ D' + b) ℓ D' b (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D')) (bondId P))
          (fun asg => blockG μ i0 0 (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D')) (natF wt)
            (asg ∘ bondId P) v) := by
    unfold sumOn
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsw]
  unfold patLam
  simp only [fl_contrPC_eq]
  have hcs := fl_contr_sum i0 (traceSets P (prefChain _ ℓ D')) (fl_tr_pw hP) (fun Z hZ => fl_tr_ne hP hZ) T
    (fun v => sumOn i0 (bondIdx (pl ℓ D' + b) ℓ D' b (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D')) (bondId P))
          (fun asg => blockG μ i0 0 (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D')) (natF wt)
            (asg ∘ bondId P) v))
  beta_reduce at hcs
  rw [hcs]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [fl_word μ i0 hP (fl_prefChain_pw (pl ℓ D' + b) ℓ D') _ (fun p hp => fl_D1 hP p hp)
    (fun q hq => fl_D2 hP q hq) w]

end GwExponent.Algebra
