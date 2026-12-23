-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYFlat

/-!
# A pattern term as a letter-bond train contraction (package `SpYFactor`)

Source: SPINE2.md Lemma 2.4, proof ("Λ is linear and C acts only on summed letters that occur nowhere else, so
Λ_{π,e}(T) = Λ'(T')"; transfer-matrix entries: positions of one block share a letter, bond positions carry their
letter, every weighted position contributes μ at its letter). Exact identity, any `T`, any `μ`:
`Λ_P(T)(μ) = ∑_{bond letters} lamG ℓ D' b (blockG …) (C_{P,c} T)` on the prefix layout `c = prefChain n ℓ D'`,
`n = pl ℓ D' + b`, with the bond letters indexed by global positions (the least position of each bond block) and
summed only over the bond indices (`sumOn i0 (bondIdx …)`, `i0` elsewhere).
Numerical test: `spy_numerics/test_spy.py` (2): 150 random configurations (135 with bonds), max error `5e-16`.

Statements.
- `blockG_split`: the global test function (offset `0`, all positions) is the product of the train-block test
  functions (`prodG`) and the final-block test function: the kind-0/2 constraints and the weights are per position,
  and a kind-1 constraint never crosses train blocks (the representative of a piece lies in its own train block).
- `patLam_factor`: `patLam_flat` (SpYFlat) + `blockG_split` + unfolding `lamG`.
Proof plan.
1. `blockG_split`: induction on `D'` along `prodG`/`pl` (`pl ℓ (t+1) = pl ℓ t + ℓ (t+1)` definitionally,
   `pl ℓ (t+1) - ℓ (t+1) = pl ℓ t`); split `∏_{p : Fin n}` by `Fin.prod_univ_add`, and the `∀ p` / `∀ p q` constraints
   by `Fin.forall_fin_add`-type lemmas (`Fin.addCases`); `Fin.castAdd`/`Fin.natAdd` values (`Fin.coe_castAdd`,
   `Fin.coe_natAdd`). Cross-block kind-1 pairs: if `kdN … p = 1` and `rpN … p = rpN … q` then `p, q` lie in the same
   train block (`repP` is an element of `blkOf P p ∩ tblkOf c p`, and `blkOf P p ⊆ tblkOf c p` for kind 1), so the
   cross conditions are vacuous.
2. `patLam_factor`: rewrite with `patLam_flat`, then `blockG_split` under the sums; `lamG` is the same word sum.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ : ℕ → ℕ} {D' b : ℕ}

section Helpers

variable {j : ℕ}

/-- Train blocks of a chain lie in `U`, and each one is inside or disjoint from every member of the chain. -/
private theorem cblk_dich : ∀ (U : Finset (Fin j)) (c : List (Finset (Fin j))), c.Pairwise (fun S T => T ⊆ S) →
    (∀ S ∈ c, S ⊆ U) → ∀ X ∈ cblk U c, X ⊆ U ∧ ∀ A ∈ c, X ⊆ A ∨ Disjoint X A
  | U, [], _, _, X, hX => by
      simp only [cblk, List.mem_singleton] at hX
      subst hX
      exact ⟨Finset.Subset.refl _, by simp⟩
  | U, S :: rest, hc, hsub, X, hX => by
      rw [List.pairwise_cons] at hc
      have hrest : ∀ T ∈ rest, T ⊆ S := hc.1
      simp only [cblk, List.mem_cons] at hX
      rcases hX with rfl | hX
      · refine ⟨Finset.sdiff_subset, fun A hA => ?_⟩
        rcases List.mem_cons.1 hA with rfl | hA
        · exact Or.inr sdiff_disjoint
        · exact Or.inr (Finset.disjoint_of_subset_right (hrest A hA) sdiff_disjoint)
      · obtain ⟨hXS, hA⟩ := cblk_dich S rest hc.2 hrest X hX
        refine ⟨hXS.trans (hsub S (by simp)), fun A hA' => ?_⟩
        rcases List.mem_cons.1 hA' with rfl | hA''
        · exact Or.inl hXS
        · exact hA A hA''

/-- The train blocks of a chain cover the ambient set. -/
private theorem cblk_cover : ∀ (U : Finset (Fin j)) (c : List (Finset (Fin j))) (x : Fin j), x ∈ U → ∃ X ∈ cblk U c, x ∈ X
  | U, [], x, hx => ⟨U, by simp [cblk], hx⟩
  | U, S :: rest, x, hx => by
      by_cases hxS : x ∈ S
      · obtain ⟨X, hX, hxX⟩ := cblk_cover S rest x hxS
        exact ⟨X, by simp [cblk, hX], hxX⟩
      · exact ⟨U \ S, by simp [cblk], Finset.mem_sdiff.2 ⟨hx, hxS⟩⟩

/-- The first member of a list containing `a` contains `a`, and it is a member of the list. -/
private theorem find_getD_spec {L : List (Finset (Fin j))} {a : Fin j} (h : ∃ X ∈ L, a ∈ X) :
    a ∈ (L.find? (fun X => decide (a ∈ X))).getD ∅ ∧ (L.find? (fun X => decide (a ∈ X))).getD ∅ ∈ L := by
  obtain ⟨X, hX, haX⟩ := h
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1
    ((List.find?_isSome (p := fun X => decide (a ∈ X))).2 ⟨X, hX, by simpa using haX⟩)
  rw [hY, Option.getD_some]
  exact ⟨by simpa using List.find?_some hY, List.mem_of_find?_eq_some hY⟩

/-- Two members of a pairwise disjoint list that share a point are equal. -/
private theorem eq_of_mem_pairwise {L : List (Finset (Fin j))} (hL : L.Pairwise Disjoint) {B C : Finset (Fin j)}
    (hB : B ∈ L) (hC : C ∈ L) {x : Fin j} (hxB : x ∈ B) (hxC : x ∈ C) : B = C := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
  rcases lt_trichotomy i j with h | h | h
  · exact (Finset.disjoint_left.1 (List.pairwise_iff_getElem.1 hL i j hi hj h) hxB hxC).elim
  · subst h; rfl
  · exact (Finset.disjoint_left.1 (List.pairwise_iff_getElem.1 hL j i hj hi h) hxC hxB).elim

/-- Initial segments of a finite type. -/
private theorem mem_iseg' {j m : ℕ} (x : Fin j) : x ∈ iseg j m ↔ x.val < m := by
  simp [iseg]

private theorem iseg_mono {j m m' : ℕ} (h : m ≤ m') : iseg j m ⊆ iseg j m' := by
  intro x hx
  rw [mem_iseg'] at hx ⊢
  omega

private theorem pl_mono (ℓ : ℕ → ℕ) {t t' : ℕ} (h : t ≤ t') : pl ℓ t ≤ pl ℓ t' := by
  induction t', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (Nat.le_add_right _ _)

/-- The prefix chain is a decreasing chain of initial segments. -/
private theorem prefChain_pairwise (D : ℕ) (ℓ : ℕ → ℕ) (D' : ℕ) :
    (prefChain D ℓ D').Pairwise (fun S T => T ⊆ S) := by
  unfold prefChain
  rw [List.pairwise_map, List.pairwise_reverse]
  have hr : (List.range (D' + 1)).Pairwise (fun x y => x < y) := List.pairwise_lt_range
  apply hr.imp
  intro a c hac
  exact iseg_mono (pl_mono ℓ hac.le)

private theorem iseg_mem_prefChain {D t D' : ℕ} (ℓ : ℕ → ℕ) (ht : t ≤ D') :
    iseg D (pl ℓ t) ∈ prefChain D ℓ D' := by
  unfold prefChain
  exact List.mem_map.2 ⟨t, List.mem_reverse.2 (List.mem_range.2 (by omega)), rfl⟩

/-- A natural-number extension of a position function reads the position inside the range. -/
private theorem natF_lt {D : ℕ} (f : Fin D → ℕ) {k : ℕ} (hk : k < D) : natF f k = f ⟨k, hk⟩ := by
  unfold natF
  simp [hk]

/-- The block of `P` containing `a` is a member of `P` and contains `a`. -/
private theorem blkOf_spec {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt)
    (a : Fin D) : a ∈ blkOf P a ∧ blkOf P a ∈ P.map Prod.fst := by
  have h : ∃ B ∈ P.map Prod.fst, a ∈ B := by
    obtain ⟨Be, hBe, ha⟩ := hP.2.2.1 a
    exact ⟨Be.1, List.mem_map_of_mem hBe, ha⟩
  exact find_getD_spec h

/-- The train block of `a` contains `a` and is a member of the cover. -/
private theorem tblkOf_spec {D : ℕ} (c : List (Finset (Fin D))) (a : Fin D) :
    a ∈ tblkOf c a ∧ tblkOf c a ∈ cblk univ c := by
  have h : ∃ X ∈ cblk univ c, a ∈ X := by
    obtain ⟨X, hX, hax⟩ := cblk_cover univ c a (mem_univ a)
    exact ⟨X, hX, hax⟩
  exact find_getD_spec h

/-- The representative of the piece of `a` is a point of that piece. -/
private theorem repP_witness {D : ℕ} (P : List (Finset (Fin D) × ℕ)) (c : List (Finset (Fin D))) (a : Fin D)
    (h : a ∈ blkOf P a ∩ tblkOf c a) : ∃ r ∈ blkOf P a ∩ tblkOf c a, r.val = repP P c a := by
  have hne : ((blkOf P a ∩ tblkOf c a).image (fun x : Fin D => x.val)).Nonempty :=
    ⟨a.val, Finset.mem_image_of_mem _ h⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  obtain ⟨r, hr, hrm⟩ := Finset.mem_image.1 (Finset.mem_of_min hm)
  refine ⟨r, hr, ?_⟩
  unfold repP
  rw [hm]
  exact hrm

/-- Kind-1 positions with equal representatives lie in the same members of a chain of initial segments. -/
private theorem kind1_same_train {D : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt)
    {c : List (Finset (Fin D))} (hc : c.Pairwise (fun S T => T ⊆ S)) {p q : Fin D}
    (hk : kindP P wt c p = 1) (hr : repP P c p = repP P c q) {A : Finset (Fin D)} (hA : A ∈ c) :
    p ∈ A ↔ q ∈ A := by
  have hsub : blkOf P p ⊆ tblkOf c p := by
    by_contra h
    simp [kindP, h] at hk
  obtain ⟨hpB, hpBm⟩ := blkOf_spec hP p
  obtain ⟨hqB, hqBm⟩ := blkOf_spec hP q
  obtain ⟨hpT, hpTm⟩ := tblkOf_spec c p
  obtain ⟨hqT, _⟩ := tblkOf_spec c q
  obtain ⟨r, hrS, hrv⟩ := repP_witness P c p (Finset.mem_inter.2 ⟨hpB, hpT⟩)
  obtain ⟨r', hr'S, hr'v⟩ := repP_witness P c q (Finset.mem_inter.2 ⟨hqB, hqT⟩)
  have hrr : r = r' := Fin.ext (hrv.trans (hr.trans hr'v.symm))
  have hrp : r ∈ blkOf P p := (Finset.mem_inter.1 hrS).1
  have hrq : r ∈ blkOf P q := by
    rw [hrr]
    exact (Finset.mem_inter.1 hr'S).1
  have hblk : blkOf P p = blkOf P q :=
    eq_of_mem_pairwise hP.2.1 hpBm hqBm hrp hrq
  have hqX : q ∈ tblkOf c p := by
    apply hsub
    rw [hblk]
    exact hqB
  rcases (cblk_dich univ c hc (fun S _ => Finset.subset_univ S) (tblkOf c p) hpTm).2 A hA with hsubA | hdis
  · exact ⟨fun _ => hsubA hqX, fun _ => hsubA hpT⟩
  · exact ⟨fun h => (Finset.disjoint_left.1 hdis hpT h).elim, fun h => (Finset.disjoint_left.1 hdis hqX h).elim⟩

/-- Cross-train-block kind-1 pairs, in natural-number form on the prefix layout. -/
private theorem cross_nat {D' b : ℕ} (P : List (Finset (Fin (pl ℓ D' + b)) × ℕ)) (wt : Fin (pl ℓ D' + b) → ℕ)
    (hP : PatWF P wt) {t : ℕ} (ht : t ≤ D') {p q : ℕ} (hp : p < pl ℓ D' + b) (hq : q < pl ℓ D' + b)
    (hk : kdN P wt (prefChain _ ℓ D') p = 1)
    (hr : rpN P (prefChain _ ℓ D') p = rpN P (prefChain _ ℓ D') q) :
    p < pl ℓ t ↔ q < pl ℓ t := by
  have hk' : kindP P wt (prefChain _ ℓ D') ⟨p, hp⟩ = 1 := by
    have h := hk
    unfold kdN at h
    rwa [natF_lt _ hp] at h
  have hr' : repP P (prefChain _ ℓ D') ⟨p, hp⟩ = repP P (prefChain _ ℓ D') ⟨q, hq⟩ := by
    have h := hr
    unfold rpN at h
    rwa [natF_lt _ hp, natF_lt _ hq] at h
  have key := kind1_same_train hP (prefChain_pairwise _ ℓ D') hk' hr'
    (iseg_mem_prefChain (D := pl ℓ D' + b) ℓ ht)
  rw [mem_iseg', mem_iseg'] at key
  exact key

end Helpers

/-- Two-block split of the test function at a cut `m` (offset `0`, length `m + L`), when no kind-1 pair crosses
the cut. -/
private theorem blockG_append {nD : ℕ} (μ : ι → ℝ) (i0 : ι) (kd rp wt : ℕ → ℕ) (m L : ℕ) (a : Fin nD → ι)
    (u : Fin (m + L) → ι)
    (hsep : ∀ p q : ℕ, p < m + L → q < m + L → kd p = 1 → rp p = rp q → (p < m ↔ q < m)) :
    blockG μ i0 0 kd rp wt a u = blockG μ i0 0 kd rp wt a (fun i => u (Fin.castAdd L i)) *
      blockG μ i0 m kd rp wt a (fun i => u (Fin.natAdd m i)) := by
  unfold blockG
  simp only [Nat.zero_add]
  have restL : (∀ p : Fin (m + L), kd p = 0 → u p = i0) ∧ (∀ p : Fin (m + L), kd p = 2 → u p = aN i0 a (rp p)) ∧
      (∀ p q : Fin (m + L), kd p = 1 → rp p = rp q → u p = u q) →
      (∀ p : Fin m, kd p = 0 → u (Fin.castAdd L p) = i0) ∧
        (∀ p : Fin m, kd p = 2 → u (Fin.castAdd L p) = aN i0 a (rp p)) ∧
        (∀ p q : Fin m, kd p = 1 → rp p = rp q → u (Fin.castAdd L p) = u (Fin.castAdd L q)) :=
    fun h => ⟨fun p hp => h.1 _ hp, fun p hp => h.2.1 _ hp, fun p q hp hq => h.2.2 _ _ hp hq⟩
  have restR : (∀ p : Fin (m + L), kd p = 0 → u p = i0) ∧ (∀ p : Fin (m + L), kd p = 2 → u p = aN i0 a (rp p)) ∧
      (∀ p q : Fin (m + L), kd p = 1 → rp p = rp q → u p = u q) →
      (∀ p : Fin L, kd (m + p) = 0 → u (Fin.natAdd m p) = i0) ∧
        (∀ p : Fin L, kd (m + p) = 2 → u (Fin.natAdd m p) = aN i0 a (rp (m + p))) ∧
        (∀ p q : Fin L, kd (m + p) = 1 → rp (m + p) = rp (m + q) → u (Fin.natAdd m p) = u (Fin.natAdd m q)) :=
    fun h => ⟨fun p hp => h.1 _ hp, fun p hp => h.2.1 _ hp, fun p q hp hq => h.2.2 _ _ hp hq⟩
  have glue : ((∀ p : Fin m, kd p = 0 → u (Fin.castAdd L p) = i0) ∧
        (∀ p : Fin m, kd p = 2 → u (Fin.castAdd L p) = aN i0 a (rp p)) ∧
        (∀ p q : Fin m, kd p = 1 → rp p = rp q → u (Fin.castAdd L p) = u (Fin.castAdd L q))) →
      ((∀ p : Fin L, kd (m + p) = 0 → u (Fin.natAdd m p) = i0) ∧
        (∀ p : Fin L, kd (m + p) = 2 → u (Fin.natAdd m p) = aN i0 a (rp (m + p))) ∧
        (∀ p q : Fin L, kd (m + p) = 1 → rp (m + p) = rp (m + q) → u (Fin.natAdd m p) = u (Fin.natAdd m q))) →
      (∀ p : Fin (m + L), kd p = 0 → u p = i0) ∧ (∀ p : Fin (m + L), kd p = 2 → u p = aN i0 a (rp p)) ∧
      (∀ p q : Fin (m + L), kd p = 1 → rp p = rp q → u p = u q) := by
    rintro ⟨hL0, hL2, hL1⟩ ⟨hR0, hR2, hR1⟩
    refine ⟨fun p => ?_, fun p => ?_, fun p q => ?_⟩
    · induction p using Fin.addCases with
      | left i => exact fun hp => hL0 i hp
      | right j => exact fun hp => hR0 j hp
    · induction p using Fin.addCases with
      | left i => exact fun hp => hL2 i hp
      | right j => exact fun hp => hR2 j hp
    · induction p using Fin.addCases with
      | left i =>
        have hi := i.isLt
        induction q using Fin.addCases with
        | left j => exact fun hp hr => hL1 i j hp hr
        | right j =>
          have hj := j.isLt
          intro hp hr
          exact absurd ((hsep i (m + j) (by omega) (by omega) hp hr).1 hi) (by omega)
      | right i =>
        have hi := i.isLt
        induction q using Fin.addCases with
        | left j =>
          have hj := j.isLt
          intro hp hr
          exact absurd ((hsep (m + i) j (by omega) (by omega) hp hr).2 hj) (by omega)
        | right j => exact fun hp hr => hR1 i j hp hr
  by_cases hL : (∀ p : Fin m, kd p = 0 → u (Fin.castAdd L p) = i0) ∧
        (∀ p : Fin m, kd p = 2 → u (Fin.castAdd L p) = aN i0 a (rp p)) ∧
        (∀ p q : Fin m, kd p = 1 → rp p = rp q → u (Fin.castAdd L p) = u (Fin.castAdd L q))
  · by_cases hR : (∀ p : Fin L, kd (m + p) = 0 → u (Fin.natAdd m p) = i0) ∧
        (∀ p : Fin L, kd (m + p) = 2 → u (Fin.natAdd m p) = aN i0 a (rp (m + p))) ∧
        (∀ p q : Fin L, kd (m + p) = 1 → rp (m + p) = rp (m + q) → u (Fin.natAdd m p) = u (Fin.natAdd m q))
    · rw [if_pos (glue hL hR), if_pos hL, if_pos hR, Fin.prod_univ_add]
      simp only [Fin.val_castAdd, Fin.val_natAdd]
    · rw [if_neg (fun h => hR (restR h)), if_neg hR, mul_zero]
  · rw [if_neg (fun h => hL (restL h)), if_neg hL, zero_mul]

/-- Prefix factorization of the test function over the train blocks `0, …, t`. -/
private theorem blockG_prefix (μ : ι → ℝ) (i0 : ι) (kd rp wt : ℕ → ℕ) (D' : ℕ) {nD : ℕ} (a : Fin nD → ι)
    (hsep : ∀ t, t ≤ D' → ∀ p q : ℕ, p < pl ℓ D' → q < pl ℓ D' → kd p = 1 → rp p = rp q →
      (p < pl ℓ t ↔ q < pl ℓ t)) :
    ∀ t, t ≤ D' → ∀ u : Fin (pl ℓ t) → ι,
      blockG μ i0 0 kd rp wt a u = prodG ℓ (fun s a' u' => blockG μ i0 (pl ℓ s - ℓ s) kd rp wt a' u') a t u := by
  intro t
  induction t with
  | zero =>
    intro _ u
    show blockG μ i0 0 kd rp wt a u = blockG μ i0 (pl ℓ 0 - ℓ 0) kd rp wt a u
    rw [show pl ℓ 0 - ℓ 0 = 0 from Nat.sub_self _]
  | succ t ih =>
    intro ht u
    have hpl : pl ℓ (t + 1) ≤ pl ℓ D' := pl_mono ℓ ht
    have hs : ∀ p q : ℕ, p < pl ℓ t + ℓ (t + 1) → q < pl ℓ t + ℓ (t + 1) → kd p = 1 → rp p = rp q →
        (p < pl ℓ t ↔ q < pl ℓ t) := fun p q hp hq hk hr =>
      hsep t (by omega) p q (lt_of_lt_of_le hp hpl) (lt_of_lt_of_le hq hpl) hk hr
    refine (blockG_append μ i0 kd rp wt (pl ℓ t) (ℓ (t + 1)) a u hs).trans ?_
    rw [ih (by omega) (fun i => u (Fin.castAdd (ℓ (t + 1)) i))]
    have hoff : pl ℓ (t + 1) - ℓ (t + 1) = pl ℓ t := by
      show pl ℓ t + ℓ (t + 1) - ℓ (t + 1) = pl ℓ t
      omega
    simp only [prodG]
    rw [hoff]



/-- Composition of the block letters with a position map inside `prodG`. -/
private theorem prodG_comp {nb : ℕ} (β : Fin nb → Fin nb) (G : (t : ℕ) → (Fin nb → ι) → (Fin (ℓ t) → ι) → ℝ)
    (asg : Fin nb → ι) : ∀ (t : ℕ) (u : Fin (pl ℓ t) → ι),
    prodG ℓ (fun s x u' => G s (x ∘ β) u') asg t u = prodG ℓ G (asg ∘ β) t u := by
  intro t
  induction t with
  | zero => intro u; rfl
  | succ t ih =>
    intro u
    simp only [prodG]
    rw [ih]

/-- The block test function splits over the train blocks and the final block. -/
theorem blockG_split (i0 : ι) (P : List (Finset (Fin (pl ℓ D' + b)) × ℕ)) (wt : Fin (pl ℓ D' + b) → ℕ)
    (hP : PatWF P wt) (μ : ι → ℝ) (a : Fin (pl ℓ D' + b) → ι) (v : Fin (pl ℓ D' + b) → ι) :
    blockG μ i0 0 (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D')) (natF wt) a v =
      prodG ℓ (fun t a' u => blockG μ i0 (pl ℓ t - ℓ t) (kdN P wt (prefChain _ ℓ D'))
          (rpN P (prefChain _ ℓ D')) (natF wt) a' u) a D' (fun i => v (Fin.castAdd b i)) *
        blockG μ i0 (pl ℓ D') (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D')) (natF wt) a
          (fun i => v (Fin.natAdd (pl ℓ D') i)) := by
  have hsepP : ∀ t, t ≤ D' → ∀ p q : ℕ, p < pl ℓ D' → q < pl ℓ D' →
      kdN P wt (prefChain (pl ℓ D' + b) ℓ D') p = 1 →
      rpN P (prefChain (pl ℓ D' + b) ℓ D') p = rpN P (prefChain (pl ℓ D' + b) ℓ D') q →
      (p < pl ℓ t ↔ q < pl ℓ t) := fun t ht p q hp hq hk hr =>
    cross_nat P wt hP ht (Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _))
      (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)) hk hr
  have hsepF : ∀ p q : ℕ, p < pl ℓ D' + b → q < pl ℓ D' + b →
      kdN P wt (prefChain (pl ℓ D' + b) ℓ D') p = 1 →
      rpN P (prefChain (pl ℓ D' + b) ℓ D') p = rpN P (prefChain (pl ℓ D' + b) ℓ D') q →
      (p < pl ℓ D' ↔ q < pl ℓ D') := fun p q hp hq hk hr =>
    cross_nat P wt hP le_rfl hp hq hk hr
  rw [blockG_append μ i0 (kdN P wt (prefChain (pl ℓ D' + b) ℓ D')) (rpN P (prefChain (pl ℓ D' + b) ℓ D'))
      (natF wt) (pl ℓ D') b a v hsepF,
    blockG_prefix μ i0 (kdN P wt (prefChain (pl ℓ D' + b) ℓ D')) (rpN P (prefChain (pl ℓ D' + b) ℓ D'))
      (natF wt) D' a hsepP D' le_rfl]

theorem patLam_factor (i0 : ι) (P : List (Finset (Fin (pl ℓ D' + b)) × ℕ)) (wt : Fin (pl ℓ D' + b) → ℕ)
    (hP : PatWF P wt) (T : (Fin (pl ℓ D' + b) → ι) → ℝ) (μ : ι → ℝ) :
    patLam P T μ =
      sumOn i0 (bondIdx (pl ℓ D' + b) ℓ D' b (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D')) (bondId P))
        (fun asg => lamG ℓ D' b
          (fun t asg' => blockG μ i0 (pl ℓ t - ℓ t) (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D'))
            (natF wt) (asg' ∘ bondId P))
          (fun asg' => blockG μ i0 (pl ℓ D') (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D'))
            (natF wt) (asg' ∘ bondId P))
          asg (contrPC i0 P (prefChain _ ℓ D') T)) := by
  rw [patLam_flat i0 P wt hP T μ]
  congr 1
  funext asg
  unfold lamG
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have hc := prodG_comp (ℓ := ℓ) (bondId P)
    (fun t a' u' => blockG μ i0 (pl ℓ t - ℓ t) (kdN P wt (prefChain _ ℓ D')) (rpN P (prefChain _ ℓ D'))
      (natF wt) a' u') asg D' (fun i => v (Fin.castAdd b i))
  rw [blockG_split i0 P wt hP μ (asg ∘ bondId P) v, hc]
  ring

end GwExponent.Algebra
