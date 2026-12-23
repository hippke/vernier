-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYGen
import GwExponent.Algebra.SpXWChainSpan
import GwExponent.Algebra.SpineBridge

/-!
# Contracted generators of a prefix chain: nesting and the representation of `C T` (package `SpYShGen`)

Source: SPINE2.md Lemma 2.3 (c) (nested spaces `W_{c,t}` of dimension `≤ s`) and Lemma 2.4 (`W'_t := (C_1 ⊗ … ⊗ C_t)
W_t`, `T' := C T`, nested with the same index set). For the prefix chain `prefChain D ℓ D'` and a list `Zs` of
pairwise disjoint trace sets, each inside one train block, the contracted generators `shGen` (SpYDefs) are nested
(`shGen_nest`), and the contracted chain term lies in `span(shGen D') ⊗ (context words)` (`shGen_rep`).
Proof plan (as SpineShape's `shp_lvl_nest`, plus one contraction step).
1. `shGen_nest`: `bondGenW_inSpan` (SpXWChainSpan) with `S' = iseg D (pl ℓ (t+1))`, `S = iseg D (pl ℓ t)`,
   `prefChain D ℓ t = iseg D (pl ℓ t) :: prefRest D ℓ t` (`List.range_succ`, `List.reverse_append`), `bondGenW_rowsDep`,
   `prefix_rep` (SpineBridge) with `a = pl ℓ t`, `b = ℓ (t+1)` (`pl ℓ (t+1) ≤ pl ℓ D' ≤ D`); then `contrList_rep`
   (SpYGen) with `Zs.filter (· ⊆ iseg D (pl ℓ (t+1)))`: every such trace set lies in one train block, hence either
   below `pl ℓ t` or inside `[pl ℓ t, pl ℓ (t+1))` (`hsplit`; `iseg` arithmetic); the double filter is the filter at
   level `t` (`List.filter_filter`, `iseg` monotone in `pl`).
2. `shGen_rep`: `chainTermW_inSpan` with `S = iseg D (pl ℓ D')`, `prefix_rep` with `a = pl ℓ D'`, `a + b = D`
   (`F = chainTermW …`, rows `univ = iseg D D`), then `contrList_rep` with all of `Zs` (`hZ` gives `Z ⊆ iseg D D`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

/-- Initial segments grow with the bound. -/
private theorem sh_iseg_mono {D m m' : ℕ} (h : m ≤ m') : iseg D m ⊆ iseg D m' := by
  intro x hx
  simp only [iseg, mem_filter, mem_univ, true_and] at hx ⊢
  omega

/-- Every position lies in the full initial segment. -/
private theorem sh_iseg_full {D : ℕ} (c : Fin D) : c ∈ iseg D D := by
  simp only [iseg, mem_filter, mem_univ, true_and]
  exact c.isLt

/-- One step of the block boundaries `pl`. -/
private theorem sh_pl_succ (ℓ : ℕ → ℕ) (t : ℕ) : pl ℓ (t + 1) = pl ℓ t + ℓ (t + 1) := rfl

/-- The block boundaries are monotone. -/
private theorem sh_pl_mono (ℓ : ℕ → ℕ) {s t : ℕ} (h : s ≤ t) : pl ℓ s ≤ pl ℓ t := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [sh_pl_succ]; exact ih.trans (Nat.le_add_right _ _)

/-- The prefix chain starts with `iseg (pl ℓ t)` and continues with `prefRest`. -/
private theorem sh_prefChain_cons (ℓ : ℕ → ℕ) (t : ℕ) :
    prefChain D ℓ t = iseg D (pl ℓ t) :: prefRest D ℓ t := by
  cases t with
  | zero => simp [prefChain, prefRest]
  | succ t => simp [prefChain, prefRest, List.range_succ, List.reverse_append]

/-- Every member of the prefix chain is an initial segment `iseg (pl ℓ s)` with `s ≤ t`. -/
private theorem sh_prefChain_mem (ℓ : ℕ → ℕ) (t : ℕ) :
    ∀ B ∈ prefChain D ℓ t, ∃ s ≤ t, B = iseg D (pl ℓ s) := by
  induction t with
  | zero =>
    intro B hB
    rw [sh_prefChain_cons] at hB
    simp [prefRest] at hB
    exact ⟨0, le_rfl, hB⟩
  | succ t ih =>
    intro B hB
    rw [sh_prefChain_cons, List.mem_cons] at hB
    rcases hB with rfl | hB
    · exact ⟨t + 1, le_rfl, rfl⟩
    · have hB' : B ∈ prefChain D ℓ t := hB
      obtain ⟨s, hs, rfl⟩ := ih B hB'
      exact ⟨s, hs.trans (Nat.le_succ t), rfl⟩

/-- The prefix chain is decreasing (each member contains the later ones). -/
private theorem sh_prefChain_pw (ℓ : ℕ → ℕ) (t : ℕ) :
    (prefChain D ℓ t).Pairwise (fun A B => B ⊆ A) := by
  induction t with
  | zero => simp [prefChain]
  | succ t ih =>
    rw [sh_prefChain_cons, List.pairwise_cons]
    refine ⟨fun B hB => ?_, ih⟩
    have hB' : B ∈ prefChain D ℓ t := hB
    obtain ⟨s, hs, rfl⟩ := sh_prefChain_mem ℓ t B hB'
    exact sh_iseg_mono (sh_pl_mono ℓ (hs.trans (Nat.le_succ t)))

/-- Blocks of a decreasing chain stay inside the top set. -/
private theorem sh_cblk_sub (c : List (Finset (Fin D))) : ∀ (U : Finset (Fin D)),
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
    · exact (ih S hpw.2 hpw.1 X hX).trans (hsub S (List.mem_cons_self ..))

/-- Each block of a decreasing chain is either inside or disjoint from each member of the chain. -/
private theorem sh_cblk_split (c : List (Finset (Fin D))) : ∀ (U : Finset (Fin D)),
    c.Pairwise (fun A B => B ⊆ A) → (∀ S ∈ c, S ⊆ U) → ∀ T ∈ c, ∀ X ∈ cblk U c,
      X ⊆ T ∨ Disjoint X T := by
  induction c with
  | nil =>
    intro U _ _ T hT
    simp at hT
  | cons S rest ih =>
    intro U hpw hsub T hT X hX
    rw [List.pairwise_cons] at hpw
    simp only [cblk, List.mem_cons] at hX
    rcases hX with rfl | hX
    · rcases List.mem_cons.1 hT with rfl | hT'
      · exact Or.inr Finset.sdiff_disjoint
      · exact Or.inr (Disjoint.mono_right (hpw.1 T hT') Finset.sdiff_disjoint)
    · rcases List.mem_cons.1 hT with rfl | hT'
      · exact Or.inl (sh_cblk_sub rest T hpw.2 hpw.1 X hX)
      · exact ih S hpw.2 hpw.1 T hT' X hX

/-- A block of the prefix chain (over `univ`) is inside or disjoint from every prefix segment `iseg (pl ℓ t)`, `t ≤ D'`. -/
private theorem sh_prefChain_split (ℓ : ℕ → ℕ) (D' t : ℕ) (ht : t ≤ D') :
    ∀ X ∈ cblk univ (prefChain D ℓ D'), X ⊆ iseg D (pl ℓ t) ∨ Disjoint X (iseg D (pl ℓ t)) := by
  intro X hX
  refine sh_cblk_split (prefChain D ℓ D') univ (sh_prefChain_pw ℓ D') (fun S _ => Finset.subset_univ S)
    (iseg D (pl ℓ t)) ?_ X hX
  simp only [prefChain, List.mem_map, List.mem_reverse, List.mem_range]
  exact ⟨t, by omega, rfl⟩

/-- Nesting of the prefix chain filters: filtering by the level `t + 1` and then by the level `t`
is filtering by the level `t`. -/
private theorem sh_filter_nest (ℓ : ℕ → ℕ) (t : ℕ) (Zs : List (Finset (Fin D))) :
    (Zs.filter (fun Z => decide (Z ⊆ iseg D (pl ℓ (t + 1))))).filter (fun Z => decide (Z ⊆ iseg D (pl ℓ t)))
      = Zs.filter (fun Z => decide (Z ⊆ iseg D (pl ℓ t))) := by
  rw [List.filter_filter]
  refine List.filter_congr (fun Z _ => ?_)
  by_cases h : Z ⊆ iseg D (pl ℓ t)
  · have h' : Z ⊆ iseg D (pl ℓ (t + 1)) :=
      Finset.Subset.trans h (sh_iseg_mono (sh_pl_mono ℓ (Nat.le_succ t)))
    simp [h, h']
  · simp [h]

theorem shGen_nest (C : Circuit ι) (wt : Fin D → ℕ) (ℓ : ℕ → ℕ) (i0 : ι) {D' : ℕ} (hpl : pl ℓ D' ≤ D)
    (hcard : ∀ t ≤ D', 2 ≤ (iseg D (pl ℓ t)).card) (Zs : List (Finset (Fin D))) (hZd : Zs.Pairwise Disjoint)
    (hZ : ∀ Z ∈ Zs, ∃ X ∈ cblk univ (prefChain D ℓ D'), Z ⊆ X) :
    ∀ t < D', ∀ g : Fin C.size, ∃ R : Fin C.size → (Fin (ℓ (t + 1)) → ι) → ℝ, ∀ u v,
      shGen C wt ℓ i0 Zs (t + 1) g (Fin.append u v) = ∑ g', shGen C wt ℓ i0 Zs t g' u * R g' v := by
  intro t ht g
  have hS : 2 ≤ (iseg D (pl ℓ t)).card := hcard t ht.le
  have hab : pl ℓ t + ℓ (t + 1) ≤ D := by
    have h1 := sh_pl_mono ℓ (Nat.succ_le_of_lt ht)
    rw [sh_pl_succ] at h1
    exact h1.trans hpl
  have hrest : prefRest D ℓ (t + 1) = iseg D (pl ℓ t) :: prefRest D ℓ t := sh_prefChain_cons ℓ t
  -- the contracted-free level-`(t+1)` generator is in the span of the level-`t` generators
  obtain ⟨R, hR⟩ := prefix_rep (j := D) (a := pl ℓ t) (b := ℓ (t + 1)) (s := C.size) hab i0
    (fun h => bondGenW wt C (iseg D (pl ℓ t)) (prefRest D ℓ t) h)
    (bondGenW wt C (iseg D (pl ℓ (t + 1))) (iseg D (pl ℓ t) :: prefRest D ℓ t) g.val)
    (fun h => bondGenW_rowsDep wt C _ _ h)
    (bondGenW_inSpan wt C (iseg D (pl ℓ (t + 1))) hS (prefRest D ℓ t) g.val)
  have hFd : RowsDep (iseg D (pl ℓ t + ℓ (t + 1)))
      (bondGenW wt C (iseg D (pl ℓ (t + 1))) (iseg D (pl ℓ t) :: prefRest D ℓ t) g.val) := by
    rw [← sh_pl_succ]
    exact bondGenW_rowsDep wt C _ _ _
  have hZd1 : (Zs.filter (fun Z => decide (Z ⊆ iseg D (pl ℓ (t + 1))))).Pairwise Disjoint :=
    hZd.sublist (List.filter_sublist)
  have hZ1 : ∀ Z ∈ Zs.filter (fun Z => decide (Z ⊆ iseg D (pl ℓ (t + 1)))),
      Z ⊆ iseg D (pl ℓ t + ℓ (t + 1)) := by
    intro Z hZs
    rw [← sh_pl_succ]
    exact of_decide_eq_true (List.mem_filter.1 hZs).2
  have hsplit1 : ∀ Z ∈ Zs.filter (fun Z => decide (Z ⊆ iseg D (pl ℓ (t + 1)))),
      Z ⊆ iseg D (pl ℓ t) ∨ Disjoint Z (iseg D (pl ℓ t)) := by
    intro Z hZs
    obtain ⟨X, hX, hZX⟩ := hZ Z (List.mem_filter.1 hZs).1
    rcases sh_prefChain_split ℓ D' t ht.le X hX with h | h
    · exact Or.inl (Finset.Subset.trans hZX h)
    · exact Or.inr (Disjoint.mono_left hZX h)
  have hU : ∀ h : Fin C.size, RowsDep (iseg D (pl ℓ t)) (bondGenW wt C (iseg D (pl ℓ t)) (prefRest D ℓ t) h) :=
    fun h => bondGenW_rowsDep wt C _ _ h
  obtain ⟨R', hR'⟩ := contrList_rep (a := pl ℓ t) (b := ℓ (t + 1)) (s := C.size) hab i0
    (Zs.filter (fun Z => decide (Z ⊆ iseg D (pl ℓ (t + 1)))))
    hZd1 hZ1 hsplit1
    (fun h => bondGenW wt C (iseg D (pl ℓ t)) (prefRest D ℓ t) h) hU
    (bondGenW wt C (iseg D (pl ℓ (t + 1))) (iseg D (pl ℓ t) :: prefRest D ℓ t) g.val) hFd R hR
  refine ⟨R', fun u v => ?_⟩
  have key := hR' u v
  rw [sh_filter_nest ℓ t Zs] at key
  unfold shGen
  rw [hrest]
  exact key.trans (Finset.sum_congr rfl fun g' _ => rfl)

theorem shGen_rep (C : Circuit ι) (wt : Fin D → ℕ) (ℓ : ℕ → ℕ) (i0 : ι) {D' b : ℕ} (hD : pl ℓ D' + b = D)
    (hcard : 2 ≤ (iseg D (pl ℓ D')).card) (Zs : List (Finset (Fin D))) (hZd : Zs.Pairwise Disjoint)
    (hZ : ∀ Z ∈ Zs, ∃ X ∈ cblk univ (prefChain D ℓ D'), Z ⊆ X) :
    ∃ Q : Fin C.size → (Fin b → ι) → ℝ, ∀ (u : Fin (pl ℓ D') → ι) (v : Fin b → ι),
      contrList i0 Zs (chainTermW wt C (prefChain D ℓ D')) (extW i0 (Fin.append u v)) =
        ∑ g, shGen C wt ℓ i0 Zs D' g u * Q g v := by
  have hspanF : InSpan (fun h _ => bondGenW wt C (iseg D (pl ℓ D')) (prefRest D ℓ D') h) C.size
      (iseg D (pl ℓ D')) (chainTermW wt C (prefChain D ℓ D')) := by
    rw [sh_prefChain_cons ℓ D']
    exact chainTermW_inSpan wt C hcard (prefRest D ℓ D')
  -- the chain term is in the span of the level-`D'` generators, cofactors on the last `b` rows
  obtain ⟨R, hR⟩ := prefix_rep (le_of_eq hD) i0
    (fun h => bondGenW wt C (iseg D (pl ℓ D')) (prefRest D ℓ D') h) (chainTermW wt C (prefChain D ℓ D'))
    (fun h => bondGenW_rowsDep wt C _ _ h) hspanF
  have hFd : RowsDep (iseg D (pl ℓ D' + b)) (chainTermW wt C (prefChain D ℓ D')) := by
    rw [hD]
    unfold RowsDep
    intro w w' hw
    have hww : w = w' := funext fun c => hw c (sh_iseg_full c)
    rw [hww]
  have hZ' : ∀ Z ∈ Zs, Z ⊆ iseg D (pl ℓ D' + b) := by
    intro Z _ x _
    rw [hD]
    exact sh_iseg_full x
  have hsplit : ∀ Z ∈ Zs, Z ⊆ iseg D (pl ℓ D') ∨ Disjoint Z (iseg D (pl ℓ D')) := by
    intro Z hZs
    obtain ⟨X, hX, hZX⟩ := hZ Z hZs
    rcases sh_prefChain_split ℓ D' D' le_rfl X hX with h | h
    · exact Or.inl (Finset.Subset.trans hZX h)
    · exact Or.inr (Disjoint.mono_left hZX h)
  obtain ⟨R', hR'⟩ := contrList_rep (a := pl ℓ D') (b := b) (s := C.size) (le_of_eq hD) i0 Zs hZd hZ' hsplit
    (fun h => bondGenW wt C (iseg D (pl ℓ D')) (prefRest D ℓ D') h) (fun h => bondGenW_rowsDep wt C _ _ h)
    (chainTermW wt C (prefChain D ℓ D')) hFd R hR
  exact ⟨R', fun u v => hR' u v⟩

end GwExponent.Algebra
