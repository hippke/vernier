-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrSetSub
import GwExponent.Algebra.SrRule

/-!
# The split rank is well defined, attained and non-trivial (package `SrBasic`)

Source: BLOCKSYS.md sect. 2, Definition (`sr(p) := min_δ sr_δ`) and Remarks ("r ≥ 1 because sigma_0 > 0 ...";
degenerate cases). Vacuity guards for the headline of part `Sr`.

Statements.
* `srRank_spec` (`b ≥ 1`): some admissible rule attains `srRank b jhi f` (the minimum exists).
* `srRank_le`: `srRank b jhi f ≤ srDim δ b jhi (walshT f)` for every admissible `δ`.
* `srDim_pos`: if `f` has a nonzero Walsh coefficient `f̂(S)` with `8 ≤ |S| ≤ jhi`, then `sr_δ ≥ 1` for EVERY rule
  (the closure contains `P_{|S|} ≠ 0`); `srRank_pos`: the same for the split rank (`b ≥ 1`).
* `srDim_leaf`: if all Walsh mass of `f` in `[8, jhi]` sits in one degree `j0 < kLeaf b` (a leaf degree, no split
  applies), then `sr_δ ≤ 1` for every rule; with `srDim_pos` this computes `sr = 1` exactly for such `f`
  (e.g. one character `χ_S`, `8 ≤ |S| < kLeaf b`).

Proof plan.
* `srRank_spec`: `Nat.sInf_mem` on the set `{r | ∃ δ, IsSrRule b jhi δ ∧ srDim … = r}`, nonempty by
  `exists_srRule b jhi hb` (take `r = srDim δ …`).
* `srRank_le`: `Nat.sInf_le ⟨δ, hδ, rfl⟩`.
* `srDim_pos`: `walshT f |S| ≠ 0` (evaluate at an injective enumeration of `S`: `S.equivFin.symm` composed with
  `Subtype.val`, image `= S`; `walshT` there is `walsh f S`); `srClosure_gen` puts it in `closure |S|`, so
  `finrank ≥ 1` (`Submodule.finrank_eq_zero` / `Submodule.eq_bot_iff`, `Nat.pos_of_ne_zero`); `Finset.le_sup` with
  `|S| ∈ Icc 8 jhi`.
* `srRank_pos`: `srRank_spec` and `srDim_pos`.
* `srDim_leaf`: `srClosure_le` with `U k := if k = j0 then span {walshT f j0} else ⊥` (`Submodule.span ℝ {·}`,
  `Eq.rec`-free form: `U k := Submodule.span ℝ {walshT f k}` if `k = j0`, `⊥` otherwise, by `if`). Generators: for
  `j ≠ j0`, `walshT f j = 0` (every `walsh f S` with `|S| = j` vanishes) so `∈ ⊥`. Closed: `SrClosed` only queries
  `x ∈ U k` with `k ≥ kLeaf b > j0`, where `U k = ⊥`, so `x = 0`, `srMask` of `0` is `0` (`map_zero`), slices are `0`.
  Then `finrank (span {v}) ≤ 1` (`finrank_span_singleton`-type: `finrank_span_le_card`), `finrank ⊥ = 0`;
  `Finset.sup_le`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An injective enumeration of a finite set `S` of letters, as a word of length `|S|`. -/
private noncomputable def enumWord (S : Finset ι) : Fin S.card → ι := fun i => (S.equivFin.symm i).val

omit [Fintype ι] [DecidableEq ι] in
/-- The enumeration of `S` is injective. -/
private lemma enumWord_injective (S : Finset ι) : Function.Injective (enumWord S) :=
  Subtype.val_injective.comp S.equivFin.symm.injective

omit [Fintype ι] in
/-- The image of `univ` under the enumeration of `S` is `S`. -/
private lemma enumWord_image (S : Finset ι) : (univ : Finset (Fin S.card)).image (enumWord S) = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, enumWord]
  constructor
  · rintro ⟨a, rfl⟩
    exact (S.equivFin.symm a).2
  · intro hx
    exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩

/-- For a set `S` with `walsh f S ≠ 0` the degree-`|S|` Walsh tensor is nonzero. -/
private lemma walshT_card_ne_zero (f : (ι → Bool) → ℝ) {S : Finset ι} (hfS : walsh f S ≠ 0) :
    walshT f S.card ≠ 0 := by
  intro h
  apply hfS
  have hw := congrFun h (enumWord S)
  simp only [Pi.zero_apply, walshT, if_pos (enumWord_injective S), enumWord_image] at hw
  exact hw

theorem srRank_spec {b jhi : ℕ} (hb : 1 ≤ b) (f : (ι → Bool) → ℝ) :
    ∃ δ : Finset ι → SrDatum ι, IsSrRule b jhi δ ∧ srDim δ b jhi (walshT f) = srRank b jhi f := by
  obtain ⟨δ0, hδ0⟩ := exists_srRule (ι := ι) b jhi hb
  have hne : {r | ∃ δ : Finset ι → SrDatum ι, IsSrRule b jhi δ ∧ srDim δ b jhi (walshT f) = r}.Nonempty :=
    ⟨_, δ0, hδ0, rfl⟩
  exact Nat.sInf_mem hne

theorem srRank_le {b jhi : ℕ} (f : (ι → Bool) → ℝ) {δ : Finset ι → SrDatum ι} (hδ : IsSrRule b jhi δ) :
    srRank b jhi f ≤ srDim δ b jhi (walshT f) := by
  unfold srRank
  exact Nat.sInf_le ⟨δ, hδ, rfl⟩

theorem srDim_pos (δ : Finset ι → SrDatum ι) (b jhi : ℕ) (f : (ι → Bool) → ℝ) {S : Finset ι}
    (hS8 : 8 ≤ S.card) (hSj : S.card ≤ jhi) (hfS : walsh f S ≠ 0) : 0 < srDim δ b jhi (walshT f) := by
  have hgen := srClosure_gen δ b jhi (walshT f) S.card (Finset.mem_Icc.2 ⟨hS8, hSj⟩)
  have hpos : 0 < Module.finrank ℝ (srClosure δ b jhi (walshT f) S.card) := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    apply walshT_card_ne_zero f hfS
    have hmem := hgen
    rw [h0, Submodule.mem_bot] at hmem
    exact hmem
  exact lt_of_lt_of_le hpos (Finset.le_sup (f := fun k => Module.finrank ℝ (srClosure δ b jhi (walshT f) k))
    (Finset.mem_Icc.2 ⟨hS8, hSj⟩))

theorem srRank_pos {b jhi : ℕ} (hb : 1 ≤ b) (f : (ι → Bool) → ℝ) {S : Finset ι}
    (hS8 : 8 ≤ S.card) (hSj : S.card ≤ jhi) (hfS : walsh f S ≠ 0) : 0 < srRank b jhi f := by
  obtain ⟨δ, _, hr⟩ := srRank_spec (ι := ι) hb f
  rw [← hr]
  exact srDim_pos δ b jhi f hS8 hSj hfS

theorem srDim_leaf (δ : Finset ι → SrDatum ι) (b jhi : ℕ) (f : (ι → Bool) → ℝ) {j0 : ℕ}
    (hj0 : j0 < kLeaf b) (hf : ∀ S : Finset ι, 8 ≤ S.card → S.card ≤ jhi → S.card ≠ j0 → walsh f S = 0) :
    srDim δ b jhi (walshT f) ≤ 1 := by
  -- the candidate family: one line at the leaf degree `j0`, zero elsewhere
  let U : (k : ℕ) → Submodule ℝ ((Fin k → ι) → ℝ) := fun k =>
    if k = j0 then Submodule.span ℝ {walshT f k} else ⊥
  -- the generators: `walshT f j = 0` for `j ≠ j0`
  have hgen : ∀ j ∈ Icc 8 jhi, walshT f j ∈ U j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    by_cases hjj : j = j0
    · simp only [U, if_pos hjj]
      exact Submodule.subset_span (Set.mem_singleton _)
    · have hzero : walshT f j = 0 := by
        funext w
        unfold walshT
        split_ifs with hinj
        · have hcard : (univ.image w).card = j := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          exact hf (univ.image w) (by rw [hcard]; exact hj.1) (by rw [hcard]; exact hj.2) (by rw [hcard]; exact hjj)
        · rfl
      simp only [U, if_neg hjj, hzero]
      exact Submodule.zero_mem _
  -- the family is closed: above `j0` the family is zero, so every slice is zero
  have hclosed : SrClosed δ b jhi U := by
    intro k hk1 hk2 x hx
    have hkj : k ≠ j0 := by
      unfold kLeaf at hk1 hj0
      omega
    simp only [U, if_neg hkj, Submodule.mem_bot] at hx
    subst hx
    constructor
    · intro f' _ h u
      simp only [map_zero]
      exact Submodule.zero_mem _
    · intro f' _ k1 _ h u
      constructor
      · intro v2
        simp only [map_zero]
        exact Submodule.zero_mem _
      · intro v1
        simp only [map_zero]
        exact Submodule.zero_mem _
  -- every space of the family has dimension at most one
  have hdim : ∀ k, Module.finrank ℝ (U k) ≤ 1 := by
    intro k
    by_cases hk : k = j0
    · have h1 := finrank_span_le_card (R := ℝ) ({walshT f k} : Set ((Fin k → ι) → ℝ))
      have hU : U k = Submodule.span ℝ {walshT f k} := if_pos hk
      rw [hU]
      simpa using h1
    · have hU : U k = ⊥ := if_neg hk
      rw [hU, finrank_bot]
      exact zero_le_one
  unfold srDim
  apply Finset.sup_le
  intro k _
  exact le_trans (Submodule.finrank_mono (srClosure_le hgen hclosed k)) (hdim k)

end GwExponent.Algebra
