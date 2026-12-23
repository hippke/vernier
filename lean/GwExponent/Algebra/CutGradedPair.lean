-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# The pairing identity of the graded form (package `CutGradedPair`)

With `I = U ∩ U'`: `∑_{T ⊆ I, |T| = t} ∑_{V ⊆ I \ T} (-1)^{|V|} y_V² y^{U \ (T ∪ V)} y^{U' \ (T ∪ V)}`
equals `y^{U Δ U'}` if `|I| = t` and `0` otherwise.
Source: CANCEL.md sect. 3, graded form ("remove the condition U ∩ U' = ∅ with ∑_{V ⊆ U ∩ U'} (-1)^{|V|}").

Proof plan.
1. For `T ⊆ I`, `V ⊆ I \ T`: `y^{U \ (T∪V)} y^{U' \ (T∪V)} = y^{U Δ U'} · ∏_{l ∈ I \ (T ∪ V)} y_l²`
   (as in `CutPairId`), and `y_V² · ∏_{I \ (T∪V)} y² = ∏_{I \ T} y²` (`Finset.prod_union`, `V ⊆ I \ T`).
2. So the inner sum is `y^{U Δ U'} ∏_{I \ T} y² · ∑_{V ⊆ I \ T} (-1)^{|V|}`, and
   `Finset.sum_powerset_neg_one_pow_card` gives `[I \ T = ∅]`, i.e. `[T = I]` (`T ⊆ I`).
3. The outer sum over `T ∈ I.powersetCard t` has the single surviving term `T = I` iff `|I| = t`
   (`Finset.sum_ite_eq`, `Finset.mem_powersetCard`, `Finset.sdiff_eq_empty_iff_subset`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [DecidableEq ι]

/-- Sign sum over subsets, in `ℝ`: `∑_{V ⊆ s} (-1)^|V| = [s = ∅]`. -/
private lemma sum_powerset_neg_one_pow_real (s : Finset ι) :
    ∑ V ∈ s.powerset, (-1 : ℝ) ^ V.card = if s = ∅ then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (Finset.sum_powerset_neg_one_pow_card (x := s))
  push_cast at h
  exact h

/-- For `W ⊆ U ∩ U'`, the products over `U \ W` and `U' \ W` combine: the indices in exactly one of
`U`, `U'` contribute once (they form `symmDiff U U'`), the indices in both contribute squares
(they form `(U ∩ U') \ W`). -/
private lemma prod_sdiff_pair (U U' W : Finset ι) (y : ι → ℝ) (hW : W ⊆ U ∩ U') :
    (∏ i ∈ U \ W, y i) * (∏ i ∈ U' \ W, y i) =
      (∏ i ∈ symmDiff U U', y i) * ∏ i ∈ (U ∩ U') \ W, y i ^ 2 := by
  have hWi : ∀ i ∈ W, i ∈ U ∧ i ∈ U' := fun i hi => Finset.mem_inter.mp (hW hi)
  have hunion : (U \ W) ∪ (U' \ W) = symmDiff U U' ∪ ((U ∩ U') \ W) := by
    ext i
    have hWi' := hWi i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_symmDiff]
    tauto
  have hinter : (U \ W) ∩ (U' \ W) = (U ∩ U') \ W := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (symmDiff U U') ((U ∩ U') \ W) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_symmDiff] at hi hi'
    tauto
  rw [← Finset.prod_union_inter, hunion, hinter, Finset.prod_union hdisj, Finset.prod_pow]
  ring

/-- Removing `V` from `I \ T` (with `V ⊆ I \ T`) turns the squared products over `I \ (T ∪ V)` and `V`
into the squared product over `I \ T`. -/
private lemma prod_sq_split (I T V : Finset ι) (y : ι → ℝ) (hV : V ⊆ I \ T) :
    (∏ l ∈ V, y l ^ 2) * ∏ i ∈ I \ (T ∪ V), y i ^ 2 = ∏ i ∈ I \ T, y i ^ 2 := by
  have hset : I \ (T ∪ V) = (I \ T) \ V := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hset, mul_comm, Finset.prod_sdiff hV]

theorem graded_pair (U U' : Finset ι) (t : ℕ) (y : ι → ℝ) :
    ∑ T ∈ (U ∩ U').powersetCard t, ∑ V ∈ ((U ∩ U') \ T).powerset,
        (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) * (∏ i ∈ U \ (T ∪ V), y i) *
          (∏ i ∈ U' \ (T ∪ V), y i) =
      if (U ∩ U').card = t then ∏ i ∈ symmDiff U U', y i else 0 := by
  -- Each inner sum is `[T = U ∩ U'] · ∏_{symmDiff} y`; the outer sum then keeps only `T = U ∩ U'`.
  have hinner : ∀ T ∈ (U ∩ U').powersetCard t,
      ∑ V ∈ ((U ∩ U') \ T).powerset,
          (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) * (∏ i ∈ U \ (T ∪ V), y i) *
            (∏ i ∈ U' \ (T ∪ V), y i) =
        if T = U ∩ U' then ∏ i ∈ symmDiff U U', y i else 0 := by
    intro T hT
    have hTI : T ⊆ U ∩ U' := (Finset.mem_powersetCard.mp hT).1
    have hterm : ∀ V ∈ ((U ∩ U') \ T).powerset,
        (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) * (∏ i ∈ U \ (T ∪ V), y i) *
            (∏ i ∈ U' \ (T ∪ V), y i) =
          (-1 : ℝ) ^ V.card * ((∏ i ∈ symmDiff U U', y i) * ∏ i ∈ (U ∩ U') \ T, y i ^ 2) := by
      intro V hV
      have hVsub : V ⊆ (U ∩ U') \ T := Finset.mem_powerset.mp hV
      have hW : T ∪ V ⊆ U ∩ U' := Finset.union_subset hTI (hVsub.trans Finset.sdiff_subset)
      have key := prod_sdiff_pair U U' (T ∪ V) y hW
      have hsplit := prod_sq_split (U ∩ U') T V y hVsub
      calc (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) * (∏ i ∈ U \ (T ∪ V), y i) *
              (∏ i ∈ U' \ (T ∪ V), y i)
          = (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) *
              ((∏ i ∈ U \ (T ∪ V), y i) * (∏ i ∈ U' \ (T ∪ V), y i)) := by ring
        _ = (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) *
              ((∏ i ∈ symmDiff U U', y i) * ∏ i ∈ (U ∩ U') \ (T ∪ V), y i ^ 2) := by rw [key]
        _ = (-1 : ℝ) ^ V.card * ((∏ i ∈ symmDiff U U', y i) *
              ((∏ l ∈ V, y l ^ 2) * ∏ i ∈ (U ∩ U') \ (T ∪ V), y i ^ 2)) := by ring
        _ = (-1 : ℝ) ^ V.card * ((∏ i ∈ symmDiff U U', y i) * ∏ i ∈ (U ∩ U') \ T, y i ^ 2) := by
              rw [hsplit]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_powerset_neg_one_pow_real]
    by_cases hTeq : T = U ∩ U'
    · subst hTeq
      simp
    · have hne : (U ∩ U') \ T ≠ ∅ := by
        intro h
        exact hTeq (Finset.Subset.antisymm hTI (Finset.sdiff_eq_empty_iff_subset.mp h))
      simp [hne, hTeq]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [Finset.mem_powersetCard]

end GwExponent.Algebra
