-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutWalshMul
import GwExponent.Algebra.CutGradedPair

/-!
# Graded form of Lemma A (package `CutGraded`)

If `a`, `b` are homogeneous of degrees `d_a`, `d_b` and `j + 2t = d_a + d_b`, the degree-`j` part of `ab` is
`[ab]_j(y) = ∑_{|T| = t} ∑_{V ∩ T = ∅} (-1)^{|V|} y_V² (∂_{T ∪ V} a)(y) (∂_{T ∪ V} b)(y)`.
Source: CANCEL.md sect. 3, "Degree-graded form [proved]".

Proof plan.
1. Left side: `degPart_mul_walsh`. By homogeneity only `|S| = d_a`, `|S'| = d_b` contribute, and then
   `|S Δ S'| = d_a + d_b - 2 |S ∩ S'|` (`Finset.card_symmDiff` or `card_union_add_card_inter`), so
   `|S Δ S'| = j ↔ |S ∩ S'| = t`.
2. Right side: unfold `dPart`, expand the product, and exchange the order of summation to
   `∑_{S,S'} â(S) b̂(S') ∑_{T ⊆ S ∩ S', |T| = t} ∑_{V ⊆ (S ∩ S') \ T} …` (a pair `(T, V)` with
   `T ∩ V = ∅` contributes to `(S, S')` iff `T ∪ V ⊆ S ∩ S'`; `Finset.sum_comm`, `Finset.sum_filter`,
   `Finset.disjoint_iff_ne`, `Finset.subset_sdiff`). Note `V ∈ (univ \ T).powerset ↔ Disjoint V T`.
3. Inner double sum by `graded_pair S S' t y`; compare with step 1.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `|S Δ S'| + 2 |S ∩ S'| = |S| + |S'|`. -/
private lemma cg_card_symmDiff (S S' : Finset ι) :
    (symmDiff S S').card + 2 * (S ∩ S').card = S.card + S'.card := by
  have hU : symmDiff S S' ∪ (S ∩ S') = S ∪ S' := by
    ext i
    simp only [mem_union, mem_inter, mem_symmDiff]
    tauto
  have hI : symmDiff S S' ∩ (S ∩ S') = ∅ := by
    ext i
    simp only [mem_inter, mem_symmDiff, Finset.notMem_empty, iff_false]
    tauto
  have h1 := Finset.card_union_add_card_inter (symmDiff S S') (S ∩ S')
  have h2 := Finset.card_union_add_card_inter S S'
  rw [hU, hI, Finset.card_empty] at h1
  omega

/-- A product of two guarded factors vanishes when the guards cannot both hold. -/
private lemma cg_ite_zero {p q : Prop} [Decidable p] [Decidable q] (c a b : ℝ) (h : ¬ (p ∧ q)) :
    c * ((if p then a else 0) * (if q then b else 0)) = 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

/-- Moves the two outer sums `over U, U'` in front of a double sum over `(T, V)`, where the
range of `V` depends on `T`. -/
private lemma cg_swap4 {M A B C D : Type*} [AddCommMonoid M] (s : Finset A) (E : A → Finset B)
    (p : Finset C) (q : Finset D) (F : A → B → C → D → M) :
    ∑ T ∈ s, ∑ V ∈ E T, ∑ U ∈ p, ∑ U' ∈ q, F T V U U' =
      ∑ U ∈ p, ∑ U' ∈ q, ∑ T ∈ s, ∑ V ∈ E T, F T V U U' := by
  calc ∑ T ∈ s, ∑ V ∈ E T, ∑ U ∈ p, ∑ U' ∈ q, F T V U U'
      = ∑ T ∈ s, ∑ U ∈ p, ∑ V ∈ E T, ∑ U' ∈ q, F T V U U' :=
        Finset.sum_congr rfl fun T _ => Finset.sum_comm
    _ = ∑ T ∈ s, ∑ U ∈ p, ∑ U' ∈ q, ∑ V ∈ E T, F T V U U' :=
        Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun U _ => Finset.sum_comm
    _ = ∑ U ∈ p, ∑ T ∈ s, ∑ U' ∈ q, ∑ V ∈ E T, F T V U U' := Finset.sum_comm
    _ = ∑ U ∈ p, ∑ U' ∈ q, ∑ T ∈ s, ∑ V ∈ E T, F T V U U' :=
        Finset.sum_congr rfl fun U _ => Finset.sum_comm

/-- The `(T, V)` sum for one pair `(U, U')` is the graded pairing identity `graded_pair`, extended
from `T ⊆ U ∩ U'`, `V ⊆ (U ∩ U') \ T` to all `T`, `V`: the guards `T ∪ V ⊆ U`, `T ∪ V ⊆ U'` kill
the other terms. -/
private lemma cg_pair_sum (U U' : Finset ι) (t : ℕ) (y : ι → ℝ) :
    ∑ T ∈ (univ : Finset ι).powersetCard t, ∑ V ∈ (univ \ T).powerset,
        (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) *
          ((if T ∪ V ⊆ U then ∏ i ∈ U \ (T ∪ V), y i else 0) *
            (if T ∪ V ⊆ U' then ∏ i ∈ U' \ (T ∪ V), y i else 0)) =
      if (U ∩ U').card = t then ∏ i ∈ symmDiff U U', y i else 0 := by
  have hsub : (U ∩ U').powersetCard t ⊆ (univ : Finset ι).powersetCard t :=
    Finset.powersetCard_mono (Finset.subset_univ _)
  -- the `T` outside `powersetCard t (U ∩ U')` contribute nothing
  have hT0 : ∑ T ∈ (univ : Finset ι).powersetCard t, ∑ V ∈ (univ \ T).powerset,
        (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) *
          ((if T ∪ V ⊆ U then ∏ i ∈ U \ (T ∪ V), y i else 0) *
            (if T ∪ V ⊆ U' then ∏ i ∈ U' \ (T ∪ V), y i else 0)) =
      ∑ T ∈ (U ∩ U').powersetCard t, ∑ V ∈ (univ \ T).powerset,
        (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) *
          ((if T ∪ V ⊆ U then ∏ i ∈ U \ (T ∪ V), y i else 0) *
            (if T ∪ V ⊆ U' then ∏ i ∈ U' \ (T ∪ V), y i else 0)) := by
    refine (Finset.sum_subset hsub ?_).symm
    intro T hT hTn
    apply Finset.sum_eq_zero
    intro V _
    apply cg_ite_zero
    have hnot : ¬ (T ⊆ U ∩ U') := fun h =>
      hTn (Finset.mem_powersetCard.2 ⟨h, (Finset.mem_powersetCard.1 hT).2⟩)
    rintro ⟨h1, h2⟩
    exact hnot (fun x hx => Finset.mem_inter.2
      ⟨h1 (Finset.mem_union_left _ hx), h2 (Finset.mem_union_left _ hx)⟩)
  rw [hT0]
  have hcomb : ∀ T ∈ (U ∩ U').powersetCard t,
      ∑ V ∈ (univ \ T).powerset,
        (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) *
          ((if T ∪ V ⊆ U then ∏ i ∈ U \ (T ∪ V), y i else 0) *
            (if T ∪ V ⊆ U' then ∏ i ∈ U' \ (T ∪ V), y i else 0)) =
        ∑ V ∈ ((U ∩ U') \ T).powerset,
          (((-1 : ℝ) ^ V.card * ∏ l ∈ V, y l ^ 2) * ∏ i ∈ U \ (T ∪ V), y i) *
            ∏ i ∈ U' \ (T ∪ V), y i := by
    intro T hT
    have hTI : T ⊆ U ∩ U' := (Finset.mem_powersetCard.1 hT).1
    have hVsub : ((U ∩ U') \ T).powerset ⊆ (univ \ T).powerset := by
      intro V hV
      rw [Finset.mem_powerset] at hV ⊢
      intro x hx
      have := hV hx
      simp only [Finset.mem_sdiff, Finset.mem_inter] at this
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact this.2
    have hVzero : ∀ V ∈ (univ \ T).powerset, V ∉ ((U ∩ U') \ T).powerset →
        (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) *
          ((if T ∪ V ⊆ U then ∏ i ∈ U \ (T ∪ V), y i else 0) *
            (if T ∪ V ⊆ U' then ∏ i ∈ U' \ (T ∪ V), y i else 0)) = 0 := by
      intro V hV hVn
      have hVs := Finset.mem_powerset.1 hV
      have hx : ∃ x ∈ V, x ∉ U ∩ U' := by
        by_contra hc
        push_neg at hc
        apply hVn
        rw [Finset.mem_powerset]
        intro x hx
        rw [Finset.mem_sdiff]
        exact ⟨hc x hx, fun hxT => (Finset.mem_sdiff.1 (hVs hx)).2 hxT⟩
      obtain ⟨x, hxV, hxI⟩ := hx
      apply cg_ite_zero
      rintro ⟨h1, h2⟩
      apply hxI
      exact Finset.mem_inter.2 ⟨h1 (Finset.mem_union_right _ hxV), h2 (Finset.mem_union_right _ hxV)⟩
    rw [← Finset.sum_subset hVsub hVzero]
    refine Finset.sum_congr rfl fun V hV => ?_
    have hVs := Finset.mem_powerset.1 hV
    have hW : T ∪ V ⊆ U ∩ U' := Finset.union_subset hTI (hVs.trans Finset.sdiff_subset)
    rw [if_pos (hW.trans Finset.inter_subset_left), if_pos (hW.trans Finset.inter_subset_right)]
    ring
  rw [Finset.sum_congr rfl hcomb]
  exact graded_pair U U' t y

/-- Expansion of a product of two `dPart`s over pairs of Walsh coefficients. -/
private lemma cg_dPart_mul (a b : (ι → Bool) → ℝ) (y : ι → ℝ) (W : Finset ι) :
    dPart a W y * dPart b W y =
      ∑ U : Finset ι, ∑ U' : Finset ι, (walsh a U * walsh b U') *
        ((if W ⊆ U then ∏ i ∈ U \ W, y i else 0) * (if W ⊆ U' then ∏ i ∈ U' \ W, y i else 0)) := by
  have hd : ∀ c : (ι → Bool) → ℝ, dPart c W y =
      ∑ U : Finset ι, if W ⊆ U then walsh c U * ∏ i ∈ U \ W, y i else 0 := by
    intro c
    unfold dPart
    rw [Finset.sum_filter]
  rw [hd a, hd b, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun U' _ => ?_
  split_ifs <;> ring

theorem degPart_mul_graded (a b : (ι → Bool) → ℝ) {da db j t : ℕ} (ha : Homog a da) (hb : Homog b db)
    (hj : j + 2 * t = da + db) (y : ι → ℝ) :
    degPart (fun x => a x * b x) j y =
      ∑ T ∈ (univ : Finset ι).powersetCard t, ∑ V ∈ (univ \ T).powerset,
        (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) * dPart a (T ∪ V) y * dPart b (T ∪ V) y := by
  -- per pair `(S, S')` of Walsh sets: the degree-`j` condition is the `t`-intersection condition
  have hpair : ∀ S S' : Finset ι,
      (if (symmDiff S S').card = j then walsh a S * walsh b S' * ∏ i ∈ symmDiff S S', y i else 0) =
        walsh a S * walsh b S' * (if (S ∩ S').card = t then ∏ i ∈ symmDiff S S', y i else 0) := by
    intro S S'
    by_cases hA : walsh a S = 0
    · simp [hA]
    by_cases hB : walsh b S' = 0
    · simp [hB]
    have hc := cg_card_symmDiff S S'
    have hSc := ha S hA
    have hSc' := hb S' hB
    have hiff : (symmDiff S S').card = j ↔ (S ∩ S').card = t := by
      constructor <;> intro h <;> omega
    by_cases h : (S ∩ S').card = t
    · rw [if_pos (hiff.2 h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, mul_zero]
  have hterm : ∀ T V : Finset ι,
      (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) * dPart a (T ∪ V) y * dPart b (T ∪ V) y =
        ∑ U : Finset ι, ∑ U' : Finset ι, walsh a U * walsh b U' *
          ((-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) *
            ((if T ∪ V ⊆ U then ∏ i ∈ U \ (T ∪ V), y i else 0) *
              (if T ∪ V ⊆ U' then ∏ i ∈ U' \ (T ∪ V), y i else 0))) := by
    intro T V
    rw [show (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) * dPart a (T ∪ V) y * dPart b (T ∪ V) y
        = (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) * (dPart a (T ∪ V) y * dPart b (T ∪ V) y) by ring,
      cg_dPart_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U' _ => ?_
    ring
  calc degPart (fun x => a x * b x) j y
      = ∑ S : Finset ι, ∑ S' : Finset ι,
          if (symmDiff S S').card = j then
            walsh a S * walsh b S' * ∏ i ∈ symmDiff S S', y i else 0 :=
        degPart_mul_walsh a b j y
    _ = ∑ S : Finset ι, ∑ S' : Finset ι,
          walsh a S * walsh b S' * (if (S ∩ S').card = t then ∏ i ∈ symmDiff S S', y i else 0) :=
        Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => hpair S S'
    _ = ∑ U : Finset ι, ∑ U' : Finset ι, walsh a U * walsh b U' *
          ∑ T ∈ (univ : Finset ι).powersetCard t, ∑ V ∈ (univ \ T).powerset,
            (-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) *
              ((if T ∪ V ⊆ U then ∏ i ∈ U \ (T ∪ V), y i else 0) *
                (if T ∪ V ⊆ U' then ∏ i ∈ U' \ (T ∪ V), y i else 0)) :=
        Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun U' _ => by
          rw [cg_pair_sum U U' t y]
    _ = ∑ U : Finset ι, ∑ U' : Finset ι, ∑ T ∈ (univ : Finset ι).powersetCard t,
          ∑ V ∈ (univ \ T).powerset, walsh a U * walsh b U' *
            ((-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) *
              ((if T ∪ V ⊆ U then ∏ i ∈ U \ (T ∪ V), y i else 0) *
                (if T ∪ V ⊆ U' then ∏ i ∈ U' \ (T ∪ V), y i else 0))) :=
        Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun U' _ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ T ∈ (univ : Finset ι).powersetCard t, ∑ V ∈ (univ \ T).powerset,
          ∑ U : Finset ι, ∑ U' : Finset ι, walsh a U * walsh b U' *
            ((-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) *
              ((if T ∪ V ⊆ U then ∏ i ∈ U \ (T ∪ V), y i else 0) *
                (if T ∪ V ⊆ U' then ∏ i ∈ U' \ (T ∪ V), y i else 0))) :=
        (cg_swap4 ((univ : Finset ι).powersetCard t) (fun T => (univ \ T).powerset) univ univ
          (fun T V U U' => walsh a U * walsh b U' *
            ((-1 : ℝ) ^ V.card * (∏ l ∈ V, y l ^ 2) *
              ((if T ∪ V ⊆ U then ∏ i ∈ U \ (T ∪ V), y i else 0) *
                (if T ∪ V ⊆ U' then ∏ i ∈ U' \ (T ∪ V), y i else 0))))).symm
    _ = _ :=
        Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun V _ => (hterm T V).symm

end GwExponent.Algebra
