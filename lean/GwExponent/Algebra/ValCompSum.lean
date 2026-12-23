-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ValDefs

/-!
# Weight of a Hoeffding component (package `ValCompSum`)

Statement. For any `y : L × Fin 2 → ℝ` and any set of times `U`:
  `∑_{S : tset S = U} ∏_{i∈S} y_i = ∏_{l∈U} (y_{l0} + y_{l1} + y_{l0} y_{l1})`.
With `y = μ²` this is the factorisation `∑_{π(T)=S} μ^{2T} = ∏_{l∈S}(μ_{l1}² + μ_{l2}² + μ_{l1}² μ_{l2}²)`
in the proof of VALIANT.md Lemma 1 (each touched time contributes one of the three non-empty subsets of
its two bits).

Source: VALIANT.md 3.2, Lemma 1, proof.

Proof plan (induction on `U`, `Finset.induction_on`).
1. Base `U = ∅`: `tset S = ∅ ↔ S = ∅` (`Finset.image_eq_empty`), so the filter is `{∅}`
   (`Finset.filter_eq'`-style, `Finset.sum_singleton`), both sides `= 1` (`prod_empty`).
2. Step `U' = insert a U`, `a ∉ U`. Every `S` with `tset S = insert a U` splits uniquely as `S = A ∪ S'` with
   `A = S.filter (·.1 = a)` (non-empty, `⊆ {a} ×ˢ univ`) and `S' = S.filter (·.1 ≠ a)` (`tset S' = U`),
   `Disjoint A S'` (`Finset.filter_union_filter_neg_eq`, `Finset.disjoint_filter_filter_neg`).
   Use `Finset.sum_nbij'` (or `Finset.sum_bij'`) onto `𝒜 ×ˢ 𝒮_U` with
   `𝒜 = ((univ : Finset (Fin 2)).powerset.filter Nonempty).image (fun B => B.image (a, ·))`
   (or directly `(({a} ×ˢ univ).powerset).filter Nonempty`), inverse `(A, S') ↦ A ∪ S'`.
   `∏_{A ∪ S'} y = ∏_A y · ∏_{S'} y` (`Finset.prod_union`), then `Finset.sum_product` and
   `Finset.sum_mul_sum`, and the induction hypothesis.
3. The first factor: `∑_{∅ ≠ A ⊆ {a}×Fin 2} ∏_A y = (1 + y_{a0})(1 + y_{a1}) - 1 = y_{a0} + y_{a1} + y_{a0} y_{a1}`:
   `Finset.prod_one_add` (`∏_{i∈s}(1 + f i) = ∑_{t ⊆ s} ∏_{i∈t} f i`) on `s = {a} ×ˢ univ`, remove the
   empty set (`Finset.sum_filter_add_sum_filter_not`), `Fin.prod_univ_two`, `ring`. Alternatively enumerate
   the three sets by hand (`decide` on `Finset (Fin 2)`).
4. `Finset.prod_insert` on the right-hand side; `ring`.
Expected length 150-250 lines; the bookkeeping in step 2 is the main work (memberships by `simp` +
`Finset.mem_filter`, `Finset.mem_image`, `Prod.ext_iff`).
-/

open Finset

namespace GwExponent.Algebra

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The two bit-indices `(a, 0)`, `(a, 1)` of the time `a`. -/
private abbrev pairOf (a : L) : Finset (L × Fin 2) := {(a, 0), (a, 1)}

/-- Every element of `pairOf a` has time `a`. -/
private lemma fst_of_mem_pairOf {a : L} {x : L × Fin 2} (hx : x ∈ pairOf a) : x.1 = a := by
  simp only [pairOf, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> rfl

/-- A non-empty subset of `pairOf a` touches exactly the time `a`. -/
private lemma tset_eq_singleton_of_sub {a : L} {A : Finset (L × Fin 2)} (hA : A ⊆ pairOf a)
    (hne : A.Nonempty) : tset A = {a} := by
  ext l
  constructor
  · intro hl
    obtain ⟨x, hx, hxl⟩ := mem_image.1 hl
    rw [mem_singleton, ← hxl]
    exact fst_of_mem_pairOf (hA hx)
  · intro hl
    obtain ⟨x, hx⟩ := hne
    rw [mem_singleton] at hl
    refine mem_image.2 ⟨x, hx, ?_⟩
    rw [fst_of_mem_pairOf (hA hx), hl]

/-- Any element of a finset with `tset S' = U` (and `a ∉ U`) has time different from `a`. -/
private lemma fst_ne_of_tset {a : L} {U : Finset L} (haU : a ∉ U) {S' : Finset (L × Fin 2)}
    (hS : tset S' = U) {x : L × Fin 2} (hx : x ∈ S') : ¬ x.1 = a := by
  have h : x.1 ∈ tset S' := mem_image_of_mem _ hx
  rw [hS] at h
  intro h'
  rw [h'] at h
  exact haU h

/-- Gluing a non-empty part of `pairOf a` with a set touching `U` gives a set touching `insert a U`. -/
private lemma tset_union_of {a : L} {U : Finset L} {A S' : Finset (L × Fin 2)}
    (hA : A ⊆ pairOf a) (hne : A.Nonempty) (hS : tset S' = U) :
    tset (A ∪ S') = insert a U := by
  have h1 : tset (A ∪ S') = tset A ∪ tset S' := by simp only [tset, image_union]
  rw [h1, tset_eq_singleton_of_sub hA hne, hS, insert_eq]

/-- The `a`-part of a set touching `insert a U` lies in `pairOf a` and is non-empty. -/
private lemma filter_fst_eq_mem {a : L} {U : Finset L} {S : Finset (L × Fin 2)}
    (hS : tset S = insert a U) :
    (S.filter (fun x => x.1 = a)) ⊆ pairOf a ∧ (S.filter (fun x => x.1 = a)).Nonempty := by
  constructor
  · intro x hx
    rw [mem_filter] at hx
    obtain ⟨l, q⟩ := x
    obtain ⟨-, hla⟩ := hx
    subst hla
    fin_cases q <;> simp [pairOf]
  · have h : a ∈ tset S := by rw [hS]; exact mem_insert_self a U
    obtain ⟨x, hx, hxa⟩ := mem_image.1 h
    exact ⟨x, mem_filter.2 ⟨hx, hxa⟩⟩

/-- The part of a set touching `insert a U` away from `a` touches exactly `U`. -/
private lemma tset_filter_not {a : L} {U : Finset L} (haU : a ∉ U) {S : Finset (L × Fin 2)}
    (hS : tset S = insert a U) : tset (S.filter (fun x => ¬ x.1 = a)) = U := by
  ext l
  constructor
  · intro hl
    obtain ⟨x, hx, hxl⟩ := mem_image.1 hl
    rw [mem_filter] at hx
    have h : l ∈ tset S := mem_image.2 ⟨x, hx.1, hxl⟩
    rw [hS, mem_insert] at h
    rcases h with h | h
    · exact absurd (hxl ▸ h) hx.2
    · exact h
  · intro hl
    have hl' : l ∈ tset S := by rw [hS]; exact mem_insert_of_mem hl
    obtain ⟨x, hx, hxl⟩ := mem_image.1 hl'
    refine mem_image.2 ⟨x, mem_filter.2 ⟨hx, ?_⟩, hxl⟩
    rw [hxl]
    rintro rfl
    exact haU hl

/-- Complementary filters of a finset recover it. -/
private lemma filter_union_filter_not (s : Finset (L × Fin 2)) (a : L) :
    s.filter (fun x => x.1 = a) ∪ s.filter (fun x => ¬ x.1 = a) = s := by
  ext x
  by_cases h : x.1 = a <;> simp [h]

/-- First factor: the non-empty subsets of `pairOf a` contribute `y_{a0} + y_{a1} + y_{a0} y_{a1}`. -/
private lemma sum_pairOf_prod (y : L × Fin 2 → ℝ) (a : L) :
    ∑ A ∈ (pairOf a).powerset.erase ∅, ∏ i ∈ A, y i = y (a, 0) + y (a, 1) + y (a, 0) * y (a, 1) := by
  have hne : ((a, 0) : L × Fin 2) ≠ (a, 1) := by simp
  have h1 : ∏ i ∈ pairOf a, (1 + y i) = 1 + ∑ A ∈ (pairOf a).powerset.erase ∅, ∏ i ∈ A, y i := by
    calc ∏ i ∈ pairOf a, (1 + y i) = ∑ t ∈ (pairOf a).powerset, ∏ i ∈ t, y i := prod_one_add _
      _ = (∏ i ∈ (∅ : Finset (L × Fin 2)), y i) + ∑ t ∈ (pairOf a).powerset.erase ∅, ∏ i ∈ t, y i :=
          (add_sum_erase _ _ (empty_mem_powerset _)).symm
      _ = 1 + ∑ t ∈ (pairOf a).powerset.erase ∅, ∏ i ∈ t, y i := by rw [prod_empty]
  rw [prod_pair hne] at h1
  linear_combination h1.symm

/-- Weight of the Hoeffding component on the times `U` (VALIANT.md 3.2, Lemma 1), by induction on `U`. -/
theorem sum_tset_eq_prod (y : L × Fin 2 → ℝ) (U : Finset L) :
    ∑ S ∈ (univ : Finset (Finset (L × Fin 2))).filter (fun S => tset S = U), ∏ i ∈ S, y i =
      ∏ l ∈ U, (y (l, 0) + y (l, 1) + y (l, 0) * y (l, 1)) := by
  induction U using Finset.induction_on with
  | empty =>
    have h0 : (univ : Finset (Finset (L × Fin 2))).filter (fun S => tset S = ∅) = {∅} := by
      ext S
      simp [tset, Finset.image_eq_empty]
    rw [h0, sum_singleton, prod_empty, prod_empty]
  | @insert a U haU ih =>
    have hsplit : ∑ S ∈ (univ : Finset (Finset (L × Fin 2))).filter (fun S => tset S = insert a U),
        ∏ i ∈ S, y i =
        ∑ p ∈ ((pairOf a).powerset.erase ∅) ×ˢ
          ((univ : Finset (Finset (L × Fin 2))).filter (fun S => tset S = U)),
          ∏ i ∈ p.1 ∪ p.2, y i := by
      apply sum_nbij' (fun S => (S.filter (fun x => x.1 = a), S.filter (fun x => ¬ x.1 = a)))
        (fun p => p.1 ∪ p.2)
      · intro S hS
        have hS' : tset S = insert a U := (mem_filter.1 hS).2
        obtain ⟨hsub, hne⟩ := filter_fst_eq_mem hS'
        rw [mem_product, mem_erase, mem_powerset, mem_filter]
        exact ⟨⟨hne.ne_empty, hsub⟩, mem_univ _, tset_filter_not haU hS'⟩
      · intro p hp
        obtain ⟨hA, hS⟩ := mem_product.1 hp
        rw [mem_erase, mem_powerset] at hA
        rw [mem_filter] at hS ⊢
        exact ⟨mem_univ _, tset_union_of hA.2 (ne_empty_iff_nonempty.1 hA.1) hS.2⟩
      · intro S _
        exact filter_union_filter_not S a
      · intro p hp
        obtain ⟨hA, hS⟩ := mem_product.1 hp
        rw [mem_erase, mem_powerset] at hA
        rw [mem_filter] at hS
        obtain ⟨A, S'⟩ := p
        dsimp only at hA hS ⊢
        have hAa : ∀ x ∈ A, x.1 = a := fun x hx => fst_of_mem_pairOf (hA.2 hx)
        have hSa : ∀ x ∈ S', ¬ x.1 = a := fun x hx => fst_ne_of_tset haU hS.2 hx
        have e1 : (A ∪ S').filter (fun x => x.1 = a) = A := by
          rw [filter_union, filter_true_of_mem hAa, filter_false_of_mem hSa, union_empty]
        have e2 : (A ∪ S').filter (fun x => ¬ x.1 = a) = S' := by
          rw [filter_union, filter_false_of_mem (fun x hx => not_not.2 (hAa x hx)),
            filter_true_of_mem hSa, empty_union]
        rw [e1, e2]
      · intro S _
        dsimp only
        rw [filter_union_filter_not S a]
    rw [hsplit, sum_product, prod_insert haU, ← sum_pairOf_prod y a, ← ih, sum_mul_sum]
    apply sum_congr rfl
    intro A hA
    apply sum_congr rfl
    intro S' hS'
    rw [mem_filter] at hS'
    rw [mem_erase, mem_powerset] at hA
    have hAa : ∀ x ∈ A, x.1 = a := fun x hx => fst_of_mem_pairOf (hA.2 hx)
    have hdisj : Disjoint A S' := by
      refine disjoint_left.2 fun x hxA hxS => ?_
      exact fst_ne_of_tset haU hS'.2 hxS (hAa x hxA)
    rw [prod_union hdisj]

end GwExponent.Algebra
