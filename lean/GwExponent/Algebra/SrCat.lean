-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrDefs
import GwExponent.Algebra.TreeCat

/-!
# Letter sets of concatenated words; the mask in coordinates (package `SrCat`)

Source: BLOCKSYS.md sect. 1 (`pi_δ(ι)`: rows follow letters) and sect. 2 (Thm 2 proof: "coordinate restriction and
contraction preserve distinct letters"). Bookkeeping for words `catW h u v` (free rows first) and
`catW h u (Fin.append v1 v2)` (free rows, first child, second child). `img w := univ.image w`.

Statements.
* `srMask_apply`: `srMask δ k f k1 x w = if srMaskP δ k f k1 w then x w else 0`.
* `srCat_image`: `img (catW h u v) = img u ∪ img v`.
* `srCat_inj`: `catW h u v` injective `↔` `u`, `v` injective and `img u`, `img v` disjoint.
* `srCat_rows_lo`: rows `[0, f)` of `catW h u v` carry `img u`; `srCat_rows_hi`: rows `[f, k)` carry `img v`.
* `srCat_rows_mid` / `srCat_rows_top` (`h : f + (k1 + k2) = k`): rows `[f, f + k1)` of
  `catW h u (Fin.append v1 v2)` carry `img v1`, rows `[f + k1, k)` carry `img v2`.
* `srMaskP_cat2`: the mask predicate at `catW h u (Fin.append v1 v2)` in letter-set form:
  `u, v1, v2` injective, `img u` disjoint from `img v1 ∪ img v2`, `img v1` disjoint from `img v2`, and
  `δ (img u ∪ (img v1 ∪ img v2)) = ⟨img u, img v1, img v2⟩`.
* `srMaskP_cat1` (`h : f + k1 = k`): the same with no second child: `u, v` injective, disjoint images,
  `δ (img u ∪ img v) = ⟨img u, img v, ∅⟩`.

Proof plan.
* `srMask_apply`: `unfold srMask`; `simp only [LinearMap.pi_apply]`; `split_ifs <;> simp` (`LinearMap.proj_apply`,
  `LinearMap.zero_apply`). Decidability: the statement is under `open Classical`; if instances mismatch use `congr 1`
  or `by_cases hP : srMaskP δ k f k1 w` and `simp [hP]` on both sides.
* Row lemmas: `subst h`; `catW_rfl` (TreeCat) turns `catW rfl u v` into `Fin.append u v`. Images: `ext i`;
  `Finset.mem_image`, `Fin.addCases` on the row (`Fin.append_left`, `Fin.append_right`): a row `r < f` is
  `Fin.castAdd _ a` with value `u a`, a row `r ≥ f` is `Fin.natAdd f a` with value `v a`. `srRows` membership is
  `mem_filter` + `Fin.val` arithmetic (`Fin.coe_castAdd`, `Fin.coe_natAdd`, `omega`).
* `srCat_inj`: `Fin.append` injectivity: `→` restrict to `castAdd`/`natAdd` (both injective) and a collision
  `u a = v a'` gives two different rows with the same letter; `←` `Fin.addCases` on both rows (four cases, the mixed
  ones contradict disjointness via `Finset.disjoint_left`, `mem_image_of_mem`).
* `srMaskP_cat2`: `unfold srMaskP`; rewrite with `srCat_inj` (outer and inner append, the inner one via
  `catW_rfl`/`srCat_inj` at `rfl`), `srCat_image` (twice) and the row lemmas; `srRows k 0 f` is the "lo" set,
  `srRows k (f + k1) k` the "top" set. `srMaskP_cat1`: the same with `srCat_rows_hi`, and rows `[f + k1, k) = ∅`
  because `f + k1 = k` (`Finset.filter_false_of_mem`/`omega`, `Finset.image_empty`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


/-- Image of `Fin.append u v`: the letters of the two blocks. -/
private theorem fin_append_image {p q : ℕ} (u : Fin p → ι) (v : Fin q → ι) :
    univ.image (Fin.append u v) = univ.image u ∪ univ.image v := by
  ext i
  simp only [mem_image, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨r, rfl⟩
    induction r using Fin.addCases with
    | left a => exact Or.inl ⟨a, by simp⟩
    | right b => exact Or.inr ⟨b, by simp⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨Fin.castAdd q a, by simp⟩
    · exact ⟨Fin.natAdd p b, by simp⟩

/-- `Fin.append u v` is injective iff `u`, `v` are, and their letter sets are disjoint. -/
private theorem fin_append_inj {p q : ℕ} (u : Fin p → ι) (v : Fin q → ι) :
    Function.Injective (Fin.append u v) ↔
      Function.Injective u ∧ Function.Injective v ∧ Disjoint (univ.image u) (univ.image v) := by
  constructor
  · intro hinj
    refine ⟨fun a b hab => ?_, fun a b hab => ?_, Finset.disjoint_left.2 fun x hx hy => ?_⟩
    · have h := @hinj (Fin.castAdd q a) (Fin.castAdd q b) (by simpa using hab)
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · have h := @hinj (Fin.natAdd p a) (Fin.natAdd p b) (by simpa using hab)
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      obtain ⟨b, -, hb⟩ := mem_image.1 hy
      have h := @hinj (Fin.castAdd q a) (Fin.natAdd p b) (by simpa using hb.symm)
      have h1 := congrArg Fin.val h
      have h2 := a.isLt
      simp at h1
      omega
  · rintro ⟨hu, hv, hd⟩ r s hrs
    induction r using Fin.addCases with
    | left a =>
      induction s using Fin.addCases with
      | left b =>
        have hab : a = b := hu (by simpa using hrs)
        rw [hab]
      | right b =>
        have hx : u a ∈ univ.image v := by
          rw [show u a = v b by simpa using hrs]
          exact mem_image_of_mem v (mem_univ b)
        exact absurd hx (Finset.disjoint_left.1 hd (mem_image_of_mem u (mem_univ a)))
    | right a =>
      induction s using Fin.addCases with
      | left b =>
        have hx : u b ∈ univ.image v := by
          rw [← show v a = u b by simpa using hrs]
          exact mem_image_of_mem v (mem_univ a)
        exact absurd hx (Finset.disjoint_left.1 hd (mem_image_of_mem u (mem_univ b)))
      | right b =>
        have hab : a = b := hv (by simpa using hrs)
        rw [hab]

open Classical in
theorem srMask_apply (δ : Finset ι → SrDatum ι) (k f k1 : ℕ) (x : (Fin k → ι) → ℝ) (w : Fin k → ι) :
    srMask δ k f k1 x w = if srMaskP δ k f k1 w then x w else 0 := by
  unfold srMask
  simp only [LinearMap.pi_apply]
  split_ifs <;> simp

theorem srCat_image {f k1 k : ℕ} (h : f + k1 = k) (u : Fin f → ι) (v : Fin k1 → ι) :
    univ.image (catW h u v) = univ.image u ∪ univ.image v := by
  subst h
  rw [catW_rfl]
  exact fin_append_image u v

theorem srCat_inj {f k1 k : ℕ} (h : f + k1 = k) (u : Fin f → ι) (v : Fin k1 → ι) :
    Function.Injective (catW h u v) ↔
      Function.Injective u ∧ Function.Injective v ∧ Disjoint (univ.image u) (univ.image v) := by
  subst h
  rw [catW_rfl]
  exact fin_append_inj u v

theorem srCat_rows_lo {f k1 k : ℕ} (h : f + k1 = k) (u : Fin f → ι) (v : Fin k1 → ι) :
    (srRows k 0 f).image (catW h u v) = univ.image u := by
  subst h
  rw [catW_rfl]
  ext i
  simp only [mem_image, srRows, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨r, ⟨-, hr⟩, rfl⟩
    induction r using Fin.addCases with
    | left a => exact ⟨a, by simp⟩
    | right b =>
      exfalso
      have h2 := b.isLt
      simp only [Fin.val_natAdd] at hr
      omega
  · rintro ⟨a, rfl⟩
    exact ⟨Fin.castAdd k1 a, ⟨Nat.zero_le _, by simpa using a.isLt⟩, by simp⟩

theorem srCat_rows_hi {f k1 k : ℕ} (h : f + k1 = k) (u : Fin f → ι) (v : Fin k1 → ι) :
    (srRows k f k).image (catW h u v) = univ.image v := by
  subst h
  rw [catW_rfl]
  ext i
  simp only [mem_image, srRows, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨r, ⟨hr1, -⟩, rfl⟩
    induction r using Fin.addCases with
    | left a =>
      exfalso
      have h2 := a.isLt
      simp only [Fin.val_castAdd] at hr1
      omega
    | right b => exact ⟨b, by simp⟩
  · rintro ⟨b, rfl⟩
    refine ⟨Fin.natAdd f b, ⟨?_, ?_⟩, by simp⟩
    · simp only [Fin.val_natAdd]
      omega
    · have h2 := b.isLt
      simp only [Fin.val_natAdd]
      omega

theorem srCat_rows_mid {f k1 k2 k : ℕ} (h : f + (k1 + k2) = k) (u : Fin f → ι) (v1 : Fin k1 → ι)
    (v2 : Fin k2 → ι) :
    (srRows k f (f + k1)).image (catW h u (Fin.append v1 v2)) = univ.image v1 := by
  subst h
  rw [catW_rfl]
  ext i
  simp only [mem_image, srRows, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
    induction r using Fin.addCases with
    | left a =>
      exfalso
      have h2 := a.isLt
      simp only [Fin.val_castAdd] at hr1
      omega
    | right b =>
      induction b using Fin.addCases with
      | left c => exact ⟨c, by simp⟩
      | right d =>
        exfalso
        have h2 := d.isLt
        simp only [Fin.val_natAdd] at hr2
        omega
  · rintro ⟨c, rfl⟩
    refine ⟨Fin.natAdd f (Fin.castAdd k2 c), ⟨?_, ?_⟩, by simp⟩
    · simp only [Fin.val_natAdd, Fin.val_castAdd]
      omega
    · have h2 := c.isLt
      simp only [Fin.val_natAdd, Fin.val_castAdd]
      omega

theorem srCat_rows_top {f k1 k2 k : ℕ} (h : f + (k1 + k2) = k) (u : Fin f → ι) (v1 : Fin k1 → ι)
    (v2 : Fin k2 → ι) :
    (srRows k (f + k1) k).image (catW h u (Fin.append v1 v2)) = univ.image v2 := by
  subst h
  rw [catW_rfl]
  ext i
  simp only [mem_image, srRows, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨r, ⟨hr1, -⟩, rfl⟩
    induction r using Fin.addCases with
    | left a =>
      exfalso
      have h2 := a.isLt
      simp only [Fin.val_castAdd] at hr1
      omega
    | right b =>
      induction b using Fin.addCases with
      | left c =>
        exfalso
        have h2 := c.isLt
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hr1
        omega
      | right d => exact ⟨d, by simp⟩
  · rintro ⟨d, rfl⟩
    refine ⟨Fin.natAdd f (Fin.natAdd k1 d), ⟨?_, ?_⟩, by simp⟩
    · simp only [Fin.val_natAdd]
      omega
    · have h2 := d.isLt
      simp only [Fin.val_natAdd]
      omega

theorem srMaskP_cat2 (δ : Finset ι → SrDatum ι) {f k1 k2 k : ℕ} (h : f + (k1 + k2) = k) (u : Fin f → ι)
    (v1 : Fin k1 → ι) (v2 : Fin k2 → ι) :
    srMaskP δ k f k1 (catW h u (Fin.append v1 v2)) ↔
      Function.Injective u ∧ Function.Injective v1 ∧ Function.Injective v2 ∧
        Disjoint (univ.image u) (univ.image v1 ∪ univ.image v2) ∧ Disjoint (univ.image v1) (univ.image v2) ∧
        δ (univ.image u ∪ (univ.image v1 ∪ univ.image v2)) = ⟨univ.image u, univ.image v1, univ.image v2⟩ := by
  unfold srMaskP
  rw [srCat_inj h, fin_append_inj, srCat_image h, fin_append_image, srCat_rows_lo h, srCat_rows_mid h,
    srCat_rows_top h]
  constructor
  · rintro ⟨⟨hu, ⟨hv1, hv2, hv⟩, hd⟩, hδ⟩
    exact ⟨hu, hv1, hv2, hd, hv, hδ⟩
  · rintro ⟨hu, hv1, hv2, hd, hv, hδ⟩
    exact ⟨⟨hu, ⟨hv1, hv2, hv⟩, hd⟩, hδ⟩

theorem srMaskP_cat1 (δ : Finset ι → SrDatum ι) {f k1 k : ℕ} (h : f + k1 = k) (u : Fin f → ι)
    (v : Fin k1 → ι) :
    srMaskP δ k f k1 (catW h u v) ↔
      Function.Injective u ∧ Function.Injective v ∧ Disjoint (univ.image u) (univ.image v) ∧
        δ (univ.image u ∪ univ.image v) = ⟨univ.image u, univ.image v, ∅⟩ := by
  have hS : srRows k f (f + k1) = srRows k f k := by rw [h]
  have hE : srRows k (f + k1) k = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro r hr
    simp only [srRows, mem_filter, mem_univ, true_and] at hr
    have := r.isLt
    omega
  unfold srMaskP
  rw [hS, srCat_inj h, srCat_image h, srCat_rows_lo h, srCat_rows_hi h, hE, Finset.image_empty]
  constructor
  · rintro ⟨⟨hu, hv, hd⟩, hδ⟩
    exact ⟨hu, hv, hd, hδ⟩
  · rintro ⟨hu, hv, hd, hδ⟩
    exact ⟨⟨hu, hv, hd⟩, hδ⟩

end GwExponent.Algebra
