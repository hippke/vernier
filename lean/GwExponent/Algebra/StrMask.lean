-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrDefs
import GwExponent.Algebra.TreeCat

/-!
# Masks, canonical rows, words `catW` (package `StrMask`)

Elementary facts used by the tensor-level packages. Source: SPLIT.md Thm 1 (D_π = coordinate projection).

Proof plan.
- `maskL_apply`: `unfold maskL`, `LinearMap.pi_apply`, `split_ifs` (both decidability instances agree: `simp`/`congr`).
- `card_rowsGe`, `card_rowsIco`: `Fin.card_filter_*`-type counting; easiest: map by `Fin.val` into `Finset.Ico f k`
  (`Finset.card_map`, `Finset.card_image_of_injective Fin.val_injective`, `Nat.card_Ico`).
- `catW` facts: `catW h u v r = Fin.append u v (Fin.cast h.symm r)`; rows `r < f` read `u ⟨r, _⟩`, rows `r ≥ f` read
  `v ⟨r - f, _⟩` (`Fin.append_left`/`Fin.append_right` after `Fin.addCases`); images by `Finset.ext` + these two cases.
  Injectivity: `Fin.append` of injective maps with disjoint ranges (case split on the two halves; `Finset.disjoint_left`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Fin.append` on the left half, read through `Fin.val`. -/
private theorem append_left_val {k1 k2 : ℕ} (v1 : Fin k1 → ι) (v2 : Fin k2 → ι) (i : Fin (k1 + k2))
    (hi : i.val < k1) : Fin.append v1 v2 i = v1 ⟨i.val, hi⟩ := by
  calc Fin.append v1 v2 i = Fin.append v1 v2 (Fin.castAdd k2 ⟨i.val, hi⟩) := by
        congr 1
    _ = v1 ⟨i.val, hi⟩ := Fin.append_left _ _ _

/-- `Fin.append` on the right half, read through `Fin.val`. -/
private theorem append_right_val {k1 k2 : ℕ} (v1 : Fin k1 → ι) (v2 : Fin k2 → ι) (i : Fin (k1 + k2))
    (hi : k1 ≤ i.val) (hi' : i.val - k1 < k2) : Fin.append v1 v2 i = v2 ⟨i.val - k1, hi'⟩ := by
  calc Fin.append v1 v2 i = Fin.append v1 v2 (Fin.natAdd k1 ⟨i.val - k1, hi'⟩) := by
        congr 1; ext; simp only [Fin.val_natAdd]; omega
    _ = v2 ⟨i.val - k1, hi'⟩ := Fin.append_right _ _ _

/-- Equal `Fin n` elements built from naturals have equal values. -/
private theorem fin_mk_val {n x y : ℕ} (hx : x < n) (hy : y < n) (h : (⟨x, hx⟩ : Fin n) = ⟨y, hy⟩) :
    x = y :=
  congrArg Fin.val h

/-- Row `r < f` of a concatenated word reads the free part `u`. -/
private theorem catW_left {f k1 k : ℕ} (h : f + k1 = k) (u : Fin f → ι) (v : Fin k1 → ι) (r : Fin k)
    (hr : r.val < f) : catW h u v r = u ⟨r.val, hr⟩ := by
  have hc : (Fin.cast h.symm r).val < f := by rw [Fin.val_cast]; exact hr
  exact (append_left_val u v _ hc).trans (congrArg u (Fin.ext (Fin.val_cast h.symm r)))

/-- Row `r ≥ f` of a concatenated word reads the child part `v`. -/
private theorem catW_right {f k1 k : ℕ} (h : f + k1 = k) (u : Fin f → ι) (v : Fin k1 → ι) (r : Fin k)
    (hr : f ≤ r.val) (hr' : r.val - f < k1) : catW h u v r = v ⟨r.val - f, hr'⟩ := by
  have hc : f ≤ (Fin.cast h.symm r).val := by rw [Fin.val_cast]; exact hr
  have hc' : (Fin.cast h.symm r).val - f < k1 := by rw [Fin.val_cast]; exact hr'
  exact (append_right_val u v _ hc hc').trans (congrArg v (Fin.ext (by simp)))

/-- Value form of `catW_left`: a row `r` with the index `a` of `u` (same value) carries `u a`. -/
private theorem catW_left_of {f k1 k : ℕ} (h : f + k1 = k) (u : Fin f → ι) (v : Fin k1 → ι) (r : Fin k)
    (a : Fin f) (ha : r.val = a.val) : catW h u v r = u a := by
  have hr : r.val < f := by have := a.isLt; omega
  exact (catW_left h u v r hr).trans (congrArg u (Fin.ext ha))

/-- Value form of `catW_right`: a row `r = f + b` carries `v b`. -/
private theorem catW_right_of {f k1 k : ℕ} (h : f + k1 = k) (u : Fin f → ι) (v : Fin k1 → ι) (r : Fin k)
    (b : Fin k1) (hb : r.val = f + b.val) : catW h u v r = v b := by
  have hr : f ≤ r.val := by omega
  have hr' : r.val - f < k1 := by have := b.isLt; omega
  exact (catW_right h u v r hr hr').trans (congrArg v (Fin.ext (show r.val - f = b.val by omega)))

theorem maskL_apply {α : Type*} (P : α → Prop) [DecidablePred P] (x : α → ℝ) (w : α) :
    maskL P x w = if P w then x w else 0 := by
  simp only [maskL, LinearMap.pi_apply]
  split_ifs <;> simp

theorem card_rowsGe (k f : ℕ) (h : f ≤ k) : (rowsGe k f).card = k - f := by
  have hmap : (rowsGe k f).map Fin.valEmbedding = Finset.Ico f k := by
    ext x
    simp only [rowsGe, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨hr, r.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]

theorem card_rowsIco (k a c : ℕ) (h : a ≤ c) (h' : c ≤ k) : (rowsIco k a c).card = c - a := by
  have hmap : (rowsIco k a c).map Fin.valEmbedding = Finset.Ico a c := by
    ext x
    simp only [rowsIco, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, lt_of_lt_of_le h2 h'⟩, ⟨h1, h2⟩, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]

theorem image_catW {f k1 k : ℕ} (h : f + k1 = k) (u : Fin f → ι) (v : Fin k1 → ι) :
    univ.image (catW h u v) = univ.image u ∪ univ.image v := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨r, rfl⟩
    by_cases hr : r.val < f
    · exact Or.inl ⟨⟨r.val, hr⟩, (catW_left_of h u v r ⟨r.val, hr⟩ rfl).symm⟩
    · have hr' : f ≤ r.val := by omega
      have hlt : r.val - f < k1 := by have := r.isLt; omega
      exact Or.inr ⟨⟨r.val - f, hlt⟩, (catW_right_of h u v r ⟨r.val - f, hlt⟩ (by show r.val = f + (r.val - f); omega)).symm⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · have ha : a.val < k := by have := a.isLt; omega
      exact ⟨⟨a.val, ha⟩, catW_left_of h u v ⟨a.val, ha⟩ a rfl⟩
    · have hk : f + b.val < k := by have := b.isLt; omega
      exact ⟨⟨f + b.val, hk⟩, catW_right_of h u v ⟨f + b.val, hk⟩ b rfl⟩

theorem rowsGe_image_catW {f k1 k : ℕ} (h : f + k1 = k) (u : Fin f → ι) (v : Fin k1 → ι) :
    (rowsGe k f).image (catW h u v) = univ.image v := by
  ext x
  simp only [rowsGe, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' : r.val - f < k1 := by have := r.isLt; omega
    exact ⟨⟨r.val - f, hr'⟩, (catW_right h u v r hr hr').symm⟩
  · rintro ⟨b, rfl⟩
    have hk : f + b.val < k := by have := b.isLt; omega
    exact ⟨⟨f + b.val, hk⟩, Nat.le_add_right f b.val, catW_right_of h u v ⟨f + b.val, hk⟩ b rfl⟩

theorem injective_catW {f k1 k : ℕ} (h : f + k1 = k) (u : Fin f → ι) (v : Fin k1 → ι) :
    Function.Injective (catW h u v) ↔
      Function.Injective u ∧ Function.Injective v ∧ Disjoint (univ.image u) (univ.image v) := by
  constructor
  · intro hinj
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      have hra : a.val < k := by have := a.isLt; omega
      have hrb : b.val < k := by have := b.isLt; omega
      have h1 : catW h u v ⟨a.val, hra⟩ = catW h u v ⟨b.val, hrb⟩ :=
        (catW_left_of h u v ⟨a.val, hra⟩ a rfl).trans
          (hab.trans (catW_left_of h u v ⟨b.val, hrb⟩ b rfl).symm)
      exact Fin.ext (fin_mk_val hra hrb (hinj h1))
    · intro a b hab
      have hra : f + a.val < k := by have := a.isLt; omega
      have hrb : f + b.val < k := by have := b.isLt; omega
      have h1 : catW h u v ⟨f + a.val, hra⟩ = catW h u v ⟨f + b.val, hrb⟩ :=
        (catW_right_of h u v ⟨f + a.val, hra⟩ a rfl).trans
          (hab.trans (catW_right_of h u v ⟨f + b.val, hrb⟩ b rfl).symm)
      have h2 := fin_mk_val hra hrb (hinj h1)
      exact Fin.ext (by omega)
    · rw [Finset.disjoint_left]
      intro x hxu hxv
      simp only [mem_image, mem_univ, true_and] at hxu hxv
      obtain ⟨a, rfl⟩ := hxu
      obtain ⟨b, hb⟩ := hxv
      have hra : a.val < k := by have := a.isLt; omega
      have hrb : f + b.val < k := by have := b.isLt; omega
      have h1 : catW h u v ⟨a.val, hra⟩ = catW h u v ⟨f + b.val, hrb⟩ :=
        (catW_left_of h u v ⟨a.val, hra⟩ a rfl).trans
          (hb.symm.trans (catW_right_of h u v ⟨f + b.val, hrb⟩ b rfl).symm)
      have h2 := fin_mk_val hra hrb (hinj h1)
      have := a.isLt
      omega
  · rintro ⟨hu, hv, hd⟩ x y hxy
    by_cases hx : x.val < f <;> by_cases hy : y.val < f
    · have h1 : u ⟨x.val, hx⟩ = u ⟨y.val, hy⟩ :=
        (catW_left h u v x hx).symm.trans (hxy.trans (catW_left h u v y hy))
      exact Fin.ext (fin_mk_val hx hy (hu h1))
    · have hy' : f ≤ y.val := by omega
      have hyk : y.val - f < k1 := by have := y.isLt; omega
      have h1 : u ⟨x.val, hx⟩ = v ⟨y.val - f, hyk⟩ :=
        (catW_left h u v x hx).symm.trans (hxy.trans (catW_right h u v y hy' hyk))
      exact (Finset.disjoint_left.mp hd (mem_image_of_mem u (mem_univ ⟨x.val, hx⟩))
        (by rw [h1]; exact mem_image_of_mem v (mem_univ _))).elim
    · have hx' : f ≤ x.val := by omega
      have hxk : x.val - f < k1 := by have := x.isLt; omega
      have h1 : u ⟨y.val, hy⟩ = v ⟨x.val - f, hxk⟩ :=
        (catW_left h u v y hy).symm.trans (hxy.symm.trans (catW_right h u v x hx' hxk))
      exact (Finset.disjoint_left.mp hd (mem_image_of_mem u (mem_univ ⟨y.val, hy⟩))
        (by rw [h1]; exact mem_image_of_mem v (mem_univ _))).elim
    · have hx' : f ≤ x.val := by omega
      have hy' : f ≤ y.val := by omega
      have hxk : x.val - f < k1 := by have := x.isLt; omega
      have hyk : y.val - f < k1 := by have := y.isLt; omega
      have h1 : v ⟨x.val - f, hxk⟩ = v ⟨y.val - f, hyk⟩ :=
        (catW_right h u v x hx' hxk).symm.trans (hxy.trans (catW_right h u v y hy' hyk))
      have h2 := fin_mk_val hxk hyk (hv h1)
      exact Fin.ext (by omega)

theorem rowsIco_image_catW2 {f k1 k2 k : ℕ} (h : f + (k1 + k2) = k) (u : Fin f → ι) (v1 : Fin k1 → ι)
    (v2 : Fin k2 → ι) : (rowsIco k f (f + k1)).image (catW h u (Fin.append v1 v2)) = univ.image v1 := by
  ext x
  simp only [rowsIco, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
    have hlt : r.val - f < k1 + k2 := by have := r.isLt; omega
    have hc : r.val - f < k1 := by omega
    have h1 : catW h u (Fin.append v1 v2) r = Fin.append v1 v2 ⟨r.val - f, hlt⟩ :=
      catW_right_of h u (Fin.append v1 v2) r ⟨r.val - f, hlt⟩ (by show r.val = f + (r.val - f); omega)
    have h2 : Fin.append v1 v2 ⟨r.val - f, hlt⟩ = v1 ⟨r.val - f, hc⟩ :=
      append_left_val v1 v2 ⟨r.val - f, hlt⟩ hc
    exact ⟨⟨r.val - f, hc⟩, h2.symm.trans h1.symm⟩
  · rintro ⟨b, rfl⟩
    have hb := b.isLt
    have hk : f + b.val < k := by omega
    have hi : b.val < k1 + k2 := by omega
    have hc : catW h u (Fin.append v1 v2) ⟨f + b.val, hk⟩ = Fin.append v1 v2 ⟨b.val, hi⟩ :=
      catW_right_of h u (Fin.append v1 v2) ⟨f + b.val, hk⟩ ⟨b.val, hi⟩ rfl
    have hd : Fin.append v1 v2 ⟨b.val, hi⟩ = v1 b := append_left_val v1 v2 ⟨b.val, hi⟩ b.isLt
    exact ⟨⟨f + b.val, hk⟩, ⟨Nat.le_add_right f b.val, by show f + b.val < f + k1; omega⟩, hc.trans hd⟩

theorem rowsGe_image_catW2 {f k1 k2 k : ℕ} (h : f + (k1 + k2) = k) (u : Fin f → ι) (v1 : Fin k1 → ι)
    (v2 : Fin k2 → ι) : (rowsGe k (f + k1)).image (catW h u (Fin.append v1 v2)) = univ.image v2 := by
  ext x
  simp only [rowsGe, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨r, hr1, rfl⟩
    have hlt : r.val - f < k1 + k2 := by have := r.isLt; omega
    have hge : k1 ≤ r.val - f := by omega
    have hk2 : r.val - f - k1 < k2 := by have := r.isLt; omega
    have h1 : catW h u (Fin.append v1 v2) r = Fin.append v1 v2 ⟨r.val - f, hlt⟩ :=
      catW_right_of h u (Fin.append v1 v2) r ⟨r.val - f, hlt⟩ (by show r.val = f + (r.val - f); omega)
    have h2 : Fin.append v1 v2 ⟨r.val - f, hlt⟩ = v2 ⟨r.val - f - k1, hk2⟩ :=
      append_right_val v1 v2 ⟨r.val - f, hlt⟩ hge hk2
    exact ⟨⟨r.val - f - k1, hk2⟩, h2.symm.trans h1.symm⟩
  · rintro ⟨b, rfl⟩
    have hb := b.isLt
    have hk : f + k1 + b.val < k := by omega
    have hi : k1 + b.val < k1 + k2 := by omega
    have hc : catW h u (Fin.append v1 v2) ⟨f + k1 + b.val, hk⟩ = Fin.append v1 v2 ⟨k1 + b.val, hi⟩ :=
      catW_right_of h u (Fin.append v1 v2) ⟨f + k1 + b.val, hk⟩ ⟨k1 + b.val, hi⟩
        (by show f + k1 + b.val = f + (k1 + b.val); omega)
    have hd : Fin.append v1 v2 ⟨k1 + b.val, hi⟩ = v2 ⟨k1 + b.val - k1, by show k1 + b.val - k1 < k2; omega⟩ :=
      append_right_val v1 v2 ⟨k1 + b.val, hi⟩ (by show k1 ≤ k1 + b.val; omega) (by show k1 + b.val - k1 < k2; omega)
    have he : v2 ⟨k1 + b.val - k1, by show k1 + b.val - k1 < k2; omega⟩ = v2 b :=
      congrArg v2 (Fin.ext (show k1 + b.val - k1 = b.val by omega))
    exact ⟨⟨f + k1 + b.val, hk⟩, by show f + k1 ≤ f + k1 + b.val; omega, hc.trans (hd.trans he)⟩

theorem injective_append {k1 k2 : ℕ} (v1 : Fin k1 → ι) (v2 : Fin k2 → ι) :
    Function.Injective (Fin.append v1 v2) ↔
      Function.Injective v1 ∧ Function.Injective v2 ∧ Disjoint (univ.image v1) (univ.image v2) := by
  have := injective_catW (f := k1) (k1 := k2) (k := k1 + k2) rfl v1 v2
  rwa [catW_rfl] at this

theorem image_append {k1 k2 : ℕ} (v1 : Fin k1 → ι) (v2 : Fin k2 → ι) :
    univ.image (Fin.append v1 v2) = univ.image v1 ∪ univ.image v2 := by
  have := image_catW (f := k1) (k1 := k2) (k := k1 + k2) rfl v1 v2
  rwa [catW_rfl] at this

end GwExponent.Algebra
