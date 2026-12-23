-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrDefs

/-!
# Colour transversals of intervals and the halving rule (package `FrCpTransv`)

Source: BLOCKSYS.md sect. 3, Prop 3 (b) proof: on a colour transversal of an interval `T` the rule splits `T` into
its `⌈k/2⌉` smallest colours and the rest; "On colour transversals of a colour set T the coordinate projection acts
colourwise".

Statements (`mid = lo + ⌈(hi - lo)/2⌉ = lo + (hi - lo + 1)/2`).
* `transv_injOn`: a transversal has `col` injective on it.
* `cp_transv_rule`: `IsTransv col lo hi M`, `16 ≤ hi - lo` ⇒ `cpFirst col M = M.filter (col · < mid)`, `cpFirst col M`
  is a transversal of `[lo, mid)`, `M \ cpFirst col M` a transversal of `[mid, hi)`, and
  `cpRule col δ0 M = ⟨∅, cpFirst col M, M \ cpFirst col M⟩` (the halving branch: both parts have `≥ 8` letters).
* `cp_transv_union`: transversals `A` of `[lo, mid)` and `B` of `[mid, hi)` (`lo ≤ mid ≤ hi`) are disjoint, `A ∪ B`
  is a transversal of `[lo, hi)`, and `(A ∪ B).filter (col · < mid) = A`.

Proof plan.
* `transv_injOn`: `Finset.card_image_iff.1` with `(S.image col).card = (Ico lo hi).card = hi - lo = S.card`
  (`Nat.card_Ico`).
* `cp_transv_rule`: `cpLo col M = lo`: the image `col '' M = ↑(Ico lo hi)` (`Finset.coe_image`), its `sInf` is `lo`
  (`le_antisymm` with `Nat.sInf_le` at the element `lo` (nonempty, `lo < hi`) and `le_csInf` with `Finset.mem_Ico`).
  `M.card = hi - lo` (first conjunct), so the threshold is `mid`. Transversal of `[lo, mid)`: `image col` of the filter
  is `(Ico lo hi).filter (· < mid) = Ico lo mid` (`Finset.image_filter`, `Finset.ext`, `omega`) and its card equals
  the card of its image (injectivity, `card_image_of_injOn`); similarly for `M \ cpFirst = M.filter (¬ col · < mid)`
  (`Finset.filter_not`, `Finset.sdiff_eq_filter`). Sizes `mid - lo = ⌈k/2⌉ ≥ 8` and `hi - mid = ⌊k/2⌋ ≥ 8` for
  `k ≥ 16` (`omega`), so `unfold cpRule; rw [if_pos]`.
* `cp_transv_union`: disjoint because colours differ (`Finset.disjoint_left`, `Finset.mem_Ico` on the images);
  card of union `card_union_of_disjoint`; image of union `image_union` and `Finset.Ico_union_Ico_eq_Ico`; filter of the
  union `filter_union`, `filter_true_of_mem` on `A`, `filter_false_of_mem` on `B`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem transv_injOn {col : ι → ℕ} {lo hi : ℕ} {S : Finset ι} (h : IsTransv col lo hi S) :
    Set.InjOn col (S : Set ι) := by
  have hc : (S.image col).card = S.card := by
    rw [h.2, Nat.card_Ico, h.1]
  exact Finset.card_image_iff.1 hc

/-- A finset whose colour image is exactly `Ico lo hi` on an injective set is a transversal of `[lo, hi)`. -/
private lemma transv_of_image {col : ι → ℕ} {lo hi : ℕ} {S : Finset ι} (hinj : Set.InjOn col (S : Set ι))
    (hS : S.image col = Ico lo hi) : IsTransv col lo hi S := by
  refine ⟨?_, hS⟩
  rw [← Finset.card_image_of_injOn hinj, hS, Nat.card_Ico]

/-- The colour set of a transversal of `[lo, hi)` with `lo < hi` has least element `lo`. -/
private lemma cpLo_of_transv {col : ι → ℕ} {lo hi : ℕ} {M : Finset ι} (hM : IsTransv col lo hi M)
    (hk : lo < hi) : cpLo col M = lo := by
  have himg : col '' (M : Set ι) = Set.Ico lo hi := by
    rw [← Finset.coe_image, hM.2, Finset.coe_Ico]
  unfold cpLo
  rw [himg]
  exact IsLeast.csInf_eq ⟨Set.left_mem_Ico.2 hk, fun a ha => ha.1⟩

/-- The letters of a transversal of `[lo, hi)` with colour `< mid` form a transversal of `[lo, mid)`. -/
private lemma transv_filter_lt {col : ι → ℕ} {lo hi mid : ℕ} {M : Finset ι} (hM : IsTransv col lo hi M)
    (h2 : mid ≤ hi) : IsTransv col lo mid (M.filter (fun i => col i < mid)) := by
  have himg : (M.filter (fun i => col i < mid)).image col = Ico lo mid := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨i, ⟨hiM, hlt⟩, rfl⟩
      have hm : col i ∈ M.image col := Finset.mem_image_of_mem col hiM
      rw [hM.2, Finset.mem_Ico] at hm
      exact ⟨hm.1, hlt⟩
    · rintro ⟨hx1, hx2⟩
      have hx : x ∈ M.image col := by
        rw [hM.2, Finset.mem_Ico]
        exact ⟨hx1, by omega⟩
      obtain ⟨i, hiM, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨i, ⟨hiM, hx2⟩, rfl⟩
  exact transv_of_image ((transv_injOn hM).mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) himg

/-- The letters of a transversal of `[lo, hi)` with colour `≥ mid` form a transversal of `[mid, hi)`. -/
private lemma transv_filter_ge {col : ι → ℕ} {lo hi mid : ℕ} {M : Finset ι} (hM : IsTransv col lo hi M)
    (h1 : lo ≤ mid) : IsTransv col mid hi (M.filter (fun i => ¬ col i < mid)) := by
  have himg : (M.filter (fun i => ¬ col i < mid)).image col = Ico mid hi := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨i, ⟨hiM, hge⟩, rfl⟩
      have hm : col i ∈ M.image col := Finset.mem_image_of_mem col hiM
      rw [hM.2, Finset.mem_Ico] at hm
      exact ⟨by omega, hm.2⟩
    · rintro ⟨hx1, hx2⟩
      have hx : x ∈ M.image col := by
        rw [hM.2, Finset.mem_Ico]
        exact ⟨by omega, hx2⟩
      obtain ⟨i, hiM, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨i, ⟨hiM, by omega⟩, rfl⟩
  exact transv_of_image ((transv_injOn hM).mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) himg

theorem cp_transv_rule (col : ι → ℕ) (δ0 : Finset ι → SrDatum ι) {lo hi : ℕ} {M : Finset ι}
    (hM : IsTransv col lo hi M) (hk : 16 ≤ hi - lo) :
    cpFirst col M = M.filter (fun i => col i < lo + (hi - lo + 1) / 2) ∧
      IsTransv col lo (lo + (hi - lo + 1) / 2) (cpFirst col M) ∧
      IsTransv col (lo + (hi - lo + 1) / 2) hi (M \ cpFirst col M) ∧
      cpRule col δ0 M = ⟨∅, cpFirst col M, M \ cpFirst col M⟩ := by
  obtain ⟨mid, hmid⟩ : ∃ mid, mid = lo + (hi - lo + 1) / 2 := ⟨_, rfl⟩
  rw [← hmid]
  have hcard : M.card = hi - lo := hM.1
  have hlo : cpLo col M = lo := cpLo_of_transv hM (by omega)
  have hfirst : cpFirst col M = M.filter (fun i => col i < mid) := by
    unfold cpFirst
    rw [hlo, hcard, hmid]
  have hsdiff : M \ cpFirst col M = M.filter (fun i => ¬ col i < mid) := by
    rw [hfirst, Finset.filter_not]
  have hF : IsTransv col lo mid (cpFirst col M) := by
    rw [hfirst]
    exact transv_filter_lt hM (by omega)
  have hG : IsTransv col mid hi (M \ cpFirst col M) := by
    rw [hsdiff]
    exact transv_filter_ge hM (by omega)
  have hsz : 8 ≤ (cpFirst col M).card ∧ 8 ≤ (M \ cpFirst col M).card := by
    rw [hF.1, hG.1]
    omega
  have hrule : cpRule col δ0 M = ⟨∅, cpFirst col M, M \ cpFirst col M⟩ := by
    unfold cpRule
    rw [if_pos hsz]
  exact ⟨hfirst, hF, hG, hrule⟩

theorem cp_transv_union {col : ι → ℕ} {lo mid hi : ℕ} {A B : Finset ι} (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (hA : IsTransv col lo mid A) (hB : IsTransv col mid hi B) :
    Disjoint A B ∧ IsTransv col lo hi (A ∪ B) ∧ (A ∪ B).filter (fun i => col i < mid) = A := by
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have h1' : col i ∈ Ico lo mid := by
      rw [← hA.2]
      exact Finset.mem_image_of_mem col hiA
    have h2' : col i ∈ Ico mid hi := by
      rw [← hB.2]
      exact Finset.mem_image_of_mem col hiB
    rw [Finset.mem_Ico] at h1' h2'
    omega
  have hAB : IsTransv col lo hi (A ∪ B) := by
    refine ⟨?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hA.1, hB.1]
      omega
    · rw [Finset.image_union, hA.2, hB.2, Finset.Ico_union_Ico_eq_Ico h1 h2]
  have hfilt : (A ∪ B).filter (fun i => col i < mid) = A := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hm, hlt⟩
      rcases hm with hm | hm
      · exact hm
      · have hc : col i ∈ Ico mid hi := by
          rw [← hB.2]
          exact Finset.mem_image_of_mem col hm
        rw [Finset.mem_Ico] at hc
        omega
    · intro hiA
      refine ⟨Or.inl hiA, ?_⟩
      have hc : col i ∈ Ico lo mid := by
        rw [← hA.2]
        exact Finset.mem_image_of_mem col hiA
      rw [Finset.mem_Ico] at hc
      exact hc.2
  exact ⟨hdisj, hAB, hfilt⟩

end GwExponent.Algebra
