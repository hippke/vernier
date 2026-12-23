-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenPatch

/-!
# Membership facts for tensor spans (package `TenSpanMem`)

Let `r0 ∉ s`, the classes `C` pairwise disjoint on `insert r0 s`, and every element of `W r` depend only on `C r`
(`RowDep`). For `Φ ∈ tenSpan (insert r0 s) W`:
* `tSlice_mem`: every slice `z ↦ Φ (patch (C r0) z x)` lies in the row space `W r0`;
* `pE_mem`: the partial expectation `pE (C r0) y Φ` over row `r0` lies in `tenSpan s W` (any real `y`).
Also: `tenSpan_empty_const` (a tensor piece with no rows is a constant) and `one_mem_tenSpan` (`1` is a tensor piece
when every row space contains the constants).
Source: DETQ.md sect. 1, proof of Thm T (b), step "for a product Φ = ∏ ψ_r … by linearity this holds for all Φ".

Proof plan.
* Common step for a product `Φ = ∏_{r ∈ insert r0 s} ψ_r` (`ψ_r ∈ W r`): `Finset.prod_insert hr0` gives
  `Φ x = ψ_{r0} x * ∏_{r ∈ s} ψ_r x`. `a := ψ_{r0}` is `DepOn (C r0)` (`hdep r0`), and `b := ∏_{r ∈ s} ψ_r` is
  `DepOn (s.biUnion C)` (`depOn_prod`, ProdKProd) hence `DepOn (C r0)ᶜ` (`depOn_mono`; `s.biUnion C ⊆ (C r0)ᶜ` from the
  pairwise disjointness on `insert r0 s`, `Finset.disjoint_left`, `r ≠ r0` since `r0 ∉ s`).
* `tSlice_mem`: by `Submodule.span_induction` on `hΦ` (for fixed `x`; the predicate is `tSlice (C r0) Φ x ∈ W r0`).
  Generators: `tSlice_mul_depOn` gives `b x • ψ_{r0}`, `Submodule.smul_mem`. Zero, sums, scalars: `tSlice` is
  pointwise (`rfl`-level: `tSlice B (f + g) x = tSlice B f x + tSlice B g x`, likewise for `•`, `0`),
  `Submodule.add_mem`, `Submodule.smul_mem`, `Submodule.zero_mem`.
* `pE_mem`: `Submodule.span_induction`. Generators: `pE_mul_depOn` gives `mlExt ψ_{r0} y • ∏_{r ∈ s} ψ_r`, and
  `∏_{r ∈ s} ψ_r ∈ tenProds s W` (same `ψ`, restricted hypotheses), `Submodule.subset_span`, `Submodule.smul_mem`.
  Zero, sums, scalars: `pE_zero`, `pE_add`, `pE_smul`.
* `tenSpan_empty_const`: `Submodule.span_induction`; generators are `fun x => ∏_{r ∈ ∅} ψ_r x = fun _ => 1`
  (`Finset.prod_empty`), constants are closed under `0`, `+`, `•` (witnesses `0`, `c + c'`, `a * c`; `funext; simp`).
* `one_mem_tenSpan`: `Submodule.subset_span` with `ψ r = fun _ => 1` (`hone`) and `Finset.prod_const_one`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]

/-- Slicing is additive in the function (pointwise in the frozen point `x`). -/
private theorem tSlice_add_aux (B : Finset ι) (f g : (ι → Bool) → ℝ) (x : ι → Bool) :
    tSlice B (f + g) x = tSlice B f x + tSlice B g x := by
  funext z
  rfl

/-- Slicing commutes with scalar multiplication. -/
private theorem tSlice_smul_aux (B : Finset ι) (a : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    tSlice B (a • f) x = a • tSlice B f x := by
  funext z
  rfl

/-- The zero function slices to zero. -/
private theorem tSlice_zero_aux (B : Finset ι) (x : ι → Bool) :
    tSlice B (0 : (ι → Bool) → ℝ) x = 0 := by
  funext z
  rfl

theorem tenSpan_empty_const (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) {Φ : (ι → Bool) → ℝ}
    (hΦ : Φ ∈ tenSpan (∅ : Finset κ) W) : ∃ c : ℝ, Φ = fun _ => c := by
  induction hΦ using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨ψ, _, rfl⟩ := hf
    exact ⟨1, by funext x; simp⟩
  | zero => exact ⟨0, rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨c', rfl⟩ := hg
    exact ⟨c + c', by funext x; simp⟩
  | smul a f _ hf =>
    obtain ⟨c, rfl⟩ := hf
    exact ⟨a * c, by funext x; simp⟩

theorem one_mem_tenSpan (s : Finset κ) (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) (hone : ConstIn s W) :
    (fun _ : ι → Bool => (1 : ℝ)) ∈ tenSpan s W := by
  refine Submodule.subset_span ⟨fun _ => (fun _ : ι → Bool => (1 : ℝ)), fun r hr => hone r hr, ?_⟩
  funext x
  simp

theorem tSlice_mem {s : Finset κ} {r0 : κ} (hr0 : r0 ∉ s) (C : κ → Finset ι)
    (hdisj : ((insert r0 s : Finset κ) : Set κ).PairwiseDisjoint C) (W : κ → Submodule ℝ ((ι → Bool) → ℝ))
    (hdep : RowDep (insert r0 s) C W) {Φ : (ι → Bool) → ℝ} (hΦ : Φ ∈ tenSpan (insert r0 s) W)
    (x : ι → Bool) : tSlice (C r0) Φ x ∈ W r0 := by
  revert x
  induction hΦ using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨ψ, hψ, rfl⟩ := hf
    intro x
    -- the row factor and the product of the other rows
    have ha : DepOn (C r0) (ψ r0) :=
      hdep r0 (Finset.mem_insert_self r0 s) (ψ r0) (hψ r0 (Finset.mem_insert_self r0 s))
    have hg : ∀ t ∈ s, DepOn (C t) (ψ t) := fun t ht =>
      hdep t (Finset.mem_insert_of_mem ht) (ψ t) (hψ t (Finset.mem_insert_of_mem ht))
    have hsub : s.biUnion C ⊆ (C r0)ᶜ := by
      intro i hi
      obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.1 hi
      rw [Finset.mem_compl]
      intro hir0
      have hne : t ≠ r0 := by
        rintro rfl
        exact hr0 ht
      have hd : Disjoint (C t) (C r0) :=
        hdisj (Finset.mem_coe.2 (Finset.mem_insert_of_mem ht)) (Finset.mem_coe.2 (Finset.mem_insert_self r0 s)) hne
      exact Finset.disjoint_left.1 hd hit hir0
    have hb : DepOn (C r0)ᶜ (fun x => ∏ r ∈ s, ψ r x) :=
      depOn_mono hsub (depOn_prod s C ψ hg)
    have hfun : (fun x => ∏ r ∈ insert r0 s, ψ r x) = fun x => ψ r0 x * ∏ r ∈ s, ψ r x :=
      funext fun x => Finset.prod_insert hr0
    rw [hfun, tSlice_mul_depOn ha hb x]
    exact Submodule.smul_mem _ _ (hψ r0 (Finset.mem_insert_self r0 s))
  | zero =>
    intro x
    rw [tSlice_zero_aux]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    intro x
    rw [tSlice_add_aux]
    exact Submodule.add_mem _ (hf x) (hg x)
  | smul a f _ hf =>
    intro x
    rw [tSlice_smul_aux]
    exact Submodule.smul_mem _ _ (hf x)

theorem pE_mem {s : Finset κ} {r0 : κ} (hr0 : r0 ∉ s) (C : κ → Finset ι)
    (hdisj : ((insert r0 s : Finset κ) : Set κ).PairwiseDisjoint C) (W : κ → Submodule ℝ ((ι → Bool) → ℝ))
    (hdep : RowDep (insert r0 s) C W) {Φ : (ι → Bool) → ℝ} (hΦ : Φ ∈ tenSpan (insert r0 s) W)
    (y : ι → ℝ) : pE (C r0) y Φ ∈ tenSpan s W := by
  induction hΦ using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨ψ, hψ, rfl⟩ := hf
    have ha : DepOn (C r0) (ψ r0) :=
      hdep r0 (Finset.mem_insert_self r0 s) (ψ r0) (hψ r0 (Finset.mem_insert_self r0 s))
    have hg : ∀ t ∈ s, DepOn (C t) (ψ t) := fun t ht =>
      hdep t (Finset.mem_insert_of_mem ht) (ψ t) (hψ t (Finset.mem_insert_of_mem ht))
    have hsub : s.biUnion C ⊆ (C r0)ᶜ := by
      intro i hi
      obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.1 hi
      rw [Finset.mem_compl]
      intro hir0
      have hne : t ≠ r0 := by
        rintro rfl
        exact hr0 ht
      have hd : Disjoint (C t) (C r0) :=
        hdisj (Finset.mem_coe.2 (Finset.mem_insert_of_mem ht)) (Finset.mem_coe.2 (Finset.mem_insert_self r0 s)) hne
      exact Finset.disjoint_left.1 hd hit hir0
    have hb : DepOn (C r0)ᶜ (fun x => ∏ r ∈ s, ψ r x) :=
      depOn_mono hsub (depOn_prod s C ψ hg)
    have hfun : (fun x => ∏ r ∈ insert r0 s, ψ r x) = fun x => ψ r0 x * ∏ r ∈ s, ψ r x :=
      funext fun x => Finset.prod_insert hr0
    rw [hfun, pE_mul_depOn ha hb y]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨ψ, fun r hr => hψ r (Finset.mem_insert_of_mem hr), rfl⟩)
  | zero =>
    rw [pE_zero]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    rw [pE_add]
    exact Submodule.add_mem _ hf hg
  | smul a f _ hf =>
    rw [pE_smul]
    exact Submodule.smul_mem _ _ hf

end GwExponent.Algebra
