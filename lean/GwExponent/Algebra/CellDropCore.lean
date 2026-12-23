-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDropTerm
import GwExponent.Algebra.CellDropCS

/-!
# The dropping lemma for data that read only the row block (package `CellDropCore`)

Source: CELL.md Thm 5.1 (one row block), the case without outside columns (`Y = ∅`), with arbitrary weights `s`.

`cell_drop_core`: `B` a row block with cells `cellSet B col c`; `I` a cell-rectangle partition of `B`; `g : → α` and the
weights `s a` read only `B`; for every `a` the leaf map `leaf a` is a cell-rectangle partition of `B` with at most `N₂`
values; every residual `1[g = a] - s a` has `InjBound … ρ`. Then for every real `μ`
  `tvFin (lawAug P I g leaf) (lawRes P I s leaf) ≤ (1/2) ρ |α| √(|Ι| N₂) (∏_{j∈B} (1 + μ_j²))^{1/2}`,  `P = prodLaw μ`.

Proof plan. Unfold `tvFin`, `Fintype.sum_prod_type`: for `t = (i, a, l)`,
`lawAug t - lawRes t = E_μ[1[(I, leaf a) = (i, l)] · cellResid g s a]` (`Finset.sum_sub_distrib`, `ite_and`, unfold).
For fixed `a`, terms with `l ∉ univ.image (leaf a)` vanish; on `S_a = univ ×ˢ univ.image (leaf a)` apply `cell_drop_term`
with `H = fun x => (I x, leaf a x)` (`cell_partition_pair`), `r = cellResid g s a` (reads only `B`), then `cell_drop_cs`
with `L = blockLR μ B`, `|S_a| ≤ |Ι| N₂` (`Finset.card_product`, `hN2`), `cell_expect_blockLR_sq`. Sum over `a`
(`Finset.sum_le_sum`, `Finset.sum_const`, `Finset.card_univ`), divide by 2. `Real.sqrt_le_sqrt`, `Nat.cast_le`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The difference of the two transcript laws at `(i, a, l)` is the expectation of the indicator of
`(I, leaf_a) = (i, l)` times the residual `1[g = a] - s a`. -/
private lemma cdc_diff {α Ι Lf : Type*} [DecidableEq α] [DecidableEq Ι] [DecidableEq Lf]
    (P : (ι → Bool) → ℝ) (I : (ι → Bool) → Ι) (g : (ι → Bool) → α) (s : α → (ι → Bool) → ℝ)
    (leaf : α → (ι → Bool) → Lf) (i : Ι) (a : α) (l : Lf) :
    lawAug P I g leaf (i, a, l) - lawRes P I s leaf (i, a, l) =
      expect P (fun x => (if (I x, leaf a x) = (i, l) then 1 else 0) * cellResid g s a x) := by
  unfold lawAug lawRes GwExponent.Streaming.expect cellResid
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : I x = i <;> by_cases h2 : g x = a <;> by_cases h3 : leaf a x = l <;>
    simp [h1, h2, h3, Prod.ext_iff] <;> try ring

/-- For a fixed value `a` of the resampled leaf, the absolute fibre terms over `(i, l)` are bounded by the
injective norm times the Cauchy-Schwarz sum over the atoms `(I, leaf_a)`. -/
private lemma cdc_fiber [Nonempty κ] (B : Finset ι) (col : ι → κ) {α Ι Lf : Type*} [Fintype α] [DecidableEq α]
    [Fintype Ι] [DecidableEq Ι] [Fintype Lf] [DecidableEq Lf]
    (I : (ι → Bool) → Ι) (hI : CellPartition B col I) (g : (ι → Bool) → α) (hg : CellDep B g)
    (leaf : α → (ι → Bool) → Lf) (hleaf : ∀ a, CellPartition B col (leaf a)) (N₂ : ℕ)
    (hN₂ : ∀ a, (univ.image (leaf a)).card ≤ N₂) (s : α → (ι → Bool) → ℝ) (hs : ∀ a, CellDep B (s a))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ a, InjBound B col (cellResid g s a) ρ) (μ : ι → ℝ) (a : α) :
    ∑ t : Ι × Lf, |expect (prodLaw μ) (fun x => (if (I x, leaf a x) = t then 1 else 0) * cellResid g s a x)| ≤
      ρ * (Real.sqrt ((Fintype.card Ι : ℝ) * N₂) * Real.sqrt (∏ j ∈ B, (1 + μ j ^ 2))) := by
  -- the residual reads only the row block
  have hr : CellDep B (cellResid g s a) := fun x y hxy => by
    unfold cellResid
    rw [hg x y hxy, hs a x y hxy]
  -- the atoms `(I, leaf_a)` lie in the finite set `S`
  set S : Finset (Ι × Lf) := (univ : Finset Ι) ×ˢ univ.image (leaf a) with hSdef
  have hS : ∀ x : ι → Bool, (I x, leaf a x) ∈ S := fun x =>
    mem_product.mpr ⟨mem_univ _, mem_image_of_mem _ (mem_univ x)⟩
  -- pointwise bound from the injective norm
  have hA : ∀ t : Ι × Lf, |expect (prodLaw μ) (fun x => (if (I x, leaf a x) = t then 1 else 0) * cellResid g s a x)| ≤
      ρ * Real.sqrt (expect nullLaw (fun x => blockLR μ B x ^ 2 * (if (I x, leaf a x) = t then 1 else 0))) :=
    fun t => cell_drop_term B col (fun x => (I x, leaf a x))
      (cell_partition_pair B col I (leaf a) hI (hleaf a)) (cellResid g s a) hr (hρ a) μ t
  -- Cauchy-Schwarz over the atoms, restricted to `S` (the other masses vanish)
  have hB : ∑ t : Ι × Lf, Real.sqrt (expect nullLaw (fun x => blockLR μ B x ^ 2 * (if (I x, leaf a x) = t then 1 else 0)))
      ≤ Real.sqrt ((Fintype.card Ι : ℝ) * N₂) * Real.sqrt (∏ j ∈ B, (1 + μ j ^ 2)) := by
    have hsub : ∑ t ∈ S, Real.sqrt (expect nullLaw (fun x => blockLR μ B x ^ 2 * (if (I x, leaf a x) = t then 1 else 0)))
        = ∑ t : Ι × Lf, Real.sqrt (expect nullLaw (fun x => blockLR μ B x ^ 2 * (if (I x, leaf a x) = t then 1 else 0))) := by
      refine Finset.sum_subset (subset_univ S) fun t _ ht => ?_
      have hzero : expect nullLaw (fun x => blockLR μ B x ^ 2 * (if (I x, leaf a x) = t then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : (I x, leaf a x) ≠ t := fun h => ht (by rw [← h]; exact hS x)
        dsimp only
        rw [if_neg hne, mul_zero, mul_zero]
      rw [hzero, Real.sqrt_zero]
    have hcs := cell_drop_cs (fun x => (I x, leaf a x)) S hS (blockLR μ B)
    have hcard : (S.card : ℝ) ≤ (Fintype.card Ι : ℝ) * N₂ := by
      have h : S.card ≤ Fintype.card Ι * N₂ := by
        rw [hSdef, card_product, card_univ]
        exact Nat.mul_le_mul_left _ (hN₂ a)
      exact_mod_cast h
    rw [← hsub]
    refine hcs.trans ?_
    rw [cell_expect_blockLR_sq]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard) (Real.sqrt_nonneg _)
  calc ∑ t : Ι × Lf, |expect (prodLaw μ) (fun x => (if (I x, leaf a x) = t then 1 else 0) * cellResid g s a x)|
      ≤ ∑ t : Ι × Lf, ρ * Real.sqrt (expect nullLaw (fun x => blockLR μ B x ^ 2 * (if (I x, leaf a x) = t then 1 else 0))) :=
        Finset.sum_le_sum fun t _ => hA t
    _ = ρ * ∑ t : Ι × Lf, Real.sqrt (expect nullLaw (fun x => blockLR μ B x ^ 2 * (if (I x, leaf a x) = t then 1 else 0))) :=
        Finset.mul_sum _ _ _ |>.symm
    _ ≤ ρ * (Real.sqrt ((Fintype.card Ι : ℝ) * N₂) * Real.sqrt (∏ j ∈ B, (1 + μ j ^ 2))) :=
        mul_le_mul_of_nonneg_left hB hρ0

theorem cell_drop_core [Nonempty κ] (B : Finset ι) (col : ι → κ) {α Ι Lf : Type*} [Fintype α] [DecidableEq α]
    [Fintype Ι] [DecidableEq Ι] [Fintype Lf] [DecidableEq Lf]
    (I : (ι → Bool) → Ι) (hI : CellPartition B col I) (g : (ι → Bool) → α) (hg : CellDep B g)
    (leaf : α → (ι → Bool) → Lf) (hleaf : ∀ a, CellPartition B col (leaf a)) (N₂ : ℕ)
    (hN₂ : ∀ a, (univ.image (leaf a)).card ≤ N₂) (s : α → (ι → Bool) → ℝ) (hs : ∀ a, CellDep B (s a))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ a, InjBound B col (cellResid g s a) ρ) (μ : ι → ℝ) :
    tvFin (lawAug (prodLaw μ) I g leaf) (lawRes (prodLaw μ) I s leaf) ≤
      1 / 2 * ρ * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * N₂) *
        Real.sqrt (∏ j ∈ B, (1 + μ j ^ 2)) := by
  -- the sum over the augmented transcripts splits into the fibres over the resampled leaf `a`
  have hsplit : ∑ t : Ι × α × Lf, |lawAug (prodLaw μ) I g leaf t - lawRes (prodLaw μ) I s leaf t| =
      ∑ a : α, ∑ t : Ι × Lf,
        |expect (prodLaw μ) (fun x => (if (I x, leaf a x) = t then 1 else 0) * cellResid g s a x)| := by
    calc ∑ t : Ι × α × Lf, |lawAug (prodLaw μ) I g leaf t - lawRes (prodLaw μ) I s leaf t|
        = ∑ i : Ι, ∑ a : α, ∑ l : Lf,
            |lawAug (prodLaw μ) I g leaf (i, a, l) - lawRes (prodLaw μ) I s leaf (i, a, l)| := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ a : α, ∑ i : Ι, ∑ l : Lf,
            |lawAug (prodLaw μ) I g leaf (i, a, l) - lawRes (prodLaw μ) I s leaf (i, a, l)| :=
          Finset.sum_comm
      _ = ∑ a : α, ∑ t : Ι × Lf,
            |lawAug (prodLaw μ) I g leaf (t.1, a, t.2) - lawRes (prodLaw μ) I s leaf (t.1, a, t.2)| := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Fintype.sum_prod_type]
      _ = ∑ a : α, ∑ t : Ι × Lf,
            |expect (prodLaw μ) (fun x => (if (I x, leaf a x) = t then 1 else 0) * cellResid g s a x)| := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
          rw [cdc_diff]
  have key : ∑ a : α, ∑ t : Ι × Lf,
      |expect (prodLaw μ) (fun x => (if (I x, leaf a x) = t then 1 else 0) * cellResid g s a x)| ≤
      ∑ _a : α, ρ * (Real.sqrt ((Fintype.card Ι : ℝ) * N₂) * Real.sqrt (∏ j ∈ B, (1 + μ j ^ 2))) :=
    Finset.sum_le_sum fun a _ => cdc_fiber B col I hI g hg leaf hleaf N₂ hN₂ s hs hρ0 hρ μ a
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  unfold tvFin
  rw [hsplit]
  calc (∑ a : α, ∑ t : Ι × Lf,
        |expect (prodLaw μ) (fun x => (if (I x, leaf a x) = t then 1 else 0) * cellResid g s a x)|) / 2
      ≤ (↑(Fintype.card α) * (ρ * (Real.sqrt ((Fintype.card Ι : ℝ) * N₂) *
          Real.sqrt (∏ j ∈ B, (1 + μ j ^ 2))))) / 2 := by gcongr
    _ = 1 / 2 * ρ * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * N₂) *
        Real.sqrt (∏ j ∈ B, (1 + μ j ^ 2)) := by ring

end GwExponent.Algebra
