-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmDefs

/-!
# CmFarCut: the quarter far region is covered by the eight slabs and the three tails (package)

Plan. For `y ∈ cmQ`: if `y 2 > 32` then `y ∈ cmTailCSet`; else if `y 1 > 112` then `y ∈ cmTailBSet`; else if
`|y 0| > 336` then `y ∈ cmTailASet`; else `y ∈ cmSlab k` with `k = min 7 ⌊y 2 / 4⌋₊` (`Nat.floor`, cases).
Then `lintegral_mono_set`, `lintegral_union_le` (or `lintegral_biUnion_le`/`measure_biUnion_finset_le`-type sums over
`Finset.range 8`). Statement with `cmFar ∩` kept on the slabs (the slab leaves are stated on `cmFar ∩ cmSlab k`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Lower-level helper: the integral over a finite union is at most the sum of the integrals. -/
private theorem cm_lint_biUnion_range_le (f : Θ → ℝ≥0∞) (s : ℕ → Set Θ) (N : ℕ) :
    ∫⁻ y in ⋃ k ∈ Finset.range N, s k, f y ≤ ∑ k ∈ Finset.range N, ∫⁻ y in s k, f y := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc ∫⁻ y in ⋃ k ∈ Finset.range (N + 1), s k, f y
        ≤ (∫⁻ y in s N, f y) + ∫⁻ y in ⋃ k ∈ Finset.range N, s k, f y := by
          rw [Finset.range_add_one, Finset.set_biUnion_insert]
          exact lintegral_union_le (μ := volume) _ _ _
      _ ≤ (∫⁻ y in s N, f y) + ∑ k ∈ Finset.range N, ∫⁻ y in s k, f y := add_le_add (le_refl _) ih
      _ = ∑ k ∈ Finset.range (N + 1), ∫⁻ y in s k, f y := by
          rw [Finset.sum_range_succ]
          exact add_comm _ _

/-- Membership in a slab from the coordinate bounds. -/
private theorem cm_mem_slab (k : ℕ) (y : Θ) (h0 : |y 0| ≤ cmAM) (h1 : 0 ≤ y 1 ∧ y 1 ≤ cmBM)
    (h2 : 4 * (k : ℝ) ≤ y 2 ∧ y 2 ≤ 4 * (k : ℝ) + 4) : y ∈ cmSlab k := by
  have ha := abs_le.mp h0
  unfold cmSlab cmBox
  intro i
  fin_cases i
  · exact ⟨by norm_num [cmAM] at *; linarith [ha.1], by norm_num [cmAM] at *; linarith [ha.2]⟩
  · exact ⟨by norm_num; exact h1.1, by norm_num; exact h1.2⟩
  · exact ⟨by norm_num; exact h2.1, by norm_num; exact h2.2⟩

/-- Every height `t ∈ [0, 32]` lies in one of the eight slabs `[4k, 4k+4]`, `k < 8`. -/
private theorem cm_slab_index (t : ℝ) (h0 : 0 ≤ t) (h32 : t ≤ 32) :
    ∃ k : ℕ, k < 8 ∧ 4 * (k : ℝ) ≤ t ∧ t ≤ 4 * (k : ℝ) + 4 := by
  by_cases hk : ⌊t / 4⌋₊ < 8
  · refine ⟨⌊t / 4⌋₊, hk, ?_, ?_⟩
    · have := Nat.floor_le (show 0 ≤ t / 4 by linarith)
      linarith
    · have := Nat.lt_floor_add_one (t / 4)
      linarith
  · refine ⟨7, by norm_num, ?_, ?_⟩
    · have h8 : 8 ≤ ⌊t / 4⌋₊ := by omega
      have := (Nat.le_floor_iff (show 0 ≤ t / 4 by linarith)).mp h8
      push_cast at this ⊢
      linarith
    · norm_num
      linarith

theorem cm_far_cut (n : ℕ) :
    ∫⁻ y in cmFar ∩ cmQ, cmF n y ≤
      (∑ k ∈ Finset.range 8, ∫⁻ y in cmFar ∩ cmSlab k, cmF n y) +
        (∫⁻ y in cmTailCSet, cmF n y) + (∫⁻ y in cmTailBSet, cmF n y) + ∫⁻ y in cmTailASet, cmF n y := by
  have hsub : cmFar ∩ cmQ ⊆
      (⋃ k ∈ Finset.range 8, cmFar ∩ cmSlab k) ∪ cmTailCSet ∪ cmTailBSet ∪ cmTailASet := by
    rintro y ⟨hF, hQ0, hQ1⟩
    by_cases h2 : cmCM < y 2
    · exact Or.inl (Or.inl (Or.inr ⟨hQ0, h2⟩))
    by_cases h1 : cmBM < y 1
    · exact Or.inl (Or.inr ⟨h1, hQ1, not_lt.mp h2⟩)
    by_cases hA : cmAM < |y 0|
    · exact Or.inr ⟨hA, hQ0, not_lt.mp h1, hQ1, not_lt.mp h2⟩
    · obtain ⟨k, hk, hk1, hk2⟩ := cm_slab_index (y 2) hQ1 (not_lt.mp h2)
      refine Or.inl (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, ⟨hF, ?_⟩⟩)))
      exact cm_mem_slab k y (not_lt.mp hA) ⟨hQ0, not_lt.mp h1⟩ ⟨hk1, hk2⟩
  have h1 := lintegral_union_le (μ := volume) (cmF n) ((⋃ k ∈ Finset.range 8, cmFar ∩ cmSlab k) ∪ cmTailCSet) cmTailBSet
  have h2 := lintegral_union_le (μ := volume) (cmF n) (⋃ k ∈ Finset.range 8, cmFar ∩ cmSlab k) cmTailCSet
  have h3 := lintegral_union_le (μ := volume) (cmF n)
    ((⋃ k ∈ Finset.range 8, cmFar ∩ cmSlab k) ∪ cmTailCSet ∪ cmTailBSet) cmTailASet
  have h4 := cm_lint_biUnion_range_le (cmF n) (fun k => cmFar ∩ cmSlab k) 8
  refine (lintegral_mono_set hsub).trans (h3.trans ?_)
  refine add_le_add ?_ le_rfl
  refine h1.trans (add_le_add ?_ le_rfl)
  exact h2.trans (add_le_add h4 le_rfl)

end GwPaper.Cr
