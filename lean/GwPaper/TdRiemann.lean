-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdDefs

/-!
# TdRiemann: left Riemann sums of a nondecreasing function bound its integral from below

For `h : ℝ → ℝ≥0∞` nondecreasing on `[0,1]` (no measurability needed) and `nc ≥ 1`:
`Σ_{i<nc} h(i/nc)/nc ≤ ∫_{[0,1]} h`.
* `td_ico_vol`: `volume [i/nc, (i+1)/nc) = nc⁻¹`;
* `td_left_riemann_le`: the statement of `td_left_riemann` (`TdMain`).

Proof plan.
* `td_ico_vol`: `Real.volume_Ico`; `((i+1)/nc - i/nc) = 1/nc` (`field_simp`, `ring`; `(nc : ℝ) ≠ 0` from `hn`);
  `ENNReal.ofReal_div_of_pos`/`ENNReal.ofReal_inv_of_pos` and `ENNReal.ofReal_natCast` (`ofReal (1/nc) = (nc)⁻¹`).
* `td_left_riemann_le` (route checked in a scratch file, the two `sorry`-leaves below are elementary):
  `hnc : (0:ℝ) < nc`; `set A : ℕ → Set ℝ := fun i => Set.Ico (i/nc) ((i+1)/nc)`.
  - `hdisj : Set.PairwiseDisjoint ↑(range nc) A`: for `i ≠ j`, wlog `i < j`, `(i+1)/nc ≤ j/nc`
    (`div_le_div_of_nonneg_right`, `Nat.cast_le`), `Set.Ico_disjoint_Ico.2` (`min a₂ b₂ ≤ max a₁ b₁`) — leaf 1.
  - `hsub : (⋃ i ∈ range nc, A i) ⊆ Set.Icc 0 1` (`Set.mem_iUnion`, `div_le_one hnc`).
  - `calc Σ h(i/nc)/nc ≤ Σ_i ∫⁻ c in A i, h c` (`Finset.sum_le_sum`; per `i`:
      `rw [div_eq_mul_inv, ← td_ico_vol nc hn i, ← setLIntegral_const]`,
      `lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ico fun y hy => _)`, and the leaf 2
      `h (i/nc) ≤ h y` by `hmono` with `i/nc ∈ Icc 0 1`, `y ∈ Icc 0 1`, `i/nc ≤ y` (`hy.1`))
    `_ = ∫⁻ c in ⋃ i ∈ range nc, A i, h c := (lintegral_biUnion_finset hdisj (fun i _ => measurableSet_Ico) h).symm`
    `_ ≤ _ := lintegral_mono_set hsub`.
  No measurability of `h` is needed anywhere (`lintegral_mono_ae`, `lintegral_biUnion_finset`, `lintegral_mono_set`).
-/

open MeasureTheory Real Finset
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_ico_vol (nc : ℕ) (hn : 1 ≤ nc) (i : ℕ) :
    volume (Set.Ico ((i : ℝ) / nc) (((i : ℝ) + 1) / nc)) = (nc : ℝ≥0∞)⁻¹ := by
  have hnc : (0 : ℝ) < nc := Nat.cast_pos.mpr (by omega)
  have hlen : ((i : ℝ) + 1) / nc - (i : ℝ) / nc = 1 / nc := by
    rw [← sub_div]
    congr 1
    ring
  rw [Real.volume_Ico, hlen, ENNReal.ofReal_div_of_pos hnc, ENNReal.ofReal_one,
    ENNReal.ofReal_natCast, one_div]

theorem td_left_riemann_le (h : ℝ → ℝ≥0∞) (hmono : MonotoneOn h (Set.Icc 0 1)) (nc : ℕ) (hn : 1 ≤ nc) :
    ∑ i ∈ range nc, h ((i : ℝ) / nc) / nc ≤ ∫⁻ c in Set.Icc (0 : ℝ) 1, h c := by
  have hnc : (0 : ℝ) < nc := Nat.cast_pos.mpr (by omega)
  -- the i-th cell lies in [0, 1] for i < nc
  have hA_sub : ∀ i : ℕ, i < nc →
      Set.Ico ((i : ℝ) / nc) (((i : ℝ) + 1) / nc) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro i hi y hy
    have hi1 : i + 1 ≤ nc := hi
    have hi1' : (i : ℝ) + 1 ≤ nc := by exact_mod_cast hi1
    have hdiv : ((i : ℝ) + 1) / nc ≤ 1 := (div_le_one hnc).mpr hi1'
    exact ⟨le_trans (div_nonneg (Nat.cast_nonneg i) hnc.le) hy.1,
      le_trans hy.2.le hdiv⟩
  -- the cells are pairwise disjoint
  have key : ∀ i j : ℕ, i < j →
      Disjoint (Set.Ico ((i : ℝ) / nc) (((i : ℝ) + 1) / nc))
        (Set.Ico ((j : ℝ) / nc) (((j : ℝ) + 1) / nc)) := by
    intro i j hlt
    have hij : i + 1 ≤ j := hlt
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hle : ((i : ℝ) + 1) / nc ≤ (j : ℝ) / nc := div_le_div_of_nonneg_right hij' hnc.le
    rw [Set.Ico_disjoint_Ico]
    exact le_trans (min_le_left _ _) (le_trans hle (le_max_right _ _))
  have hdisj : Set.PairwiseDisjoint ↑(range nc)
      (fun i : ℕ => Set.Ico ((i : ℝ) / nc) (((i : ℝ) + 1) / nc)) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact key i j h1
    · exact (key j i h1).symm
  have hsub : (⋃ i ∈ range nc, Set.Ico ((i : ℝ) / nc) (((i : ℝ) + 1) / nc)) ⊆
      Set.Icc (0 : ℝ) 1 := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 hy
    exact hA_sub i (Finset.mem_range.1 hi) hyi
  calc ∑ i ∈ range nc, h ((i : ℝ) / nc) / nc
      ≤ ∑ i ∈ range nc, ∫⁻ c in Set.Ico ((i : ℝ) / nc) (((i : ℝ) + 1) / nc), h c := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i < nc := Finset.mem_range.mp hi
        have hvol := td_ico_vol nc hn i
        have hcell : h ((i : ℝ) / nc) / nc
            = ∫⁻ _ in Set.Ico ((i : ℝ) / nc) (((i : ℝ) + 1) / nc), h ((i : ℝ) / nc) := by
          rw [setLIntegral_const, hvol, div_eq_mul_inv]
        rw [hcell]
        have hi_mem : (i : ℝ) / nc ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (Nat.cast_nonneg i) hnc.le,
            (div_le_one hnc).mpr (by exact_mod_cast hi'.le)⟩
        refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ico fun y hy => ?_)
        exact hmono hi_mem (hA_sub i hi' hy) hy.1
    _ = ∫⁻ c in ⋃ i ∈ range nc, Set.Ico ((i : ℝ) / nc) (((i : ℝ) + 1) / nc), h c :=
        (lintegral_biUnion_finset hdisj (fun i _ => measurableSet_Ico) h).symm
    _ ≤ ∫⁻ c in Set.Icc (0 : ℝ) 1, h c := lintegral_mono_set hsub

end GwPaper.Ct
