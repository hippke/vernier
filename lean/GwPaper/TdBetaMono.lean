-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdMissMono
import GwPaper.TdBccW

/-!
# TdBetaMono: the certified stage miss `betaLat` is nonnegative and decreases in `c = |cos ι| ∈ [0,1]`

`betaLat n d x L D c amp μ σ = Σ_{j<n} bccW n j · ncCdf d (lamStage L D c · retCos2 (latMis amp μ σ ((j+1)/n))) x`.
* `td_lamStage_monoOn`: `c ↦ lamStage L D c` is nondecreasing on `[0,1]` (`L ≥ 0`);
* `td_betaLat_nonneg`: `0 ≤ betaLat ...` (`x, L ≥ 0`);
* `td_betaLat_antitoneOn`: the statement of `td_betaLat_antitone` (`TdMain`).

Proof plan.
* `td_lamStage_monoOn`: `intro a ha b hb hab; unfold lamStage`; `GwQ1.gOrient_monotoneOn ha.1 hb.1 hab`
  (`Set.mem_Ici`); `div_le_div_of_nonneg_right _ (sq_nonneg D)`, `mul_le_mul_of_nonneg_right _ hL`,
  `mul_le_mul_of_nonneg_left _ (by norm_num)`.
* `td_betaLat_nonneg`: `Finset.sum_nonneg`; `mul_nonneg (td_bccW_nonneg n j) (td_ncCdf_bounds _ _ _ h0 hx).1` with
  `h0 = mul_nonneg (td_lamStage_nonneg L D c hL) (ta_retCos2_mem _).1`.
* `td_betaLat_antitoneOn`: `intro a ha b hb hab; unfold betaLat; Finset.sum_le_sum`; per atom `j` with
  `r = retCos2 (latMis ...)` (`0 ≤ r`, `ta_retCos2_mem`): `lamStage L D a * r ≤ lamStage L D b * r`
  (`mul_le_mul_of_nonneg_right (td_lamStage_monoOn L D hL ha hb hab) hr`), both `≥ 0`, so
  `td_ncCdf_antitoneOn d x hx` gives `ncCdf (λ b) ≤ ncCdf (λ a)`; `mul_le_mul_of_nonneg_left _ (td_bccW_nonneg n j)`.
-/

open MeasureTheory Real Finset
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_lamStage_monoOn (L D : ℝ) (hL : 0 ≤ L) :
    MonotoneOn (fun c => lamStage L D c) (Set.Icc 0 1) := by
  intro a ha b hb hab
  show lamStage L D a ≤ lamStage L D b
  unfold lamStage
  have hg : GwQ1.gOrient a ≤ GwQ1.gOrient b :=
    GwQ1.gOrient_monotoneOn (Set.mem_Ici.2 ha.1) (Set.mem_Ici.2 hb.1) hab
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num)) hL) (sq_nonneg D)

theorem td_betaLat_nonneg (n d : ℕ) (x L D c amp μ σ : ℝ) (hx : 0 ≤ x) (hL : 0 ≤ L) :
    0 ≤ betaLat n d x L D c amp μ σ := by
  unfold betaLat
  refine Finset.sum_nonneg fun j _ => ?_
  have h0 : 0 ≤ lamStage L D c * retCos2 (latMis amp μ σ (((j : ℝ) + 1) / n)) :=
    mul_nonneg (td_lamStage_nonneg L D c hL) (ta_retCos2_mem _).1
  exact mul_nonneg (td_bccW_nonneg n j) (td_ncCdf_bounds _ _ _ h0 hx).1

theorem td_betaLat_antitoneOn (n d : ℕ) (hd : 1 ≤ d) (x L D amp μ σ : ℝ) (hx : 0 ≤ x) (hL : 0 ≤ L) :
    AntitoneOn (fun c => betaLat n d x L D c amp μ σ) (Set.Icc 0 1) := by
  intro a ha b hb hab
  show betaLat n d x L D b amp μ σ ≤ betaLat n d x L D a amp μ σ
  unfold betaLat
  refine Finset.sum_le_sum fun j _ => ?_
  have hr : 0 ≤ retCos2 (latMis amp μ σ (((j : ℝ) + 1) / n)) := (ta_retCos2_mem _).1
  have hlam : lamStage L D a * retCos2 (latMis amp μ σ (((j : ℝ) + 1) / n))
      ≤ lamStage L D b * retCos2 (latMis amp μ σ (((j : ℝ) + 1) / n)) :=
    mul_le_mul_of_nonneg_right (td_lamStage_monoOn L D hL ha hb hab) hr
  have h0a : 0 ≤ lamStage L D a * retCos2 (latMis amp μ σ (((j : ℝ) + 1) / n)) :=
    mul_nonneg (td_lamStage_nonneg L D a hL) hr
  have h0b : 0 ≤ lamStage L D b * retCos2 (latMis amp μ σ (((j : ℝ) + 1) / n)) :=
    mul_nonneg (td_lamStage_nonneg L D b hL) hr
  have hnc := td_ncCdf_antitoneOn d x hx (Set.mem_Ici.2 h0a) (Set.mem_Ici.2 h0b) hlam
  exact mul_le_mul_of_nonneg_left hnc (td_bccW_nonneg n j)

end GwPaper.Ct
