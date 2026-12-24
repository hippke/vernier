-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdLadder

/-!
# TdOrient: the population law `cos ι ~ U[-1,1]` gives the same ladder power as `c = |cos ι| ~ U[0,1]`

The certificate's population (`model.population`) draws `cos ι` uniformly on `[-1,1]`; `td_ladder_power` integrates
over `c ∈ [0,1]`. The stage misses depend on `c` only through `gOrient c`, a function of `c²`, so both laws give
the same integral.
* `td_gOrient_neg`: `gOrient (-c) = gOrient c`;
* `td_betaLat_neg`: `betaLat ... (-c) ... = betaLat ... c ...`;
* `td_ladderInt_neg`: `ladderInt ... (-c) = ladderInt ... c`;
* `td_orient_symm`: for every even `h : ℝ → ℝ≥0∞` (no measurability needed), `½ ∫_{[-1,1]} h = ∫_{[0,1]} h`;
* `td_ladder_power_sym`: `td_ladder_power` for the measure `½ · volume|[-1,1]` (law of `cos ι`).

Proof plan.
* `td_gOrient_neg`: `unfold GwQ1.gOrient; ring` (or `rw [neg_sq]`).
* `td_betaLat_neg`: `unfold betaLat lamStage; simp only [td_gOrient_neg]`.
* `td_ladderInt_neg`: `unfold ladderInt; simp only [td_betaLat_neg]`.
* `td_orient_symm`: checked (compiles as written):
  ```
  have hU : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1) 0 ∪ Set.Ioc 0 1 :=
    (Set.Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
  have hD : Disjoint (Set.Icc (-1 : ℝ) 0) (Set.Ioc 0 1) :=
    Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx'.1)
  have hR : ∫⁻ c in Set.Icc (-1 : ℝ) 0, h c = ∫⁻ c in Set.Icc (0 : ℝ) 1, h c := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding h (Set.Icc 0 1)
    simp only [hh] at this
    rw [← this]; congr 1; ext x; simp
  have hI : ∫⁻ c in Set.Ioc (0 : ℝ) 1, h c = ∫⁻ c in Set.Icc (0 : ℝ) 1, h c :=
    setLIntegral_congr Ioc_ae_eq_Icc
  rw [hU, lintegral_union measurableSet_Ioc hD, hR, hI, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  ```
* `td_ladder_power_sym`: `rw [lintegral_smul_measure]`, `td_orient_symm _ (td_ladderInt_neg ...)`, and
  `td_ladder_power_le ...` (its integrand is `ladderInt` by `rfl`).

`td_ladder_power_sym`, checked (compiles):
```
rw [lintegral_smul_measure, smul_eq_mul, td_orient_symm _ (td_ladderInt_neg K n dk x L amp μ σ D)]
exact td_ladder_power_le K n nc hn hnc dk hdk x L amp μ σ D hx hL π0 hsum
```
-/

open MeasureTheory Real Finset
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_gOrient_neg (c : ℝ) : GwQ1.gOrient (-c) = GwQ1.gOrient c := by
  unfold GwQ1.gOrient
  rw [neg_sq]

theorem td_betaLat_neg (n d : ℕ) (x L D c amp μ σ : ℝ) :
    betaLat n d x L D (-c) amp μ σ = betaLat n d x L D c amp μ σ := by
  unfold betaLat lamStage
  simp only [td_gOrient_neg]

theorem td_ladderInt_neg (K n : ℕ) (dk : ℕ → ℕ) (x L amp μ σ : ℕ → ℝ) (D c : ℝ) :
    ladderInt K n dk x L amp μ σ D (-c) = ladderInt K n dk x L amp μ σ D c := by
  unfold ladderInt
  simp only [td_betaLat_neg]

theorem td_orient_symm (h : ℝ → ℝ≥0∞) (hh : ∀ c, h (-c) = h c) :
    (2 : ℝ≥0∞)⁻¹ * ∫⁻ c in Set.Icc (-1 : ℝ) 1, h c = ∫⁻ c in Set.Icc (0 : ℝ) 1, h c := by
  have hU : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1) 0 ∪ Set.Ioc 0 1 :=
    (Set.Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
  have hD : Disjoint (Set.Icc (-1 : ℝ) 0) (Set.Ioc 0 1) :=
    Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx'.1)
  have hR : ∫⁻ c in Set.Icc (-1 : ℝ) 0, h c = ∫⁻ c in Set.Icc (0 : ℝ) 1, h c := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding h (Set.Icc 0 1)
    simp only [hh] at this
    rw [← this]; congr 1; ext x; simp
  have hI : ∫⁻ c in Set.Ioc (0 : ℝ) 1, h c = ∫⁻ c in Set.Icc (0 : ℝ) 1, h c :=
    setLIntegral_congr Ioc_ae_eq_Icc
  rw [hU, lintegral_union measurableSet_Ioc hD, hR, hI, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

theorem td_ladder_power_sym (K n nc : ℕ) (hn : 1 ≤ n) (hnc : 1 ≤ nc) (dk : ℕ → ℕ) (hdk : ∀ k, 1 ≤ dk k)
    (x L amp μ σ : ℕ → ℝ) (D : ℝ) (hx : ∀ k, 0 ≤ x k) (hL : ∀ k, 0 ≤ L k) (π0 : ℝ≥0∞)
    (hsum : π0 ≤ ∑ i ∈ range nc, ENNReal.ofReal (1 - ∑ k ∈ range (K + 1),
        betaLat n (dk k) (x k) (L k) D ((i : ℝ) / nc) (amp k) (μ k) (σ k)) / nc) :
    π0 ≤ ∫⁻ c, ladderInt K n dk x L amp μ σ D c
      ∂((2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  rw [lintegral_smul_measure, smul_eq_mul, td_orient_symm _ (td_ladderInt_neg K n dk x L amp μ σ D)]
  exact td_ladder_power_le K n nc hn hnc dk hdk x L amp μ σ D hx hL π0 hsum

end GwPaper.Ct
