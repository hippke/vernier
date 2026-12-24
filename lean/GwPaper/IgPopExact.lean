-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IgGlobal

/-!
# Sub-part Ig, package IgPopExact: exact population (global) power of the max test

`ig_popPower_maxTest_eq`: for `N ≠ 0`, `t ≥ 0`,
`popPower N D (maxTest N t) = ∫⁻_{c ∈ [0,1]} ofReal (1 - (1 - Q(t; λ(D,c))) (1-s)^(N-1)) dc`.
(`GwQ1.popPower N D A = Σ_u N⁻¹ ∫⁻_{[0,1]} altLaw N u (λ(D,c)).toNNReal A dc`; all `N` summands are equal.)

## Proof plan (checked in a scratch file)
1. Per cell: `hcell : ∀ u, ∫⁻ c in Icc 0 1, altLaw N u (lamOf D c).toNNReal (maxTest N t) = ∫⁻ c in Icc 0 1,
   ofReal (igGlob N t (lamOf D c))` by `setLIntegral_congr_fun measurableSet_Icc` (or `lintegral_congr`) with
   `ig_altLaw_maxTest N u _ ht` and `Real.coe_toNNReal _ (GwQ1.lamOf_nonneg D c)` (the coercion
   `((lamOf D c).toNNReal : ℝ) = lamOf D c`).
2. `unfold GwQ1.popPower; simp_rw [hcell]` (or `Finset.sum_congr rfl fun u _ => by rw [hcell u]`), then
   `Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
   ENNReal.mul_inv_cancel (by simp [NeZero.ne N]) (ENNReal.natCast_ne_top N), one_mul]`
   (the same computation as the last `calc` of `GwQ1.maxTest_achieves`, read backwards).
   Checked: `refine lintegral_congr fun c => ?_; rw [ig_altLaw_maxTest N u _ ht, Real.coe_toNNReal _ (GwQ1.lamOf_nonneg D c)]`
   for step 1, and `unfold GwQ1.popPower; rw [Finset.sum_congr rfl fun u _ => by rw [hcell u]]` then the `rw` chain above
   with `hN0 : (N : ℝ≥0∞) ≠ 0 := by simp [NeZero.ne N]`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

/-- **Exact population power of the max test (global rejection).** -/
theorem ig_popPower_maxTest_eq (N : ℕ) [NeZero N] (D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    GwQ1.popPower N D (GwQ1.maxTest N t) =
      ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (igGlob N t (GwQ1.lamOf D c)) := by
  have hcell : ∀ u : Fin N, ∫⁻ c in Set.Icc (0 : ℝ) 1, GwQ1.altLaw N u (GwQ1.lamOf D c).toNNReal (GwQ1.maxTest N t)
      = ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (igGlob N t (GwQ1.lamOf D c)) := by
    intro u
    refine lintegral_congr fun c => ?_
    rw [ig_altLaw_maxTest N u _ ht, Real.coe_toNNReal _ (GwQ1.lamOf_nonneg D c)]
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by simp [NeZero.ne N]
  have hsum : ∑ u : Fin N, (N : ℝ≥0∞)⁻¹ * ∫⁻ c in Set.Icc (0 : ℝ) 1,
      GwQ1.altLaw N u (GwQ1.lamOf D c).toNNReal (GwQ1.maxTest N t)
      = ∑ _u : Fin N, (N : ℝ≥0∞)⁻¹ * ∫⁻ c in Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal (igGlob N t (GwQ1.lamOf D c)) :=
    Finset.sum_congr rfl fun u _ => by rw [hcell u]
  unfold GwQ1.popPower
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hN0 (ENNReal.natCast_ne_top N), one_mul]

end GwPaper.Ik
