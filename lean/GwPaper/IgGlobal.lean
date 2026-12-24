-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IgCellLaws

/-!
# Sub-part Ig, package IgGlobal: exact global power of the max test at a fixed orientation

For `t ≥ 0`, planted cell `u`, noncentrality `λ` (GwQ1's model `altLaw N u λ = ⊗_i (ncx2 λ if i = u else chi2 1)`):
* `ig_altLaw_maxTest_compl`: `P(max_i Y_i ≤ t) = P(ncx2 λ ≤ t) · P(chi4 ≤ t)^(N-1) = ofReal ((1 - Q(t;λ)) · igKeep N t)`;
* `ig_altLaw_maxTest`: `P(max_i Y_i > t) = ofReal (igGlob N t λ) = ofReal (1 - (1 - Q(t;λ)) (1 - s)^(N-1))`;
* `ig_glob_nonneg`, `ig_glob_le_one`: `0 ≤ igGlob N t λ ≤ 1`.

## Proof plan (template `GwQ1.maxTest_size_exact`, `GwQ1/MaxTest.lean`)
Checked proof of `ig_altLaw_maxTest_compl` (scratch file):
```
  rw [GwQ1.maxTest_compl, GwQ1.altLaw, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
  have hu : GwQ1.altFam N u lam u (Set.Iic t) = ENNReal.ofReal (1 - GwQ1.Qtail t lam) := by
    simp [GwQ1.altFam, ig_ncx2_Iic lam ht]
  have hr : ∏ i ∈ Finset.univ.erase u, GwQ1.altFam N u lam i (Set.Iic t) =
      ∏ i ∈ Finset.univ.erase u, ENNReal.ofReal (1 - GwQ1.chiSf 1 t) :=
    Finset.prod_congr rfl fun i hi => by simp [GwQ1.altFam, Finset.ne_of_mem_erase hi, ig_chi2_Iic ht]
  rw [hu, hr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  have h1 := GwQ1.chiSf_le_one 1 ht
  have hq := ig_Qtail_le_one lam ht
  rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  rfl
```
Details:
* `ig_altLaw_maxTest_compl`: `rw [GwQ1.maxTest_compl, GwQ1.altLaw, Measure.pi_pi]`. The product
  `∏ i, altFam N u λ i (Iic t)`: `rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]`; the `u` factor is
  `ncx2 λ (Iic t)` (`simp [GwQ1.altFam]`), = `ofReal (1 - Q)` by `ig_ncx2_Iic`; on `univ.erase u` every factor is
  `chi2 1 (Iic t)` (`Finset.prod_congr rfl fun i hi => by simp [GwQ1.altFam, Finset.ne_of_mem_erase hi]`), = `ofReal (1-s)`
  by `ig_chi2_Iic`; `Finset.prod_const`, `Finset.card_erase_of_mem (Finset.mem_univ u)`, `Finset.card_univ`,
  `Fintype.card_fin` give `ofReal (1-s) ^ (N-1)`. Close with `← ENNReal.ofReal_pow (h : 0 ≤ 1-s)`,
  `← ENNReal.ofReal_mul (h : 0 ≤ 1 - Q)` and `unfold igKeep`. Nonnegativity from `GwQ1.chiSf_le_one 1 ht`,
  `ig_Qtail_le_one lam ht`.
* `ig_glob_nonneg`, `ig_glob_le_one`: `unfold igGlob`; `0 ≤ 1 - Q ≤ 1` (`ig_Qtail_nonneg`, `ig_Qtail_le_one`) and
  `0 ≤ igKeep ≤ 1` (`ig_keep_nonneg`, `ig_keep_le_one`); `nlinarith` / `mul_le_one₀`.
* `ig_altLaw_maxTest`: `haveI : IsProbabilityMeasure (GwQ1.altLaw N u lam) := by unfold GwQ1.altLaw; infer_instance`.
  `rw [← ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one, ← prob_compl_eq_one_sub (GwQ1.measurableSet_maxTest N t),
  ig_altLaw_maxTest_compl N u lam ht]`, then `1 - ofReal x = ofReal (1 - x)` for `0 ≤ x ≤ 1`:
  `rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hx0]`; `unfold igGlob`; `ring_nf` or `congr 1; ring`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ig_altLaw_maxTest_compl (N : ℕ) (u : Fin N) (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    GwQ1.altLaw N u lam (GwQ1.maxTest N t)ᶜ =
      ENNReal.ofReal ((1 - GwQ1.Qtail t lam) * igKeep N t) := by
  rw [GwQ1.maxTest_compl, GwQ1.altLaw, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
  have hu : GwQ1.altFam N u lam u (Set.Iic t) = ENNReal.ofReal (1 - GwQ1.Qtail t lam) := by
    simp [GwQ1.altFam, ig_ncx2_Iic lam ht]
  have hr : ∏ i ∈ Finset.univ.erase u, GwQ1.altFam N u lam i (Set.Iic t) =
      ∏ i ∈ Finset.univ.erase u, ENNReal.ofReal (1 - GwQ1.chiSf 1 t) :=
    Finset.prod_congr rfl fun i hi => by simp [GwQ1.altFam, Finset.ne_of_mem_erase hi, ig_chi2_Iic ht]
  rw [hu, hr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  have h1 := GwQ1.chiSf_le_one 1 ht
  have hq := ig_Qtail_le_one lam ht
  rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  rfl

theorem ig_glob_nonneg (N : ℕ) (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ igGlob N t lam := by
  have hq := ig_Qtail_le_one lam ht
  have hq0 := ig_Qtail_nonneg ht (NNReal.coe_nonneg lam)
  have hk0 := ig_keep_nonneg N ht
  have hk1 := ig_keep_le_one N ht
  have hx1 : (1 - GwQ1.Qtail t lam) * igKeep N t ≤ 1 := by
    nlinarith [mul_le_mul (sub_le_self 1 hq0) hk1 hk0 zero_le_one]
  unfold igGlob
  linarith

theorem ig_glob_le_one (N : ℕ) (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) : igGlob N t lam ≤ 1 := by
  have hq0 := ig_Qtail_nonneg ht (NNReal.coe_nonneg lam)
  have hk0 := ig_keep_nonneg N ht
  have hk1 := ig_keep_le_one N ht
  have hx0 : 0 ≤ (1 - GwQ1.Qtail t lam) * igKeep N t :=
    mul_nonneg (sub_nonneg.2 (ig_Qtail_le_one lam ht)) hk0
  unfold igGlob
  linarith

/-- **Exact global power of the max test at one orientation**:
`P_λ(max_i Y_i > t) = 1 - (1 - Q(t;λ)) (1 - e^{-t/2}(1+t/2))^(N-1)`. -/
theorem ig_altLaw_maxTest (N : ℕ) (u : Fin N) (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    GwQ1.altLaw N u lam (GwQ1.maxTest N t) = ENNReal.ofReal (igGlob N t lam) := by
  have : IsProbabilityMeasure (GwQ1.altLaw N u lam) := by unfold GwQ1.altLaw; infer_instance
  rw [← ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one, ← prob_compl_eq_one_sub (GwQ1.measurableSet_maxTest N t),
    ig_altLaw_maxTest_compl N u lam ht]
  have hq := ig_Qtail_le_one lam ht
  have hq0 := ig_Qtail_nonneg ht (NNReal.coe_nonneg lam)
  have hk0 := ig_keep_nonneg N ht
  have hk1 := ig_keep_le_one N ht
  have hx0 : 0 ≤ (1 - GwQ1.Qtail t lam) * igKeep N t := mul_nonneg (sub_nonneg.2 hq) hk0
  have hx1 : (1 - GwQ1.Qtail t lam) * igKeep N t ≤ 1 := by
    nlinarith [mul_le_mul (sub_le_self 1 hq0) hk1 hk0 zero_le_one]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hx0]
  congr 1

end GwPaper.Ik
