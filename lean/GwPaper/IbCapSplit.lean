-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IbLrInt

/-!
# IbCapSplit: `E₀ w` and `E₀ w²` split at the cap point (package)

`capW λ t y = min (Λ y) (Λ t)` with `Λ = ncx2LR λ` monotone (`GwQ1.ncx2LR_mono`): `capW = Λ` on `Iic t` and `= Λ(t)` on
`Ioi t`. With `chi4 (Ioi t) = chiSf 1 t` and `∫_{Iic t} Λ dchi4 = 1 - Qtail t λ` (`IbLrInt`), for `t ≥ 0`:
* `ib_capMean_eq'`: `capMean λ t = (1 - Qtail t λ) + Λ(t) chiSf 1 t` (= `IbMain.ib_capMean_eq`);
* `ib_capSq_eq'`: `capSq λ t = ibSqInt λ t + Λ(t)² chiSf 1 t` (= `IbMain.ib_capSq_eq`, `ibSqInt` unfolds to the integral).
Auxiliary: `ib_capW_of_le`, `ib_capW_of_lt`, `ib_capW_nonneg`, `ib_capW_le`, `ib_measurable_capW`, `ib_integrable_capW`,
`ib_integrable_capW_sq`.

## Proof plan
1. `ib_capW_of_le`: `min_eq_left (GwQ1.ncx2LR_mono lam h)`; `ib_capW_of_lt`: `min_eq_right (ncx2LR_mono lam h.le)`.
2. `ib_capW_nonneg`: `le_min (ncx2LR_nonneg ..) (ncx2LR_nonneg ..)`; `ib_capW_le`: `min_le_right`.
3. `ib_measurable_capW`: `(GwQ1.measurable_ncx2LR lam).min measurable_const`.
4. `ib_integrable_capW`: `Integrable.of_bound` (or `integrable_of_le_of_le`/`Integrable.mono'` with
   `integrable_const (ncx2LR lam t)`) — `chi4` is a probability measure (`GwQ2.chi4_isProbabilityMeasure`);
   `‖capW‖ ≤ Λ(t)` from 2 (`Real.norm_of_nonneg`). `ib_integrable_capW_sq`: same with bound `Λ(t)^2`
   (`pow_le_pow_left₀ (ib_capW_nonneg ..) (ib_capW_le ..) 2`), measurability `(ib_measurable_capW ..).pow_const 2`.
5. `ib_capMean_eq'`: `unfold capMean`; `← integral_add_compl measurableSet_Iic (ib_integrable_capW lam t)`
   (`(Iic t)ᶜ = Ioi t`: `Set.compl_Iic`); on `Iic t`: `setIntegral_congr_fun measurableSet_Iic (fun y hy => ib_capW_of_le ..)`
   then `ib_setIntegral_lr_Iic lam ht`; on `Ioi t`: `setIntegral_congr_fun measurableSet_Ioi (fun y hy => ib_capW_of_lt ..)`,
   `setIntegral_const`, `smul_eq_mul`, `ib_chi4_real_Ioi ht`; `ring`/`mul_comm`.
6. `ib_capSq_eq'`: identical with `capW²`; on `Iic t` the integrand becomes `Λ²` (that is `ibSqInt` by `rfl`),
   on `Ioi t` it is the constant `Λ(t)²`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ib_capW_of_le (lam : ℝ≥0) {t y : ℝ} (h : y ≤ t) : capW lam t y = GwQ1.ncx2LR lam y := by
  unfold capW
  exact min_eq_left (GwQ1.ncx2LR_mono lam h)

theorem ib_capW_of_lt (lam : ℝ≥0) {t y : ℝ} (h : t < y) : capW lam t y = GwQ1.ncx2LR lam t := by
  unfold capW
  exact min_eq_right (GwQ1.ncx2LR_mono lam h.le)

theorem ib_capW_nonneg (lam : ℝ≥0) (t y : ℝ) : 0 ≤ capW lam t y := by
  exact le_min (GwQ1.ncx2LR_nonneg lam y) (GwQ1.ncx2LR_nonneg lam t)

theorem ib_capW_le (lam : ℝ≥0) (t y : ℝ) : capW lam t y ≤ GwQ1.ncx2LR lam t := by
  exact min_le_right _ _

theorem ib_measurable_capW (lam : ℝ≥0) (t : ℝ) : Measurable (capW lam t) := by
  exact (GwQ1.measurable_ncx2LR lam).min measurable_const

theorem ib_integrable_capW (lam : ℝ≥0) (t : ℝ) : Integrable (capW lam t) GwQ2.chi4 := by
  refine Integrable.of_bound (C := GwQ1.ncx2LR lam t)
    (ib_measurable_capW lam t).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun y => ?_)
  rw [Real.norm_of_nonneg (ib_capW_nonneg lam t y)]
  exact ib_capW_le lam t y

theorem ib_integrable_capW_sq (lam : ℝ≥0) (t : ℝ) :
    Integrable (fun y => (capW lam t y) ^ 2) GwQ2.chi4 := by
  refine Integrable.of_bound (C := (GwQ1.ncx2LR lam t) ^ 2)
    ((ib_measurable_capW lam t).pow_const 2).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (ib_capW_nonneg lam t y) (ib_capW_le lam t y) 2

theorem ib_capMean_eq' (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    capMean lam t = (1 - GwQ1.Qtail t lam) + GwQ1.ncx2LR lam t * GwQ1.chiSf 1 t := by
  unfold capMean
  rw [← integral_add_compl measurableSet_Iic (ib_integrable_capW lam t), Set.compl_Iic]
  have h1 : ∫ y in Set.Iic t, capW lam t y ∂GwQ2.chi4
      = ∫ y in Set.Iic t, GwQ1.ncx2LR lam y ∂GwQ2.chi4 :=
    setIntegral_congr_fun measurableSet_Iic (fun y hy => ib_capW_of_le lam hy)
  have h2 : ∫ y in Set.Ioi t, capW lam t y ∂GwQ2.chi4
      = ∫ y in Set.Ioi t, GwQ1.ncx2LR lam t ∂GwQ2.chi4 :=
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => ib_capW_of_lt lam hy)
  rw [h1, h2, ib_setIntegral_lr_Iic lam ht, setIntegral_const, smul_eq_mul, ib_chi4_real_Ioi ht,
    mul_comm]

theorem ib_capSq_eq' (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    capSq lam t = ibSqInt lam t + (GwQ1.ncx2LR lam t) ^ 2 * GwQ1.chiSf 1 t := by
  unfold capSq ibSqInt
  rw [← integral_add_compl measurableSet_Iic (ib_integrable_capW_sq lam t), Set.compl_Iic]
  have h1 : ∫ y in Set.Iic t, (capW lam t y) ^ 2 ∂GwQ2.chi4
      = ∫ y in Set.Iic t, (GwQ1.ncx2LR lam y) ^ 2 ∂GwQ2.chi4 :=
    setIntegral_congr_fun measurableSet_Iic (fun y hy => by simp only [ib_capW_of_le lam hy])
  have h2 : ∫ y in Set.Ioi t, (capW lam t y) ^ 2 ∂GwQ2.chi4
      = ∫ y in Set.Ioi t, (GwQ1.ncx2LR lam t) ^ 2 ∂GwQ2.chi4 :=
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => by simp only [ib_capW_of_lt lam hy])
  rw [h1, h2, setIntegral_const, smul_eq_mul, ib_chi4_real_Ioi ht, mul_comm]

end GwPaper.Ik
