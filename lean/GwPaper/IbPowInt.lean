-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IbDefs

/-!
# IbPowInt: `∫_{y ≤ t} (y⁺)ⁿ dchi4 = 2ⁿ (n+1)! (1 - chiSf (n+1) t)` (package)

`chi4 = chi2 1` (`GwQ1.chi4_eq_chi2`) and `chi2 (n+1) = (chi2 1).withDensity (lrTerm n)`
(`GwQ1.chi2_succ_eq_withDensity`, `lrTerm n y = (y⁺/2)^n/(n+1)!`), so `(y⁺)ⁿ = 2ⁿ (n+1)! lrTerm n y` integrates over
`Iic t` to `2ⁿ (n+1)! chi2 (n+1) (Iic t) = 2ⁿ (n+1)! (1 - chiSf (n+1) t)` (`GwQ1.chi2_Ioi`, `t ≥ 0`).
Using `y⁺ = max y 0` avoids any a.e. argument on `y < 0`.
* `ib_maxpow_eq`, `ib_integrableOn_lrTerm`, `ib_setIntegral_lrTerm`, `ib_integrableOn_maxpow`, `ib_setIntegral_maxpow`.

## Proof plan
1. `ib_maxpow_eq`: `unfold GwQ1.lrTerm`; `div_pow`; `field_simp` (`(n+1)! ≠ 0`, `2^n ≠ 0`); `ring`.
2. `ib_integrableOn_lrTerm`: bounded on `Iic t` by `lrTerm n (max t 0)` (monotone in `y`: `max_le_max`, `gcongr`),
   measurable (`GwQ1.measurable_lrTerm n`), finite measure: `Measure.integrableOn_of_bounded` or
   `IntegrableOn` via `Integrable.mono' (integrable_const _)` on `chi4.restrict (Iic t)`
   (`ae_restrict_of_forall_mem measurableSet_Iic`), `Real.norm_of_nonneg (GwQ1.lrTerm_nonneg n y)`.
3. `ib_setIntegral_lrTerm`: rewrite `GwQ2.chi4` as `GwQ1.chi2 1` (`GwQ1.chi4_eq_chi2`);
   `(GwQ1.chi2 (n+1)).real (Iic t) = ∫_{Iic t} lrTerm n d(chi2 1)`: `measureReal_def`, `chi2_succ_eq_withDensity n`,
   `withDensity_apply _ measurableSet_Iic`, `← ofReal_integral_eq_lintegral_ofReal (2.) (ae_of_all _ (lrTerm_nonneg n))`,
   `ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic (fun y _ => lrTerm_nonneg n y))`.
   Then `(chi2 (n+1)).real (Iic t) = 1 - (chi2 (n+1)).real (Ioi t)` (`← Set.compl_Ioi`, `measureReal_compl measurableSet_Ioi`,
   `probReal_univ`; `chi2 n` is a probability measure, instance in `GwQ1/Erlang.lean`) and
   `(chi2 (n+1)).real (Ioi t) = chiSf (n+1) t` (`GwQ1.chi2_Ioi _ ht`, `ENNReal.toReal_ofReal (chiSf_nonneg _ ht)`).
4. `ib_integrableOn_maxpow`: `funext ib_maxpow_eq`, `(ib_integrableOn_lrTerm n t).const_mul _`.
5. `ib_setIntegral_maxpow`: `simp_rw [ib_maxpow_eq]`, `integral_const_mul` (`integral_mul_left`), `ib_setIntegral_lrTerm`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ib_maxpow_eq (n : ℕ) (y : ℝ) :
    (max y 0) ^ n = (2 : ℝ) ^ n * ((n + 1).factorial : ℝ) * GwQ1.lrTerm n y := by
  unfold GwQ1.lrTerm
  have h1 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [div_pow]
  field_simp

theorem ib_integrableOn_lrTerm (n : ℕ) (t : ℝ) :
    IntegrableOn (GwQ1.lrTerm n) (Set.Iic t) GwQ2.chi4 := by
  have hm : Measurable (GwQ1.lrTerm n) := GwQ1.measurable_lrTerm n
  have hfin : IsFiniteMeasure (GwQ2.chi4.restrict (Set.Iic t)) := by
    rw [GwQ1.chi4_eq_chi2]; infer_instance
  refine Integrable.mono' (integrable_const (GwQ1.lrTerm n (max t 0))) hm.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Iic (fun y hy => ?_)
  rw [Real.norm_of_nonneg (GwQ1.lrTerm_nonneg n y)]
  have hy' : y ≤ t := hy
  unfold GwQ1.lrTerm
  have h0 : 0 ≤ max y 0 := le_max_right _ _
  have : max y 0 ≤ max t 0 := max_le_max hy' le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by rw [max_eq_left (le_max_right t 0)]; linarith [this]) n

theorem ib_setIntegral_lrTerm (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in Set.Iic t, GwQ1.lrTerm n y ∂GwQ2.chi4 = 1 - GwQ1.chiSf (n + 1) t := by
  rw [GwQ1.chi4_eq_chi2]
  have hi : IntegrableOn (GwQ1.lrTerm n) (Set.Iic t) (GwQ1.chi2 1) := by
    have := ib_integrableOn_lrTerm n t
    rwa [GwQ1.chi4_eq_chi2] at this
  have h1 : (GwQ1.chi2 (n + 1)).real (Set.Iic t) = ∫ y in Set.Iic t, GwQ1.lrTerm n y ∂GwQ1.chi2 1 := by
    rw [measureReal_def, GwQ1.chi2_succ_eq_withDensity n,
      withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ (GwQ1.lrTerm_nonneg n)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic (fun y _ => GwQ1.lrTerm_nonneg n y))]
  rw [← h1, ← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
  congr 1
  rw [measureReal_def, GwQ1.chi2_Ioi _ ht, ENNReal.toReal_ofReal (GwQ1.chiSf_nonneg _ ht)]

theorem ib_integrableOn_maxpow (n : ℕ) (t : ℝ) :
    IntegrableOn (fun y : ℝ => (max y 0) ^ n) (Set.Iic t) GwQ2.chi4 := by
  have : (fun y : ℝ => (max y 0) ^ n) =
      fun y => ((2 : ℝ) ^ n * ((n + 1).factorial : ℝ)) * GwQ1.lrTerm n y := by
    funext y; rw [ib_maxpow_eq, mul_assoc]
  rw [this]
  exact (ib_integrableOn_lrTerm n t).const_mul _

theorem ib_setIntegral_maxpow (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in Set.Iic t, (max y 0) ^ n ∂GwQ2.chi4 =
      (2 : ℝ) ^ n * ((n + 1).factorial : ℝ) * (1 - GwQ1.chiSf (n + 1) t) := by
  have : (fun y : ℝ => (max y 0) ^ n) =
      fun y => ((2 : ℝ) ^ n * ((n + 1).factorial : ℝ)) * GwQ1.lrTerm n y := by
    funext y; rw [ib_maxpow_eq, mul_assoc]
  rw [this, integral_const_mul, ib_setIntegral_lrTerm n ht]

end GwPaper.Ik
