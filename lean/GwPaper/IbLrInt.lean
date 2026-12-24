-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IbDefs

/-!
# IbLrInt: integrals of `Λ = ncx2LR λ` against `chi4` (package)

* `ib_chiSf_one`: `chiSf 1 t = e^{-t/2}(1 + t/2)`;
* `ib_chi4_real_Ioi`: `chi4.real (Ioi t) = chiSf 1 t` for `t ≥ 0` (`GwQ2.chi4_tail`);
* `ib_lintegral_lr`: `∫⁻ ofReal Λ dchi4 = 1` (`ncx2 λ = chi4.withDensity Λ` is a probability measure);
* `ib_integrable_lr`: `Λ` is `chi4`-integrable;
* `ib_setIntegral_lr`: `∫_s Λ dchi4 = (ncx2 λ).real s` for measurable `s`;
* `ib_setIntegral_lr_Iic`: `∫_{Iic t} Λ dchi4 = 1 - Qtail t λ` for `t ≥ 0`.

## Proof plan
0. Bridge: `hN : GwQ1.ncx2 lam = GwQ2.chi4.withDensity (fun y => ENNReal.ofReal (GwQ1.ncx2LR lam y))` from
   `GwQ1.ncx2_eq_withDensity_chi2 lam` and `GwQ1.chi4_eq_chi2` (rewrite `chi4_eq_chi2` backwards).
1. `ib_chiSf_one`: `unfold GwQ1.chiSf GwQ1.tailPoly`; `simp [Finset.sum_range_succ]`; `neg_div`; `ring`.
2. `ib_chi4_real_Ioi`: `rw [GwQ2.chi4_tail ht, ib_chiSf_one]`.
3. `ib_lintegral_lr`: `← setLIntegral_univ`/`lintegral` = `withDensity_apply _ MeasurableSet.univ` read backwards:
   `(chi4.withDensity _) univ = ∫⁻ y in univ, …`; `Measure.restrict_univ`; `← hN`, `measure_univ`.
4. `ib_integrable_lr`: `⟨(GwQ1.measurable_ncx2LR lam).aestronglyMeasurable, _⟩`; `HasFiniteIntegral`:
   `hasFiniteIntegral_iff_ofReal (ae_of_all _ (GwQ1.ncx2LR_nonneg lam))`, then `ib_lintegral_lr` (`< ∞`).
5. `ib_setIntegral_lr`: `rw [measureReal_def, hN, withDensity_apply _ hs]`;
   `ofReal_integral_eq_lintegral_ofReal (ib_integrable_lr lam).integrableOn (ae_of_all _ (ncx2LR_nonneg lam))` gives
   `ENNReal.ofReal (∫_s Λ) = ∫⁻_s ofReal Λ`; apply `ENNReal.toReal` and `ENNReal.toReal_ofReal (setIntegral_nonneg hs …)`.
6. `ib_setIntegral_lr_Iic`: `ib_setIntegral_lr lam _ measurableSet_Iic`; `← Set.compl_Ioi`,
   `measureReal_compl measurableSet_Ioi`, `probReal_univ`/`measureReal_univ_eq_one`;
   `(ncx2 lam).real (Ioi t) = Qtail t lam` from `GwQ1.ncx2_Ioi lam ht` and `ENNReal.toReal_ofReal`
   (`Qtail ≥ 0`: `tsum_nonneg` with `poisW_nonneg`, `chiSf_nonneg`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

private theorem iblr_hN (lam : ℝ≥0) :
    GwQ1.ncx2 lam = GwQ2.chi4.withDensity (fun y => ENNReal.ofReal (GwQ1.ncx2LR lam y)) := by
  rw [GwQ1.ncx2_eq_withDensity_chi2, GwQ1.chi4_eq_chi2]

theorem ib_chiSf_one (t : ℝ) : GwQ1.chiSf 1 t = Real.exp (-t / 2) * (1 + t / 2) := by
  unfold GwQ1.chiSf GwQ1.tailPoly
  simp [Finset.sum_range_succ, neg_div]

theorem ib_chi4_real_Ioi {t : ℝ} (ht : 0 ≤ t) : GwQ2.chi4.real (Set.Ioi t) = GwQ1.chiSf 1 t := by
  rw [GwQ2.chi4_tail ht, ib_chiSf_one]

theorem ib_lintegral_lr (lam : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal (GwQ1.ncx2LR lam y) ∂GwQ2.chi4 = 1 := by
  have h := iblr_hN lam
  have h2 : (GwQ2.chi4.withDensity fun y => ENNReal.ofReal (GwQ1.ncx2LR lam y)) Set.univ = 1 := by
    rw [← h, measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
  exact h2

theorem ib_integrable_lr (lam : ℝ≥0) : Integrable (GwQ1.ncx2LR lam) GwQ2.chi4 := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (GwQ1.measurable_ncx2LR lam).aestronglyMeasurable
    (Filter.Eventually.of_forall (GwQ1.ncx2LR_nonneg lam))).1 ?_
  rw [ib_lintegral_lr]; exact ENNReal.one_ne_top

theorem ib_setIntegral_lr (lam : ℝ≥0) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ y in s, GwQ1.ncx2LR lam y ∂GwQ2.chi4 = (GwQ1.ncx2 lam).real s := by
  have hi : Integrable (GwQ1.ncx2LR lam) (GwQ2.chi4.restrict s) := (ib_integrable_lr lam).integrableOn
  have hn : 0 ≤ᵐ[GwQ2.chi4.restrict s] GwQ1.ncx2LR lam :=
    Filter.Eventually.of_forall (GwQ1.ncx2LR_nonneg lam)
  have h1 := ofReal_integral_eq_lintegral_ofReal hi hn
  have h0 : 0 ≤ ∫ y in s, GwQ1.ncx2LR lam y ∂GwQ2.chi4 :=
    setIntegral_nonneg hs (fun y _ => GwQ1.ncx2LR_nonneg lam y)
  rw [measureReal_def, iblr_hN lam, withDensity_apply _ hs, ← h1, ENNReal.toReal_ofReal h0]

theorem ib_setIntegral_lr_Iic (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in Set.Iic t, GwQ1.ncx2LR lam y ∂GwQ2.chi4 = 1 - GwQ1.Qtail t lam := by
  rw [ib_setIntegral_lr lam measurableSet_Iic, ← Set.compl_Ioi,
    measureReal_compl measurableSet_Ioi, probReal_univ, measureReal_def, GwQ1.ncx2_Ioi lam ht]
  have hμ : 0 ≤ (lam : ℝ) / 2 := by positivity
  have hQ : 0 ≤ GwQ1.Qtail t lam :=
    tsum_nonneg fun j => mul_nonneg (GwQ1.poisW_nonneg hμ j) (GwQ1.chiSf_nonneg _ ht)
  rw [ENNReal.toReal_ofReal hQ]

end GwPaper.Ik
