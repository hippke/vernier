-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhDuality
import GwExponent.Algebra.YhHolder

/-!
# Yh package: the first duality step `∫_{box} |E f|³ ≤ ‖f‖₂ (∫_{supp f} |φ̂ ∘ F|²)^{1/2}`, `φ = yhTest f L'`

Source: the duality form of EXTENSION.md sect. C (brief, plan item 2: "for test `φ`, `∫ E f φ̄ = ∫ f(x) conj(φ̂(F x)) dx`").
The test function is `φ = 1_{box} · E f · |E f|`, so `E f · φ̄ = 1_{box} |E f|³` and `∫ |φ|^{3/2} = ∫_{box} |E f|³`.

* `yh_box_measurable`: `yeBox L` is measurable (`measurableSet_Icc.prod`).
* `yh_box_volume`: `volume (yeBox L) = ofReal ((2L)³)` for `L ≥ 0` (`Measure.volume_eq_prod`, `Measure.prod_prod`,
  `Real.volume_Icc`, `ENNReal.ofReal_mul`, `ring_nf`).
* `yh_test_props`: measurable (`yh_ext_continuous`, `Measurable.indicator`), bounded by `(∫ ‖f‖)²` (`yh_ext_norm_le`,
  `Set.indicator_apply`, `norm_mul`, `Complex.norm_real`), vanishes off the box (`Set.indicator_of_not_mem`), integrable
  (`yh_bdd_integrable` with `S = yeBox L`, finite volume by `yh_box_volume`).
* `yh_test_norm`: `‖yhTest f L y‖ₑ^{3/2} = 1_{box} ‖E f‖ₑ³` pointwise (`enorm_mul`, `‖(r : ℂ)‖ₑ = ‖r‖ₑ` for real `r ≥ 0`,
  `(x · x)^{3/2} = x³` by `← ENNReal.rpow_natCast`, `← ENNReal.rpow_add`/`ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_mul`);
  then `lintegral_indicator`.
* `yh_unit_dual`. Plan (about 120 lines):
  1. `E f λ · conj (φ λ) = 1_{box}(λ) · ((‖E f λ‖³ : ℝ) : ℂ)` (`Complex.mul_conj`, `Complex.normSq_eq_norm_sq`,
     `Complex.conj_ofReal`). Hence `∫ E f · φ̄ = ((∫ 1_{box} ‖E f‖³ : ℝ) : ℂ)` (`integral_ofReal`), and its `‖·‖ₑ` equals
     `∫⁻_{box} ‖E f‖ₑ³` (`Real.enorm_of_nonneg` with `integral_nonneg`, `ofReal_integral_eq_lintegral_ofReal`, integrability:
     continuous `E f` bounded on the finite-volume box, `ENNReal.ofReal_pow`, `ofReal_norm_eq_enorm`, `ENNReal.rpow_natCast`).
  2. `yh_duality volume (yeF yeEps4) (yh_yeF_continuous _).measurable f hf1 φ ...` turns it into
     `‖∫ f · conj(kerFT φ (F x))‖ₑ`; since `f = 0` off `S`, the integral is over `volume.restrict S`
     (`setIntegral_eq_integral_of_forall_compl_eq_zero`, symm).
  3. `yh_pair_holder (volume.restrict S)` with `p = q = 2` (`Real.HolderConjugate.two_two` or by `constructor <;> norm_num`):
     `≤ (∫⁻_S ‖f‖ₑ²)^{1/2} (∫⁻_S ‖kerFT φ ∘ F‖ₑ²)^{1/2}`; `∫⁻_S ‖f‖ₑ² ≤ ∫⁻ ‖f‖ₑ²` (`setLIntegral_le_lintegral`);
     `ENNReal.rpow_two`/`ENNReal.rpow_natCast` to match `^ 2`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yh_box_measurable (L : ℝ) : MeasurableSet (yeBox L) := by
  unfold yeBox
  exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

theorem yh_box_volume (L : ℝ) (hL : 0 ≤ L) : volume (yeBox L) = ENNReal.ofReal ((2 * L) ^ 3) := by
  unfold yeBox
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Real.volume_Icc]
  have h : L - -L = 2 * L := by ring
  rw [h, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- `E f` is continuous for integrable `f`. -/
private lemma yh_extf_continuous (f : (Fin 4 → ℝ) → ℂ) (hf : Integrable f) :
    Continuous (yeExt yeEps4 f) :=
  yh_ext_continuous volume (yeF yeEps4) (yh_yeF_continuous _).measurable f hf

/-- `‖E f‖ ≤ ∫ ‖f‖`. -/
private lemma yh_extf_norm_le (f : (Fin 4 → ℝ) → ℂ) (lam : ℝ × ℝ × ℝ) :
    ‖yeExt yeEps4 f lam‖ ≤ ∫ x, ‖f x‖ :=
  yh_ext_norm_le volume (yeF yeEps4) f lam

theorem yh_test_props (f : (Fin 4 → ℝ) → ℂ) (hf : Integrable f) (L : ℝ) (hL : 0 ≤ L) :
    Measurable (yhTest f L) ∧ (∀ y, ‖yhTest f L y‖ ≤ (∫ x, ‖f x‖) ^ 2) ∧
      (∀ y, y ∉ yeBox L → yhTest f L y = 0) ∧ Integrable (yhTest f L) := by
  have hc := yh_extf_continuous f hf
  have hm : Measurable (yhTest f L) := by
    unfold yhTest
    refine Measurable.indicator ?_ (yh_box_measurable L)
    exact hc.measurable.mul (Complex.measurable_ofReal.comp hc.norm.measurable)
  have hb : ∀ y, ‖yhTest f L y‖ ≤ (∫ x, ‖f x‖) ^ 2 := by
    intro y
    unfold yhTest
    by_cases hy : y ∈ yeBox L
    · rw [Set.indicator_of_mem hy, norm_mul, Complex.norm_real, norm_norm, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (yh_extf_norm_le f y) 2
    · rw [Set.indicator_of_notMem hy, norm_zero]; positivity
  have h0 : ∀ y, y ∉ yeBox L → yhTest f L y = 0 := by
    intro y hy
    unfold yhTest
    exact Set.indicator_of_notMem hy _
  refine ⟨hm, hb, h0, ?_⟩
  refine (yh_bdd_integrable volume (yeBox L) (yh_box_measurable L) ?_ _ hm.aestronglyMeasurable _ hb h0).1
  rw [yh_box_volume L hL]; exact ENNReal.ofReal_ne_top


/-- Pointwise form of `|φ|^{3/2} = 1_{box} |E f|³`. -/
private lemma yh_test_enorm_pt (f : (Fin 4 → ℝ) → ℂ) (L : ℝ) (y : ℝ × ℝ × ℝ) :
    ‖yhTest f L y‖ₑ ^ ((3 : ℝ) / 2) =
      (yeBox L).indicator (fun lam => ‖yeExt yeEps4 f lam‖ₑ ^ (3 : ℝ)) y := by
  unfold yhTest
  by_cases hy : y ∈ yeBox L
  · have hr : ‖((‖yeExt yeEps4 f y‖ : ℝ) : ℂ)‖ₑ = ‖yeExt yeEps4 f y‖ₑ := by
      rw [← eNorm_norm]; simp
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, eNorm_mul, hr,
      ← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, eNorm_zero]
    exact ENNReal.zero_rpow_of_pos (by norm_num)

theorem yh_test_norm (f : (Fin 4 → ℝ) → ℂ) (hf : Integrable f) (L : ℝ) :
    ∫⁻ y, ‖yhTest f L y‖ₑ ^ ((3 : ℝ) / 2) = ∫⁻ lam in yeBox L, ‖yeExt yeEps4 f lam‖ₑ ^ (3 : ℝ) := by
  have hc := yh_extf_continuous f hf
  simp_rw [yh_test_enorm_pt]
  rw [lintegral_indicator (yh_box_measurable L)]


/-- Pointwise: `E f · conj φ = 1_{box} ‖E f‖³` (as a complex number). -/
private lemma yh_pairing_pt (f : (Fin 4 → ℝ) → ℂ) (L : ℝ) (y : ℝ × ℝ × ℝ) :
    yeExt yeEps4 f y * starRingEnd ℂ (yhTest f L y) =
      (yeBox L).indicator (fun lam => (((‖yeExt yeEps4 f lam‖ ^ 3 : ℝ)) : ℂ)) y := by
  unfold yhTest
  by_cases hy : y ∈ yeBox L
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, map_mul, Complex.conj_ofReal]
    set z := yeExt yeEps4 f y
    have h2 : z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc z * ((starRingEnd ℂ) z * ((‖z‖ : ℝ) : ℂ)) = (z * (starRingEnd ℂ) z) * ((‖z‖ : ℝ) : ℂ) := by ring
      _ = _ := by rw [h2]; push_cast; ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, map_zero, mul_zero]

/-- The complex pairing `∫ E f · conj φ` has `‖·‖ₑ` equal to `∫⁻_{box} ‖E f‖ₑ³`. -/
private lemma yh_pairing_enorm (f : (Fin 4 → ℝ) → ℂ) (hf : Integrable f) (L : ℝ) (hL : 0 ≤ L) :
    ‖∫ lam, yeExt yeEps4 f lam * starRingEnd ℂ (yhTest f L lam)‖ₑ =
      ∫⁻ lam in yeBox L, ‖yeExt yeEps4 f lam‖ₑ ^ (3 : ℝ) := by
  have hc := yh_extf_continuous f hf
  simp_rw [yh_pairing_pt]
  rw [integral_indicator (yh_box_measurable L), integral_complex_ofReal]
  have : IsFiniteMeasure (volume.restrict (yeBox L)) := by
    refine isFiniteMeasure_restrict.mpr ?_
    rw [yh_box_volume L hL]; exact ENNReal.ofReal_ne_top
  have hint : Integrable (fun lam => ‖yeExt yeEps4 f lam‖ ^ 3) (volume.restrict (yeBox L)) := by
    refine Integrable.of_bound (hc.norm.pow 3).aestronglyMeasurable ((∫ x, ‖f x‖) ^ 3) ?_
    refine ae_of_all _ fun lam => ?_
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (yh_extf_norm_le f lam) 3
  have hnn : 0 ≤ ∫ lam in yeBox L, ‖yeExt yeEps4 f lam‖ ^ 3 :=
    integral_nonneg fun lam => by positivity
  have hr : ∀ r : ℝ, ‖(r : ℂ)‖ₑ = ‖r‖ₑ := fun r => by rw [← eNorm_norm]; simp
  rw [hr, Real.eNorm_of_nonneg hnn,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun lam => by positivity)]
  refine lintegral_congr fun lam => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
  norm_num


theorem yh_unit_dual (f : (Fin 4 → ℝ) → ℂ) (hf1 : Integrable f) (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S)
    (hfS : ∀ x, x ∉ S → f x = 0) (L : ℝ) (hL : 0 ≤ L) :
    ∫⁻ lam in yeBox L, ‖yeExt yeEps4 f lam‖ₑ ^ (3 : ℝ) ≤
      (∫⁻ x, ‖f x‖ₑ ^ 2) ^ ((1 : ℝ) / 2) *
        (∫⁻ x in S, ‖OneSided.kerFT (yhTest f L) (yeF yeEps4 x)‖ₑ ^ 2) ^ ((1 : ℝ) / 2) := by
  obtain ⟨hm, -, -, hint⟩ := yh_test_props f hf1 L hL
  rw [← yh_pairing_enorm f hf1 L hL]
  have hdual := yh_duality volume (yeF yeEps4) (yh_yeF_continuous _).measurable f hf1 (yhTest f L) hm hint
  have hdual' : ∫ lam, yeExt yeEps4 f lam * starRingEnd ℂ (yhTest f L lam) =
      ∫ x, f x * starRingEnd ℂ (OneSided.kerFT (yhTest f L) (yeF yeEps4 x)) := hdual
  rw [hdual', ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun x hx => by
    rw [hfS x hx, zero_mul])]
  have hK : Continuous fun x => OneSided.kerFT (yhTest f L) (yeF yeEps4 x) :=
    (yh_kerFT_continuous _ hint).comp (yh_yeF_continuous _)
  have key := yh_pair_holder (volume.restrict S) f
    (fun x => OneSided.kerFT (yhTest f L) (yeF yeEps4 x)) hf1.aemeasurable.restrict hK.measurable.aemeasurable 2 2
    Real.HolderConjugate.two_two
  have hle : (∫⁻ x in S, ‖f x‖ₑ ^ 2) ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
  simp_rw [ENNReal.rpow_two] at key
  exact key.trans (mul_le_mul' (ENNReal.rpow_le_rpow hle (by norm_num)) le_rfl)

end GwExponent.Algebra
