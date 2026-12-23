-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqMgf1
import GwExponent.Algebra.XqScalar

/-!
# Part Xq: exponential tilt of a small Gaussian chaos (package `XqChaos`)

Source: `CROSSCORR.md` Thm CC Step 1. Independent `zᵢ ∼ N(0,1)` (`gNull σ`),
coefficients with `4 t |aᵢ| ≤ 1`, shift `m`:
  `E exp(t ∑ aᵢ ((zᵢ+mᵢ)² - 1)) = M(t) e^{φ}`,  `M(t) = ∏ e^{-t aᵢ}/√(1 - 2 t aᵢ)`,  `φ = ∑ t aᵢ mᵢ²/(1 - 2 t aᵢ)`;
hence (Markov, and `≤ 1`)  `P(x ≤ ∑ aᵢ((zᵢ+mᵢ)² - 1)) ≤ e^{max φ 0} min(1, e^{-t x} M(t))`.

Proof plan.
* `xq_chaos_integrable`: `Real.exp (t * ∑ ...) = ∏ᵢ Real.exp (t aᵢ ((zᵢ+mᵢ)² - 1))` (`Finset.mul_sum`, `Real.exp_sum`);
  `Integrable.fintype_prod (f := fun i y => Real.exp ((t * a i) * ((y + m i)^2 - 1)))` with
  `xq_mgf1_integrable` (`c = t aᵢ ≤ 1/4 < 1/2`: `t aᵢ ≤ t |aᵢ| ≤ 1/4`). `gNull σ` unfolds to `Measure.pi`.
* `xq_chaos_mgf`: same product form, `integral_fintype_prod_eq_prod`, `xq_mgf1` per factor, then
  `Finset.prod_mul_distrib` and `Real.exp_sum` for the `exp(φ)` factor (`c m²/(1-2c)` with `c = t aᵢ` is
  `t aᵢ mᵢ²/(1 - 2 t aᵢ)`; note `2 * (t * a i) = 2 * t * a i` by `ring`).
* `xq_chaos_tilt`: write `Y z = ∑ aᵢ ((zᵢ+mᵢ)² - 1)`. Pointwise `1{x ≤ Y z} ≤ exp(t (Y z - x))` (`t ≥ 0`,
  `Real.one_le_exp`); so `gNull σ {x ≤ Y} ≤ ∫⁻ ofReal(exp(t(Y - x)))` (`MeasureTheory.measure_le_lintegral`-style:
  `lintegral_indicator_one` + `lintegral_mono`, or `ProbabilityTheory.measure_ge_le_exp_mul_mgf` in real form)
  `= ofReal(e^{-tx} M e^{φ})` (`ofReal_integral_eq_lintegral_ofReal` with `xq_chaos_integrable`, then `xq_chaos_mgf`).
  Also `gNull σ _ ≤ 1` (`prob_le_one`; `gNull σ` is a probability measure: `Measure.pi` of probability measures).
  So the measure is `≤ ofReal (min 1 (e^{-tx} M e^{φ}))`; conclude with `xq_min_exp_le` (`c = e^{-tx} M ≥ 0`;
  `M ≥ 0` as a product of nonnegative terms).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace GwExponent.Algebra

variable {σ : Type*} [Fintype σ]

/-- The exponential of the chaos is the product of the one-dimensional exponentials. -/
private lemma xq_chaos_exp_eq (a m : σ → ℝ) (t : ℝ) (z : σ → ℝ) :
    Real.exp (t * ∑ i, a i * ((z i + m i) ^ 2 - 1)) =
      ∏ i, Real.exp ((t * a i) * ((z i + m i) ^ 2 - 1)) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← mul_assoc]

/-- `t aᵢ < 1/2` from `4 t |aᵢ| ≤ 1`. -/
private lemma xq_chaos_lt_half {t : ℝ} (ht : 0 ≤ t) {a : ℝ} (ha : 4 * t * |a| ≤ 1) :
    t * a < 1 / 2 := by
  have h1 : t * a ≤ t * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) ht
  linarith

theorem xq_chaos_integrable (a m : σ → ℝ) {t : ℝ} (ht : 0 ≤ t) (ha : ∀ i, 4 * t * |a i| ≤ 1) :
    Integrable (fun z : σ → ℝ => Real.exp (t * ∑ i, a i * ((z i + m i) ^ 2 - 1))) (gNull σ) := by
  simp_rw [xq_chaos_exp_eq]
  exact Integrable.fintype_prod (f := fun i (y : ℝ) => Real.exp ((t * a i) * ((y + m i) ^ 2 - 1)))
    (fun i => xq_mgf1_integrable (xq_chaos_lt_half ht (ha i)) (m i))

theorem xq_chaos_mgf (a m : σ → ℝ) {t : ℝ} (ht : 0 ≤ t) (ha : ∀ i, 4 * t * |a i| ≤ 1) :
    ∫ z, Real.exp (t * ∑ i, a i * ((z i + m i) ^ 2 - 1)) ∂(gNull σ) =
      (∏ i, Real.exp (-(t * a i)) / Real.sqrt (1 - 2 * t * a i)) *
        Real.exp (∑ i, t * a i * m i ^ 2 / (1 - 2 * t * a i)) := by
  simp_rw [xq_chaos_exp_eq]
  unfold gNull
  rw [integral_fintype_prod_eq_prod (f := fun i (y : ℝ) => Real.exp ((t * a i) * ((y + m i) ^ 2 - 1)))]
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [xq_mgf1 (xq_chaos_lt_half ht (ha i)) (m i)]
  have : 2 * (t * a i) = 2 * t * a i := by ring
  rw [this]

theorem xq_chaos_tilt (a m : σ → ℝ) {t : ℝ} (ht : 0 ≤ t) (ha : ∀ i, 4 * t * |a i| ≤ 1) (x : ℝ) :
    gNull σ {z | x ≤ ∑ i, a i * ((z i + m i) ^ 2 - 1)} ≤
      ENNReal.ofReal (Real.exp (max (∑ i, t * a i * m i ^ 2 / (1 - 2 * t * a i)) 0) *
        min 1 (Real.exp (-(t * x)) * ∏ i, Real.exp (-(t * a i)) / Real.sqrt (1 - 2 * t * a i))) := by
  set M : ℝ := ∏ i, Real.exp (-(t * a i)) / Real.sqrt (1 - 2 * t * a i) with hM
  set φ : ℝ := ∑ i, t * a i * m i ^ 2 / (1 - 2 * t * a i) with hφ
  set Y : (σ → ℝ) → ℝ := fun z => ∑ i, a i * ((z i + m i) ^ 2 - 1) with hY
  have hint := xq_chaos_integrable a m ht ha
  have hmgf := xq_chaos_mgf a m ht ha
  have hMnn : 0 ≤ M := by
    refine Finset.prod_nonneg fun i _ => ?_
    exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  -- the Markov step
  have hmarkov : gNull σ {z | x ≤ Y z} ≤ ENNReal.ofReal (Real.exp (-(t * x)) * M * Real.exp φ) := by
    have h1 : gNull σ {z | x ≤ Y z} ≤
        ∫⁻ z, ENNReal.ofReal (Real.exp (-(t * x)) * Real.exp (t * Y z)) ∂(gNull σ) := by
      calc gNull σ {z | x ≤ Y z}
          = ∫⁻ z, {z | x ≤ Y z}.indicator 1 z ∂(gNull σ) := by
            rw [lintegral_indicator_one₀]
            exact (measurableSet_le measurable_const (by simp only [hY]; fun_prop)).nullMeasurableSet
        _ ≤ _ := by
            refine lintegral_mono fun z => ?_
            by_cases hz : x ≤ Y z
            · simp only [Set.indicator, Set.mem_ofPred_eq, hz, ite_true, Pi.one_apply]
              rw [← Real.exp_add]
              refine ENNReal.one_le_ofReal.mpr (Real.one_le_exp ?_)
              nlinarith
            · simp [Set.indicator, hz]
    refine h1.trans (le_of_eq ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_const_mul, hmgf]; congr 1; rw [hM, hφ]; ring
    · exact hint.const_mul _
    · exact Filter.Eventually.of_forall fun z => by positivity
  have : IsProbabilityMeasure (gNull σ) := by unfold gNull; infer_instance
  have hprob : gNull σ {z | x ≤ Y z} ≤ 1 := prob_le_one
  have hfin : gNull σ {z | x ≤ Y z} ≤ ENNReal.ofReal (min 1 (Real.exp (-(t * x)) * M * Real.exp φ)) := by
    rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
    exact le_min hprob hmarkov
  refine hfin.trans (ENNReal.ofReal_le_ofReal ?_)
  have := xq_min_exp_le (c := Real.exp (-(t * x)) * M) (φ := φ) (by positivity)
  exact this

end GwExponent.Algebra
