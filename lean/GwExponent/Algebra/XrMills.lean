-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrDefs

/-!
# The Gaussian tail: derivative, value at 0, and the Mills-ratio bound (package `XrMills`)

Source: G1CORNER.md sect. 2, step (1) (Birnbaum's bound `Φ̄(y) ≥ 2φ(y)/(y + √(y²+4))`; only the weaker consequence
`φ(y) ≤ (y + 1) Φ̄(y)` for `y ≥ 0` is used, and it is proved here from scratch).
`xrTail y = P(N(0,1) ≥ y)`, `φ = gaussianPDFReal 0 1`.

* `xrTail_eq_integral`: `xrTail y = ∫ x in Set.Ioi y, φ x`.
* `xrTail_hasDerivAt`: `HasDerivAt xrTail (-φ y) y`.
* `xrTail_zero`: `xrTail 0 = 1/2`.
* `xr_mills`: `φ y ≤ (y + 1) * xrTail y` for `0 ≤ y`.

Proof plan.
* `gaussianReal_apply` (`gaussianReal μ v s = ∫⁻ x in s, gaussianPDF μ v x`) and `ofReal_integral_eq_lintegral_ofReal`
  (or `MeasureTheory.measureReal_def` + `ProbabilityTheory.gaussianReal_apply_eq_integral` if present), `Set.Ici` vs
  `Set.Ioi` differ by a null set (`Measure.restrict_congr_set Ioi_ae_eq_Ici`).
* Derivative: `∫_{Ioi y} φ = ∫_{Ioi 0} φ - ∫_0^y φ` (`intervalIntegral.integral_of_le`,
  `MeasureTheory.integral_Ioi_eq...`/`setIntegral_union`), then `intervalIntegral.integral_hasDerivAt_right`
  (`φ` continuous, `ProbabilityTheory.continuous_gaussianPDFReal`; integrable: `integrable_gaussianPDFReal`).
* Value at 0: symmetry `gaussianReal_map_neg` gives `P(X ≥ 0) = P(X ≤ 0)`, the two sets cover `ℝ` and meet in `{0}`
  (null: `noAtoms` of `gaussianReal` with `v ≠ 0`), total mass 1.
* Mills: `F(x) = -φ(x)/(x+1)` has `F'(x) = φ(x)(x² + x + 1)/(x+1)² ≤ φ(x)` on `x ≥ 0` (use `φ'(x) = -x φ(x)`,
  from `gaussianPDFReal` = `(√(2π))⁻¹ exp(-x²/2)`), `F(x) → 0` at `+∞` (`φ → 0`; `tendsto_exp_neg_atTop` style);
  `integral_Ioi_of_hasDerivAt_of_tendsto` gives `∫_{Ioi y} F' = φ(y)/(y+1)`; `setIntegral_mono_on` (`F' ≤ φ`, `F'`
  integrable on `Ioi y` as it is `≤ φ` and `≥ 0`) gives `φ(y)/(y+1) ≤ xrTail y`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- `P(X ≥ y)` as an integral of the density over `Ici y`. -/
private lemma tail_ici_eq (y : ℝ) :
    xrTail y = ∫ x in Set.Ici y, gaussianPDFReal 0 1 x := by
  unfold xrTail
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Ici (fun x _ => gaussianPDFReal_nonneg _ _ _)

theorem xrTail_eq_integral (y : ℝ) :
    xrTail y = ∫ x in Set.Ioi y, gaussianPDFReal 0 1 x := by
  rw [tail_ici_eq]
  exact setIntegral_congr_set Ioi_ae_eq_Ici.symm

/-- `xrTail y = ∫_{Ioi 0} φ - ∫_0^y φ`. -/
private lemma tail_split (y : ℝ) :
    xrTail y = (∫ x in Set.Ioi 0, gaussianPDFReal 0 1 x) - ∫ x in (0:ℝ)..y, gaussianPDFReal 0 1 x := by
  have hint : Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
  rw [xrTail_eq_integral, ← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn]
  have h1 : ∀ z : ℝ, ∫ x in Set.Ioi z, gaussianPDFReal 0 1 x
      = 1 - ∫ x in Set.Iic z, gaussianPDFReal 0 1 x := by
    intro z
    have := integral_add_compl (μ := volume) (measurableSet_Iic (a := z)) hint
    rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero, Set.compl_Iic] at this
    linarith
  rw [h1, h1]; ring

theorem xrTail_hasDerivAt (y : ℝ) : HasDerivAt xrTail (-gaussianPDFReal 0 1 y) y := by
  have hc : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)
  have h2 := h.const_sub (∫ x in Set.Ioi 0, gaussianPDFReal 0 1 x)
  have : xrTail = fun y => (∫ x in Set.Ioi 0, gaussianPDFReal 0 1 x) - ∫ x in (0:ℝ)..y, gaussianPDFReal 0 1 x :=
    funext tail_split
  rw [this]; simpa using h2

theorem xrTail_zero : xrTail 0 = 1 / 2 := by
  have hint : Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
  have hsym : ∫ x in Set.Iic 0, gaussianPDFReal 0 1 x = ∫ x in Set.Ioi 0, gaussianPDFReal 0 1 x := by
    have := integral_comp_neg_Iic (0:ℝ) (gaussianPDFReal 0 1)
    simp only [neg_zero] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Iic (fun x _ => ?_)
    simp [gaussianPDFReal]
  have := integral_add_compl (μ := volume) (measurableSet_Iic (a := (0:ℝ))) hint
  rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero, Set.compl_Iic, hsym] at this
  rw [xrTail_eq_integral]; linarith

/-- Derivative of the standard normal density: `φ' = -x φ`. -/
private lemma phi_hasDerivAt (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-x) x := by
    have := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * ((1 : NNReal) : ℝ))
    convert this using 1
    · funext z; simp
    · simp [id]; ring
  have h2 := (h1.exp).const_mul ((Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹)
  unfold gaussianPDFReal
  convert h2 using 1
  ring

/-- The auxiliary function `F(x) = -φ(x)/(x+1)` of the Mills-ratio proof. -/
private noncomputable def millsF (x : ℝ) : ℝ := -gaussianPDFReal 0 1 x / (x + 1)

private lemma millsF_hasDerivAt {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt millsF (gaussianPDFReal 0 1 x * ((x ^ 2 + x + 1) / (x + 1) ^ 2)) x := by
  have hx1 : x + 1 ≠ 0 := by positivity
  have h : HasDerivAt (fun x => -gaussianPDFReal 0 1 x / (x + 1))
      ((-(-x * gaussianPDFReal 0 1 x) * (x + 1) - (-gaussianPDFReal 0 1 x) * 1) / (x + 1) ^ 2) x :=
    ((phi_hasDerivAt x).neg).div ((hasDerivAt_id x).add_const 1) hx1
  unfold millsF
  convert h using 1
  field_simp
  ring

private lemma millsF_tendsto : Filter.Tendsto millsF Filter.atTop (nhds 0) := by
  have hphi : Filter.Tendsto (gaussianPDFReal 0 1) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ 2 / 2) Filter.atTop Filter.atTop := by
      apply Filter.Tendsto.atTop_div_const (by norm_num)
      exact Filter.tendsto_pow_atTop (by norm_num)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero).comp h1
    have h3 := h2.const_mul ((Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹)
    simp only [mul_zero] at h3
    refine h3.congr (fun x => ?_)
    simp only [Function.comp, gaussianPDFReal]
    congr 2
    simp; ring
  refine squeeze_zero_norm' ?_ hphi
  filter_upwards [Filter.eventually_ge_atTop 0] with x hx
  have hp := gaussianPDFReal_nonneg 0 1 x
  unfold millsF
  rw [norm_div, norm_neg, Real.norm_of_nonneg hp, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ x + 1)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem xr_mills {y : ℝ} (hy : 0 ≤ y) : gaussianPDFReal 0 1 y ≤ (y + 1) * xrTail y := by
  have hint : Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
  set f' : ℝ → ℝ := fun x => gaussianPDFReal 0 1 x * ((x ^ 2 + x + 1) / (x + 1) ^ 2) with hf'
  have hbd : ∀ x ∈ Set.Ioi y, f' x ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    have hx0 : 0 ≤ x := hy.trans (le_of_lt hx)
    have hp := gaussianPDFReal_nonneg 0 1 x
    have : (x ^ 2 + x + 1) / (x + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc f' x ≤ gaussianPDFReal 0 1 x * 1 := by
          exact mul_le_mul_of_nonneg_left this hp
      _ = _ := mul_one _
  have hnn : ∀ x ∈ Set.Ioi y, 0 ≤ f' x := by
    intro x hx
    have hx0 : 0 ≤ x := hy.trans (le_of_lt hx)
    have hp := gaussianPDFReal_nonneg 0 1 x
    exact mul_nonneg hp (by positivity)
  have hfint : IntegrableOn f' (Set.Ioi y) := by
    refine Integrable.mono' hint.integrableOn ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (measurable_gaussianPDFReal 0 1).mul (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (hnn x hx)]; exact hbd x hx
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' (f := millsF) (f' := f') (a := y) (m := 0)
    (fun x hx => millsF_hasDerivAt (hy.trans hx)) hfint millsF_tendsto
  have hle : ∫ x in Set.Ioi y, f' x ≤ ∫ x in Set.Ioi y, gaussianPDFReal 0 1 x :=
    setIntegral_mono_on hfint hint.integrableOn measurableSet_Ioi hbd
  rw [key, ← xrTail_eq_integral] at hle
  unfold millsF at hle
  have hy1 : (0:ℝ) < y + 1 := by positivity
  rw [zero_sub, neg_div, neg_neg, div_le_iff₀ hy1] at hle
  linarith

end GwExponent.Algebra
