-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdArc

/-!
# Part Yd, package YdWbasic: elementary one-dimensional integrals and a log inequality

Statements (all used by the `L²` bound of `W`):
* `yd_inv_sqrt_sym`: `∫_{[b-r, b+r]} |v - b|^{-1/2} dv ≤ 4√r`;
* `yd_log_annulus`: `∫_{r ≤ |v-b| ≤ R} |v - b|⁻¹ dv ≤ 2 log(R/r)` (`0 < r ≤ R`);
* `yd_tail_pow`: `∫_{v > X} v^{-3/2} dv ≤ 2/√X` (`X > 0`);
* `yd_log_sq_le`: `log(1 + y)² ≤ 16 (1 + √y)` (`y ≥ 0`).
Source: none (new elementary tools replacing Young's inequality of EXTENSION.md sect. C, see the report).

Proof plan.
* `yd_inv_sqrt_sym`: translate by `b` (`← lintegral_indicator`, `lintegral_add_right_eq_self` with the indicator,
  or `MeasurePreserving.setLIntegral_comp_preimage` for `v ↦ v - b`); then `Icc (-r) r ⊆ Iio 0 ∪ {0} ∪ Ioi 0`
  up to the null endpoints; reflect the negative half (`lintegral_neg_eq_self` with indicators, or
  `Measure.IsNegInvariant`); each half is `∫⁻ t in Ioo 0 r, ofReal (1/√t) = ofReal (2√r)` by
  `yd_inv_sqrt_lintegral` (`Ioo` vs `Icc`/`Ioc`: `Ioo_ae_eq_Icc`, `setLIntegral_congr`). Sum `≤ 4√r`
  (`lintegral_union_le`, `ENNReal.ofReal_add`).
* `yd_log_annulus`: translate by `b` as above; the set is `Icc (-R) (-r) ∪ Icc r R`; reflect; on `Ioo r R`
  `yd_nonneg_ftc_lintegral` with `F = Real.log`, `f' x = 1/x` (`Real.hasDerivAt_log`, `one_div`, continuity of
  `log` on `Icc r R` from `Real.continuousOn_log.mono`), value `log R - log r = log (R/r)` (`Real.log_div`).
* `yd_tail_pow`: `lintegral` over `Ioi X` as a monotone limit, or directly: `integral_Ioi_of_hasDerivAt_of_nonneg'`
  with `F v = -2/√v`, `F' v = 1/(v √v)` (`HasDerivAt` of `v ↦ (√v)⁻¹`: `Real.hasDerivAt_sqrt`, `.inv`), `F → 0` at
  `atTop` (`tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop` or similar), then
  `ofReal_integral_eq_lintegral_ofReal` (integrability: `integrableOn_Ioi_deriv_of_nonneg'`). Value `2/√X`.
* `yd_log_sq_le`: let `q = √√(1+y) > 0`; `log (1+y) = 4 log q` (`Real.log_sqrt` twice, `1+y ≥ 1 > 0`);
  `log q ≤ q - 1 < q` (`Real.log_le_sub_one_of_pos`); `0 ≤ log (1+y)` (`Real.log_nonneg`), so
  `log(1+y)² ≤ 16 q² = 16 √(1+y)` (`Real.sq_sqrt`); `√(1+y) ≤ 1 + √y` (`Real.sqrt_le_sqrt`/`Real.sqrt_le_left`
  or square both sides: `(1 + √y)² = 1 + 2√y + y ≥ 1 + y`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- Right half of a symmetric shell integral. -/
private lemma yd_shell_right (g : ℝ → ℝ≥0∞) (hg : Measurable g) (b r R : ℝ) (hr : 0 ≤ r) :
    ∫⁻ v in Icc (b + r) (b + R), g |v - b| = ∫⁻ t in Icc r R, g t := by
  have hmp := measurePreserving_sub_right (volume : Measure ℝ) b
  have h := hmp.setLIntegral_comp_preimage (measurableSet_Icc (a := r) (b := R)) hg
  have hpre : (fun x : ℝ => x - b) ⁻¹' Icc r R = Icc (b + r) (b + R) := by
    ext x; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hpre] at h
  rw [← h]
  refine setLIntegral_congr_fun measurableSet_Icc (fun v hv => ?_)
  have : 0 ≤ v - b := by linarith [hv.1]
  simp [abs_of_nonneg this]

/-- Left half of a symmetric shell integral. -/
private lemma yd_shell_left (g : ℝ → ℝ≥0∞) (hg : Measurable g) (b r R : ℝ) (hr : 0 ≤ r) :
    ∫⁻ v in Icc (b - R) (b - r), g |v - b| = ∫⁻ t in Icc r R, g t := by
  have hmp := (volume : Measure ℝ).measurePreserving_sub_left b
  have h := hmp.setLIntegral_comp_preimage (measurableSet_Icc (a := r) (b := R)) hg
  have hpre : (fun x : ℝ => b - x) ⁻¹' Icc r R = Icc (b - R) (b - r) := by
    ext x; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hpre] at h
  rw [← h]
  refine setLIntegral_congr_fun measurableSet_Icc (fun v hv => ?_)
  have : v - b ≤ 0 := by linarith [hv.2]
  have h2 : |v - b| = b - v := by rw [abs_of_nonpos this]; ring
  rw [h2]

/-- A symmetric shell integral is at most twice the radial integral. -/
private lemma yd_shell_le (g : ℝ → ℝ≥0∞) (hg : Measurable g) (b r R : ℝ) (hr : 0 ≤ r) :
    ∫⁻ v in {v : ℝ | r ≤ |v - b| ∧ |v - b| ≤ R}, g |v - b| ≤ 2 * ∫⁻ t in Icc r R, g t := by
  have hsub : {v : ℝ | r ≤ |v - b| ∧ |v - b| ≤ R} ⊆ Icc (b - R) (b - r) ∪ Icc (b + r) (b + R) := by
    intro v hv
    obtain ⟨h1, h2⟩ := hv
    rcases le_total 0 (v - b) with h | h
    · rw [abs_of_nonneg h] at h1 h2
      right; constructor <;> linarith
    · rw [abs_of_nonpos h] at h1 h2
      left; constructor <;> linarith
  calc ∫⁻ v in {v : ℝ | r ≤ |v - b| ∧ |v - b| ≤ R}, g |v - b|
      ≤ ∫⁻ v in Icc (b - R) (b - r) ∪ Icc (b + r) (b + R), g |v - b| := lintegral_mono_set hsub
    _ ≤ (∫⁻ v in Icc (b - R) (b - r), g |v - b|) + ∫⁻ v in Icc (b + r) (b + R), g |v - b| :=
        lintegral_union_le _ _ _
    _ = 2 * ∫⁻ t in Icc r R, g t := by
        rw [yd_shell_left g hg b r R hr, yd_shell_right g hg b r R hr, two_mul]


/-- `∫_{|v-b| ≤ r} |v - b|^{-1/2} dv ≤ 4√r`. -/
theorem yd_inv_sqrt_sym (b r : ℝ) (hr : 0 < r) :
    ∫⁻ v in Icc (b - r) (b + r), ENNReal.ofReal (1 / Real.sqrt |v - b|) ≤
      ENNReal.ofReal (4 * Real.sqrt r) := by
  have hsub : Icc (b - r) (b + r) ⊆ {v : ℝ | 0 ≤ |v - b| ∧ |v - b| ≤ r} := by
    intro v hv
    refine ⟨abs_nonneg _, abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
  have hg : Measurable fun t : ℝ => ENNReal.ofReal (1 / Real.sqrt t) := by fun_prop
  have h1 := (lintegral_mono_set hsub).trans (yd_shell_le _ hg b 0 r le_rfl)
  have h2 : ∫⁻ t in Icc 0 r, ENNReal.ofReal (1 / Real.sqrt t) = ENNReal.ofReal (2 * Real.sqrt r) := by
    rw [← yd_inv_sqrt_lintegral hr]
    exact (setLIntegral_congr Ioo_ae_eq_Icc).symm
  refine h1.trans ?_
  rw [h2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  apply le_of_eq; congr 1; ring

/-- `∫_{r ≤ |v - b| ≤ R} |v - b|⁻¹ dv ≤ 2 log(R/r)`. -/
theorem yd_log_annulus (b r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    ∫⁻ v in {v : ℝ | r ≤ |v - b| ∧ |v - b| ≤ R}, ENNReal.ofReal (1 / |v - b|) ≤
      ENNReal.ofReal (2 * Real.log (R / r)) := by
  have hg : Measurable fun t : ℝ => ENNReal.ofReal (1 / t) := by fun_prop
  have h1 := yd_shell_le _ hg b r R hr.le
  have h2 : ∫⁻ t in Icc r R, ENNReal.ofReal (1 / t) = ENNReal.ofReal (Real.log R - Real.log r) := by
    rw [← yd_nonneg_ftc_lintegral hrR (F := Real.log) (f' := fun t => 1 / t)]
    · exact (setLIntegral_congr Ioo_ae_eq_Icc).symm
    · exact Real.continuousOn_log.mono (fun x hx => ne_of_gt (lt_of_lt_of_le hr hx.1))
    · intro x hx
      have := Real.hasDerivAt_log (ne_of_gt (hr.trans hx.1))
      simpa [one_div] using this
    · intro x hx
      have : 0 < x := hr.trans hx.1
      positivity
  refine h1.trans ?_
  rw [h2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    Real.log_div (by linarith) hr.ne']

/-- `∫_{v > X} v^{-3/2} dv ≤ 2/√X`. -/
theorem yd_tail_pow (X : ℝ) (hX : 0 < X) :
    ∫⁻ v in Ioi X, ENNReal.ofReal (1 / (v * Real.sqrt v)) ≤ ENNReal.ofReal (2 / Real.sqrt X) := by
  set g : ℝ → ℝ := fun v => -2 / Real.sqrt v with hgdef
  set g' : ℝ → ℝ := fun v => 1 / (v * Real.sqrt v) with hg'def
  have hderiv : ∀ x ∈ Ici X, HasDerivAt g (g' x) x := by
    intro x hx
    have hx0 : 0 < x := hX.trans_le hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have h := ((Real.hasDerivAt_sqrt hx0.ne').inv hs.ne').const_mul (-2)
    convert h using 1
    · ext v; simp [hgdef, div_eq_mul_inv]
    · have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
      simp only [hg'def]
      field_simp
      nlinarith [hsq]
  have hnonneg : ∀ x ∈ Ioi X, 0 ≤ g' x := fun x hx => by
    have hx0 : 0 < x := hX.trans hx
    have := Real.sqrt_pos.2 hx0
    simp only [hg'def]; positivity
  have hlim : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun v : ℝ => (Real.sqrt v)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    have h2 := h1.const_mul (-2)
    simp only [mul_zero] at h2
    refine h2.congr (fun v => ?_)
    simp [hgdef, div_eq_mul_inv]
  have hint : IntegrableOn g' (Ioi X) :=
    integrableOn_Ioi_deriv_of_nonneg (g := g) (l := 0)
      (hderiv X (mem_Ici.2 le_rfl)).continuousAt.continuousWithinAt
      (fun x hx => hderiv x (mem_Ici.2 (le_of_lt hx))) hnonneg hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hnonneg)), hval]
  apply le_of_eq; congr 1
  simp [hgdef, neg_div]

/-- `log(1 + y)² ≤ 16 (1 + √y)` for `y ≥ 0`. -/
theorem yd_log_sq_le (y : ℝ) (hy : 0 ≤ y) : Real.log (1 + y) ^ 2 ≤ 16 * (1 + Real.sqrt y) := by
  have h1 : (0 : ℝ) < 1 + y := by linarith
  set q := Real.sqrt (Real.sqrt (1 + y)) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (Real.sqrt_pos.2 h1)
  have hlog : Real.log (1 + y) = 4 * Real.log q := by
    rw [hq, Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt h1.le]; ring
  have hlq : Real.log q ≤ q := by linarith [Real.log_le_sub_one_of_pos hq0]
  have hlog0 : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith)
  have hlq0 : 0 ≤ Real.log q := by linarith
  have hq2 : q ^ 2 = Real.sqrt (1 + y) := by
    rw [hq, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hsq : Real.sqrt (1 + y) ≤ 1 + Real.sqrt y := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hy, Real.sqrt_nonneg y]
  calc Real.log (1 + y) ^ 2 = 16 * Real.log q ^ 2 := by rw [hlog]; ring
    _ ≤ 16 * q ^ 2 := by nlinarith
    _ ≤ 16 * (1 + Real.sqrt y) := by rw [hq2]; linarith

end GwExponent.Algebra
