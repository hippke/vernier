-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs
import GwQ4.Gauss

/-!
# Ch: radial integrals of the standard Gaussian on ℝ⁴

`E[h(|x|) 1{|x|² ≥ y²}] = ∫_y^∞ h(r) r³ e^{-r²/2}/2 dr` for `x ~ N(0, I₄)` (chi-4 law of `|x|`).

## Proof plan
* `twoF x = (x₀² + x₁²) + (x₂² + x₃²)`; each pair is `Exp(1/2)` under `N(0, I₂)` (2-D polar coordinates:
  `integral_comp_polarCoord_symm`, or the known law of `χ²₂`), the two pairs are independent (product measure), so
  `twoF x` has density `(s/4) e^{-s/2}` on `(0,∞)` (convolution of two exponentials; Mathlib `gammaMeasure 2 (1/2)`
  if available, else direct Fubini). Existing project lemmas may help: `GwQ1` (chi-square/Erlang survival) and
  `GwPaper/MxChi4Moments.lean`.
* Change of variables `s = r²` (`integral_comp_rpow_Ioi`/`MeasureTheory.integral_comp_mul_deriv_Ioi`): density of
  `r = √s` is `r³ e^{-r²/2}/2`.
* `lintegral` of `ofReal (h (chRad x)) · 1{y² ≤ twoF x}` equals `ofReal` of the Bochner integral by
  `ofReal_integral_eq_lintegral_ofReal` (nonnegativity `hpos`, integrability `hint`); the boundary `{r = y}` is null.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ch_radial (h : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y) (hh : ContinuousOn h (Ici y))
    (hpos : ∀ r, y ≤ r → 0 ≤ h r)
    (hint : IntegrableOn (fun r => h r * (r ^ 3 * Real.exp (-(r ^ 2) / 2) / 2)) (Ioi y)) :
    ∫⁻ x, ENNReal.ofReal (h (chRad x)) * (if y ^ 2 ≤ twoF x then 1 else 0) ∂(chStd (Fin 4)) =
      ENNReal.ofReal (chChiTail h y) := by
  classical
  -- measurable modification of `h`
  set h' : ℝ → ℝ := (Ici y).piecewise h 0 with hh'
  have hh'm : Measurable h' :=
    ContinuousOn.measurable_piecewise hh continuousOn_const measurableSet_Ici
  set G : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (h' (Real.sqrt s)) * (if y ^ 2 ≤ s then 1 else 0)
    with hG
  have hGm : Measurable G := by
    refine (ENNReal.measurable_ofReal.comp (hh'm.comp (by fun_prop : Measurable Real.sqrt))).mul ?_
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const
  have hkey : ∀ x : Fin 4 → ℝ,
      ENNReal.ofReal (h (chRad x)) * (if y ^ 2 ≤ twoF x then 1 else 0) = G (twoF x) := by
    intro x
    by_cases hx : y ^ 2 ≤ twoF x
    · have : y ≤ chRad x := (Real.le_sqrt hy (le_trans (sq_nonneg y) hx)).2 hx
      have h2 : h' (chRad x) = h (chRad x) := by simp [hh', this]
      simp only [hG, hx, ite_true, chRad] at h2 ⊢
      rw [h2]
    · simp [hG, hx]
  have hlaw : (chStd (Fin 4)).map twoF = GwQ1.chi2 1 := by
    have := GwQ1.law_sumsq_eq_ncx2 (fun _ => (0:ℝ)) 0 (by simp)
    have e : (twoF : (Fin 4 → ℝ) → ℝ) = fun x => ∑ k, (x k + (fun _ => (0:ℝ)) k) ^ 2 := by
      funext x; simp [twoF]
    rw [e]
    simpa [chStd, GwQ1.ncx2_zero] using this
  have htwoF : Measurable (twoF : (Fin 4 → ℝ) → ℝ) := by
    unfold twoF; fun_prop
  simp_rw [hkey]
  rw [← lintegral_map hGm htwoF, hlaw]
  have hdm : Measurable (fun x : ℝ => ENNReal.ofReal (GwQ1.chiDens 1 x)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold GwQ1.chiDens GwQ1.densF
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    fun_prop
  have h1 : ∫⁻ s, G s ∂GwQ1.chi2 1 =
      ∫⁻ s in Ioi (y ^ 2), ENNReal.ofReal (h (Real.sqrt s)) * ENNReal.ofReal (GwQ1.chiDens 1 s) := by
    rw [GwQ1.chi2, lintegral_withDensity_eq_lintegral_mul _ hdm hGm]
    rw [setLIntegral_congr Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun s => ?_
    by_cases hs : y ^ 2 ≤ s
    · have : y ≤ Real.sqrt s := (Real.le_sqrt hy (le_trans (sq_nonneg y) hs)).2 hs
      have h2 : h' (Real.sqrt s) = h (Real.sqrt s) := by simp [hh', this]
      simp [hG, hs, h2, Set.indicator, mul_comm]
    · simp [hG, hs, Set.indicator]
  have himg : Ioi (y ^ 2) = (fun r : ℝ => r ^ 2) '' Ioi y := by
    ext s
    simp only [mem_Ioi, mem_image]
    constructor
    · intro hs
      refine ⟨Real.sqrt s, ?_, Real.sq_sqrt (le_trans (sq_nonneg y) hs.le)⟩
      exact (Real.lt_sqrt hy).2 hs
    · rintro ⟨r, hr, rfl⟩
      exact pow_lt_pow_left₀ hr hy two_ne_zero
  have h3 : ∫⁻ s in Ioi (y ^ 2), ENNReal.ofReal (h (Real.sqrt s)) * ENNReal.ofReal (GwQ1.chiDens 1 s) =
      ∫⁻ r in Ioi y, ENNReal.ofReal (h r * (r ^ 3 * Real.exp (-(r ^ 2) / 2) / 2)) := by
    rw [himg, lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun r => 2 * r) measurableSet_Ioi
      (fun r _ => by simpa using ((hasDerivAt_pow 2 r).hasDerivWithinAt))
      (fun a ha b hb hab => by
        have ha' : 0 ≤ a := hy.trans (le_of_lt ha)
        have hb' : 0 ≤ b := hy.trans (le_of_lt hb)
        exact (sq_eq_sq₀ ha' hb').1 hab)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 < r := lt_of_le_of_lt hy hr
    have hhr : 0 ≤ h r := hpos r (le_of_lt hr)
    have hsq : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr0.le
    simp only [hsq]
    have hd : GwQ1.chiDens 1 (r ^ 2) = Real.exp (-(r ^ 2) / 2) * (r ^ 2 / 2) / 2 := by
      have : 0 < r ^ 2 := by positivity
      simp only [GwQ1.chiDens, GwQ1.densF, this, ite_true]
      simp [Nat.factorial, neg_div]
    have hd0 : 0 ≤ GwQ1.chiDens 1 (r ^ 2) := by rw [hd]; positivity
    rw [← ENNReal.ofReal_mul hhr, ← ENNReal.ofReal_mul (abs_nonneg _), hd, abs_of_pos (by positivity)]
    congr 1
    ring
  rw [h1, h3, chChiTail]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => by
      have hr0 : 0 < r := lt_of_le_of_lt hy hr
      have := hpos r (le_of_lt hr)
      positivity))).symm

end GwPaper.Cr
