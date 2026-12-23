-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrTailMono
import GwExponent.Algebra.XrScalarB

/-!
# Margin bound for one weighted `χ²₁` term (package `XrChi2`)

Source: G1CORNER.md sect. 2, step (2) (`chi2_hazard_margin`, Lean-ready piece 1).
For `a > 0`, `u ≥ 0`, every `s`, with `v = u/a`:
`P(s - u ≤ a g²) ≤ exp(v/2 + √v) · P(s ≤ a g²)`, `g ~ N(0,1)`.

* `xr_chi2_set_eq`: for `a > 0`, `s > 0`: `P(s ≤ a g²) = 2 Φ̄(√(s/a))`.
* `xr_chi2_margin`: the margin bound (as an inequality of measures, `ENNReal`).

Proof plan.
* Set equality: `{y | s ≤ a y²} = Ici c ∪ Iic (-c)`, `c = √(s/a) > 0` (`Real.le_sqrt`, `Real.sqrt_le_left`,
  `sq_le_sq'`, `abs_le`); disjoint; `measure_union`; `gaussianReal_map_neg` (`(gaussianReal 0 1).map Neg.neg =
  gaussianReal 0 1`) and `Measure.map_apply` give `P(Iic (-c)) = P(Ici c)`; `ENNReal.toReal_add`.
* Margin, three cases (`v := u/a`):
  (i) `s ≤ 0`: the right set is `univ` (`a y² ≥ 0`), measure 1; the left measure is `≤ 1 ≤ exp(·)`
      (`prob_le_one`, `Real.one_le_exp`).
  (ii) `0 < s ≤ u`: left `≤ 1`; right `= exp(v/2 + √v) · 2Φ̄(√(s/a)) ≥ exp(v/2+√v) exp(-(s/(2a) + √(s/a))) ≥ 1`
      by `xrTail_lower` and `s/a ≤ v`, `√(s/a) ≤ √v` (`Real.sqrt_le_sqrt`, `div_le_div_of_nonneg_right`).
  (iii) `u < s`: both sets via `xr_chi2_set_eq` with `y₁ = √((s-u)/a) ≤ y₂ = √(s/a)`; `xrTail_ratio`;
      `y₂² - y₁² = v` (`Real.sq_sqrt`), `y₂ - y₁ ≤ √v` (`xr_sqrt_sub_le` with `s/a`, `v`, `(s-u)/a = s/a - v`).
  Convert with `ENNReal.ofReal_mul`, `ENNReal.ofReal_toReal` (`measure_ne_top`).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- The set `{y | s ≤ a y²}` is `Ici c ∪ Iic (-c)` with `c = √(s/a)`. -/
private lemma set_eq_union {a s : ℝ} (ha : 0 < a) :
    {y : ℝ | s ≤ a * y ^ 2} = Set.Ici (Real.sqrt (s / a)) ∪ Set.Iic (-Real.sqrt (s / a)) := by
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic]
  have h1 : s ≤ a * y ^ 2 ↔ s / a ≤ y ^ 2 := by
    rw [div_le_iff₀ ha, mul_comm]
  rw [h1]
  constructor
  · intro h
    have : Real.sqrt (s / a) ≤ |y| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h
    rcases le_abs'.mp this with h2 | h2
    · right; linarith
    · left; exact h2
  · intro h
    have hc : 0 ≤ Real.sqrt (s / a) := Real.sqrt_nonneg _
    rcases h with h | h
    · by_cases hs : s / a ≤ 0
      · exact hs.trans (sq_nonneg y)
      · push_neg at hs
        calc s / a = Real.sqrt (s / a) ^ 2 := (Real.sq_sqrt hs.le).symm
          _ ≤ y ^ 2 := pow_le_pow_left₀ hc h 2
    · by_cases hs : s / a ≤ 0
      · exact hs.trans (sq_nonneg y)
      · push_neg at hs
        calc s / a = Real.sqrt (s / a) ^ 2 := (Real.sq_sqrt hs.le).symm
          _ ≤ y ^ 2 := by nlinarith

/-- By symmetry the lower Gaussian tail equals the upper tail. -/
private lemma iic_neg_eq (c : ℝ) :
    gaussianReal 0 1 (Set.Iic (-c)) = gaussianReal 0 1 (Set.Ici c) := by
  have h := gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal))
  rw [neg_zero] at h
  have : gaussianReal 0 1 (Set.Iic (-c)) =
      ((gaussianReal 0 1).map (fun x : ℝ => -x)) (Set.Iic (-c)) := by rw [h]
  rw [this, Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext y
  simp [neg_le_neg_iff]

theorem xr_chi2_set_eq {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    (gaussianReal 0 1 {y | s ≤ a * y ^ 2}).toReal = 2 * xrTail (Real.sqrt (s / a)) := by
  have hc : 0 < Real.sqrt (s / a) := Real.sqrt_pos.mpr (div_pos hs ha)
  rw [set_eq_union ha, measure_union _ measurableSet_Iic, iic_neg_eq,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  · unfold xrTail; ring
  · rw [Set.disjoint_left]
    intro y h1 h2
    simp only [Set.mem_Ici, Set.mem_Iic] at h1 h2
    linarith

/-- The measure of `{y | s ≤ a y²}` for `s > 0` as an `ofReal`. -/
private lemma meas_eq {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    gaussianReal 0 1 {y | s ≤ a * y ^ 2} = ENNReal.ofReal (2 * xrTail (Real.sqrt (s / a))) := by
  rw [← xr_chi2_set_eq ha hs, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem xr_chi2_margin {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (s : ℝ) :
    gaussianReal 0 1 {y | s - u ≤ a * y ^ 2} ≤
      ENNReal.ofReal (Real.exp (u / (2 * a) + Real.sqrt (u / a))) *
        gaussianReal 0 1 {y | s ≤ a * y ^ 2} := by
  set v := u / a with hv
  have hv0 : 0 ≤ v := div_nonneg hu ha.le
  have hE : u / (2 * a) = v / 2 := by rw [hv]; field_simp
  rw [hE]
  set E := Real.exp (v / 2 + Real.sqrt v) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hEpos : 0 < E := Real.exp_pos _
  have hle1 : ∀ S : Set ℝ, gaussianReal 0 1 S ≤ 1 := fun S => prob_le_one
  by_cases hs : s ≤ 0
  · -- right set is everything
    have : {y : ℝ | s ≤ a * y ^ 2} = Set.univ := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact hs.trans (by positivity)
    rw [this, measure_univ, mul_one]
    refine (hle1 _).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hE1
  push_neg at hs
  by_cases hsu : s ≤ u
  · -- left measure ≤ 1 ≤ right
    refine (hle1 _).trans ?_
    rw [meas_eq ha hs, ← ENNReal.ofReal_mul hEpos.le, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hy2 : Real.sqrt (s / a) ^ 2 ≤ v := by
      rw [Real.sq_sqrt (div_pos hs ha).le]
      exact div_le_div_of_nonneg_right hsu ha.le
    have hy : Real.sqrt (s / a) ≤ Real.sqrt v :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsu ha.le)
    have hl := xrTail_lower (Real.sqrt_nonneg (s / a))
    have h3 : Real.exp (-(v / 2 + Real.sqrt v)) ≤ Real.exp (-(Real.sqrt (s / a) ^ 2 / 2 + Real.sqrt (s / a))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h4 : E * Real.exp (-(v / 2 + Real.sqrt v)) = 1 := by
      rw [hEdef, ← Real.exp_add]; simp
    calc (1 : ℝ) = E * Real.exp (-(v / 2 + Real.sqrt v)) := h4.symm
      _ ≤ E * (2 * xrTail (Real.sqrt (s / a))) := by
        apply mul_le_mul_of_nonneg_left _ hEpos.le
        linarith
  · push_neg at hsu
    have hsu' : 0 < s - u := by linarith
    rw [meas_eq ha hs, meas_eq ha hsu', ← ENNReal.ofReal_mul hEpos.le]
    apply ENNReal.ofReal_le_ofReal
    set y₁ := Real.sqrt ((s - u) / a) with hy1
    set y₂ := Real.sqrt (s / a) with hy2
    have hy10 : 0 ≤ y₁ := Real.sqrt_nonneg _
    have hy12 : y₁ ≤ y₂ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) ha.le)
    have hsq : y₂ ^ 2 - y₁ ^ 2 = v := by
      rw [hy1, hy2, Real.sq_sqrt (div_pos hs ha).le, Real.sq_sqrt (div_pos hsu' ha).le, hv]
      field_simp; ring
    have hdiff : y₂ - y₁ ≤ Real.sqrt v := by
      have := xr_sqrt_sub_le (s := s / a) (v := v) hv0 (by
        have : v ≤ s / a := by rw [hv]; exact div_le_div_of_nonneg_right hsu.le ha.le
        exact this)
      have e : s / a - v = (s - u) / a := by rw [hv]; field_simp
      rw [e] at this
      exact this
    have hr := xrTail_ratio hy10 hy12
    have : Real.exp ((y₂ ^ 2 - y₁ ^ 2) / 2 + (y₂ - y₁)) ≤ E := by
      rw [hsq, hEdef]
      exact Real.exp_le_exp.mpr (by linarith)
    have hT : 0 ≤ xrTail y₂ := ENNReal.toReal_nonneg
    calc 2 * xrTail y₁ ≤ 2 * (Real.exp ((y₂ ^ 2 - y₁ ^ 2) / 2 + (y₂ - y₁)) * xrTail y₂) := by linarith
      _ ≤ 2 * (E * xrTail y₂) := by
        have := mul_le_mul_of_nonneg_right this hT
        linarith
      _ = E * (2 * xrTail y₂) := by ring

end GwExponent.Algebra
