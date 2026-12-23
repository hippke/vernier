-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussFejerLB

/-!
# Characteristic function of the Fejér reference law (package `GaussFejerChar`)

Source: GE.md Thm 2.1 Steps 2-3. Named hypothesis `hFT`: the Fourier transform of the Fejér density is the triangle,
`∫ ψ_{l3}(y) e(x y) dy = (1 - l3 |x|)₊` (classical; GE marks it [known]). Under `hFT` the reference law
`q = fejerRef` (a probability density) satisfies `|∫ q(λ) e(λ·d) dλ| ≤ (1 - l3 |d₃|)₊`, and `q ≥ 4/(π² l1 l2 l3)` on the box.

Proof plan.
* `fejerDens_integrable` (from `hFT` at `x = 0`: `∫ ψ = 1 ≠ 0`, so `ψ` is integrable, `MeasureTheory.Integrable` by
  contradiction with `integral_undef`; work with the real part, `integral_ofReal`), `fejerDens_integral_one`.
* `fejerRef_ge_on_box`: on `labelBox`, both indicators equal `1/l_r` and `|λ3 - (a3 + l3/2)| ≤ l3/2`
  (`abs_sub_le_iff`, `Set.mem_Icc`); `fejer_lb`.
* `fejerRef_char`: `eC (dot3 λ d) = eC (λ1 d1) eC (λ2 d2) eC (λ3 d3)` (`Complex.exp_add`, unfold `dot3`); the integrand is a
  product of functions of `λ1`, `λ2`, `λ3`; `volume` on `ℝ × ℝ × ℝ` is the product measure (`MeasureTheory.Measure.volume_eq_prod`);
  `MeasureTheory.integral_prod_mul` twice. First two factors: `‖∫ (1/l) 1_I e(λ d)‖ ≤ ∫ (1/l) 1_I = 1`
  (`norm_integral_le_integral_norm`, `integral_indicator`, `Real.volume_Icc`). Third factor: translate `λ3 = y + c3`
  (`MeasureTheory.integral_add_right_eq_self`), `eC((y + c3) d3) = eC(c3 d3) eC(y d3)`, `‖eC(·)‖ = 1`, then `hFT d3`;
  `‖((max 0 _ : ℝ) : ℂ)‖ = max 0 _` (`Complex.norm_real`, `abs_of_nonneg`).
-/

open MeasureTheory

namespace GwExponent.Algebra

/-- The Fourier transform of the Fejér density (named hypothesis, classical). -/
def FejerFT (l : ℝ) : Prop :=
  ∀ x : ℝ, ∫ y, ((fejerDens l y : ℝ) : ℂ) * eC (x * y) = ((max 0 (1 - l * |x|) : ℝ) : ℂ)

/-- `e(0 · y) = 1`. -/
private theorem eC_zero_mul (y : ℝ) : eC (0 * y) = 1 := by
  simp [eC]

theorem fejerDens_integrable {l : ℝ} (hl : 0 < l) (hFT : FejerFT l) :
    Integrable (fun y => fejerDens l y) := by
  by_contra hnot
  have h0 := hFT 0
  simp only [eC_zero_mul, mul_one, abs_zero, mul_zero, sub_zero] at h0
  rw [integral_complex_ofReal, integral_undef hnot] at h0
  norm_num at h0

theorem fejerRef_nonneg {a1 a2 a3 l1 l2 l3 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3)
    (lam : ℝ × ℝ × ℝ) : 0 ≤ fejerRef a1 a2 a3 l1 l2 l3 lam := by
  unfold fejerRef
  refine mul_nonneg (mul_nonneg ?_ ?_) (fejerDens_nonneg hl3 _)
  · exact Set.indicator_nonneg (fun _ _ => one_div_nonneg.mpr hl1.le) _
  · exact Set.indicator_nonneg (fun _ _ => one_div_nonneg.mpr hl2.le) _

/-- The indicator-times-constant factor `(1/l) 1_{[a, a+l]}` is integrable. -/
private theorem indicator_Icc_integrable (a l : ℝ) :
    Integrable (Set.indicator (Set.Icc a (a + l)) (fun _ => 1 / l)) := by
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const measure_Icc_lt_top.ne)

theorem fejerRef_integrable {a1 a2 a3 l1 l2 l3 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3)
    (hFT : FejerFT l3) : Integrable (fejerRef a1 a2 a3 l1 l2 l3) := by
  have hA : Integrable (Set.indicator (Set.Icc a1 (a1 + l1)) (fun _ => 1 / l1)) :=
    indicator_Icc_integrable a1 l1
  have hB : Integrable (Set.indicator (Set.Icc a2 (a2 + l2)) (fun _ => 1 / l2)) :=
    indicator_Icc_integrable a2 l2
  have hC : Integrable (fun y : ℝ => fejerDens l3 (y - (a3 + l3 / 2))) :=
    (fejerDens_integrable hl3 hFT).comp_sub_right (a3 + l3 / 2)
  have hBC : Integrable (fun z : ℝ × ℝ =>
      Set.indicator (Set.Icc a2 (a2 + l2)) (fun _ => 1 / l2) z.1 *
        fejerDens l3 (z.2 - (a3 + l3 / 2))) :=
    hB.mul_prod hC
  have hABC : Integrable (fun z : ℝ × (ℝ × ℝ) =>
      Set.indicator (Set.Icc a1 (a1 + l1)) (fun _ => 1 / l1) z.1 *
        (Set.indicator (Set.Icc a2 (a2 + l2)) (fun _ => 1 / l2) z.2.1 *
          fejerDens l3 (z.2.2 - (a3 + l3 / 2)))) :=
    hA.mul_prod hBC
  refine hABC.congr (Filter.Eventually.of_forall fun lam => ?_)
  simp only [fejerRef, mul_assoc]

theorem fejerRef_ge_on_box {a1 a2 a3 l1 l2 l3 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3)
    {lam : ℝ × ℝ × ℝ} (hlam : lam ∈ labelBox a1 a2 a3 l1 l2 l3) :
    4 / (Real.pi ^ 2 * (l1 * l2 * l3)) ≤ fejerRef a1 a2 a3 l1 l2 l3 lam := by
  obtain ⟨h1, h2, h3⟩ := hlam
  have hc : |lam.2.2 - (a3 + l3 / 2)| ≤ l3 / 2 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [h3.1, h3.2]
  have hψ : 4 / (Real.pi ^ 2 * l3) ≤ fejerDens l3 (lam.2.2 - (a3 + l3 / 2)) := fejer_lb hl3 hc
  unfold fejerRef
  rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  have hpos : 0 ≤ 1 / l1 * (1 / l2) := by positivity
  have key : 4 / (Real.pi ^ 2 * (l1 * l2 * l3)) = 1 / l1 * (1 / l2) * (4 / (Real.pi ^ 2 * l3)) := by
    field_simp
  rw [key]
  exact mul_le_mul_of_nonneg_left hψ hpos

/-- `‖e(t)‖ = 1`. -/
private theorem norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `e(x + y) = e(x) e(y)`. -/
private theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Norm bound for the first two factors: `‖∫ (1/l) 1_{[a, a+l]}(x) e(x d)‖ ≤ 1`. -/
private theorem box_factor_bound {a l : ℝ} (hl : 0 < l) (d : ℝ) :
    ‖∫ x, ((Set.indicator (Set.Icc a (a + l)) (fun _ => 1 / l) x : ℝ) : ℂ) * eC (x * d)‖ ≤ 1 := by
  have hbound : ∫ x, Set.indicator (Set.Icc a (a + l)) (fun _ => 1 / l) x = 1 := by
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, Real.volume_real_Icc,
      add_sub_cancel_left, max_eq_left hl.le]
    field_simp
  refine (norm_integral_le_of_norm_le (indicator_Icc_integrable a l)
    (Filter.Eventually.of_forall fun x => ?_)).trans (le_of_eq hbound)
  rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact le_of_eq (abs_of_nonneg (Set.indicator_nonneg (fun _ _ => one_div_nonneg.mpr hl.le) x))

/-- Norm bound for the shifted Fejér factor: `‖∫ ψ_{l3}(z - c) e(z d)‖ ≤ (1 - l3 |d|)₊`. -/
private theorem fejer_factor_bound {l3 : ℝ} (hFT : FejerFT l3) (c d : ℝ) :
    ‖∫ z, ((fejerDens l3 (z - c) : ℝ) : ℂ) * eC (z * d)‖ ≤ max 0 (1 - l3 * |d|) := by
  have hpt : ∀ z : ℝ, ((fejerDens l3 (z - c) : ℝ) : ℂ) * eC (z * d)
      = eC (c * d) * (((fejerDens l3 (z - c) : ℝ) : ℂ) * eC (d * (z - c))) := by
    intro z
    rw [show z * d = d * (z - c) + c * d by ring, eC_add]
    ring
  have hint : ∫ z, ((fejerDens l3 (z - c) : ℝ) : ℂ) * eC (z * d)
      = eC (c * d) * ∫ y, ((fejerDens l3 y : ℝ) : ℂ) * eC (d * y) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
      integral_sub_right_eq_self (fun y => ((fejerDens l3 y : ℝ) : ℂ) * eC (d * y)) c]
  rw [hint, norm_mul, norm_eC, one_mul, hFT d, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (le_max_left _ _)]

/-- Splitting a triple integral over `ℝ × ℝ × ℝ` of a product of one-coordinate factors. -/
private theorem integral_triple_prod (f1 f2 f3 : ℝ → ℂ) :
    ∫ lam : ℝ × ℝ × ℝ, f1 lam.1 * (f2 lam.2.1 * f3 lam.2.2)
      = (∫ x, f1 x) * ((∫ y, f2 y) * ∫ z, f3 z) := by
  have e2 := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) f2 f3
  have e1 := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
    f1 (fun w : ℝ × ℝ => f2 w.1 * f3 w.2)
  exact e1.trans (congrArg (fun t => (∫ x, f1 x) * t) e2)

theorem fejerRef_char {a1 a2 a3 l1 l2 l3 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3)
    (hFT : FejerFT l3) (d : ℝ × ℝ × ℝ) :
    ‖∫ lam, ((fejerRef a1 a2 a3 l1 l2 l3 lam : ℝ) : ℂ) * eC (dot3 lam d)‖ ≤
      max 0 (1 - l3 * |d.2.2|) := by
  have hpt : ∀ lam : ℝ × ℝ × ℝ, ((fejerRef a1 a2 a3 l1 l2 l3 lam : ℝ) : ℂ) * eC (dot3 lam d)
      = ((Set.indicator (Set.Icc a1 (a1 + l1)) (fun _ => 1 / l1) lam.1 : ℝ) : ℂ) * eC (lam.1 * d.1) *
        (((Set.indicator (Set.Icc a2 (a2 + l2)) (fun _ => 1 / l2) lam.2.1 : ℝ) : ℂ) * eC (lam.2.1 * d.2.1) *
          (((fejerDens l3 (lam.2.2 - (a3 + l3 / 2)) : ℝ) : ℂ) * eC (lam.2.2 * d.2.2))) := by
    intro lam
    have hd : dot3 lam d = lam.1 * d.1 + (lam.2.1 * d.2.1 + lam.2.2 * d.2.2) := by
      unfold dot3; ring
    unfold fejerRef
    rw [hd, eC_add, eC_add]
    simp only [Complex.ofReal_mul]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_triple_prod (fun x => ((Set.indicator (Set.Icc a1 (a1 + l1)) (fun _ => 1 / l1) x : ℝ) : ℂ) *
        eC (x * d.1))
      (fun y => ((Set.indicator (Set.Icc a2 (a2 + l2)) (fun _ => 1 / l2) y : ℝ) : ℂ) * eC (y * d.2.1))
      (fun z => ((fejerDens l3 (z - (a3 + l3 / 2)) : ℝ) : ℂ) * eC (z * d.2.2))]
  have h1 := box_factor_bound (a := a1) hl1 d.1
  have h2 := box_factor_bound (a := a2) hl2 d.2.1
  have h3 := fejer_factor_bound hFT (a3 + l3 / 2) d.2.2
  rw [norm_mul, norm_mul]
  exact le_trans (mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) zero_le_one) (by positivity)
    zero_le_one) (le_of_eq (by ring))

end GwExponent.Algebra
