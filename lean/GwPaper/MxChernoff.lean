-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs
import GwPaper.MxNcx2Mgf

/-!
# MxChernoff — Chernoff bounds for sums of independent non-central χ²₄ statistics (both tails)

**Statement.** Let `Y_0, …, Y_{M-1}` be independent with laws `ncx2 (ν_g)` (non-central `χ²₄`; `ν_g = 0` is the
central `χ²₄`, by `GwQ4.ncx2_zero`). Then for `θ < 1/2`
`E exp(θ Σ Y_g) = exp(-2M log(1 - 2θ) + (Σ ν_g) θ / (1 - 2θ))`, and with `sigRate v ν θ = θ v + 2 log(1-2θ) - νθ/(1-2θ)`:
* upper tail (`0 ≤ θ < 1/2`, `Σ ν_g ≤ M ν`): `P(Σ Y_g ≥ M v) ≤ exp(-M sigRate v ν θ)`;
* lower tail (`θ ≤ 0`, `Σ ν_g ≥ M ν`): `P(Σ Y_g ≤ M v) ≤ exp(-M sigRate v ν θ)`.
Only the SUM of the non-centralities enters (segments may have different signal power).

Source: the max-plus ladder notes, §7.4 (union-bound threshold); paper.

**Proof plan.**
* `mx_mgf_sum_ncx2`: `mgf (Y g) P θ = ∫ exp(θ x) d(P.map (Y g))` (`integral_map`, `hmeas.aemeasurable`,
  continuity) `= ((1-2θ)^2)⁻¹ exp(ν_g θ/(1-2θ))` by `mx_integral_exp_ncx2`; `((1-2θ)^2)⁻¹ = exp(-2 log(1-2θ))`
  (`Real.exp_log`, `Real.exp_neg`, `Real.exp_nat_mul`/`pow`). `iIndepFun.mgf_sum hind hmeas Finset.univ`, then
  `Finset.prod` of exponentials = exponential of sum (`Real.exp_sum`), `Finset.sum_div`, `Finset.sum_mul`.
  Integrability: `iIndepFun.integrable_exp_mul_sum` (Mathlib, `Probability/Moments`) with each factor integrable
  (`integrable_map_measure` + `mx_integrable_exp_ncx2`). The function `fun ω => ∑ g, Y g ω` vs
  `∑ g, Y g` : `Finset.sum_apply`.
* `mx_chernoff_upper`: `measure_ge_le_exp_mul_mgf (M v) hθ0 hint`, then the MGF formula and
  `θ (Σν)/(1-2θ) ≤ θ (M ν)/(1-2θ)` (`div_le_div_of_nonneg_right`, `mul_le_mul_of_nonneg_left`); collect exponents
  (`Real.exp_add`, `Real.exp_le_exp`, unfold `sigRate`, `ring_nf`/`nlinarith`).
* `mx_chernoff_lower`: same with `measure_le_le_exp_mul_mgf` (`θ ≤ 0`), and `θ/(1-2θ) ≤ 0` reverses the
  non-centrality inequality.


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma mxc_int (Y : Ω → ℝ) (hY : Measurable Y) (ν : ℝ≥0) (hlaw : P.map Y = GwQ1.ncx2 ν)
    {θ : ℝ} (hθ : θ < 1 / 2) : Integrable (fun ω => Real.exp (θ * Y ω)) P := by
  have h := mx_integrable_exp_ncx2 ν hθ
  rw [← hlaw] at h
  exact (integrable_map_measure h.1 hY.aemeasurable).mp h

omit [IsProbabilityMeasure P] in
private lemma mxc_mgf (Y : Ω → ℝ) (hY : Measurable Y) (ν : ℝ≥0) (hlaw : P.map Y = GwQ1.ncx2 ν)
    {θ : ℝ} (hθ : θ < 1 / 2) :
    mgf Y P θ = Real.exp (-(2 : ℝ) * Real.log (1 - 2 * θ) + (ν : ℝ) * θ / (1 - 2 * θ)) := by
  have hpos : 0 < 1 - 2 * θ := by linarith
  have h1 : mgf Y P θ = ∫ x, Real.exp (θ * x) ∂(P.map Y) := by
    have hc : AEStronglyMeasurable (fun x : ℝ => Real.exp (θ * x)) (P.map Y) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    rw [integral_map hY.aemeasurable hc]
    rfl
  rw [h1, hlaw, mx_integral_exp_ncx2 ν hθ, Real.exp_add]
  congr 1
  rw [show -(2 : ℝ) * Real.log (1 - 2 * θ) = -((2 : ℕ) * Real.log (1 - 2 * θ)) by push_cast; ring,
    Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hpos 2)]

/-- MGF of a sum of independent non-central `χ²₄` statistics. -/
theorem mx_mgf_sum_ncx2 {M : ℕ} (Y : Fin M → Ω → ℝ) (hmeas : ∀ g, Measurable (Y g))
    (hind : iIndepFun Y P) (ν : Fin M → ℝ≥0) (hlaw : ∀ g, P.map (Y g) = GwQ1.ncx2 (ν g))
    {θ : ℝ} (hθ : θ < 1 / 2) :
    Integrable (fun ω => Real.exp (θ * ∑ g, Y g ω)) P ∧
      mgf (fun ω => ∑ g, Y g ω) P θ =
        Real.exp (-(2 * (M : ℝ)) * Real.log (1 - 2 * θ) + (∑ g, (ν g : ℝ)) * θ / (1 - 2 * θ)) := by
  constructor
  · have := hind.integrable_exp_mul_sum (t := θ) hmeas (s := Finset.univ)
      (fun g _ => mxc_int (Y g) (hmeas g) (ν g) (hlaw g) hθ)
    simpa [Finset.sum_apply] using this
  · have h := hind.mgf_sum (t := θ) hmeas Finset.univ
    have e : (fun ω => ∑ g, Y g ω) = ∑ g ∈ Finset.univ, Y g := by
      funext ω; simp [Finset.sum_apply]
    rw [e, h]
    simp_rw [mxc_mgf _ (hmeas _) _ (hlaw _) hθ]
    rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.sum_div, ← Finset.sum_mul]
    congr 2
    simp [nsmul_eq_mul]
    ring

private lemma mxc_expo (M : ℕ) (νs ν0 θ v : ℝ) :
    -θ * ((M : ℝ) * v) + (-(2 * (M : ℝ)) * Real.log (1 - 2 * θ) + νs * θ / (1 - 2 * θ))
      = -(M : ℝ) * sigRate v ν0 θ + (νs - M * ν0) * θ / (1 - 2 * θ) := by
  unfold sigRate
  ring

/-- **Upper-tail Chernoff bound.** -/
theorem mx_chernoff_upper {M : ℕ} (Y : Fin M → Ω → ℝ) (hmeas : ∀ g, Measurable (Y g))
    (hind : iIndepFun Y P) (ν : Fin M → ℝ≥0) (hlaw : ∀ g, P.map (Y g) = GwQ1.ncx2 (ν g))
    {ν0 : ℝ} (hν : ∑ g, (ν g : ℝ) ≤ M * ν0) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) (v : ℝ) :
    P.real {ω | (M : ℝ) * v ≤ ∑ g, Y g ω} ≤ Real.exp (-(M : ℝ) * sigRate v ν0 θ) := by
  obtain ⟨hint, hmgf⟩ := mx_mgf_sum_ncx2 Y hmeas hind ν hlaw hθ
  have h := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω => ∑ g, Y g ω) (t := θ)
    ((M : ℝ) * v) hθ0 hint
  refine h.trans ?_
  rw [hmgf, ← Real.exp_add, mxc_expo M _ ν0 θ v]
  rw [Real.exp_add]
  have hpos : 0 < 1 - 2 * θ := by linarith
  have : (∑ g, (ν g : ℝ) - M * ν0) * θ / (1 - 2 * θ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hθ0) hpos.le
  calc _ ≤ Real.exp (-(M : ℝ) * sigRate v ν0 θ) * 1 := by
        gcongr
        simpa using this
    _ = _ := mul_one _

/-- **Lower-tail Chernoff bound.** -/
theorem mx_chernoff_lower {M : ℕ} (Y : Fin M → Ω → ℝ) (hmeas : ∀ g, Measurable (Y g))
    (hind : iIndepFun Y P) (ν : Fin M → ℝ≥0) (hlaw : ∀ g, P.map (Y g) = GwQ1.ncx2 (ν g))
    {ν0 : ℝ} (hν : (M : ℝ) * ν0 ≤ ∑ g, (ν g : ℝ)) {θ : ℝ} (hθ0 : θ ≤ 0) (v : ℝ) :
    P.real {ω | ∑ g, Y g ω ≤ (M : ℝ) * v} ≤ Real.exp (-(M : ℝ) * sigRate v ν0 θ) := by
  have hθ : θ < 1 / 2 := by linarith
  obtain ⟨hint, hmgf⟩ := mx_mgf_sum_ncx2 Y hmeas hind ν hlaw hθ
  have h := measure_le_le_exp_mul_mgf (μ := P) (X := fun ω => ∑ g, Y g ω) (t := θ)
    ((M : ℝ) * v) hθ0 hint
  refine h.trans ?_
  rw [hmgf, ← Real.exp_add, mxc_expo M _ ν0 θ v]
  rw [Real.exp_add]
  have hpos : 0 < 1 - 2 * θ := by linarith
  have : (∑ g, (ν g : ℝ) - M * ν0) * θ / (1 - 2 * θ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hθ0) hpos.le
  calc _ ≤ Real.exp (-(M : ℝ) * sigRate v ν0 θ) * 1 := by
        gcongr
        simpa using this
    _ = _ := mul_one _

end GwPaper.Mx
