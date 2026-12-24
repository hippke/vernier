-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: closed forms of the chi-4 tail integrals

For `h(r) = a₃ r³ + a₂ r² + a₁ r + a₀ + b/r` and `y > 0`:
`chChiTail h y = √(2π)/2 · (a₃ J₆ + a₂ J₅ + a₁ J₄ + a₀ J₃ + b J₂)` with `J_n = chJc n y`.

## Proof plan
* `r³ e^{-r²/2}/2 = (√(2π)/2) r³ φ(r)` (`gaussianPDFReal` unfolded: `φ(r) = (√(2π))⁻¹ e^{-r²/2}`).
* `ch_J_tail`: `∫_{(y,∞)} r^n φ(r) dr = chJc n y` by strong induction: `J_0 = Φ̄(y)` (`chPhibar` = Gaussian measure of
  `Ioi y`: `gaussianReal_apply_eq_integral`/`measureReal_def`), `J_1 = φ(y)` (`φ' = -r φ`,
  `integral_Ioi_of_hasDerivAt_of_tendsto`), `J_{n+2} = y^{n+1} φ(y) + (n+1) J_n` (integration by parts
  `integral_Ioi_mul_deriv_eq_deriv_mul` with `u = r^{n+1}`, `v = -φ`; decay `r^m φ(r) → 0`:
  `tendsto_pow_mul_exp_neg_atTop_nhds_zero`). Integrability: `integrable_rpow_mul_exp_neg_mul_sq`-type lemmas.
* `ch_chiTail_poly`: linearity (`integral_add`, `integral_const_mul`), `r^k · r³ = r^{k+3}`, `(1/r) r³ = r²` on `r > 0`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma chjn_phi (r : ℝ) : chPhi r = (Real.sqrt (2 * π))⁻¹ * Real.exp (-(r ^ 2) / 2) := by
  simp [chPhi, gaussianPDFReal]

private lemma chjn_int_exp (n : ℕ) : Integrable (fun r : ℝ => r ^ n * Real.exp (-(r ^ 2) / 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (n : ℝ))
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  refine h.congr (Filter.Eventually.of_forall fun r => ?_)
  simp only [Real.rpow_natCast]
  congr 2; ring

private lemma chjn_int_phi (n : ℕ) : Integrable (fun r : ℝ => r ^ n * chPhi r) := by
  have := (chjn_int_exp n).const_mul (Real.sqrt (2 * π))⁻¹
  refine this.congr (Filter.Eventually.of_forall fun r => ?_)
  simp only [chjn_phi]; ring

private lemma chjn_hasDeriv_phi (r : ℝ) : HasDerivAt (fun r => - chPhi r) (r * chPhi r) r := by
  have h1 : HasDerivAt (fun r : ℝ => -(r ^ 2) / 2) (-r) r := by
    have := ((hasDerivAt_pow 2 r).neg).div_const 2
    refine this.congr_deriv ?_
    simp
    ring
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * π))⁻¹
  have h3 := h2.neg
  have : (fun r => - chPhi r) = fun r => -((Real.sqrt (2 * π))⁻¹ * Real.exp (-(r ^ 2) / 2)) := by
    funext r; rw [chjn_phi]
  rw [this]
  convert h3 using 1
  rw [chjn_phi]; ring

private lemma chjn_tendsto (n : ℕ) :
    Filter.Tendsto (fun r : ℝ => r ^ n * chPhi r) Filter.atTop (𝓝 0) := by
  have h : Filter.Tendsto (fun r : ℝ => r ^ n * Real.exp (-(r ^ 2) / 2)) Filter.atTop (𝓝 0) := by
    have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero n
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with r hr
      have : (0 : ℝ) ≤ r := by linarith
      positivity
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with r hr
    have hr0 : 0 ≤ r ^ n := by positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr0
    nlinarith
  have := h.const_mul (Real.sqrt (2 * π))⁻¹
  simp only [mul_zero] at this
  refine this.congr (fun r => ?_)
  simp only [chjn_phi]; ring

private lemma chjn_J0 (y : ℝ) : ∫ r in Ioi y, r ^ 0 * chPhi r = chPhibar y := by
  have hnn : 0 ≤ ∫ r in Ioi y, chPhi r :=
    setIntegral_nonneg measurableSet_Ioi fun r _ => by simp [chPhi, gaussianPDFReal]; positivity
  simp only [pow_zero, one_mul, chPhibar, Measure.real]
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  exact (ENNReal.toReal_ofReal hnn).symm

private lemma chjn_J1 (y : ℝ) : ∫ r in Ioi y, r ^ 1 * chPhi r = chPhi y := by
  have hd : ∀ x ∈ Ioi y, HasDerivAt (fun r => - chPhi r) (x ^ 1 * chPhi x) x := by
    intro x _; simpa using chjn_hasDeriv_phi x
  have hint : IntegrableOn (fun r : ℝ => r ^ 1 * chPhi r) (Ioi y) := (chjn_int_phi 1).integrableOn
  have ht : Filter.Tendsto (fun r : ℝ => - chPhi r) Filter.atTop (𝓝 0) := by
    have := (chjn_tendsto 0).neg
    simpa using this
  have hc : ContinuousWithinAt (fun r : ℝ => - chPhi r) (Ici y) y :=
    (chjn_hasDeriv_phi y).continuousAt.continuousWithinAt
  have := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint ht
  rw [this]; ring

private lemma chjn_step (n : ℕ) (y : ℝ) (h : ∫ r in Ioi y, r ^ n * chPhi r = chJc n y) :
    ∫ r in Ioi y, r ^ (n + 2) * chPhi r = y ^ (n + 1) * chPhi y + (n + 1) * chJc n y := by
  have hu : ∀ x ∈ Ioi y, HasDerivAt (fun r : ℝ => r ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
    intro x _; simpa using hasDerivAt_pow (n + 1) x
  have hv : ∀ x ∈ Ioi y, HasDerivAt (fun r => - chPhi r) (x * chPhi x) x :=
    fun x _ => chjn_hasDeriv_phi x
  have h1 : IntegrableOn ((fun r : ℝ => r ^ (n + 1)) * fun r => r * chPhi r) (Ioi y) := by
    have := (chjn_int_phi (n + 2)).integrableOn (s := Ioi y)
    refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]; ring
  have h2 : IntegrableOn ((fun r : ℝ => ((n + 1 : ℕ) : ℝ) * r ^ n) * fun r => - chPhi r) (Ioi y) := by
    have := (((chjn_int_phi n).const_mul (-((n + 1 : ℕ) : ℝ))).integrableOn (s := Ioi y))
    refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]; ring
  have h0 : Filter.Tendsto ((fun r : ℝ => r ^ (n + 1)) * fun r => - chPhi r) (𝓝[>] y)
      (𝓝 (-(y ^ (n + 1) * chPhi y))) := by
    have hc : Continuous fun r : ℝ => r ^ (n + 1) * (- chPhi r) := by
      have : Continuous chPhi := by
        have : chPhi = fun r => (Real.sqrt (2 * π))⁻¹ * Real.exp (-(r ^ 2) / 2) := funext chjn_phi
        rw [this]; fun_prop
      fun_prop
    have := (hc.tendsto y).mono_left (nhdsWithin_le_nhds (s := Ioi y))
    simpa [Pi.mul_def] using this
  have hi : Filter.Tendsto ((fun r : ℝ => r ^ (n + 1)) * fun r => - chPhi r) Filter.atTop (𝓝 0) := by
    have := (chjn_tendsto (n + 1)).neg
    simpa [Pi.mul_def] using this
  have := integral_Ioi_mul_deriv_eq_deriv_mul hu hv h1 h2 h0 hi
  have e1 : ∫ r in Ioi y, r ^ (n + 2) * chPhi r =
      ∫ r in Ioi y, (fun r : ℝ => r ^ (n + 1)) r * (r * chPhi r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    ring
  rw [e1, this]
  have e2 : ∫ r in Ioi y, (((n + 1 : ℕ) : ℝ) * r ^ n) * (- chPhi r) =
      -(((n + 1 : ℕ) : ℝ)) * ∫ r in Ioi y, r ^ n * chPhi r := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    ring
  rw [e2, h]; push_cast; ring

theorem ch_J_tail (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : ∫ r in Ioi y, r ^ n * chPhi r = chJc n y := by
  have key : ∀ n : ℕ, (∫ r in Ioi y, r ^ n * chPhi r = chJc n y) ∧
      (∫ r in Ioi y, r ^ (n + 1) * chPhi r = chJc (n + 1) y) := by
    intro n
    induction n with
    | zero => exact ⟨chjn_J0 y, chjn_J1 y⟩
    | succ k ih => exact ⟨ih.2, by rw [chjn_step k y ih.1]; rfl⟩
  exact (key n).1

private lemma chjn_pt (a3 a2 a1 a0 b : ℝ) {r : ℝ} (hr : 0 < r) :
    (a3 * r ^ 3 + a2 * r ^ 2 + a1 * r + a0 + b / r) * (r ^ 3 * Real.exp (-(r ^ 2) / 2) / 2) =
      Real.sqrt (2 * π) / 2 * (a3 * (r ^ 6 * chPhi r) + a2 * (r ^ 5 * chPhi r) +
        a1 * (r ^ 4 * chPhi r) + a0 * (r ^ 3 * chPhi r) + b * (r ^ 2 * chPhi r)) := by
  have hs : Real.sqrt (2 * π) ≠ 0 := by positivity
  rw [chjn_phi]
  field_simp

theorem ch_chiTail_integrable (a3 a2 a1 a0 b : ℝ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun r => (a3 * r ^ 3 + a2 * r ^ 2 + a1 * r + a0 + b / r) *
      (r ^ 3 * Real.exp (-(r ^ 2) / 2) / 2)) (Ioi y) := by
  have h : Integrable (fun r : ℝ => Real.sqrt (2 * π) / 2 * (a3 * (r ^ 6 * chPhi r) +
      a2 * (r ^ 5 * chPhi r) + a1 * (r ^ 4 * chPhi r) + a0 * (r ^ 3 * chPhi r) +
      b * (r ^ 2 * chPhi r))) :=
    ((((((chjn_int_phi 6).const_mul a3).add ((chjn_int_phi 5).const_mul a2)).add
      ((chjn_int_phi 4).const_mul a1)).add ((chjn_int_phi 3).const_mul a0)).add
      ((chjn_int_phi 2).const_mul b)).const_mul _
  refine h.integrableOn.congr_fun (fun r hr => (chjn_pt a3 a2 a1 a0 b (hy.trans hr)).symm)
    measurableSet_Ioi

theorem ch_chiTail_poly (a3 a2 a1 a0 b : ℝ) {y : ℝ} (hy : 0 < y) :
    chChiTail (fun r => a3 * r ^ 3 + a2 * r ^ 2 + a1 * r + a0 + b / r) y =
      Real.sqrt (2 * π) / 2 *
        (a3 * chJc 6 y + a2 * chJc 5 y + a1 * chJc 4 y + a0 * chJc 3 y + b * chJc 2 y) := by
  unfold chChiTail
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => chjn_pt a3 a2 a1 a0 b (hy.trans hr))]
  have i6 := ((chjn_int_phi 6).const_mul a3).integrableOn (s := Ioi y)
  have i5 := ((chjn_int_phi 5).const_mul a2).integrableOn (s := Ioi y)
  have i4 := ((chjn_int_phi 4).const_mul a1).integrableOn (s := Ioi y)
  have i3 := ((chjn_int_phi 3).const_mul a0).integrableOn (s := Ioi y)
  have i2 := ((chjn_int_phi 2).const_mul b).integrableOn (s := Ioi y)
  rw [integral_const_mul]
  congr 1
  have s1 : IntegrableOn (fun x : ℝ => a3 * (x ^ 6 * chPhi x) + a2 * (x ^ 5 * chPhi x)) (Ioi y) :=
    i6.add i5
  have s2 : IntegrableOn (fun x : ℝ => a3 * (x ^ 6 * chPhi x) + a2 * (x ^ 5 * chPhi x) +
      a1 * (x ^ 4 * chPhi x)) (Ioi y) := s1.add i4
  have s3 : IntegrableOn (fun x : ℝ => a3 * (x ^ 6 * chPhi x) + a2 * (x ^ 5 * chPhi x) +
      a1 * (x ^ 4 * chPhi x) + a0 * (x ^ 3 * chPhi x)) (Ioi y) := s2.add i3
  rw [integral_add s3 i2, integral_add s2 i3, integral_add s1 i4, integral_add i6 i5, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, ch_J_tail 6 hy.le,
    ch_J_tail 5 hy.le, ch_J_tail 4 hy.le, ch_J_tail 3 hy.le, ch_J_tail 2 hy.le]

end GwPaper.Cr
