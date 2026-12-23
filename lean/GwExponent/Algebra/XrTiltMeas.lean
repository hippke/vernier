-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrMgf
import GwExponent.Algebra.XrTiltAlg

/-!
# The tilted law (package `XrTiltMeas`)

Source: G1RC.md sect. 1 (tilt `dP_t = e^{tY}/M(t) dP₀`) and sect. 2 (change of measure; Lean-ready piece 4).
`xrTilt a t = e^{tY - Λ(t)} · P₀`.

* `xrTilt_isProb`: a probability measure when `2taᵢ < 1` (all `i`).
* `xrTilt_mgf_integrable`, `xrTilt_mgf`: for `2taᵢ < 1`, `2(t + λ)aᵢ < 1` and every `c`:
  `E_t exp(λ (Y - c)) = exp(Λ(t + λ) - Λ(t) - λ c)`.
* `xrTilt_window_le`: for `t ≥ 0`, `2taᵢ < 1`, every `η`, `h`:
  `P_t(η ≤ Y ≤ η + h) ≤ exp(t(η + h) - Λ(t)) · P₀(η ≤ Y)` (the easy direction of the change of measure).

Proof plan.
* `xr_mgf a 0` (with `m = 0`, `xrPhi a 0 s = 0`, `z + 0 = z`) gives `∫ e^{sY} dP₀ = e^{Λ(s)}` and integrability.
* Probability: `withDensity_apply _ MeasurableSet.univ`, `Measure.restrict_univ`,
  `← ofReal_integral_eq_lintegral_ofReal` (integrable, nonnegative), `∫ e^{tY - Λ(t)} = e^{-Λ(t)} e^{Λ(t)} = 1`.
* MGF: `integral_withDensity_eq_integral_toReal_smul` or `integral_withDensity_eq_integral_smul` (density as an
  `ℝ≥0`-valued measurable function: `fun z => (Real.exp _).toNNReal`), then
  `exp(λ(Y - c)) exp(tY - Λ(t)) = exp((t+λ)Y) · exp(-λc - Λ(t))` and `xr_mgf` at `s = t + λ`. Integrability:
  `integrable_withDensity_iff_integrable_smul` (or `..._coe_smul`) and `xr_mgf_integrable`.
* Window: `withDensity_apply` on the measurable window `{η ≤ Y ∧ Y ≤ η + h}`; on it the density is
  `≤ ofReal(exp(t(η+h) - Λ(t)))` (`t ≥ 0`, `Real.exp_le_exp`); `setLIntegral_mono`/`lintegral_mono` with
  `setLIntegral_const`; the window is contained in `{η ≤ Y}` (`measure_mono`); `ENNReal.toReal_mono`, `ENNReal.toReal_mul`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

/-- `xrY a` is measurable. -/
private lemma xrY_measurable (a : ι → ℝ) : Measurable (xrY a) := by
  unfold xrY
  fun_prop

/-- The tilting density `z ↦ exp (t Y(z) - Λ(t))` is measurable. -/
private lemma tiltDens_measurable (a : ι → ℝ) (t : ℝ) :
    Measurable (fun z => Real.exp (t * xrY a z - xrCgf a t)) :=
  Real.measurable_exp.comp (((xrY_measurable a).const_mul t).sub_const _)

/-- Integrability of `e^{sY}` under the null law. -/
private lemma exp_integrable (a : ι → ℝ) {s : ℝ} (hs : ∀ i, 2 * s * a i < 1) :
    Integrable (fun z => Real.exp (s * xrY a z)) (gNull ι) := by
  simpa using xr_mgf_integrable a 0 hs

/-- `E₀ e^{sY} = e^{Λ(s)}`. -/
private lemma exp_integral (a : ι → ℝ) {s : ℝ} (hs : ∀ i, 2 * s * a i < 1) :
    ∫ z, Real.exp (s * xrY a z) ∂(gNull ι) = Real.exp (xrCgf a s) := by
  have := xr_mgf a 0 hs
  simpa [xrPhi] using this

/-- Integrability of the tilting density. -/
private lemma tiltDens_integrable (a : ι → ℝ) {t : ℝ} (ht : ∀ i, 2 * t * a i < 1) :
    Integrable (fun z => Real.exp (t * xrY a z - xrCgf a t)) (gNull ι) := by
  have h := (exp_integrable a ht).const_mul (Real.exp (-xrCgf a t))
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [← Real.exp_add]; ring_nf

/-- The tilting density integrates to one. -/
private lemma tiltDens_integral (a : ι → ℝ) {t : ℝ} (ht : ∀ i, 2 * t * a i < 1) :
    ∫ z, Real.exp (t * xrY a z - xrCgf a t) ∂(gNull ι) = 1 := by
  have h : ∀ z, Real.exp (t * xrY a z - xrCgf a t) = Real.exp (-xrCgf a t) * Real.exp (t * xrY a z) := by
    intro z; rw [← Real.exp_add]; ring_nf
  simp_rw [h]
  rw [integral_const_mul, exp_integral a ht, ← Real.exp_add]; simp

/-- Change of measure for the tilted law. -/
private lemma tilt_integral (a : ι → ℝ) (t : ℝ) (g : (ι → ℝ) → ℝ) :
    ∫ z, g z ∂(xrTilt a t) = ∫ z, Real.exp (t * xrY a z - xrCgf a t) * g z ∂(gNull ι) := by
  unfold xrTilt
  refine (integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp (tiltDens_measurable a t))
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Integrability transfer for the tilted law. -/
private lemma tilt_integrable_iff (a : ι → ℝ) (t : ℝ) (g : (ι → ℝ) → ℝ) :
    Integrable g (xrTilt a t) ↔
      Integrable (fun z => Real.exp (t * xrY a z - xrCgf a t) * g z) (gNull ι) := by
  unfold xrTilt
  refine (integrable_withDensity_iff_integrable_smul'
    (ENNReal.measurable_ofReal.comp (tiltDens_measurable a t))
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).trans ?_
  refine integrable_congr (Filter.Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The integrand of the tilted MGF, rewritten against the null law. -/
private lemma tilt_mgf_integrand (a : ι → ℝ) (t lam c : ℝ) (z : ι → ℝ) :
    Real.exp (t * xrY a z - xrCgf a t) * Real.exp (lam * (xrY a z - c)) =
      Real.exp (-xrCgf a t - lam * c) * Real.exp ((t + lam) * xrY a z) := by
  rw [← Real.exp_add, ← Real.exp_add]; ring_nf

theorem xrTilt_isProb (a : ι → ℝ) {t : ℝ} (ht : ∀ i, 2 * t * a i < 1) :
    IsProbabilityMeasure (xrTilt a t) := by
  constructor
  unfold xrTilt
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (tiltDens_integrable a ht)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), tiltDens_integral a ht]
  simp

theorem xrTilt_mgf_integrable (a : ι → ℝ) {t lam : ℝ} (ht : ∀ i, 2 * t * a i < 1)
    (htl : ∀ i, 2 * (t + lam) * a i < 1) (c : ℝ) :
    Integrable (fun z => Real.exp (lam * (xrY a z - c))) (xrTilt a t) := by
  rw [tilt_integrable_iff]
  simp_rw [tilt_mgf_integrand]
  exact (exp_integrable a htl).const_mul _

theorem xrTilt_mgf (a : ι → ℝ) {t lam : ℝ} (ht : ∀ i, 2 * t * a i < 1)
    (htl : ∀ i, 2 * (t + lam) * a i < 1) (c : ℝ) :
    ∫ z, Real.exp (lam * (xrY a z - c)) ∂(xrTilt a t) =
      Real.exp (xrCgf a (t + lam) - xrCgf a t - lam * c) := by
  rw [tilt_integral]
  simp_rw [tilt_mgf_integrand]
  rw [integral_const_mul, exp_integral a htl, ← Real.exp_add]
  congr 1; ring

theorem xrTilt_window_le (a : ι → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ i, 2 * t * a i < 1) (η h : ℝ) :
    (xrTilt a t {z | η ≤ xrY a z ∧ xrY a z ≤ η + h}).toReal ≤
      Real.exp (t * (η + h) - xrCgf a t) * xrP0 a η := by
  have hY := xrY_measurable a
  have hW : MeasurableSet {z | η ≤ xrY a z ∧ xrY a z ≤ η + h} :=
    (measurableSet_le measurable_const hY).inter (measurableSet_le hY measurable_const)
  have hG : MeasurableSet {z | η ≤ xrY a z} := measurableSet_le measurable_const hY
  have hsub : {z | η ≤ xrY a z ∧ xrY a z ≤ η + h} ⊆ {z | η ≤ xrY a z} := fun z hz => hz.1
  have h1 : xrTilt a t {z | η ≤ xrY a z ∧ xrY a z ≤ η + h} ≤
      ENNReal.ofReal (Real.exp (t * (η + h) - xrCgf a t)) * gNull ι {z | η ≤ xrY a z} := by
    unfold xrTilt
    rw [withDensity_apply _ hW]
    calc ∫⁻ z in {z | η ≤ xrY a z ∧ xrY a z ≤ η + h},
          ENNReal.ofReal (Real.exp (t * xrY a z - xrCgf a t)) ∂(gNull ι)
        ≤ ∫⁻ z in {z | η ≤ xrY a z ∧ xrY a z ≤ η + h},
          ENNReal.ofReal (Real.exp (t * (η + h) - xrCgf a t)) ∂(gNull ι) := by
          refine setLIntegral_mono measurable_const fun z hz => ?_
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have := mul_le_mul_of_nonneg_left hz.2 ht0
          linarith
      _ = ENNReal.ofReal (Real.exp (t * (η + h) - xrCgf a t)) *
            gNull ι {z | η ≤ xrY a z ∧ xrY a z ≤ η + h} := by
          rw [setLIntegral_const]
      _ ≤ _ := by gcongr
  have hP : xrP0 a η = (gNull ι {z | η ≤ xrY a z}).toReal := by
    unfold xrP0 gProb; rfl
  rw [hP]
  calc (xrTilt a t {z | η ≤ xrY a z ∧ xrY a z ≤ η + h}).toReal
      ≤ (ENNReal.ofReal (Real.exp (t * (η + h) - xrCgf a t)) * gNull ι {z | η ≤ xrY a z}).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

end GwExponent.Algebra
