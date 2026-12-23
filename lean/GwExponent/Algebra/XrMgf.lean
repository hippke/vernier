-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrGauss1
import GwExponent.Algebra.XrBasic

/-!
# Exact noncentral moment generating function and Chernoff bound (package `XrMgf`)

Source: CROSSCORR.md sect. 2, Step 1; G1CLASS_S.md sect. 4, Case R' ("exact noncentral MGF").
For `2 s aᵢ < 1` (all `i`): `E₀ exp(s Y(z + m)) = exp(Λ(s) + φ(s))`, `Λ = xrCgf a`, `φ = xrPhi a m`.

* `xr_mgf_integrable`, `xr_mgf`.
* `xr_chernoff`: for `s ≥ 0`: `P_m(η ≤ Y) ≤ exp(-s η + Λ(s) + φ(s))`.

Proof plan.
* Pointwise `exp(s Y(z+m)) = ∏ᵢ exp(cᵢ zᵢ² + βᵢ zᵢ + κᵢ)` with `cᵢ = s aᵢ`, `βᵢ = 2 s aᵢ mᵢ`, `κᵢ = s aᵢ mᵢ² - s aᵢ`
  (`xrY`, `Real.exp_sum`, `ring`). `integral_fintype_prod_eq_prod` (as in `Stability/QuadMGF.lean`, `quad_mgf`) and
  `xr_gauss_quad` per factor: `βᵢ²/(2(1-2cᵢ)) + κᵢ = s aᵢ mᵢ²/(1 - 2saᵢ) - s aᵢ` (`field_simp`, `ring`; `1 - 2saᵢ > 0`);
  `Real.exp_sum` back. Integrability: `Integrable.fintype_prod` (or `MeasureTheory.integrable_fintype_prod`) with
  `xr_gauss_quad_integrable` (times a constant).
* Chernoff: `xrPm_eq`; `1{η ≤ Y(z+m)} ≤ exp(s (Y(z+m) - η))` for `s ≥ 0` (`Real.one_le_exp`, `mul_nonneg`); integrate
  (`measure_le_integral`-style: `ProbabilityTheory.measure_ge_le_exp_mul_mgf` with `X z = Y(z+m)`, or
  `MeasureTheory.mul_meas_ge_le_integral_of_nonneg` applied to `exp(s Y)`), then `Real.exp_add`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

/-- Pointwise factorisation of `exp (s Y(z + m))` into one-dimensional factors. -/
private lemma exp_xrY_eq (a m : ι → ℝ) (s : ℝ) (z : ι → ℝ) :
    Real.exp (s * xrY a (z + m)) =
      ∏ i, Real.exp (s * a i * z i ^ 2 + 2 * s * a i * m i * z i + (s * a i * m i ^ 2 - s * a i)) := by
  rw [← Real.exp_sum]
  congr 1
  unfold xrY
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

theorem xr_mgf_integrable (a m : ι → ℝ) {s : ℝ} (hs : ∀ i, 2 * s * a i < 1) :
    Integrable (fun z => Real.exp (s * xrY a (z + m))) (gNull ι) := by
  simp_rw [exp_xrY_eq]
  unfold gNull
  refine Integrable.fintype_prod (f := fun i (x : ℝ) =>
    Real.exp (s * a i * x ^ 2 + 2 * s * a i * m i * x + (s * a i * m i ^ 2 - s * a i)))
    (μ := fun _ => gaussianReal 0 1) (fun i => ?_)
  have h := (xr_gauss_quad_integrable (c := s * a i) (by linarith [hs i]) (2 * s * a i * m i)).const_mul
    (Real.exp (s * a i * m i ^ 2 - s * a i))
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  ring

theorem xr_mgf (a m : ι → ℝ) {s : ℝ} (hs : ∀ i, 2 * s * a i < 1) :
    ∫ z, Real.exp (s * xrY a (z + m)) ∂(gNull ι) = Real.exp (xrCgf a s + xrPhi a m s) := by
  simp_rw [exp_xrY_eq]
  unfold gNull
  rw [integral_fintype_prod_eq_prod
    (fun i (x : ℝ) => Real.exp (s * a i * x ^ 2 + 2 * s * a i * m i * x + (s * a i * m i ^ 2 - s * a i)))]
  unfold xrCgf xrPhi
  rw [← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : 0 < 1 - 2 * s * a i := by linarith [hs i]
  have h2 : ∀ x : ℝ, Real.exp (s * a i * x ^ 2 + 2 * s * a i * m i * x + (s * a i * m i ^ 2 - s * a i))
      = Real.exp (s * a i * m i ^ 2 - s * a i) *
        Real.exp (s * a i * x ^ 2 + 2 * s * a i * m i * x) := by
    intro x; rw [← Real.exp_add]; congr 1; ring
  simp_rw [h2]
  rw [integral_const_mul, xr_gauss_quad (c := s * a i) (by linarith [hs i]), ← Real.exp_add]
  have e : 1 - 2 * s * a i = 1 - 2 * (s * a i) := by ring
  have h1' : 1 - 2 * (s * a i) ≠ 0 := by linarith
  have key : s * a i * m i ^ 2 - s * a i + (2 * s * a i * m i) ^ 2 / (2 * (1 - 2 * (s * a i))) =
      -(s * a i) + s * a i * m i ^ 2 / (1 - 2 * (s * a i)) := by
    have e2 : (2 * s * a i * m i) ^ 2 = 4 * (s * a i) ^ 2 * m i ^ 2 := by ring
    rw [e2]
    generalize s * a i = u at h1' ⊢
    have hw : (1 - 2 * u)⁻¹ * (1 - 2 * u) = 1 := inv_mul_cancel₀ h1'
    field_simp
    linear_combination (-2 * u * m i ^ 2) * hw
  rw [e]
  congr 1
  linarith

theorem xr_chernoff (a m : ι → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs : ∀ i, 2 * s * a i < 1) (η : ℝ) :
    xrPm a m η ≤ Real.exp (-(s * η) + xrCgf a s + xrPhi a m s) := by
  rw [xrPm_eq]
  have : IsProbabilityMeasure (gNull ι) := by unfold gNull; infer_instance
  have hint := xr_mgf_integrable a m hs
  have hmeas : MeasurableSet {z : ι → ℝ | η ≤ xrY a (z + m)} :=
    (xrY_measurableSet a η).preimage (measurable_add_const m)
  -- indicator bound: 1{η ≤ Y} ≤ exp(s (Y - η))
  have hle : (gNull ι {z | η ≤ xrY a (z + m)}).toReal ≤
      ∫ z, Real.exp (s * (xrY a (z + m) - η)) ∂(gNull ι) := by
    have : (gNull ι {z | η ≤ xrY a (z + m)}).toReal =
        ∫ z, Set.indicator {z | η ≤ xrY a (z + m)} (fun _ => (1 : ℝ)) z ∂(gNull ι) := by
      rw [integral_indicator hmeas]; simp [measureReal_def]
    rw [this]
    have hi2 : Integrable (fun z => Real.exp (s * (xrY a (z + m) - η))) (gNull ι) := by
      have := hint.mul_const (Real.exp (-(s * η)))
      refine this.congr (Filter.Eventually.of_forall fun z => ?_)
      simp only
      rw [← Real.exp_add]; congr 1; ring
    refine integral_mono (integrable_const _ |>.indicator hmeas) hi2 fun z => ?_
    by_cases hz : z ∈ {z : ι → ℝ | η ≤ xrY a (z + m)}
    · rw [Set.indicator_of_mem hz]
      exact Real.one_le_exp (mul_nonneg hs0 (sub_nonneg.2 hz))
    · rw [Set.indicator_of_notMem hz]; exact (Real.exp_pos _).le
  refine hle.trans (le_of_eq ?_)
  have : ∀ z : ι → ℝ, Real.exp (s * (xrY a (z + m) - η)) =
      Real.exp (s * xrY a (z + m)) * Real.exp (-(s * η)) := by
    intro z; rw [← Real.exp_add]; congr 1; ring
  simp_rw [this]
  rw [integral_mul_const, xr_mgf a m hs, ← Real.exp_add]
  congr 1
  ring

end GwExponent.Algebra
