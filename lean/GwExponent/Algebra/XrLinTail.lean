-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrGauss1

/-!
# Gaussian tail of a linear form in the product setting (package `XrLinTail`)

Source: G1CORNER.md sect. 3, Step 1 (`P(N(0, 4w) > r) ≤ e^{-r²/(8w)}`, Lean-ready piece 3).

`xr_lin_tail`: for `c : ι → ℝ`, `V > 0` with `∑ cᵢ² ≤ V` and `r ≥ 0`:
`P₀(r < ∑ cᵢ zᵢ) ≤ exp(-r²/(2V))`.

Proof plan. MGF: `∫ exp(λ ∑ cᵢ zᵢ) = ∏ᵢ ∫ exp(λ cᵢ z) = exp(λ² ∑ cᵢ²/2)` (`Real.exp_sum`,
`integral_fintype_prod_eq_prod`, `xr_gauss_quad` with `c = 0`: `log 1 = 0`; or Mathlib `mgf_id_gaussianReal`).
Chernoff at `λ = r/V ≥ 0` (`ProbabilityTheory.measure_ge_le_exp_mul_mgf` with `X z = ∑ cᵢ zᵢ`, integrability from
`Integrable.fintype_prod`; `{r < X} ⊆ {r ≤ X}`): `P ≤ exp(-λ r + λ² ∑c²/2) ≤ exp(-λ r + λ² V/2) = exp(-r²/(2V))`
(`Real.exp_le_exp`, `field_simp`, `ring`). Convert `toReal`/`ofReal` (`ENNReal.le_ofReal_iff_toReal_le`).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

private instance xrLinTail_prob : IsProbabilityMeasure (gNull ι) := by
  unfold gNull; infer_instance

/-- Exponential of a linear form splits over the coordinates. -/
private theorem xrLinTail_exp (c : ι → ℝ) (s : ℝ) (z : ι → ℝ) :
    Real.exp (s * ∑ i, c i * z i) = ∏ i, Real.exp (s * c i * z i) := by
  rw [← Real.exp_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- One coordinate: `E exp(s c z) = exp((s c)² / 2)` for `z ~ N(0,1)`. -/
private theorem xrLinTail_one (s c : ℝ) :
    ∫ z, Real.exp (s * c * z) ∂(gaussianReal 0 1) = Real.exp ((s * c) ^ 2 / 2) := by
  have h0 := xr_gauss_quad (c := 0) (by norm_num) (s * c)
  simpa using h0

/-- One coordinate integrability of `exp(s c z)` under `N(0,1)`. -/
private theorem xrLinTail_one_integrable (s c : ℝ) :
    Integrable (fun z : ℝ => Real.exp (s * c * z)) (gaussianReal 0 1) := by
  have h0 := xr_gauss_quad_integrable (c := 0) (by norm_num) (s * c)
  simpa using h0

/-- MGF of a linear form under the null: `E exp(s ∑ cᵢ zᵢ) = exp(s² ∑ cᵢ² / 2)`. -/
private theorem xrLinTail_mgf (c : ι → ℝ) (s : ℝ) :
    mgf (fun z : ι → ℝ => ∑ i, c i * z i) (gNull ι) s = Real.exp (s ^ 2 * ∑ i, c i ^ 2 / 2) := by
  have hsum : s ^ 2 * ∑ i, c i ^ 2 / 2 = ∑ i, (s * c i) ^ 2 / 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold mgf gNull
  simp only [xrLinTail_exp]
  rw [hsum, Real.exp_sum]
  refine (integral_fintype_prod_eq_prod (μ := fun _ : ι => gaussianReal 0 1)
    (fun i z => Real.exp (s * c i * z))).trans ?_
  exact Finset.prod_congr rfl fun i _ => xrLinTail_one s (c i)

/-- Integrability of `exp(s ∑ cᵢ zᵢ)` under the null. -/
private theorem xrLinTail_integrable (c : ι → ℝ) (s : ℝ) :
    Integrable (fun z : ι → ℝ => Real.exp (s * ∑ i, c i * z i)) (gNull ι) := by
  have h := Integrable.fintype_prod (μ := fun _ : ι => gaussianReal 0 1)
    (f := fun i z => Real.exp (s * c i * z)) (fun i => xrLinTail_one_integrable s (c i))
  simp only [xrLinTail_exp]
  exact h

/-- **Gaussian tail of a linear form.** For `∑ cᵢ² ≤ V`, `V > 0`, `r ≥ 0`:
`P₀(r < ∑ cᵢ zᵢ) ≤ exp(-r²/(2V))`. Chernoff bound at the tilt `r/V`. -/
theorem xr_lin_tail (c : ι → ℝ) {V r : ℝ} (hV : 0 < V) (hcV : ∑ i, c i ^ 2 ≤ V) (hr : 0 ≤ r) :
    gNull ι {z | r < ∑ i, c i * z i} ≤ ENNReal.ofReal (Real.exp (-(r ^ 2) / (2 * V))) := by
  have hV0 : V ≠ 0 := hV.ne'
  have hlam : 0 ≤ r / V := div_nonneg hr hV.le
  have hch : (gNull ι).real {ω : ι → ℝ | r ≤ ∑ i, c i * ω i} ≤
      Real.exp (-(r / V) * r) * Real.exp ((r / V) ^ 2 * ∑ i, c i ^ 2 / 2) := by
    have h := measure_ge_le_exp_mul_mgf (μ := gNull ι) (X := fun z : ι → ℝ => ∑ i, c i * z i)
      r hlam (xrLinTail_integrable c (r / V))
    rw [xrLinTail_mgf] at h
    exact h
  have hsub : gNull ι {z | r < ∑ i, c i * z i} ≤ gNull ι {z | r ≤ ∑ i, c i * z i} :=
    measure_mono fun z (hz : r < ∑ i, c i * z i) => hz.le
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le]
  have hmono : (gNull ι {z | r < ∑ i, c i * z i}).toReal ≤
      (gNull ι {z : ι → ℝ | r ≤ ∑ i, c i * z i}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) hsub
  refine hmono.trans (hch.trans ?_)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hcV' : (r / V) ^ 2 * ∑ i, c i ^ 2 ≤ (r / V) ^ 2 * V :=
    mul_le_mul_of_nonneg_left hcV (sq_nonneg _)
  have key : -(r / V) * r + (r / V) ^ 2 * V / 2 = -(r ^ 2) / (2 * V) := by
    field_simp
    ring
  have h2 : (r / V) ^ 2 * ∑ i, c i ^ 2 / 2 ≤ (r / V) ^ 2 * V / 2 := by
    rw [← Finset.sum_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcV' (by norm_num : (0:ℝ) ≤ 2)
  calc -(r / V) * r + (r / V) ^ 2 * ∑ i, c i ^ 2 / 2
      ≤ -(r / V) * r + (r / V) ^ 2 * V / 2 := by linarith
    _ = _ := key

end GwExponent.Algebra
