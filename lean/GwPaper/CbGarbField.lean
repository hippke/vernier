-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbGarbGauss

/-!
# Cb: the garbled field is again an M_IQ field (for `a² + b² = 1`)

`X̃_θ(ω, ω') = a X_θ(ω) + b X_θ(ω')`: centred, covariance `a² R + b² R = R` (the cross terms vanish because the
two copies are independent and centred), C² paths, measurable coordinates, Gaussian (CbGarbGauss).

## Proof plan
`have := hX.isProb` (then `P.prod P` is a probability measure).
* `isProb`: instance `MeasureTheory.Measure.prod.instIsProbabilityMeasure`.
* `meas`: `((hX.meas θ).comp measurable_fst).const_smul a |>.add (((hX.meas θ).comp measurable_snd).const_smul b)`.
* `gaussian`: `cbGarb_gaussian hX a b`.
* `mean_zero`: `Pi.add_apply`, `integral_add`, `integral_mul_left`; `∫ X θ q.1 i ∂(P.prod P) = ∫ X θ ω i ∂P`
  (`integral_prod` + `integral_const` with `measure_univ = 1`, or `MeasureTheory.integral_fst`-type lemma
  `(measurePreserving_fst).integral_comp`), `= 0`. Integrability of coordinates: `(cbField_gauss hX θ).integrable`
  composed with the coordinate CLM (`HasGaussianLaw.map_fun` + `.integrable`), or `MemLp` of Gaussian.
* `cov`: expand `(a x + b x')(a y + b y') = a² x y + a b x y' + a b x' y + b² x' y'`; the pure terms give
  `a² R + b² R` (`hX.cov`, transported along `fst`/`snd`); the mixed terms factor under the product measure
  (`MeasureTheory.integral_prod_mul` : `∫ f q.1 * g q.2 ∂(μ.prod ν) = (∫ f ∂μ) * (∫ g ∂ν)`) into
  `(∫ X θ i) (∫ X θ' j) = 0`. Integrability of products of `L²` coordinates (`MemLp.integrable_mul` with
  `HasGaussianLaw.memLp_two`). Finish with `hab`: `a² r + b² r = r`.
* `smooth`: `((hX.smooth ω).const_smul a).add ((hX.smooth ω').const_smul b)` (as functions of `θ`).
* `cbGarb_meas_uncurry`: `cbField_meas_uncurry (cbGarb_isMIQ hX hab)`.
-/

open MeasureTheory ProbabilityTheory Real Set

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

private lemma cbgf_fst_integral [IsProbabilityMeasure P] (g : Ω → ℝ) :
    ∫ q : Ω × Ω, g q.1 ∂(P.prod P) = ∫ ω, g ω ∂P := by
  rw [integral_fun_fst]; simp

private lemma cbgf_snd_integral [IsProbabilityMeasure P] (g : Ω → ℝ) :
    ∫ q : Ω × Ω, g q.2 ∂(P.prod P) = ∫ ω, g ω ∂P := by
  rw [integral_fun_snd]; simp

theorem cbGarb_isMIQ (hX : IsMIQField P X) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    IsMIQField (P.prod P) (cbGarb a b X) := by
  have := hX.isProb
  have hL : ∀ θ i, MemLp (fun ω => X θ ω i) 2 P := fun θ i => (cbField_gauss hX θ).memLp_two.eval i
  have hL1 : ∀ θ i, MemLp (fun q : Ω × Ω => X θ q.1 i) 2 (P.prod P) := fun θ i =>
    (hL θ i).comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P))
  have hL2 : ∀ θ i, MemLp (fun q : Ω × Ω => X θ q.2 i) 2 (P.prod P) := fun θ i =>
    (hL θ i).comp_measurePreserving (measurePreserving_snd (μ := P) (ν := P))
  have hI : ∀ θ i, Integrable (fun ω => X θ ω i) P := fun θ i => (hL θ i).integrable (by norm_num)
  have hI1 : ∀ θ i, Integrable (fun q : Ω × Ω => X θ q.1 i) (P.prod P) := fun θ i =>
    (hL1 θ i).integrable (by norm_num)
  have hI2 : ∀ θ i, Integrable (fun q : Ω × Ω => X θ q.2 i) (P.prod P) := fun θ i =>
    (hL2 θ i).integrable (by norm_num)
  refine ⟨inferInstance, ?_, cbGarb_gaussian hX a b, ?_, ?_, ?_⟩
  · intro θ
    exact (((hX.meas θ).comp measurable_fst).const_smul a).add
      (((hX.meas θ).comp measurable_snd).const_smul b)
  · intro θ i
    have e : ∀ q : Ω × Ω, cbGarb a b X θ q i = a * X θ q.1 i + b * X θ q.2 i := by
      intro q; simp [cbGarb]
    simp_rw [e]
    rw [integral_add ((hI1 θ i).const_mul a) ((hI2 θ i).const_mul b), integral_const_mul,
      integral_const_mul, cbgf_fst_integral (fun ω => X θ ω i),
      cbgf_snd_integral (fun ω => X θ ω i), hX.mean_zero]
    simp
  · intro θ θ' i j
    have e : ∀ q : Ω × Ω, cbGarb a b X θ q i * cbGarb a b X θ' q j =
        a ^ 2 * (X θ q.1 i * X θ' q.1 j) + a * b * (X θ q.1 i * X θ' q.2 j)
        + a * b * (X θ' q.1 j * X θ q.2 i) + b ^ 2 * (X θ q.2 i * X θ' q.2 j) := by
      intro q; simp only [cbGarb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [e]
    have i11 : Integrable (fun q : Ω × Ω => X θ q.1 i * X θ' q.1 j) (P.prod P) :=
      (hL1 θ i).integrable_mul (hL1 θ' j)
    have i22 : Integrable (fun q : Ω × Ω => X θ q.2 i * X θ' q.2 j) (P.prod P) :=
      (hL2 θ i).integrable_mul (hL2 θ' j)
    have i12 : Integrable (fun q : Ω × Ω => X θ q.1 i * X θ' q.2 j) (P.prod P) :=
      (hI θ i).mul_prod (hI θ' j)
    have i21 : Integrable (fun q : Ω × Ω => X θ' q.1 j * X θ q.2 i) (P.prod P) :=
      (hI θ' j).mul_prod (hI θ i)
    have s3 : Integrable (fun q : Ω × Ω => a ^ 2 * (X θ q.1 i * X θ' q.1 j)
        + a * b * (X θ q.1 i * X θ' q.2 j) + a * b * (X θ' q.1 j * X θ q.2 i)) (P.prod P) :=
      ((i11.const_mul _).add (i12.const_mul _)).add (i21.const_mul _)
    have s2 : Integrable (fun q : Ω × Ω => a ^ 2 * (X θ q.1 i * X θ' q.1 j)
        + a * b * (X θ q.1 i * X θ' q.2 j)) (P.prod P) :=
      (i11.const_mul _).add (i12.const_mul _)
    rw [integral_add s3 (i22.const_mul _), integral_add s2 (i21.const_mul _),
      integral_add (i11.const_mul _) (i12.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      cbgf_fst_integral (fun ω => X θ ω i * X θ' ω j),
      cbgf_snd_integral (fun ω => X θ ω i * X θ' ω j),
      integral_prod_mul (μ := P) (ν := P) (fun ω => X θ ω i) (fun ω => X θ' ω j),
      integral_prod_mul (μ := P) (ν := P) (fun ω => X θ' ω j) (fun ω => X θ ω i),
      hX.mean_zero, hX.mean_zero, hX.cov]
    simp only [mul_zero, add_zero]
    rw [← add_mul, hab, one_mul]
  · intro q
    exact ((hX.smooth q.1).const_smul a).add ((hX.smooth q.2).const_smul b)

theorem cbGarb_meas_uncurry (hX : IsMIQField P X) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    Measurable (Function.uncurry (cbGarb a b X)) := by
  exact cbField_meas_uncurry (cbGarb_isMIQ hX hab)

end GwPaper.Cr
