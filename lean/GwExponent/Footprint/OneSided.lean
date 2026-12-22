-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Footprint.TripleDensity
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Sixth moment of the one-sided response

`∫ |R_F|⁶ ≤ 4π² ‖F‖₂⁶`.

Proof by duality and Plancherel, avoiding densities. Put `ψ = R_F³` (bounded and continuous since
`F ∈ L¹`). For a test function `φ ∈ L¹ ∩ L²(ℝ³)`, Fubini gives
`∫ ψ φ̄ = ∫∫∫_{h>0} F(q₁)F(q₂)F(q₃) · conj(φ̂(-(cubicP q₁ + cubicP q₂ + cubicP q₃)))` (with the
Fourier convention `φ̂(ξ) = ∫ φ(λ) e^{-2πi λ·ξ} dλ`). Cauchy–Schwarz on the six-fold integral and
`triple_density` with `f = |φ̂|²` give `|∫ ψ φ̄| ≤ ‖F‖₂³ · (4π² ‖φ̂‖₂²)^{1/2} = 2π ‖F‖₂³ ‖φ‖₂`
(Plancherel). Take `φ = ψ · 1_{ball 0 R}` to get `‖ψ 1_{B_R}‖₂ ≤ 2π ‖F‖₂³`, then let `R → ∞`
(monotone convergence). Mathlib/TauCeti: `MeasureTheory.integral_prod`, `Real.fourierIntegral`,
Plancherel on `L¹ ∩ L²` (`TauCeti.Analysis.Fourier.LpSpace` or Mathlib `MeasureTheory.Lp`
Fourier transform), `ENNReal.lintegral_mul_le_Lp_mul_Lq`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent

namespace OneSided

open FourierTransform


noncomputable def coordEquiv : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ :=
  fun x => (x 0, x 1, x 2)

theorem measurePreserving_coordEquiv :
    MeasurePreserving coordEquiv volume volume := by
  have h1 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 3) => (WithLp.ofLp x : Fin 3 → ℝ))
      volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving (Prod.map id (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)))
      (volume.prod volume) (volume.prod (volume.prod volume)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))
  have h4 := h3.comp h2
  have h5 := h4.comp h1
  convert h5 using 1
  funext x
  simp only [Function.comp, coordEquiv, Prod.map, MeasurableEquiv.piFinTwo, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, piFinTwoEquiv, Equiv.coe_fn_mk]
  exact Prod.ext rfl (Prod.ext rfl rfl)

lemma dot3_coord (x ξ : EuclideanSpace ℝ (Fin 3)) :
    GwExponent.dot3 (coordEquiv x) (coordEquiv ξ) = inner ℝ x ξ := by
  simp [GwExponent.dot3, coordEquiv, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The kernel transform `Φ y = ∫ exp(-2πi λ·y) φ(λ) dλ` on `ℝ³`. -/
noncomputable def kerFT (φ : ℝ × ℝ × ℝ → ℂ) (y : ℝ × ℝ × ℝ) : ℂ :=
  ∫ l, Complex.exp (-(2 * Real.pi * Complex.I * (GwExponent.dot3 l y : ℂ))) * φ l

theorem plancherel_kernel (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ) (h1 : Integrable φ)
    (h2 : MemLp φ 2 volume) :
    ∫⁻ y, ‖kerFT φ y‖ₑ ^ 2 = ∫⁻ l, ‖φ l‖ₑ ^ 2 := by
  have hT := measurePreserving_coordEquiv
  set g : EuclideanSpace ℝ (Fin 3) → ℂ := φ ∘ coordEquiv with hg
  have hg1 : Integrable g := hT.integrable_comp_of_integrable h1
  have hg2 : MemLp g 2 := h2.comp_measurePreserving hT
  have hΦm : Measurable (kerFT φ) := by
    have hs : StronglyMeasurable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        Complex.exp (-(2 * Real.pi * Complex.I * (GwExponent.dot3 p.2 p.1 : ℂ))) * φ p.2) := by
      apply Measurable.stronglyMeasurable
      apply Measurable.mul
      · apply Continuous.measurable
        unfold GwExponent.dot3
        fun_prop
      · exact hφm.comp measurable_snd
    exact (hs.integral_prod_right' (ν := volume)).measurable
  have hF : ∀ ξ, 𝓕 g ξ = kerFT φ (coordEquiv ξ) := by
    intro ξ
    have hmeas : Measurable (fun l : ℝ × ℝ × ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (GwExponent.dot3 l (coordEquiv ξ) : ℂ))) * φ l) := by
      apply Measurable.mul
      · apply Continuous.measurable
        unfold GwExponent.dot3
        fun_prop
      · exact hφm
    have hcm := integral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      (φ := coordEquiv) hT.measurable.aemeasurable (f := fun l : ℝ × ℝ × ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (GwExponent.dot3 l (coordEquiv ξ) : ℂ))) * φ l)
      (by rw [hT.map_eq]; exact hmeas.aestronglyMeasurable)
    rw [hT.map_eq] at hcm
    unfold kerFT
    rw [hcm, Real.fourier_eq]
    congr 1
    funext x
    rw [dot3_coord, Circle.smul_def, Real.fourierChar_apply]
    simp only [hg, Function.comp]
    congr 1
    push_cast
    congr 1
    ring
  have hPl : eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume :=
    MeasureTheory.Integrable.eLpNorm_fourier_two_eq hg1 hg2
  have key : ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, MemLp f 2 →
      ∫⁻ x, ‖f x‖ₑ ^ 2 = eLpNorm f 2 volume ^ 2 := by
    intro f hf
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := f) (p := 2) two_ne_zero
      hf.aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat] at h
    exact h.symm
  have hΦm' : AEMeasurable (fun y => ‖kerFT φ y‖ₑ ^ 2) volume :=
    ((hΦm.eNorm).pow_const 2).aemeasurable
  have hL : ∫⁻ y, ‖kerFT φ y‖ₑ ^ 2 = ∫⁻ ξ, ‖𝓕 g ξ‖ₑ ^ 2 := by
    rw [← hT.lintegral_comp' hΦm']
    simp_rw [hF]
  have hR : ∫⁻ l, ‖φ l‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
    rw [← hT.lintegral_comp' (f := fun l => ‖φ l‖ₑ ^ 2) (hφm.eNorm.pow_const 2).aemeasurable]
    rfl
  rw [hL, hR, key _ (MeasureTheory.Integrable.memLp_fourier_two hg1 hg2), key g hg2, hPl]

open MeasureTheory Complex

/-- The phase factor of one source `λ` at difference coordinates `q`. -/
private noncomputable def phaseE (lam : ℝ × ℝ × ℝ) (q : ℝ × ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicP q) : ℂ))

private lemma halfResponse_eq (G : ℝ × ℝ → ℂ) (lam : ℝ × ℝ × ℝ) :
    halfResponse G lam = ∫ q in {q : ℝ × ℝ | 0 < q.1}, G q * phaseE lam q := rfl

private lemma norm_phaseE (lam : ℝ × ℝ × ℝ) (q : ℝ × ℝ) : ‖phaseE lam q‖ = 1 := by
  unfold phaseE
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((dot3 lam (cubicP q) : ℝ) : ℂ)
      = ((2 * Real.pi * dot3 lam (cubicP q) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_phaseE_lam (q : ℝ × ℝ) : Continuous fun lam => phaseE lam q := by
  unfold phaseE dot3 cubicP
  fun_prop

private lemma measurable_phaseE_q (lam : ℝ × ℝ × ℝ) : Measurable fun q => phaseE lam q := by
  apply Continuous.measurable
  unfold phaseE dot3 cubicP
  fun_prop

/-- The one-sided response is continuous in `λ` for `G ∈ L¹`. -/
private lemma continuous_halfResponse (G : ℝ × ℝ → ℂ) (hG : Measurable G) (hG1 : Integrable G) :
    Continuous (halfResponse G) := by
  have h : halfResponse G = fun lam => ∫ q, G q * phaseE lam q ∂(volume.restrict {q : ℝ × ℝ | 0 < q.1}) :=
    funext fun lam => halfResponse_eq G lam
  rw [h]
  refine continuous_of_dominated (bound := fun q => ‖G q‖) (fun lam => ?_) (fun lam => ?_)
    hG1.norm.integrableOn ?_
  · exact (hG.mul (measurable_phaseE_q lam)).aestronglyMeasurable
  · apply ae_of_all
    intro q
    rw [norm_mul, norm_phaseE, mul_one]
  · apply ae_of_all
    intro q
    exact continuous_const.mul (continuous_phaseE_lam q)

/-- The trivial bound `|R_G(λ)| ≤ ∫_{h>0} |G|`. -/
private lemma norm_halfResponse_le (G : ℝ × ℝ → ℂ) (lam : ℝ × ℝ × ℝ) :
    ‖halfResponse G lam‖ ≤ ∫ q in {q : ℝ × ℝ | 0 < q.1}, ‖G q‖ := by
  rw [halfResponse_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext q
  rw [norm_mul, norm_phaseE, mul_one]

private lemma dot3_add_right (a b c : ℝ × ℝ × ℝ) : dot3 a (b + c) = dot3 a b + dot3 a c := by
  simp only [dot3, Prod.fst_add, Prod.snd_add]
  ring

/-- Three phase factors multiply to the phase of the summed cubic coordinates. -/
private lemma phaseE_triple (lam : ℝ × ℝ × ℝ) (q₁ q₂ q₃ : ℝ × ℝ) :
    phaseE lam q₁ * phaseE lam q₂ * phaseE lam q₃ =
      Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicP q₁ + cubicP q₂ + cubicP q₃) : ℂ)) := by
  unfold phaseE
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [dot3_add_right, dot3_add_right]
  push_cast
  ring

/-- The cube of the one-sided response as an integral over three sources. -/
private lemma halfResponse_pow_three (G : ℝ × ℝ → ℂ) (lam : ℝ × ℝ × ℝ) :
    halfResponse G lam ^ 3 = ∫ x : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)),
      G x.1 * (G x.2.1 * G x.2.2) * Complex.exp (2 * Real.pi * Complex.I *
        (dot3 lam (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2) : ℂ))
      ∂((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod
        ((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod (volume.restrict {q : ℝ × ℝ | 0 < q.1}))) := by
  set μ := volume.restrict {q : ℝ × ℝ | 0 < q.1} with hμ
  set f : ℝ × ℝ → ℂ := fun q => G q * phaseE lam q with hf
  have hpow : halfResponse G lam ^ 3 = (∫ q, f q ∂μ) * ((∫ q, f q ∂μ) * (∫ q, f q ∂μ)) := by
    rw [halfResponse_eq]
    ring
  have h1 := integral_prod_mul (μ := μ) (ν := μ) f f
  have h2 := integral_prod_mul (μ := μ) (ν := μ.prod μ) f (fun p : (ℝ × ℝ) × (ℝ × ℝ) => f p.1 * f p.2)
  beta_reduce at h2
  rw [h1] at h2
  rw [hpow, ← h2]
  congr 1
  funext z
  simp only [hf]
  rw [← phaseE_triple]
  ring

/-- The conjugate of the kernel transform as an integral against `conj φ`. -/
private lemma integral_exp_mul_conj (φ : ℝ × ℝ × ℝ → ℂ) (y : ℝ × ℝ × ℝ) :
    ∫ l, Complex.exp (2 * Real.pi * Complex.I * (dot3 l y : ℂ)) * (starRingEnd ℂ) (φ l)
      = (starRingEnd ℂ) (kerFT φ y) := by
  have hc : ∀ l : ℝ × ℝ × ℝ, (starRingEnd ℂ) (-(2 * Real.pi * Complex.I * (dot3 l y : ℂ)))
      = 2 * Real.pi * Complex.I * (dot3 l y : ℂ) := fun l => by
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  unfold kerFT
  rw [← integral_conj]
  congr 1
  funext l
  rw [map_mul, ← Complex.exp_conj, hc l]

/-- The phase factor `exp(2πi t)` has modulus one for real `t`. -/
private lemma norm_exp_two_pi_I (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Integrability of the six-fold product `G(q₁) G(q₂) G(q₃)` over the three half-planes. -/
private lemma integrable_triple (G : ℝ × ℝ → ℂ) (hG1 : Integrable G) :
    Integrable (fun x : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => G x.1 * (G x.2.1 * G x.2.2))
      ((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod
        ((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod (volume.restrict {q : ℝ × ℝ | 0 < q.1}))) := by
  have hR : Integrable G (volume.restrict {q : ℝ × ℝ | 0 < q.1}) := hG1.restrict
  have h2 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => G p.1 * G p.2)
      ((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod (volume.restrict {q : ℝ × ℝ | 0 < q.1})) :=
    hR.mul_prod hR
  exact hR.mul_prod h2

/-- Duality identity: `∫ R_G³ φ̄ = ∫∫∫ G G G · conj(φ̂(S))` by Fubini. -/
private lemma duality (G : ℝ × ℝ → ℂ) (hGm : Measurable G) (hG1 : Integrable G)
    (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ) (hφ1 : Integrable φ) :
    ∫ lam, halfResponse G lam ^ 3 * (starRingEnd ℂ) (φ lam) =
      ∫ x : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)),
        G x.1 * (G x.2.1 * G x.2.2) *
          (starRingEnd ℂ) (kerFT φ (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2))
        ∂((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod
          ((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod (volume.restrict {q : ℝ × ℝ | 0 < q.1}))) := by
  have hH := integrable_triple G hG1
  have hmeasH : Measurable (fun x : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => G x.1 * (G x.2.1 * G x.2.2)) :=
    (hGm.comp measurable_fst).mul ((hGm.comp (measurable_fst.comp measurable_snd)).mul
      (hGm.comp (measurable_snd.comp measurable_snd)))
  have hecont : Continuous fun p : (ℝ × ℝ × ℝ) × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) =>
      Complex.exp (2 * Real.pi * Complex.I * (dot3 p.1
        (cubicP p.2.1 + cubicP p.2.2.1 + cubicP p.2.2.2) : ℂ)) := by
    unfold dot3 cubicP
    fun_prop
  have hK : Integrable (Function.uncurry fun (lam : ℝ × ℝ × ℝ)
      (x : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) =>
        G x.1 * (G x.2.1 * G x.2.2) * Complex.exp (2 * Real.pi * Complex.I *
          (dot3 lam (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2) : ℂ)) * (starRingEnd ℂ) (φ lam))
      (volume.prod ((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod
        ((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod (volume.restrict {q : ℝ × ℝ | 0 < q.1})))) := by
    refine Integrable.mono' (Integrable.mul_prod hφ1.norm hH.norm) ?_ ?_
    · apply Measurable.aestronglyMeasurable
      have hm1 : Measurable fun p : (ℝ × ℝ × ℝ) × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) =>
          G p.2.1 * (G p.2.2.1 * G p.2.2.2) := hmeasH.comp measurable_snd
      exact ((hm1.mul (hecont.measurable)).mul
        (Complex.continuous_conj.measurable.comp (hφm.comp measurable_fst)))
    · apply ae_of_all
      intro p
      simp only [Function.uncurry, norm_mul, norm_exp_two_pi_I, Complex.norm_conj, mul_one]
      exact le_of_eq (by ring)
  simp only [halfResponse_pow_three, ← integral_mul_const]
  rw [integral_integral_swap hK]
  congr 1
  funext x
  have hx : ∀ lam : ℝ × ℝ × ℝ, G x.1 * (G x.2.1 * G x.2.2) *
      Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2) : ℂ))
        * (starRingEnd ℂ) (φ lam) =
      G x.1 * (G x.2.1 * G x.2.2) * (Complex.exp
        (2 * Real.pi * Complex.I * (dot3 lam (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2) : ℂ))
          * (starRingEnd ℂ) (φ lam)) := fun lam => mul_assoc _ _ _
  simp_rw [hx]
  rw [integral_const_mul, integral_exp_mul_conj]

/-- Real AM-GM with the constants of the duality bound: `ab ≤ 2π²a² + b²/(8π²)`. -/
private lemma amgm_real (a b : ℝ) :
    a * b ≤ 2 * Real.pi ^ 2 * a ^ 2 + 1 / (8 * Real.pi ^ 2) * b ^ 2 := by
  have hp : 0 < 8 * Real.pi ^ 2 := by positivity
  have key : 2 * Real.pi ^ 2 * a ^ 2 + 1 / (8 * Real.pi ^ 2) * b ^ 2 - a * b
      = (4 * Real.pi ^ 2 * a - b) ^ 2 / (8 * Real.pi ^ 2) := by
    field_simp
    ring
  have : 0 ≤ (4 * Real.pi ^ 2 * a - b) ^ 2 / (8 * Real.pi ^ 2) := by positivity
  linarith

/-- The pointwise AM-GM step in `ℝ≥0∞`. -/
private lemma enorm_mul_le_amgm (a b : ℂ) :
    ‖a‖ₑ * ‖b‖ₑ ≤ ENNReal.ofReal (2 * Real.pi ^ 2) * ‖a‖ₑ ^ 2 +
      ENNReal.ofReal (1 / (8 * Real.pi ^ 2)) * ‖b‖ₑ ^ 2 := by
  have h1 : ‖a‖ₑ * ‖b‖ₑ = ENNReal.ofReal (‖a‖ * ‖b‖) := by
    rw [ENNReal.ofReal_mul (norm_nonneg a), ofReal_norm, ofReal_norm]
  have h2 : ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg a), ofReal_norm]
  have h3 : ‖b‖ₑ ^ 2 = ENNReal.ofReal (‖b‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg b), ofReal_norm]
  rw [h1, h2, h3, ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 * Real.pi ^ 2 by positivity),
    ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 1 / (8 * Real.pi ^ 2) by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (amgm_real _ _)

/-- `∫⁻ |G(q₁)G(q₂)G(q₃)|²` factorises over the three half-planes. -/
private lemma lintegral_triple_sq (G : ℝ × ℝ → ℂ) (hGm : Measurable G) :
    ∫⁻ x : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)), ‖G x.1 * (G x.2.1 * G x.2.2)‖ₑ ^ 2
      ∂((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod
        ((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod (volume.restrict {q : ℝ × ℝ | 0 < q.1})))
      = (∫⁻ q, ‖G q‖ₑ ^ 2 ∂(volume.restrict {q : ℝ × ℝ | 0 < q.1})) ^ 3 := by
  have hm : Measurable fun q => ‖G q‖ₑ ^ 2 := hGm.eNorm.pow_const 2
  simp only [eNorm_mul, mul_pow]
  have h2 := lintegral_prod_mul (μ := volume.restrict {q : ℝ × ℝ | 0 < q.1})
    (ν := (volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod (volume.restrict {q : ℝ × ℝ | 0 < q.1}))
    (f := fun q => ‖G q‖ₑ ^ 2) (g := fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖G p.1‖ₑ ^ 2 * ‖G p.2‖ₑ ^ 2)
    hm.aemeasurable ((hm.comp measurable_fst).mul (hm.comp measurable_snd)).aemeasurable
  have h1 := lintegral_prod_mul (μ := volume.restrict {q : ℝ × ℝ | 0 < q.1})
    (ν := volume.restrict {q : ℝ × ℝ | 0 < q.1})
    (f := fun q => ‖G q‖ₑ ^ 2) (g := fun q => ‖G q‖ₑ ^ 2) hm.aemeasurable hm.aemeasurable
  beta_reduce at h2
  rw [h2, h1]
  ring

/-- Splitting the iterated lintegral into the product measure and applying `triple_density`. -/
private lemma lintegral_sum_le (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)), f (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2)
      ∂((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod
        ((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod (volume.restrict {q : ℝ × ℝ | 0 < q.1})))
      ≤ ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ y, f y := by
  have hS : Continuous (fun x : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      cubicP x.1 + cubicP x.2.1 + cubicP x.2.2) := by
    unfold cubicP
    fun_prop
  have hmeas : Measurable (fun x : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      f (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2)) := hf.comp hS.measurable
  have e1 : ∫⁻ x : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)), f (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2)
      ∂((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod
        ((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod (volume.restrict {q : ℝ × ℝ | 0 < q.1})))
      = ∫⁻ q₁, ∫⁻ q₂, ∫⁻ q₃, f (cubicP q₁ + cubicP q₂ + cubicP q₃)
          ∂(volume.restrict {q : ℝ × ℝ | 0 < q.1}) ∂(volume.restrict {q : ℝ × ℝ | 0 < q.1})
          ∂(volume.restrict {q : ℝ × ℝ | 0 < q.1}) := by
    rw [lintegral_prod _ hmeas.aemeasurable]
    refine lintegral_congr fun q₁ => ?_
    have hc : Continuous (fun y : (ℝ × ℝ) × (ℝ × ℝ) =>
        cubicP q₁ + cubicP y.1 + cubicP y.2) := by
      unfold cubicP
      fun_prop
    have hm2 : Measurable (fun y : (ℝ × ℝ) × (ℝ × ℝ) =>
        f (cubicP q₁ + cubicP y.1 + cubicP y.2)) := hf.comp hc.measurable
    dsimp only
    rw [lintegral_prod _ hm2.aemeasurable]
  rw [e1]
  exact triple_density f hf

/-- Absorption: `A ≤ X + A/2` with `A < ∞` gives `A ≤ 2X`. -/
private lemma absorb_half (A X : ℝ≥0∞) (hA : A ≠ ⊤) (h : A ≤ X + 2⁻¹ * A) : A ≤ 2 * X := by
  have hsplit : A = 2⁻¹ * A + 2⁻¹ * A := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hfin : 2⁻¹ * A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by norm_num)) hA
  have h2 : 2⁻¹ * A ≤ X := by
    refine ENNReal.le_of_add_le_add_right hfin ?_
    calc 2⁻¹ * A + 2⁻¹ * A = A := hsplit.symm
      _ ≤ X + 2⁻¹ * A := h
  calc A = 2⁻¹ * A + 2⁻¹ * A := hsplit
    _ ≤ X + X := add_le_add h2 h2
    _ = 2 * X := (two_mul X).symm

/-- Measurability of the kernel transform `Φ y = ∫ exp(-2πi λ·y) φ(λ) dλ`. -/
private lemma measurable_kerFT (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ) :
    Measurable (kerFT φ) := by
  have hs : StronglyMeasurable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      Complex.exp (-(2 * Real.pi * Complex.I * (GwExponent.dot3 p.2 p.1 : ℂ))) * φ p.2) := by
    apply Measurable.stronglyMeasurable
    apply Measurable.mul
    · apply Continuous.measurable
      unfold GwExponent.dot3
      fun_prop
    · exact hφm.comp measurable_snd
  exact (hs.integral_prod_right' (ν := volume)).measurable

/-- The dual bound: `‖∫ R_G³ φ̄‖ₑ ≤ 2π² N³ + (1/(8π²)) ∫⁻|Φ∘S|²`, with `N = ∫⁻_{h>0} |G|²`. -/
private lemma dual_bound (G : ℝ × ℝ → ℂ) (hGm : Measurable G) (hG1 : Integrable G)
    (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ) (hφ1 : Integrable φ) (hφ2 : MemLp φ 2 volume) :
    ‖∫ lam, halfResponse G lam ^ 3 * (starRingEnd ℂ) (φ lam)‖ₑ ≤
      ENNReal.ofReal (2 * Real.pi ^ 2) *
          (∫⁻ q, ‖G q‖ₑ ^ 2 ∂(volume.restrict {q : ℝ × ℝ | 0 < q.1})) ^ 3 +
        ENNReal.ofReal (1 / (8 * Real.pi ^ 2)) *
          (ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ l, ‖φ l‖ₑ ^ 2) := by
  rw [duality G hGm hG1 φ hφm hφ1]
  set μX := ((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod
    ((volume.restrict {q : ℝ × ℝ | 0 < q.1}).prod (volume.restrict {q : ℝ × ℝ | 0 < q.1}))) with hμX
  have hmeasH : Measurable (fun x : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => G x.1 * (G x.2.1 * G x.2.2)) :=
    (hGm.comp measurable_fst).mul ((hGm.comp (measurable_fst.comp measurable_snd)).mul
      (hGm.comp (measurable_snd.comp measurable_snd)))
  have hΦ : Measurable (fun x : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      ‖kerFT φ (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2)‖ₑ ^ 2) := by
    have hS : Continuous (fun x : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        cubicP x.1 + cubicP x.2.1 + cubicP x.2.2) := by
      unfold cubicP
      fun_prop
    exact ((measurable_kerFT φ hφm).comp hS.measurable).eNorm.pow_const 2
  calc ‖∫ x, G x.1 * (G x.2.1 * G x.2.2) *
          (starRingEnd ℂ) (kerFT φ (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2)) ∂μX‖ₑ
      ≤ ∫⁻ x, ‖G x.1 * (G x.2.1 * G x.2.2) *
          (starRingEnd ℂ) (kerFT φ (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2))‖ₑ ∂μX :=
        eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ x, ‖G x.1 * (G x.2.1 * G x.2.2)‖ₑ *
          ‖kerFT φ (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2)‖ₑ ∂μX :=
        lintegral_congr fun x => by simp [eNorm_mul]
    _ ≤ ∫⁻ x, (ENNReal.ofReal (2 * Real.pi ^ 2) * ‖G x.1 * (G x.2.1 * G x.2.2)‖ₑ ^ 2 +
          ENNReal.ofReal (1 / (8 * Real.pi ^ 2)) *
            ‖kerFT φ (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2)‖ₑ ^ 2) ∂μX :=
        lintegral_mono fun x => enorm_mul_le_amgm _ _
    _ = ENNReal.ofReal (2 * Real.pi ^ 2) * ∫⁻ x, ‖G x.1 * (G x.2.1 * G x.2.2)‖ₑ ^ 2 ∂μX +
          ENNReal.ofReal (1 / (8 * Real.pi ^ 2)) *
            ∫⁻ x, ‖kerFT φ (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2)‖ₑ ^ 2 ∂μX := by
        refine (lintegral_add_left' ((hmeasH.eNorm.pow_const 2).const_mul _).aemeasurable
          (fun x => ENNReal.ofReal (1 / (8 * Real.pi ^ 2)) *
            ‖kerFT φ (cubicP x.1 + cubicP x.2.1 + cubicP x.2.2)‖ₑ ^ 2)).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 * Real.pi ^ 2) *
          (∫⁻ q, ‖G q‖ₑ ^ 2 ∂(volume.restrict {q : ℝ × ℝ | 0 < q.1})) ^ 3 +
        ENNReal.ofReal (1 / (8 * Real.pi ^ 2)) *
          (ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ l, ‖φ l‖ₑ ^ 2) := by
        have hT2 := lintegral_sum_le (fun y => ‖kerFT φ y‖ₑ ^ 2)
          ((measurable_kerFT φ hφm).eNorm.pow_const 2)
        beta_reduce at hT2
        rw [plancherel_kernel φ hφm hφ1 hφ2] at hT2
        rw [lintegral_triple_sq G hGm]
        gcongr

/-- Constant identity used to absorb the second term of the dual bound. -/
private lemma const_half : ENNReal.ofReal (1 / (8 * Real.pi ^ 2)) *
    ENNReal.ofReal (4 * Real.pi ^ 2) = 2⁻¹ := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  have h : 1 / (8 * Real.pi ^ 2) * (4 * Real.pi ^ 2) = (2 : ℝ)⁻¹ := by
    field_simp
    norm_num
  rw [h, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

/-- The constant `2 · ofReal(2π²) = ofReal(4π²)`. -/
private lemma const_double : (2 : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi ^ 2) =
    ENNReal.ofReal (4 * Real.pi ^ 2) := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring


/-- For `φ` with `ψ conj φ = |φ|²` pointwise, the dual pairing has modulus `∫⁻|φ|²`. -/
private lemma enorm_integral_conj_eq (ψ φ : ℝ × ℝ × ℝ → ℂ)
    (hψ : ∀ lam, ψ lam * (starRingEnd ℂ) (φ lam) = ((‖φ lam‖ ^ 2 : ℝ) : ℂ))
    (hint : Integrable (fun l => ‖φ l‖ ^ 2)) :
    ‖∫ lam, ψ lam * (starRingEnd ℂ) (φ lam)‖ₑ = ∫⁻ l, ‖φ l‖ₑ ^ 2 := by
  simp only [hψ]
  have hI : ∫ lam, ((‖φ lam‖ ^ 2 : ℝ) : ℂ) = ((∫ lam, ‖φ lam‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  rw [hI]
  have hr : 0 ≤ ∫ l, ‖φ l‖ ^ 2 := integral_nonneg fun l => by positivity
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun l => by positivity)]
  exact lintegral_congr fun l => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The core bound for a measurable, integrable kernel `G`, with the half-plane integral. -/
private lemma core_bound (G : ℝ × ℝ → ℂ) (hGm : Measurable G) (hG1 : Integrable G) :
    ∫⁻ lam, ‖halfResponse G lam‖ₑ ^ 6 ≤
      ENNReal.ofReal (4 * Real.pi ^ 2) *
        (∫⁻ q, ‖G q‖ₑ ^ 2 ∂(volume.restrict {q : ℝ × ℝ | 0 < q.1})) ^ 3 := by
  set N := ∫⁻ q, ‖G q‖ₑ ^ 2 ∂(volume.restrict {q : ℝ × ℝ | 0 < q.1}) with hN
  set ψ : ℝ × ℝ × ℝ → ℂ := fun lam => halfResponse G lam ^ 3 with hψdef
  have hψc : Continuous ψ := (continuous_halfResponse G hGm hG1).pow 3
  set M : ℝ := ∫ q in {q : ℝ × ℝ | 0 < q.1}, ‖G q‖ with hM
  have hψb : ∀ lam, ‖ψ lam‖ ≤ M ^ 3 := fun lam => by
    rw [hψdef, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_halfResponse_le G lam) 3
  have key : ∀ n : ℕ, ∫⁻ l, ‖(Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator ψ l‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * Real.pi ^ 2) * N ^ 3 := by
    intro n
    set φ := (Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator ψ with hφdef
    have hφm : Measurable φ := hψc.measurable.indicator measurableSet_closedBall
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have hφ2 : MemLp φ 2 volume := by
      rw [hφdef, memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
      have hmeas : AEStronglyMeasurable ψ (volume.restrict (Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ))) :=
        hψc.aestronglyMeasurable
      exact MemLp.of_bound hmeas (M ^ 3) (ae_of_all _ fun l => hψb l)
    have hφ1 : Integrable φ volume := by
      rw [hφdef]
      exact (hψc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
        measurableSet_closedBall
    have hpt : ∀ lam, ψ lam * (starRingEnd ℂ) (φ lam) = ((‖φ lam‖ ^ 2 : ℝ) : ℂ) := by
      intro lam
      by_cases h : lam ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) n
      · rw [hφdef, Set.indicator_of_mem h, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · rw [hφdef, Set.indicator_of_notMem h]
        simp
    have hsq := enorm_integral_conj_eq ψ φ hpt (hφ2.integrable_norm_pow two_ne_zero)
    have hdual := dual_bound G hGm hG1 φ hφm hφ1 hφ2
    rw [hsq] at hdual
    have hA : ∫⁻ l, ‖φ l‖ₑ ^ 2 ≠ ⊤ := by
      have h := hφ2.eLpNorm_lt_top
      have h2 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := φ) (p := 2) two_ne_zero
        hφ2.aestronglyMeasurable
      simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat] at h2
      rw [← h2]
      exact ENNReal.pow_ne_top h.ne
    have hcomb : ∫⁻ l, ‖φ l‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * Real.pi ^ 2) * N ^ 3 +
        2⁻¹ * ∫⁻ l, ‖φ l‖ₑ ^ 2 := by
      refine hdual.trans (add_le_add le_rfl ?_)
      rw [← mul_assoc, const_half]
    have habs := absorb_half _ _ hA hcomb
    rw [← mul_assoc, const_double] at habs
    exact habs
  have hLI : ∫⁻ lam, ‖halfResponse G lam‖ₑ ^ 6 = ∫⁻ lam, ⨆ n : ℕ,
      (Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator (fun l => ‖ψ l‖ₑ ^ 2) lam := by
    refine lintegral_congr fun lam => ?_
    have hψe : ‖halfResponse G lam‖ₑ ^ 6 = ‖ψ lam‖ₑ ^ 2 := by
      rw [hψdef]
      simp only [eNorm_pow]
      rw [← pow_mul]
    rw [hψe]
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_ge ‖lam‖
      refine le_trans (le_of_eq ?_) (le_iSup _ n)
      rw [Set.indicator_of_mem (by rw [mem_closedBall_zero_iff]; exact hn)]
    · exact iSup_le fun n => Set.indicator_le_self _ _ lam
  rw [hLI, lintegral_iSup]
  · refine iSup_le fun n => ?_
    have hind : ∫⁻ lam, (Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator (fun l => ‖ψ l‖ₑ ^ 2) lam
        = ∫⁻ l, ‖(Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator ψ l‖ₑ ^ 2 :=
      lintegral_congr fun l => by
        by_cases h : l ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) n <;> simp [h]
    rw [hind]
    exact key n
  · intro n
    exact (hψc.measurable.eNorm.pow_const 2).indicator measurableSet_closedBall
  · intro m n hmn x
    exact Set.indicator_le_indicator_of_subset
      (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)) (fun a => zero_le) x

end OneSided

open OneSided

/-- The sixth moment of the one-sided response: `∫ |R_F|⁶ ≤ 4π² ‖F‖₂⁶` (package B2). -/
theorem halfResponse_sixth (F : ℝ × ℝ → ℂ) (hF1 : Integrable F) (hF2 : MemLp F 2) :
    ∫⁻ lam, ‖halfResponse F lam‖ₑ ^ 6 ≤
      ENNReal.ofReal (4 * Real.pi ^ 2) * (∫⁻ q, ‖F q‖ₑ ^ 2) ^ 3 := by
  obtain ⟨G, hGm, hGF⟩ : ∃ G : ℝ × ℝ → ℂ, Measurable G ∧ G =ᵐ[volume] F :=
    ⟨hF1.1.mk F, hF1.1.stronglyMeasurable_mk.measurable, hF1.1.ae_eq_mk.symm⟩
  have hG1 : Integrable G := hF1.congr hGF.symm
  have hR : halfResponse F = halfResponse G := by
    funext lam
    rw [halfResponse_eq, halfResponse_eq]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hGF] with q hq
    rw [hq]
  have hlint : ∫⁻ q, ‖F q‖ₑ ^ 2 = ∫⁻ q, ‖G q‖ₑ ^ 2 :=
    lintegral_congr_ae (by filter_upwards [hGF] with q hq; rw [hq])
  rw [hR, hlint]
  refine (core_bound G hGm hG1).trans ?_
  have hN : ∫⁻ q, ‖G q‖ₑ ^ 2 ∂(volume.restrict {q : ℝ × ℝ | 0 < q.1}) ≤ ∫⁻ q, ‖G q‖ₑ ^ 2 :=
    lintegral_mono' Measure.restrict_le_self le_rfl
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le) hN 3) (zero_le)

end GwExponent
