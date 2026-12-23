-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhDefs

/-!
# Yh package: duality identity, continuity and bounds of extension operators and of `kerFT`

Source: EXTENSION.md sect. C ("Let `ℰ g` be the Fourier transform of the pushforward ...") in duality form; the model is the
private lemma `duality` of `Footprint/OneSided.lean` (lines 241-285), with the six-fold map replaced by a general `F`.

* `yh_kerFT_norm_le`: `‖φ̂(y)‖ ≤ ∫ ‖φ‖`. Plan: `unfold OneSided.kerFT`; `norm_integral_le_integral_norm`; the phase has norm
  one (`Complex.norm_exp_ofReal_mul_I` after rewriting `-(2π i t) = (-(2π t) : ℝ) * I`), `norm_mul`, `one_mul`.
* `yh_kerFT_continuous`: `continuous_of_dominated` with bound `‖φ l‖` (integrable), the integrand
  `y ↦ exp(-(2πi l·y)) φ l` is continuous for each `l` (`unfold dot3; fun_prop`), measurability in `l` from
  `hφ.aestronglyMeasurable.mul` of a continuous function.
* `yh_ext_norm_le`, `yh_ext_continuous`: same for `yeExtG ν F f` (bound `‖f x‖`, `yePhase` has norm one:
  `yePhase lam y = exp((2π dot3 lam y : ℝ) * I)`; continuity in `lam` of `dot3 lam (F x)`: `unfold dot3; fun_prop`).
* `yh_yeF_continuous`: `yeF ε` is a finite sum of continuous maps (`continuous_finset_sum`, `cubicp` by `fun_prop`).
* `yh_surf_continuous`, `yh_map_continuous`: `unfold yhSurf yhMap yeSurf; fun_prop`.
* `yh_duality`: `∫ E_F f · φ̄ = ∫ f · conj(φ̂ ∘ F)`. Plan: copy `OneSided.duality`: write `∫ (∫ f x · e(λ·Fx) dν) · conj φ(λ)`
  as `∫∫` (`integral_mul_const` inside), `integral_integral_swap` with integrability on `volume.prod ν` from
  `Integrable.mono' (hφ.norm.mul_prod hf.norm)` (pointwise `‖·‖ = ‖φ λ‖ ‖f x‖`), measurability:
  `hf.aestronglyMeasurable.snd` (`AEStronglyMeasurable.snd`), continuity of the phase in `(λ, F x)`, `hφm.comp measurable_fst`;
  then `integral_const_mul` and the conjugation identity `∫ e(λ·y) conj φ(λ) dλ = conj (kerFT φ y)` (`integral_conj`,
  `Complex.exp_conj`, as `OneSided.integral_exp_mul_conj`, private there: re-prove, 12 lines).
* `yh_prof_measurable`: `(s, q) ↦ ‖kerFT φ (yhSurf s q)‖ₑ ^ 2` is continuous (`yh_kerFT_continuous`), hence measurable on
  `ℝ × (ℝ × ℝ)`; `Measurable.lintegral_prod_right'` for the measure `volume.restrict yhQ` (s-finite).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The phase `exp(-2πi t)` of the kernel transform has modulus one for real `t`. -/
private lemma norm_phase_neg_two_pi (t : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ)))‖ = 1 := by
  rw [show -(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((-(2 * Real.pi * t) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The phase `exp(2πi t)` has modulus one for real `t`. -/
private lemma norm_phase_two_pi (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The extension phase `λ ↦ e^{2πi λ·y}` of `yePhase` has modulus one. -/
private lemma norm_yePhase (lam y : ℝ × ℝ × ℝ) : ‖yePhase lam y‖ = 1 := by
  unfold yePhase
  exact norm_phase_two_pi _

/-- The kernel transform is bounded by the `L¹` norm of `φ`. -/
private lemma norm_kerFT_le_integral (φ : ℝ × ℝ × ℝ → ℂ) (y : ℝ × ℝ × ℝ) :
    ‖OneSided.kerFT φ y‖ ≤ ∫ l, ‖φ l‖ := by
  unfold OneSided.kerFT
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [norm_mul, norm_phase_neg_two_pi, one_mul]

/-- The integrand of the kernel transform is continuous in `y`. -/
private lemma continuous_kerFT_integrand (l : ℝ × ℝ × ℝ) :
    Continuous fun y : ℝ × ℝ × ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (GwExponent.dot3 l y : ℂ))) := by
  unfold GwExponent.dot3
  fun_prop

/-- The kernel phase `exp(-2πi l·y)` is continuous in `l` for fixed `y`. -/
private lemma continuous_kerFT_phase_l (y : ℝ × ℝ × ℝ) :
    Continuous fun l : ℝ × ℝ × ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (GwExponent.dot3 l y : ℂ))) := by
  unfold GwExponent.dot3
  fun_prop

/-- The extension phase is continuous in `λ` for fixed `y`. -/
private lemma continuous_yePhase_lam (y : ℝ × ℝ × ℝ) : Continuous fun lam : ℝ × ℝ × ℝ => yePhase lam y := by
  unfold yePhase GwExponent.dot3
  fun_prop

/-- The extension phase is continuous in `y` for fixed `λ`. -/
private lemma continuous_yePhase_y (lam : ℝ × ℝ × ℝ) : Continuous fun y : ℝ × ℝ × ℝ => yePhase lam y := by
  unfold yePhase GwExponent.dot3
  fun_prop

/-- The extension phase is continuous jointly in `(λ, y)`. -/
private lemma continuous_yePhase_joint :
    Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => yePhase p.1 p.2 := by
  unfold yePhase GwExponent.dot3
  fun_prop

/-- Conjugate form of the phase integral: `∫ e^{2πi λ·y} conj φ(λ) dλ = conj (φ̂(y))`. -/
private lemma integral_yePhase_mul_conj (φ : ℝ × ℝ × ℝ → ℂ) (y : ℝ × ℝ × ℝ) :
    ∫ l, yePhase l y * (starRingEnd ℂ) (φ l) = (starRingEnd ℂ) (OneSided.kerFT φ y) := by
  have hc : ∀ l : ℝ × ℝ × ℝ, (starRingEnd ℂ) (-(2 * Real.pi * Complex.I * (GwExponent.dot3 l y : ℂ)))
      = 2 * Real.pi * Complex.I * (GwExponent.dot3 l y : ℂ) := fun l => by
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  unfold OneSided.kerFT yePhase
  rw [← integral_conj]
  congr 1
  funext l
  rw [map_mul, ← Complex.exp_conj, hc l]

/-- The kernel transform of an integrable function is continuous. -/
theorem yh_kerFT_norm_le (φ : ℝ × ℝ × ℝ → ℂ) (y : ℝ × ℝ × ℝ) :
    ‖OneSided.kerFT φ y‖ ≤ ∫ l, ‖φ l‖ := by
  exact norm_kerFT_le_integral φ y

theorem yh_kerFT_continuous (φ : ℝ × ℝ × ℝ → ℂ) (hφ : Integrable φ) :
    Continuous (OneSided.kerFT φ) := by
  unfold OneSided.kerFT
  refine continuous_of_dominated (bound := fun l => ‖φ l‖) ?_ ?_ hφ.norm ?_
  · intro y
    exact (continuous_kerFT_phase_l y).aestronglyMeasurable.mul hφ.aestronglyMeasurable
  · intro y
    exact ae_of_all _ fun l => le_of_eq (by rw [norm_mul, norm_phase_neg_two_pi, one_mul])
  · exact ae_of_all _ fun l => (continuous_kerFT_integrand l).mul continuous_const

theorem yh_ext_norm_le {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ) (f : X → ℂ)
    (lam : ℝ × ℝ × ℝ) : ‖yeExtG ν F f lam‖ ≤ ∫ x, ‖f x‖ ∂ν := by
  unfold yeExtG
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [norm_mul, norm_yePhase, mul_one]

theorem yh_ext_continuous {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ)
    (hF : Measurable F) (f : X → ℂ) (hf : Integrable f ν) : Continuous (yeExtG ν F f) := by
  unfold yeExtG
  refine continuous_of_dominated (bound := fun x => ‖f x‖) ?_ ?_ hf.norm ?_
  · intro lam
    have hm : Measurable fun x => yePhase lam (F x) := (continuous_yePhase_y lam).measurable.comp hF
    exact hf.aestronglyMeasurable.mul hm.aestronglyMeasurable
  · intro lam
    exact ae_of_all _ fun x => le_of_eq (by rw [norm_mul, norm_yePhase, mul_one])
  · exact ae_of_all _ fun x => continuous_const.mul (continuous_yePhase_lam (F x))

theorem yh_yeF_continuous {k : ℕ} (ε : Fin k → Bool) : Continuous (yeF ε) := by
  unfold yeF cubicp
  fun_prop

theorem yh_surf_continuous (s : ℝ) : Continuous (yhSurf s) := by
  unfold yhSurf yeSurf
  fun_prop

theorem yh_map_continuous : Continuous yhMap := by
  unfold yhMap yhSurf yeSurf
  fun_prop

/-- Duality: `∫ E_F f · conj φ = ∫ f · conj (φ̂ ∘ F)`. -/
theorem yh_duality {X : Type*} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν] (F : X → ℝ × ℝ × ℝ)
    (hF : Measurable F) (f : X → ℂ) (hf : Integrable f ν) (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ)
    (hφ : Integrable φ) :
    ∫ lam, yeExtG ν F f lam * starRingEnd ℂ (φ lam) =
      ∫ x, f x * starRingEnd ℂ (OneSided.kerFT φ (F x)) ∂ν := by
  have hK : Integrable (Function.uncurry fun (lam : ℝ × ℝ × ℝ) (x : X) =>
      f x * yePhase lam (F x) * (starRingEnd ℂ) (φ lam)) (volume.prod ν) := by
    refine Integrable.mono' (hφ.norm.mul_prod hf.norm) ?_ ?_
    · have h1 : AEStronglyMeasurable (fun p : (ℝ × ℝ × ℝ) × X => f p.2) (volume.prod ν) :=
        hf.aestronglyMeasurable.comp_snd
      have h2 : AEStronglyMeasurable (fun p : (ℝ × ℝ × ℝ) × X => yePhase p.1 (F p.2)) (volume.prod ν) :=
        (continuous_yePhase_joint.measurable.comp (measurable_fst.prodMk (hF.comp measurable_snd))).aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun p : (ℝ × ℝ × ℝ) × X => (starRingEnd ℂ) (φ p.1)) (volume.prod ν) :=
        (Complex.continuous_conj.measurable.comp (hφm.comp measurable_fst)).aestronglyMeasurable
      exact (h1.mul h2).mul h3
    · exact ae_of_all _ fun p => by
        simp only [Function.uncurry, norm_mul, norm_yePhase, Complex.norm_conj, mul_one]
        exact le_of_eq (mul_comm _ _)
  unfold yeExtG
  simp only [← integral_mul_const]
  rw [integral_integral_swap hK]
  congr 1
  funext x
  have hx : ∀ lam : ℝ × ℝ × ℝ, f x * yePhase lam (F x) * (starRingEnd ℂ) (φ lam) =
      f x * (yePhase lam (F x) * (starRingEnd ℂ) (φ lam)) := fun lam => mul_assoc _ _ _
  simp_rw [hx]
  rw [integral_const_mul, integral_yePhase_mul_conj]

theorem yh_prof_measurable (φ : ℝ × ℝ × ℝ → ℂ) (hφ : Integrable φ) : Measurable (yhProf φ) := by
  have hc : Measurable fun p : ℝ × (ℝ × ℝ) => ‖OneSided.kerFT φ (yhSurf p.1 p.2)‖ₑ ^ 2 := by
    have h1 : Continuous fun p : ℝ × (ℝ × ℝ) => OneSided.kerFT φ (yhMap p) :=
      (yh_kerFT_continuous φ hφ).comp yh_map_continuous
    exact (h1.measurable.eNorm).pow_const 2
  unfold yhProf
  exact Measurable.lintegral_prod_right' (f := fun p : ℝ × (ℝ × ℝ) => ‖OneSided.kerFT φ (yhSurf p.1 p.2)‖ₑ ^ 2)
    hc

end GwExponent.Algebra
