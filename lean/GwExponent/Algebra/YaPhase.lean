-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs
import GwExponent.Footprint.OneSided

/-!
# Part Ya, package YaPhase: algebra and regularity of the phase factor `yePhase`

`yePhase λ y = e^{2πi λ·y}` with `λ·y = dot3 λ y` (`Footprint/Defs.lean`, NOT the Euclidean inner product).
Statements: additivity and conjugation in `y`, modulus one, joint continuity, the conjugate kernel identity
`∫ e^{2πi l·y} conj φ(l) dl = conj (kerFT φ y)` (`OneSided.kerFT φ y = ∫ e^{-2πi l·y} φ(l) dl`), measurability of
`kerFT φ`. Source: `EXTENSION.md` sect. A (duality), Fourier convention of `Footprint/OneSided.lean`.

Proof plans (each 3-12 lines; the private lemmas of `OneSided.lean` are the templates, copy-adapt them):
* `ya_dot3_add_right`, `ya_dot3_neg_right`: `simp only [dot3, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; ring`
  (template `OneSided.dot3_add_right`, private).
* `ya_yePhase_add`: `unfold yePhase; rw [← Complex.exp_add, ya_dot3_add_right]; push_cast; ring_nf`
  (template `OneSided.phaseE_triple`).
* `ya_yePhase_neg`: `unfold yePhase; rw [← Complex.exp_conj]; congr 1; rw [ya_dot3_neg_right]`;
  `simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring`.
* `ya_norm_yePhase`: rewrite the argument as `((2 * π * dot3 λ y : ℝ) : ℂ) * I` (`push_cast; ring`) and use
  `Complex.norm_exp_ofReal_mul_I` (template `OneSided.norm_exp_two_pi_I`).
* `ya_enorm_yePhase`: `rw [← ofReal_norm, ya_norm_yePhase, ENNReal.ofReal_one]` (or `enorm_eq_nnnorm` + `nnnorm`).
* `ya_continuous_yePhase`: `unfold yePhase dot3; fun_prop`. The two one-variable versions: `.comp` with
  `Continuous.prodMk` or directly `unfold yePhase dot3; fun_prop`.
* `ya_integral_yePhase_conj`: copy of the private `OneSided.integral_exp_mul_conj` (lines 215-226 of OneSided.lean):
  `unfold OneSided.kerFT yePhase; rw [← integral_conj]; congr 1; funext l; rw [map_mul, ← Complex.exp_conj]`, then the
  conjugate of `-(2πi (l·y))` is `2πi (l·y)` (`simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring`).
* `ya_measurable_kerFT`: copy of the private `OneSided.measurable_kerFT` (lines 383-393):
  `StronglyMeasurable.integral_prod_right'` applied to the jointly measurable integrand.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem ya_dot3_add_right (a b c : ℝ × ℝ × ℝ) : dot3 a (b + c) = dot3 a b + dot3 a c := by
  simp only [GwExponent.dot3, Prod.fst_add, Prod.snd_add]
  ring

theorem ya_dot3_neg_right (a b : ℝ × ℝ × ℝ) : dot3 a (-b) = -dot3 a b := by
  simp only [GwExponent.dot3, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The phase of a sum is the product of the phases. -/
theorem ya_yePhase_add (lam a b : ℝ × ℝ × ℝ) :
    yePhase lam (a + b) = yePhase lam a * yePhase lam b := by
  unfold yePhase
  rw [← Complex.exp_add]
  congr 1
  rw [ya_dot3_add_right]
  push_cast
  ring

/-- The phase of `-y` is the conjugate phase. -/
theorem ya_yePhase_neg (lam y : ℝ × ℝ × ℝ) :
    yePhase lam (-y) = starRingEnd ℂ (yePhase lam y) := by
  unfold yePhase
  rw [← Complex.exp_conj]
  congr 1
  rw [ya_dot3_neg_right]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

theorem ya_norm_yePhase (lam y : ℝ × ℝ × ℝ) : ‖yePhase lam y‖ = 1 := by
  unfold yePhase
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (dot3 lam y : ℂ)
      = ((2 * Real.pi * dot3 lam y : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem ya_enorm_yePhase (lam y : ℝ × ℝ × ℝ) : ‖yePhase lam y‖ₑ = 1 := by
  rw [← ofReal_norm, ya_norm_yePhase, ENNReal.ofReal_one]

theorem ya_continuous_yePhase :
    Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => yePhase p.1 p.2 := by
  unfold yePhase GwExponent.dot3
  fun_prop

theorem ya_continuous_yePhase_left (y : ℝ × ℝ × ℝ) : Continuous fun lam => yePhase lam y := by
  unfold yePhase GwExponent.dot3
  fun_prop

theorem ya_continuous_yePhase_right (lam : ℝ × ℝ × ℝ) : Continuous fun y => yePhase lam y := by
  unfold yePhase GwExponent.dot3
  fun_prop

/-- The conjugate kernel transform as an integral against `conj φ`. -/
theorem ya_integral_yePhase_conj (φ : ℝ × ℝ × ℝ → ℂ) (y : ℝ × ℝ × ℝ) :
    ∫ l, yePhase l y * starRingEnd ℂ (φ l) = starRingEnd ℂ (OneSided.kerFT φ y) := by
  have hc : ∀ l : ℝ × ℝ × ℝ, (starRingEnd ℂ) (-(2 * Real.pi * Complex.I * (GwExponent.dot3 l y : ℂ)))
      = 2 * Real.pi * Complex.I * (GwExponent.dot3 l y : ℂ) := fun l => by
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  unfold OneSided.kerFT yePhase
  rw [← integral_conj]
  congr 1
  funext l
  rw [map_mul, ← Complex.exp_conj, hc l]

/-- Measurability of the kernel transform. -/
theorem ya_measurable_kerFT (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ) :
    Measurable (OneSided.kerFT φ) := by
  have hs : StronglyMeasurable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      Complex.exp (-(2 * Real.pi * Complex.I * (GwExponent.dot3 p.2 p.1 : ℂ))) * φ p.2) := by
    apply Measurable.stronglyMeasurable
    apply Measurable.mul
    · apply Continuous.measurable
      unfold GwExponent.dot3
      fun_prop
    · exact hφm.comp measurable_snd
  exact (hs.integral_prod_right' (ν := volume)).measurable

end GwExponent.Algebra
