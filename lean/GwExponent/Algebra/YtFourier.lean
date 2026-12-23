-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtBasic

/-!
# Part Yt, package `YtFourier`: the profile `w` reproduces linear phases exactly

Source: THEOREM.md sect. 2 ("Fourier transform ... identically one on the range of instantaneous frequencies
divided by B"); EXTENSION.md sect. D ("linear phase is exact").

Statements.
* `fourier_ytW`: `𝓕 w = b`, i.e. `∫ e(-s ξ) w(s) ds = b(ξ)`.
* `ytW_pair`: `∫ w(s) e(f s) ds = b(-f)`.
* `ytW_pair_one`: for `|f| ≤ 1/4` the pairing is exactly `1`.

Plan.
* `fourier_ytW` (this proof was checked by the designer to compile, given `ytBumpS_apply`):
  `
  have h0 : 𝓕 (𝓕⁻ ytBumpS : 𝓢(ℝ, ℂ)) = ytBumpS :=
    FourierInvPair.fourier_fourierInv_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) ytBumpS
  have h := congrArg (fun g : 𝓢(ℝ, ℂ) => g ξ) h0
  have h1 : (𝓕 (𝓕⁻ ytBumpS : 𝓢(ℝ, ℂ))) ξ = 𝓕 (fun s : ℝ => (𝓕⁻ ytBumpS : 𝓢(ℝ, ℂ)) s) ξ := by
    rw [SchwartzMap.fourier_coe]
  rw [← ytBumpS_apply, ← h, h1]
  rfl
  `
* `ytW_pair`: `Real.fourier_real_eq_integral_exp_smul` at `w := -f`:
  `𝓕 g (-f) = ∫ v, Complex.exp (↑(-2 * π * v * (-f)) * I) • g v`; `smul_eq_mul`, `mul_comm`, and the exponent
  identity `↑(-2π v (-f)) * I = 2π I ↑(f v)` (`push_cast; ring`) under `integral_congr_ae`/`congr 1; funext`.
* `ytW_pair_one`: `ytW_pair`, `ytBumpC_eq_one` with `abs_neg`.
-/

open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal

namespace GwExponent.Algebra

theorem fourier_ytW (ξ : ℝ) : 𝓕 (fun s : ℝ => ytW s) ξ = ytBumpC ξ := by
  have h0 : 𝓕 (𝓕⁻ ytBumpS : 𝓢(ℝ, ℂ)) = ytBumpS :=
    FourierInvPair.fourier_fourierInv_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) ytBumpS
  have h := congrArg (fun g : 𝓢(ℝ, ℂ) => g ξ) h0
  have h1 : (𝓕 (𝓕⁻ ytBumpS : 𝓢(ℝ, ℂ))) ξ = 𝓕 (fun s : ℝ => (𝓕⁻ ytBumpS : 𝓢(ℝ, ℂ)) s) ξ := by
    rw [SchwartzMap.fourier_coe]
  rw [← ytBumpS_apply, ← h, h1]
  rfl

theorem ytW_pair (f : ℝ) :
    ∫ s : ℝ, ytW s * Complex.exp (2 * Real.pi * Complex.I * ((f * s : ℝ) : ℂ)) = ytBumpC (-f) := by
  rw [← fourier_ytW (-f), Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  ring

theorem ytW_pair_one {f : ℝ} (hf : |f| ≤ 1 / 4) :
    ∫ s : ℝ, ytW s * Complex.exp (2 * Real.pi * Complex.I * ((f * s : ℝ) : ℂ)) = 1 := by
  rw [ytW_pair, ytBumpC_eq_one (by rwa [abs_neg])]

end GwExponent.Algebra
