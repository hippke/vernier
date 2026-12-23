-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtDefs

/-!
# Part Yt, package `YtMeas`: the GW signal family is measurable in the source parameter

Source: none (the hypothesis `Measurable s` of `exponent_twelve`).

Statement. `gwSignal_measurable`: `λ ↦ gwSignal U t B D κ λ` is measurable (indeed continuous).

Plan. `Continuous.measurable`. `gwSignal U t B D κ = U ∘ z` with
`z λ = fun j => c * Complex.exp (2π I (dot3 λ (cubicp (t j))))`; `z` is continuous (`continuous_pi`,
`fun_prop` after unfolding `dot3`, `cubicp`), and `U` is continuous as a linear map between finite-dimensional
real spaces (`LinearMap.continuous_of_finiteDimensional U`). `Continuous.comp`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem gwSignal_measurable {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (t : Fin n → ℝ) (B D κ : ℝ) :
    Measurable (gwSignal U t B D κ) := by
  have hU : Continuous U := LinearMap.continuous_of_finiteDimensional U
  have hc : Continuous (fun lam : ℝ × ℝ × ℝ => fun j : Fin n =>
      ((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j)) : ℂ))) := by
    apply continuous_pi
    intro j
    simp only [dot3, cubicp]
    fun_prop
  exact (hU.comp hc).measurable

end GwExponent.Algebra
