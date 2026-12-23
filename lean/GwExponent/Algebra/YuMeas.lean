-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuDefs

/-!
# Part Yu, package `YuMeas`: measurability of the GW signal in the source parameter

Needed to feed `gwSignal U t B D κ` as the signal family `s` of `exponent_twelve` (hypothesis `Measurable s`).
(The same fact is `xq_gw_measurable` of part Xq, which is proved in parallel; restated here to keep Yu independent.)

Statement.
* `yu_gwSignal_measurable`.

Proof plan.
* `Continuous.measurable`. `gwSignal U t B D κ = U ∘ φ` with `φ lam = fun j => c * exp(2πi dot3 lam (cubicp (t j)))`.
  `U` is continuous (`LinearMap.continuous_of_finiteDimensional`); `φ` is continuous (`continuous_pi`, then
  `Continuous.mul continuous_const (Complex.continuous_exp.comp _)`, `Complex.continuous_ofReal`, and `dot3 · c` is
  continuous: `unfold dot3`, `fun_prop` / `continuous_fst`, `continuous_snd`). `unfold gwSignal`; `fun_prop` may close it.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

theorem yu_gwSignal_measurable {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (t : Fin n → ℝ) (B D κ : ℝ) :
    Measurable (fun lam => gwSignal U t B D κ lam) := by
  have hU : Continuous (U : (Fin n → ℂ) → Sp d) := LinearMap.continuous_of_finiteDimensional U
  have hφ : Continuous (fun lam : ℝ × ℝ × ℝ => fun j : Fin n =>
      ((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j)) : ℂ))) := by
    apply continuous_pi
    intro j
    refine Continuous.mul continuous_const (Complex.continuous_exp.comp ?_)
    refine Continuous.mul continuous_const (Complex.continuous_ofReal.comp ?_)
    unfold dot3
    fun_prop
  unfold gwSignal
  exact (hU.comp hφ).measurable

end GwExponent.Algebra
