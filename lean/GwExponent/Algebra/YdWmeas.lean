-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdDefs

/-!
# Part Yd, package YdWmeas: measurability of `W`, `yeS`, `ydK4`, `ydWv`

Statements: `(s, z) ↦ yeWint s z` is measurable, hence `yeW` is (`yd_W_measurable'` = `yd_W_measurable` of
`YdMain`); `yeS` is measurable; `ydK4` is jointly measurable; `ydWv` is measurable.
Source: ("Traps": `1/(√·√·)` with `1/0 = 0`).

Proof plan:
* All integrands are built from `Real.sqrt` (continuous: `Real.continuous_sqrt.measurable`), `abs`
  (`continuous_abs`), polynomials, and division (`Measurable.div`, `Measurable.div_const`, `measurable_const`,
  `measurable_fst`, `measurable_snd`); `fun_prop` or `measurability` should close each goal after `unfold`.
  Division by a possibly vanishing measurable function is measurable (`Measurable.div` needs no nonvanishing).
* `yd_W_measurable'`: `unfold yeW`; `(ENNReal.measurable_ofReal.comp yd_yeWint_measurable).lintegral_prod_right'`.
* `yd_Wv_measurable`: `unfold ydWv`; `Measurable.lintegral_prod_right'` for the s-finite measure
  `volume.restrict (Ioi 0)` with the uncurried integrand
  `fun p : ℝ × ℝ => ofReal (ydF p.2) * ofReal (ydG (p.1 - p.2))` (`Measurable.mul`, `ENNReal.measurable_ofReal`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- The integrand of `W` is jointly measurable. -/
theorem yd_yeWint_measurable : Measurable (fun p : ℝ × ℝ => yeWint p.1 p.2) := by
  unfold yeWint
  fun_prop

/-- `W` is measurable. -/
theorem yd_W_measurable' : Measurable yeW := by
  unfold yeW
  exact (ENNReal.measurable_ofReal.comp yd_yeWint_measurable).lintegral_prod_right'

/-- The scale-free variable `yeS` is measurable. -/
theorem yd_yeS_measurable : Measurable yeS := by
  unfold yeS
  fun_prop

/-- The kernel `ydK4` is jointly measurable. -/
theorem yd_K4_measurable :
    Measurable (fun p : ℝ × ℝ × ℝ × ℝ => ydK4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold ydK4
  fun_prop

/-- `ydWv` is measurable. -/
theorem yd_Wv_measurable : Measurable ydWv := by
  unfold ydWv
  have hf : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (ydF p.2) * ENNReal.ofReal (ydG (p.1 - p.2))) := by
    unfold ydF ydG
    fun_prop
  exact hf.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))

end GwExponent.Algebra
