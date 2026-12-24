-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnDefs

/-!
# PnShift1: one-dimensional Gaussian shift density; shifted product Gaussian

Statements.
* `pn_gaussianReal_shift_density`: `N(c, 1) = N(0, 1).withDensity (y ↦ e^{c y - c²/2})`.
* `pn_gaussPi_map_add`: `(gaussPi k).map (· + c) = Measure.pi (fun j => N(c_j, 1))`.

Proof plan.
* `pn_gaussianReal_shift_density`: `rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero]`
  (`gaussianReal μ v = volume.withDensity (gaussianPDF μ v)`), then `← withDensity_mul` (`MeasureTheory.withDensity_mul μ hf hg :
  μ.withDensity (f * g) = (μ.withDensity f).withDensity g`; measurability by `measurable_gaussianPDF` / `fun_prop` and
  `ENNReal.measurable_ofReal.comp (by fun_prop)`); `congr 1; funext y`; `gaussianPDF`, `gaussianPDFReal_def`, `← ENNReal.ofReal_mul`
  (nonneg of the pdf: `gaussianPDFReal_nonneg`); `congr 1`; `← Real.exp_add`; the exponents agree:
  `-(y - c)²/(2·1) = -(y - 0)²/(2·1) + (c y - c²/2)` (`push_cast; ring`).
* `pn_gaussPi_map_add`: `unfold gaussPi`; the map is `fun x i => (· + c i) (x i)` (`funext; rfl` / `Pi.add_apply`);
  `Measure.pi_map_pi (fun i => (measurable_add_const (c i)).aemeasurable)` (SigmaFinite of `N(0,1).map (· + c i)` holds: it is a
  probability measure; or rewrite first); then `gaussianReal_map_add_const` and `zero_add`.

Helper lemmas: `private` or prefix `pnShift1_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

private lemma pnShift1_pdf_mul (c y : ℝ) :
    gaussianPDF c 1 y = gaussianPDF 0 1 y * ENNReal.ofReal (Real.exp (c * y - c ^ 2 / 2)) := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y)]
  congr 1
  unfold gaussianPDFReal
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem pn_gaussianReal_shift_density (c : ℝ) :
    gaussianReal c 1 =
      (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (Real.exp (c * y - c ^ 2 / 2))) := by
  have hg : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (c * y - c ^ 2 / 2))) := by
    fun_prop
  rw [gaussianReal_of_var_ne_zero c one_ne_zero, gaussianReal_of_var_ne_zero (0 : ℝ) one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) hg]
  congr 1
  funext y
  exact pnShift1_pdf_mul c y

theorem pn_gaussPi_map_add {k : ℕ} (c : Fin k → ℝ) :
    (gaussPi k).map (fun x => x + c) = Measure.pi (fun j => gaussianReal (c j) 1) := by
  unfold gaussPi
  have hfun : (fun x : Fin k → ℝ => x + c) = fun x i => (fun t : ℝ => t + c i) (x i) := by
    funext x i
    rfl
  rw [hfun, Measure.pi_map_pi (fun i => (measurable_add_const (c i)).aemeasurable)]
  congr 1
  funext j
  rw [gaussianReal_map_add_const, zero_add]

end GwPaper.Pm
