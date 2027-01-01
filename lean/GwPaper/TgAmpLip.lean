-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: Lipschitz bounds of the segment amplitude in the residuals x and y

Sub-part Tg (group Ct), package `TgAmpLip`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S4 (Lipschitz margins `(pi/2) h_x/2 + (pi/12) h_y/2`), the N2-family notes, Theorem SC-A item 3 and Lemma C2-SC/D4 item 3 (`L_x = pi/sqrt 3`, `L_y = pi/sqrt 180` for unit-norm windows).

## Statement
For every finite law `ν`, bounded measurable window `w` and constants `c, z`:
`‖ampW ν w c x y z - ampW ν w c x' y' z‖ ≤ 2π|x - x'| ∫‖w‖|u| dν + π|y - y'| ∫‖w‖|u² - c| dν`, and the same for the
difference of the norms.

## Proof plan
1. `segPhase c x y z u - segPhase c x' y' z u = 2π(x - x')u + π(y - y')(u² - c)` (`unfold segPhase; ring`).
2. Pointwise `‖e^{iα} - e^{iβ}‖ ≤ |α - β|`: factor `e^{iβ}` (`Complex.exp_add`, `norm_mul`,
   `Complex.norm_exp_ofReal_mul_I`) and `‖e^{it} - 1‖ ≤ |t|` (Mathlib `Complex.norm_exp_I_mul_ofReal_sub_one_le`).
3. `‖∫ f - ∫ g‖ ≤ ∫ ‖w u‖ |Δphase|` (`integral_sub`, `norm_integral_le_integral_norm`, `integral_mono`), then the
   triangle inequality `abs_add` and linearity (`integral_add`, `integral_mul_left`). Integrability: bounded
   measurable functions on a finite measure (`hwb`, `Integrable.mono'` with `integrable_const B`); the right-hand
   integrands are integrable by `hint1`, `hint2`.
4. `tg_amp_lip_norm`: `abs_norm_sub_norm_le` and the first theorem.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

private lemma tgal_exp_diff (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]
    push_cast
    congr 2
    · ring_nf
    · ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  simpa using this

private lemma tgal_phase_diff (c x y x' y' z u : ℝ) :
    |segPhase c x y z u - segPhase c x' y' z u| ≤
      2 * Real.pi * |x - x'| * |u| + Real.pi * |y - y'| * |u ^ 2 - c| := by
  have h : segPhase c x y z u - segPhase c x' y' z u =
      2 * Real.pi * (x - x') * u + Real.pi * (y - y') * (u ^ 2 - c) := by
    unfold segPhase; ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  have hp : |Real.pi| = Real.pi := abs_of_pos Real.pi_pos
  simp [hp]

private lemma tgal_meas (w : ℝ → ℂ) (hwm : Measurable w) (c x y z : ℝ) :
    Measurable (fun u => w u * Complex.exp (Complex.I * (segPhase c x y z u : ℂ))) := by
  have : Measurable (fun u : ℝ => segPhase c x y z u) := by
    unfold segPhase; fun_prop
  fun_prop

private lemma tgal_int (ν : Measure ℝ) [IsFiniteMeasure ν] (w : ℝ → ℂ) (hwm : Measurable w) (B : ℝ)
    (hwb : ∀ u, ‖w u‖ ≤ B) (c x y z : ℝ) :
    Integrable (fun u => w u * Complex.exp (Complex.I * (segPhase c x y z u : ℂ))) ν := by
  refine Integrable.mono' (integrable_const B) (tgal_meas w hwm c x y z).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul]
  have : ‖Complex.exp (Complex.I * (segPhase c x y z u : ℂ))‖ = 1 := by
    simp
  rw [this, mul_one]; exact hwb u


theorem tg_amp_lip (ν : Measure ℝ) [IsFiniteMeasure ν] (w : ℝ → ℂ) (hwm : Measurable w) (B : ℝ)
    (hwb : ∀ u, ‖w u‖ ≤ B) (c z : ℝ)
    (hint1 : Integrable (fun u => ‖w u‖ * |u|) ν) (hint2 : Integrable (fun u => ‖w u‖ * |u ^ 2 - c|) ν)
    (x y x' y' : ℝ) :
    ‖ampW ν w c x y z - ampW ν w c x' y' z‖ ≤
      2 * Real.pi * |x - x'| * (∫ u, ‖w u‖ * |u| ∂ν) + Real.pi * |y - y'| * ∫ u, ‖w u‖ * |u ^ 2 - c| ∂ν := by
  unfold ampW
  rw [← integral_sub (tgal_int ν w hwm B hwb c x y z) (tgal_int ν w hwm B hwb c x' y' z)]
  have hr : Integrable (fun u => 2 * Real.pi * |x - x'| * (‖w u‖ * |u|) +
      Real.pi * |y - y'| * (‖w u‖ * |u ^ 2 - c|)) ν :=
    (hint1.const_mul _).add (hint2.const_mul _)
  have hrw : (2 * Real.pi * |x - x'| * (∫ u, ‖w u‖ * |u| ∂ν) +
      Real.pi * |y - y'| * ∫ u, ‖w u‖ * |u ^ 2 - c| ∂ν) =
      ∫ u, (2 * Real.pi * |x - x'| * (‖w u‖ * |u|) +
        Real.pi * |y - y'| * (‖w u‖ * |u ^ 2 - c|)) ∂ν := by
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [hrw]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun u => norm_nonneg _) hr (Filter.Eventually.of_forall fun u => ?_))
  have h1 : w u * Complex.exp (Complex.I * (segPhase c x y z u : ℂ)) -
      w u * Complex.exp (Complex.I * (segPhase c x' y' z u : ℂ)) =
      w u * (Complex.exp (Complex.I * (segPhase c x y z u : ℂ)) -
        Complex.exp (Complex.I * (segPhase c x' y' z u : ℂ))) := by ring
  simp only []
  rw [h1, norm_mul]
  have h2 := tgal_exp_diff (segPhase c x y z u) (segPhase c x' y' z u)
  have h3 := tgal_phase_diff c x y x' y' z u
  calc ‖w u‖ * ‖Complex.exp (Complex.I * (segPhase c x y z u : ℂ)) -
        Complex.exp (Complex.I * (segPhase c x' y' z u : ℂ))‖
      ≤ ‖w u‖ * (2 * Real.pi * |x - x'| * |u| + Real.pi * |y - y'| * |u ^ 2 - c|) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg _)
    _ = _ := by ring

theorem tg_amp_lip_norm (ν : Measure ℝ) [IsFiniteMeasure ν] (w : ℝ → ℂ) (hwm : Measurable w) (B : ℝ)
    (hwb : ∀ u, ‖w u‖ ≤ B) (c z : ℝ)
    (hint1 : Integrable (fun u => ‖w u‖ * |u|) ν) (hint2 : Integrable (fun u => ‖w u‖ * |u ^ 2 - c|) ν)
    (x y x' y' : ℝ) :
    |‖ampW ν w c x y z‖ - ‖ampW ν w c x' y' z‖| ≤
      2 * Real.pi * |x - x'| * (∫ u, ‖w u‖ * |u| ∂ν) + Real.pi * |y - y'| * ∫ u, ‖w u‖ * |u ^ 2 - c| ∂ν := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  exact tg_amp_lip ν w hwm B hwb c z hint1 hint2 x y x' y'

end GwPaper.Ct
