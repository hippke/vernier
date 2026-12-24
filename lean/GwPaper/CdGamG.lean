-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdDefs

/-!
# CdGamG: `gam Δ = cdG (cdScale Δ)` (package)

Mathematics: substitute `t = (T/2) s` in `gam Δ = T⁻¹ ∫_{-T/2}^{T/2} e^{i phase Δ t} dt`:
`dt = (T/2) ds`, so `gam Δ = T⁻¹ (T/2) ∫_{-1}^{1} e^{i phase Δ (T s/2)} ds = ½ ∫ …` and
`phase Δ (T s / 2) = 2π (Δ₀ T s/2 + Δ₁ T² s²/8 + Δ₂ T³ s³/48) = cdPhi (cdScale Δ) s`.

Plan.
1. `intervalIntegral.integral_comp_mul_left` (`∫ x in a..b, f (c * x) = c⁻¹ • ∫ x in c*a..c*b, f x`) with
   `c = Tspan / 2` (`Tspan > 0` by `norm_num [Tspan]`), applied to `f t = exp(I * phase Δ t)`; the bounds
   `c * (-1) = -(T/2)`, `c * 1 = T/2` by `ring`.
2. Pointwise: `phase Δ (Tspan / 2 * s) = cdPhi (cdScale Δ) s` by `simp [phase, cdPhi, cdScale]; ring`
   (`Matrix.cons_val_zero`, `Matrix.cons_val_one`, `Matrix.head_cons` for the `![…]` entries).
3. Constants: `(Tspan : ℂ)⁻¹ * ((Tspan/2)⁻¹)⁻¹ = 1/2` by `field_simp` (cast `Tspan ≠ 0`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cd_gam_eq (Δ : Θ) : gam Δ = cdG (cdScale Δ) := by
  have hT : (Tspan / 2 : ℝ) ≠ 0 := by norm_num [Tspan]
  have hp : ∀ s : ℝ, phase Δ (Tspan / 2 * s) = cdPhi (cdScale Δ) s := by
    intro s
    simp only [phase, cdPhi, cdScale, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    ring
  have hcomp := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1) (c := Tspan / 2)
    (fun t : ℝ => Complex.exp (Complex.I * (phase Δ t : ℂ))) hT
  have hb1 : Tspan / 2 * (-1) = -(Tspan / 2) := by ring
  have hb2 : Tspan / 2 * 1 = Tspan / 2 := by ring
  rw [hb1, hb2] at hcomp
  have hint : (∫ s in (-1 : ℝ)..1, Complex.exp (Complex.I * (cdPhi (cdScale Δ) s : ℂ))) =
      ∫ s in (-1 : ℝ)..1, Complex.exp (Complex.I * (phase Δ (Tspan / 2 * s) : ℂ)) := by
    congr 1
    ext s
    rw [hp s]
  unfold gam cdG
  rw [hint, hcomp, Complex.real_smul]
  push_cast
  ring

end GwPaper.Cr
