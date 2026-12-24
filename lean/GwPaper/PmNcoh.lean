-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmBoxVol
import GwPaper.PmCohDet

/-!
# PmNcoh: number of unit-mismatch coherent cells of the box

Source: paper Sect. 2.2: "Across the full year, the parameter box contains N_coh = 4.12e22 unit-mismatch coherent cells."
`N_coh(T) = ∫_box √det G_coh(T) = π³T⁶/(360√105) · 5(1500³ - 20³)/(3τ³)`; it scales as `T⁶` (`64` per doubling).

Proof plan:
* `Ncoh_eq`: `unfold Ncoh; rw [MeasureTheory.setIntegral_const, sqrt_det_Gcoh_two T hT]`; the measure factor is
  `(volume (box τ)).toReal` (`Measure.real`, `smul_eq_mul`) `= 5(1500³ - 20³)/(3τ³)` (`PmBoxVol.volume_box_real`); `ring`.
* `Ncoh_scale`: from `Ncoh_eq` twice; `ring`.
* `Ncoh_double`: `Ncoh_scale` with `(2T)^6 = 64 T^6`.

Helper lemmas: `private` or prefix `pmNcoh_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

theorem Ncoh_eq (T τ : ℝ) (hT : 0 < T) (hτ : 0 < τ) :
    Ncoh T τ = π ^ 3 * T ^ 6 / (360 * √105) * (5 * (1500 ^ 3 - 20 ^ 3) / (3 * τ ^ 3)) := by
  unfold Ncoh
  rw [MeasureTheory.setIntegral_const, sqrt_det_Gcoh_two T hT, Measure.real, volume_box_real τ hτ, smul_eq_mul]
  ring

theorem Ncoh_scale (T τ : ℝ) (hT : 0 < T) (hτ : 0 < τ) : Ncoh T τ = T ^ 6 * Ncoh 1 τ := by
  rw [Ncoh_eq T τ hT hτ, Ncoh_eq 1 τ one_pos hτ]
  ring

theorem Ncoh_double (T τ : ℝ) (hT : 0 < T) (hτ : 0 < τ) : Ncoh (2 * T) τ = 64 * Ncoh T τ := by
  rw [Ncoh_scale (2 * T) τ (by linarith) hτ, Ncoh_scale T τ hT hτ]
  ring

end GwPaper.Pm
