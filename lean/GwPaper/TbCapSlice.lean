-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbBall

/-!
# Tb package `TbCapSlice`: the cap volume as an integral of disc areas (Fubini / Tonelli)

Statement: `tb_cap_slice`: for `ρ, d ≥ 0`,
`volume {y | sqn y ≤ ρ² ∧ d ≤ y 0} = ∫⁻ z, (Icc d ρ).indicator (fun z => ofReal (π (ρ² - z²))) z`.

Proof plan.
1. `e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ)`,
   `e y = (y 0, fun j => y (Fin.succAbove 0 j)) = (y 0, ![y 1, y 2])` (`MeasurableEquiv.piFinSuccAbove_apply`,
   `Fin.insertNth`/`Fin.succAbove_zero`); `volume_preserving_piFinSuccAbove (fun _ => ℝ) 0` (a `MeasurePreserving` into
   `volume.prod (Measure.pi ...) = volume` on the product).
2. The set is `e ⁻¹' S'` with `S' := {p : ℝ × (Fin 2 → ℝ) | p.2 0 ^ 2 + p.2 1 ^ 2 ≤ ρ ^ 2 - p.1 ^ 2 ∧ d ≤ p.1}`
   (`tb_sqn_eq`, `Fin.succAbove_zero`, `Fin.succ_zero_eq_one`, `Fin.succ_one_eq_two`; `linarith` for the
   rearrangement). Measurability of `S'`: `measurableSet_le` of continuous maps (`fun_prop`).
   `MeasurePreserving.measure_preimage` reduces to `volume S'`.
3. `Measure.prod_apply hS' : (μ.prod ν) S' = ∫⁻ z, ν (Prod.mk z ⁻¹' S') ∂μ`. The slice at `z` is
   `{w | w 0² + w 1² ≤ ρ² - z²}` if `d ≤ z` and `∅` otherwise. Apply `lintegral_congr` pointwise:
   * `z ∈ Icc d ρ`: slice measure `ofReal (π (ρ² - z²))` by `tb_vol_disc`;
   * `z < d`: empty slice, measure `0` (`Set.indicator_of_notMem`);
   * `ρ < z` (and `d ≤ z`): `ρ² - z² < 0` because `0 ≤ ρ < z` (`nlinarith`), `tb_vol_disc` gives
     `ofReal (π (ρ² - z²)) = 0` (`ENNReal.ofReal_of_nonpos`, `mul_nonpos_of_nonneg_of_nonpos`), and the indicator
     is `0`.
   (`Measure.pi` on `Fin 2 → ℝ` is `volume`: `rfl`/`volume_pi`.)
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_cap_slice (ρ d : ℝ) (hρ : 0 ≤ ρ) (hd : 0 ≤ d) :
    volume {y : Fin 3 → ℝ | sqn y ≤ ρ ^ 2 ∧ d ≤ y 0} =
      ∫⁻ z, (Set.Icc d ρ).indicator (fun z => ENNReal.ofReal (π * (ρ ^ 2 - z ^ 2))) z := by
  classical
  set e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0 with he
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  set S' : Set (ℝ × (Fin 2 → ℝ)) :=
    {p | p.2 0 ^ 2 + p.2 1 ^ 2 ≤ ρ ^ 2 - p.1 ^ 2 ∧ d ≤ p.1} with hS'
  have hS'm : MeasurableSet S' := by
    refine MeasurableSet.inter (s₁ := {p : ℝ × (Fin 2 → ℝ) | p.2 0 ^ 2 + p.2 1 ^ 2 ≤ ρ ^ 2 - p.1 ^ 2}) (s₂ := {p | d ≤ p.1}) ?_ ?_
    · exact measurableSet_le (by fun_prop) (by fun_prop)
    · exact measurableSet_le (by fun_prop) (by fun_prop)
  have hpre : {y : Fin 3 → ℝ | sqn y ≤ ρ ^ 2 ∧ d ≤ y 0} = e ⁻¹' S' := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hS', tb_sqn_eq]
    have h1 : (e y).2 0 = y 1 := rfl
    have h2 : (e y).2 1 = y 2 := rfl
    have h0 : (e y).1 = y 0 := rfl
    rw [h0, h1, h2]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨by linarith, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨by linarith, h'⟩
  rw [hpre, hmp.measure_preimage hS'm.nullMeasurableSet, Measure.prod_apply hS'm]
  refine lintegral_congr fun z => ?_
  by_cases hdz : d ≤ z
  · have hsl : Prod.mk z ⁻¹' S' = {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 ≤ ρ ^ 2 - z ^ 2} := by
      ext w; simp [hS', hdz]
    rw [hsl, tb_vol_disc]
    by_cases hzr : z ≤ ρ
    · rw [Set.indicator_of_mem (show z ∈ Set.Icc d ρ from ⟨hdz, hzr⟩)]
    · have hlt : ρ < z := not_le.mp hzr
      rw [Set.indicator_of_notMem (fun h => hzr (Set.mem_Icc.mp h).2)]
      apply ENNReal.ofReal_of_nonpos
      apply mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
      nlinarith
  · have hsl : Prod.mk z ⁻¹' S' = ∅ := by
      ext w; simp [hS', hdz]
    rw [hsl, measure_empty, Set.indicator_of_notMem (fun h => hdz (Set.mem_Icc.mp h).1)]

end GwPaper.Ct
