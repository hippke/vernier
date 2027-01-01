-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgExpBern

/-!
# Tg: the Bernstein moment generating function bound

Sub-part Tg (group Ct), package `TgBernMgf`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S6/S6'.

## Statement
A bounded measurable `Y ≤ b` with `E Y = 0`, `E Y² ≤ v`, and `0 ≤ θ`, `θ b < 3`, `b ≥ 0`:
`E e^{θY} ≤ exp(θ² v/(2(1 - θb/3)))`.

## Proof plan
Pointwise `tg_exp_bern (θ Y ω) (θ b)`; integrate (`integral_mono`, `integral_add`, `integral_const`,
`integral_mul_left`; `E Y = 0`), `1 + x ≤ e^x` (`Real.add_one_le_exp`) with `x = θ² v/(2(1-θb/3))`, monotonicity in
`E Y² ≤ v` (`div_le_div_of_nonneg_right`, `1 - θb/3 > 0`).
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_bern_mgf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hY : Measurable Y) (b v θ : ℝ) (hb : ∀ ω, Y ω ≤ b) (hYl : ∃ C, ∀ ω, |Y ω| ≤ C)
    (hmean : ∫ ω, Y ω ∂P = 0) (hvar : ∫ ω, Y ω ^ 2 ∂P ≤ v) (hθ : 0 ≤ θ) (hb0 : 0 ≤ b) (hθb : θ * b < 3) :
    ∫ ω, Real.exp (θ * Y ω) ∂P ≤ Real.exp (θ ^ 2 * v / (2 * (1 - θ * b / 3))) := by
  have hθY : ∀ ω, θ * Y ω ≤ θ * b := fun ω => mul_le_mul_of_nonneg_left (hb ω) hθ
  obtain ⟨C, hC⟩ := hYl
  have hsqC : ∀ ω, Y ω ^ 2 ≤ C ^ 2 := fun ω => by
    have h := abs_le.mp (hC ω)
    nlinarith [h.1, h.2]
  have hc : 0 ≤ θ ^ 2 / (2 * (1 - θ * b / 3)) := div_nonneg (sq_nonneg θ) (by linarith)
  have hexpbd : ∀ ω, ‖Real.exp (θ * Y ω)‖ ≤ Real.exp (θ * b) := fun ω => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (hθY ω)
  have hint_exp : Integrable (fun ω => Real.exp (θ * Y ω)) P :=
    Integrable.of_bound (by fun_prop : Measurable fun ω => Real.exp (θ * Y ω)).aestronglyMeasurable
      (Real.exp (θ * b)) (ae_of_all _ hexpbd)
  have hY_int : Integrable Y P :=
    Integrable.of_bound hY.aestronglyMeasurable C
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
  have hY2_int : Integrable (fun ω => Y ω ^ 2) P :=
    Integrable.of_bound (hY.pow_const 2).aestronglyMeasurable (C ^ 2)
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsqC ω)
  have hpt : ∀ ω, Real.exp (θ * Y ω)
      ≤ 1 + θ * Y ω + θ ^ 2 / (2 * (1 - θ * b / 3)) * Y ω ^ 2 := by
    intro ω
    have h := tg_exp_bern (θ * Y ω) (θ * b) (hθY ω) (mul_nonneg hθ hb0) hθb
    calc Real.exp (θ * Y ω) ≤ _ := h
      _ = _ := by ring
  have hmajor_int : Integrable
      (fun ω => 1 + θ * Y ω + θ ^ 2 / (2 * (1 - θ * b / 3)) * Y ω ^ 2) P :=
    ((integrable_const 1).add (hY_int.const_mul θ)).add (hY2_int.const_mul _)
  have hmaj : ∫ ω, (1 + θ * Y ω + θ ^ 2 / (2 * (1 - θ * b / 3)) * Y ω ^ 2) ∂P
      = 1 + θ ^ 2 / (2 * (1 - θ * b / 3)) * ∫ ω, Y ω ^ 2 ∂P := by
    have i1 : Integrable (fun ω => 1 + θ * Y ω) P := (integrable_const 1).add (hY_int.const_mul θ)
    have i2 : Integrable (fun ω => θ ^ 2 / (2 * (1 - θ * b / 3)) * Y ω ^ 2) P :=
      hY2_int.const_mul _
    rw [integral_add i1 i2, integral_add (integrable_const 1) (hY_int.const_mul θ),
      integral_const_mul θ Y, integral_const_mul _ (fun ω => Y ω ^ 2), hmean]
    simp
  have hbound := integral_mono (hint_exp) hmajor_int (fun ω => hpt ω)
  rw [hmaj] at hbound
  have hc_v : θ ^ 2 / (2 * (1 - θ * b / 3)) * ∫ ω, Y ω ^ 2 ∂P
      ≤ θ ^ 2 / (2 * (1 - θ * b / 3)) * v := mul_le_mul_of_nonneg_left hvar hc
  have hexp := Real.add_one_le_exp (θ ^ 2 * v / (2 * (1 - θ * b / 3)))
  have e : θ ^ 2 * v / (2 * (1 - θ * b / 3)) = θ ^ 2 / (2 * (1 - θ * b / 3)) * v := by ring
  rw [e] at hexp ⊢
  linarith

end GwPaper.Ct
