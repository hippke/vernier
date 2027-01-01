-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgBernMgf

/-!
# Tg: one-sided Bernstein inequality for independent sums

Sub-part Tg (group Ct), package `TgBernstein`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S6/S6': `P(sum (E W_s - W_s) >= delta) <= exp(-delta^2/(2(V + b delta/3)))`.

## Statement
Independent bounded measurable `Y_s ≤ b` with `E Y_s = 0`, `Σ E Y_s² ≤ V`, `V > 0`, `b ≥ 0`, `δ ≥ 0`:
`P(Σ Y_s ≥ δ) ≤ bernTail δ V b`.

## Proof plan
`ProbabilityTheory.measure_ge_le_exp_mul_mgf` with `θ = δ/(V + bδ/3)` (`θ ≥ 0`, `θ b < 3` since
`θ b = bδ/(V + bδ/3) < 3` by `V > 0`), `iIndepFun.mgf_sum`, `tg_bern_mgf` per term with `v_s = E Y_s²`
(`Finset.prod_le_prod`, `Real.exp_sum`), monotone in `Σ v_s ≤ V`. Exponent algebra: `1 - θb/3 = V/(V + bδ/3)`,
`-θδ + θ²V/(2(1-θb/3)) = -δ²/(2(V + bδ/3))` (`field_simp`, `ring`). `bernTail` unfolds.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

open ProbabilityTheory


theorem tg_bernstein {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ}
    (Y : Fin M → Ω → ℝ) (hY : ∀ s, Measurable (Y s)) (hind : iIndepFun Y P) (b V δ : ℝ)
    (hb0 : 0 ≤ b) (hb : ∀ s ω, Y s ω ≤ b) (hYl : ∀ s, ∃ C, ∀ ω, |Y s ω| ≤ C)
    (hmean : ∀ s, ∫ ω, Y s ω ∂P = 0) (hV : ∑ s, ∫ ω, Y s ω ^ 2 ∂P ≤ V) (hV0 : 0 < V) (hδ : 0 ≤ δ) :
    (P {ω | δ ≤ ∑ s, Y s ω}).toReal ≤ bernTail δ V b := by
  classical
  set D : ℝ := V + b * δ / 3 with hD
  have hDpos : 0 < D := by have := mul_nonneg hb0 hδ; rw [hD]; positivity
  set θ : ℝ := δ / D with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hδ hDpos.le
  have hθbD : θ * b / 3 = (b * δ / 3) / D := by rw [hθ]; field_simp
  have h1 : 1 - θ * b / 3 = V / D := by
    rw [hθbD]; field_simp; rw [hD]; ring
  have hθb : θ * b < 3 := by
    have : 0 < 1 - θ * b / 3 := by rw [h1]; positivity
    linarith
  have hint : ∀ s, Integrable (fun ω => Real.exp (θ * Y s ω)) P := fun s =>
    Integrable.of_bound (by fun_prop : Measurable fun ω => Real.exp (θ * Y s ω)).aestronglyMeasurable
      (Real.exp (θ * b)) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb s ω) hθ0))
  have hsum_int : Integrable (fun ω => Real.exp (θ * ∑ s, Y s ω)) P := by
    have := hind.integrable_exp_mul_sum (t := θ) hY (s := Finset.univ) (fun i _ => hint i)
    simpa using this
  have hch := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω => ∑ s, Y s ω) δ hθ0 hsum_int
  have hmgf : mgf (fun ω => ∑ s, Y s ω) P θ = ∏ s, mgf (Y s) P θ := by
    have := hind.mgf_sum (t := θ) hY Finset.univ
    have e : (∑ i ∈ Finset.univ, Y i) = fun ω => ∑ s, Y s ω := by
      ext ω; simp [Finset.sum_apply]
    rw [e] at this; exact this
  have hprod : ∏ s, mgf (Y s) P θ ≤ ∏ s, Real.exp (θ ^ 2 * (∫ ω, Y s ω ^ 2 ∂P) / (2 * (1 - θ * b / 3))) := by
    exact Finset.prod_le_prod₀ (fun s _ => mgf_nonneg) (fun s _ =>
      tg_bern_mgf P (Y s) (hY s) b _ θ (hb s) (hYl s) (hmean s) le_rfl hθ0 hb0 hθb)
  have hden : 0 < 2 * (1 - θ * b / 3) := by
    have : 0 < 1 - θ * b / 3 := by rw [h1]; positivity
    linarith
  have hexp : ∏ s, Real.exp (θ ^ 2 * (∫ ω, Y s ω ^ 2 ∂P) / (2 * (1 - θ * b / 3)))
      ≤ Real.exp (θ ^ 2 * V / (2 * (1 - θ * b / 3))) := by
    rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.sum_div, ← Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ hden.le
    exact mul_le_mul_of_nonneg_left hV (sq_nonneg θ)
  have hfin : Real.exp (-θ * δ) * Real.exp (θ ^ 2 * V / (2 * (1 - θ * b / 3))) = bernTail δ V b := by
    rw [← Real.exp_add, bernTail]
    congr 1
    rw [h1, hθ]
    have hV' : V ≠ 0 := hV0.ne'
    have hD' : D ≠ 0 := hDpos.ne'
    rw [← hD]
    field_simp
    ring
  have hreal : P.real {ω | δ ≤ ∑ s, Y s ω} ≤ bernTail δ V b := by
    refine hch.trans ?_
    rw [← hfin, hmgf]
    exact mul_le_mul_of_nonneg_left (hprod.trans hexp) (Real.exp_pos _).le
  exact hreal

end GwPaper.Ct
