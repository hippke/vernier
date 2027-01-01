-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgBernstein

/-!
# Tg: the Bernstein form of Theorem S (lower tail of the captured power)

Sub-part Tg (group Ct), package `TgBernsteinW`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S6' and Theorem S (`(1 - exp(-delta^2/(2(V_cell + b_cell delta/3)))) Q_{4M}(t; lambda_h (mu_cell - delta))`).

## Statement
Independent bounded measurable captures `W_s` with range `E W_s - W_s ≤ b`, `μc ≤ Σ E W_s`, `Σ Var W_s ≤ V`
(`V > 0`), `δ ≥ 0`: `P(Σ W_s ≤ μc - δ) ≤ bernTail δ V b`; and `bernTail` is antitone in `δ ≥ 0`.

## Proof plan
* `tg_bernTail_anti`: `δ²/(V + bδ/3)` is monotone on `δ ≥ 0` (`div_le_div_iff₀`, `nlinarith`), `Real.exp_le_exp`.
* main: `Y_s = E W_s - W_s` (independent: `iIndepFun.comp` with `fun x => c - x`), `E Y_s = 0`,
  `E Y_s² = Var W_s = E W_s² - (E W_s)²` (`integral_sub`, `integral_mul_left`, `ring`), the event
  `{ΣW ≤ μc - δ} ⊆ {δ' ≤ ΣY}` with `δ' = δ + (ΣEW - μc) ≥ δ` (`measure_mono`, `ENNReal.toReal_mono`),
  `tg_bernstein` at `δ'` and `tg_bernTail_anti`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

open ProbabilityTheory


theorem tg_bernTail_anti (V b : ℝ) (hV : 0 < V) (hb : 0 ≤ b) : AntitoneOn (fun δ => bernTail δ V b) (Ici 0) := by
  intro δ1 h1 δ2 h2 h12
  simp only [Set.mem_Ici] at h1 h2
  unfold bernTail
  apply Real.exp_le_exp.mpr
  have hD1 : 0 < 2 * (V + b * δ1 / 3) := by have := mul_nonneg hb h1; positivity
  have hD2 : 0 < 2 * (V + b * δ2 / 3) := by have := mul_nonneg hb h2; positivity
  have key : δ1 ^ 2 / (2 * (V + b * δ1 / 3)) ≤ δ2 ^ 2 / (2 * (V + b * δ2 / 3)) := by
    rw [div_le_div_iff₀ hD1 hD2]
    nlinarith [mul_nonneg (mul_nonneg hV.le (sub_nonneg.2 h12)) (add_nonneg h1 h2),
      mul_nonneg (mul_nonneg (mul_nonneg hb h1) h2) (sub_nonneg.2 h12)]
  simp only [neg_div, neg_le_neg_iff]
  exact key

theorem tg_bernstein_W {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ}
    (W : Fin M → Ω → ℝ) (hW : ∀ s, Measurable (W s)) (hind : iIndepFun W P) (b V μc δ : ℝ)
    (hb0 : 0 ≤ b) (hWl : ∀ s, ∃ C, ∀ ω, |W s ω| ≤ C)
    (hrange : ∀ s ω, (∫ ω', W s ω' ∂P) - W s ω ≤ b) (hmu : μc ≤ ∑ s, ∫ ω, W s ω ∂P)
    (hV : ∑ s, (∫ ω, W s ω ^ 2 ∂P - (∫ ω, W s ω ∂P) ^ 2) ≤ V) (hV0 : 0 < V) (hδ : 0 ≤ δ) :
    (P {ω | ∑ s, W s ω ≤ μc - δ}).toReal ≤ bernTail δ V b := by
  -- centred captures Y s = E W_s - W_s
  obtain ⟨Y, hYdef⟩ : ∃ Y : Fin M → Ω → ℝ, ∀ s ω, Y s ω = (∫ ω', W s ω' ∂P) - W s ω :=
    ⟨fun s ω => (∫ ω', W s ω' ∂P) - W s ω, fun _ _ => rfl⟩
  have hWint : ∀ s, Integrable (W s) P := fun s => by
    obtain ⟨C, hC⟩ := hWl s
    exact Integrable.of_bound (hW s).aestronglyMeasurable C (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)
  have hW2int : ∀ s, Integrable (fun ω => W s ω ^ 2) P := fun s => by
    obtain ⟨C, hC⟩ := hWl s
    refine Integrable.of_bound ((hW s).pow_const 2).aestronglyMeasurable (C ^ 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    nlinarith [abs_nonneg (W s ω), hC ω]
  have hmean : ∀ s, ∫ ω, Y s ω ∂P = 0 := fun s => by
    have e : (fun ω => Y s ω) = fun ω => (∫ ω', W s ω' ∂P) - W s ω := funext fun ω => hYdef s ω
    rw [e, integral_sub (integrable_const _) (hWint s)]
    simp
  have hvar : ∀ s, ∫ ω, Y s ω ^ 2 ∂P = (∫ ω, W s ω ^ 2 ∂P) - (∫ ω, W s ω ∂P) ^ 2 := fun s => by
    have e : (fun ω => Y s ω ^ 2) = fun ω =>
        ((W s ω ^ 2 - (2 * ∫ ω', W s ω' ∂P) * W s ω) + (∫ ω', W s ω' ∂P) ^ 2) := by
      funext ω; rw [hYdef]; ring
    have hI1 : Integrable (fun ω => W s ω ^ 2 - (2 * ∫ ω', W s ω' ∂P) * W s ω) P :=
      (hW2int s).sub ((hWint s).const_mul _)
    rw [e, integral_add hI1 (integrable_const _),
      integral_sub (hW2int s) ((hWint s).const_mul _), integral_const_mul, integral_const]
    simp
    ring
  have hVY : ∑ s, ∫ ω, Y s ω ^ 2 ∂P ≤ V := by
    rw [Finset.sum_congr rfl (fun s _ => hvar s)]
    exact hV
  have hbY : ∀ s ω, Y s ω ≤ b := fun s ω => by rw [hYdef]; exact hrange s ω
  have hYl : ∀ s, ∃ C, ∀ ω, |Y s ω| ≤ C := fun s => by
    obtain ⟨C, hC⟩ := hWl s
    refine ⟨|∫ ω', W s ω' ∂P| + C, fun ω => ?_⟩
    rw [hYdef]
    have h2 := abs_le.mp (hC ω)
    have h3 := le_abs_self (∫ ω', W s ω' ∂P)
    have h4 := neg_abs_le (∫ ω', W s ω' ∂P)
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2]
  have hindY : iIndepFun Y P := by
    have e : Y = fun s => (fun x : ℝ => (∫ ω', W s ω' ∂P) - x) ∘ W s :=
      funext fun s => funext fun ω => hYdef s ω
    rw [e]
    exact hind.comp (fun s x => (∫ ω', W s ω' ∂P) - x) (fun s => measurable_const.sub measurable_id)
  have hY : ∀ s, Measurable (Y s) := fun s => by
    have e : Y s = fun ω => (∫ ω', W s ω' ∂P) - W s ω := funext fun ω => hYdef s ω
    rw [e]
    exact measurable_const.sub (hW s)
  -- the event {Σ W ≤ μc - δ} sits inside {δ' ≤ Σ Y} with δ' ≥ δ
  have hYsum : ∀ ω, ∑ s, Y s ω = (∑ s, ∫ ω', W s ω' ∂P) - ∑ s, W s ω := by
    intro ω
    simp only [hYdef, Finset.sum_sub_distrib]
  have hδ' : 0 ≤ δ + ((∑ s, ∫ ω', W s ω' ∂P) - μc) := by linarith
  have hle : δ ≤ δ + ((∑ s, ∫ ω', W s ω' ∂P) - μc) := by linarith
  have hsub : {ω | ∑ s, W s ω ≤ μc - δ} ⊆
      {ω | δ + ((∑ s, ∫ ω', W s ω' ∂P) - μc) ≤ ∑ s, Y s ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hYsum ω]
    linarith
  calc (P {ω | ∑ s, W s ω ≤ μc - δ}).toReal
      ≤ (P {ω | δ + ((∑ s, ∫ ω', W s ω' ∂P) - μc) ≤ ∑ s, Y s ω}).toReal :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
    _ ≤ bernTail (δ + ((∑ s, ∫ ω', W s ω' ∂P) - μc)) V b :=
        tg_bernstein P Y hY hindY b V _ hb0 hbY hYl hmean hVY hV0 hδ'
    _ ≤ bernTail δ V b :=
        tg_bernTail_anti V b hV0 hb0 (show δ ∈ Ici (0 : ℝ) from hδ)
          (show δ + ((∑ s, ∫ ω', W s ω' ∂P) - μc) ∈ Ici (0 : ℝ) from hδ') hle

end GwPaper.Ct
