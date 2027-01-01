-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: Chernoff bound with exact moment generating functions (R8 Lemma S8)

Sub-part Tg (group Ct), package `TgChernoff`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S8: `P(sum_s L_s/Lv <= x) <= e^{theta x} prod_s E e^{-theta L_s/Lv}`.

## Statement
For independent bounded measurable `L_s` and `θ ≥ 0`: `P(Σ L_s ≤ x) ≤ e^{θx} Π_s E e^{-θ L_s}`.

## Proof plan
`ProbabilityTheory.measure_le_le_exp_mul_mgf` with `t = -θ ≤ 0` (integrability of `exp(t ΣL)`: bounded,
`Integrable.of_bound`-style), `ProbabilityTheory.iIndepFun.mgf_sum` (`Finset.univ`), `mgf` unfolds to the
integrals, `measureReal`/`toReal` bookkeeping (`ENNReal.toReal`, `measureReal_def`), `neg_mul`, `Real.exp_neg`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

open ProbabilityTheory


theorem tg_chernoff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ}
    (L : Fin M → Ω → ℝ) (hL : ∀ s, Measurable (L s)) (hind : iIndepFun L P)
    (hb : ∀ s, ∃ C, ∀ ω, |L s ω| ≤ C) (θ x : ℝ) (hθ : 0 ≤ θ) :
    (P {ω | ∑ s, L s ω ≤ x}).toReal ≤ Real.exp (θ * x) * ∏ s, ∫ ω, Real.exp (-θ * L s ω) ∂P := by
  classical
  choose C hC using hb
  set S : Ω → ℝ := fun ω => ∑ s, L s ω with hSdef
  have hSm : Measurable S := Finset.measurable_sum _ fun s _ => hL s
  have hSb : ∀ ω, |S ω| ≤ ∑ s, C s := fun ω =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => hC s ω)
  have hint : Integrable (fun ω => Real.exp (-θ * S ω)) P := by
    refine Integrable.of_bound (C := Real.exp (θ * ∑ s, C s)) ?_ ?_
    · exact (Real.measurable_exp.comp (measurable_const.mul hSm)).aestronglyMeasurable
    · refine ae_of_all _ fun ω => ?_
      have hB := abs_le.mp (hSb ω)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hθ (by linarith [hB.1] : (0:ℝ) ≤ ∑ s, C s + S ω)]
  have key := measure_le_le_exp_mul_mgf (μ := P) (X := S) (t := -θ) x (by linarith) hint
  have hS' : S = ∑ s ∈ Finset.univ, L s := by
    funext ω
    simp [hSdef, Finset.sum_apply]
  have hmgf : mgf S P (-θ) = ∏ s, mgf (L s) P (-θ) := by
    rw [hS']
    exact hind.mgf_sum (t := -θ) hL Finset.univ
  have e : (P {ω | ∑ s, L s ω ≤ x}).toReal = P.real {ω | S ω ≤ x} := rfl
  rw [e]
  calc P.real {ω | S ω ≤ x} ≤ Real.exp (-(-θ) * x) * mgf S P (-θ) := key
    _ = Real.exp (θ * x) * ∏ s, mgf (L s) P (-θ) := by rw [neg_neg, hmgf]
    _ = Real.exp (θ * x) * ∏ s, ∫ ω, Real.exp (-θ * L s ω) ∂P := by
      simp only [mgf]

end GwPaper.Ct
