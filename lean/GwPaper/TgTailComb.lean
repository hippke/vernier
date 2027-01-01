-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: detection from a lower tail of the retained power (law_tail_bound)

Sub-part Tg (group Ct), package `TgTailComb`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Theorem S; `twins.law_tail_bound` ("Per cell i and node c: P(detect | i, c) >= max_j [ p_{i,j} * Q_dof(x; lam(D, c) * r_{i,j}) ]"); `cert.PowerCertifier.stage_miss` (tail_bound mode).

## Statement
For a random retained power `R`, a monotone `Q` with values in `[0,1]` (the non-central chi-square survival
function in `λ`), `λ ≥ 0` and `P(R ≥ r) ≥ p`: `p · Q(λ r) ≤ E Q(λ R)`.

## Proof plan
`E Q(λR) ≥ E[1{R ≥ r} Q(λR)] ≥ E[1{R ≥ r}] Q(λr)` (`integral_mono` with `Set.indicator_le`, monotonicity
`hQ (mul_le_mul_of_nonneg_left _ hlam)`, `integral_indicator_const`, `measureReal`); if `p ≤ 0` trivial
(`integral_nonneg`); `ENNReal.ofReal_le_iff_le_toReal`. Measurability: `hQ.measurable.comp`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_tail_comb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω → ℝ)
    (hR : Measurable R) (Q : ℝ → ℝ) (hQ : Monotone Q) (hQ0 : ∀ t, 0 ≤ Q t) (hQ1 : ∀ t, Q t ≤ 1)
    (lam r p : ℝ) (hlam : 0 ≤ lam) (hp : ENNReal.ofReal p ≤ P {ω | r ≤ R ω}) :
    p * Q (lam * r) ≤ ∫ ω, Q (lam * R ω) ∂P := by
  have hQm : Measurable Q := hQ.measurable
  have hmeas : Measurable (fun ω => Q (lam * R ω)) := hQm.comp (measurable_const.mul hR)
  have hS : MeasurableSet {ω | r ≤ R ω} := measurableSet_le measurable_const hR
  have hpt : ∀ ω, indicator {ω | r ≤ R ω} (fun _ => Q (lam * r)) ω ≤ Q (lam * R ω) := by
    intro ω
    by_cases h : r ≤ R ω
    · rw [indicator_of_mem (show ω ∈ {ω | r ≤ R ω} from h)]
      exact hQ (mul_le_mul_of_nonneg_left h hlam)
    · rw [indicator_of_notMem (show ω ∉ {ω | r ≤ R ω} from h)]
      exact hQ0 _
  have hint : Integrable (fun ω => Q (lam * R ω)) P :=
    (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hQ0 _)]
        exact hQ1 _)
  have hpR : p ≤ (P {ω | r ≤ R ω}).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).1 hp
  calc p * Q (lam * r) ≤ (P {ω | r ≤ R ω}).toReal * Q (lam * r) :=
        mul_le_mul_of_nonneg_right hpR (hQ0 _)
    _ = ∫ ω, indicator {ω | r ≤ R ω} (fun _ => Q (lam * r)) ω ∂P := by
        rw [integral_indicator_const _ hS, smul_eq_mul, measureReal_def]
    _ ≤ ∫ ω, Q (lam * R ω) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => indicator_nonneg (fun _ _ => hQ0 _) ω)
          hint (ae_of_all _ hpt)

end GwPaper.Ct
