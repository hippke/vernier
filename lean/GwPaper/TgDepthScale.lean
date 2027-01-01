-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: scaling all stage non-centralities scales the depth (depth-scaling bound)

Sub-part Tg (group Ct), package `TgDepthScale`. Shared definitions: `TgDefs.lean`.
Source: `frontier.jsonl` rows `recert.n3diag.method`: "bound: D_base sqrt(eta_min) (all stage lambdas scaled by eta_min <= their own factor)"; `am_capture.apply_to_model`.

## Statement
If every stage's non-centrality `s_k/D²` is multiplied by a factor `η_k ≥ η₀ > 0` and the stage misses `β_k` are
antitone in the non-centrality, the total miss at depth `D √η₀` with the factors is at most the total miss at depth `D`
without them. (So `D_base √η_min` is a certified depth when `D_base` is.)

## Proof plan
Termwise (`Finset.sum_le_sum`): `s_k/D² ≤ η_k s_k/(D√η₀)²` because `(D√η₀)² = D² η₀` (`mul_pow`, `Real.sq_sqrt`)
and `η_k/η₀ ≥ 1` (`div_le_div_iff₀`, `mul_le_mul_of_nonneg_left`); then `hβ k`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_depth_scale {K : ℕ} (β : Fin K → ℝ → ℝ) (hβ : ∀ k, Antitone (β k)) (s η : Fin K → ℝ) (η0 D : ℝ)
    (hs : ∀ k, 0 ≤ s k) (hη0 : 0 < η0) (hη : ∀ k, η0 ≤ η k) (hD : 0 < D) :
    ∑ k, β k (η k * s k / (D * Real.sqrt η0) ^ 2) ≤ ∑ k, β k (s k / D ^ 2) := by
  have hsq : (D * Real.sqrt η0) ^ 2 = D ^ 2 * η0 := by
    rw [mul_pow, Real.sq_sqrt hη0.le]
  have hD2 : 0 < D ^ 2 := by positivity
  refine Finset.sum_le_sum fun k _ => hβ k ?_
  rw [hsq, div_le_div_iff₀ hD2 (mul_pos hD2 hη0)]
  have h1 : D ^ 2 * η0 * s k ≤ D ^ 2 * η k * s k := by
    have h2 : η0 ≤ η k := hη k
    have h3 : 0 ≤ D ^ 2 * s k := mul_nonneg hD2.le (hs k)
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  nlinarith [h1]

end GwPaper.Ct
