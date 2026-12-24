-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SjDesign

/-!
# SjCostBound: expected paper samples of the complex instant-lazy design versus expected operations


Statements (`samplesGW dd τ = E₀[τ (dd.tr x)] / 2`, paper samples = complex samples):
* `samples_c_le` (every complex-word program with `WF 2`):
  `samplesGW (cDesign p hp) (cStop p) ≤ (4/3) · E₀[cost p (cData x)]`.
* `samples_c_le_both` (`UsesBothDetectors`): `≤ (2/3) · E₀[cost]`.

## Proof plan (pattern: `GwPaper.Sg.samples_inst_le` plan in `ShCostBound`, and `hcost'` in
`GWCeiling.Q13.ops_power_lt`)
`unfold samplesGW`. Pointwise: from `(cLazy_reduction p hWF hp).2.2.2.2.2 x` take
`3 * cStop p (tr x) ≤ 8 * cost p (cData x)`; cast (`exact_mod_cast`, `push_cast`) to
`(cStop p (tr x) : ℝ) ≤ 8/3 * cost p (cData x)`. Then
`integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (hcostI.const_mul (8/3)) (ae_of_all _ h)`,
`integral_const_mul`, and divide by 2 (`div_le_iff₀ two_pos`, `linarith`).
Both-detector case identical with `3 * cStop ≤ 4 * cost` and constant `4/3` (then `/2` gives `2/3`).
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

theorem samples_c_le (p : Prog CPos) (hp : CMeasProg p) (hWF : WF 2 p)
    (hcostI : Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ))) :
    samplesGW (cDesign p hp) (cStop p) ≤
      4 / 3 * ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) := by
  unfold samplesGW
  have hpt : ∀ x, ((cStop p ((cDesign p hp).tr x) : ℕ) : ℝ) ≤
      (8 / 3 : ℝ) * (cost p (cData x) : ℝ) := by
    intro x
    have h := ((cLazy_reduction p hWF hp).2.2.2.2.2 x).2.2.1
    have h' : (3 : ℝ) * (cStop p ((cDesign p hp).tr x) : ℝ) ≤
        8 * (cost p (cData x) : ℝ) := by
      exact_mod_cast h
    linarith
  have hint : ∫ x, ((cStop p ((cDesign p hp).tr x) : ℕ) : ℝ)
      ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤
      ∫ x, (8 / 3 : ℝ) * (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) :=
    integral_mono_of_nonneg (ae_of_all _ fun x => Nat.cast_nonneg _)
      (hcostI.const_mul (8 / 3)) (ae_of_all _ hpt)
  rw [integral_const_mul] at hint
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem samples_c_le_both (p : Prog CPos) (hp : CMeasProg p) (hWF : WF 2 p)
    (hb : UsesBothDetectors p)
    (hcostI : Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ))) :
    samplesGW (cDesign p hp) (cStop p) ≤
      2 / 3 * ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) := by
  unfold samplesGW
  have hpt : ∀ x, ((cStop p ((cDesign p hp).tr x) : ℕ) : ℝ) ≤
      (4 / 3 : ℝ) * (cost p (cData x) : ℝ) := by
    intro x
    have h := ((cLazy_reduction p hWF hp).2.2.2.2.2 x).2.2.2 hb
    have h' : (3 : ℝ) * (cStop p ((cDesign p hp).tr x) : ℝ) ≤
        4 * (cost p (cData x) : ℝ) := by
      exact_mod_cast h
    linarith
  have hint : ∫ x, ((cStop p ((cDesign p hp).tr x) : ℕ) : ℝ)
      ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤
      ∫ x, (4 / 3 : ℝ) * (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) :=
    integral_mono_of_nonneg (ae_of_all _ fun x => Nat.cast_nonneg _)
      (hcostI.const_mul (4 / 3)) (ae_of_all _ hpt)
  rw [integral_const_mul] at hint
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

end GwPaper.Sg
