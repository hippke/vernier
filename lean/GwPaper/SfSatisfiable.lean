-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SfNetDesign

/-!
# Sf package `SfSatisfiable`: the headline hypotheses are jointly satisfiable

Part Sf. Used by `SfMain`.

Witness: `sfDesign0` (in-order network design), `τ ≡ 0`, `φ ≡ 0`: size `0`, cost `0`, stopping
rule and decision trivially adapted, `φ` measurable with values in `[0,1]`. (Proved.)
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem sf_hyps_satisfiable :
    ∃ (dd : GwQ7.Design Coord (4 * nInst)) (τ : (Fin (4 * nInst) → ℝ) → ℕ)
      (φ : (Fin (4 * nInst) → ℝ) → ℝ),
      IsNetDesign dd ∧ Measurable τ ∧ GWCeiling.Q11.StopAdapted τ ∧
      TauCeti.IsStatisticalTest φ ∧ GWCeiling.Q11.DecAdapted τ φ ∧
      sizeGW dd φ ≤ 1 / 100 ∧ samplesGW dd τ ≤ 10 ^ 8 := by
  refine ⟨sfDesign0, fun _ => 0, fun _ => 0, sfDesign0_isNet, measurable_const,
    fun _ _ _ _ _ => Nat.zero_le _, ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩,
    fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · simp [sizeGW]
  · simp [samplesGW]

end GwPaper.Sg
