-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkPopFubini
import GwPaper.CkPopSum
import GwPaper.CiMain

/-!
# Ck: the local-maximisation gain of the supremum test; headline `ck_reach_141` (frozen)

Paper: Sect. 4.1 (achievable correlated depth), Table 1 row "Correlated, supremum 141.71".
Lean number of this part: the continuum-supremum test at `x = 130.73` (size `≤ 0.01`, `ceiling_size`) has population
power `≥ 0.9` at every depth `0 < D ≤ 141` (float preview of this certificate: 0.90159 at `D = 141`, i.e. D90 of the
certificate ≈ 141.2; the notes' cert-float value is 141.71, the audited U6/U7 values 141.425/141.67).

## Proof plans (assembly)
* `ck_power_gain`: `le_trans (ck_pop_final hD0 hD) (ck_pop_lower hX D)`.
  (Same statement as the stretch `ci_power_gain` in `CiMain`; `CiMain`'s sorry can be closed by `exact ck_power_gain hX hD0 hD`
  once this file is proved — that is a change to `CiMain`'s proof, not its statement.)
* `ck_reach_141 := ⟨ci_supTest_isTest xThr, ceiling_size hX, fun D h0 h => ck_power_gain hX h0 h⟩`.

-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ck_power_gain (hX : IsMIQField P X) {D : ℝ} (hD0 : 0 < D) (hD : D ≤ 141) :
    9 / 10 ≤ power P X D (supTest xThr) := by
  exact le_trans (ck_pop_final hD0 hD) (ck_pop_lower hX D)

/-- HEADLINE (achievable, with the local gain): thresholding the continuum supremum of 2F at 130.73 is a test of size
`≤ 0.01` with population power `≥ 0.9` at every depth `D ≤ 141`. -/
theorem ck_reach_141 (hX : IsMIQField P X) :
    TauCeti.IsStatisticalTest (supTest xThr) ∧ size P X (supTest xThr) ≤ 1 / 100 ∧
      ∀ D, 0 < D → D ≤ 141 → 9 / 10 ≤ power P X D (supTest xThr) := by
  exact ⟨ci_supTest_isTest xThr, ceiling_size hX, fun D h0 h => ck_power_gain hX h0 h⟩

end GwPaper.Cr
