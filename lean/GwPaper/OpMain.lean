-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpRadial
import GwPaper.OpCellMain
import GwPaper.OpCrMain
import GwPaper.OpS2Main

/-!
# OpMain: headline theorems of part Op (the physical orientation prior)

* `op_transfer_radial`: any power function that depends on the amplitude only through `|A|²` has the same average
  under the physical and the isotropic prior (`op_radial_transfer`).
* `op_cells_phys`: independent cells, physical prior, tests of the cells' 2F values: `D90 ∈ [145.26, 145.8)`
  (`op_cell_reach`, `op_cell_upper`).
* `op_field_phys`: correlated 2F field (Cr's model), physical prior, tests of the 2F field: reach `140`, impossible `≥ 143`
  (`op_ceiling_reach_phys`, `op_ceiling_upper_phys`).
* `op_s2_phys`: Theorem S2 under the physical prior from a physical certificate (`op_s2_phys_of_cert`; certificates not
  designed).
All proofs are one-line assemblies.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_transfer_radial (f : V4 → ℝ) (hf : ∀ A B : V4, ∑ i, A i ^ 2 = ∑ i, B i ^ 2 → f A = f B)
    (c s : ℝ) :
    ∫ A, f A ∂((physPrior c).map (fun A => s • A)) =
      ∫ m, f m ∂((GwQ7.isoPrior 4 (GwQ1.gOrient c)).map (fun m => s • m)) := by
  exact op_radial_transfer f hf c s

theorem op_cells_phys :
    (∫ y, (GwQ1.maxTest GwQ2.nCells GwQ1.tThr).indicator (1 : (Fin GwQ2.nCells → ℝ) → ℝ)
        (twoFvec GwQ2.nCells y) ∂cellNull GwQ2.nCells ≤ 1 / 100 ∧
      9 / 10 ≤ ∫ y, (GwQ1.maxTest GwQ2.nCells GwQ1.tThr).indicator (1 : (Fin GwQ2.nCells → ℝ) → ℝ)
        (twoFvec GwQ2.nCells y) ∂cellAlt GwQ2.nCells (7263 / 50)) ∧
    (∀ D' : ℝ, 729 / 5 ≤ D' →
      ∀ ψ : (Fin GwQ2.nCells → ℝ) → ℝ, TauCeti.IsStatisticalTest ψ →
        ∫ y, ψ (twoFvec GwQ2.nCells y) ∂cellNull GwQ2.nCells ≤ 1 / 100 →
          ∫ y, ψ (twoFvec GwQ2.nCells y) ∂cellAlt GwQ2.nCells D' < 9 / 10) := by
  exact ⟨op_cell_reach, op_cell_upper⟩

theorem op_field_phys {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Cr.Θ → Ω → Cr.V4}
    (hX : Cr.IsMIQField P X) :
    (TauCeti.IsStatisticalTest (Cr.supTest Cr.xThr) ∧ Cr.size P X (Cr.supTest Cr.xThr) ≤ 1 / 100 ∧
      ∀ D, 0 < D → D ≤ 140 → 9 / 10 ≤ physPower P X D (Cr.supTest Cr.xThr)) ∧
    (∀ D, 143 ≤ D → ∀ ψ : Cr.Obs → ℝ, TauCeti.IsStatisticalTest ψ → Cr.size P X ψ ≤ 1 / 100 →
      physPower P X D ψ < 9 / 10) := by
  exact ⟨op_ceiling_reach_phys hX, fun D hD ψ hψ hs => op_ceiling_upper_phys hX hD hψ hs⟩

theorem op_s2_phys {D Cmax : ℝ} (hD : 0 < D) (hcert : S2PhysCertAt D Cmax)
    (S : ℕ) (hS : 0 < S)
    (dd : GwQ7.Design Sg.Coord (4 * Sg.nInst)) (hnet : Sg.IsNetDesign dd)
    (τ : (Fin (4 * Sg.nInst) → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ 4 * Sg.nInst)
    (hτ : GWCeiling.Q11.StopAdapted τ)
    {φ : (Fin (4 * Sg.nInst) → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hφa : GWCeiling.Q11.DecAdapted τ φ)
    (hlevel : Sg.sizeGW dd φ ≤ 1 / 100) (hcost : Sg.samplesGW dd τ ≤ Cmax)
    {D' : ℝ} (hDD : D ≤ D') :
    popPowerPhysGW S dd φ D' < ENNReal.ofReal (9 / 10) := by
  exact op_s2_phys_of_cert hD hcert S hS dd hnet τ hτm hτN hτ hφ hφa hlevel hcost hDD

end GwPaper.Op
