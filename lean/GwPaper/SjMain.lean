-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SjOps
import GwPaper.SjVacuity
import GwPaper.SdMain

/-!
# Sj: Theorem S2 for the GW search in complex-word RAM operations (headline theorems)

Paper: Sect. 2.3 (lines 135-137: one unit per complex data sample), Sect. 4.2 (lines 291, 295:
"Charging 1.5 operations per read ... reaches the unlimited-cost ceiling near 4.3e10 model operations").

Model (`SjDefs`): a complex-word RAM program `p : GWCeiling.Q13.Prog CPos` reads one complex
detector sample per word (`cData x`), every read and every counted operation weight costs 1,
operations have at most 2 word operands per unit of weight (`WF 2`). Cost `cost p (cData x)`.
Statements (expected cost under noise, null size `≤ 1 %`, population power at the paper's prior):
* `cops_both_of_cert`: programs that use both detectors' samples of every instant they touch
  (`UsesBothDetectors`, e.g. every network-coherent statistic): `E₀[cost] ≤ 1.5 Cmax` is excluded
  wherever a Theorem S2 certificate at `Cmax` expected samples exists. Paper points:
  `1.5e8, 1.5e9, 1.5e10` operations at `D ≥ 9.9, 29.4, 86.7`, and `4.32e10` at the ceiling `142.37`.
* `cops_of_cert`: every complex-word program: `E₀[cost] ≤ 0.75 Cmax` is excluded; paper points
  `7.5e7, 7.5e8, 7.5e9`, `2.16e10`.
* Both constants are exact rates of the reduction (`cboth_example`, `csparse_example`).
All proofs are assemblies of the packages (lazy reduction `cLazy_reduction` in `SjDesign`) and of
`SfMain.s2_of_cert`, `SdMain.cert_*`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real GWCeiling.Q13 GWCeiling.Q13.Prog
open scoped BigOperators ENNReal

namespace GwPaper.Sg

/-- **Every complex-word program**: expected cost `≤ 0.75 Cmax` cannot reach 90 % population power
at any depth `≥ D` where a Theorem S2 certificate at `Cmax` expected samples exists. -/
theorem cops_of_cert {D Cmax : ℝ} (hD : 0 < D) (hcert : S2CertAt D Cmax) (S : ℕ) (hS : 0 < S)
    (p : Prog CPos) (hWF : WF 2 p) (hp : CMeasProg p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p (cData x) [] []))
    (hlevel : ∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 3 / 4 * Cmax)
    {D' : ℝ} (hDD : D ≤ D') :
    cOpPopGW S p D' < ENNReal.ofReal (9 / 10) :=
  cops_of_cert_gen hD hcert S hS p hWF hp hout hlevel hcostI hcost hDD

/-- **Complex-word programs using both detectors' samples of every instant they touch**:
expected cost `≤ 1.5 Cmax` is excluded (the paper's "1.5 operations per read"). -/
theorem cops_both_of_cert {D Cmax : ℝ} (hD : 0 < D) (hcert : S2CertAt D Cmax) (S : ℕ)
    (hS : 0 < S) (p : Prog CPos) (hWF : WF 2 p) (hp : CMeasProg p) (hb : UsesBothDetectors p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p (cData x) [] []))
    (hlevel : ∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 3 / 2 * Cmax)
    {D' : ℝ} (hDD : D ≤ D') :
    cOpPopGW S p D' < ENNReal.ofReal (9 / 10) :=
  cops_both_of_cert_gen hD hcert S hS p hWF hp hb hout hlevel hcostI hcost hDD

/-- Both detectors: `E₀[ops] ≤ 1.5e8` cannot reach 90 % power at any depth `≥ 9.9`. -/
theorem cops_both_1e8 (S : ℕ) (hS : 0 < S) (p : Prog CPos) (hWF : WF 2 p) (hp : CMeasProg p) (hb : UsesBothDetectors p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p (cData x) [] []))
    (hlevel : ∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 15 * 10 ^ 7)
    {D : ℝ} (hD : 99 / 10 ≤ D) :
    cOpPopGW S p D < ENNReal.ofReal (9 / 10) :=
  cops_both_of_cert (by norm_num) cert_1e8 S hS p hWF hp hb hout hlevel hcostI
    (le_trans hcost (by norm_num)) hD

/-- Every complex-word program: `E₀[ops] ≤ 7.5e7` cannot reach 90 % power at any depth `≥ 9.9`. -/
theorem cops_1e8 (S : ℕ) (hS : 0 < S) (p : Prog CPos) (hWF : WF 2 p) (hp : CMeasProg p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p (cData x) [] []))
    (hlevel : ∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 75 * 10 ^ 6)
    {D : ℝ} (hD : 99 / 10 ≤ D) :
    cOpPopGW S p D < ENNReal.ofReal (9 / 10) :=
  cops_of_cert (by norm_num) cert_1e8 S hS p hWF hp hout hlevel hcostI
    (le_trans hcost (by norm_num)) hD

/-- Both detectors: `E₀[ops] ≤ 1.5e9` cannot reach 90 % power at any depth `≥ 29.4`. -/
theorem cops_both_1e9 (S : ℕ) (hS : 0 < S) (p : Prog CPos) (hWF : WF 2 p) (hp : CMeasProg p) (hb : UsesBothDetectors p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p (cData x) [] []))
    (hlevel : ∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 15 * 10 ^ 8)
    {D : ℝ} (hD : 294 / 10 ≤ D) :
    cOpPopGW S p D < ENNReal.ofReal (9 / 10) :=
  cops_both_of_cert (by norm_num) cert_1e9 S hS p hWF hp hb hout hlevel hcostI
    (le_trans hcost (by norm_num)) hD

/-- Every complex-word program: `E₀[ops] ≤ 7.5e8` cannot reach 90 % power at any depth `≥ 29.4`. -/
theorem cops_1e9 (S : ℕ) (hS : 0 < S) (p : Prog CPos) (hWF : WF 2 p) (hp : CMeasProg p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p (cData x) [] []))
    (hlevel : ∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 75 * 10 ^ 7)
    {D : ℝ} (hD : 294 / 10 ≤ D) :
    cOpPopGW S p D < ENNReal.ofReal (9 / 10) :=
  cops_of_cert (by norm_num) cert_1e9 S hS p hWF hp hout hlevel hcostI
    (le_trans hcost (by norm_num)) hD

/-- Both detectors: `E₀[ops] ≤ 1.5e10` cannot reach 90 % power at any depth `≥ 86.7`. -/
theorem cops_both_1e10 (S : ℕ) (hS : 0 < S) (p : Prog CPos) (hWF : WF 2 p) (hp : CMeasProg p) (hb : UsesBothDetectors p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p (cData x) [] []))
    (hlevel : ∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 15 * 10 ^ 9)
    {D : ℝ} (hD : 867 / 10 ≤ D) :
    cOpPopGW S p D < ENNReal.ofReal (9 / 10) :=
  cops_both_of_cert (by norm_num) cert_1e10 S hS p hWF hp hb hout hlevel hcostI
    (le_trans hcost (by norm_num)) hD

/-- Every complex-word program: `E₀[ops] ≤ 7.5e9` cannot reach 90 % power at any depth `≥ 86.7`. -/
theorem cops_1e10 (S : ℕ) (hS : 0 < S) (p : Prog CPos) (hWF : WF 2 p) (hp : CMeasProg p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p (cData x) [] []))
    (hlevel : ∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 75 * 10 ^ 8)
    {D : ℝ} (hD : 867 / 10 ≤ D) :
    cOpPopGW S p D < ENNReal.ofReal (9 / 10) :=
  cops_of_cert (by norm_num) cert_1e10 S hS p hWF hp hout hlevel hcostI
    (le_trans hcost (by norm_num)) hD

/-- Both detectors: `E₀[ops] ≤ 4.32e10` cannot reach 90 % power at any depth `≥ 142.37` (the ceiling). -/
theorem cops_both_knee (S : ℕ) (hS : 0 < S) (p : Prog CPos) (hWF : WF 2 p) (hp : CMeasProg p) (hb : UsesBothDetectors p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p (cData x) [] []))
    (hlevel : ∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 432 * 10 ^ 8)
    {D : ℝ} (hD : 14237 / 100 ≤ D) :
    cOpPopGW S p D < ENNReal.ofReal (9 / 10) :=
  cops_both_of_cert (by norm_num) cert_knee S hS p hWF hp hb hout hlevel hcostI
    (le_trans hcost (by norm_num)) hD

/-- Every complex-word program: `E₀[ops] ≤ 2.16e10` cannot reach 90 % power at any depth `≥ 142.37`. -/
theorem cops_knee (S : ℕ) (hS : 0 < S) (p : Prog CPos) (hWF : WF 2 p) (hp : CMeasProg p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p (cData x) [] []))
    (hlevel : ∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 216 * 10 ^ 8)
    {D : ℝ} (hD : 14237 / 100 ≤ D) :
    cOpPopGW S p D < ENNReal.ofReal (9 / 10) :=
  cops_of_cert (by norm_num) cert_knee S hS p hWF hp hout hlevel hcostI
    (le_trans hcost (by norm_num)) hD

/-! ### Vacuity and tightness guards -/

/-- The program hypotheses of all headlines are jointly satisfiable (`halt 0`, cost 0). -/
theorem cops_hyps_satisfiable :
    ∃ p : Prog CPos, WF 2 p ∧ CMeasProg p ∧ UsesBothDetectors p ∧
      TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p (cData x) [] []) ∧
      ∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100 ∧
      Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)) ∧
      ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) = 0 :=
  ⟨_, cops_hyps_sat⟩

/-- A non-trivial both-detector program (thresholded network power of one instant) costs exactly
`3 = 1.5 × 2` operations for its 2 samples: the constant `3/2` of `cops_both_of_cert` is exact. -/
theorem cboth_example :
    WF 2 exBothC ∧ CMeasProg exBothC ∧ UsesBothDetectors exBothC ∧
      ∀ x : Coord → ℝ, cost exBothC (cData x) = 3 ∧ (used exBothC (cData x)).length = 2 :=
  ⟨exBothC_spec.1, exBothC_spec.2.1, exBothC_spec.2.2.1,
    fun x => ⟨(exBothC_spec.2.2.2 x).1, (exBothC_spec.2.2.2 x).2.1⟩⟩

/-- A program touching two instants with one sample each costs `3` while its instant-lazy design
reads `4` paper samples: the constant `3/4` of `cops_of_cert` is exact. -/
theorem csparse_example :
    WF 2 exSparseC ∧ CMeasProg exSparseC ∧
      ∀ x : Coord → ℝ, cost exSparseC (cData x) = 3 ∧
        (instsOf (used exSparseC (cData x))).length = 2 :=
  ⟨exSparseC_spec.1, exSparseC_spec.2.1,
    fun x => ⟨(exSparseC_spec.2.2 x).1, (exSparseC_spec.2.2 x).2.1⟩⟩

end GwPaper.Sg
