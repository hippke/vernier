-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs
import GwPaper.ShOps
import GwPaper.ShVacuity

/-!
# Sh: Theorem S2 for the GW search in elementary RAM operations (frozen interface)

Paper Sect. 2, Sect. 4.2
(lines 291, 296: "charging 1.5 operations per read", ceiling "near 4.3e10 model operations").
Source: `GWCeiling.Q13` (`lazy_reduction`, `cost_ge`, `opsS2_power_lt`).

Q13 programs read single real words; Theorem S2's frame condition holds only for designs that read
whole network samples. Bridge (new, this sub-part): the *instant-lazy design* of a program reads all
four coordinates of an instant the first time the program uses any of them; then
`#instants read ≤ #used words`, and `cost ≥ 1.5 · #used words` (`Q13.cost_ge`, arity 2).
* `ops_of_cert` (every program): `E₀[cost] ≤ 0.75 Cmax` is excluded (Cmax in paper samples,
  `= 2 × instants`).
* `ops_whole_of_cert` (programs whose used words are whole instants, e.g. every program that uses
  both complex samples it touches): `E₀[cost] ≤ 3 Cmax` is excluded (`6` words-ops per instant).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real GWCeiling.Q13 GWCeiling.Q13.Prog
open scoped BigOperators ENNReal

namespace GwPaper.Sg

/-- The program uses whole instants: whenever it uses one coordinate of an instant it uses all four. -/
def UsesWholeInstants (p : Prog Coord) : Prop :=
  ∀ x q, q ∈ used p x → ∀ a : Fin 4, (q.1, a) ∈ used p x

/-- Population power of a program at depth `D`. -/
def opPopGW (S : ℕ) (p : Prog Coord) (D : ℝ) : ℝ≥0∞ :=
  ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (opPower p (wtBox S) uGW (priorGW D c))

theorem ops_of_cert {D Cmax : ℝ} (hD : 0 < D) (hcert : S2CertAt D Cmax) (S : ℕ) (hS : 0 < S)
    (p : Prog Coord) (hWF : WF 2 p) (hp : MeasProg p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p x [] []))
    (hlevel : ∫ x, out p x [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p x : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 3 / 4 * Cmax)
    {D' : ℝ} (hDD : D ≤ D') :
    opPopGW S p D' < ENNReal.ofReal (9 / 10) :=
  ops_of_cert_gen hD hcert S hS p hWF hp hout hlevel hcostI hcost hDD

theorem ops_whole_of_cert {D Cmax : ℝ} (hD : 0 < D) (hcert : S2CertAt D Cmax) (S : ℕ) (hS : 0 < S)
    (p : Prog Coord) (hWF : WF 2 p) (hp : MeasProg p) (hwhole : UsesWholeInstants p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p x [] []))
    (hlevel : ∫ x, out p x [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p x : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 3 * Cmax)
    {D' : ℝ} (hDD : D ≤ D') :
    opPopGW S p D' < ENNReal.ofReal (9 / 10) :=
  ops_whole_of_cert_gen hD hcert S hS p hWF hp hwhole hout hlevel hcostI hcost hDD

/-! ### Added after the statements were frozen: vacuity and tightness guards -/

/-- The program hypotheses of both headlines are jointly satisfiable (`halt 0`). -/
theorem ops_hyps_satisfiable :
    ∃ p : Prog Coord, WF 2 p ∧ MeasProg p ∧ UsesWholeInstants p ∧
      TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p x [] []) ∧
      ∫ x, out p x [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100 ∧
      Integrable (fun x => (cost p x : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)) ∧
      ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) = 0 :=
  ⟨_, ops_hyps_sat⟩

/-- `UsesWholeInstants` is met by a non-trivial program (thresholded sum of one instant) whose
cost is exactly `6` operations for its `4` used words: the constant `3` (per paper sample) of
`ops_whole_of_cert` is the exact rate of the reduction. -/
theorem usesWhole_example :
    UsesWholeInstants exWholeProg ∧ WF 2 exWholeProg ∧ MeasProg exWholeProg ∧
      ∀ x, cost exWholeProg x = 6 ∧ (used exWholeProg x).length = 4 :=
  ⟨exWhole.2.2.1, exWhole.1, exWhole.2.1, exWhole.2.2.2⟩

/-- The counting step of `ops_of_cert` is tight: a program touching two instants with one word
each costs `3` and its instant-lazy design reads `8` real coordinates (= 4 paper samples). -/
theorem sparse_example :
    WF 2 exSparseProg ∧ MeasProg exSparseProg ∧
      ∀ x, cost exSparseProg x = 3 ∧ (instsOf (used exSparseProg x)).length = 2 :=
  ⟨exSparse.1, exSparse.2.1, fun x => ⟨(exSparse.2.2 x).1, (exSparse.2.2 x).2.1⟩⟩

end GwPaper.Sg
