-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShCostBound
import GwPaper.SfMain

/-!
# ShOps: Theorem S2 in RAM operations (assembly)



`ops_of_cert_gen`, `ops_whole_of_cert_gen`: the statements of `ShMain.ops_of_cert` /
`ops_whole_of_cert` with `opPopGW` and `UsesWholeInstants` unfolded (those two definitions live in
the frozen `ShMain.lean`, which imports this file).

Proof: the instant-lazy design `instDesign p hp` is a network design (`isNetDesign_inst`) with
stopping rule `ordStop p instOrd` (measurable, adapted, `≤ 4 nInst`) and decision
`ordDec p instOrd` (a statistical test, adapted, equal to the program's output on every data
vector, hence the same size and the same population power, `instMixPower`); its expected sample
count is `≤ (4/3) E₀[cost] ≤ Cmax` (`samples_inst_le`; whole instants: `≤ (1/3) E₀[cost]`).
Apply `GwPaper.Sg.s2_of_cert`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

/-- Common core: any bound `samplesGW ≤ Cmax` for the instant-lazy design gives the S2 conclusion. -/
theorem ops_core {D Cmax : ℝ} (hD : 0 < D) (hcert : S2CertAt D Cmax) (S : ℕ) (hS : 0 < S)
    (p : Prog Coord) (hp : MeasProg p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p x [] []))
    (hlevel : ∫ x, out p x [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hs : samplesGW (instDesign p hp) (ordStop p instOrd) ≤ Cmax)
    {D' : ℝ} (hDD : D ≤ D') :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (opPower p (wtBox S) uGW (priorGW D' c)) <
      ENNReal.ofReal (9 / 10) := by
  have hlev : sizeGW (instDesign p hp) (ordDec p instOrd) ≤ 1 / 100 := by
    unfold sizeGW
    simp only [instDec_tr]
    exact hlevel
  have h := s2_of_cert hD hcert S hS (instDesign p hp) (isNetDesign_inst p hp)
    (ordStop p instOrd) (measurable_ordStop hp instOrd) (ordStop_le p instOrd)
    (ordStop_adapted p instOrd (instPrefix p)) (isStatTest_ordDec hp instOrd hout)
    (ordDec_adapted p instOrd (instPrefix p)) hlev hs hDD
  unfold popPowerGW at h
  simpa only [instMixPower] using h

theorem ops_of_cert_gen {D Cmax : ℝ} (hD : 0 < D) (hcert : S2CertAt D Cmax) (S : ℕ) (hS : 0 < S)
    (p : Prog Coord) (hWF : WF 2 p) (hp : MeasProg p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p x [] []))
    (hlevel : ∫ x, out p x [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p x : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 3 / 4 * Cmax)
    {D' : ℝ} (hDD : D ≤ D') :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (opPower p (wtBox S) uGW (priorGW D' c)) <
      ENNReal.ofReal (9 / 10) := by
  refine ops_core hD hcert S hS p hp hout hlevel ?_ hDD
  have h1 := samples_inst_le p hp hWF hcostI
  linarith

theorem ops_whole_of_cert_gen {D Cmax : ℝ} (hD : 0 < D) (hcert : S2CertAt D Cmax) (S : ℕ)
    (hS : 0 < S) (p : Prog Coord) (hWF : WF 2 p) (hp : MeasProg p)
    (hw : ∀ x q, q ∈ used p x → ∀ a : Fin 4, (q.1, a) ∈ used p x)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p x [] []))
    (hlevel : ∫ x, out p x [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p x : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 3 * Cmax)
    {D' : ℝ} (hDD : D ≤ D') :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (opPower p (wtBox S) uGW (priorGW D' c)) <
      ENNReal.ofReal (9 / 10) := by
  refine ops_core hD hcert S hS p hp hout hlevel ?_ hDD
  have h1 := samples_inst_le_whole p hp hWF hw hcostI
  linarith

end GwPaper.Sg
