-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SjCostBound
import GwPaper.SfMain

/-!
# SjOps: Theorem S2 in complex-word RAM operations (assembly)

Level: none (the proofs below are complete; they depend only on the `sorry`s of the imported
packages and of `SfMain.s2_of_cert`).

* `cops_core`: any bound `samplesGW (cDesign p hp) (cStop p) ≤ Cmax` gives the S2 conclusion for
  the complex-word program (through `GwPaper.Sg.s2_of_cert` applied to the network design
  `cDesign p hp`, exactly as `ShOps.ops_core`).
* `cops_of_cert_gen`: every complex-word program with `E₀[cost] ≤ (3/4) Cmax`.
* `cops_both_of_cert_gen`: programs using both detectors' samples of every instant they touch with
  `E₀[cost] ≤ (3/2) Cmax` (the paper's "1.5 operations per read").
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

theorem cops_core {D Cmax : ℝ} (hD : 0 < D) (hcert : S2CertAt D Cmax) (S : ℕ) (hS : 0 < S)
    (p : Prog CPos) (hp : CMeasProg p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p (cData x) [] []))
    (hlevel : ∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hs : samplesGW (cDesign p hp) (cStop p) ≤ Cmax)
    {D' : ℝ} (hDD : D ≤ D') :
    cOpPopGW S p D' < ENNReal.ofReal (9 / 10) := by
  have hφ : TauCeti.IsStatisticalTest (cDec p) :=
    isStatTest_ordDec (measProg_toReal hp) instOrd (by simpa only [out_toReal] using hout)
  have hlev : sizeGW (cDesign p hp) (cDec p) ≤ 1 / 100 := by
    unfold sizeGW
    simp only [cDec_tr]
    exact hlevel
  have h := s2_of_cert hD hcert S hS (cDesign p hp) (isNetDesign_c p hp)
    (cStop p) (measurable_ordStop (measProg_toReal hp) instOrd) (ordStop_le _ instOrd)
    (ordStop_adapted _ instOrd (instPrefix _)) hφ
    (ordDec_adapted _ instOrd (instPrefix _)) hlev hs hDD
  unfold popPowerGW at h
  unfold cOpPopGW
  simpa only [cMixPower] using h

theorem cops_of_cert_gen {D Cmax : ℝ} (hD : 0 < D) (hcert : S2CertAt D Cmax) (S : ℕ)
    (hS : 0 < S) (p : Prog CPos) (hWF : WF 2 p) (hp : CMeasProg p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p (cData x) [] []))
    (hlevel : ∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 3 / 4 * Cmax)
    {D' : ℝ} (hDD : D ≤ D') :
    cOpPopGW S p D' < ENNReal.ofReal (9 / 10) := by
  refine cops_core hD hcert S hS p hp hout hlevel ?_ hDD
  have h1 := samples_c_le p hp hWF hcostI
  linarith

theorem cops_both_of_cert_gen {D Cmax : ℝ} (hD : 0 < D) (hcert : S2CertAt D Cmax) (S : ℕ)
    (hS : 0 < S) (p : Prog CPos) (hWF : WF 2 p) (hp : CMeasProg p) (hb : UsesBothDetectors p)
    (hout : TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out p (cData x) [] []))
    (hlevel : ∫ x, out p (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100)
    (hcostI : Integrable (fun x => (cost p (cData x) : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)))
    (hcost : ∫ x, (cost p (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 3 / 2 * Cmax)
    {D' : ℝ} (hDD : D ≤ D') :
    cOpPopGW S p D' < ENNReal.ofReal (9 / 10) := by
  refine cops_core hD hcert S hS p hp hout hlevel ?_ hDD
  have h1 := samples_c_le_both p hp hWF hb hcostI
  linarith

end GwPaper.Sg
