-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs
import GwPaper.SdMain
import GwPaper.SfTransfer
import GwPaper.SfSatisfiable
import GwPaper.SfEnergy

/-!
# Sf: Theorem S2 for the GW search — headline theorems (frozen)

Paper Sect. 4, Sect. 4.2.

`s2_of_cert`: a certificate `S2CertAt D Cmax` excludes, for every adaptive algorithm that reads whole
network samples (both detectors' complex samples at one instant), with null size `≤ 1 %` and
expected noise sample count `≤ Cmax`, a population power `≥ 90 %` at every depth `D' ≥ D`.
Proof: `GWCeiling.Q12.powerS2_lt_of_cert_region` with `T = Coord`, `wt = wtBox S`, `u = uGW`,
`ν_p = νGW`, `sched j = 4 · mb j`, `W j = Wck (mb j.succ)`, `A j = Ack (mb j.succ)`, `cF j = 3 / mb`;
model facts from Sa (`signal_ck`, `netDesign_frame`, `frame_box` + `lamBox_le_three`), `hact` from
`EdgeValid` (Sd via Sc) + `cap_exists` (Sb) + `priorGW_map_Ack`, `lmix_iso` (Sa, Sb), the bin range
from `lamGW_monotoneOn`.

Headlines (`D90` in the paper's sense: no algorithm detects 90 % of the population at any depth
`≥ D` with the given expected sample count): `9.9 / 29.4 / 86.7` at `1e8 / 1e9 / 1e10` samples and
`142.37` (ceiling) at `2.88e10` samples.

Sf design: the statements below
are proved here by short assembly: `s2_of_cert` from `SfTransfer.sf_s2_of_cert` (itself a complete
assembly over the packages `SfSched`, `SfModel`, `SfBin`, `SfCap`, `SfAct`), the four headlines from
`s2_of_cert` and Sd's `cert_*`, the vacuity guard from `SfSatisfiable`. Added (not frozen):
`s2_signal_energy`, `s2_full_data_lam_knee` (non-degeneracy of the alternative, `SfEnergy`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

/-- Generic transfer from a certificate to the GW search. -/
theorem s2_of_cert {D Cmax : ℝ} (hD : 0 < D) (hcert : S2CertAt D Cmax)
    (S : ℕ) (hS : 0 < S)
    (dd : GwQ7.Design Coord (4 * nInst)) (hnet : IsNetDesign dd)
    (τ : (Fin (4 * nInst) → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ 4 * nInst)
    (hτ : GWCeiling.Q11.StopAdapted τ)
    {φ : (Fin (4 * nInst) → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hφa : GWCeiling.Q11.DecAdapted τ φ)
    (hlevel : sizeGW dd φ ≤ 1 / 100) (hcost : samplesGW dd τ ≤ Cmax)
    {D' : ℝ} (hDD : D ≤ D') :
    popPowerGW S dd φ D' < ENNReal.ofReal (9 / 10) := by
  exact sf_s2_of_cert hD hcert S hS dd hnet τ hτm hτN hτ hφ hφa hlevel hcost hDD

/-- Paper: `D90 ≤ 9.9` at `1e8` expected sample reads. -/
theorem s2_gw_1e8 (S : ℕ) (hS : 0 < S)
    (dd : GwQ7.Design Coord (4 * nInst)) (hnet : IsNetDesign dd)
    (τ : (Fin (4 * nInst) → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ 4 * nInst)
    (hτ : GWCeiling.Q11.StopAdapted τ)
    {φ : (Fin (4 * nInst) → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hφa : GWCeiling.Q11.DecAdapted τ φ)
    (hlevel : sizeGW dd φ ≤ 1 / 100) (hcost : samplesGW dd τ ≤ 10 ^ 8)
    {D : ℝ} (hD : 99 / 10 ≤ D) :
    popPowerGW S dd φ D < ENNReal.ofReal (9 / 10) := by
  exact s2_of_cert (by norm_num) cert_1e8 S hS dd hnet τ hτm hτN hτ hφ hφa hlevel hcost hD

/-- Paper: `D90 ≤ 29.4` at `1e9` expected sample reads. -/
theorem s2_gw_1e9 (S : ℕ) (hS : 0 < S)
    (dd : GwQ7.Design Coord (4 * nInst)) (hnet : IsNetDesign dd)
    (τ : (Fin (4 * nInst) → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ 4 * nInst)
    (hτ : GWCeiling.Q11.StopAdapted τ)
    {φ : (Fin (4 * nInst) → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hφa : GWCeiling.Q11.DecAdapted τ φ)
    (hlevel : sizeGW dd φ ≤ 1 / 100) (hcost : samplesGW dd τ ≤ 10 ^ 9)
    {D : ℝ} (hD : 294 / 10 ≤ D) :
    popPowerGW S dd φ D < ENNReal.ofReal (9 / 10) := by
  exact s2_of_cert (by norm_num) cert_1e9 S hS dd hnet τ hτm hτN hτ hφ hφa hlevel hcost hD

/-- Paper: `D90 ≤ 86.7` at `1e10` expected sample reads. -/
theorem s2_gw_1e10 (S : ℕ) (hS : 0 < S)
    (dd : GwQ7.Design Coord (4 * nInst)) (hnet : IsNetDesign dd)
    (τ : (Fin (4 * nInst) → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ 4 * nInst)
    (hτ : GWCeiling.Q11.StopAdapted τ)
    {φ : (Fin (4 * nInst) → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hφa : GWCeiling.Q11.DecAdapted τ φ)
    (hlevel : sizeGW dd φ ≤ 1 / 100) (hcost : samplesGW dd τ ≤ 10 ^ 10)
    {D : ℝ} (hD : 867 / 10 ≤ D) :
    popPowerGW S dd φ D < ENNReal.ofReal (9 / 10) := by
  exact s2_of_cert (by norm_num) cert_1e10 S hS dd hnet τ hτm hτN hτ hφ hφa hlevel hcost hD

/-- Paper: the impossibility region reaches the ceiling `142.37` at `2.88e10` samples. -/
theorem s2_gw_knee (S : ℕ) (hS : 0 < S)
    (dd : GwQ7.Design Coord (4 * nInst)) (hnet : IsNetDesign dd)
    (τ : (Fin (4 * nInst) → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ 4 * nInst)
    (hτ : GWCeiling.Q11.StopAdapted τ)
    {φ : (Fin (4 * nInst) → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hφa : GWCeiling.Q11.DecAdapted τ φ)
    (hlevel : sizeGW dd φ ≤ 1 / 100) (hcost : samplesGW dd τ ≤ 288 * 10 ^ 8)
    {D : ℝ} (hD : 14237 / 100 ≤ D) :
    popPowerGW S dd φ D < ENNReal.ofReal (9 / 10) := by
  exact s2_of_cert (by norm_num) cert_knee S hS dd hnet τ hτm hτN hτ hφ hφa hlevel hcost hD

/-- Vacuity guard: the hypotheses are jointly satisfiable — the design reading instants in order,
`τ ≡ 0`, `φ ≡ 0` is a network design of size `0` and cost `0`. -/
theorem s2_hyps_satisfiable :
    ∃ (dd : GwQ7.Design Coord (4 * nInst)) (τ : (Fin (4 * nInst) → ℝ) → ℕ)
      (φ : (Fin (4 * nInst) → ℝ) → ℝ),
      IsNetDesign dd ∧ Measurable τ ∧ GWCeiling.Q11.StopAdapted τ ∧
      TauCeti.IsStatisticalTest φ ∧ GWCeiling.Q11.DecAdapted τ φ ∧
      sizeGW dd φ ≤ 1 / 100 ∧ samplesGW dd τ ≤ 10 ^ 8 := by
  exact sf_hyps_satisfiable

/-- Vacuity guard (added by Sf): the alternative is not degenerate — over the year the network
signal of every template has energy `εInst · nInst · |m|²` (`εInst · nInst = 7 568 640`). -/
theorem s2_signal_energy {S : ℕ} (θ : Tmpl S) (m : Fin 4 → ℝ) :
    ∑ p : Coord, GwQ7.signal (uGW θ) m p ^ 2 = epsInst * nInst * ∑ i, m i ^ 2 := by
  exact sf_signal_energy θ m

/-- Vacuity guard (added by Sf): at the ceiling depth `142.37` a single known template observed over
the whole year has noncentrality `≥ 116` for every inclination, so the knee bound at `2.88e10`
samples is a statement about the read count, not about an undetectable signal. -/
theorem s2_full_data_lam_knee {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (116 : ℝ) ≤ lamGW nInst (14237 / 100) c := by
  exact sf_full_lam_knee hc

end GwPaper.Sg
