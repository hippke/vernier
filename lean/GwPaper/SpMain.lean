-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpS2Main
import GwPaper.SpC1e8
import GwPaper.SpC1e9
import GwPaper.SpC1e10
import GwPaper.SpCKneeC

/-!
# Sp: Theorem S2 under the physical orientation prior (frozen interface)

Population: `cos ι` uniform on `[-1,1]`, polarisation angle `ψ` and initial phase `φ₀` uniform (`Op.physPrior`),
otherwise Sg's network-sample model. Each certificate `S2PhysCertAt D Cmax` (data files `SpC*`, `SpD*`, checked by
`decide +kernel` through `spCheck`/`spCheckEdge`) gives, with `Op.op_s2_phys_of_cert`, the statement: a test of size
`≤ 1 %` that reads at most `Cmax` expected samples has population power `< 90 %` at every depth `≥ D`.

Depths: the isotropic-prior depths 9.9 / 29.4 / 86.7 / knee (142.37, 2.88e10) are NOT certifiable with the product-cap
family of `Op.EdgePhysValid` (best certified budgets 8.61e7 / 8.81e8 / 8.72e9 / 2.48e10, i.e. 11.9-13.9 % below);
the frozen statements use the smallest depths on a 0.1 grid that certify. Knee: the statement keeps the depth 142.37 and certifies the budget 2.47e10 (`sp_phys_kneeC`); the variant with the
knee budget 2.88e10 would need depth 152.9, above the 2F-field ceiling, and was dropped.

All theorems below are PROVED by assembly (no sorry of their own).
-/

noncomputable section

namespace GwPaper.Sp

open GwPaper.Op

/-- Physical prior: `D90 ≤ 10.7` cannot be beaten with `1e8` expected samples (certified bound 1.0173e8). -/
theorem sp_phys_1e8 : S2PhysCertAt (107 / 10) (10 ^ 8) := by
  have h := sp_cert_1e8
  norm_num at h ⊢
  exact h

/-- Physical prior, `1e9` samples: depth `31.3` (certified bound 1.0064e9). -/
theorem sp_phys_1e9 : S2PhysCertAt (313 / 10) (10 ^ 9) := by
  have h := sp_cert_1e9
  norm_num at h ⊢
  exact h

/-- Physical prior, `1e10` samples: depth `92.6` (certified bound 1.0015e10). -/
theorem sp_phys_1e10 : S2PhysCertAt (926 / 10) (10 ^ 10) := by
  have h := sp_cert_1e10
  norm_num at h ⊢
  exact h

/-- Physical prior at the knee depth `142.37`: budget `2.47e10` samples (certified bound 2.4795e10). -/
theorem sp_phys_kneeC : S2PhysCertAt (14237 / 100) (247 * 10 ^ 8) := by
  have h := sp_cert_KneeC
  norm_num at h ⊢
  exact h

/-- **Theorem S2, physical prior, `1e8` samples.** -/
theorem sp_s2_phys_1e8 (S : ℕ) (hS : 0 < S)
    (dd : GwQ7.Design Sg.Coord (4 * Sg.nInst)) (hnet : Sg.IsNetDesign dd)
    (τ : (Fin (4 * Sg.nInst) → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ 4 * Sg.nInst)
    (hτ : GWCeiling.Q11.StopAdapted τ)
    {φ : (Fin (4 * Sg.nInst) → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hφa : GWCeiling.Q11.DecAdapted τ φ)
    (hlevel : Sg.sizeGW dd φ ≤ 1 / 100) (hcost : Sg.samplesGW dd τ ≤ 10 ^ 8)
    {D : ℝ} (hD : 107 / 10 ≤ D) :
    popPowerPhysGW S dd φ D < ENNReal.ofReal (9 / 10) :=
  op_s2_phys_of_cert (by norm_num) sp_phys_1e8 S hS dd hnet τ hτm hτN hτ hφ hφa hlevel hcost hD

/-- **Theorem S2, physical prior, `1e9` samples.** -/
theorem sp_s2_phys_1e9 (S : ℕ) (hS : 0 < S)
    (dd : GwQ7.Design Sg.Coord (4 * Sg.nInst)) (hnet : Sg.IsNetDesign dd)
    (τ : (Fin (4 * Sg.nInst) → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ 4 * Sg.nInst)
    (hτ : GWCeiling.Q11.StopAdapted τ)
    {φ : (Fin (4 * Sg.nInst) → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hφa : GWCeiling.Q11.DecAdapted τ φ)
    (hlevel : Sg.sizeGW dd φ ≤ 1 / 100) (hcost : Sg.samplesGW dd τ ≤ 10 ^ 9)
    {D : ℝ} (hD : 313 / 10 ≤ D) :
    popPowerPhysGW S dd φ D < ENNReal.ofReal (9 / 10) :=
  op_s2_phys_of_cert (by norm_num) sp_phys_1e9 S hS dd hnet τ hτm hτN hτ hφ hφa hlevel hcost hD

/-- **Theorem S2, physical prior, `1e10` samples.** -/
theorem sp_s2_phys_1e10 (S : ℕ) (hS : 0 < S)
    (dd : GwQ7.Design Sg.Coord (4 * Sg.nInst)) (hnet : Sg.IsNetDesign dd)
    (τ : (Fin (4 * Sg.nInst) → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ 4 * Sg.nInst)
    (hτ : GWCeiling.Q11.StopAdapted τ)
    {φ : (Fin (4 * Sg.nInst) → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hφa : GWCeiling.Q11.DecAdapted τ φ)
    (hlevel : Sg.sizeGW dd φ ≤ 1 / 100) (hcost : Sg.samplesGW dd τ ≤ 10 ^ 10)
    {D : ℝ} (hD : 926 / 10 ≤ D) :
    popPowerPhysGW S dd φ D < ENNReal.ofReal (9 / 10) :=
  op_s2_phys_of_cert (by norm_num) sp_phys_1e10 S hS dd hnet τ hτm hτN hτ hφ hφa hlevel hcost hD

/-- **Theorem S2, physical prior, at the knee depth `142.37`: budget `2.47e10` samples.** -/
theorem sp_s2_phys_kneeC (S : ℕ) (hS : 0 < S)
    (dd : GwQ7.Design Sg.Coord (4 * Sg.nInst)) (hnet : Sg.IsNetDesign dd)
    (τ : (Fin (4 * Sg.nInst) → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ 4 * Sg.nInst)
    (hτ : GWCeiling.Q11.StopAdapted τ)
    {φ : (Fin (4 * Sg.nInst) → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hφa : GWCeiling.Q11.DecAdapted τ φ)
    (hlevel : Sg.sizeGW dd φ ≤ 1 / 100) (hcost : Sg.samplesGW dd τ ≤ 247 * 10 ^ 8)
    {D : ℝ} (hD : 14237 / 100 ≤ D) :
    popPowerPhysGW S dd φ D < ENNReal.ofReal (9 / 10) :=
  op_s2_phys_of_cert (by norm_num) sp_phys_kneeC S hS dd hnet τ hτm hτN hτ hφ hφa hlevel hcost hD

end GwPaper.Sp
