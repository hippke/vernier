-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SfModel
import GwPaper.SfAct

/-!
# Sf package `SfTransfer`: certificate ⇒ power bound for the GW search (assembly, proved)

Part Sf. Used by `SfMain`.

`sf_s2_of_cert` is `s2_of_cert` of `SfMain` (same statement). Proof (complete, no sorry in this
file; it relies on the sorry-free-to-be packages `SfSched`, `SfModel`, `SfAct` and through them on
the frozen interfaces of Sa and Sb): unpack `S2CertAt`, then apply
`GWCeiling.Q12.powerS2_lt_of_cert_region` with `Θ = Tmpl S`, `T = Coord`, `wt = wtBox S`,
`u_wf = uGW`, `ν_p = νGW`, `sched j = 4 mb j`, `W j = Wck (mb j.succ)`, `A j = Ack (mb j.succ)`,
`cF j = 3 / mb j.succ`, `α = 1/100`, `β = 9/10`, `u_act l = e l .u`, `s_act l = e l .sAct`,
region budget `2 Cmax` real reads and `C' = E₀[τ]` (`sf_cost`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem sf_s2_of_cert {D Cmax : ℝ} (hD : 0 < D) (hcert : S2CertAt D Cmax)
    (S : ℕ) (hS : 0 < S)
    (dd : GwQ7.Design Coord (4 * nInst)) (hnet : IsNetDesign dd)
    (τ : (Fin (4 * nInst) → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ 4 * nInst)
    (hτ : GWCeiling.Q11.StopAdapted τ)
    {φ : (Fin (4 * nInst) → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hφa : GWCeiling.Q11.DecAdapted τ φ)
    (hlevel : sizeGW dd φ ≤ 1 / 100) (hcost : samplesGW dd τ ≤ Cmax)
    {D' : ℝ} (hDD : D ≤ D') :
    popPowerGW S dd φ D' < ENNReal.ofReal (9 / 10) := by
  obtain ⟨K, mb, M, L, a_act, b_act, i_act, w_act, e, ν, U_miss, D_neg, Λ, hM, h0, hmono, hlast,
    hpos, hab, hw_nn, hpack, hedge, hν_nn, hDneg, hΛ, hU, hSuf, hPref, hL⟩ := hcert
  have hlevel' : ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100 := hlevel
  have hcost' := sf_cost dd τ hcost
  have hact := fun l : Fin L =>
    sf_act_edge (e l) (mb (b_act l).succ) hD (i_act l) (hedge l).1 (hedge l).2.1 (hedge l).2.2.1
      (hedge l).2.2.2
  exact GWCeiling.Q12.powerS2_lt_of_cert_region (Θ := Tmpl S) (T := Coord)
    (wtBox S) (wtBox_nonneg S) (wtBox_sum S hS) uGW νGW
    (fun j => 4 * mb j) (sf_sched_zero mb h0) (sf_sched_mono mb hmono)
    (fun j θ => Wck (mb j.succ) θ) (fun j => Ack (mb j.succ)) (sf_hA mb) (sf_hAlin mb)
    (sf_hsig mb hpos) (fun j => 3 / (mb j.succ : ℝ)) (sf_hcF mb hpos) (sf_hF S hS mb hpos)
    (α := 1 / 100) (β := 9 / 10) (by norm_num) hM a_act b_act i_act hab w_act
    (fun l => ((e l).u : ℝ)) (fun l => ((e l).sAct : ℝ)) hw_nn hpack hD hact
    ν hν_nn U_miss D_neg Λ hDneg hΛ hU hSuf (sf_pref mb ν Λ hPref) (Cmax := 2 * Cmax) hL
    hcost' hDD dd (sf_sched_last mb hlast) (sf_hM1 dd hnet mb hpos hmono hlast)
    τ hτm hτN hτ hφ hφa hlevel' le_rfl

end GwPaper.Sg
