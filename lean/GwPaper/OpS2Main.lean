-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpS2Edge
import GwPaper.SfSched
import GwPaper.SfModel

/-!
# OpS2Main: Theorem S2 under the physical prior, from a physical certificate

`op_s2_phys_of_cert`: a certificate `S2PhysCertAt D Cmax` excludes, for every adaptive algorithm that reads whole network
samples, with null size `≤ 1 %` and expected noise sample count `≤ Cmax`, a PHYSICAL-population power `≥ 90 %` at every
depth `D' ≥ D`. Same model as `Sg.s2_of_cert` except the orientation prior (`priorPhysGW` instead of `Sg.priorGW`).
NO certificate is designed in this pass: whether `S2PhysCertAt` holds at the paper's (9.9, 1e8), (29.4, 1e9), (86.7, 1e10) needs a
re-solve of the dual LP with the product-cap coefficients (the design notes of part Op, Sect. 5).

## Proof plan (mirror of Sf's `sf_s2_of_cert`, `GwPaper/SfMain.lean` and its packages)
Unpack `hcert`; apply `GWCeiling.Q12.powerS2_lt_of_cert_region` with `T = Sg.Coord`, `wt = Sg.wtBox S` (`Sg.wtBox_nonneg`,
`Sg.wtBox_sum`), `u_wf = Sg.uGW`, `ν_p = physPrior` (instance `op_inst_physPrior`), `sched j = 4 * mb j`,
`W j = Sg.Wck (mb j.succ)`, `A j = Sg.Ack (mb j.succ)` (`Sg.Ack_measurable`, `Sg.Ack_smul`), `hsig = Sg.signal_ck`,
`cF j = 3 / mb j.succ` with `hF` from `Sg.frame_box` and `Sg.lamBox_le_three`, `hM1 = Sg.netDesign_frame` (`4 mb ≤ 4 nInst`),
`hact` from `op_edge_hact` (bin `[i/M, (i+1)/M] ⊆ [0,1]`; `(e l).cF = 3/mb` cast), `α = 1/100`, `β = 9/10`, `Cmax' = 2 Cmax`
(`Sg.samplesGW` is half the expected real reads), `popPowerPhysGW` unfolds to the conclusion's left side.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_s2_phys_of_cert {D Cmax : ℝ} (hD : 0 < D) (hcert : S2PhysCertAt D Cmax)
    (S : ℕ) (hS : 0 < S)
    (dd : GwQ7.Design Sg.Coord (4 * Sg.nInst)) (hnet : Sg.IsNetDesign dd)
    (τ : (Fin (4 * Sg.nInst) → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ 4 * Sg.nInst)
    (hτ : GWCeiling.Q11.StopAdapted τ)
    {φ : (Fin (4 * Sg.nInst) → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hφa : GWCeiling.Q11.DecAdapted τ φ)
    (hlevel : Sg.sizeGW dd φ ≤ 1 / 100) (hcost : Sg.samplesGW dd τ ≤ Cmax)
    {D' : ℝ} (hDD : D ≤ D') :
    popPowerPhysGW S dd φ D' < ENNReal.ofReal (9 / 10) := by
  obtain ⟨K, mb, M, L, a_act, b_act, i_act, w_act, e, ν, U_miss, D_neg, Λ, hM, h0, hmono, hlast,
    hpos, hab, hw_nn, hpack, hedge, hν_nn, hDneg, hΛ, hU, hSuf, hPref, hL⟩ := hcert
  have hlevel' : ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : Sg.Coord → ℝ) ≤ 1 / 100 := hlevel
  have hcost' := Sg.sf_cost dd τ hcost
  have hact : ∀ l : Fin L, ∀ c ∈ Set.Icc ((i_act l : ℝ) / M) (((i_act l : ℕ) + 1 : ℝ) / M),
      (((e l).u : ℝ) ≤ 0 ∧ ((e l).u : ℝ) + ((e l).sAct : ℝ) ≤ 0) ∨
      ∃ (H0 E p₀ : ℝ), 0 ≤ H0 ∧ 0 ≤ E ∧ 0 < p₀ ∧ p₀ < 1 ∧
        (∀ δ > 0, ∃ (h' : (Fin 4 → ℝ) → ℝ) (Bh' Bd' : ℝ), GWCeiling.Q10.Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧
          (∀ y, h' y ≤ GWCeiling.Q11.Lmix
            ((GWCeiling.Q12.depthPrior physPrior D c).map (Sg.Ack (mb (b_act l).succ))) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(GWCeiling.Q10.μn 4) ∧
          ∫ z, ∑ i, GWCeiling.Q10.grad h' z i ^ 2 ∂(GWCeiling.Q10.μn 4) ≤ E) ∧
        (let v₀ := Real.sqrt (p₀ * (1 - p₀))
         let v₁ := (1 / 2 - p₀) / v₀
         let σ := Real.sqrt (3 / (mb (b_act l).succ : ℝ) * E)
         ((e l).u : ℝ) ≤ (v₁ * p₀ - v₀) * σ ∧ ((e l).sAct : ℝ) ≤ H0 - v₁ * σ) := by
    intro l
    obtain ⟨hcF, hR1, hR2, hL1, hL2, hv⟩ := hedge l
    have hcFr : (((e l).cF : ℚ) : ℝ) = 3 / (mb (b_act l).succ : ℝ) := by
      rw [hcF]; unfold Sg.lamCert; push_cast; ring
    have hi0 : (0 : ℝ) ≤ ((i_act l : ℕ) : ℝ) / M :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hi1 : (((i_act l : ℕ) : ℝ) + 1) / M ≤ 1 := by
      have hlt : ((i_act l : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by
        have h : (i_act l : ℕ) + 1 ≤ M := (i_act l).isLt
        exact_mod_cast h
      exact div_le_one_of_le₀ hlt (Nat.cast_nonneg _)
    intro c hc
    have := op_edge_hact hD (mb (b_act l).succ) (e l) hv hi0 hi1 hR1 hR2 hL1 hL2 c hc
    rcases this with htriv | ⟨H0, E, p₀, hH0, hE, hp0, hp1, hcap, hb⟩
    · exact Or.inl htriv
    · refine Or.inr ⟨H0, E, p₀, hH0, hE, hp0, hp1, hcap, ?_⟩
      simp only [] at hb ⊢
      rw [← hcFr]
      exact hb
  exact GWCeiling.Q12.powerS2_lt_of_cert_region (Θ := Sg.Tmpl S) (T := Sg.Coord)
    (Sg.wtBox S) (Sg.wtBox_nonneg S) (Sg.wtBox_sum S hS) Sg.uGW physPrior
    (fun j => 4 * mb j) (Sg.sf_sched_zero mb h0) (Sg.sf_sched_mono mb hmono)
    (fun j θ => Sg.Wck (mb j.succ) θ) (fun j => Sg.Ack (mb j.succ)) (Sg.sf_hA mb) (Sg.sf_hAlin mb)
    (Sg.sf_hsig mb hpos) (fun j => 3 / (mb j.succ : ℝ)) (Sg.sf_hcF mb hpos) (Sg.sf_hF S hS mb hpos)
    (α := 1 / 100) (β := 9 / 10) (by norm_num) hM a_act b_act i_act hab w_act
    (fun l => ((e l).u : ℝ)) (fun l => ((e l).sAct : ℝ)) hw_nn hpack hD hact
    ν hν_nn U_miss D_neg Λ hDneg hΛ hU hSuf (Sg.sf_pref mb ν Λ hPref) (Cmax := 2 * Cmax) hL
    hcost' hDD dd (Sg.sf_sched_last mb hlast) (Sg.sf_hM1 dd hnet mb hpos hmono hlast)
    τ hτm hτN hτ hφ hφa hlevel' le_rfl

end GwPaper.Op
