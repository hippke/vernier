-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs
import GwPaper.SaWeights
import GwPaper.SaSignal
import GwPaper.SaPrior
import GwPaper.SaNetFrame
import GwPaper.SaFrameBox
import GwPaper.SaLamBox

/-!
# Sa: the GW data model satisfies the model conditions of Theorem S2 (frozen interface)

Source: `SgDefs.lean` header; Q11 `hsig`, `hM1`,
`hcF`, `hF`; paper Sect. 2 (complex samples, `ρ²(L) = 0.24 g L / D²`).

* `signal_ck`: the raw and checkpoint-normalised waveforms give the same signal (`hsig`).
* `netDesign_frame`: for a network-sample design the first `4 mb` reads are orthonormal for every
  template and every transcript (`hM1`), because each instant contributes `Rᵀ R / mb = I / mb`.
* `frame_box`: the population frame bound with constant `lamBox S / mb` (`hF`): for each spin-down
  slice the frequency average is a partial DFT over the instants (phases from `ḟ, f̈` are a
  diagonal unitary), so Bessel's inequality for the `nInst`-point DFT gives `nInst / (#k in slice)`
  per slice; the weighted sum over slices is `S² nInst / nPop S`.
* `lamBox_le_three`: `lamBox S ≤ 3` for every `S ≥ 1`.
* weights, prior scaling, linearity of `Ack`.

Assembly (2026-12-23): every theorem below is `exact` of the identical package theorem
`sa_<name>` (SaWeights, SaSignal, SaPrior, SaNetFrame, SaFrameBox, SaLamBox); package plan and
dependency graph in the design notes of part Sa. The frozen statements are
unchanged.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem wtBox_nonneg (S : ℕ) (θ : Tmpl S) : 0 ≤ wtBox S θ := by
  exact sa_wtBox_nonneg S θ

theorem wtBox_sum (S : ℕ) (hS : 0 < S) : ∑ θ : Tmpl S, wtBox S θ = 1 := by
  exact sa_wtBox_sum S hS

theorem signal_ck {S : ℕ} (mb : ℕ) (hmb : 0 < mb) (θ : Tmpl S) (m : Fin 4 → ℝ) :
    GwQ7.signal (uGW θ) m = GwQ7.signal (Wck mb θ) (Ack mb m) := by
  exact sa_signal_ck mb hmb θ m

theorem Ack_measurable (mb : ℕ) : Measurable (Ack mb) := by
  exact sa_Ack_measurable mb

theorem Ack_smul (mb : ℕ) (a : ℝ) (m : Fin 4 → ℝ) : Ack mb (a • m) = a • Ack mb m := by
  exact sa_Ack_smul mb a m

theorem netDesign_frame {N : ℕ} (dd : GwQ7.Design Coord N) (hnet : IsNetDesign dd)
    (mb : ℕ) (hmb : 0 < mb) (hN : 4 * mb ≤ N) {S : ℕ} (θ : Tmpl S) (z : Fin N → ℝ) (i i' : Fin 4) :
    ∑ k ∈ univ.filter (fun k : Fin N => (k : ℕ) < 4 * mb),
      Wck mb θ (dd.pos k z) i * Wck mb θ (dd.pos k z) i' = if i = i' then 1 else 0 := by
  exact sa_netDesign_frame dd hnet mb hmb hN θ z i i'

theorem frame_box (S : ℕ) (hS : 0 < S) (mb : ℕ) (hmb : 0 < mb) (v : Coord → ℝ) :
    ∑ θ : Tmpl S, wtBox S θ * ∑ i, (∑ p, v p * Wck mb θ p i) ^ 2 ≤
      lamBox S / mb * ∑ p, v p ^ 2 := by
  exact sa_frame_box S hS mb hmb v

theorem lamBox_le_three (S : ℕ) (hS : 0 < S) : lamBox S ≤ 3 := by
  exact sa_lamBox_le_three S hS

/-- Vacuity guard: the frame constant is at least the per-coordinate energy (`lamBox S ≥ 1`). -/
theorem one_le_lamBox (S : ℕ) (hS : 0 < S) : 1 ≤ lamBox S := by
  exact sa_one_le_lamBox S hS

theorem priorGW_map_Ack (mb : ℕ) {D : ℝ} (hD : 0 < D) (c : ℝ) :
    (priorGW D c).map (Ack mb) = GwQ7.isoPrior 4 (lamGW mb D c) := by
  exact sa_priorGW_map_Ack mb hD c

theorem lamGW_monotoneOn (mb : ℕ) (D : ℝ) : MonotoneOn (lamGW mb D) (Set.Icc 0 1) := by
  exact sa_lamGW_monotoneOn mb D

end GwPaper.Sg
