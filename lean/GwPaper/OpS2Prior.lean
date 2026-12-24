-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpLmixPhys
import GwPaper.SaMain

/-!
# OpS2Prior: the physical prior at a checkpoint of Sg's model

`(priorPhysGW D c).map (Ack mb)` is `physPrior c` scaled by `√(εInst mb)/D`, and its mixture likelihood ratio is
`[ell2(λR, circR) ell2(λL, circL) + ell2(λL, circR) ell2(λR, circL)]/2` with `λR = lamRGW mb D c`, `λL = lamLGW mb D c`.

## Proof plan
* `op_priorPhys_map_Ack`: `priorPhysGW D c = (physPrior c).map (D⁻¹ • ·)` (`GWCeiling.Q12.depthPrior`), `Sg.Ack mb m =
  √(εInst mb) • m`; `Measure.map_map` (both measurable: `measurable_const_smul`), `smul_smul`, `div_eq_mul_inv`, `mul_comm`.
* `op_lmix_physGW`: `rw [op_priorPhys_map_Ack, op_lmix_phys]`; `(√(ε mb)/D)² = ε mb / D²` (`div_pow`, `Real.sq_sqrt`,
  `Sg.epsInst` positive: `unfold Sg.epsInst; positivity`), `lamRGW`, `lamLGW` unfold; `ring_nf`/`congr 1`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_priorPhys_map_Ack (mb : ℕ) {D : ℝ} (hD : 0 < D) (c : ℝ) :
    (priorPhysGW D c).map (Sg.Ack mb) =
      (physPrior c).map (fun A => (Real.sqrt (Sg.epsInst * mb) / D) • A) := by
  have hA : Measurable (Sg.Ack mb) := measurable_const_smul _
  have hD' : Measurable (fun m : V4 => D⁻¹ • m) := measurable_const_smul _
  unfold priorPhysGW GWCeiling.Q12.depthPrior
  rw [Measure.map_map hA hD']
  refine congrArg (fun f => Measure.map f (physPrior c)) ?_
  funext A
  simp only [Function.comp_apply, Sg.Ack, smul_smul, div_eq_mul_inv]

theorem op_lmix_physGW (mb : ℕ) {D : ℝ} (hD : 0 < D) (c : ℝ) (y : V4) :
    GWCeiling.Q11.Lmix ((priorPhysGW D c).map (Sg.Ack mb)) y =
      (ell2 (lamRGW mb D c) (circR y) * ell2 (lamLGW mb D c) (circL y) +
        ell2 (lamLGW mb D c) (circR y) * ell2 (lamRGW mb D c) (circL y)) / 2 := by
  have hε : 0 < Sg.epsInst := by unfold Sg.epsInst; norm_num
  have hεm : 0 ≤ Sg.epsInst * (mb : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg mb)
  have hsq : (Real.sqrt (Sg.epsInst * mb) / D) ^ 2 = Sg.epsInst * mb / D ^ 2 := by
    rw [div_pow, Real.sq_sqrt hεm]
  have e1 : Sg.epsInst * (mb : ℝ) / D ^ 2 * aR2 c = Sg.epsInst * mb * aR2 c / D ^ 2 := by ring
  have e2 : Sg.epsInst * (mb : ℝ) / D ^ 2 * aL2 c = Sg.epsInst * mb * aL2 c / D ^ 2 := by ring
  rw [op_priorPhys_map_Ack mb hD c, op_lmix_phys, hsq, e1, e2]
  unfold lamRGW lamLGW
  rfl

end GwPaper.Op
