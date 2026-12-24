-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdMainPt
import GwPaper.CdNorm
import GwPaper.CmX

/-!
# CdOutX10: `∫_{cdOut} ‖cdG‖^{20} ≤ cdX10 = 20` (package)

Cm repair (2026-12-23, the design notes of part Cm): the earlier target (9/2) was below what
provable bounds reach; `cdX10` is now 20 (the slack table `kapW` of `CrDefs` absorbs it) and the integral is proved in the
`GwPaper.Cm*` packages (near region by cone cells with `min(√P16, Lemma S)`, far region by box trees with box-uniform
Lemma S, analytic tails). Plan: `unfold cdX10; exact cm_X10`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cd_out_X10 : ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ 20 ≤ ENNReal.ofReal cdX10 := by
  unfold cdX10
  exact cm_X10

end GwPaper.Cr
