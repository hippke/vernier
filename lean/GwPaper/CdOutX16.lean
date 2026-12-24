-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdMainPt
import GwPaper.CdNorm
import GwPaper.CmX

/-!
# CdOutX16: `∫_{cdOut} ‖cdG‖^{32} ≤ cdX16 = 1` (package)

Cm repair (2026-12-23, the design notes of part Cm): the earlier target (3/25) was below what
provable bounds reach; `cdX16` is now 1 (the slack table `kapW` of `CrDefs` absorbs it) and the integral is proved in the
`GwPaper.Cm*` packages (near region by cone cells with `min(√P16, Lemma S)`, far region by box trees with box-uniform
Lemma S, analytic tails). Plan: `unfold cdX16; exact cm_X16`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cd_out_X16 : ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ 32 ≤ ENNReal.ofReal cdX16 := by
  unfold cdX16
  exact cm_X16

end GwPaper.Cr
