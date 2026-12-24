-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgAmpConst
import GwPaper.TgGridEnv
import GwPaper.TgBlockAmp
import GwPaper.TgPhaseAmp
import GwPaper.TgBlockRms
import GwPaper.TgIbIdent
import GwPaper.TgSegResid
import GwPaper.TgInterbin
import GwPaper.TgCellAvg
import GwPaper.TgRectCells
import GwPaper.TgShiftAvg
import GwPaper.TgLevelDom
import GwPaper.TgRebin
import GwPaper.TgChernoff
import GwPaper.TgBernsteinW
import GwPaper.TgTailComb
import GwPaper.TgBradyResid
import GwPaper.TgIntervalImage
import GwPaper.TgDepthScale

/-!
# Tg: headline theorems of sub-part Tg (model lemmas of the rectangular-grid stage laws)

No `sorry` here: every headline is an `alias` of a frozen package theorem (the design notes of part Tg has the table).
The headlines are the R8 "Theorem S" ingredients shared by the fftgrid family certifiers (N2, N3/MTF, SS-chain, H, G-ib,
R9-FDMT, R15) and the AZF/zoom and N3DIAG laws:

* segment amplitude (R8 Lemma S4, N2 SC-A): `tg_main_amp_lip_R8`, `tg_main_amp_lip_N2`, `tg_main_amp_cubic`,
  `tg_main_grid_env` (cell minima minus Lipschitz margins), `tg_main_ib_window`;
* offsets (R8 Lemma S3, sect. 4): `tg_main_seg_resid`, `tg_main_interbin`, `tg_main_rect_cells`, `tg_main_cell_avg`;
* captured power of a stage (R8 Lemmas S5-S8): `tg_main_shift_avg` (S5, S7 (i)), `tg_main_level_dom` (S7),
  `tg_main_rebin`, `tg_main_chernoff` (S8), `tg_main_bernstein` (S6/S6'), `tg_main_tail_comb` (Theorem S, law_tail_bound);
* coherent blocks and zoom (R9 Lemmas C2, Z2 / R5 Lemma S4): `tg_main_block_amp`, `tg_main_phase_amp`, `tg_main_block_sigma`;
* Brady FDMT (R9 Lemma FDMT-1 with the R9 audit notes, m1, N2 Lemma CS-1): `tg_main_brady_resid`, `tg_main_brady_residue`,
  `tg_main_interval_image_card`;
* N3DIAG depth scaling: `tg_main_depth_scale`.
-/

namespace GwPaper.Ct

alias tg_main_amp_lip_R8 := tg_amp_lip_R8
alias tg_main_amp_lip_N2 := tg_amp_lip_N2
alias tg_main_amp_cubic := tg_amp_cubic_unif
alias tg_main_grid_env := tg_grid_env
alias tg_main_ib_window := tg_ib_window
alias tg_main_seg_resid := tg_seg_resid
alias tg_main_interbin := tg_interbin
alias tg_main_rect_cells := tg_rect_cells
alias tg_main_cell_avg := tg_cell_avg
alias tg_main_shift_avg := tg_shiftAvg_interval
alias tg_main_level_dom := tg_level_dom
alias tg_main_rebin := tg_rebin
alias tg_main_chernoff := tg_chernoff
alias tg_main_bernstein := tg_bernstein_W
alias tg_main_tail_comb := tg_tail_comb
alias tg_main_block_amp := tg_block_amp
alias tg_main_phase_amp := tg_phase_amp
alias tg_main_block_sigma := tg_block_sigma
alias tg_main_brady_resid := tg_brady_resid
alias tg_main_brady_residue := tg_brady_resid_De
alias tg_main_interval_image_card := tg_interval_image_card
alias tg_main_depth_scale := tg_depth_scale

end GwPaper.Ct
