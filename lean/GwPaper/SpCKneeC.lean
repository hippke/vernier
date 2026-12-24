-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpSound
import GwPaper.SpSplit
import GwPaper.SpDKneeC_00
import GwPaper.SpDKneeC_01
import GwPaper.SpDKneeC_02
import GwPaper.SpDKneeC_03
import GwPaper.SpDKneeC_04
import GwPaper.SpDKneeC_05
import GwPaper.SpDKneeC_06
import GwPaper.SpDKneeC_07
import GwPaper.SpDKneeC_08
import GwPaper.SpDKneeC_09
import GwPaper.SpDKneeC_10
import GwPaper.SpDKneeC_11
import GwPaper.SpDKneeC_12
import GwPaper.SpDKneeC_13
import GwPaper.SpDKneeC_14
import GwPaper.SpDKneeC_15
import GwPaper.SpDKneeC_16
import GwPaper.SpDKneeC_17
import GwPaper.SpDKneeC_18
import GwPaper.SpDKneeC_19
import GwPaper.SpDKneeC_20
import GwPaper.SpDKneeC_21
import GwPaper.SpDKneeC_22
import GwPaper.SpDKneeC_23
import GwPaper.SpDKneeC_24
import GwPaper.SpDKneeC_25
import GwPaper.SpDKneeC_26
import GwPaper.SpDKneeC_27
import GwPaper.SpDKneeC_28
import GwPaper.SpDKneeC_29
import GwPaper.SpDKneeC_30
import GwPaper.SpDKneeC_31

/-!
# Sp certificate `KneeC`: `S2PhysCertAt (14237/100) 24700000000` (D = 142.37)

Generated certificate data (K = 96 checkpoints, M = 512 bins,
4924 edges in 32 chunks). Certified bound: `E₀[samples] ≥ 2.479529e+10`
(margin +0.386 % over Cmax = 24700000000); LP primal 2.538421e+10.

Proof plans: `spCheck_KneeC` from `spHead_KneeC`, `spBins_KneeC_nn`, `spSuf_KneeC_kk` (`decide +kernel` each), joined by
`SpSplit.spCheckBins_chunks` and Sd's `sdSufFrom_blocks`; `sp_valid_KneeC`, `sp_cert_KneeC` by assembly from the chunk
theorems and `spCheck_sound` (sorry only through those packages).
-/

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

/-- The certificate `KneeC` in natural-number form. -/
def spCertKneeC : SpCert where
  Dn := 14237
  Dd := 100
  Cn := 24700000000
  mbs := [568042507, 648532892, 740428590, 845345708, 965129352, 1101886079, 1258020935, 1436279760, 1639797472, 1872153200, 2137433229, 2440302860, 2786088457, 3180871120, 3631593626, 4146182530, 4733687559, 5105192152, 5476696745, 5848201339, 6219705932, 6591210525, 6962715118, 7334219711, 7705724305, 8077228898, 8448733491, 8820238084, 9191742678, 9563247271, 9934751864, 10306256457, 10677761051, 11049265644, 11420770237, 11792274830, 12163779423, 12535284017, 12906788610, 13278293203, 13649797796, 14021302390, 14392806983, 14764311576, 15135816169, 15507320762, 15878825356, 16250329949, 16621834542, 16993339135, 17364843729, 17736348322, 18107852915, 18479357508, 18850862102, 19222366695, 19593871288, 19965375881, 20336880474, 20708385068, 21079889661, 21451394254, 21822898847, 22194403441, 22565908034, 22937412627, 23308917220, 23680421813, 24051926407, 24423431000, 24794935593, 25166440186, 25537944780, 25909449373, 26280953966, 26652458559, 27023963153, 27395467746, 27766972339, 28138476932, 28509981525, 28881486119, 29252990712, 29624495305, 29995999898, 30367504492, 30739009085, 31110513678, 31482018271, 31853522865, 32225027458, 32596532051, 32968036644, 33339541237, 33711045831, 34082550424]
  M := 512
  wCap := 1073741824
  wDen := 549755813888
  bins := [spDKneeC_00, spDKneeC_01, spDKneeC_02, spDKneeC_03, spDKneeC_04, spDKneeC_05, spDKneeC_06, spDKneeC_07, spDKneeC_08, spDKneeC_09, spDKneeC_10, spDKneeC_11, spDKneeC_12, spDKneeC_13, spDKneeC_14, spDKneeC_15, spDKneeC_16, spDKneeC_17, spDKneeC_18, spDKneeC_19, spDKneeC_20, spDKneeC_21, spDKneeC_22, spDKneeC_23, spDKneeC_24, spDKneeC_25, spDKneeC_26, spDKneeC_27, spDKneeC_28, spDKneeC_29, spDKneeC_30, spDKneeC_31].flatten
  nuN := [8300387906319389032448, 1176146872806108299264, 1342804334046041079808, 1533076779785925951488, 1750310404204429049856, 1998325598719009882112, 2281483963835332165632, 2604765271949452509184, 2973854834083030368256, 3395243579289458704384, 3876342205671689682944, 4425611448728812519424, 5052710936504310956032, 5768669071784382824448, 6586076907636017594368, 7519309669351464894464, 8584779444354897936384, 5428523733487613640704, 5428523733487622029312, 5428523748099889299456, 5428523733487622029312, 5428523733487605252096, 5428523733487622029312, 5428523733487622029312, 5428523748099889299456, 5428523733487605252096, 5428523733487622029312, 5428523733487622029312, 5428523748099889299456, 5428523733487622029312, 5428523733487605252096, 5428523733487622029312, 5428523748099872522240, 5428523733487638806528, 5428523733487605252096, 5428523733487638806528, 5428523733487605252096, 5428523748099889299456, 5428523733487605252096, 5428523733487638806528, 5428523733487605252096, 5428523748099889299456, 5428523733487605252096, 5428523733487638806528, 5428523733487605252096, 5428523733487605252096, 5428523748099889299456, 5428523733487638806528, 5428523733487605252096, 5428523733487638806528, 5428523748099855745024, 5428523733487638806528, 5428523733487605252096, 3330902327539186389750, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  UN := 23644407463313434006632
  DnegN := 0
  LN := 3653066365648
  LD := 1

theorem spHead_KneeC : sdCheckHead spCertKneeC.toSd = true := by
  decide +kernel

theorem spBins_KneeC_00 : spCheckBins spCertKneeC (0 + 0 * 16) spDKneeC_00 = true := by
  decide +kernel

theorem spBins_KneeC_01 : spCheckBins spCertKneeC (0 + 1 * 16) spDKneeC_01 = true := by
  decide +kernel

theorem spBins_KneeC_02 : spCheckBins spCertKneeC (0 + 2 * 16) spDKneeC_02 = true := by
  decide +kernel

theorem spBins_KneeC_03 : spCheckBins spCertKneeC (0 + 3 * 16) spDKneeC_03 = true := by
  decide +kernel

theorem spBins_KneeC_04 : spCheckBins spCertKneeC (0 + 4 * 16) spDKneeC_04 = true := by
  decide +kernel

theorem spBins_KneeC_05 : spCheckBins spCertKneeC (0 + 5 * 16) spDKneeC_05 = true := by
  decide +kernel

theorem spBins_KneeC_06 : spCheckBins spCertKneeC (0 + 6 * 16) spDKneeC_06 = true := by
  decide +kernel

theorem spBins_KneeC_07 : spCheckBins spCertKneeC (0 + 7 * 16) spDKneeC_07 = true := by
  decide +kernel

theorem spBins_KneeC_08 : spCheckBins spCertKneeC (0 + 8 * 16) spDKneeC_08 = true := by
  decide +kernel

theorem spBins_KneeC_09 : spCheckBins spCertKneeC (0 + 9 * 16) spDKneeC_09 = true := by
  decide +kernel

theorem spBins_KneeC_10 : spCheckBins spCertKneeC (0 + 10 * 16) spDKneeC_10 = true := by
  decide +kernel

theorem spBins_KneeC_11 : spCheckBins spCertKneeC (0 + 11 * 16) spDKneeC_11 = true := by
  decide +kernel

theorem spBins_KneeC_12 : spCheckBins spCertKneeC (0 + 12 * 16) spDKneeC_12 = true := by
  decide +kernel

theorem spBins_KneeC_13 : spCheckBins spCertKneeC (0 + 13 * 16) spDKneeC_13 = true := by
  decide +kernel

theorem spBins_KneeC_14 : spCheckBins spCertKneeC (0 + 14 * 16) spDKneeC_14 = true := by
  decide +kernel

theorem spBins_KneeC_15 : spCheckBins spCertKneeC (0 + 15 * 16) spDKneeC_15 = true := by
  decide +kernel

theorem spBins_KneeC_16 : spCheckBins spCertKneeC (0 + 16 * 16) spDKneeC_16 = true := by
  decide +kernel

theorem spBins_KneeC_17 : spCheckBins spCertKneeC (0 + 17 * 16) spDKneeC_17 = true := by
  decide +kernel

theorem spBins_KneeC_18 : spCheckBins spCertKneeC (0 + 18 * 16) spDKneeC_18 = true := by
  decide +kernel

theorem spBins_KneeC_19 : spCheckBins spCertKneeC (0 + 19 * 16) spDKneeC_19 = true := by
  decide +kernel

theorem spBins_KneeC_20 : spCheckBins spCertKneeC (0 + 20 * 16) spDKneeC_20 = true := by
  decide +kernel

theorem spBins_KneeC_21 : spCheckBins spCertKneeC (0 + 21 * 16) spDKneeC_21 = true := by
  decide +kernel

theorem spBins_KneeC_22 : spCheckBins spCertKneeC (0 + 22 * 16) spDKneeC_22 = true := by
  decide +kernel

theorem spBins_KneeC_23 : spCheckBins spCertKneeC (0 + 23 * 16) spDKneeC_23 = true := by
  decide +kernel

theorem spBins_KneeC_24 : spCheckBins spCertKneeC (0 + 24 * 16) spDKneeC_24 = true := by
  decide +kernel

theorem spBins_KneeC_25 : spCheckBins spCertKneeC (0 + 25 * 16) spDKneeC_25 = true := by
  decide +kernel

theorem spBins_KneeC_26 : spCheckBins spCertKneeC (0 + 26 * 16) spDKneeC_26 = true := by
  decide +kernel

theorem spBins_KneeC_27 : spCheckBins spCertKneeC (0 + 27 * 16) spDKneeC_27 = true := by
  decide +kernel

theorem spBins_KneeC_28 : spCheckBins spCertKneeC (0 + 28 * 16) spDKneeC_28 = true := by
  decide +kernel

theorem spBins_KneeC_29 : spCheckBins spCertKneeC (0 + 29 * 16) spDKneeC_29 = true := by
  decide +kernel

theorem spBins_KneeC_30 : spCheckBins spCertKneeC (0 + 30 * 16) spDKneeC_30 = true := by
  decide +kernel

theorem spBins_KneeC_31 : spCheckBins spCertKneeC (0 + 31 * 16) spDKneeC_31 = true := by
  decide +kernel

theorem spSuf_KneeC_00 : sdSufFrom spCertKneeC.toSd (0 + 0 * 8) 8 = true := by
  decide +kernel

theorem spSuf_KneeC_01 : sdSufFrom spCertKneeC.toSd (0 + 1 * 8) 8 = true := by
  decide +kernel

theorem spSuf_KneeC_02 : sdSufFrom spCertKneeC.toSd (0 + 2 * 8) 8 = true := by
  decide +kernel

theorem spSuf_KneeC_03 : sdSufFrom spCertKneeC.toSd (0 + 3 * 8) 8 = true := by
  decide +kernel

theorem spSuf_KneeC_04 : sdSufFrom spCertKneeC.toSd (0 + 4 * 8) 8 = true := by
  decide +kernel

theorem spSuf_KneeC_05 : sdSufFrom spCertKneeC.toSd (0 + 5 * 8) 8 = true := by
  decide +kernel

theorem spSuf_KneeC_06 : sdSufFrom spCertKneeC.toSd (0 + 6 * 8) 8 = true := by
  decide +kernel

theorem spSuf_KneeC_07 : sdSufFrom spCertKneeC.toSd (0 + 7 * 8) 8 = true := by
  decide +kernel

theorem spSuf_KneeC_08 : sdSufFrom spCertKneeC.toSd (0 + 8 * 8) 8 = true := by
  decide +kernel

theorem spSuf_KneeC_09 : sdSufFrom spCertKneeC.toSd (0 + 9 * 8) 8 = true := by
  decide +kernel

theorem spSuf_KneeC_10 : sdSufFrom spCertKneeC.toSd (0 + 10 * 8) 8 = true := by
  decide +kernel

theorem spSuf_KneeC_11 : sdSufFrom spCertKneeC.toSd (0 + 11 * 8) 8 = true := by
  decide +kernel

theorem spCheck_KneeC : spCheck spCertKneeC = true := by
  have hb : spCheckBins spCertKneeC 0 spCertKneeC.bins = true := by
    apply spCheckBins_chunks spCertKneeC [spDKneeC_00, spDKneeC_01, spDKneeC_02, spDKneeC_03, spDKneeC_04, spDKneeC_05, spDKneeC_06, spDKneeC_07, spDKneeC_08, spDKneeC_09, spDKneeC_10, spDKneeC_11, spDKneeC_12, spDKneeC_13, spDKneeC_14, spDKneeC_15, spDKneeC_16, spDKneeC_17, spDKneeC_18, spDKneeC_19, spDKneeC_20, spDKneeC_21, spDKneeC_22, spDKneeC_23, spDKneeC_24, spDKneeC_25, spDKneeC_26, spDKneeC_27, spDKneeC_28, spDKneeC_29, spDKneeC_30, spDKneeC_31] 0 16
    · decide +kernel
    · intro k hk
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      · exact spBins_KneeC_00
      · exact spBins_KneeC_01
      · exact spBins_KneeC_02
      · exact spBins_KneeC_03
      · exact spBins_KneeC_04
      · exact spBins_KneeC_05
      · exact spBins_KneeC_06
      · exact spBins_KneeC_07
      · exact spBins_KneeC_08
      · exact spBins_KneeC_09
      · exact spBins_KneeC_10
      · exact spBins_KneeC_11
      · exact spBins_KneeC_12
      · exact spBins_KneeC_13
      · exact spBins_KneeC_14
      · exact spBins_KneeC_15
      · exact spBins_KneeC_16
      · exact spBins_KneeC_17
      · exact spBins_KneeC_18
      · exact spBins_KneeC_19
      · exact spBins_KneeC_20
      · exact spBins_KneeC_21
      · exact spBins_KneeC_22
      · exact spBins_KneeC_23
      · exact spBins_KneeC_24
      · exact spBins_KneeC_25
      · exact spBins_KneeC_26
      · exact spBins_KneeC_27
      · exact spBins_KneeC_28
      · exact spBins_KneeC_29
      · exact spBins_KneeC_30
      · exact spBins_KneeC_31
  have hs : sdCheckSuffix spCertKneeC.toSd = true := by
    show sdSufFrom spCertKneeC.toSd 0 (12 * 8) = true
    apply sdSufFrom_blocks
    intro k hk
    interval_cases k
    · exact spSuf_KneeC_00
    · exact spSuf_KneeC_01
    · exact spSuf_KneeC_02
    · exact spSuf_KneeC_03
    · exact spSuf_KneeC_04
    · exact spSuf_KneeC_05
    · exact spSuf_KneeC_06
    · exact spSuf_KneeC_07
    · exact spSuf_KneeC_08
    · exact spSuf_KneeC_09
    · exact spSuf_KneeC_10
    · exact spSuf_KneeC_11
  simp only [spCheck, spHead_KneeC, hb, hs, Bool.and_self]

set_option linter.unusedSimpArgs false in
theorem sp_valid_KneeC : ∀ r ∈ spCertKneeC.edges, EdgePhysValid r.toEdgePhysQ := by
  intro r hr
  simp only [SpCert.edges, spCertKneeC, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.flatten_append, List.mem_append, or_assoc] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [sp_ok_KneeC_00 r h, sp_ok_KneeC_01 r h, sp_ok_KneeC_02 r h, sp_ok_KneeC_03 r h, sp_ok_KneeC_04 r h, sp_ok_KneeC_05 r h, sp_ok_KneeC_06 r h, sp_ok_KneeC_07 r h, sp_ok_KneeC_08 r h, sp_ok_KneeC_09 r h, sp_ok_KneeC_10 r h, sp_ok_KneeC_11 r h, sp_ok_KneeC_12 r h, sp_ok_KneeC_13 r h, sp_ok_KneeC_14 r h, sp_ok_KneeC_15 r h, sp_ok_KneeC_16 r h, sp_ok_KneeC_17 r h, sp_ok_KneeC_18 r h, sp_ok_KneeC_19 r h, sp_ok_KneeC_20 r h, sp_ok_KneeC_21 r h, sp_ok_KneeC_22 r h, sp_ok_KneeC_23 r h, sp_ok_KneeC_24 r h, sp_ok_KneeC_25 r h, sp_ok_KneeC_26 r h, sp_ok_KneeC_27 r h, sp_ok_KneeC_28 r h, sp_ok_KneeC_29 r h, sp_ok_KneeC_30 r h, sp_ok_KneeC_31 r h]

theorem sp_cert_KneeC : S2PhysCertAt (14237 / 100) 24700000000 := by
  have h := spCheck_sound spCertKneeC spCheck_KneeC sp_valid_KneeC
  have hDn : spCertKneeC.Dn = 14237 := rfl
  have hDd : spCertKneeC.Dd = 100 := rfl
  have hCn : spCertKneeC.Cn = 24700000000 := rfl
  rw [hDn, hDd, hCn] at h
  norm_num at h ⊢
  exact h

end GwPaper.Sp
