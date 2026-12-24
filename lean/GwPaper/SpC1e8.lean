-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpSound
import GwPaper.SpSplit
import GwPaper.SpD1e8_00
import GwPaper.SpD1e8_01
import GwPaper.SpD1e8_02
import GwPaper.SpD1e8_03
import GwPaper.SpD1e8_04
import GwPaper.SpD1e8_05
import GwPaper.SpD1e8_06
import GwPaper.SpD1e8_07
import GwPaper.SpD1e8_08
import GwPaper.SpD1e8_09
import GwPaper.SpD1e8_10
import GwPaper.SpD1e8_11
import GwPaper.SpD1e8_12
import GwPaper.SpD1e8_13
import GwPaper.SpD1e8_14
import GwPaper.SpD1e8_15
import GwPaper.SpD1e8_16
import GwPaper.SpD1e8_17
import GwPaper.SpD1e8_18
import GwPaper.SpD1e8_19
import GwPaper.SpD1e8_20
import GwPaper.SpD1e8_21
import GwPaper.SpD1e8_22
import GwPaper.SpD1e8_23
import GwPaper.SpD1e8_24
import GwPaper.SpD1e8_25
import GwPaper.SpD1e8_26
import GwPaper.SpD1e8_27
import GwPaper.SpD1e8_28
import GwPaper.SpD1e8_29
import GwPaper.SpD1e8_30
import GwPaper.SpD1e8_31

/-!
# Sp certificate `1e8`: `S2PhysCertAt (107/10) 100000000` (D = 10.7)

Generated certificate data (K = 96 checkpoints, M = 512 bins,
4899 edges in 32 chunks). Certified bound: `E₀[samples] ≥ 1.017292e+08`
(margin +1.729 % over Cmax = 100000000); LP primal 1.044216e+08.

Proof plans: `spCheck_1e8` from `spHead_1e8`, `spBins_1e8_nn`, `spSuf_1e8_kk` (`decide +kernel` each), joined by
`SpSplit.spCheckBins_chunks` and Sd's `sdSufFrom_blocks`; `sp_valid_1e8`, `sp_cert_1e8` by assembly from the chunk
theorems and `spCheck_sound` (sorry only through those packages).
-/

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

/-- The certificate `1e8` in natural-number form. -/
def spCert1e8 : SpCert where
  Dn := 107
  Dd := 10
  Cn := 100000000
  mbs := [3208569, 3663217, 4182286, 4774907, 5451501, 6223967, 7105890, 8112779, 9262342, 10574795, 12073221, 13783970, 15737128, 17967045, 20512936, 23419575, 26738077, 28836509, 30934940, 33033371, 35131803, 37230234, 39328666, 41427097, 43525528, 45623960, 47722391, 49820823, 51919254, 54017685, 56116117, 58214548, 60312979, 62411411, 64509842, 66608274, 68706705, 70805136, 72903568, 75001999, 77100431, 79198862, 81297293, 83395725, 85494156, 87592587, 89691019, 91789450, 93887882, 95986313, 98084744, 100183176, 102281607, 104380039, 106478470, 108576901, 110675333, 112773764, 114872195, 116970627, 119069058, 121167490, 123265921, 125364352, 127462784, 129561215, 131659647, 133758078, 135856509, 137954941, 140053372, 142151803, 144250235, 146348666, 148447098, 150545529, 152643960, 154742392, 156840823, 158939255, 161037686, 163136117, 165234549, 167332980, 169431411, 171529843, 173628274, 175726706, 177825137, 179923568, 182022000, 184120431, 186218863, 188317294, 190415725, 192514157]
  M := 512
  wCap := 1073741824
  wDen := 549755813888
  bins := [spD1e8_00, spD1e8_01, spD1e8_02, spD1e8_03, spD1e8_04, spD1e8_05, spD1e8_06, spD1e8_07, spD1e8_08, spD1e8_09, spD1e8_10, spD1e8_11, spD1e8_12, spD1e8_13, spD1e8_14, spD1e8_15, spD1e8_16, spD1e8_17, spD1e8_18, spD1e8_19, spD1e8_20, spD1e8_21, spD1e8_22, spD1e8_23, spD1e8_24, spD1e8_25, spD1e8_26, spD1e8_27, spD1e8_28, spD1e8_29, spD1e8_30, spD1e8_31].flatten
  nuN := [10133081176997871222784, 1435837936151516151808, 1639287892347992408064, 1871574742570178183168, 2136772475788957057024, 2439548809600428933120, 2785228352845611270144, 3179887349540002463744, 3630470529720011194368, 4144898485896481865728, 4732225579603929858048, 5402769424770966487040, 6168328798758200410112, 7042369972086484500480, 8040257251998726881280, 9179546688641543700480, 10480263990592009142272, 6627123119499679629312, 6627119961368703270912, 6627119961368703270912, 6627123119499696406528, 6627119961368703270912, 6627123119499696406528, 6627119961368703270912, 6627119961368703270912, 6627123119499679629312, 6627119961368703270912, 6627123119499679629312, 6627119961368703270912, 6627119961368703270912, 6627123119499696406528, 6627119961368703270912, 6627119961368703270912, 6627123119499696406528, 6627119961368703270912, 6627123119499696406528, 6627119961368703270912, 6627119961368703270912, 6627123119499696406528, 6627119961368703270912, 6627123119499696406528, 6627119961368703270912, 6627119961368703270912, 1097524009453127514906, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  UN := 34183272156467850595483
  DnegN := 0
  LN := 789532746295769
  LD := 1

theorem spHead_1e8 : sdCheckHead spCert1e8.toSd = true := by
  decide +kernel

theorem spBins_1e8_00 : spCheckBins spCert1e8 (0 + 0 * 16) spD1e8_00 = true := by
  decide +kernel

theorem spBins_1e8_01 : spCheckBins spCert1e8 (0 + 1 * 16) spD1e8_01 = true := by
  decide +kernel

theorem spBins_1e8_02 : spCheckBins spCert1e8 (0 + 2 * 16) spD1e8_02 = true := by
  decide +kernel

theorem spBins_1e8_03 : spCheckBins spCert1e8 (0 + 3 * 16) spD1e8_03 = true := by
  decide +kernel

theorem spBins_1e8_04 : spCheckBins spCert1e8 (0 + 4 * 16) spD1e8_04 = true := by
  decide +kernel

theorem spBins_1e8_05 : spCheckBins spCert1e8 (0 + 5 * 16) spD1e8_05 = true := by
  decide +kernel

theorem spBins_1e8_06 : spCheckBins spCert1e8 (0 + 6 * 16) spD1e8_06 = true := by
  decide +kernel

theorem spBins_1e8_07 : spCheckBins spCert1e8 (0 + 7 * 16) spD1e8_07 = true := by
  decide +kernel

theorem spBins_1e8_08 : spCheckBins spCert1e8 (0 + 8 * 16) spD1e8_08 = true := by
  decide +kernel

theorem spBins_1e8_09 : spCheckBins spCert1e8 (0 + 9 * 16) spD1e8_09 = true := by
  decide +kernel

theorem spBins_1e8_10 : spCheckBins spCert1e8 (0 + 10 * 16) spD1e8_10 = true := by
  decide +kernel

theorem spBins_1e8_11 : spCheckBins spCert1e8 (0 + 11 * 16) spD1e8_11 = true := by
  decide +kernel

theorem spBins_1e8_12 : spCheckBins spCert1e8 (0 + 12 * 16) spD1e8_12 = true := by
  decide +kernel

theorem spBins_1e8_13 : spCheckBins spCert1e8 (0 + 13 * 16) spD1e8_13 = true := by
  decide +kernel

theorem spBins_1e8_14 : spCheckBins spCert1e8 (0 + 14 * 16) spD1e8_14 = true := by
  decide +kernel

theorem spBins_1e8_15 : spCheckBins spCert1e8 (0 + 15 * 16) spD1e8_15 = true := by
  decide +kernel

theorem spBins_1e8_16 : spCheckBins spCert1e8 (0 + 16 * 16) spD1e8_16 = true := by
  decide +kernel

theorem spBins_1e8_17 : spCheckBins spCert1e8 (0 + 17 * 16) spD1e8_17 = true := by
  decide +kernel

theorem spBins_1e8_18 : spCheckBins spCert1e8 (0 + 18 * 16) spD1e8_18 = true := by
  decide +kernel

theorem spBins_1e8_19 : spCheckBins spCert1e8 (0 + 19 * 16) spD1e8_19 = true := by
  decide +kernel

theorem spBins_1e8_20 : spCheckBins spCert1e8 (0 + 20 * 16) spD1e8_20 = true := by
  decide +kernel

theorem spBins_1e8_21 : spCheckBins spCert1e8 (0 + 21 * 16) spD1e8_21 = true := by
  decide +kernel

theorem spBins_1e8_22 : spCheckBins spCert1e8 (0 + 22 * 16) spD1e8_22 = true := by
  decide +kernel

theorem spBins_1e8_23 : spCheckBins spCert1e8 (0 + 23 * 16) spD1e8_23 = true := by
  decide +kernel

theorem spBins_1e8_24 : spCheckBins spCert1e8 (0 + 24 * 16) spD1e8_24 = true := by
  decide +kernel

theorem spBins_1e8_25 : spCheckBins spCert1e8 (0 + 25 * 16) spD1e8_25 = true := by
  decide +kernel

theorem spBins_1e8_26 : spCheckBins spCert1e8 (0 + 26 * 16) spD1e8_26 = true := by
  decide +kernel

theorem spBins_1e8_27 : spCheckBins spCert1e8 (0 + 27 * 16) spD1e8_27 = true := by
  decide +kernel

theorem spBins_1e8_28 : spCheckBins spCert1e8 (0 + 28 * 16) spD1e8_28 = true := by
  decide +kernel

theorem spBins_1e8_29 : spCheckBins spCert1e8 (0 + 29 * 16) spD1e8_29 = true := by
  decide +kernel

theorem spBins_1e8_30 : spCheckBins spCert1e8 (0 + 30 * 16) spD1e8_30 = true := by
  decide +kernel

theorem spBins_1e8_31 : spCheckBins spCert1e8 (0 + 31 * 16) spD1e8_31 = true := by
  decide +kernel

theorem spSuf_1e8_00 : sdSufFrom spCert1e8.toSd (0 + 0 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e8_01 : sdSufFrom spCert1e8.toSd (0 + 1 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e8_02 : sdSufFrom spCert1e8.toSd (0 + 2 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e8_03 : sdSufFrom spCert1e8.toSd (0 + 3 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e8_04 : sdSufFrom spCert1e8.toSd (0 + 4 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e8_05 : sdSufFrom spCert1e8.toSd (0 + 5 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e8_06 : sdSufFrom spCert1e8.toSd (0 + 6 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e8_07 : sdSufFrom spCert1e8.toSd (0 + 7 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e8_08 : sdSufFrom spCert1e8.toSd (0 + 8 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e8_09 : sdSufFrom spCert1e8.toSd (0 + 9 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e8_10 : sdSufFrom spCert1e8.toSd (0 + 10 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e8_11 : sdSufFrom spCert1e8.toSd (0 + 11 * 8) 8 = true := by
  decide +kernel

theorem spCheck_1e8 : spCheck spCert1e8 = true := by
  have hb : spCheckBins spCert1e8 0 spCert1e8.bins = true := by
    apply spCheckBins_chunks spCert1e8 [spD1e8_00, spD1e8_01, spD1e8_02, spD1e8_03, spD1e8_04, spD1e8_05, spD1e8_06, spD1e8_07, spD1e8_08, spD1e8_09, spD1e8_10, spD1e8_11, spD1e8_12, spD1e8_13, spD1e8_14, spD1e8_15, spD1e8_16, spD1e8_17, spD1e8_18, spD1e8_19, spD1e8_20, spD1e8_21, spD1e8_22, spD1e8_23, spD1e8_24, spD1e8_25, spD1e8_26, spD1e8_27, spD1e8_28, spD1e8_29, spD1e8_30, spD1e8_31] 0 16
    · decide +kernel
    · intro k hk
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      · exact spBins_1e8_00
      · exact spBins_1e8_01
      · exact spBins_1e8_02
      · exact spBins_1e8_03
      · exact spBins_1e8_04
      · exact spBins_1e8_05
      · exact spBins_1e8_06
      · exact spBins_1e8_07
      · exact spBins_1e8_08
      · exact spBins_1e8_09
      · exact spBins_1e8_10
      · exact spBins_1e8_11
      · exact spBins_1e8_12
      · exact spBins_1e8_13
      · exact spBins_1e8_14
      · exact spBins_1e8_15
      · exact spBins_1e8_16
      · exact spBins_1e8_17
      · exact spBins_1e8_18
      · exact spBins_1e8_19
      · exact spBins_1e8_20
      · exact spBins_1e8_21
      · exact spBins_1e8_22
      · exact spBins_1e8_23
      · exact spBins_1e8_24
      · exact spBins_1e8_25
      · exact spBins_1e8_26
      · exact spBins_1e8_27
      · exact spBins_1e8_28
      · exact spBins_1e8_29
      · exact spBins_1e8_30
      · exact spBins_1e8_31
  have hs : sdCheckSuffix spCert1e8.toSd = true := by
    show sdSufFrom spCert1e8.toSd 0 (12 * 8) = true
    apply sdSufFrom_blocks
    intro k hk
    interval_cases k
    · exact spSuf_1e8_00
    · exact spSuf_1e8_01
    · exact spSuf_1e8_02
    · exact spSuf_1e8_03
    · exact spSuf_1e8_04
    · exact spSuf_1e8_05
    · exact spSuf_1e8_06
    · exact spSuf_1e8_07
    · exact spSuf_1e8_08
    · exact spSuf_1e8_09
    · exact spSuf_1e8_10
    · exact spSuf_1e8_11
  simp only [spCheck, spHead_1e8, hb, hs, Bool.and_self]

set_option linter.unusedSimpArgs false in
theorem sp_valid_1e8 : ∀ r ∈ spCert1e8.edges, EdgePhysValid r.toEdgePhysQ := by
  intro r hr
  simp only [SpCert.edges, spCert1e8, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.flatten_append, List.mem_append, or_assoc] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [sp_ok_1e8_00 r h, sp_ok_1e8_01 r h, sp_ok_1e8_02 r h, sp_ok_1e8_03 r h, sp_ok_1e8_04 r h, sp_ok_1e8_05 r h, sp_ok_1e8_06 r h, sp_ok_1e8_07 r h, sp_ok_1e8_08 r h, sp_ok_1e8_09 r h, sp_ok_1e8_10 r h, sp_ok_1e8_11 r h, sp_ok_1e8_12 r h, sp_ok_1e8_13 r h, sp_ok_1e8_14 r h, sp_ok_1e8_15 r h, sp_ok_1e8_16 r h, sp_ok_1e8_17 r h, sp_ok_1e8_18 r h, sp_ok_1e8_19 r h, sp_ok_1e8_20 r h, sp_ok_1e8_21 r h, sp_ok_1e8_22 r h, sp_ok_1e8_23 r h, sp_ok_1e8_24 r h, sp_ok_1e8_25 r h, sp_ok_1e8_26 r h, sp_ok_1e8_27 r h, sp_ok_1e8_28 r h, sp_ok_1e8_29 r h, sp_ok_1e8_30 r h, sp_ok_1e8_31 r h]

theorem sp_cert_1e8 : S2PhysCertAt (107 / 10) 100000000 := by
  have h := spCheck_sound spCert1e8 spCheck_1e8 sp_valid_1e8
  have hDn : spCert1e8.Dn = 107 := rfl
  have hDd : spCert1e8.Dd = 10 := rfl
  have hCn : spCert1e8.Cn = 100000000 := rfl
  rw [hDn, hDd, hCn] at h
  norm_num at h ⊢
  exact h

end GwPaper.Sp
