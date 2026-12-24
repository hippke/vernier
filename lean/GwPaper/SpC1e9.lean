-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpSound
import GwPaper.SpSplit
import GwPaper.SpD1e9_00
import GwPaper.SpD1e9_01
import GwPaper.SpD1e9_02
import GwPaper.SpD1e9_03
import GwPaper.SpD1e9_04
import GwPaper.SpD1e9_05
import GwPaper.SpD1e9_06
import GwPaper.SpD1e9_07
import GwPaper.SpD1e9_08
import GwPaper.SpD1e9_09
import GwPaper.SpD1e9_10
import GwPaper.SpD1e9_11
import GwPaper.SpD1e9_12
import GwPaper.SpD1e9_13
import GwPaper.SpD1e9_14
import GwPaper.SpD1e9_15
import GwPaper.SpD1e9_16
import GwPaper.SpD1e9_17
import GwPaper.SpD1e9_18
import GwPaper.SpD1e9_19
import GwPaper.SpD1e9_20
import GwPaper.SpD1e9_21
import GwPaper.SpD1e9_22
import GwPaper.SpD1e9_23
import GwPaper.SpD1e9_24
import GwPaper.SpD1e9_25
import GwPaper.SpD1e9_26
import GwPaper.SpD1e9_27
import GwPaper.SpD1e9_28
import GwPaper.SpD1e9_29
import GwPaper.SpD1e9_30
import GwPaper.SpD1e9_31

/-!
# Sp certificate `1e9`: `S2PhysCertAt (313/10) 1000000000` (D = 31.3)

Generated certificate data (K = 96 checkpoints, M = 512 bins,
4989 edges in 32 chunks). Certified bound: `E₀[samples] ≥ 1.006397e+09`
(margin +0.640 % over Cmax = 1000000000); LP primal 1.031614e+09.

Proof plans: `spCheck_1e9` from `spHead_1e9`, `spBins_1e9_nn`, `spSuf_1e9_kk` (`decide +kernel` each), joined by
`SpSplit.spCheckBins_chunks` and Sd's `sdSufFrom_blocks`; `sp_valid_1e9`, `sp_cert_1e9` by assembly from the chunk
theorems and `spCheck_sound` (sorry only through those packages).
-/

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

/-- The certificate `1e9` in natural-number form. -/
def spCert1e9 : SpCert where
  Dn := 313
  Dd := 10
  Cn := 1000000000
  mbs := [27455701, 31346114, 35787790, 40858842, 46648451, 53258435, 60805039, 69420981, 79257783, 90488438, 103310452, 117949318, 134662479, 153743859, 175529029, 200401110, 228797510, 246753771, 264710031, 282666291, 300622552, 318578812, 336535072, 354491333, 372447593, 390403853, 408360114, 426316374, 444272634, 462228894, 480185155, 498141415, 516097675, 534053936, 552010196, 569966456, 587922717, 605878977, 623835237, 641791498, 659747758, 677704018, 695660278, 713616539, 731572799, 749529059, 767485320, 785441580, 803397840, 821354101, 839310361, 857266621, 875222882, 893179142, 911135402, 929091662, 947047923, 965004183, 982960443, 1000916704, 1018872964, 1036829224, 1054785485, 1072741745, 1090698005, 1108654266, 1126610526, 1144566786, 1162523047, 1180479307, 1198435567, 1216391827, 1234348088, 1252304348, 1270260608, 1288216869, 1306173129, 1324129389, 1342085650, 1360041910, 1377998170, 1395954431, 1413910691, 1431866951, 1449823211, 1467779472, 1485735732, 1503691992, 1521648253, 1539604513, 1557560773, 1575517034, 1593473294, 1611429554, 1629385815, 1647342075]
  M := 512
  wCap := 1073741824
  wDen := 549755813888
  bins := [spD1e9_00, spD1e9_01, spD1e9_02, spD1e9_03, spD1e9_04, spD1e9_05, spD1e9_06, spD1e9_07, spD1e9_08, spD1e9_09, spD1e9_10, spD1e9_11, spD1e9_12, spD1e9_13, spD1e9_14, spD1e9_15, spD1e9_16, spD1e9_17, spD1e9_18, spD1e9_19, spD1e9_20, spD1e9_21, spD1e9_22, spD1e9_23, spD1e9_24, spD1e9_25, spD1e9_26, spD1e9_27, spD1e9_28, spD1e9_29, spD1e9_30, spD1e9_31].flatten
  nuN := [9295151937219991699456, 1317102773428943847424, 1503733351259308032000, 1716809154555671478272, 1960077264539569094656, 2237815948774834438144, 2554909480913712709632, 2916934809724039200768, 3330258046092119638016, 3802148216120922865664, 4340904217712810524672, 4956001074552927944704, 5658255487493092671488, 6460018131455864471552, 7375388635247981625344, 8420465093564451258368, 9613626418428498673664, 6079108095596537315328, 6079107757045639544832, 6079107757045639544832, 6079108095596537315328, 6079107757045639544832, 6079107757045656322048, 6079108095596520538112, 6079107757045639544832, 6079107757045656322048, 6079108095596520538112, 6079107757045656322048, 6079107757045639544832, 6079107757045656322048, 6079108095596520538112, 6079107757045656322048, 6079107757045622767616, 6079108095596554092544, 6079107757045622767616, 6079107757045656322048, 6079108095596520538112, 6079107757045656322048, 6079107757045622767616, 6079108095596554092544, 6079107757045622767616, 6079107757045656322048, 6079107757045656322048, 6079108095596520538112, 6079107757045656322048, 6079107757045622767616, 6079108095596554092544, 2670382764942733210149, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  UN := 29073569326988192674885
  DnegN := 0
  LN := 84637721845274
  LD := 1

theorem spHead_1e9 : sdCheckHead spCert1e9.toSd = true := by
  decide +kernel

theorem spBins_1e9_00 : spCheckBins spCert1e9 (0 + 0 * 16) spD1e9_00 = true := by
  decide +kernel

theorem spBins_1e9_01 : spCheckBins spCert1e9 (0 + 1 * 16) spD1e9_01 = true := by
  decide +kernel

theorem spBins_1e9_02 : spCheckBins spCert1e9 (0 + 2 * 16) spD1e9_02 = true := by
  decide +kernel

theorem spBins_1e9_03 : spCheckBins spCert1e9 (0 + 3 * 16) spD1e9_03 = true := by
  decide +kernel

theorem spBins_1e9_04 : spCheckBins spCert1e9 (0 + 4 * 16) spD1e9_04 = true := by
  decide +kernel

theorem spBins_1e9_05 : spCheckBins spCert1e9 (0 + 5 * 16) spD1e9_05 = true := by
  decide +kernel

theorem spBins_1e9_06 : spCheckBins spCert1e9 (0 + 6 * 16) spD1e9_06 = true := by
  decide +kernel

theorem spBins_1e9_07 : spCheckBins spCert1e9 (0 + 7 * 16) spD1e9_07 = true := by
  decide +kernel

theorem spBins_1e9_08 : spCheckBins spCert1e9 (0 + 8 * 16) spD1e9_08 = true := by
  decide +kernel

theorem spBins_1e9_09 : spCheckBins spCert1e9 (0 + 9 * 16) spD1e9_09 = true := by
  decide +kernel

theorem spBins_1e9_10 : spCheckBins spCert1e9 (0 + 10 * 16) spD1e9_10 = true := by
  decide +kernel

theorem spBins_1e9_11 : spCheckBins spCert1e9 (0 + 11 * 16) spD1e9_11 = true := by
  decide +kernel

theorem spBins_1e9_12 : spCheckBins spCert1e9 (0 + 12 * 16) spD1e9_12 = true := by
  decide +kernel

theorem spBins_1e9_13 : spCheckBins spCert1e9 (0 + 13 * 16) spD1e9_13 = true := by
  decide +kernel

theorem spBins_1e9_14 : spCheckBins spCert1e9 (0 + 14 * 16) spD1e9_14 = true := by
  decide +kernel

theorem spBins_1e9_15 : spCheckBins spCert1e9 (0 + 15 * 16) spD1e9_15 = true := by
  decide +kernel

theorem spBins_1e9_16 : spCheckBins spCert1e9 (0 + 16 * 16) spD1e9_16 = true := by
  decide +kernel

theorem spBins_1e9_17 : spCheckBins spCert1e9 (0 + 17 * 16) spD1e9_17 = true := by
  decide +kernel

theorem spBins_1e9_18 : spCheckBins spCert1e9 (0 + 18 * 16) spD1e9_18 = true := by
  decide +kernel

theorem spBins_1e9_19 : spCheckBins spCert1e9 (0 + 19 * 16) spD1e9_19 = true := by
  decide +kernel

theorem spBins_1e9_20 : spCheckBins spCert1e9 (0 + 20 * 16) spD1e9_20 = true := by
  decide +kernel

theorem spBins_1e9_21 : spCheckBins spCert1e9 (0 + 21 * 16) spD1e9_21 = true := by
  decide +kernel

theorem spBins_1e9_22 : spCheckBins spCert1e9 (0 + 22 * 16) spD1e9_22 = true := by
  decide +kernel

theorem spBins_1e9_23 : spCheckBins spCert1e9 (0 + 23 * 16) spD1e9_23 = true := by
  decide +kernel

theorem spBins_1e9_24 : spCheckBins spCert1e9 (0 + 24 * 16) spD1e9_24 = true := by
  decide +kernel

theorem spBins_1e9_25 : spCheckBins spCert1e9 (0 + 25 * 16) spD1e9_25 = true := by
  decide +kernel

theorem spBins_1e9_26 : spCheckBins spCert1e9 (0 + 26 * 16) spD1e9_26 = true := by
  decide +kernel

theorem spBins_1e9_27 : spCheckBins spCert1e9 (0 + 27 * 16) spD1e9_27 = true := by
  decide +kernel

theorem spBins_1e9_28 : spCheckBins spCert1e9 (0 + 28 * 16) spD1e9_28 = true := by
  decide +kernel

theorem spBins_1e9_29 : spCheckBins spCert1e9 (0 + 29 * 16) spD1e9_29 = true := by
  decide +kernel

theorem spBins_1e9_30 : spCheckBins spCert1e9 (0 + 30 * 16) spD1e9_30 = true := by
  decide +kernel

theorem spBins_1e9_31 : spCheckBins spCert1e9 (0 + 31 * 16) spD1e9_31 = true := by
  decide +kernel

theorem spSuf_1e9_00 : sdSufFrom spCert1e9.toSd (0 + 0 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e9_01 : sdSufFrom spCert1e9.toSd (0 + 1 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e9_02 : sdSufFrom spCert1e9.toSd (0 + 2 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e9_03 : sdSufFrom spCert1e9.toSd (0 + 3 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e9_04 : sdSufFrom spCert1e9.toSd (0 + 4 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e9_05 : sdSufFrom spCert1e9.toSd (0 + 5 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e9_06 : sdSufFrom spCert1e9.toSd (0 + 6 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e9_07 : sdSufFrom spCert1e9.toSd (0 + 7 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e9_08 : sdSufFrom spCert1e9.toSd (0 + 8 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e9_09 : sdSufFrom spCert1e9.toSd (0 + 9 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e9_10 : sdSufFrom spCert1e9.toSd (0 + 10 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e9_11 : sdSufFrom spCert1e9.toSd (0 + 11 * 8) 8 = true := by
  decide +kernel

theorem spCheck_1e9 : spCheck spCert1e9 = true := by
  have hb : spCheckBins spCert1e9 0 spCert1e9.bins = true := by
    apply spCheckBins_chunks spCert1e9 [spD1e9_00, spD1e9_01, spD1e9_02, spD1e9_03, spD1e9_04, spD1e9_05, spD1e9_06, spD1e9_07, spD1e9_08, spD1e9_09, spD1e9_10, spD1e9_11, spD1e9_12, spD1e9_13, spD1e9_14, spD1e9_15, spD1e9_16, spD1e9_17, spD1e9_18, spD1e9_19, spD1e9_20, spD1e9_21, spD1e9_22, spD1e9_23, spD1e9_24, spD1e9_25, spD1e9_26, spD1e9_27, spD1e9_28, spD1e9_29, spD1e9_30, spD1e9_31] 0 16
    · decide +kernel
    · intro k hk
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      · exact spBins_1e9_00
      · exact spBins_1e9_01
      · exact spBins_1e9_02
      · exact spBins_1e9_03
      · exact spBins_1e9_04
      · exact spBins_1e9_05
      · exact spBins_1e9_06
      · exact spBins_1e9_07
      · exact spBins_1e9_08
      · exact spBins_1e9_09
      · exact spBins_1e9_10
      · exact spBins_1e9_11
      · exact spBins_1e9_12
      · exact spBins_1e9_13
      · exact spBins_1e9_14
      · exact spBins_1e9_15
      · exact spBins_1e9_16
      · exact spBins_1e9_17
      · exact spBins_1e9_18
      · exact spBins_1e9_19
      · exact spBins_1e9_20
      · exact spBins_1e9_21
      · exact spBins_1e9_22
      · exact spBins_1e9_23
      · exact spBins_1e9_24
      · exact spBins_1e9_25
      · exact spBins_1e9_26
      · exact spBins_1e9_27
      · exact spBins_1e9_28
      · exact spBins_1e9_29
      · exact spBins_1e9_30
      · exact spBins_1e9_31
  have hs : sdCheckSuffix spCert1e9.toSd = true := by
    show sdSufFrom spCert1e9.toSd 0 (12 * 8) = true
    apply sdSufFrom_blocks
    intro k hk
    interval_cases k
    · exact spSuf_1e9_00
    · exact spSuf_1e9_01
    · exact spSuf_1e9_02
    · exact spSuf_1e9_03
    · exact spSuf_1e9_04
    · exact spSuf_1e9_05
    · exact spSuf_1e9_06
    · exact spSuf_1e9_07
    · exact spSuf_1e9_08
    · exact spSuf_1e9_09
    · exact spSuf_1e9_10
    · exact spSuf_1e9_11
  simp only [spCheck, spHead_1e9, hb, hs, Bool.and_self]

set_option linter.unusedSimpArgs false in
theorem sp_valid_1e9 : ∀ r ∈ spCert1e9.edges, EdgePhysValid r.toEdgePhysQ := by
  intro r hr
  simp only [SpCert.edges, spCert1e9, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.flatten_append, List.mem_append, or_assoc] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [sp_ok_1e9_00 r h, sp_ok_1e9_01 r h, sp_ok_1e9_02 r h, sp_ok_1e9_03 r h, sp_ok_1e9_04 r h, sp_ok_1e9_05 r h, sp_ok_1e9_06 r h, sp_ok_1e9_07 r h, sp_ok_1e9_08 r h, sp_ok_1e9_09 r h, sp_ok_1e9_10 r h, sp_ok_1e9_11 r h, sp_ok_1e9_12 r h, sp_ok_1e9_13 r h, sp_ok_1e9_14 r h, sp_ok_1e9_15 r h, sp_ok_1e9_16 r h, sp_ok_1e9_17 r h, sp_ok_1e9_18 r h, sp_ok_1e9_19 r h, sp_ok_1e9_20 r h, sp_ok_1e9_21 r h, sp_ok_1e9_22 r h, sp_ok_1e9_23 r h, sp_ok_1e9_24 r h, sp_ok_1e9_25 r h, sp_ok_1e9_26 r h, sp_ok_1e9_27 r h, sp_ok_1e9_28 r h, sp_ok_1e9_29 r h, sp_ok_1e9_30 r h, sp_ok_1e9_31 r h]

theorem sp_cert_1e9 : S2PhysCertAt (313 / 10) 1000000000 := by
  have h := spCheck_sound spCert1e9 spCheck_1e9 sp_valid_1e9
  have hDn : spCert1e9.Dn = 313 := rfl
  have hDd : spCert1e9.Dd = 10 := rfl
  have hCn : spCert1e9.Cn = 1000000000 := rfl
  rw [hDn, hDd, hCn] at h
  norm_num at h ⊢
  exact h

end GwPaper.Sp
