-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdSound
import GwPaper.SdSplit
import GwPaper.SdDKnee_00
import GwPaper.SdDKnee_01
import GwPaper.SdDKnee_02
import GwPaper.SdDKnee_03
import GwPaper.SdDKnee_04
import GwPaper.SdDKnee_05
import GwPaper.SdDKnee_06
import GwPaper.SdDKnee_07
import GwPaper.SdDKnee_08
import GwPaper.SdDKnee_09
import GwPaper.SdDKnee_10
import GwPaper.SdDKnee_11
import GwPaper.SdDKnee_12
import GwPaper.SdDKnee_13
import GwPaper.SdDKnee_14
import GwPaper.SdDKnee_15
import GwPaper.SdDKnee_16
import GwPaper.SdDKnee_17
import GwPaper.SdDKnee_18
import GwPaper.SdDKnee_19
import GwPaper.SdDKnee_20
import GwPaper.SdDKnee_21
import GwPaper.SdDKnee_22
import GwPaper.SdDKnee_23
import GwPaper.SdDKnee_24
import GwPaper.SdDKnee_25
import GwPaper.SdDKnee_26
import GwPaper.SdDKnee_27
import GwPaper.SdDKnee_28
import GwPaper.SdDKnee_29
import GwPaper.SdDKnee_30
import GwPaper.SdDKnee_31

/-!
# Sd certificate `Knee`: `S2CertAt (14237/100) 28800000000` (D = 142.37)

Generated rational data of the dual certificate `Knee` (K = 96 checkpoints, M = 1024 bins,
9872 edges in 32 chunks). Certified bound: `E₀[samples] ≥ 2.931820e+10`
(margin +1.799 % over Cmax = 28800000000); LP primal 2.945048e+10.

Proof plans:
* `sdCheck_Knee`: PROVED: `sdHead_Knee`, `sdBins_Knee_nn` (one per data chunk), `sdSuf_Knee_kk` (blocks of suffix cuts)
  by `decide +kernel` each (one run over all edges exceeds 6 GB), joined by `SdSplit`.
* `sd_valid_Knee`, `sd_cert_Knee`: PROVED by assembly from the chunk theorems `sd_ok_Knee_nn` and `sdCheck_sound`
  (they carry `sorry` only through those packages).
-/

namespace GwPaper.Sg

/-- The certificate `Knee` in natural-number form. -/
def sdCertKnee : SdCert where
  Dn := 14237
  Dd := 100
  Cn := 28800000000
  mbs := [568042507, 648532892, 740428590, 845345708, 965129352, 1101886079, 1258020935, 1436279760, 1639797472, 1872153200, 2137433229, 2440302860, 2786088457, 3180871120, 3631593626, 4146182530, 4733687559, 5105192152, 5476696745, 5848201339, 6219705932, 6591210525, 6962715118, 7334219711, 7705724305, 8077228898, 8448733491, 8820238084, 9191742678, 9563247271, 9934751864, 10306256457, 10677761051, 11049265644, 11420770237, 11792274830, 12163779423, 12535284017, 12906788610, 13278293203, 13649797796, 14021302390, 14392806983, 14764311576, 15135816169, 15507320762, 15878825356, 16250329949, 16621834542, 16993339135, 17364843729, 17736348322, 18107852915, 18479357508, 18850862102, 19222366695, 19593871288, 19965375881, 20336880474, 20708385068, 21079889661, 21451394254, 21822898847, 22194403441, 22565908034, 22937412627, 23308917220, 23680421813, 24051926407, 24423431000, 24794935593, 25166440186, 25537944780, 25909449373, 26280953966, 26652458559, 27023963153, 27395467746, 27766972339, 28138476932, 28509981525, 28881486119, 29252990712, 29624495305, 29995999898, 30367504492, 30739009085, 31110513678, 31482018271, 31853522865, 32225027458, 32596532051, 32968036644, 33339541237, 33711045831, 34082550424]
  M := 1024
  wCap := 1073741824
  wDen := 1099511627776
  bins := [sdDKnee_00, sdDKnee_01, sdDKnee_02, sdDKnee_03, sdDKnee_04, sdDKnee_05, sdDKnee_06, sdDKnee_07, sdDKnee_08, sdDKnee_09, sdDKnee_10, sdDKnee_11, sdDKnee_12, sdDKnee_13, sdDKnee_14, sdDKnee_15, sdDKnee_16, sdDKnee_17, sdDKnee_18, sdDKnee_19, sdDKnee_20, sdDKnee_21, sdDKnee_22, sdDKnee_23, sdDKnee_24, sdDKnee_25, sdDKnee_26, sdDKnee_27, sdDKnee_28, sdDKnee_29, sdDKnee_30, sdDKnee_31].flatten
  nuN := [14259407144942873608192, 2020526909209282871296, 2306831190452992999424, 2633704139391129092096, 3006894251843185016832, 3432964656820660469760, 3919408237561746817024, 4474779847512576491520, 5108846399438953906176, 5832758793897091530752, 6659248021615488794624, 7602848954167458791424, 8680156065292728926208, 9910115275020735348736, 11314357012446188666880, 12917576772834564243456, 14747969218811422310400, 9325772600681959522304, 9325772600681976299520, 9325772625784667635712, 9325772600681976299520, 9325772600681976299520, 9325772600681942745088, 9325772600681976299520, 9325772625784684412928, 9325772600681942745088, 9325772600681976299520, 9325772600681976299520, 9325772625784684412928, 9325772600681942745088, 9325772600681976299520, 9325772600681976299520, 9325772625784650858496, 9325772600681976299520, 9325772600681976299520, 9325772600681976299520, 9325772600681976299520, 9325772625784650858496, 9325772600681976299520, 9325772600681976299520, 9325772600681976299520, 9325772625784650858496, 9325772600681976299520, 9325772600681976299520, 9325772600681909190656, 9325772600681976299520, 9325772625784717967360, 9325772600681976299520, 9325772600681909190656, 9325772600681976299520, 9325772625784717967360, 9325772600681976299520, 9325772600681909190656, 9325772600681976299520, 9325772625784717967360, 9325772600681909190656, 9325772600681976299520, 9325772600681976299520, 9325772600681976299520, 9325772625784650858496, 9325772600681976299520, 2632862120820905738053, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  UN := 37601515540043132581057
  DnegN := 0
  LN := 6275677862671
  LD := 1

theorem sdHead_Knee : sdCheckHead sdCertKnee = true := by
  decide +kernel

theorem sdBins_Knee_00 : sdCheckBins sdCertKnee (0 + 0 * 32) sdDKnee_00 = true := by
  decide +kernel

theorem sdBins_Knee_01 : sdCheckBins sdCertKnee (0 + 1 * 32) sdDKnee_01 = true := by
  decide +kernel

theorem sdBins_Knee_02 : sdCheckBins sdCertKnee (0 + 2 * 32) sdDKnee_02 = true := by
  decide +kernel

theorem sdBins_Knee_03 : sdCheckBins sdCertKnee (0 + 3 * 32) sdDKnee_03 = true := by
  decide +kernel

theorem sdBins_Knee_04 : sdCheckBins sdCertKnee (0 + 4 * 32) sdDKnee_04 = true := by
  decide +kernel

theorem sdBins_Knee_05 : sdCheckBins sdCertKnee (0 + 5 * 32) sdDKnee_05 = true := by
  decide +kernel

theorem sdBins_Knee_06 : sdCheckBins sdCertKnee (0 + 6 * 32) sdDKnee_06 = true := by
  decide +kernel

theorem sdBins_Knee_07 : sdCheckBins sdCertKnee (0 + 7 * 32) sdDKnee_07 = true := by
  decide +kernel

theorem sdBins_Knee_08 : sdCheckBins sdCertKnee (0 + 8 * 32) sdDKnee_08 = true := by
  decide +kernel

theorem sdBins_Knee_09 : sdCheckBins sdCertKnee (0 + 9 * 32) sdDKnee_09 = true := by
  decide +kernel

theorem sdBins_Knee_10 : sdCheckBins sdCertKnee (0 + 10 * 32) sdDKnee_10 = true := by
  decide +kernel

theorem sdBins_Knee_11 : sdCheckBins sdCertKnee (0 + 11 * 32) sdDKnee_11 = true := by
  decide +kernel

theorem sdBins_Knee_12 : sdCheckBins sdCertKnee (0 + 12 * 32) sdDKnee_12 = true := by
  decide +kernel

theorem sdBins_Knee_13 : sdCheckBins sdCertKnee (0 + 13 * 32) sdDKnee_13 = true := by
  decide +kernel

theorem sdBins_Knee_14 : sdCheckBins sdCertKnee (0 + 14 * 32) sdDKnee_14 = true := by
  decide +kernel

theorem sdBins_Knee_15 : sdCheckBins sdCertKnee (0 + 15 * 32) sdDKnee_15 = true := by
  decide +kernel

theorem sdBins_Knee_16 : sdCheckBins sdCertKnee (0 + 16 * 32) sdDKnee_16 = true := by
  decide +kernel

theorem sdBins_Knee_17 : sdCheckBins sdCertKnee (0 + 17 * 32) sdDKnee_17 = true := by
  decide +kernel

theorem sdBins_Knee_18 : sdCheckBins sdCertKnee (0 + 18 * 32) sdDKnee_18 = true := by
  decide +kernel

theorem sdBins_Knee_19 : sdCheckBins sdCertKnee (0 + 19 * 32) sdDKnee_19 = true := by
  decide +kernel

theorem sdBins_Knee_20 : sdCheckBins sdCertKnee (0 + 20 * 32) sdDKnee_20 = true := by
  decide +kernel

theorem sdBins_Knee_21 : sdCheckBins sdCertKnee (0 + 21 * 32) sdDKnee_21 = true := by
  decide +kernel

theorem sdBins_Knee_22 : sdCheckBins sdCertKnee (0 + 22 * 32) sdDKnee_22 = true := by
  decide +kernel

theorem sdBins_Knee_23 : sdCheckBins sdCertKnee (0 + 23 * 32) sdDKnee_23 = true := by
  decide +kernel

theorem sdBins_Knee_24 : sdCheckBins sdCertKnee (0 + 24 * 32) sdDKnee_24 = true := by
  decide +kernel

theorem sdBins_Knee_25 : sdCheckBins sdCertKnee (0 + 25 * 32) sdDKnee_25 = true := by
  decide +kernel

theorem sdBins_Knee_26 : sdCheckBins sdCertKnee (0 + 26 * 32) sdDKnee_26 = true := by
  decide +kernel

theorem sdBins_Knee_27 : sdCheckBins sdCertKnee (0 + 27 * 32) sdDKnee_27 = true := by
  decide +kernel

theorem sdBins_Knee_28 : sdCheckBins sdCertKnee (0 + 28 * 32) sdDKnee_28 = true := by
  decide +kernel

theorem sdBins_Knee_29 : sdCheckBins sdCertKnee (0 + 29 * 32) sdDKnee_29 = true := by
  decide +kernel

theorem sdBins_Knee_30 : sdCheckBins sdCertKnee (0 + 30 * 32) sdDKnee_30 = true := by
  decide +kernel

theorem sdBins_Knee_31 : sdCheckBins sdCertKnee (0 + 31 * 32) sdDKnee_31 = true := by
  decide +kernel

theorem sdSuf_Knee_00 : sdSufFrom sdCertKnee (0 + 0 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_Knee_01 : sdSufFrom sdCertKnee (0 + 1 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_Knee_02 : sdSufFrom sdCertKnee (0 + 2 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_Knee_03 : sdSufFrom sdCertKnee (0 + 3 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_Knee_04 : sdSufFrom sdCertKnee (0 + 4 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_Knee_05 : sdSufFrom sdCertKnee (0 + 5 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_Knee_06 : sdSufFrom sdCertKnee (0 + 6 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_Knee_07 : sdSufFrom sdCertKnee (0 + 7 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_Knee_08 : sdSufFrom sdCertKnee (0 + 8 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_Knee_09 : sdSufFrom sdCertKnee (0 + 9 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_Knee_10 : sdSufFrom sdCertKnee (0 + 10 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_Knee_11 : sdSufFrom sdCertKnee (0 + 11 * 8) 8 = true := by
  decide +kernel

theorem sdCheck_Knee : sdCheck sdCertKnee = true := by
  have hb : sdCheckBins sdCertKnee 0 sdCertKnee.bins = true := by
    apply sdCheckBins_chunks sdCertKnee [sdDKnee_00, sdDKnee_01, sdDKnee_02, sdDKnee_03, sdDKnee_04, sdDKnee_05, sdDKnee_06, sdDKnee_07, sdDKnee_08, sdDKnee_09, sdDKnee_10, sdDKnee_11, sdDKnee_12, sdDKnee_13, sdDKnee_14, sdDKnee_15, sdDKnee_16, sdDKnee_17, sdDKnee_18, sdDKnee_19, sdDKnee_20, sdDKnee_21, sdDKnee_22, sdDKnee_23, sdDKnee_24, sdDKnee_25, sdDKnee_26, sdDKnee_27, sdDKnee_28, sdDKnee_29, sdDKnee_30, sdDKnee_31] 0 32
    · decide +kernel
    · intro k hk
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      · exact sdBins_Knee_00
      · exact sdBins_Knee_01
      · exact sdBins_Knee_02
      · exact sdBins_Knee_03
      · exact sdBins_Knee_04
      · exact sdBins_Knee_05
      · exact sdBins_Knee_06
      · exact sdBins_Knee_07
      · exact sdBins_Knee_08
      · exact sdBins_Knee_09
      · exact sdBins_Knee_10
      · exact sdBins_Knee_11
      · exact sdBins_Knee_12
      · exact sdBins_Knee_13
      · exact sdBins_Knee_14
      · exact sdBins_Knee_15
      · exact sdBins_Knee_16
      · exact sdBins_Knee_17
      · exact sdBins_Knee_18
      · exact sdBins_Knee_19
      · exact sdBins_Knee_20
      · exact sdBins_Knee_21
      · exact sdBins_Knee_22
      · exact sdBins_Knee_23
      · exact sdBins_Knee_24
      · exact sdBins_Knee_25
      · exact sdBins_Knee_26
      · exact sdBins_Knee_27
      · exact sdBins_Knee_28
      · exact sdBins_Knee_29
      · exact sdBins_Knee_30
      · exact sdBins_Knee_31
  have hs : sdCheckSuffix sdCertKnee = true := by
    show sdSufFrom sdCertKnee 0 (12 * 8) = true
    apply sdSufFrom_blocks
    intro k hk
    interval_cases k
    · exact sdSuf_Knee_00
    · exact sdSuf_Knee_01
    · exact sdSuf_Knee_02
    · exact sdSuf_Knee_03
    · exact sdSuf_Knee_04
    · exact sdSuf_Knee_05
    · exact sdSuf_Knee_06
    · exact sdSuf_Knee_07
    · exact sdSuf_Knee_08
    · exact sdSuf_Knee_09
    · exact sdSuf_Knee_10
    · exact sdSuf_Knee_11
  simp only [sdCheck, sdHead_Knee, hb, hs, Bool.and_self]

theorem sd_valid_Knee : ∀ r ∈ sdCertKnee.edges, EdgeValid r.toEdgeQ := by
  intro r hr
  simp only [SdCert.edges, sdCertKnee, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.flatten_append, List.mem_append, or_assoc] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [sd_ok_Knee_00 r h, sd_ok_Knee_01 r h, sd_ok_Knee_02 r h, sd_ok_Knee_03 r h, sd_ok_Knee_04 r h, sd_ok_Knee_05 r h, sd_ok_Knee_06 r h, sd_ok_Knee_07 r h, sd_ok_Knee_08 r h, sd_ok_Knee_09 r h, sd_ok_Knee_10 r h, sd_ok_Knee_11 r h, sd_ok_Knee_12 r h, sd_ok_Knee_13 r h, sd_ok_Knee_14 r h, sd_ok_Knee_15 r h, sd_ok_Knee_16 r h, sd_ok_Knee_17 r h, sd_ok_Knee_18 r h, sd_ok_Knee_19 r h, sd_ok_Knee_20 r h, sd_ok_Knee_21 r h, sd_ok_Knee_22 r h, sd_ok_Knee_23 r h, sd_ok_Knee_24 r h, sd_ok_Knee_25 r h, sd_ok_Knee_26 r h, sd_ok_Knee_27 r h, sd_ok_Knee_28 r h, sd_ok_Knee_29 r h, sd_ok_Knee_30 r h, sd_ok_Knee_31 r h]

theorem sd_cert_Knee : S2CertAt (14237 / 100) 28800000000 := by
  have h := sdCheck_sound sdCertKnee sdCheck_Knee sd_valid_Knee
  have hDn : sdCertKnee.Dn = 14237 := rfl
  have hDd : sdCertKnee.Dd = 100 := rfl
  have hCn : sdCertKnee.Cn = 28800000000 := rfl
  rw [hDn, hDd, hCn] at h
  norm_num at h ⊢
  exact h

end GwPaper.Sg
