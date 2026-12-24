-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdSound
import GwPaper.SdSplit
import GwPaper.SdD1e9_00
import GwPaper.SdD1e9_01
import GwPaper.SdD1e9_02
import GwPaper.SdD1e9_03
import GwPaper.SdD1e9_04
import GwPaper.SdD1e9_05
import GwPaper.SdD1e9_06
import GwPaper.SdD1e9_07
import GwPaper.SdD1e9_08
import GwPaper.SdD1e9_09
import GwPaper.SdD1e9_10
import GwPaper.SdD1e9_11
import GwPaper.SdD1e9_12
import GwPaper.SdD1e9_13
import GwPaper.SdD1e9_14
import GwPaper.SdD1e9_15

/-!
# Sd certificate `1e9`: `S2CertAt (147/5) 1000000000` (D = 29.4)

Generated rational data of the dual certificate `1e9` (K = 96 checkpoints, M = 128 bins,
1183 edges in 16 chunks). Certified bound: `E₀[samples] ≥ 1.020246e+09`
(margin +2.025 % over Cmax = 1000000000); LP primal 1.020253e+09.

Proof plans:
* `sdCheck_1e9`: PROVED: `sdHead_1e9`, `sdBins_1e9_nn` (one per data chunk), `sdSuf_1e9_kk` (blocks of suffix cuts)
  by `decide +kernel` each (one run over all edges exceeds 6 GB), joined by `SdSplit`.
* `sd_valid_1e9`, `sd_cert_1e9`: PROVED by assembly from the chunk theorems `sd_ok_1e9_nn` and `sdCheck_sound`
  (they carry `sorry` only through those packages).
-/

namespace GwPaper.Sg

/-- The certificate `1e9` in natural-number form. -/
def sdCert1e9 : SdCert where
  Dn := 147
  Dd := 5
  Cn := 1000000000
  mbs := [24223591, 27656021, 31574819, 36048902, 41156953, 46988804, 53647015, 61248680, 69927484, 79836056, 91148651, 104064217, 118809889, 135644992, 154865592, 176809708, 201863259, 217705692, 233548125, 249390558, 265232991, 281075424, 296917857, 312760290, 328602723, 344445156, 360287589, 376130022, 391972455, 407814888, 423657321, 439499754, 455342186, 471184619, 487027052, 502869485, 518711918, 534554351, 550396784, 566239217, 582081650, 597924083, 613766516, 629608949, 645451382, 661293815, 677136248, 692978681, 708821114, 724663547, 740505980, 756348413, 772190846, 788033279, 803875712, 819718145, 835560578, 851403011, 867245444, 883087877, 898930310, 914772743, 930615176, 946457609, 962300042, 978142475, 993984908, 1009827341, 1025669774, 1041512207, 1057354640, 1073197073, 1089039506, 1104881938, 1120724371, 1136566804, 1152409237, 1168251670, 1184094103, 1199936536, 1215778969, 1231621402, 1247463835, 1263306268, 1279148701, 1294991134, 1310833567, 1326676000, 1342518433, 1358360866, 1374203299, 1390045732, 1405888165, 1421730598, 1437573031, 1453415464]
  M := 128
  wCap := 1073741824
  wDen := 137438953472
  bins := [sdD1e9_00, sdD1e9_01, sdD1e9_02, sdD1e9_03, sdD1e9_04, sdD1e9_05, sdD1e9_06, sdD1e9_07, sdD1e9_08, sdD1e9_09, sdD1e9_10, sdD1e9_11, sdD1e9_12, sdD1e9_13, sdD1e9_14, sdD1e9_15].flatten
  nuN := [1995404610484255574518, 282744482388790987016, 322198867327553477531, 369159958699223788629, 420772812551803760845, 480395427122157660473, 548466369568194082876, 626182854200443662037, 714911571910351669348, 816213013088412035874, 931868614888050443272, 1063912444989950350504, 1214666396247344074424, 1386782092584890328429, 1583286054844708744506, 1807634145303256817403, 2063772096134323300284, 1305011450726246248901, 1305011466188610007113, 1305011460432780490120, 1305011457878711130819, 1305011459513562659966, 1305011458515951095433, 1305011457883348644383, 1305011439401469142957, 1305011458861552502207, 1305011456907560517227, 1305011464443114164339, 1305011455625298808338, 1305011455528146402036, 1305011455578628152540, 1305011455590875585357, 1305011373346944572113, 1305011456677101484892, 1305011455336253481914, 1305011456343754085331, 1305011456677991568017, 1305011456476794338725, 1305011457709559631117, 1305011456864364009434, 1305011455597596022825, 1305011455398842316528, 1305011456895640690309, 1305011454015695248622, 1305011455430286563843, 1305011455713290172781, 1305011455912145272638, 1305011451847751008796, 1305011457960082313530, 1305011457070982130864, 1305011454100894555500, 1305011418595661888944, 1193779770162527453290, 13856657479722202279, 61029001225693911738, 5163605366031967826, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  UN := 5809144069242884892664
  DnegN := 0
  LN := 20593608647853
  LD := 1

theorem sdHead_1e9 : sdCheckHead sdCert1e9 = true := by
  decide +kernel

theorem sdBins_1e9_00 : sdCheckBins sdCert1e9 (0 + 0 * 8) sdD1e9_00 = true := by
  decide +kernel

theorem sdBins_1e9_01 : sdCheckBins sdCert1e9 (0 + 1 * 8) sdD1e9_01 = true := by
  decide +kernel

theorem sdBins_1e9_02 : sdCheckBins sdCert1e9 (0 + 2 * 8) sdD1e9_02 = true := by
  decide +kernel

theorem sdBins_1e9_03 : sdCheckBins sdCert1e9 (0 + 3 * 8) sdD1e9_03 = true := by
  decide +kernel

theorem sdBins_1e9_04 : sdCheckBins sdCert1e9 (0 + 4 * 8) sdD1e9_04 = true := by
  decide +kernel

theorem sdBins_1e9_05 : sdCheckBins sdCert1e9 (0 + 5 * 8) sdD1e9_05 = true := by
  decide +kernel

theorem sdBins_1e9_06 : sdCheckBins sdCert1e9 (0 + 6 * 8) sdD1e9_06 = true := by
  decide +kernel

theorem sdBins_1e9_07 : sdCheckBins sdCert1e9 (0 + 7 * 8) sdD1e9_07 = true := by
  decide +kernel

theorem sdBins_1e9_08 : sdCheckBins sdCert1e9 (0 + 8 * 8) sdD1e9_08 = true := by
  decide +kernel

theorem sdBins_1e9_09 : sdCheckBins sdCert1e9 (0 + 9 * 8) sdD1e9_09 = true := by
  decide +kernel

theorem sdBins_1e9_10 : sdCheckBins sdCert1e9 (0 + 10 * 8) sdD1e9_10 = true := by
  decide +kernel

theorem sdBins_1e9_11 : sdCheckBins sdCert1e9 (0 + 11 * 8) sdD1e9_11 = true := by
  decide +kernel

theorem sdBins_1e9_12 : sdCheckBins sdCert1e9 (0 + 12 * 8) sdD1e9_12 = true := by
  decide +kernel

theorem sdBins_1e9_13 : sdCheckBins sdCert1e9 (0 + 13 * 8) sdD1e9_13 = true := by
  decide +kernel

theorem sdBins_1e9_14 : sdCheckBins sdCert1e9 (0 + 14 * 8) sdD1e9_14 = true := by
  decide +kernel

theorem sdBins_1e9_15 : sdCheckBins sdCert1e9 (0 + 15 * 8) sdD1e9_15 = true := by
  decide +kernel

theorem sdSuf_1e9_00 : sdSufFrom sdCert1e9 (0 + 0 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e9_01 : sdSufFrom sdCert1e9 (0 + 1 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e9_02 : sdSufFrom sdCert1e9 (0 + 2 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e9_03 : sdSufFrom sdCert1e9 (0 + 3 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e9_04 : sdSufFrom sdCert1e9 (0 + 4 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e9_05 : sdSufFrom sdCert1e9 (0 + 5 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e9_06 : sdSufFrom sdCert1e9 (0 + 6 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e9_07 : sdSufFrom sdCert1e9 (0 + 7 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e9_08 : sdSufFrom sdCert1e9 (0 + 8 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e9_09 : sdSufFrom sdCert1e9 (0 + 9 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e9_10 : sdSufFrom sdCert1e9 (0 + 10 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e9_11 : sdSufFrom sdCert1e9 (0 + 11 * 8) 8 = true := by
  decide +kernel

theorem sdCheck_1e9 : sdCheck sdCert1e9 = true := by
  have hb : sdCheckBins sdCert1e9 0 sdCert1e9.bins = true := by
    apply sdCheckBins_chunks sdCert1e9 [sdD1e9_00, sdD1e9_01, sdD1e9_02, sdD1e9_03, sdD1e9_04, sdD1e9_05, sdD1e9_06, sdD1e9_07, sdD1e9_08, sdD1e9_09, sdD1e9_10, sdD1e9_11, sdD1e9_12, sdD1e9_13, sdD1e9_14, sdD1e9_15] 0 8
    · decide +kernel
    · intro k hk
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      · exact sdBins_1e9_00
      · exact sdBins_1e9_01
      · exact sdBins_1e9_02
      · exact sdBins_1e9_03
      · exact sdBins_1e9_04
      · exact sdBins_1e9_05
      · exact sdBins_1e9_06
      · exact sdBins_1e9_07
      · exact sdBins_1e9_08
      · exact sdBins_1e9_09
      · exact sdBins_1e9_10
      · exact sdBins_1e9_11
      · exact sdBins_1e9_12
      · exact sdBins_1e9_13
      · exact sdBins_1e9_14
      · exact sdBins_1e9_15
  have hs : sdCheckSuffix sdCert1e9 = true := by
    show sdSufFrom sdCert1e9 0 (12 * 8) = true
    apply sdSufFrom_blocks
    intro k hk
    interval_cases k
    · exact sdSuf_1e9_00
    · exact sdSuf_1e9_01
    · exact sdSuf_1e9_02
    · exact sdSuf_1e9_03
    · exact sdSuf_1e9_04
    · exact sdSuf_1e9_05
    · exact sdSuf_1e9_06
    · exact sdSuf_1e9_07
    · exact sdSuf_1e9_08
    · exact sdSuf_1e9_09
    · exact sdSuf_1e9_10
    · exact sdSuf_1e9_11
  simp only [sdCheck, sdHead_1e9, hb, hs, Bool.and_self]

theorem sd_valid_1e9 : ∀ r ∈ sdCert1e9.edges, EdgeValid r.toEdgeQ := by
  intro r hr
  simp only [SdCert.edges, sdCert1e9, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.flatten_append, List.mem_append, or_assoc] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [sd_ok_1e9_00 r h, sd_ok_1e9_01 r h, sd_ok_1e9_02 r h, sd_ok_1e9_03 r h, sd_ok_1e9_04 r h, sd_ok_1e9_05 r h, sd_ok_1e9_06 r h, sd_ok_1e9_07 r h, sd_ok_1e9_08 r h, sd_ok_1e9_09 r h, sd_ok_1e9_10 r h, sd_ok_1e9_11 r h, sd_ok_1e9_12 r h, sd_ok_1e9_13 r h, sd_ok_1e9_14 r h, sd_ok_1e9_15 r h]

theorem sd_cert_1e9 : S2CertAt (147 / 5) 1000000000 := by
  have h := sdCheck_sound sdCert1e9 sdCheck_1e9 sd_valid_1e9
  have hDn : sdCert1e9.Dn = 147 := rfl
  have hDd : sdCert1e9.Dd = 5 := rfl
  have hCn : sdCert1e9.Cn = 1000000000 := rfl
  rw [hDn, hDd, hCn] at h
  norm_num at h ⊢
  exact h

end GwPaper.Sg
