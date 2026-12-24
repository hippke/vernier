-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdSound
import GwPaper.SdSplit
import GwPaper.SdD1e8_00
import GwPaper.SdD1e8_01
import GwPaper.SdD1e8_02
import GwPaper.SdD1e8_03
import GwPaper.SdD1e8_04
import GwPaper.SdD1e8_05
import GwPaper.SdD1e8_06
import GwPaper.SdD1e8_07
import GwPaper.SdD1e8_08
import GwPaper.SdD1e8_09
import GwPaper.SdD1e8_10
import GwPaper.SdD1e8_11
import GwPaper.SdD1e8_12
import GwPaper.SdD1e8_13
import GwPaper.SdD1e8_14
import GwPaper.SdD1e8_15

/-!
# Sd certificate `1e8`: `S2CertAt (99/10) 100000000` (D = 9.9)

Generated rational data of the dual certificate `1e8` (K = 96 checkpoints, M = 512 bins,
5200 edges in 16 chunks). Certified bound: `E₀[samples] ≥ 1.033775e+08`
(margin +3.377 % over Cmax = 100000000); LP primal 1.043942e+08.

Proof plans:
* `sdCheck_1e8`: PROVED: `sdHead_1e8`, `sdBins_1e8_nn` (one per data chunk), `sdSuf_1e8_kk` (blocks of suffix cuts)
  by `decide +kernel` each (one run over all edges exceeds 6 GB), joined by `SdSplit`.
* `sd_valid_1e8`, `sd_cert_1e8`: PROVED by assembly from the chunk theorems `sd_ok_1e8_nn` and `sdCheck_sound`
  (they carry `sorry` only through those packages).
-/

namespace GwPaper.Sg

/-- The certificate `1e8` in natural-number form. -/
def sdCert1e8 : SdCert where
  Dn := 99
  Dd := 10
  Cn := 100000000
  mbs := [2746719, 3135923, 3580277, 4087594, 4666797, 5328072, 6083049, 6945003, 7929095, 9052631, 10335369, 11799868, 13471884, 15380820, 17560249, 20048498, 22889326, 24685704, 26482081, 28278459, 30074836, 31871214, 33667591, 35463969, 37260346, 39056724, 40853101, 42649479, 44445856, 46242234, 48038611, 49834989, 51631366, 53427744, 55224121, 57020499, 58816876, 60613254, 62409631, 64206009, 66002386, 67798764, 69595141, 71391519, 73187896, 74984274, 76780651, 78577029, 80373406, 82169784, 83966161, 85762539, 87558916, 89355294, 91151671, 92948049, 94744426, 96540804, 98337181, 100133559, 101929936, 103726314, 105522691, 107319069, 109115446, 110911824, 112708201, 114504579, 116300956, 118097334, 119893711, 121690089, 123486466, 125282844, 127079221, 128875599, 130671976, 132468354, 134264731, 136061109, 137857486, 139653864, 141450241, 143246619, 145042996, 146839374, 148635751, 150432129, 152228506, 154024884, 155821261, 157617639, 159414016, 161210394, 163006771, 164803149]
  M := 512
  wCap := 1073741824
  wDen := 549755813888
  bins := [sdD1e8_00, sdD1e8_01, sdD1e8_02, sdD1e8_03, sdD1e8_04, sdD1e8_05, sdD1e8_06, sdD1e8_07, sdD1e8_08, sdD1e8_09, sdD1e8_10, sdD1e8_11, sdD1e8_12, sdD1e8_13, sdD1e8_14, sdD1e8_15].flatten
  nuN := [8494497195546516652032, 1203651442501211914240, 1374208212354404974592, 1568927448986617380864, 1791241935979664113664, 2045057624382044635136, 2334840225447932854272, 2665677062593627291648, 3043400775310382202880, 3474644985925225938944, 3966992744296359133184, 4529106416921672155136, 5170873039036354658304, 5903571314895256289280, 6740097377413841813504, 7695153436635275722752, 8785538483925737799680, 5555474689308026208256, 5555471596710206111744, 5555474689308034596864, 5555471596710206111744, 5555474689308034596864, 5555471596710206111744, 5555474689308034596864, 5555471596710206111744, 5555474689308017819648, 5555471596710222888960, 5555474689308017819648, 5555471596710206111744, 5555474689308034596864, 5555471596710206111744, 5555474689308017819648, 5555471596710206111744, 5555474689308051374080, 5555471596710206111744, 5555474689308017819648, 5555471596710206111744, 5555474689308051374080, 5555471596710206111744, 5555474689308017819648, 5555471596710206111744, 5555474689308017819648, 5555471596710206111744, 5555474689308051374080, 5555471596710206111744, 5555474689308017819648, 5555471596710206111744, 5555474689308051374080, 5555471596710206111744, 2134910659149207877086, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  UN := 27891760902510327218564
  DnegN := 0
  LN := 773149455363519
  LD := 1

theorem sdHead_1e8 : sdCheckHead sdCert1e8 = true := by
  decide +kernel

theorem sdBins_1e8_00 : sdCheckBins sdCert1e8 (0 + 0 * 32) sdD1e8_00 = true := by
  decide +kernel

theorem sdBins_1e8_01 : sdCheckBins sdCert1e8 (0 + 1 * 32) sdD1e8_01 = true := by
  decide +kernel

theorem sdBins_1e8_02 : sdCheckBins sdCert1e8 (0 + 2 * 32) sdD1e8_02 = true := by
  decide +kernel

theorem sdBins_1e8_03 : sdCheckBins sdCert1e8 (0 + 3 * 32) sdD1e8_03 = true := by
  decide +kernel

theorem sdBins_1e8_04 : sdCheckBins sdCert1e8 (0 + 4 * 32) sdD1e8_04 = true := by
  decide +kernel

theorem sdBins_1e8_05 : sdCheckBins sdCert1e8 (0 + 5 * 32) sdD1e8_05 = true := by
  decide +kernel

theorem sdBins_1e8_06 : sdCheckBins sdCert1e8 (0 + 6 * 32) sdD1e8_06 = true := by
  decide +kernel

theorem sdBins_1e8_07 : sdCheckBins sdCert1e8 (0 + 7 * 32) sdD1e8_07 = true := by
  decide +kernel

theorem sdBins_1e8_08 : sdCheckBins sdCert1e8 (0 + 8 * 32) sdD1e8_08 = true := by
  decide +kernel

theorem sdBins_1e8_09 : sdCheckBins sdCert1e8 (0 + 9 * 32) sdD1e8_09 = true := by
  decide +kernel

theorem sdBins_1e8_10 : sdCheckBins sdCert1e8 (0 + 10 * 32) sdD1e8_10 = true := by
  decide +kernel

theorem sdBins_1e8_11 : sdCheckBins sdCert1e8 (0 + 11 * 32) sdD1e8_11 = true := by
  decide +kernel

theorem sdBins_1e8_12 : sdCheckBins sdCert1e8 (0 + 12 * 32) sdD1e8_12 = true := by
  decide +kernel

theorem sdBins_1e8_13 : sdCheckBins sdCert1e8 (0 + 13 * 32) sdD1e8_13 = true := by
  decide +kernel

theorem sdBins_1e8_14 : sdCheckBins sdCert1e8 (0 + 14 * 32) sdD1e8_14 = true := by
  decide +kernel

theorem sdBins_1e8_15 : sdCheckBins sdCert1e8 (0 + 15 * 32) sdD1e8_15 = true := by
  decide +kernel

theorem sdSuf_1e8_00 : sdSufFrom sdCert1e8 (0 + 0 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e8_01 : sdSufFrom sdCert1e8 (0 + 1 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e8_02 : sdSufFrom sdCert1e8 (0 + 2 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e8_03 : sdSufFrom sdCert1e8 (0 + 3 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e8_04 : sdSufFrom sdCert1e8 (0 + 4 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e8_05 : sdSufFrom sdCert1e8 (0 + 5 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e8_06 : sdSufFrom sdCert1e8 (0 + 6 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e8_07 : sdSufFrom sdCert1e8 (0 + 7 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e8_08 : sdSufFrom sdCert1e8 (0 + 8 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e8_09 : sdSufFrom sdCert1e8 (0 + 9 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e8_10 : sdSufFrom sdCert1e8 (0 + 10 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e8_11 : sdSufFrom sdCert1e8 (0 + 11 * 8) 8 = true := by
  decide +kernel

theorem sdCheck_1e8 : sdCheck sdCert1e8 = true := by
  have hb : sdCheckBins sdCert1e8 0 sdCert1e8.bins = true := by
    apply sdCheckBins_chunks sdCert1e8 [sdD1e8_00, sdD1e8_01, sdD1e8_02, sdD1e8_03, sdD1e8_04, sdD1e8_05, sdD1e8_06, sdD1e8_07, sdD1e8_08, sdD1e8_09, sdD1e8_10, sdD1e8_11, sdD1e8_12, sdD1e8_13, sdD1e8_14, sdD1e8_15] 0 32
    · decide +kernel
    · intro k hk
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      · exact sdBins_1e8_00
      · exact sdBins_1e8_01
      · exact sdBins_1e8_02
      · exact sdBins_1e8_03
      · exact sdBins_1e8_04
      · exact sdBins_1e8_05
      · exact sdBins_1e8_06
      · exact sdBins_1e8_07
      · exact sdBins_1e8_08
      · exact sdBins_1e8_09
      · exact sdBins_1e8_10
      · exact sdBins_1e8_11
      · exact sdBins_1e8_12
      · exact sdBins_1e8_13
      · exact sdBins_1e8_14
      · exact sdBins_1e8_15
  have hs : sdCheckSuffix sdCert1e8 = true := by
    show sdSufFrom sdCert1e8 0 (12 * 8) = true
    apply sdSufFrom_blocks
    intro k hk
    interval_cases k
    · exact sdSuf_1e8_00
    · exact sdSuf_1e8_01
    · exact sdSuf_1e8_02
    · exact sdSuf_1e8_03
    · exact sdSuf_1e8_04
    · exact sdSuf_1e8_05
    · exact sdSuf_1e8_06
    · exact sdSuf_1e8_07
    · exact sdSuf_1e8_08
    · exact sdSuf_1e8_09
    · exact sdSuf_1e8_10
    · exact sdSuf_1e8_11
  simp only [sdCheck, sdHead_1e8, hb, hs, Bool.and_self]

theorem sd_valid_1e8 : ∀ r ∈ sdCert1e8.edges, EdgeValid r.toEdgeQ := by
  intro r hr
  simp only [SdCert.edges, sdCert1e8, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.flatten_append, List.mem_append, or_assoc] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [sd_ok_1e8_00 r h, sd_ok_1e8_01 r h, sd_ok_1e8_02 r h, sd_ok_1e8_03 r h, sd_ok_1e8_04 r h, sd_ok_1e8_05 r h, sd_ok_1e8_06 r h, sd_ok_1e8_07 r h, sd_ok_1e8_08 r h, sd_ok_1e8_09 r h, sd_ok_1e8_10 r h, sd_ok_1e8_11 r h, sd_ok_1e8_12 r h, sd_ok_1e8_13 r h, sd_ok_1e8_14 r h, sd_ok_1e8_15 r h]

theorem sd_cert_1e8 : S2CertAt (99 / 10) 100000000 := by
  have h := sdCheck_sound sdCert1e8 sdCheck_1e8 sd_valid_1e8
  have hDn : sdCert1e8.Dn = 99 := rfl
  have hDd : sdCert1e8.Dd = 10 := rfl
  have hCn : sdCert1e8.Cn = 100000000 := rfl
  rw [hDn, hDd, hCn] at h
  norm_num at h ⊢
  exact h

end GwPaper.Sg
