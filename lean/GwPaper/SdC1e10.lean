-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdSound
import GwPaper.SdSplit
import GwPaper.SdD1e10_00
import GwPaper.SdD1e10_01
import GwPaper.SdD1e10_02
import GwPaper.SdD1e10_03
import GwPaper.SdD1e10_04
import GwPaper.SdD1e10_05
import GwPaper.SdD1e10_06
import GwPaper.SdD1e10_07
import GwPaper.SdD1e10_08
import GwPaper.SdD1e10_09
import GwPaper.SdD1e10_10
import GwPaper.SdD1e10_11
import GwPaper.SdD1e10_12
import GwPaper.SdD1e10_13
import GwPaper.SdD1e10_14
import GwPaper.SdD1e10_15

/-!
# Sd certificate `1e10`: `S2CertAt (867/10) 10000000000` (D = 86.7)

Generated rational data of the dual certificate `1e10` (K = 96 checkpoints, M = 512 bins,
5656 edges in 16 chunks). Certified bound: `E₀[samples] ≥ 1.028394e+10`
(margin +2.839 % over Cmax = 10000000000); LP primal 1.037983e+10.

Proof plans:
* `sdCheck_1e10`: PROVED: `sdHead_1e10`, `sdBins_1e10_nn` (one per data chunk), `sdSuf_1e10_kk` (blocks of suffix cuts)
  by `decide +kernel` each (one run over all edges exceeds 6 GB), joined by `SdSplit`.
* `sd_valid_1e10`, `sd_cert_1e10`: PROVED by assembly from the chunk theorems `sd_ok_1e10_nn` and `sdCheck_sound`
  (they carry `sorry` only through those packages).
-/

namespace GwPaper.Sg

/-- The certificate `1e10` in natural-number form. -/
def sdCert1e10 : SdCert where
  Dn := 867
  Dd := 10
  Cn := 10000000000
  mbs := [210659991, 240510052, 274589802, 313498579, 357920645, 408637220, 466540224, 532647957, 608123011, 694292717, 792672482, 904992445, 1033227903, 1179634045, 1346785618, 1537622206, 1755499921, 1893273333, 2031046744, 2168820156, 2306593568, 2444366979, 2582140391, 2719913802, 2857687214, 2995460625, 3133234037, 3271007448, 3408780860, 3546554272, 3684327683, 3822101095, 3959874506, 4097647918, 4235421329, 4373194741, 4510968152, 4648741564, 4786514976, 4924288387, 5062061799, 5199835210, 5337608622, 5475382033, 5613155445, 5750928856, 5888702268, 6026475679, 6164249091, 6302022503, 6439795914, 6577569326, 6715342737, 6853116149, 6990889560, 7128662972, 7266436383, 7404209795, 7541983207, 7679756618, 7817530030, 7955303441, 8093076853, 8230850264, 8368623676, 8506397087, 8644170499, 8781943911, 8919717322, 9057490734, 9195264145, 9333037557, 9470810968, 9608584380, 9746357791, 9884131203, 10021904614, 10159678026, 10297451438, 10435224849, 10572998261, 10710771672, 10848545084, 10986318495, 11124091907, 11261865318, 11399638730, 11537412142, 11675185553, 11812958965, 11950732376, 12088505788, 12226279199, 12364052611, 12501826022, 12639599434]
  M := 512
  wCap := 1073741824
  wDen := 549755813888
  bins := [sdD1e10_00, sdD1e10_01, sdD1e10_02, sdD1e10_03, sdD1e10_04, sdD1e10_05, sdD1e10_06, sdD1e10_07, sdD1e10_08, sdD1e10_09, sdD1e10_10, sdD1e10_11, sdD1e10_12, sdD1e10_13, sdD1e10_14, sdD1e10_15].flatten
  nuN := [7266464606118116065280, 1029642177032879079424, 1175540243711269011456, 1342111758363469545472, 1532286072867262562304, 1749407637547249565696, 1997294916593420075008, 2280307237054836637696, 2603421779011913646080, 2972321017371559985152, 3393492408963017211904, 3874342877475945578496, 4423328855104461733888, 5050104881858190770176, 5765693729007460155392, 6582680012809574547456, 7515431368785123082240, 4752329178453863563264, 4752329143960058462208, 4752329178453871951872, 4752329178453855174656, 4752329143960066850816, 4752329178453871951872, 4752329143960050073600, 4752329178453871951872, 4752329143960066850816, 4752329178453855174656, 4752329143960066850816, 4752329178453871951872, 4752329178453855174656, 4752329143960066850816, 4752329178453871951872, 4752329143960066850816, 4752329178453855174656, 4752329143960066850816, 4752329178453871951872, 4752329143960066850816, 4752329178453855174656, 4752329178453855174656, 4752329143960066850816, 4752329178453855174656, 4752329143960066850816, 4752329178453888729088, 4752329143960033296384, 4752329178453888729088, 4752329143960066850816, 4752329178453855174656, 4752329143960066850816, 4752329178453855174656, 4752329178453855174656, 4752329143960066850816, 4752329178453888729088, 4752329143960066850816, 4752329178453855174656, 4752329143960066850816, 4752329178453855174656, 4752329143960066850816, 4752329178453855174656, 4752329178453888729088, 193954393093236697234, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  UN := 19929746613599540341290
  DnegN := 0
  LN := 8623451196908
  LD := 1

theorem sdHead_1e10 : sdCheckHead sdCert1e10 = true := by
  decide +kernel

theorem sdBins_1e10_00 : sdCheckBins sdCert1e10 (0 + 0 * 32) sdD1e10_00 = true := by
  decide +kernel

theorem sdBins_1e10_01 : sdCheckBins sdCert1e10 (0 + 1 * 32) sdD1e10_01 = true := by
  decide +kernel

theorem sdBins_1e10_02 : sdCheckBins sdCert1e10 (0 + 2 * 32) sdD1e10_02 = true := by
  decide +kernel

theorem sdBins_1e10_03 : sdCheckBins sdCert1e10 (0 + 3 * 32) sdD1e10_03 = true := by
  decide +kernel

theorem sdBins_1e10_04 : sdCheckBins sdCert1e10 (0 + 4 * 32) sdD1e10_04 = true := by
  decide +kernel

theorem sdBins_1e10_05 : sdCheckBins sdCert1e10 (0 + 5 * 32) sdD1e10_05 = true := by
  decide +kernel

theorem sdBins_1e10_06 : sdCheckBins sdCert1e10 (0 + 6 * 32) sdD1e10_06 = true := by
  decide +kernel

theorem sdBins_1e10_07 : sdCheckBins sdCert1e10 (0 + 7 * 32) sdD1e10_07 = true := by
  decide +kernel

theorem sdBins_1e10_08 : sdCheckBins sdCert1e10 (0 + 8 * 32) sdD1e10_08 = true := by
  decide +kernel

theorem sdBins_1e10_09 : sdCheckBins sdCert1e10 (0 + 9 * 32) sdD1e10_09 = true := by
  decide +kernel

theorem sdBins_1e10_10 : sdCheckBins sdCert1e10 (0 + 10 * 32) sdD1e10_10 = true := by
  decide +kernel

theorem sdBins_1e10_11 : sdCheckBins sdCert1e10 (0 + 11 * 32) sdD1e10_11 = true := by
  decide +kernel

theorem sdBins_1e10_12 : sdCheckBins sdCert1e10 (0 + 12 * 32) sdD1e10_12 = true := by
  decide +kernel

theorem sdBins_1e10_13 : sdCheckBins sdCert1e10 (0 + 13 * 32) sdD1e10_13 = true := by
  decide +kernel

theorem sdBins_1e10_14 : sdCheckBins sdCert1e10 (0 + 14 * 32) sdD1e10_14 = true := by
  decide +kernel

theorem sdBins_1e10_15 : sdCheckBins sdCert1e10 (0 + 15 * 32) sdD1e10_15 = true := by
  decide +kernel

theorem sdSuf_1e10_00 : sdSufFrom sdCert1e10 (0 + 0 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e10_01 : sdSufFrom sdCert1e10 (0 + 1 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e10_02 : sdSufFrom sdCert1e10 (0 + 2 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e10_03 : sdSufFrom sdCert1e10 (0 + 3 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e10_04 : sdSufFrom sdCert1e10 (0 + 4 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e10_05 : sdSufFrom sdCert1e10 (0 + 5 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e10_06 : sdSufFrom sdCert1e10 (0 + 6 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e10_07 : sdSufFrom sdCert1e10 (0 + 7 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e10_08 : sdSufFrom sdCert1e10 (0 + 8 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e10_09 : sdSufFrom sdCert1e10 (0 + 9 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e10_10 : sdSufFrom sdCert1e10 (0 + 10 * 8) 8 = true := by
  decide +kernel

theorem sdSuf_1e10_11 : sdSufFrom sdCert1e10 (0 + 11 * 8) 8 = true := by
  decide +kernel

theorem sdCheck_1e10 : sdCheck sdCert1e10 = true := by
  have hb : sdCheckBins sdCert1e10 0 sdCert1e10.bins = true := by
    apply sdCheckBins_chunks sdCert1e10 [sdD1e10_00, sdD1e10_01, sdD1e10_02, sdD1e10_03, sdD1e10_04, sdD1e10_05, sdD1e10_06, sdD1e10_07, sdD1e10_08, sdD1e10_09, sdD1e10_10, sdD1e10_11, sdD1e10_12, sdD1e10_13, sdD1e10_14, sdD1e10_15] 0 32
    · decide +kernel
    · intro k hk
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      · exact sdBins_1e10_00
      · exact sdBins_1e10_01
      · exact sdBins_1e10_02
      · exact sdBins_1e10_03
      · exact sdBins_1e10_04
      · exact sdBins_1e10_05
      · exact sdBins_1e10_06
      · exact sdBins_1e10_07
      · exact sdBins_1e10_08
      · exact sdBins_1e10_09
      · exact sdBins_1e10_10
      · exact sdBins_1e10_11
      · exact sdBins_1e10_12
      · exact sdBins_1e10_13
      · exact sdBins_1e10_14
      · exact sdBins_1e10_15
  have hs : sdCheckSuffix sdCert1e10 = true := by
    show sdSufFrom sdCert1e10 0 (12 * 8) = true
    apply sdSufFrom_blocks
    intro k hk
    interval_cases k
    · exact sdSuf_1e10_00
    · exact sdSuf_1e10_01
    · exact sdSuf_1e10_02
    · exact sdSuf_1e10_03
    · exact sdSuf_1e10_04
    · exact sdSuf_1e10_05
    · exact sdSuf_1e10_06
    · exact sdSuf_1e10_07
    · exact sdSuf_1e10_08
    · exact sdSuf_1e10_09
    · exact sdSuf_1e10_10
    · exact sdSuf_1e10_11
  simp only [sdCheck, sdHead_1e10, hb, hs, Bool.and_self]

theorem sd_valid_1e10 : ∀ r ∈ sdCert1e10.edges, EdgeValid r.toEdgeQ := by
  intro r hr
  simp only [SdCert.edges, sdCert1e10, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.flatten_append, List.mem_append, or_assoc] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [sd_ok_1e10_00 r h, sd_ok_1e10_01 r h, sd_ok_1e10_02 r h, sd_ok_1e10_03 r h, sd_ok_1e10_04 r h, sd_ok_1e10_05 r h, sd_ok_1e10_06 r h, sd_ok_1e10_07 r h, sd_ok_1e10_08 r h, sd_ok_1e10_09 r h, sd_ok_1e10_10 r h, sd_ok_1e10_11 r h, sd_ok_1e10_12 r h, sd_ok_1e10_13 r h, sd_ok_1e10_14 r h, sd_ok_1e10_15 r h]

theorem sd_cert_1e10 : S2CertAt (867 / 10) 10000000000 := by
  have h := sdCheck_sound sdCert1e10 sdCheck_1e10 sd_valid_1e10
  have hDn : sdCert1e10.Dn = 867 := rfl
  have hDd : sdCert1e10.Dd = 10 := rfl
  have hCn : sdCert1e10.Cn = 10000000000 := rfl
  rw [hDn, hDd, hCn] at h
  norm_num at h ⊢
  exact h

end GwPaper.Sg
