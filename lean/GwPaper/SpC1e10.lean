-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpSound
import GwPaper.SpSplit
import GwPaper.SpD1e10_00
import GwPaper.SpD1e10_01
import GwPaper.SpD1e10_02
import GwPaper.SpD1e10_03
import GwPaper.SpD1e10_04
import GwPaper.SpD1e10_05
import GwPaper.SpD1e10_06
import GwPaper.SpD1e10_07
import GwPaper.SpD1e10_08
import GwPaper.SpD1e10_09
import GwPaper.SpD1e10_10
import GwPaper.SpD1e10_11
import GwPaper.SpD1e10_12
import GwPaper.SpD1e10_13
import GwPaper.SpD1e10_14
import GwPaper.SpD1e10_15
import GwPaper.SpD1e10_16
import GwPaper.SpD1e10_17
import GwPaper.SpD1e10_18
import GwPaper.SpD1e10_19
import GwPaper.SpD1e10_20
import GwPaper.SpD1e10_21
import GwPaper.SpD1e10_22
import GwPaper.SpD1e10_23
import GwPaper.SpD1e10_24
import GwPaper.SpD1e10_25
import GwPaper.SpD1e10_26
import GwPaper.SpD1e10_27
import GwPaper.SpD1e10_28
import GwPaper.SpD1e10_29
import GwPaper.SpD1e10_30
import GwPaper.SpD1e10_31

/-!
# Sp certificate `1e10`: `S2PhysCertAt (463/5) 10000000000` (D = 92.6)

Generated certificate data (K = 96 checkpoints, M = 512 bins,
5038 edges in 32 chunks). Certified bound: `E₀[samples] ≥ 1.001521e+10`
(margin +0.152 % over Cmax = 10000000000); LP primal 1.025184e+10.

Proof plans: `spCheck_1e10` from `spHead_1e10`, `spBins_1e10_nn`, `spSuf_1e10_kk` (`decide +kernel` each), joined by
`SpSplit.spCheckBins_chunks` and Sd's `sdSufFrom_blocks`; `sp_valid_1e10`, `sp_cert_1e10` by assembly from the chunk
theorems and `spCheck_sound` (sorry only through those packages).
-/

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

/-- The certificate `1e10` in natural-number form. -/
def spCert1e10 : SpCert where
  Dn := 463
  Dd := 5
  Cn := 10000000000
  mbs := [240306677, 274357610, 313233485, 357617988, 408291677, 466145718, 532197551, 607608784, 693705625, 792002200, 904227186, 1032354208, 1178636549, 1345646780, 1536321996, 1754015475, 2002555645, 2159718240, 2316880835, 2474043430, 2631206025, 2788368620, 2945531215, 3102693810, 3259856405, 3417019000, 3574181595, 3731344190, 3888506785, 4045669380, 4202831975, 4359994570, 4517157165, 4674319760, 4831482355, 4988644950, 5145807545, 5302970140, 5460132735, 5617295330, 5774457925, 5931620519, 6088783114, 6245945709, 6403108304, 6560270899, 6717433494, 6874596089, 7031758684, 7188921279, 7346083874, 7503246469, 7660409064, 7817571659, 7974734254, 8131896849, 8289059444, 8446222039, 8603384634, 8760547229, 8917709824, 9074872419, 9232035014, 9389197609, 9546360204, 9703522799, 9860685394, 10017847988, 10175010583, 10332173178, 10489335773, 10646498368, 10803660963, 10960823558, 11117986153, 11275148748, 11432311343, 11589473938, 11746636533, 11903799128, 12060961723, 12218124318, 12375286913, 12532449508, 12689612103, 12846774698, 13003937293, 13161099888, 13318262483, 13475425078, 13632587673, 13789750268, 13946912862, 14104075457, 14261238052, 14418400647]
  M := 512
  wCap := 1073741824
  wDen := 549755813888
  bins := [spD1e10_00, spD1e10_01, spD1e10_02, spD1e10_03, spD1e10_04, spD1e10_05, spD1e10_06, spD1e10_07, spD1e10_08, spD1e10_09, spD1e10_10, spD1e10_11, spD1e10_12, spD1e10_13, spD1e10_14, spD1e10_15, spD1e10_16, spD1e10_17, spD1e10_18, spD1e10_19, spD1e10_20, spD1e10_21, spD1e10_22, spD1e10_23, spD1e10_24, spD1e10_25, spD1e10_26, spD1e10_27, spD1e10_28, spD1e10_29, spD1e10_30, spD1e10_31].flatten
  nuN := [8581612095668967440384, 1215995752384415399936, 1388299664805880397824, 1585018745879688904704, 1809612399802637615104, 2066030558230924492800, 2358782602673611866112, 2693016928789335113728, 3074611581119270748160, 3510277315277558382592, 4007675980197090295808, 4575554934652291514368, 5223901069167430729728, 5964116504553336078336, 6809218788248212471808, 7774070266614599647232, 8875639061546432200704, 5612446741289343385600, 5612446741289360162816, 5612446741289360162816, 5612446741289343385600, 5612446741289360162816, 5612446741289343385600, 5612446741289360162816, 5612446741289360162816, 5612446741289343385600, 5612446741289360162816, 5612446741289360162816, 5612446741289343385600, 5612446741289360162816, 5612446741289343385600, 5612446741289343385600, 5612446741289376940032, 5612446741289343385600, 5612446741289343385600, 5612446741289376940032, 5612446741289343385600, 5612446741289343385600, 5612446741289376940032, 5612446741289343385600, 5612446741289343385600, 5612446705578267377664, 5612446741289376940032, 5612446741289343385600, 5612446741289343385600, 5612446741289343385600, 5612446741289376940032, 5612446741289343385600, 5612446741289343385600, 5612446741289376940032, 5612446741289343385600, 3589727974670821794085, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  UN := 23993786006842868662055
  DnegN := 0
  LN := 8927771174321
  LD := 1

theorem spHead_1e10 : sdCheckHead spCert1e10.toSd = true := by
  decide +kernel

theorem spBins_1e10_00 : spCheckBins spCert1e10 (0 + 0 * 16) spD1e10_00 = true := by
  decide +kernel

theorem spBins_1e10_01 : spCheckBins spCert1e10 (0 + 1 * 16) spD1e10_01 = true := by
  decide +kernel

theorem spBins_1e10_02 : spCheckBins spCert1e10 (0 + 2 * 16) spD1e10_02 = true := by
  decide +kernel

theorem spBins_1e10_03 : spCheckBins spCert1e10 (0 + 3 * 16) spD1e10_03 = true := by
  decide +kernel

theorem spBins_1e10_04 : spCheckBins spCert1e10 (0 + 4 * 16) spD1e10_04 = true := by
  decide +kernel

theorem spBins_1e10_05 : spCheckBins spCert1e10 (0 + 5 * 16) spD1e10_05 = true := by
  decide +kernel

theorem spBins_1e10_06 : spCheckBins spCert1e10 (0 + 6 * 16) spD1e10_06 = true := by
  decide +kernel

theorem spBins_1e10_07 : spCheckBins spCert1e10 (0 + 7 * 16) spD1e10_07 = true := by
  decide +kernel

theorem spBins_1e10_08 : spCheckBins spCert1e10 (0 + 8 * 16) spD1e10_08 = true := by
  decide +kernel

theorem spBins_1e10_09 : spCheckBins spCert1e10 (0 + 9 * 16) spD1e10_09 = true := by
  decide +kernel

theorem spBins_1e10_10 : spCheckBins spCert1e10 (0 + 10 * 16) spD1e10_10 = true := by
  decide +kernel

theorem spBins_1e10_11 : spCheckBins spCert1e10 (0 + 11 * 16) spD1e10_11 = true := by
  decide +kernel

theorem spBins_1e10_12 : spCheckBins spCert1e10 (0 + 12 * 16) spD1e10_12 = true := by
  decide +kernel

theorem spBins_1e10_13 : spCheckBins spCert1e10 (0 + 13 * 16) spD1e10_13 = true := by
  decide +kernel

theorem spBins_1e10_14 : spCheckBins spCert1e10 (0 + 14 * 16) spD1e10_14 = true := by
  decide +kernel

theorem spBins_1e10_15 : spCheckBins spCert1e10 (0 + 15 * 16) spD1e10_15 = true := by
  decide +kernel

theorem spBins_1e10_16 : spCheckBins spCert1e10 (0 + 16 * 16) spD1e10_16 = true := by
  decide +kernel

theorem spBins_1e10_17 : spCheckBins spCert1e10 (0 + 17 * 16) spD1e10_17 = true := by
  decide +kernel

theorem spBins_1e10_18 : spCheckBins spCert1e10 (0 + 18 * 16) spD1e10_18 = true := by
  decide +kernel

theorem spBins_1e10_19 : spCheckBins spCert1e10 (0 + 19 * 16) spD1e10_19 = true := by
  decide +kernel

theorem spBins_1e10_20 : spCheckBins spCert1e10 (0 + 20 * 16) spD1e10_20 = true := by
  decide +kernel

theorem spBins_1e10_21 : spCheckBins spCert1e10 (0 + 21 * 16) spD1e10_21 = true := by
  decide +kernel

theorem spBins_1e10_22 : spCheckBins spCert1e10 (0 + 22 * 16) spD1e10_22 = true := by
  decide +kernel

theorem spBins_1e10_23 : spCheckBins spCert1e10 (0 + 23 * 16) spD1e10_23 = true := by
  decide +kernel

theorem spBins_1e10_24 : spCheckBins spCert1e10 (0 + 24 * 16) spD1e10_24 = true := by
  decide +kernel

theorem spBins_1e10_25 : spCheckBins spCert1e10 (0 + 25 * 16) spD1e10_25 = true := by
  decide +kernel

theorem spBins_1e10_26 : spCheckBins spCert1e10 (0 + 26 * 16) spD1e10_26 = true := by
  decide +kernel

theorem spBins_1e10_27 : spCheckBins spCert1e10 (0 + 27 * 16) spD1e10_27 = true := by
  decide +kernel

theorem spBins_1e10_28 : spCheckBins spCert1e10 (0 + 28 * 16) spD1e10_28 = true := by
  decide +kernel

theorem spBins_1e10_29 : spCheckBins spCert1e10 (0 + 29 * 16) spD1e10_29 = true := by
  decide +kernel

theorem spBins_1e10_30 : spCheckBins spCert1e10 (0 + 30 * 16) spD1e10_30 = true := by
  decide +kernel

theorem spBins_1e10_31 : spCheckBins spCert1e10 (0 + 31 * 16) spD1e10_31 = true := by
  decide +kernel

theorem spSuf_1e10_00 : sdSufFrom spCert1e10.toSd (0 + 0 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e10_01 : sdSufFrom spCert1e10.toSd (0 + 1 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e10_02 : sdSufFrom spCert1e10.toSd (0 + 2 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e10_03 : sdSufFrom spCert1e10.toSd (0 + 3 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e10_04 : sdSufFrom spCert1e10.toSd (0 + 4 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e10_05 : sdSufFrom spCert1e10.toSd (0 + 5 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e10_06 : sdSufFrom spCert1e10.toSd (0 + 6 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e10_07 : sdSufFrom spCert1e10.toSd (0 + 7 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e10_08 : sdSufFrom spCert1e10.toSd (0 + 8 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e10_09 : sdSufFrom spCert1e10.toSd (0 + 9 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e10_10 : sdSufFrom spCert1e10.toSd (0 + 10 * 8) 8 = true := by
  decide +kernel

theorem spSuf_1e10_11 : sdSufFrom spCert1e10.toSd (0 + 11 * 8) 8 = true := by
  decide +kernel

theorem spCheck_1e10 : spCheck spCert1e10 = true := by
  have hb : spCheckBins spCert1e10 0 spCert1e10.bins = true := by
    apply spCheckBins_chunks spCert1e10 [spD1e10_00, spD1e10_01, spD1e10_02, spD1e10_03, spD1e10_04, spD1e10_05, spD1e10_06, spD1e10_07, spD1e10_08, spD1e10_09, spD1e10_10, spD1e10_11, spD1e10_12, spD1e10_13, spD1e10_14, spD1e10_15, spD1e10_16, spD1e10_17, spD1e10_18, spD1e10_19, spD1e10_20, spD1e10_21, spD1e10_22, spD1e10_23, spD1e10_24, spD1e10_25, spD1e10_26, spD1e10_27, spD1e10_28, spD1e10_29, spD1e10_30, spD1e10_31] 0 16
    · decide +kernel
    · intro k hk
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      · exact spBins_1e10_00
      · exact spBins_1e10_01
      · exact spBins_1e10_02
      · exact spBins_1e10_03
      · exact spBins_1e10_04
      · exact spBins_1e10_05
      · exact spBins_1e10_06
      · exact spBins_1e10_07
      · exact spBins_1e10_08
      · exact spBins_1e10_09
      · exact spBins_1e10_10
      · exact spBins_1e10_11
      · exact spBins_1e10_12
      · exact spBins_1e10_13
      · exact spBins_1e10_14
      · exact spBins_1e10_15
      · exact spBins_1e10_16
      · exact spBins_1e10_17
      · exact spBins_1e10_18
      · exact spBins_1e10_19
      · exact spBins_1e10_20
      · exact spBins_1e10_21
      · exact spBins_1e10_22
      · exact spBins_1e10_23
      · exact spBins_1e10_24
      · exact spBins_1e10_25
      · exact spBins_1e10_26
      · exact spBins_1e10_27
      · exact spBins_1e10_28
      · exact spBins_1e10_29
      · exact spBins_1e10_30
      · exact spBins_1e10_31
  have hs : sdCheckSuffix spCert1e10.toSd = true := by
    show sdSufFrom spCert1e10.toSd 0 (12 * 8) = true
    apply sdSufFrom_blocks
    intro k hk
    interval_cases k
    · exact spSuf_1e10_00
    · exact spSuf_1e10_01
    · exact spSuf_1e10_02
    · exact spSuf_1e10_03
    · exact spSuf_1e10_04
    · exact spSuf_1e10_05
    · exact spSuf_1e10_06
    · exact spSuf_1e10_07
    · exact spSuf_1e10_08
    · exact spSuf_1e10_09
    · exact spSuf_1e10_10
    · exact spSuf_1e10_11
  simp only [spCheck, spHead_1e10, hb, hs, Bool.and_self]

set_option linter.unusedSimpArgs false in
theorem sp_valid_1e10 : ∀ r ∈ spCert1e10.edges, EdgePhysValid r.toEdgePhysQ := by
  intro r hr
  simp only [SpCert.edges, spCert1e10, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.flatten_append, List.mem_append, or_assoc] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [sp_ok_1e10_00 r h, sp_ok_1e10_01 r h, sp_ok_1e10_02 r h, sp_ok_1e10_03 r h, sp_ok_1e10_04 r h, sp_ok_1e10_05 r h, sp_ok_1e10_06 r h, sp_ok_1e10_07 r h, sp_ok_1e10_08 r h, sp_ok_1e10_09 r h, sp_ok_1e10_10 r h, sp_ok_1e10_11 r h, sp_ok_1e10_12 r h, sp_ok_1e10_13 r h, sp_ok_1e10_14 r h, sp_ok_1e10_15 r h, sp_ok_1e10_16 r h, sp_ok_1e10_17 r h, sp_ok_1e10_18 r h, sp_ok_1e10_19 r h, sp_ok_1e10_20 r h, sp_ok_1e10_21 r h, sp_ok_1e10_22 r h, sp_ok_1e10_23 r h, sp_ok_1e10_24 r h, sp_ok_1e10_25 r h, sp_ok_1e10_26 r h, sp_ok_1e10_27 r h, sp_ok_1e10_28 r h, sp_ok_1e10_29 r h, sp_ok_1e10_30 r h, sp_ok_1e10_31 r h]

theorem sp_cert_1e10 : S2PhysCertAt (463 / 5) 10000000000 := by
  have h := spCheck_sound spCert1e10 spCheck_1e10 sp_valid_1e10
  have hDn : spCert1e10.Dn = 463 := rfl
  have hDd : spCert1e10.Dd = 5 := rfl
  have hCn : spCert1e10.Cn = 10000000000 := rfl
  rw [hDn, hDd, hCn] at h
  norm_num at h ⊢
  exact h

end GwPaper.Sp
