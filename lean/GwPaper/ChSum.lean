-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChFaceReduce
import GwPaper.ChFaceVol
import GwPaper.ChGramNum
import GwPaper.ChVertex
import GwPaper.ChCrude
import GwPaper.ChIntFace
import GwPaper.ChInterior
import GwPaper.ChNumCov
import GwPaper.ChNumPE0a
import GwPaper.ChNumPE0b
import GwPaper.ChNumPE2a
import GwPaper.ChNumPE2b
import GwPaper.ChNumPEsmall
import GwPaper.ChNumMain
import GwPaper.ChNumCorr
import GwPaper.ChNumFacet
import GwPaper.ChNumEdgeVert

/-!
# Ch: assembly of the size bound at `x = 130.73`

`Σ_J faceVol J · ρ_J(130.73) ≤ 0.0099895 + 4.3e-6 + 2.9e-7 + 1e-13 + 1e-24 = 0.00999409 ≤ 0.01`.

## Proof plan
1. Level: `v = ȳ² = 130.7299530384 < xThr = 130.73` (`norm_num [chYb, xThr]`), `v > 0`.
2. For every face: `faceVol J = ofReal (chFaceVolR J)` (`ch_faceVol`), `ρ_J ≤ ofReal (chPref J) · chFaceE J v`
   (`ch_face_reduce` with `ch_gram_pos`).
3. Group the 27 faces by `faceDim` (`Finset.sum_fiberwise` / `Finset.sum_filter_add_sum_filter_not`; `ch_faceDim_le`):
   * `k = 0` (8 vertices): `chPref = 1` (`chGram = 1` for the empty matrix), `chFaceE = e^{-v/2}(1 + v/2)`
     (`ch_vertex`), sum `≤ 1e-24` (`ch_vertex_count`, `ch_num_vertex`).
   * `k = 1, 2`: `chPref · chFaceE ≤ c^k (2π)^{-k/2} √Gram · chChiTail((r + s_F)^k)` (`ch_crude` with `y = ȳ`;
     `Gram / √Gram = √Gram`), `chChiTail` in closed form (`ch_chiTail_poly`), sums `≤ 1e-13`, `≤ 2.9e-7`
     (`ch_edge_sum`, `ch_facet_sum`, `ch_num_edge`, `ch_num_facet`).
   * `k = 3` (`J = chJint`, `ch_faceDim_three`): `chPref · chFaceE = c³ (2π)^{-3/2} |det Mw| chIntE v`
     (`ch_intFace`, `ch_gram_int`, `√(d²) = |d|`); `ch_interior` with `PEb = 2·10⁻⁵`
     (`Σ_i chPeDir i ≤ 2·10⁻⁵` from the six `ChNumPE*` leaves and `Finset.sum_Ico_consecutive`), `sv = 5.3635`
     (`ch_num_var`), `hs = ch_num_sp`, `hK1, hK2` from `ch_num_K1`, `ch_num_K2`; closed forms by `ch_chiTail_poly`;
     replace `chK1, chK2` by the rational bounds (`J₄, J₂ ≥ 0`); `|det Mw| · chFaceVolR chJint = volgK` (`ch_volg_int`);
     `ch_num_main`, `ch_num_corr`.
4. Add up in `ℝ≥0∞` (`ENNReal.ofReal_add`, `ENNReal.ofReal_mul`, `Finset.sum_le_sum`) and `norm_num`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

private lemma chsum_v : 0 < chYb ^ 2 ∧ chYb ^ 2 < xThr := by
  unfold chYb xThr; constructor <;> norm_num

private lemma chsum_pref_nonneg (J : Face) : 0 ≤ chPref J := by
  unfold chPref chCk; positivity

private lemma chsum_face (hX : IsMIQField P X) (J : Face) :
    faceVol J * riceDensity P X J xThr ≤
      ENNReal.ofReal (chFaceVolR J * chPref J) * chFaceE J (chYb ^ 2) := by
  obtain ⟨hv, hvu⟩ := chsum_v
  rw [ch_faceVol, ENNReal.ofReal_mul (ch_faceVolR_nonneg J), mul_assoc]
  gcongr
  exact ch_face_reduce hX J (ch_gram_pos J) hv hvu

private lemma chsum_chiTail_nonneg (h : ℝ → ℝ) (hh : ∀ r, 0 < r → 0 ≤ h r) {y : ℝ} (hy : 0 < y) : 0 ≤ chChiTail h y := by
  unfold chChiTail
  refine setIntegral_nonneg measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hy.trans hr
  have := hh r hr0
  positivity

private lemma chsum_low (hX : IsMIQField P X) (J : Face) (hk : faceDim J ≤ 2) :
    faceVol J * riceDensity P X J xThr ≤
      ENNReal.ofReal (chCk ^ faceDim J * (2 * π) ^ (-(faceDim J : ℝ) / 2) *
        (chFaceVolR J * Real.sqrt (chGram J)) *
        chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ faceDim J) chYb) := by
  refine (chsum_face hX J).trans ?_
  have hcr := ch_crude J hk (y := chYb) (by unfold chYb; norm_num)
  have hG := ch_gram_pos J
  have hvol := ch_faceVolR_nonneg J
  have hpn := chsum_pref_nonneg J
  calc _ ≤ ENNReal.ofReal (chFaceVolR J * chPref J) *
        ENNReal.ofReal (chGram J * chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ faceDim J) chYb) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hvol hpn)]
        congr 1
        have e : chGram J = Real.sqrt (chGram J) * Real.sqrt (chGram J) := (Real.mul_self_sqrt hG.le).symm
        have hs : 0 < Real.sqrt (chGram J) := Real.sqrt_pos.2 hG
        unfold chPref
        generalize Real.sqrt (chGram J) = s at e hs ⊢
        generalize chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ faceDim J) chYb = T
        generalize chGram J = G at e
        subst e
        field_simp

private lemma chsum_dimk (hX : IsMIQField P X) (k : ℕ) (hk : k ≤ 2) :
    ∑ J ∈ Finset.univ.filter (fun J : Face => faceDim J = k), faceVol J * riceDensity P X J xThr ≤
      ENNReal.ofReal (chCk ^ k * (2 * π) ^ (-(k : ℝ) / 2) *
        (∑ J ∈ Finset.univ.filter (fun J : Face => faceDim J = k), chFaceVolR J * Real.sqrt (chGram J)) *
        chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ k) chYb) := by
  have hT : 0 ≤ chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ k) chYb :=
    chsum_chiTail_nonneg _ (fun r hr => by positivity) (by unfold chYb; norm_num)
  have hck : 0 ≤ chCk := by unfold chCk; positivity
  have hpi : 0 ≤ (2 * π) ^ (-(k : ℝ) / 2) := by positivity
  calc _ ≤ ∑ J ∈ Finset.univ.filter (fun J : Face => faceDim J = k),
        ENNReal.ofReal (chCk ^ k * (2 * π) ^ (-(k : ℝ) / 2) *
          (chFaceVolR J * Real.sqrt (chGram J)) *
          chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ k) chYb) := by
        refine Finset.sum_le_sum fun J hJ => ?_
        have h := Finset.mem_filter.1 hJ
        have := chsum_low hX J (by omega)
        rwa [h.2] at this
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · congr 1
          rw [Finset.mul_sum, Finset.sum_mul]
        · intro J _
          have := ch_faceVolR_nonneg J
          have := Real.sqrt_nonneg (chGram J)
          positivity

private lemma chsum_yb : 0 < chYb := by unfold chYb; norm_num

private lemma chsum_dim1 (hX : IsMIQField P X) :
    ∑ J ∈ Finset.univ.filter (fun J : Face => faceDim J = 1), faceVol J * riceDensity P X J xThr ≤
      ENNReal.ofReal (1 / 10 ^ 13) := by
  refine (chsum_dimk hX 1 (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hT0 : 0 ≤ chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ 1) chYb :=
    chsum_chiTail_nonneg _ (fun r hr => by positivity) chsum_yb
  have hT : chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ 1) chYb =
      Real.sqrt (2 * π) / 2 * (0 * chJc 6 chYb + 0 * chJc 5 chYb + 1 * chJc 4 chYb +
        Real.sqrt (1202 / 91) * chJc 3 chYb + 0 * chJc 2 chYb) := by
    rw [← ch_chiTail_poly 0 0 1 (Real.sqrt (1202 / 91)) 0 chsum_yb]
    congr 1; funext r; ring
  have hck : 0 ≤ chCk := by unfold chCk; positivity
  have hpi : 0 ≤ (2 * π) ^ (-((1 : ℕ) : ℝ) / 2) := by positivity
  have hE := ch_edge_sum
  calc _ ≤ chCk ^ 1 * (2 * π) ^ (-((1 : ℕ) : ℝ) / 2) * (3387 / 10 * 10 ^ 9) *
        chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ 1) chYb := by
        gcongr
    _ = chCk * (2 * π) ^ (-(1 : ℝ) / 2) * (3387 / 10 * 10 ^ 9) *
        (Real.sqrt (2 * π) / 2 * (chJc 4 chYb + Real.sqrt (1202 / 91) * chJc 3 chYb)) := by
        rw [hT]; push_cast; ring
    _ ≤ _ := ch_num_edge

private lemma chsum_dim2 (hX : IsMIQField P X) :
    ∑ J ∈ Finset.univ.filter (fun J : Face => faceDim J = 2), faceVol J * riceDensity P X J xThr ≤
      ENNReal.ofReal (29 / 10 ^ 8) := by
  refine (chsum_dimk hX 2 (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hT0 : 0 ≤ chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ 2) chYb :=
    chsum_chiTail_nonneg _ (fun r hr => by positivity) chsum_yb
  have hT : chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ 2) chYb =
      Real.sqrt (2 * π) / 2 * (0 * chJc 6 chYb + 1 * chJc 5 chYb + 2 * Real.sqrt (1202 / 91) * chJc 4 chYb +
        Real.sqrt (1202 / 91) ^ 2 * chJc 3 chYb + 0 * chJc 2 chYb) := by
    rw [← ch_chiTail_poly 0 1 (2 * Real.sqrt (1202 / 91)) (Real.sqrt (1202 / 91) ^ 2) 0 chsum_yb]
    congr 1; funext r; ring
  have hck : 0 ≤ chCk := by unfold chCk; positivity
  have hpi : 0 ≤ (2 * π) ^ (-((2 : ℕ) : ℝ) / 2) := by positivity
  have hE := ch_facet_sum
  have hs2 : Real.sqrt (1202 / 91) ^ 2 = 1202 / 91 := Real.sq_sqrt (by norm_num)
  calc _ ≤ chCk ^ 2 * (2 * π) ^ (-((2 : ℕ) : ℝ) / 2) * (28812 / 10000 * 10 ^ 18) *
        chChiTail (fun r => (r + Real.sqrt (1202 / 91)) ^ 2) chYb := by
        gcongr
    _ = chCk ^ 2 * (2 * π) ^ (-(2 : ℝ) / 2) * (28812 / 10000 * 10 ^ 18) *
        (Real.sqrt (2 * π) / 2 * (chJc 5 chYb + 2 * Real.sqrt (1202 / 91) * chJc 4 chYb +
          1202 / 91 * chJc 3 chYb)) := by
        rw [hT, hs2]; push_cast; ring
    _ ≤ _ := ch_num_facet

private lemma chsum_dim0 (hX : IsMIQField P X) :
    ∑ J ∈ Finset.univ.filter (fun J : Face => faceDim J = 0), faceVol J * riceDensity P X J xThr ≤
      ENNReal.ofReal (1 / 10 ^ 24) := by
  obtain ⟨hv, -⟩ := chsum_v
  have hterm : ∀ J ∈ Finset.univ.filter (fun J : Face => faceDim J = 0),
      faceVol J * riceDensity P X J xThr ≤
        ENNReal.ofReal (chFaceVolR J * (Real.exp (-(chYb ^ 2) / 2) * (1 + chYb ^ 2 / 2))) := by
    intro J hJ
    have h0 : faceDim J = 0 := (Finset.mem_filter.1 hJ).2
    refine (chsum_face hX J).trans ?_
    have hG : chGram J = 1 := by
      have : IsEmpty (FreeIdx J) := Fintype.card_eq_zero_iff.mp h0
      unfold chGram
      exact Matrix.det_isEmpty
    have hp : chPref J = 1 := by
      unfold chPref; rw [h0, hG]; simp
    rw [hp, ch_vertex J h0 hv, mul_one, ← ENNReal.ofReal_mul (ch_faceVolR_nonneg J)]
  have hE : 0 ≤ Real.exp (-(chYb ^ 2) / 2) * (1 + chYb ^ 2 / 2) := by
    have : 0 ≤ chYb ^ 2 / 2 := by positivity
    positivity
  calc _ ≤ ∑ J ∈ Finset.univ.filter (fun J : Face => faceDim J = 0),
        ENNReal.ofReal (chFaceVolR J * (Real.exp (-(chYb ^ 2) / 2) * (1 + chYb ^ 2 / 2))) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ J ∈ Finset.univ.filter (fun J : Face => faceDim J = 0),
        chFaceVolR J * (Real.exp (-(chYb ^ 2) / 2) * (1 + chYb ^ 2 / 2))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro J _
        exact mul_nonneg (ch_faceVolR_nonneg J) hE
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_mul, ch_vertex_count]
        exact ch_num_vertex

private lemma chsum_J_nonneg (n : ℕ) {y : ℝ} (hy : 0 < y) : 0 ≤ chJc n y := by
  rw [← ch_J_tail n hy.le]
  refine setIntegral_nonneg measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hy.trans hr
  have : 0 ≤ chPhi r := gaussianPDFReal_nonneg _ _ _
  positivity

private lemma chsum_PE : ∑ i, chPeDir i ≤ 2 / 10 ^ 5 := by
  have h0a := ch_num_pe_0_80
  have h0b := ch_num_pe_0_120
  have h0l := ch_num_pe_0_lo
  have h2a := ch_num_pe_2_0
  have h2b := ch_num_pe_2_40
  have h2h := ch_num_pe_2_hi
  have h1 := ch_num_pe_1
  have h8 := ch_num_phibar8
  have e0 : chPeChunk chYb (chCaq 0 0) (chSp 0) 0 160 =
      chPeChunk chYb (chCaq 0 0) (chSp 0) 0 80 + chPeChunk chYb (chCaq 0 0) (chSp 0) 80 120 +
        chPeChunk chYb (chCaq 0 0) (chSp 0) 120 160 := by
    unfold chPeChunk
    rw [Finset.sum_Ico_consecutive _ (by norm_num) (by norm_num),
      Finset.sum_Ico_consecutive _ (by norm_num) (by norm_num)]
  have e2 : chPeChunk chYb (chCaq 2 2) (chSp 2) 0 160 =
      chPeChunk chYb (chCaq 2 2) (chSp 2) 0 40 + chPeChunk chYb (chCaq 2 2) (chSp 2) 40 80 +
        chPeChunk chYb (chCaq 2 2) (chSp 2) 80 160 := by
    unfold chPeChunk
    rw [Finset.sum_Ico_consecutive _ (by norm_num) (by norm_num),
      Finset.sum_Ico_consecutive _ (by norm_num) (by norm_num)]
  rw [Fin.sum_univ_three]
  unfold chPeDir
  rw [e0, e2]
  linarith

private lemma chsum_dim3 (hX : IsMIQField P X) :
    ∑ J ∈ Finset.univ.filter (fun J : Face => faceDim J = 3), faceVol J * riceDensity P X J xThr ≤
      ENNReal.ofReal (99938 / 10 ^ 7) := by
  have hfil : Finset.univ.filter (fun J : Face => faceDim J = 3) = {chJint} := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => ch_faceDim_three J h, fun h => h ▸ ch_faceDim_int⟩
  rw [hfil, Finset.sum_singleton]
  obtain ⟨hv, -⟩ := chsum_v
  obtain ⟨hK1l, hK1u'⟩ := ch_num_K1
  have hK1u : chK1 ≤ -(110317 / 10000) := by linarith
  obtain ⟨hK20, hK2u⟩ := ch_num_K2
  have hint := ch_interior (PEb := 2 / 10 ^ 5) (sv := 53635 / 10000) ch_num_sp chsum_PE
    (by norm_num) ch_num_var (by unfold chYb; linarith) hK20
  set c : ℝ := Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb with hc
  set B : ℝ := (2 / 10 ^ 5 : ℝ) ^ ((9 : ℝ) / 10) with hB
  have hB0 : 0 ≤ B := Real.rpow_nonneg (by norm_num) _
  have hTa : chChiTail (fun r => r ^ 3 + chK1 * r + chK2 / r) chYb =
      Real.sqrt (2 * π) / 2 * (1 * chJc 6 chYb + 0 * chJc 5 chYb + chK1 * chJc 4 chYb +
        0 * chJc 3 chYb + chK2 * chJc 2 chYb) := by
    rw [← ch_chiTail_poly 1 0 chK1 0 chK2 chsum_yb]
    congr 1; funext r; ring
  have hTb : chChiTail (fun r => (r + c) ^ 3) chYb =
      Real.sqrt (2 * π) / 2 * (1 * chJc 6 chYb + 3 * c * chJc 5 chYb + 3 * c ^ 2 * chJc 4 chYb +
        c ^ 3 * chJc 3 chYb + 0 * chJc 2 chYb) := by
    rw [← ch_chiTail_poly 1 (3 * c) (3 * c ^ 2) (c ^ 3) 0 chsum_yb]
    congr 1; funext r; ring
  have hJ4 := chsum_J_nonneg 4 chsum_yb
  have hJ2 := chsum_J_nonneg 2 chsum_yb
  have hs : 0 ≤ Real.sqrt (2 * π) := Real.sqrt_nonneg _
  have hvol : 0 ≤ volgK := by
    unfold volgK sqrtDetG fHi fLo tauSD Tspan
    positivity
  have hck : 0 ≤ chCk := by unfold chCk; positivity
  have hA : 0 ≤ volgK * chCk ^ 3 * (2 * π) ^ (-(3 : ℝ) / 2) := by positivity
  have hTa_le : chChiTail (fun r => r ^ 3 + chK1 * r + chK2 / r) chYb ≤
      Real.sqrt (2 * π) / 2 *
        (chJc 6 chYb - 110317 / 10000 * chJc 4 chYb + 330834 / 10000 * chJc 2 chYb) := by
    rw [hTa]
    have h1 : chK1 * chJc 4 chYb ≤ -(110317 / 10000) * chJc 4 chYb :=
      mul_le_mul_of_nonneg_right hK1u hJ4
    have h2 : chK2 * chJc 2 chYb ≤ 330834 / 10000 * chJc 2 chYb :=
      mul_le_mul_of_nonneg_right hK2u hJ2
    have : 0 ≤ Real.sqrt (2 * π) / 2 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ this
    linarith
  have hmain := ch_num_main
  have hcorr := ch_num_corr
  refine (chsum_face hX chJint).trans ?_
  have hd : chMw.det ≠ 0 := by
    intro h0
    have := ch_gram_pos chJint
    rw [ch_gram_int, h0] at this
    norm_num at this
  have hvolg := ch_volg_int
  have hpref : chFaceVolR chJint * chPref chJint * chMw.det ^ 2 =
      volgK * chCk ^ 3 * (2 * π) ^ (-(3 : ℝ) / 2) := by
    unfold chPref
    rw [ch_faceDim_int, ch_gram_int, Real.sqrt_sq_eq_abs, ← hvolg]
    have ha : 0 < |chMw.det| := abs_pos.2 hd
    have : chMw.det ^ 2 = |chMw.det| ^ 2 := (sq_abs _).symm
    rw [this]
    push_cast
    field_simp
  have hnn : 0 ≤ volgK * chCk ^ 3 * (2 * π) ^ (-(3 : ℝ) / 2) := hA
  calc _ ≤ ENNReal.ofReal (chFaceVolR chJint * chPref chJint) *
        (ENNReal.ofReal (chMw.det ^ 2) *
          ENNReal.ofReal (chChiTail (fun r => r ^ 3 + chK1 * r + chK2 / r) chYb +
            (2 / 10 ^ 5 : ℝ) ^ ((9 : ℝ) / 10) *
              chChiTail (fun r => (r + Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb) ^ 3) chYb)) := by
        rw [ch_intFace]
        gcongr
    _ = ENNReal.ofReal (volgK * chCk ^ 3 * (2 * π) ^ (-(3 : ℝ) / 2) *
          (chChiTail (fun r => r ^ 3 + chK1 * r + chK2 / r) chYb +
            (2 / 10 ^ 5 : ℝ) ^ ((9 : ℝ) / 10) *
              chChiTail (fun r => (r + Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb) ^ 3) chYb)) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (ch_faceVolR_nonneg _) (chsum_pref_nonneg _)),
          ← mul_assoc, hpref]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hcorr' : volgK * chCk ^ 3 * (2 * π) ^ (-(3 : ℝ) / 2) *
            (B * (Real.sqrt (2 * π) / 2 * (chJc 6 chYb + 3 * c * chJc 5 chYb + 3 * c ^ 2 * chJc 4 chYb +
              c ^ 3 * chJc 3 chYb))) ≤ 43 / 10 ^ 7 := hcorr
        have hTb2 : chChiTail (fun r => (r + c) ^ 3) chYb =
            Real.sqrt (2 * π) / 2 * (chJc 6 chYb + 3 * c * chJc 5 chYb + 3 * c ^ 2 * chJc 4 chYb +
              c ^ 3 * chJc 3 chYb) := by
          rw [hTb]; ring
        have e3 : chChiTail (fun r => (r + Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb) ^ 3) chYb =
            chChiTail (fun r => (r + c) ^ 3) chYb := by
          congr 1; funext r; rw [hc]; ring
        rw [e3, hTb2]
        have h1 := mul_le_mul_of_nonneg_left hTa_le hA
        rw [mul_add, ← hB]
        linarith

theorem ch_sum_le (hX : IsMIQField P X) :
    ∑ J : Face, faceVol J * riceDensity P X J xThr ≤ ENNReal.ofReal (1 / 100) := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset Face))
    (t := Finset.range 4) (g := fun J : Face => faceDim J)
    (fun J _ => Finset.mem_range.2 (Nat.lt_succ_of_le (ch_faceDim_le J)))
    (fun J : Face => faceVol J * riceDensity P X J xThr)
  rw [← hfib]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 := chsum_dim0 hX
  have h1 := chsum_dim1 hX
  have h2 := chsum_dim2 hX
  have h3 := chsum_dim3 hX
  calc _ ≤ ENNReal.ofReal (1 / 10 ^ 24) + ENNReal.ofReal (1 / 10 ^ 13) +
        ENNReal.ofReal (29 / 10 ^ 8) + ENNReal.ofReal (99938 / 10 ^ 7) := by gcongr
    _ = ENNReal.ofReal (1 / 10 ^ 24 + 1 / 10 ^ 13 + 29 / 10 ^ 8 + 99938 / 10 ^ 7) := by
        rw [ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_add (by norm_num) (by norm_num)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by norm_num)

end GwPaper.Cr
