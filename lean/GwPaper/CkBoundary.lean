-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkKin
import GwPaper.CdVolK
import GwPaper.CiKbox

/-!
# CkBoundary: `P(θ₀ ∈ ckKin) ≥ 1 - 4·10⁻⁵` for `θ₀ ~ U(K)`

## Plan
* `ck_slab_num` (numeric leaf, value 3.1486e-5 · vol(K)): unfold `ckSlab`, `ckH*`, `chMw`,
  `Tspan`, `tauSD`, `fLo`, `fHi`; the terms with `h₂` dominate; `π` cancels only partly: use `Real.pi_gt_three`
  (`h_i ≤` value at `π = 3`, all `h_i` are `∝ 1/π`) and `√3, √5, √7` bounds (`Real.sqrt_le_sqrt`, `Real.le_sqrt`), then
  `norm_num`/`nlinarith`.
* `ck_unifK_kin`: `unifK ckKin = 1 - unifK (K \ ckKin)` (`ci_unifK_ae_mem`, `measure_compl`, `ck_kin_closed.measurableSet`),
  `unifK (K \ ckKin) = vol(K \ ckKin)/vol K ≤ ckSlab / vol K` (`cd_volume_Kbox_toReal`, `ck_vol_K_diff`), `ck_slab_num`.
Expected 60-140 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma ckb_c00 : chMw 0 0 = π * Tspan / Real.sqrt 3 := by simp [chMw]
private lemma ckb_c11 : chMw 1 1 = π * Tspan ^ 2 / (6 * Real.sqrt 5) := by simp [chMw]
private lemma ckb_c22 : chMw 2 2 = π * Tspan ^ 3 / (60 * Real.sqrt 7) := by simp [chMw]
private lemma ckb_c20 : chMw 2 0 = π * Tspan ^ 3 / (40 * Real.sqrt 3) := by simp [chMw]

private lemma ckb_T : Tspan = 31536000 := by norm_num [Tspan]
private lemma ckb_tau : tauSD = 10414008000 := by norm_num [tauSD]

private lemma ckb_pi : (3 : ℝ) < π := Real.pi_gt_three

private lemma ckb_s3 : Real.sqrt 3 ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num
private lemma ckb_s3' : 1.7 ≤ Real.sqrt 3 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
private lemma ckb_s5 : Real.sqrt 5 ≤ 2.25 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num
private lemma ckb_s7 : Real.sqrt 7 ≤ 2.6458 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

private lemma ckb_H_nonneg : 0 ≤ ckH0 ∧ 0 ≤ ckH1 ∧ 0 ≤ ckH2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ckH0
    rw [ckb_c20, ckb_c22, ckb_c00, ckb_T]
    have := ckb_s3'
    positivity
  · unfold ckH1
    rw [ckb_c11, ckb_T]
    have := ckb_s5
    positivity
  · unfold ckH2
    rw [ckb_c22, ckb_T]
    positivity

private lemma ckb_H0 : ckH0 ≤ 1 / 10 ^ 7 := by
  have hp := ckb_pi
  have hr : chMw 2 0 / chMw 2 2 = 3 / 2 * Real.sqrt 7 / Real.sqrt 3 := by
    rw [ckb_c20, ckb_c22]
    have : Real.sqrt 3 ≠ 0 := by positivity
    have : Real.sqrt 7 ≠ 0 := by positivity
    have : Tspan ≠ 0 := by rw [ckb_T]; norm_num
    field_simp
    ring
  have hr' : 1 + chMw 2 0 / chMw 2 2 ≤ 5 := by
    rw [hr]
    have h7 := ckb_s7
    have h3 := ckb_s3'
    have : 3 / 2 * Real.sqrt 7 / Real.sqrt 3 ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hc0 : Tspan * 3 / 2 ≤ chMw 0 0 := by
    rw [ckb_c00, ckb_T, le_div_iff₀ (by linarith [ckb_s3'])]
    nlinarith [ckb_s3]
  unfold ckH0
  rw [ckb_T] at hc0
  calc 9 / 20 * (1 + chMw 2 0 / chMw 2 2) / chMw 0 0 ≤ 9 / 20 * 5 / chMw 0 0 := by
        gcongr
    _ ≤ 9 / 20 * 5 / (31536000 * 3 / 2) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hc0
    _ ≤ 1 / 10 ^ 7 := by norm_num


private lemma ckb_H1 : ckH1 ≤ 1 / 10 ^ 14 := by
  have hc11 : Tspan ^ 2 / 5 ≤ chMw 1 1 := by
    rw [ckb_c11, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg Tspan) (sub_nonneg.2 ckb_s5), sq_nonneg Tspan, ckb_pi,
      mul_nonneg (sq_nonneg Tspan) (sub_nonneg.2 ckb_pi.le)]
  unfold ckH1
  calc 9 / 20 / chMw 1 1 ≤ 9 / 20 / (Tspan ^ 2 / 5) :=
        div_le_div_of_nonneg_left (by norm_num) (by rw [ckb_T]; norm_num) hc11
    _ ≤ 1 / 10 ^ 14 := by rw [ckb_T]; norm_num

private lemma ckb_H2 : ckH2 ≤ 77 / 10 ^ 23 := by
  have hp : (3 : ℝ) < π := Real.pi_gt_three
  have h7p : 0 < Real.sqrt 7 := Real.sqrt_pos.2 (by norm_num)
  have e : ckH2 = 27 * Real.sqrt 7 / (π * Tspan ^ 3) := by
    unfold ckH2
    rw [ckb_c22]
    have : Tspan ≠ 0 := by rw [ckb_T]; norm_num
    have : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [e, ckb_T]
  calc 27 * Real.sqrt 7 / (π * 31536000 ^ 3) ≤ 27 * 2.6458 / (3 * 31536000 ^ 3) := by
        apply div_le_div₀ (by norm_num) (by nlinarith [ckb_s7]) (by positivity) (by nlinarith)
    _ ≤ 77 / 10 ^ 23 := by norm_num

private lemma ckb_poly (h0 h1 h2 : ℝ) (n0 : 0 ≤ h0)
    (b0 : h0 ≤ 1 / 10 ^ 7) (b1 : h1 ≤ 1 / 10 ^ 14) (b2 : h2 ≤ 77 / 10 ^ 23) :
    5 * ((fLo + h0) ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3) + 5 * (fHi ^ 3 - (fHi - h0) ^ 3) / (3 * tauSD ^ 3) +
    h1 * (5 * (fHi ^ 2 - fLo ^ 2) / (2 * tauSD ^ 2)) +
    (h1 + h0 / tauSD) * (5 * (fHi ^ 2 - fLo ^ 2) / (2 * tauSD ^ 2)) +
    h2 * ((fHi ^ 2 - fLo ^ 2) / (2 * tauSD)) +
    (h2 + 5 * h0 / tauSD ^ 2) * ((fHi ^ 2 - fLo ^ 2) / (2 * tauSD)) ≤
    1 / 25000 * (5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3)) := by
  rw [show fLo = 20 from rfl, show fHi = 1500 from rfl, ckb_tau]
  have hb : 5 * ((20 + (1 / 10 ^ 7 : ℝ)) ^ 3 - 20 ^ 3) / (3 * 10414008000 ^ 3) +
      5 * (1500 ^ 3 - (1500 - (1 / 10 ^ 7 : ℝ)) ^ 3) / (3 * 10414008000 ^ 3) +
      1 / 10 ^ 14 * (5 * (1500 ^ 2 - 20 ^ 2) / (2 * 10414008000 ^ 2)) +
      (1 / 10 ^ 14 + (1 / 10 ^ 7) / 10414008000) * (5 * (1500 ^ 2 - 20 ^ 2) / (2 * 10414008000 ^ 2)) +
      77 / 10 ^ 23 * ((1500 ^ 2 - 20 ^ 2) / (2 * 10414008000)) +
      (77 / 10 ^ 23 + 5 * (1 / 10 ^ 7) / 10414008000 ^ 2) * ((1500 ^ 2 - 20 ^ 2) / (2 * 10414008000)) ≤
      1 / 25000 * (5 * (1500 ^ 3 - 20 ^ 3) / (3 * 10414008000 ^ 3)) := by
    norm_num
  refine le_trans ?_ hb
  gcongr

theorem ck_slab_num : ckSlab ≤ (ckEps : ℝ) * (5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3)) := by
  obtain ⟨n0, -, -⟩ := ckb_H_nonneg
  have e : (ckEps : ℝ) = 1 / 25000 := by unfold ckEps; norm_num
  rw [e]
  unfold ckSlab
  exact ckb_poly ckH0 ckH1 ckH2 n0 ckb_H0 ckb_H1 ckb_H2

theorem ck_unifK_kin : 1 - (ckEps : ℝ) ≤ (unifK ckKin).toReal := by
  have hVt : volume Kbox ≠ ⊤ := ci_kbox_vol_ne_top
  have hVr : 0 < (volume Kbox).toReal := cd_volume_Kbox_pos
  have hK : MeasurableSet ckKin := ck_kin_closed.measurableSet
  have hsplit : volume (Kbox ∩ ckKin) + volume (Kbox \ ckKin) = volume Kbox :=
    measure_inter_add_sdiff Kbox hK
  have hu : unifK ckKin = (volume Kbox)⁻¹ * volume (Kbox ∩ ckKin) := by
    unfold unifK
    rw [smul_apply, Measure.restrict_apply hK, Set.inter_comm, smul_eq_mul]
  have hA_ne : volume (Kbox ∩ ckKin) ≠ ⊤ := ne_top_of_le_ne_top hVt (measure_mono inter_subset_left)
  have hW_ne : volume (Kbox \ ckKin) ≠ ⊤ := ne_top_of_le_ne_top hVt (measure_mono sdiff_subset)
  have hreal : (volume (Kbox ∩ ckKin)).toReal = (volume Kbox).toReal - (volume (Kbox \ ckKin)).toReal := by
    rw [← hsplit, ENNReal.toReal_add hA_ne hW_ne]; ring
  have hWle : (volume (Kbox \ ckKin)).toReal ≤ (ckEps : ℝ) * (volume Kbox).toReal := by
    have h1 : volume (Kbox \ ckKin) ≤ ENNReal.ofReal ckSlab := ck_vol_K_diff
    have h2 : (volume (Kbox \ ckKin)).toReal ≤ (ENNReal.ofReal ckSlab).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal'] at h2
    rw [cd_volume_Kbox_toReal]
    have hε : (0 : ℝ) ≤ (ckEps : ℝ) := by unfold ckEps; norm_num
    have hpos : 0 ≤ 5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3) := by
      rw [← cd_volume_Kbox_toReal]; exact ENNReal.toReal_nonneg
    exact h2.trans (max_le ck_slab_num (mul_nonneg hε hpos))
  rw [hu, ENNReal.toReal_mul, ENNReal.toReal_inv, hreal]
  have hV' : (volume Kbox).toReal ≠ 0 := hVr.ne'
  have key : (volume Kbox).toReal⁻¹ * ((volume Kbox).toReal - (volume (Kbox \ ckKin)).toReal) =
      1 - (volume (Kbox \ ckKin)).toReal / (volume Kbox).toReal := by
    field_simp
  rw [key]
  have hq : (volume (Kbox \ ckKin)).toReal / (volume Kbox).toReal ≤ (ckEps : ℝ) :=
    (div_le_iff₀ hVr).2 (by linarith [hWle])
  linarith

end GwPaper.Cr
