-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs
import GwPaper.NvMain

/-!
# Ch: numeric leaf, interior main term  [Nv]

`volgK · c³ (2π)^{-3/2} · √(2π)/2 · (J₆ - 11.0317 J₄ + 33.0834 J₂)(ȳ) ≤ 0.0099895` (value 0.00998936662;
U11's interior main term at 130.73 is 0.00998898 with U5's facet areas; the difference is the level `ȳ² = 130.72995`).
`volgK = π³T⁶/√13608000 · 5(f₁³ - f₀³)/(3τ³) = 4.11775e22`.

## Proof plan
Gaussian tail moments at `ȳ = 11.43372`: `chJc n ȳ` unfolds to a polynomial in `ȳ` times `φ(ȳ)` plus (even `n`) a
multiple of `Φ̄(ȳ)`; enclosures `φ(ȳ) = e^{-ȳ²/2}/√(2π)` (`ȳ²/2 = 65.36497…`, exact rational) and `Φ̄(ȳ)` (Mills-ratio
bounds `φ(z)(1/z - 1/z³) ≤ Φ̄(z) ≤ φ(z)(1/z - 1/z³ + 3/z⁵)` suffice at this precision, provable by integration by parts,
or the Nv toolkit `NvGaussTail`), `π` (`Real.pi_gt_d6`, `Real.pi_lt_d6`), `√(2π)` cancels against `(2π)^{-k/2}` up to
rpow bookkeeping (`Real.rpow_neg`, `Real.rpow_natCast`, `Real.sqrt_eq_rpow`). `exp(-65.36…)` from `Real.exp_bound`-type
Taylor bounds after range reduction (`exp(-x) = exp(-x/64)^64`) or `NvExpIv`. `norm_num` for the rest.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

open GwPaper.Nv (NvExpr)

private lemma chnm_phibar_eq (z : ℝ) : chPhibar z = 1 - GwPaper.Nv.Phi z := by
  unfold chPhibar GwPaper.Nv.Phi
  rw [ProbabilityTheory.cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

private lemma chnm_phibar_le {z : ℝ} (hz : 0 < z) : chPhibar z ≤ chPhi z / z := by
  rw [chnm_phibar_eq]; exact GwPaper.Nv.one_sub_Phi_le_mills hz

private lemma chnm_phi (y : ℝ) : chPhi y = Real.exp (-(y ^ 2 / 2)) / Real.sqrt (2 * π) :=
  GwPaper.Nv.gaussPdf_eq y

private lemma chnm_rpow : (2 * π) ^ (-(3 : ℝ) / 2) = 1 / (2 * π * Real.sqrt (2 * π)) := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have : (2 * π) ^ ((3 : ℝ) / 2) = (2 * π) * Real.sqrt (2 * π) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h2, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [neg_div, Real.rpow_neg h2.le, this, one_div]

open GwPaper.Nv in
private def chnmY : NvExpr := .rat 1143372 100000
open GwPaper.Nv in
private def chnmV : NvExpr :=
  .mul (.div (.mul (.npow .pi 3) (.npow (.rat (365 * 86400) 1) 6)) (.sqrt (.rat 13608000 1)))
    (.div (.mul (.rat 5 1) (.sub (.npow (.rat 1500 1) 3) (.npow (.rat 20 1) 3)))
      (.mul (.rat 3 1) (.npow (.rat (330 * 36525 * 864) 1) 3)))
open GwPaper.Nv in
private def chnmC3 : NvExpr := .npow (.add (.rat 1 1) (.rat 1 (10 ^ 6))) 3
open GwPaper.Nv in
private def chnmQ : NvExpr :=
  .add (.add (.sub (.add (.add (.npow chnmY 5) (.mul (.rat 5 1) (.npow chnmY 3))) (.mul (.rat 15 1) chnmY))
    (.mul (.rat 110317 10000) (.add (.npow chnmY 3) (.mul (.rat 3 1) chnmY))))
    (.mul (.rat 330834 10000) chnmY))
    (.div (.add (.sub (.rat 15 1) (.mul (.rat 3 1) (.rat 110317 10000))) (.rat 330834 10000)) chnmY)
open GwPaper.Nv in
private def chnmE : NvExpr := .exp (.neg (.div (.npow chnmY 2) (.rat 2 1)))

/-- the numeric core, as a plain real inequality -/
private lemma chnm_core :
    volgK * chCk ^ 3 * (2 * π) ^ (-(3 : ℝ) / 2) *
      (Real.sqrt (2 * π) / 2 *
      (((chYb ^ 5 + 5 * chYb ^ 3 + 15 * chYb - 110317 / 10000 * (chYb ^ 3 + 3 * chYb)
          + 330834 / 10000 * chYb) + (15 - 3 * (110317 / 10000) + 330834 / 10000) / chYb) *
      (Real.exp (-(chYb ^ 2 / 2)) / Real.sqrt (2 * π)))) ≤ 99895 / 10 ^ 7 := by
  have hs : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  have hpi : 0 < π := Real.pi_pos
  rw [chnm_rpow]
  have e : volgK * chCk ^ 3 * (1 / (2 * π * Real.sqrt (2 * π))) *
      (Real.sqrt (2 * π) / 2 *
      (((chYb ^ 5 + 5 * chYb ^ 3 + 15 * chYb - 110317 / 10000 * (chYb ^ 3 + 3 * chYb)
          + 330834 / 10000 * chYb) + (15 - 3 * (110317 / 10000) + 330834 / 10000) / chYb) *
      (Real.exp (-(chYb ^ 2 / 2)) / Real.sqrt (2 * π)))) =
      volgK * chCk ^ 3 / (4 * π) * ((chYb ^ 5 + 5 * chYb ^ 3 + 15 * chYb - 110317 / 10000 * (chYb ^ 3 + 3 * chYb)
          + 330834 / 10000 * chYb) + (15 - 3 * (110317 / 10000) + 330834 / 10000) / chYb) *
      Real.exp (-(chYb ^ 2 / 2)) / Real.sqrt (2 * π) := by
    field_simp
    ring
  rw [e]
  unfold volgK sqrtDetG fHi fLo tauSD Tspan chCk chYb
  have h := GwPaper.Nv.nv_le (p := 256)
    (e := .div (.mul (.mul (.div (.mul chnmV chnmC3) (.mul (.rat 4 1) .pi)) chnmQ) chnmE) (.sqrt (.mul (.rat 2 1) .pi)))
    (n := 99895) (d := 10 ^ 7) (by decide +kernel)
  simp only [NvExpr.eval, chnmV, chnmC3, chnmQ, chnmE, chnmY] at h
  norm_num at h ⊢
  exact h

theorem ch_num_main :
    volgK * chCk ^ 3 * (2 * π) ^ (-(3 : ℝ) / 2) *
        (Real.sqrt (2 * π) / 2 *
          (chJc 6 chYb - 110317 / 10000 * chJc 4 chYb + 330834 / 10000 * chJc 2 chYb)) ≤
      99895 / 10 ^ 7 := by
  refine le_trans ?_ chnm_core
  have hy : (0 : ℝ) < chYb := by unfold chYb; norm_num
  have hA := chnm_phibar_le hy
  have h2 : chJc 2 chYb = chYb * chPhi chYb + chPhibar chYb := by simp [chJc]
  have h4 : chJc 4 chYb = chYb ^ 3 * chPhi chYb + 3 * chJc 2 chYb := by simp [chJc]; norm_num
  have h6 : chJc 6 chYb = chYb ^ 5 * chPhi chYb + 5 * chJc 4 chYb := by simp [chJc]; norm_num
  have hE : chJc 6 chYb - 110317 / 10000 * chJc 4 chYb + 330834 / 10000 * chJc 2 chYb ≤
      ((chYb ^ 5 + 5 * chYb ^ 3 + 15 * chYb - 110317 / 10000 * (chYb ^ 3 + 3 * chYb)
          + 330834 / 10000 * chYb) + (15 - 3 * (110317 / 10000) + 330834 / 10000) / chYb) * chPhi chYb := by
    rw [h6, h4, h2]
    have : (15 - 3 * (110317 / 10000) + 330834 / 10000 : ℝ) * chPhibar chYb ≤
        (15 - 3 * (110317 / 10000) + 330834 / 10000) * (chPhi chYb / chYb) :=
      mul_le_mul_of_nonneg_left hA (by norm_num)
    have e : (15 - 3 * (110317 / 10000) + 330834 / 10000 : ℝ) * (chPhi chYb / chYb) =
        (15 - 3 * (110317 / 10000) + 330834 / 10000) / chYb * chPhi chYb := by ring
    nlinarith
  have hpos : 0 ≤ volgK * chCk ^ 3 * (2 * π) ^ (-(3 : ℝ) / 2) * (Real.sqrt (2 * π) / 2) := by
    have : 0 ≤ volgK := by
      unfold volgK sqrtDetG fHi fLo tauSD Tspan
      positivity
    unfold chCk
    positivity
  have h := mul_le_mul_of_nonneg_left hE hpos
  rw [chnm_phi] at h
  calc _ = volgK * chCk ^ 3 * (2 * π) ^ (-(3 : ℝ) / 2) * (Real.sqrt (2 * π) / 2) *
        (chJc 6 chYb - 110317 / 10000 * chJc 4 chYb + 330834 / 10000 * chJc 2 chYb) := by ring
    _ ≤ _ := h
    _ = _ := by ring

end GwPaper.Cr
