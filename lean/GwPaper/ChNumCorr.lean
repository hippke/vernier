-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs
import GwPaper.NvMain

/-!
# Ch: numeric leaf, interior Hölder correction  [Nv]

`volgK · c³ (2π)^{-3/2} · (2·10⁻⁵)^{9/10} · √(2π)/2 · (J₆ + 3C J₅ + 3C² J₄ + C³ J₃)(ȳ) ≤ 4.3e-6`,
`C = √5.3635 · A₃₀ + R₃₀/ȳ = 10.02205` (`A₃₀ = (29!!)^{1/30} = 3.36040`, `R₃₀ = 25.60736`); value 4.19374e-6
(U7/U11: 3.595e-6 with the finer cells `1/50`).

## Proof plan
Gaussian tail moments at `ȳ = 11.43372`: `chJc n ȳ` unfolds to a polynomial in `ȳ` times `φ(ȳ)` plus (even `n`) a
multiple of `Φ̄(ȳ)`; enclosures `φ(ȳ) = e^{-ȳ²/2}/√(2π)` (`ȳ²/2 = 65.36497…`, exact rational) and `Φ̄(ȳ)` (Mills-ratio
bounds `φ(z)(1/z - 1/z³) ≤ Φ̄(z) ≤ φ(z)(1/z - 1/z³ + 3/z⁵)` suffice at this precision, provable by integration by parts,
or the Nv toolkit `NvGaussTail`), `π` (`Real.pi_gt_d6`, `Real.pi_lt_d6`), `√(2π)` cancels against `(2π)^{-k/2}` up to
rpow bookkeeping (`Real.rpow_neg`, `Real.rpow_natCast`, `Real.sqrt_eq_rpow`). `exp(-65.36…)` from `Real.exp_bound`-type
Taylor bounds after range reduction (`exp(-x) = exp(-x/64)^64`) or `NvExpIv`. `norm_num` for the rest.
`A₃₀ ≤ 3.3604` and `R₃₀ ≤ 25.6074` from `x^{1/30} ≤ b ⟸ x ≤ b^{30}` (`Real.rpow_le_rpow_left_iff`/`Real.rpow_inv_le_iff`,
`norm_num` on the integer products); `(2·10⁻⁵)^{9/10} ≤ 5.86e-5` likewise (`x^{9/10} ≤ b ⟸ x⁹ ≤ b^{10}`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

open GwPaper.Nv (NvExpr)

private lemma chnc_phibar_eq (z : ℝ) : chPhibar z = 1 - GwPaper.Nv.Phi z := by
  unfold chPhibar GwPaper.Nv.Phi
  rw [ProbabilityTheory.cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

private lemma chnc_phibar_le {z : ℝ} (hz : 0 < z) : chPhibar z ≤ chPhi z / z := by
  rw [chnc_phibar_eq]; exact GwPaper.Nv.one_sub_Phi_le_mills hz

private lemma chnc_phibar_nonneg (z : ℝ) : 0 ≤ chPhibar z := by
  unfold chPhibar; exact measureReal_nonneg

private lemma chnc_phi (y : ℝ) : chPhi y = Real.exp (-(y ^ 2 / 2)) / Real.sqrt (2 * π) :=
  GwPaper.Nv.gaussPdf_eq y

private lemma chnc_phi_pos (y : ℝ) : 0 < chPhi y := by
  rw [chnc_phi]; have : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  positivity

private lemma chnc_rpow : (2 * π) ^ (-(3 : ℝ) / 2) = 1 / (2 * π * Real.sqrt (2 * π)) := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have : (2 * π) ^ ((3 : ℝ) / 2) = (2 * π) * Real.sqrt (2 * π) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h2, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [neg_div, Real.rpow_neg h2.le, this, one_div]

/-- `x ≤ b^n → x^{1/n} ≤ b` -/
private lemma chnc_root_le {x b : ℝ} (n : ℕ) (hn : n ≠ 0) (hx : 0 ≤ x) (hb : 0 ≤ b) (h : x ≤ b ^ n) :
    x ^ ((1 : ℝ) / n) ≤ b := by
  calc x ^ ((1 : ℝ) / n) ≤ (b ^ n) ^ ((1 : ℝ) / n) :=
        Real.rpow_le_rpow hx h (by positivity)
    _ = b := by rw [one_div]; exact Real.pow_rpow_inv_natCast hb hn

private lemma chnc_A30 : chA30 ≤ 33604 / 10000 := by
  unfold chA30
  have := chnc_root_le (x := ∏ k ∈ Finset.range 15, (2 * (k : ℝ) + 1)) (b := 33604 / 10000) 30
    (by norm_num) (by positivity) (by norm_num) (by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  simpa using this

private lemma chnc_R30 : chR30 ≤ 256074 / 10000 := by
  unfold chR30
  have := chnc_root_le (x := ∏ k ∈ Finset.range 30, (3 + 2 * (k : ℝ))) (b := 256074 / 10000) 30
    (by norm_num) (by positivity) (by norm_num) (by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  simpa using this

private lemma chnc_A30_nonneg : 0 ≤ chA30 := by
  unfold chA30; exact Real.rpow_nonneg (by positivity) _

private lemma chnc_R30_nonneg : 0 ≤ chR30 := by
  unfold chR30; exact Real.rpow_nonneg (by positivity) _

private lemma chnc_B : ((2 / 10 ^ 5 : ℝ) ^ ((9 : ℝ) / 10)) ≤ 5902 / 10 ^ 8 := by
  set x : ℝ := (2 / 10 ^ 5 : ℝ) ^ ((9 : ℝ) / 10) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (by norm_num) _
  have h10 : x ^ 10 = (2 / 10 ^ 5 : ℝ) ^ 9 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hc
  push Not at hc
  have : ((5902 / 10 ^ 8 : ℝ)) ^ 10 < x ^ 10 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  rw [h10] at this
  norm_num at this

private def chncCb : ℝ := 100224 / 10000

private lemma chnc_C : Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb ≤ chncCb := by
  have hs : Real.sqrt (53635 / 10000) ≤ 2316 / 1000 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have h1 : Real.sqrt (53635 / 10000) * chA30 ≤ 2316 / 1000 * (33604 / 10000) :=
    mul_le_mul hs chnc_A30 chnc_A30_nonneg (by norm_num)
  have hy : (0 : ℝ) < chYb := by unfold chYb; norm_num
  have h2 : chR30 / chYb ≤ (256074 / 10000) / chYb := div_le_div_of_nonneg_right chnc_R30 hy.le
  have h3 : (256074 / 10000 : ℝ) / chYb ≤ 22397 / 10000 := by
    unfold chYb; norm_num
  unfold chncCb
  linarith

private lemma chnc_C_nonneg : 0 ≤ Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb := by
  have hy : (0 : ℝ) < chYb := by unfold chYb; norm_num
  have := chnc_A30_nonneg; have := chnc_R30_nonneg
  positivity

private lemma chnc_S :
    chJc 6 chYb + 3 * (Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb) * chJc 5 chYb +
        3 * (Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb) ^ 2 * chJc 4 chYb +
        (Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb) ^ 3 * chJc 3 chYb ≤
      1327344 * chPhi chYb := by
  set C := Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb with hC
  have hC0 : 0 ≤ C := chnc_C_nonneg
  have hCb : C ≤ chncCb := chnc_C
  have hy : (0 : ℝ) < chYb := by unfold chYb; norm_num
  have hph := chnc_phi_pos chYb
  have hpb := chnc_phibar_nonneg chYb
  have hA := chnc_phibar_le hy
  have h1 : chJc 1 chYb = chPhi chYb := by simp [chJc]
  have h2 : chJc 2 chYb = chYb * chPhi chYb + chPhibar chYb := by simp [chJc]
  have h3 : chJc 3 chYb = chYb ^ 2 * chPhi chYb + 2 * chPhi chYb := by simp [chJc]; norm_num
  have h4 : chJc 4 chYb = chYb ^ 3 * chPhi chYb + 3 * chJc 2 chYb := by simp [chJc]; norm_num
  have h5 : chJc 5 chYb = chYb ^ 4 * chPhi chYb + 4 * chJc 3 chYb := by simp [chJc]; norm_num
  have h6 : chJc 6 chYb = chYb ^ 5 * chPhi chYb + 5 * chJc 4 chYb := by simp [chJc]; norm_num
  have j3 : 0 ≤ chJc 3 chYb := by rw [h3]; positivity
  have j4 : 0 ≤ chJc 4 chYb := by rw [h4, h2]; positivity
  have j5 : 0 ≤ chJc 5 chYb := by rw [h5, h3]; positivity
  have e3 : chJc 3 chYb = (chYb ^ 2 + 2) * chPhi chYb := by rw [h3]; ring
  have e5 : chJc 5 chYb = (chYb ^ 4 + 4 * chYb ^ 2 + 8) * chPhi chYb := by rw [h5, h3]; ring
  have e4 : chJc 4 chYb ≤ (chYb ^ 3 + 3 * chYb + 3 / chYb) * chPhi chYb := by
    rw [h4, h2]
    have : 3 * chPhibar chYb ≤ 3 * (chPhi chYb / chYb) := by linarith
    have e : 3 * (chPhi chYb / chYb) = 3 / chYb * chPhi chYb := by ring
    nlinarith
  have e6 : chJc 6 chYb ≤ (chYb ^ 5 + 5 * chYb ^ 3 + 15 * chYb + 15 / chYb) * chPhi chYb := by
    rw [h6]
    have h5 : 5 * chJc 4 chYb ≤ 5 * ((chYb ^ 3 + 3 * chYb + 3 / chYb) * chPhi chYb) := by linarith
    have e : (chYb ^ 5 + 5 * chYb ^ 3 + 15 * chYb + 15 / chYb) * chPhi chYb =
        chYb ^ 5 * chPhi chYb + 5 * ((chYb ^ 3 + 3 * chYb + 3 / chYb) * chPhi chYb) := by ring
    rw [e]; linarith
  have k4 : 3 * C ^ 2 * chJc 4 chYb ≤ 3 * chncCb ^ 2 * chJc 4 chYb := by gcongr
  have k5 : 3 * C * chJc 5 chYb ≤ 3 * chncCb * chJc 5 chYb := by gcongr
  have k3 : C ^ 3 * chJc 3 chYb ≤ chncCb ^ 3 * chJc 3 chYb := by gcongr
  have k4' : 3 * chncCb ^ 2 * chJc 4 chYb ≤
      3 * chncCb ^ 2 * ((chYb ^ 3 + 3 * chYb + 3 / chYb) * chPhi chYb) := by
    apply mul_le_mul_of_nonneg_left e4; unfold chncCb; positivity
  have hfin : chJc 6 chYb + 3 * chncCb * chJc 5 chYb + 3 * chncCb ^ 2 * chJc 4 chYb +
      chncCb ^ 3 * chJc 3 chYb ≤ 1327344 * chPhi chYb := by
    rw [e3, e5]
    have : chJc 6 chYb + 3 * chncCb * ((chYb ^ 4 + 4 * chYb ^ 2 + 8) * chPhi chYb) +
        3 * chncCb ^ 2 * chJc 4 chYb + chncCb ^ 3 * ((chYb ^ 2 + 2) * chPhi chYb) ≤
        ((chYb ^ 5 + 5 * chYb ^ 3 + 15 * chYb + 15 / chYb) +
          3 * chncCb * (chYb ^ 4 + 4 * chYb ^ 2 + 8) +
          3 * chncCb ^ 2 * (chYb ^ 3 + 3 * chYb + 3 / chYb) + chncCb ^ 3 * (chYb ^ 2 + 2)) *
          chPhi chYb := by nlinarith
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_right _ hph.le
    unfold chncCb chYb; norm_num
  linarith

private def chncY : NvExpr := .rat 1143372 100000
private def chncV : NvExpr :=
  .mul (.div (.mul (.npow .pi 3) (.npow (.rat (365 * 86400) 1) 6)) (.sqrt (.rat 13608000 1)))
    (.div (.mul (.rat 5 1) (.sub (.npow (.rat 1500 1) 3) (.npow (.rat 20 1) 3)))
      (.mul (.rat 3 1) (.npow (.rat (330 * 36525 * 864) 1) 3)))
private def chncC3 : NvExpr := .npow (.add (.rat 1 1) (.rat 1 (10 ^ 6))) 3
private def chncE : NvExpr := .exp (.neg (.div (.npow chncY 2) (.rat 2 1)))

private lemma chnc_core :
    volgK * chCk ^ 3 * (1 / (2 * π * Real.sqrt (2 * π))) *
      ((5902 / 10 ^ 8 : ℝ) * (Real.sqrt (2 * π) / 2 *
        (1327344 * (Real.exp (-(chYb ^ 2 / 2)) / Real.sqrt (2 * π))))) ≤ 43 / 10 ^ 7 := by
  have hs : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  have hpi : 0 < π := Real.pi_pos
  have e : volgK * chCk ^ 3 * (1 / (2 * π * Real.sqrt (2 * π))) *
      ((5902 / 10 ^ 8 : ℝ) * (Real.sqrt (2 * π) / 2 *
        (1327344 * (Real.exp (-(chYb ^ 2 / 2)) / Real.sqrt (2 * π))))) =
      volgK * chCk ^ 3 / (4 * π) * (5902 / 10 ^ 8 : ℝ) * 1327344 *
        Real.exp (-(chYb ^ 2 / 2)) / Real.sqrt (2 * π) := by
    field_simp
    ring
  rw [e]
  unfold volgK sqrtDetG fHi fLo tauSD Tspan chCk chYb
  have h := GwPaper.Nv.nv_le (p := 256)
    (e := .div (.mul (.mul (.mul (.div (.mul chncV chncC3) (.mul (.rat 4 1) .pi)) (.rat 5902 (10 ^ 8)))
      (.rat 1327344 1)) chncE) (.sqrt (.mul (.rat 2 1) .pi)))
    (n := 43) (d := 10 ^ 7) (by decide +kernel)
  simp only [NvExpr.eval, chncV, chncC3, chncE, chncY] at h
  norm_num at h ⊢
  exact h

theorem ch_num_corr :
    volgK * chCk ^ 3 * (2 * π) ^ (-(3 : ℝ) / 2) *
        ((2 / 10 ^ 5 : ℝ) ^ ((9 : ℝ) / 10) *
          (Real.sqrt (2 * π) / 2 *
            (chJc 6 chYb + 3 * (Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb) * chJc 5 chYb +
              3 * (Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb) ^ 2 * chJc 4 chYb +
              (Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb) ^ 3 * chJc 3 chYb))) ≤
      43 / 10 ^ 7 := by
  refine le_trans ?_ chnc_core
  rw [chnc_rpow]
  have hv : 0 ≤ volgK := by
    unfold volgK sqrtDetG fHi fLo tauSD Tspan
    positivity
  have hck : 0 ≤ chCk := by unfold chCk; positivity
  have hs : 0 ≤ Real.sqrt (2 * π) := Real.sqrt_nonneg _
  have hB0 : 0 ≤ (2 / 10 ^ 5 : ℝ) ^ ((9 : ℝ) / 10) := Real.rpow_nonneg (by norm_num) _
  have h1 := chnc_B
  have h2 := chnc_S
  rw [chnc_phi chYb] at h2
  have hpi : 0 < π := Real.pi_pos
  have hpre : 0 ≤ volgK * chCk ^ 3 * (1 / (2 * π * Real.sqrt (2 * π))) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpre
  have h3 : Real.sqrt (2 * π) / 2 * (chJc 6 chYb + 3 * (Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb) * chJc 5 chYb +
              3 * (Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb) ^ 2 * chJc 4 chYb +
              (Real.sqrt (53635 / 10000) * chA30 + chR30 / chYb) ^ 3 * chJc 3 chYb) ≤
      Real.sqrt (2 * π) / 2 * (1327344 * (Real.exp (-(chYb ^ 2 / 2)) / Real.sqrt (2 * π))) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  exact (mul_le_mul_of_nonneg_left h3 hB0).trans (mul_le_mul_of_nonneg_right h1 (by positivity))

end GwPaper.Cr
