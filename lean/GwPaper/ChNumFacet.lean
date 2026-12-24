-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs
import GwPaper.NvMain

/-!
# Ch: numeric leaf, facets (crude bound)  [Nv]

`c² (2π)^{-1} · 2.8812e18 · √(2π)/2 · (J₅ + 2 s_F J₄ + s_F² J₃)(ȳ) ≤ 2.9e-7`, `s_F² = 1202/91`; value 2.86339e-7
(U11 with Borell-TIS: 1.96e-7).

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

theorem ch_num_facet :
    chCk ^ 2 * (2 * π) ^ (-(2 : ℝ) / 2) * (28812 / 10000 * 10 ^ 18) *
        (Real.sqrt (2 * π) / 2 *
          (chJc 5 chYb + 2 * Real.sqrt (1202 / 91) * chJc 4 chYb + 1202 / 91 * chJc 3 chYb)) ≤
      29 / 10 ^ 8 := by
  have hy : chYb = 1143372 / 100000 := rfl
  have hypos : (0 : ℝ) < chYb := by rw [hy]; norm_num
  -- enclosures
  have hE : Real.exp (-(chYb ^ 2 / 2)) ≤ 41 / 10 ^ 30 := by
    have h := GwPaper.Nv.nv_le (p := 128) (e := .exp (.rat (-(1143372 ^ 2)) (2 * 10 ^ 10)))
      (n := 41) (d := 10 ^ 30) (by decide +kernel)
    simp only [NvExpr.eval] at h
    have e1 : ((-(1143372 ^ 2 : ℤ) : ℤ) : ℝ) / ((2 * 10 ^ 10 : ℕ) : ℝ) = -(chYb ^ 2 / 2) := by
      rw [hy]; push_cast; norm_num
    rw [e1] at h
    refine h.trans ?_
    norm_num
  have hs : Real.sqrt (1202 / 91) ≤ 36344 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hs0 : 0 ≤ Real.sqrt (1202 / 91) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (1202 / 91) ^ 2 = 1202 / 91 := Real.sq_sqrt (by norm_num)
  have hpi : (314159 / 100000 : ℝ) ≤ π := by
    have := Real.pi_gt_d6; linarith
  have hpi0 : 0 < π := Real.pi_pos
  -- Gaussian density and Mills ratio
  have hphi : chPhi chYb = Real.exp (-(chYb ^ 2 / 2)) / Real.sqrt (2 * π) := by
    unfold chPhi; exact GwPaper.Nv.gaussPdf_eq _
  have hmills : chPhibar chYb ≤ chPhi chYb / chYb := by
    have h2 : chPhibar chYb = 1 - GwPaper.Nv.Phi chYb := by
      unfold chPhibar GwPaper.Nv.Phi
      rw [ProbabilityTheory.cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    rw [h2]; exact GwPaper.Nv.one_sub_Phi_le_mills hypos
  have hphi_pos : 0 < chPhi chYb := by
    rw [hphi]; exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  have hsq : Real.sqrt (2 * π) * chPhi chYb = Real.exp (-(chYb ^ 2 / 2)) := by
    rw [hphi]; field_simp
  have hsq0 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hexp0 := Real.exp_pos (-(chYb ^ 2 / 2))
  have hck : chCk = 1 + 1 / 10 ^ 6 := rfl
  have hrpow : (2 * π) ^ (-(2 : ℝ) / 2) = (2 * π)⁻¹ := by
    rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  rw [hrpow]
  have hJ3 : chJc 3 chYb = (chYb ^ 2 + 2) * chPhi chYb := by simp [chJc]; ring
  have hJ5 : chJc 5 chYb = (chYb ^ 4 + 4 * chYb ^ 2 + 8) * chPhi chYb := by simp [chJc]; ring
  have hJ4 : chJc 4 chYb = (chYb ^ 3 + 3 * chYb) * chPhi chYb + 3 * chPhibar chYb := by
    simp [chJc]; ring
  set φ := chPhi chYb with hφ
  set E := Real.exp (-(chYb ^ 2 / 2)) with hEdef
  set s := Real.sqrt (1202 / 91) with hsdef
  set q := Real.sqrt (2 * π) with hqdef
  set Pb := chPhibar chYb with hPb
  have hPb0 : 0 ≤ Pb := by rw [hPb]; unfold chPhibar; exact measureReal_nonneg
  have hJ4' : chJc 4 chYb ≤ (chYb ^ 3 + 3 * chYb + 3 / chYb) * φ := by
    rw [hJ4]
    have : 3 * Pb ≤ 3 * (φ / chYb) := by linarith
    calc _ ≤ (chYb ^ 3 + 3 * chYb) * φ + 3 * (φ / chYb) := by linarith
      _ = _ := by ring
  have hJ4'0 : 0 ≤ chJc 4 chYb := by rw [hJ4]; positivity
  have h1 : chJc 5 chYb + 2 * s * chJc 4 chYb + 1202 / 91 * chJc 3 chYb ≤
      ((chYb ^ 4 + 4 * chYb ^ 2 + 8) + 2 * s * (chYb ^ 3 + 3 * chYb + 3 / chYb) +
        1202 / 91 * (chYb ^ 2 + 2)) * φ := by
    rw [hJ5, hJ3]
    have : 2 * s * chJc 4 chYb ≤ 2 * s * ((chYb ^ 3 + 3 * chYb + 3 / chYb) * φ) :=
      mul_le_mul_of_nonneg_left hJ4' (by positivity)
    nlinarith
  -- numeric bound for the coefficient
  have hA : (chYb ^ 4 + 4 * chYb ^ 2 + 8) + 2 * s * (chYb ^ 3 + 3 * chYb + 3 / chYb) +
        1202 / 91 * (chYb ^ 2 + 2) ≤ 30600 := by
    have : s * (chYb ^ 3 + 3 * chYb + 3 / chYb) ≤ 36344 / 10000 * (chYb ^ 3 + 3 * chYb + 3 / chYb) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    have h3 : (chYb ^ 4 + 4 * chYb ^ 2 + 8) + 2 * (36344 / 10000 * (chYb ^ 3 + 3 * chYb + 3 / chYb)) +
        1202 / 91 * (chYb ^ 2 + 2) ≤ 30600 := by rw [hy]; norm_num
    linarith
  set A := (chYb ^ 4 + 4 * chYb ^ 2 + 8) + 2 * s * (chYb ^ 3 + 3 * chYb + 3 / chYb) +
        1202 / 91 * (chYb ^ 2 + 2) with hAdef
  have hJsum : chJc 5 chYb + 2 * s * chJc 4 chYb + 1202 / 91 * chJc 3 chYb ≤ 30600 * φ :=
    h1.trans (mul_le_mul_of_nonneg_right hA hphi_pos.le)
  have hck0 : 0 ≤ chCk ^ 2 * (2 * π)⁻¹ * (28812 / 10000 * 10 ^ 18) := by positivity
  calc chCk ^ 2 * (2 * π)⁻¹ * (28812 / 10000 * 10 ^ 18) *
        (q / 2 * (chJc 5 chYb + 2 * s * chJc 4 chYb + 1202 / 91 * chJc 3 chYb))
      ≤ chCk ^ 2 * (2 * π)⁻¹ * (28812 / 10000 * 10 ^ 18) * (q / 2 * (30600 * φ)) := by
        apply mul_le_mul_of_nonneg_left _ hck0
        exact mul_le_mul_of_nonneg_left hJsum (by positivity)
    _ = chCk ^ 2 * (2 * π)⁻¹ * (28812 / 10000 * 10 ^ 18) * (15300 * E) := by
        rw [← hsq]; ring
    _ ≤ (1 + 1 / 10 ^ 6) ^ 2 * (2 * (314159 / 100000 : ℝ))⁻¹ * (28812 / 10000 * 10 ^ 18) *
          (15300 * (41 / 10 ^ 30)) := by
        rw [hck]
        have hpi2 : (2 * π)⁻¹ ≤ (2 * (314159 / 100000 : ℝ))⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith)
        gcongr
    _ ≤ 29 / 10 ^ 8 := by norm_num

end GwPaper.Cr
