-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs
import GwPaper.NvGaussTail

/-!
# Ch: numeric leaves, edges and vertices

Edges: `c (2π)^{-1/2} · 3.387e11 · √(2π)/2 · (J₄ + s_F J₃)(ȳ) ≤ 1e-13` (value 5.57e-15).
Vertices: `8 e^{-ȳ²/2}(1 + ȳ²/2) ≤ 1e-24` (value 2.17e-26).

## Proof plan
Crude enclosures suffice (margins ×18 and ×46): Gaussian tail moments at `ȳ = 11.43372`: `chJc n ȳ` unfolds to a polynomial in `ȳ` times `φ(ȳ)` plus (even `n`) a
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

/-- `E_b = (10¹⁰ / 27182818283)^64 ≥ exp(-64)`, a rational upper bound of `e^{-64}`. -/
private lemma ch_exp_small : Real.exp (-(chYb ^ 2) / 2) ≤ (10 ^ 10 / 27182818283 : ℝ) ^ 64 := by
  have h1 : (64 : ℝ) ≤ chYb ^ 2 / 2 := by unfold chYb; norm_num
  have h2 : Real.exp (-(chYb ^ 2) / 2) ≤ Real.exp (-64) :=
    Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-64) = (Real.exp 1)⁻¹ ^ 64 := by
    rw [← Real.exp_neg, ← Real.exp_natCast_mul]; norm_num
  have h4 : (Real.exp 1)⁻¹ ≤ 10 ^ 10 / 27182818283 := by
    have := Real.exp_one_gt_d9
    calc (Real.exp 1)⁻¹ ≤ (2.7182818283 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this.le
      _ = 10 ^ 10 / 27182818283 := by norm_num
  have h5 : (Real.exp 1)⁻¹ ^ 64 ≤ (10 ^ 10 / 27182818283 : ℝ) ^ 64 :=
    pow_le_pow_left₀ (by positivity) h4 64
  linarith

private lemma ch_phi_nonneg (z : ℝ) : 0 ≤ chPhi z := by
  unfold chPhi; exact gaussianPDFReal_nonneg _ _ _

/-- `φ(ȳ) ≤ (10¹⁰ / 27182818283)^64`. -/
private lemma ch_phi_le : chPhi chYb ≤ (10 ^ 10 / 27182818283 : ℝ) ^ 64 := by
  have hs : (1 : ℝ) ≤ Real.sqrt (2 * π) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 * π) := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_d6])
  have hp : chPhi chYb = Real.exp (-(chYb ^ 2) / 2) / Real.sqrt (2 * π) := by
    unfold chPhi; rw [GwPaper.Nv.gaussPdf_eq]; ring_nf
  rw [hp]
  calc Real.exp (-(chYb ^ 2) / 2) / Real.sqrt (2 * π)
      ≤ Real.exp (-(chYb ^ 2) / 2) := div_le_self (Real.exp_nonneg _) hs
    _ ≤ _ := ch_exp_small

/-- `chPhibar z = 1 - Φ z` (complement of the half-line). -/
private lemma ch_phibar_eq (z : ℝ) : chPhibar z = 1 - GwPaper.Nv.Phi z := by
  have hc : Ioi z = (Iic z)ᶜ := by ext x; simp
  rw [GwPaper.Nv.Phi_eq_real, chPhibar, hc, measureReal_compl measurableSet_Iic]
  simp

/-- Mills bound `Φ̄(z) ≤ φ(z)/z`. -/
private lemma ch_mills {z : ℝ} (hz : 0 < z) : chPhibar z ≤ chPhi z / z := by
  rw [ch_phibar_eq]; exact GwPaper.Nv.one_sub_Phi_le_mills hz

private lemma ch_J3 (y : ℝ) : chJc 3 y = (y ^ 2 + 2) * chPhi y := by
  simp only [chJc]; ring

private lemma ch_J4 (y : ℝ) : chJc 4 y = (y ^ 3 + 3 * y) * chPhi y + 3 * chPhibar y := by
  simp only [chJc]; ring

theorem ch_num_edge :
    chCk * (2 * π) ^ (-(1 : ℝ) / 2) * (3387 / 10 * 10 ^ 9) *
        (Real.sqrt (2 * π) / 2 * (chJc 4 chYb + Real.sqrt (1202 / 91) * chJc 3 chYb)) ≤ 1 / 10 ^ 13 := by
  have hy1 : (1 : ℝ) ≤ chYb := by unfold chYb; norm_num
  have hyp : (0 : ℝ) < chYb := by linarith
  have hΦ : chPhibar chYb ≤ chPhi chYb :=
    le_trans (ch_mills hyp) (div_le_self (ch_phi_nonneg _) hy1)
  have hφ := ch_phi_le
  have hφ0 := ch_phi_nonneg chYb
  have hr : (2 * π) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * π))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; ring_nf
  have hsq : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  have ht0 : 0 ≤ Real.sqrt (1202 / 91) := Real.sqrt_nonneg _
  have ht : Real.sqrt (1202 / 91) ≤ 3.64 := by
    calc Real.sqrt (1202 / 91) ≤ Real.sqrt (3.64 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 3.64 := Real.sqrt_sq (by norm_num)
  generalize Real.sqrt (1202 / 91) = t at ht0 ht ⊢
  have hkey : chCk * (Real.sqrt (2 * π))⁻¹ * (3387 / 10 * 10 ^ 9) *
      (Real.sqrt (2 * π) / 2 * (chJc 4 chYb + t * chJc 3 chYb)) =
      chCk * (3387 / 10 * 10 ^ 9) * (1 / 2) * (chJc 4 chYb + t * chJc 3 chYb) := by
    field_simp
  rw [hr, hkey, ch_J3, ch_J4]
  have hA : (chYb ^ 3 + 3 * chYb) * chPhi chYb + 3 * chPhibar chYb + t * ((chYb ^ 2 + 2) * chPhi chYb) ≤
      (chYb ^ 3 + 3 * chYb + 3 + 3.64 * (chYb ^ 2 + 2)) * chPhi chYb := by
    have h1 : t * ((chYb ^ 2 + 2) * chPhi chYb) ≤ 3.64 * ((chYb ^ 2 + 2) * chPhi chYb) :=
      mul_le_mul_of_nonneg_right ht (mul_nonneg (by positivity) hφ0)
    nlinarith [h1, hΦ, hφ0]
  have hC1 : (0 : ℝ) ≤ chYb ^ 3 + 3 * chYb + 3 + 3.64 * (chYb ^ 2 + 2) := by
    have : (0 : ℝ) ≤ chYb := hyp.le
    positivity
  have hK : (0 : ℝ) ≤ chCk * (3387 / 10 * 10 ^ 9) * (1 / 2) := by unfold chCk; norm_num
  have hfinal : chCk * (3387 / 10 * 10 ^ 9) * (1 / 2) *
      ((chYb ^ 3 + 3 * chYb + 3 + 3.64 * (chYb ^ 2 + 2)) * (10 ^ 10 / 27182818283 : ℝ) ^ 64) ≤ 1 / 10 ^ 13 := by
    unfold chCk chYb; norm_num
  calc _ ≤ chCk * (3387 / 10 * 10 ^ 9) * (1 / 2) *
        ((chYb ^ 3 + 3 * chYb + 3 + 3.64 * (chYb ^ 2 + 2)) * chPhi chYb) :=
          mul_le_mul_of_nonneg_left hA hK
    _ ≤ chCk * (3387 / 10 * 10 ^ 9) * (1 / 2) *
        ((chYb ^ 3 + 3 * chYb + 3 + 3.64 * (chYb ^ 2 + 2)) * (10 ^ 10 / 27182818283 : ℝ) ^ 64) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ hC1) hK
    _ ≤ 1 / 10 ^ 13 := hfinal

theorem ch_num_vertex : 8 * (Real.exp (-(chYb ^ 2) / 2) * (1 + chYb ^ 2 / 2)) ≤ 1 / 10 ^ 24 := by
  have hE := ch_exp_small
  have hs : 1 + chYb ^ 2 / 2 ≤ 67 := by unfold chYb; norm_num
  have hE0 : 0 ≤ Real.exp (-(chYb ^ 2) / 2) := Real.exp_nonneg _
  have h1 : 8 * (Real.exp (-(chYb ^ 2) / 2) * (1 + chYb ^ 2 / 2)) ≤ 8 * (Real.exp (-(chYb ^ 2) / 2) * 67) := by
    gcongr
  have h2 : 8 * (Real.exp (-(chYb ^ 2) / 2) * 67) ≤ 8 * ((10 ^ 10 / 27182818283 : ℝ) ^ 64 * 67) := by
    gcongr
  have h3 : 8 * ((10 ^ 10 / 27182818283 : ℝ) ^ 64 * 67) ≤ 1 / 10 ^ 24 := by norm_num
  linarith

end GwPaper.Cr
