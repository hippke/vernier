-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ1.MaxTest

/-!
# The certified instances (N = 4.1177e22, α = 0.01, population power 0.9)

Main instance (`q1_certified`, exact law of the maximum): depth `D = 145.263`, threshold `t = 2 · 60.7963`,
`M = 200000` orientation points, Poisson truncation `J = 150`.
Second instance (`q1_certified_union`, union bound only): `D = 145.257`, `t = 2 · 60.8013`, `M = 200000`,
`J = 150`.

* The size inequalities are proved here by `norm_num` from Mathlib's `Real.exp_one_gt_d9`
 (e > 2.7182818283), the partial exponential series `Real.sum_le_exp_of_nonneg`, and (exact law) the
 logarithm bounds `Real.one_sub_inv_le_log_of_pos`, `Real.abs_log_sub_add_sum_range_le`.
* The power inequality `9/10 ≤ (1/M) Σ_{k<M} Bnd J t (lamOf D (k/M))` is the explicit hypothesis `hcert`;
 it is certified by arb ball arithmetic in `scripts/certify_q1.py` (data/cert_*.json).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwQ1

/-- Number of independent cells, `N = 4.1177e22`. -/
abbrev Ncells : ℕ := 41177000000000000000000

instance : NeZero Ncells := ⟨by norm_num [Ncells]⟩

lemma chiSf_one (t : ℝ) : chiSf 1 t = exp (-(t / 2)) * (1 + t / 2) := by
  simp [chiSf, tailPoly, Finset.sum_range_succ]

lemma exp_lower (a : ℕ) {r : ℝ} (hr : 0 ≤ r) (K : ℕ) :
    (2.7182818283 : ℝ) ^ a * ∑ i ∈ Finset.range K, r ^ i / (i.factorial : ℝ) ≤ exp (a + r) := by
  rw [exp_add]
  have h1 : (2.7182818283 : ℝ) ^ a ≤ exp (a : ℝ) := by
    rw [show (a : ℝ) = a * 1 by ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le a
  exact mul_le_mul h1 (sum_le_exp_of_nonneg hr K)
    (Finset.sum_nonneg fun i _ => by positivity) (exp_pos _).le

/-- `N · chiSf 1 (2(a+r)) ≤ s` from the rational inequality `N (1+a+r) ≤ s · e_lo^a Σ_{i<12} r^i/i!`. -/
lemma size_of_rational (a : ℕ) {r s : ℝ} (hr : 0 ≤ r)
    (hnum : (Ncells : ℝ) * (1 + ((a : ℝ) + r)) ≤
      s * ((2.7182818283 : ℝ) ^ a * ∑ i ∈ Finset.range 12, r ^ i / (i.factorial : ℝ))) (hs : 0 ≤ s) :
    (Ncells : ℝ) * chiSf 1 (2 * ((a : ℝ) + r)) ≤ s := by
  have he := exp_lower a hr 12
  have hpos := exp_pos ((a : ℝ) + r)
  rw [chiSf_one, show 2 * ((a : ℝ) + r) / 2 = (a : ℝ) + r by ring, exp_neg]
  have : (Ncells : ℝ) * ((exp ((a : ℝ) + r))⁻¹ * (1 + ((a : ℝ) + r))) =
      (Ncells : ℝ) * (1 + ((a : ℝ) + r)) / exp ((a : ℝ) + r) := by
    field_simp
  rw [this, div_le_iff₀ hpos]
  exact hnum.trans (mul_le_mul_of_nonneg_left he hs)

/-! ## Main instance: exact law of the maximum, D = 145.263 -/

/-- Threshold `t = 2 · 60.7963` on `Y = 2F`. -/
def tThr : ℝ := 2 * (((60 : ℕ) : ℝ) + 7963 / 10000)
/-- Certified depth `D = 145.263`. -/
def Dcert : ℝ := 145263 / 1000

lemma tThr_nonneg : 0 ≤ tThr := by unfold tThr; norm_num

/-- `N · e^{-t/2}(1+t/2) ≤ S₀` (proved in Lean). -/
lemma size_cert_S0 :
    (Ncells : ℝ) * chiSf 1 tThr ≤ 200979797979597 / 20000000000000000 := by
  unfold tThr
  refine size_of_rational 60 (by norm_num) ?_ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- **Exact size, proved in Lean**: `(1 - e^{-t/2}(1+t/2))^N ≥ 0.99`. -/
theorem size_cert_exact : 1 - 1 / 100 ≤ (1 - chiSf 1 tThr) ^ Ncells := by
  have hS := size_cert_S0
  have h0 := chiSf_nonneg 1 tThr_nonneg
  have hN : (0 : ℝ) < Ncells := by norm_num
  have hS' : chiSf 1 tThr ≤ 200979797979597 / 20000000000000000 / Ncells := by
    rw [le_div_iff₀ hN]; linarith
  have hS1 : chiSf 1 tThr < 1 := by
    have : (200979797979597 / 20000000000000000 : ℝ) / Ncells < 1 := by norm_num
    linarith
  refine pow_ge_of_log Ncells hS1 (by norm_num) ?_ log_one_sub_hundredth
  rw [div_le_iff₀ (by linarith)]
  have hnum : (200979797979597 / 20000000000000000 : ℝ) +
      (1 / 100 + (1 / 100) ^ 2 / 2 - (1 / 100) ^ 3 / (1 - 1 / 100)) *
        (200979797979597 / 20000000000000000 / Ncells) ≤
      1 / 100 + (1 / 100) ^ 2 / 2 - (1 / 100) ^ 3 / (1 - 1 / 100) := by norm_num
  have hC : (0 : ℝ) ≤ 1 / 100 + (1 / 100) ^ 2 / 2 - (1 / 100) ^ 3 / (1 - 1 / 100) := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left hS' hC]

/-- **Q1, size part (unconditional)**: the max test with threshold `tThr` has size `≤ 0.01`. -/
theorem q1_size : nullLaw Ncells (maxTest Ncells tThr) ≤ ENNReal.ofReal (1 / 100) :=
  maxTest_size_le_of_pow Ncells tThr_nonneg (by norm_num) size_cert_exact

/-- **Q1 (certified instance)**: at depth `D = 145.263`, the maximum-statistic test over `N = 4.1177e22`
independent chi-square(4) cells with threshold `tThr = 121.5926` has size `≤ 0.01` and
population-averaged power `≥ 0.9`, given the arb-certified numerical inequality `hcert`. -/
theorem q1_certified
    (hcert : (9 / 10 : ℝ) ≤
      (∑ k ∈ Finset.range 200000, Bnd 150 tThr (lamOf Dcert (k / (200000 : ℕ)))) / (200000 : ℕ)) :
    nullLaw Ncells (maxTest Ncells tThr) ≤ ENNReal.ofReal (1 / 100) ∧
      ENNReal.ofReal (9 / 10) ≤ popPower Ncells Dcert (maxTest Ncells tThr) :=
  maxTest_achieves_exact Ncells 150 200000 (by norm_num) Dcert tThr (1 / 100) (9 / 10) tThr_nonneg
    (by norm_num) size_cert_exact hcert

/-! ## Second instance: union bound only, D = 145.257 -/

/-- Threshold `t = 2 · 60.8013` (union-bound threshold). -/
def tThrU : ℝ := 2 * (((60 : ℕ) : ℝ) + 8013 / 10000)
/-- Depth `D = 145.257`. -/
def DcertU : ℝ := 145257 / 1000

lemma tThrU_nonneg : 0 ≤ tThrU := by unfold tThrU; norm_num

/-- **Union-bound size, proved in Lean**: `N · e^{-t/2}(1+t/2) ≤ 0.01`. -/
theorem size_cert_union : (Ncells : ℝ) * chiSf 1 tThrU ≤ 1 / 100 := by
  unfold tThrU
  refine size_of_rational 60 (by norm_num) ?_ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem q1_certified_union
    (hcert : (9 / 10 : ℝ) ≤
      (∑ k ∈ Finset.range 200000, Bnd 150 tThrU (lamOf DcertU (k / (200000 : ℕ)))) / (200000 : ℕ)) :
    nullLaw Ncells (maxTest Ncells tThrU) ≤ ENNReal.ofReal (1 / 100) ∧
      ENNReal.ofReal (9 / 10) ≤ popPower Ncells DcertU (maxTest Ncells tThrU) :=
  maxTest_achieves Ncells 150 200000 (by norm_num) DcertU tThrU (1 / 100) (9 / 10) tThrU_nonneg
    size_cert_union hcert

end GwQ1
