-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs

/-!
# MxLSIdentity — the least-squares residual of a continuous function on [0,1] after removing a + b t (target 5)

**Statement.** For `φ` continuous on `[0,1]`, `lsResid φ = ∫φ² - (∫φ)² - 3(∫(2t-1)φ)²` is the minimum over
`a, b` of `∫₀¹ (φ(t) - a - b t)² dt`, and it is attained (at `b = 6 ∫(2t-1)φ`, `a = ∫φ - b/2`).

**Proof plan.** Let `A = ∫φ`, `B = ∫(2t-1)φ`, write `a + b t = p + q(2t-1)` with `p = a + b/2`, `q = b/2`.
Expand (`intervalIntegral.integral_add/sub/const_mul`, interval integrability from `ContinuousOn.intervalIntegrable`
with `Set.uIcc_of_le zero_le_one`):
`∫(φ - p - q(2t-1))² = ∫φ² - 2pA - 2qB + p² + q²/3`, using `∫₀¹ 1 = 1`, `∫₀¹ (2t-1) = 0`, `∫₀¹ (2t-1)² = 1/3`
(`integral_pow`, `integral_id`, `norm_num`). Then
`= lsResid φ + (p - A)² + (q - 3B)²/3` (`ring`), which is `≥ lsResid φ`, with equality at `p = A`, `q = 3B`.
Rewrite `φ t - a - b t = φ t - p - q (2t - 1)` pointwise (`ring`) with `intervalIntegral.integral_congr`.


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory Set

private lemma mxls_expand {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) (p q : ℝ) :
    ∫ t in (0 : ℝ)..1, (φ t - p - q * (2 * t - 1)) ^ 2 =
      (∫ t in (0 : ℝ)..1, φ t ^ 2) - 2 * p * (∫ t in (0 : ℝ)..1, φ t)
        - 2 * q * (∫ t in (0 : ℝ)..1, (2 * t - 1) * φ t) + p ^ 2 + q ^ 2 / 3 := by
  have hu : ContinuousOn φ (uIcc 0 1) := by rwa [Set.uIcc_of_le zero_le_one]
  have i1 : IntervalIntegrable φ volume 0 1 := hu.intervalIntegrable
  have i2 : IntervalIntegrable (fun t => φ t ^ 2) volume 0 1 := (hu.pow 2).intervalIntegrable
  have i3 : IntervalIntegrable (fun t => (2 * t - 1) * φ t) volume 0 1 :=
    ((continuousOn_const.mul continuousOn_id |>.sub continuousOn_const).mul hu).intervalIntegrable
  have i4 : IntervalIntegrable (fun t : ℝ => (2 * t - 1)) volume 0 1 :=
    (continuous_const.mul continuous_id |>.sub continuous_const).intervalIntegrable _ _
  have i5 : IntervalIntegrable (fun t : ℝ => (2 * t - 1) ^ 2) volume 0 1 :=
    ((continuous_const.mul continuous_id |>.sub continuous_const).pow 2).intervalIntegrable _ _
  have i0 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have e1 : ∫ t in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  have iid : IntervalIntegrable (fun t : ℝ => t) volume 0 1 := intervalIntegral.intervalIntegrable_id
  have isq : IntervalIntegrable (fun t : ℝ => t ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable _ _
  have e2 : ∫ t in (0 : ℝ)..1, (2 * t - 1) = 0 := by
    rw [intervalIntegral.integral_sub (iid.const_mul 2) i0, intervalIntegral.integral_const_mul]
    simp
  have e3 : ∫ t in (0 : ℝ)..1, (2 * t - 1) ^ 2 = 1 / 3 := by
    have : ∀ t : ℝ, (2 * t - 1) ^ 2 = 4 * t ^ 2 - 4 * t + 1 := fun t => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add ((isq.const_mul 4).sub (iid.const_mul 4)) i0,
      intervalIntegral.integral_sub (isq.const_mul 4) (iid.const_mul 4),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp; norm_num
  have : ∀ t : ℝ, (φ t - p - q * (2 * t - 1)) ^ 2 =
      φ t ^ 2 - 2 * p * φ t - 2 * q * ((2 * t - 1) * φ t) + (p ^ 2 * 1 + (2 * p * q) * (2 * t - 1)
        + q ^ 2 * (2 * t - 1) ^ 2) := fun t => by ring
  simp_rw [this]
  have j1 := i2.sub (i1.const_mul (2 * p))
  have j2 := j1.sub (i3.const_mul (2 * q))
  have j3 := (i0.const_mul (p ^ 2)).add (i4.const_mul (2 * p * q))
  have j4 := j3.add (i5.const_mul (q ^ 2))
  rw [intervalIntegral.integral_add j2 j4, intervalIntegral.integral_sub j1 (i3.const_mul (2 * q)),
    intervalIntegral.integral_sub i2 (i1.const_mul (2 * p)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add j3 (i5.const_mul (q ^ 2)),
    intervalIntegral.integral_add (i0.const_mul (p ^ 2)) (i4.const_mul (2 * p * q)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, e1, e2, e3]
  ring

private lemma mxls_rewrite (φ : ℝ → ℝ) (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, (φ t - a - b * t) ^ 2 =
      ∫ t in (0 : ℝ)..1, (φ t - (a + b / 2) - (b / 2) * (2 * t - 1)) ^ 2 := by
  congr 1; ext t; ring_nf

theorem mx_lsResid_le {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) (a b : ℝ) :
    lsResid φ ≤ ∫ t in (0 : ℝ)..1, (φ t - a - b * t) ^ 2 := by
  rw [mxls_rewrite, mxls_expand hφ]
  unfold lsResid
  nlinarith [sq_nonneg (a + b / 2 - ∫ t in (0 : ℝ)..1, φ t),
    sq_nonneg (b / 2 - 3 * ∫ t in (0 : ℝ)..1, (2 * t - 1) * φ t)]

theorem mx_lsResid_attained {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ∃ a b : ℝ, ∫ t in (0 : ℝ)..1, (φ t - a - b * t) ^ 2 = lsResid φ := by
  refine ⟨(∫ t in (0 : ℝ)..1, φ t) - 3 * (∫ t in (0 : ℝ)..1, (2 * t - 1) * φ t),
    6 * (∫ t in (0 : ℝ)..1, (2 * t - 1) * φ t), ?_⟩
  rw [mxls_rewrite, mxls_expand hφ]
  unfold lsResid
  generalize (∫ t in (0 : ℝ)..1, φ t) = A
  generalize (∫ t in (0 : ℝ)..1, (2 * t - 1) * φ t) = B
  ring

end GwPaper.Mx
