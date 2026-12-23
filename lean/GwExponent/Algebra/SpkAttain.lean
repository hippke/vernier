-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkOpNorm

/-!
# The spectral norm is attained (package `SpkAttain`)

For every rectangular complex matrix `X` there is `x` with `cnsq x ≤ 1` and `‖X‖² ≤ cnsq (X x)`.
(No nonemptiness assumption: if the column type is empty, `x = 0` works since then `‖X‖ = 0`.)

Source: standard (compactness of the unit ball in finite dimension); used for Lemma 0 (b) and for
`‖X‖¹⁶ ≤ ‖(XᴴX)⁴‖_F²` in SPIKE.md Thm 1 step 1.

Proof plan.
1. `open scoped Matrix.Norms.L2Operator`; `T := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) X`,
   so `specNorm X = ‖T‖` (`Matrix.l2_opNorm_def`).
2. `K := Metric.closedBall (0 : EuclideanSpace ℂ n) 1`, compact by `isCompact_closedBall` (`ProperSpace`),
   nonempty (`0 ∈ K`). `IsCompact.exists_isMaxOn` with `f v = ‖T v‖` (continuous:
   `continuous_norm.comp T.continuous`, `.continuousOn`) gives `v₀ ∈ K` with `‖T v‖ ≤ ‖T v₀‖` on `K`.
3. `‖T‖ ≤ ‖T v₀‖` by `ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)`: for `v = 0` trivial; else
   `v' = ‖v‖⁻¹ • v ∈ K` (`norm_smul`, `inv_mul_cancel₀`), `T v = ‖v‖ • T v'` (`map_smul`), so
   `‖T v‖ = ‖v‖ ‖T v'‖ ≤ ‖v‖ ‖T v₀‖`.
4. `x := EuclideanSpace.equiv n ℂ v₀` (a plain function). `cnsq x = ‖v₀‖² ≤ 1` (`cnsq_eq_norm_sq`,
   `mem_closedBall_zero_iff`), and `cnsq (X *ᵥ x) = ‖T v₀‖²` (`cnsq_eq_norm_sq`, the apply lemma of
   `toEuclideanLin`), so `specNorm X ^ 2 ≤ cnsq (X *ᵥ x)` by `pow_le_pow_left₀ (norm_nonneg _)`.
-/

open Finset Matrix

namespace GwExponent.Algebra

theorem exists_specNorm_attained {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℂ) : ∃ x : n → ℂ, cnsq x ≤ 1 ∧ specNorm X ^ 2 ≤ cnsq (X *ᵥ x) := by
  -- The operator as a continuous linear map on the Euclidean space `EuclideanSpace ℂ n`.
  set T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) X with hTdef
  have hspec : specNorm X = ‖T‖ := rfl
  -- The closed unit ball is compact and contains `0`; `‖T ·‖` attains its maximum on it.
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℂ n) 1) := isCompact_closedBall 0 1
  have hKne : (Metric.closedBall (0 : EuclideanSpace ℂ n) 1).Nonempty :=
    ⟨0, by simp⟩
  have hcont : ContinuousOn (fun v : EuclideanSpace ℂ n => ‖T v‖)
      (Metric.closedBall (0 : EuclideanSpace ℂ n) 1) :=
    (continuous_norm.comp T.continuous).continuousOn
  obtain ⟨v₀, hv₀K, hmax⟩ := hK.exists_isMaxOn hKne hcont
  have hv₀ : ‖v₀‖ ≤ 1 := by simpa using hv₀K
  -- Every unit-normalised vector lies in the ball, so `‖T‖ ≤ ‖T v₀‖`.
  have hbound : ‖T‖ ≤ ‖T v₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) (fun v => ?_)
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hvne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hmem : ‖v‖⁻¹ • v ∈ Metric.closedBall (0 : EuclideanSpace ℂ n) 1 := by
        simp [norm_smul, hvne]
      have hle : ‖T (‖v‖⁻¹ • v)‖ ≤ ‖T v₀‖ := hmax hmem
      have hsm : T (‖v‖⁻¹ • v) = (‖v‖⁻¹ : ℝ) • T v := by
        exact T.map_smul_of_tower _ _
      rw [hsm, norm_smul, norm_inv, norm_norm] at hle
      calc ‖T v‖ = ‖v‖ * (‖v‖⁻¹ * ‖T v‖) := by rw [← mul_assoc, mul_inv_cancel₀ hvne, one_mul]
        _ ≤ ‖v‖ * ‖T v₀‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        _ = ‖T v₀‖ * ‖v‖ := mul_comm _ _
  -- The maximiser `v₀` gives the witness `x`.
  refine ⟨(EuclideanSpace.equiv n ℂ) v₀, ?_, ?_⟩
  · have hid : (EuclideanSpace.equiv n ℂ).symm ((EuclideanSpace.equiv n ℂ) v₀) = v₀ := by simp
    rw [cnsq_eq_norm_sq, hid]
    exact pow_le_one₀ (norm_nonneg _) hv₀
  · rw [cnsq_eq_norm_sq]
    have hdef : (EuclideanSpace.equiv m ℂ).symm (X *ᵥ (EuclideanSpace.equiv n ℂ) v₀) = T v₀ := rfl
    rw [hdef, hspec]
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

end GwExponent.Algebra
