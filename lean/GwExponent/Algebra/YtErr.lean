-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtAmpErr
import GwExponent.Algebra.YtPairEval
import GwExponent.Algebra.YtPointwise
import GwExponent.Algebra.YtConst
import GwExponent.Algebra.YtCount

/-!
# Part Yt, package `YtErr`: pointwise comparison of the sampled and the continuous pair transform

Source: THEOREM.md sect. 2 (pointwise error of the pair transform, "uniformly bounded on the fixed box").

Statement. `yt_pointwise`: on the box, `|discResponse t B Kc λ| ≤ |R_K(λ)| + E₀ ‖Kc‖_F`, for lattice times
`t = ytTimes t₀ B m` in `[-T/2, T/2]`, `m` injective, under the guard.

Plan (glue). `hB : 0 < B` from `hB1`. Let `t = ytTimes t₀ B m`, `δ = ytDelta L T B`.
1. `pairResponse_ytKernel hB t Kc lam` rewrites `R_K(λ) = ∑ Kc a_j conj a_k`.
2. `discResponse_eq_phase` rewrites the sampled transform.
3. `yt_pert_bound Kc (fun j => ytPhase lam (t j)) (fun j => ytAmp B (t j) lam) hB (ytDelta_nonneg ...)
   (fun j => norm_ytPhase _ _) (fun j => ytAmp_approx hL hB hB4 hlam (ht j))` gives
   `‖R_K - disc‖ ≤ B⁻¹ (2δ + δ²) n √F`.
4. `yt_const hL hT hB1 hB4 (yt_card_le hB hT m hm ht)` bounds the factor by `E₀`
   (`mul_le_mul_of_nonneg_right` with `Real.sqrt_nonneg`).
5. `norm_le_insert'`/`norm_sub_norm_le` and `norm_sub_rev`; `linarith`.
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

namespace GwExponent.Algebra

theorem yt_pointwise {n : ℕ} {L T B t₀ : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hB1 : 1 ≤ B)
    (hB4 : 4 * L * (1 + T) ^ 2 ≤ B) (m : Fin n → ℤ) (hm : Function.Injective m)
    (ht : ∀ j, |ytTimes t₀ B m j| ≤ T / 2) (Kc : Matrix (Fin n) (Fin n) ℂ)
    {lam : ℝ × ℝ × ℝ} (hlam : lam ∈ ytBox L) :
    ‖discResponse (ytTimes t₀ B m) B Kc lam‖ ≤
      ‖pairResponse (ytKernel B (ytTimes t₀ B m) Kc) lam‖ + ytE0 * Real.sqrt (ytFrob Kc) := by
  have hB : 0 < B := by linarith
  have hδ : 0 ≤ ytDelta L T B := ytDelta_nonneg hL hT hB.le
  -- perturbation bound for the synthesised kernel against the sampled transform
  have hpert := yt_pert_bound Kc (fun j => ytPhase lam (ytTimes t₀ B m j))
    (fun j => ytAmp B (ytTimes t₀ B m j) lam) hB hδ (fun j => norm_ytPhase _ _)
    (fun j => ytAmp_approx hL hB hB4 hlam (ht j))
  -- the constant factor is at most E₀
  have hconst : B⁻¹ * (2 * ytDelta L T B + ytDelta L T B ^ 2) * n ≤ ytE0 :=
    yt_const hL hT hB1 hB4 (yt_card_le hB hT m hm ht)
  have hbound : B⁻¹ * (2 * ytDelta L T B + ytDelta L T B ^ 2) * n * Real.sqrt (ytFrob Kc) ≤
      ytE0 * Real.sqrt (ytFrob Kc) :=
    mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)
  -- rewrite both responses into the matrix-sum form and combine
  have hdiff : ‖pairResponse (ytKernel B (ytTimes t₀ B m) Kc) lam -
      discResponse (ytTimes t₀ B m) B Kc lam‖ ≤ ytE0 * Real.sqrt (ytFrob Kc) := by
    rw [pairResponse_ytKernel hB (ytTimes t₀ B m) Kc lam, discResponse_eq_phase]
    exact hpert.trans hbound
  have htri := norm_sub_norm_le (discResponse (ytTimes t₀ B m) B Kc lam)
    (pairResponse (ytKernel B (ytTimes t₀ B m) Kc) lam)
  rw [norm_sub_rev (discResponse (ytTimes t₀ B m) B Kc lam)] at htri
  linarith

end GwExponent.Algebra
