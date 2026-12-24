-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcGenFun

/-!
# CcGenBound: absolute bound for the Laguerre generating series (package)

Statement `cc_lag_genfun_abs`: for real `x` and `|t| < 1`, `Σ_m |L_m(x)| |t|^m` converges and is at most
`e^{|x| |t|/(1-|t|)}/(1-|t|)²`. Used for dominated convergence in CcHeatSum.

## Proof plan
1. `0 ≤ |L_m(x)| |t|^m ≤ ccLagP m |x| * |t|^m` (CcLagBasic `cc_abs_lagL_le`, `mul_le_mul_of_nonneg_right`).
2. `CcGenFun.cc_lagP_genfun (y := |x|) (t := |t|)` (`| |t| | = |t| < 1`, `abs_abs`) gives a `HasSum` of the dominating series.
3. `Summable.of_nonneg_of_le` for summability; `Summable.tsum_le_tsum` (or `tsum_le_tsum`) and `HasSum.tsum_eq` for the bound.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cc_lag_genfun_abs (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    Summable (fun m : ℕ => |lagL m x| * |t| ^ m) ∧
      ∑' m : ℕ, |lagL m x| * |t| ^ m ≤ Real.exp (|x| * |t| / (1 - |t|)) / (1 - |t|) ^ 2 := by
  have ht' : |(|t|)| < 1 := by rw [abs_abs]; exact ht
  have hG := cc_lagP_genfun (y := |x|) ht'
  have hdom : ∀ m : ℕ, |lagL m x| * |t| ^ m ≤ ccLagP m |x| * |t| ^ m := fun m =>
    mul_le_mul_of_nonneg_right (cc_abs_lagL_le m x) (pow_nonneg (abs_nonneg t) m)
  have hnn : ∀ m : ℕ, 0 ≤ |lagL m x| * |t| ^ m := fun m =>
    mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg t) m)
  have hsum : Summable (fun m : ℕ => |lagL m x| * |t| ^ m) :=
    Summable.of_nonneg_of_le hnn hdom hG.summable
  refine ⟨hsum, ?_⟩
  have hle : ∑' m : ℕ, |lagL m x| * |t| ^ m ≤ ∑' m : ℕ, ccLagP m |x| * |t| ^ m :=
    Summable.tsum_le_tsum hdom hsum hG.summable
  rw [hG.tsum_eq] at hle
  exact hle

end GwPaper.Cr
