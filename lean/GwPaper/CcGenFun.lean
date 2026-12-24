-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcGenFunAbs
import GwPaper.CcLagBasic

/-!
# CcGenFun: Laguerre generating function `Σ_m L_m^{(1)}(x) t^m = e^{-x t/(1-t)}/(1-t)²` (package)

* `cc_genfun_double`: for real `y` and `|t| < 1` the signed double family of CcGenFunAbs has the same closed-form sum;
* `cc_lagP_genfun`: `Σ_m ccLagP m y t^m = e^{y t/(1-t)}/(1-t)²`;
* `cc_lag_genfun`: `Σ_m lagL m x t^m = e^{-x t/(1-t)}/(1-t)²` (design notes: "Laguerre generating function").

## Proof plan
1. `cc_genfun_double`: summability by comparison with CcGenFunAbs at `(|y|, |t|)`
   (`Summable.of_norm_bounded`, `‖y^k/k! C t^{k+j}‖ = |y|^k/k! C |t|^{k+j}`, `abs_pow`). Value: `HasSum.prod_fiberwise`
   with the fibre sums `Σ_j C(j+(k+1), k+1) t^j = (1-t)^{-(k+2)}` (`hasSum_choose_mul_geometric_of_norm_lt_one'`,
   `‖t‖ = |t| < 1`) and the exponential series as in CcGenFunAbs (valid for every real argument).
2. `cc_lagP_genfun`: regroup the summable family of step 1 by `m = k + j`: `Finset.Nat.sigmaAntidiagonalEquivProd`
   transports it to `Σ m, antidiagonal m`; `HasSum.sigma` (or `HasSum.prod_fiberwise` after
   `Equiv.hasSum_iff`) gives `Σ_m Σ_{(k,j) ∈ antidiagonal m} … = closed form`. On the antidiagonal `k + j = m`:
   `C(j+k+1, k+1) = C(m+1, k+1) = C(m+1, m-k)` (`Nat.choose_symm_of_eq_add`/`Nat.choose_symm_diff`), `t^{k+j} = t^m`,
   and `Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk` turns the fibre sum into `Σ_{k ≤ m}`, which is
   `ccLagP m y * t^m` (`Finset.sum_mul`).
3. `cc_lag_genfun`: CcLagBasic `cc_lagL_eq_lagP` (`lagL m x = ccLagP m (-x)`), step 2 with `y = -x`,
   `-x * t / (1-t) = -(x * t)/(1-t)` (`neg_mul`, `neg_div`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cc_genfun_double {y t : ℝ} (ht : |t| < 1) :
    HasSum (fun p : ℕ × ℕ => y ^ p.1 / (p.1.factorial : ℝ) * ((p.2 + (p.1 + 1)).choose (p.1 + 1) : ℝ) *
        t ^ (p.1 + p.2))
      (Real.exp (y * t / (1 - t)) / (1 - t) ^ 2) := by
  have h1t : (0:ℝ) < 1 - t := by linarith [(abs_lt.mp ht).2]
  have h1ne : (1 - t) ≠ 0 := h1t.ne'
  set f : ℕ × ℕ → ℝ := fun p => y ^ p.1 / (p.1.factorial : ℝ) * ((p.2 + (p.1 + 1)).choose (p.1 + 1) : ℝ) *
        t ^ (p.1 + p.2) with hf
  have hfib : ∀ k : ℕ, HasSum (fun j => f (k, j)) (y ^ k / (k.factorial : ℝ) * t ^ k / (1 - t) ^ (k + 2)) := by
    intro k
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (k + 1)
      (r := t) (by rw [Real.norm_eq_abs]; exact ht)).mul_left
      (y ^ k / (k.factorial : ℝ) * t ^ k)
    convert h using 1
    · funext j
      simp only [hf, pow_add]
      ring
    · field_simp
  have hout : HasSum (fun k : ℕ => y ^ k / (k.factorial : ℝ) * t ^ k / (1 - t) ^ (k + 2))
      (Real.exp (y * t / (1 - t)) / (1 - t) ^ 2) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (y * t / (1 - t))).div_const ((1 - t) ^ 2)
    rw [← Real.exp_eq_exp_ℝ] at h
    convert h using 1
    funext k
    rw [div_pow, mul_pow]
    field_simp
    ring
  have hsum : Summable f := by
    have hab := cc_genfun_double_nonneg (abs_nonneg y) (abs_nonneg t) ht
    refine Summable.of_norm_bounded hab.summable ?_
    intro p
    simp only [hf, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    exact le_rfl
  have h2 := hsum.hasSum.prod_fiberwise (fun k => (hfib k))
  have := h2.unique hout
  rw [← this]
  exact hsum.hasSum

theorem cc_lagP_genfun {y t : ℝ} (ht : |t| < 1) :
    HasSum (fun m : ℕ => ccLagP m y * t ^ m) (Real.exp (y * t / (1 - t)) / (1 - t) ^ 2) := by
  have h := cc_genfun_double (y := y) ht
  have h2 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr h
  refine h2.sigma (fun m => ?_)
  convert hasSum_fintype _ using 1
  simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal m)
    (fun p : ℕ × ℕ => y ^ p.1 / (p.1.factorial : ℝ) *
      ((p.2 + (p.1 + 1)).choose (p.1 + 1) : ℝ) * t ^ (p.1 + p.2))]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ccLagP, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc : (m - k + (k + 1)).choose (k + 1) = (m + 1).choose (m - k) := by
    rw [show m - k + (k + 1) = m + 1 by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  have hp : k + (m - k) = m := by omega
  simp only [hc, hp]
  ring

theorem cc_lag_genfun (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun m : ℕ => lagL m x * t ^ m) (Real.exp (-(x * t) / (1 - t)) / (1 - t) ^ 2) := by
  have h := cc_lagP_genfun (y := -x) ht
  simp only [cc_lagL_eq_lagP]
  rwa [neg_mul] at h

end GwPaper.Cr
