-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDefs
import GwPaper.ChLegOrth

/-!
# CkLegMom: moments of the whitened phase-gradient coordinates `l_a = p_{a+1}`

`E l_a = 0`, `E l_a l_b = δ_ab` (orthonormal Legendre polynomials on `U(-1,1)`), hence `E (s·l)² = |s|²`.
Source: U6 Lemma R'1 (i) (`E l = 0`, `E l lᵀ = I`).

## Plan
* All three are polynomial averages: `ch_avg_coeffs` (Ch) with the explicit coefficient vectors of `chLegN 1..3`
  (`chLegN j = √(2j+1) P_j`, products of `√3, √5, √7`: `Real.sq_sqrt`, `Real.sqrt_mul_self`), `fin_cases a <;> fin_cases b`,
  `norm_num`. `ck_lin_sq`: expand `(Σ_a s_a l_a)² = Σ_a Σ_b s_a s_b l_a l_b` (`Finset.sum_mul_sum`), linearity of `chAvg`
  (`ch_avg_const_mul`, integral of finite sums: `intervalIntegral.integral_finset_sum`), `ck_avg_ll`.
Expected 60-140 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private theorem ck_legP_cont (k : ℕ) : Continuous (chLegP k) := by
  by_cases hk : k ≤ 6
  · interval_cases k <;> (eta_expand; simp only [chLegP]; fun_prop)
  · have : chLegP k = fun _ => 0 := by
      funext s
      unfold chLegP
      split <;> first | rfl | (exfalso; omega)
    rw [this]; fun_prop

private theorem ck_legN_cont (k : ℕ) : Continuous (chLegN k) := by
  unfold chLegN
  exact continuous_const.mul (ck_legP_cont k)

private theorem ck_avg_sum {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) :
    chAvg (fun s => ∑ i ∈ S, F i s) = ∑ i ∈ S, chAvg (F i) := by
  unfold chAvg
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hF i).intervalIntegrable _ _), Finset.mul_sum]

theorem ck_avg_l (a : Fin 3) : chAvg (fun σ => chLegN (a.val + 1) σ) = 0 := by
  have h := ch_legN_orth (a.val + 1) 0 (by have := a.isLt; omega) (by norm_num)
  have hf : (fun σ => chLegN (a.val + 1) σ * chLegN 0 σ) = fun σ => chLegN (a.val + 1) σ := by
    funext σ
    simp [chLegN, chLegP]
  rw [hf] at h
  rw [h]
  simp

theorem ck_avg_ll (a b : Fin 3) :
    chAvg (fun σ => chLegN (a.val + 1) σ * chLegN (b.val + 1) σ) = if a = b then 1 else 0 := by
  have h := ch_legN_orth (a.val + 1) (b.val + 1) (by have := a.isLt; omega) (by have := b.isLt; omega)
  rw [h]
  by_cases hab : a = b
  · subst hab
    simp
  · have hne : a.val + 1 ≠ b.val + 1 := fun h' => hab (Fin.ext (by omega))
    rw [if_neg hne, if_neg hab]

private theorem ck_avg_const_mul (c : ℝ) (f : ℝ → ℝ) : chAvg (fun s => c * f s) = c * chAvg f := by
  unfold chAvg
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem ck_avg_ll_scaled (c : ℝ) (a b : Fin 3) :
    chAvg (fun σ => c * (chLegN (a.val + 1) σ * chLegN (b.val + 1) σ)) = c * (if a = b then 1 else 0) := by
  rw [ck_avg_const_mul, ck_avg_ll]

theorem ck_lin_sq (s : Fin 3 → ℝ) : chAvg (fun σ => ckLin s σ ^ 2) = ∑ a, s a ^ 2 := by
  have hfun : (fun σ => ckLin s σ ^ 2) =
      fun σ => ∑ a : Fin 3, ∑ b : Fin 3, (s a * s b) * (chLegN (a.val + 1) σ * chLegN (b.val + 1) σ) := by
    funext σ
    unfold ckLin
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hcont : ∀ a : Fin 3, Continuous (fun σ => ∑ b : Fin 3,
      (s a * s b) * (chLegN (a.val + 1) σ * chLegN (b.val + 1) σ)) := fun a =>
    continuous_finsetSum _ fun b _ =>
      continuous_const.mul ((ck_legN_cont _).mul (ck_legN_cont _))
  rw [hfun, ck_avg_sum Finset.univ _ hcont]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ck_avg_sum Finset.univ (fun b σ => (s a * s b) * (chLegN (a.val + 1) σ * chLegN (b.val + 1) σ))
    (fun b => continuous_const.mul ((ck_legN_cont _).mul (ck_legN_cont _)))]
  simp only [ck_avg_ll_scaled]
  simp [sq]

end GwPaper.Cr
