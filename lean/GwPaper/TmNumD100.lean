-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmDefs

/-!
# Tm: numeric leaves of the certificate at D = 100 (cq = 1/5, Nstar = 1.38e12, x2 = 4.9, y0 = 1.4, σ = 1)

`rho2 100 (1/5) = 0.24 · 31536000 · gp(1/5) / 10⁴ = 293.663232` (gp(1/5) = 0.388).
Family tops (largest member with fewer than Nstar cells): coh 4; semi n = 2..64: none; semi 128: 2; semi 256: 10;
semi 512: 42. Checked at 50 digits (margins: cells ratios 1.0045 to
1.1e10; evidence margins 0.046 to 0.87).

Proof plan (each leaf 5 to 30 lines).
* cells leaves: unfold `cellsReal`, `VOLc`, `TAUs`, `Tobs`, `Ppoly`; `Real.pi_gt_d6` (π > 3.141592) for the lower
  bound of π³; `Real.le_sqrt` (or `Real.sqrt_le_sqrt` of a rational square) for the square root; `norm_num`.
* evidence leaves with `blm 1 λ`, λ ≤ 1 or λ²/4 branch (semi): unfold `blm`, `lapl`; `if_pos`/`if_neg` by
  `norm_num`; `min_le_iff`/`min_le_left`; `norm_num` (pure rational arithmetic after `rho2`, `gp` unfold).
* coh leaf (λ = 4.588488 > 1, logarithmic branch): `blm 1 λ ≤ 1 · (λ − log(8λ/π)/2)`; need
  `log(8λ/π) ≥ 2.18`: `Real.le_log_iff_exp_le`, `Real.exp_bound`/`Real.exp_one_lt_d9` (e^2.18 < 8.85 < 8λ/π = 11.68,
  `Real.pi_lt_d6`).
-/

open scoped Real

noncomputable section

namespace GwPaper.Tm

/-- Lower bound of the cell count from rational lower bounds of π and √Ppoly. -/
private lemma cellsReal_semi_ge (n j : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq : q ^ 2 ≤ Ppoly j) :
    VOLc * (3.141592 : ℝ) ^ 3 * (Tobs / n) ^ 6 * q ≤ cellsReal (St.semi n j) := by
  have hV : 0 < VOLc := by
    unfold VOLc TAUs; norm_num
  have hT : 0 < Tobs := by unfold Tobs; norm_num
  have hq' : q ≤ Real.sqrt (Ppoly j) := Real.le_sqrt_of_sq_le hq
  have hpi : (3.141592 : ℝ) ^ 3 ≤ π ^ 3 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 3
  unfold cellsReal
  have h6 : 0 ≤ (Tobs / n) ^ 6 := by positivity
  calc VOLc * (3.141592 : ℝ) ^ 3 * (Tobs / n) ^ 6 * q
      ≤ VOLc * π ^ 3 * (Tobs / n) ^ 6 * Real.sqrt (Ppoly j) := by
        apply mul_le_mul _ hq' hq0 (by positivity)
        apply mul_le_mul_of_nonneg_right _ h6
        exact mul_le_mul_of_nonneg_left hpi hV.le
    _ = _ := rfl

private lemma cellsReal_coh_ge (m : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq : q ^ 2 ≤ Ppoly 1) :
    VOLc * (3.141592 : ℝ) ^ 3 * (Tobs * m / 256) ^ 6 * q ≤ cellsReal (St.coh m) := by
  have hV : 0 < VOLc := by
    unfold VOLc TAUs; norm_num
  have hT : 0 < Tobs := by unfold Tobs; norm_num
  have hq' : q ≤ Real.sqrt (Ppoly 1) := Real.le_sqrt_of_sq_le hq
  have hpi : (3.141592 : ℝ) ^ 3 ≤ π ^ 3 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 3
  unfold cellsReal
  have h6 : 0 ≤ (Tobs * m / 256) ^ 6 := by positivity
  calc VOLc * (3.141592 : ℝ) ^ 3 * (Tobs * m / 256) ^ 6 * q
      ≤ VOLc * π ^ 3 * (Tobs * m / 256) ^ 6 * Real.sqrt (Ppoly 1) := by
        apply mul_le_mul _ hq' hq0 (by positivity)
        apply mul_le_mul_of_nonneg_right _ h6
        exact mul_le_mul_of_nonneg_left hpi hV.le
    _ = _ := rfl

private lemma blm_one_le_sq (lam : ℝ) : blm 1 lam ≤ lam ^ 2 / 4 := by
  have h : lapl lam ≤ lam ^ 2 / 4 := by
    unfold lapl
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold blm
  simp only [le_refl, ite_true]
  calc min (1 * lapl lam) (1 * (1 + 1) * lam / 2) ≤ 1 * lapl lam := min_le_left _ _
    _ ≤ _ := by linarith

private lemma rho2_100 : rho2 100 (1 / 5) = 293.663232 := by
  unfold rho2 gp Tobs; norm_num

theorem d100_coh_next : (1.38e12 : ℝ) ≤ cellsReal (St.coh 5) := by
  refine le_trans ?_ (cellsReal_coh_ge 5 0.00027 (by norm_num) ?_)
  · unfold VOLc TAUs Tobs; norm_num
  · unfold Ppoly; norm_num

theorem d100_coh_ev : blm 1 (rho2 100 (1 / 5) * ((4 : ℝ) / 256)) ≤ -1.4 + 1 * 4.9 := by
  rw [rho2_100]
  have hl : (293.663232 : ℝ) * (4 / 256) = 4.588488 := by norm_num
  rw [hl]
  have h1 : blm 1 (4.588488 : ℝ) ≤ lapl 4.588488 := by
    unfold blm
    simp only [le_refl, ite_true]
    calc min (1 * lapl 4.588488) (1 * (1 + 1) * (4.588488 : ℝ) / 2) ≤ 1 * lapl 4.588488 :=
          min_le_left _ _
      _ = _ := one_mul _
  have h2 : lapl (4.588488 : ℝ) ≤ 4.588488 - Real.log (8 * 4.588488 / π) / 2 := by
    unfold lapl
    rw [if_neg (by norm_num : ¬ ((4.588488:ℝ) ≤ 1))]
    exact min_le_right _ _
  have hpi : π < 3.141593 := Real.pi_lt_d6
  have hpi0 : 0 < π := Real.pi_pos
  have hlog : (2.18 : ℝ) ≤ Real.log (8 * 4.588488 / π) := by
    have hx : 0 < 8 * (4.588488 : ℝ) / π := by positivity
    rw [Real.le_log_iff_exp_le hx]
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2' : Real.exp 2 < 7.39 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      have := Real.exp_pos 1
      nlinarith
    have h3 : Real.exp 0.18 < 1 / (1 - 0.18) :=
      Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
    have h4 : Real.exp 2.18 = Real.exp 2 * Real.exp 0.18 := by
      rw [← Real.exp_add]; norm_num
    rw [h4]
    have h5 : (7.39 : ℝ) * (1 / (1 - 0.18)) ≤ 8 * 4.588488 / π := by
      rw [le_div_iff₀ hpi0]
      norm_num
      nlinarith
    have := Real.exp_pos 0.18
    have := Real.exp_pos 2
    nlinarith
  linarith

theorem d100_semi_first (n : ℕ) (hn : n ∈ ({2, 4, 8, 16, 32, 64} : Finset ℕ)) :
    (1.38e12 : ℝ) ≤ cellsReal (St.semi n 2) := by
  have hq : (0.0065 : ℝ) ^ 2 ≤ Ppoly (2 : ℕ) := by unfold Ppoly; norm_num
  have key := cellsReal_semi_ge n 2 0.0065 (by norm_num) hq
  refine le_trans ?_ key
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold VOLc TAUs Tobs; norm_num)

theorem d100_s128_next : (1.38e12 : ℝ) ≤ cellsReal (St.semi 128 3) := by
  refine le_trans ?_ (cellsReal_semi_ge 128 3 0.0411 (by norm_num) ?_)
  · unfold VOLc TAUs Tobs; norm_num
  · unfold Ppoly; norm_num

theorem d100_s256_next : (1.38e12 : ℝ) ≤ cellsReal (St.semi 256 11) := by
  refine le_trans ?_ (cellsReal_semi_ge 256 11 2.7 (by norm_num) ?_)
  · unfold VOLc TAUs Tobs; norm_num
  · unfold Ppoly; norm_num

theorem d100_s512_next : (1.38e12 : ℝ) ≤ cellsReal (St.semi 512 43) := by
  refine le_trans ?_ (cellsReal_semi_ge 512 43 164.3 (by norm_num) ?_)
  · unfold VOLc TAUs Tobs; norm_num
  · unfold Ppoly; norm_num

theorem d100_s128_ev : (2 : ℝ) * blm 1 (rho2 100 (1 / 5) * (1 / (128 : ℝ))) ≤ -1.4 + 1 * 4.9 := by
  have := blm_one_le_sq (rho2 100 (1 / 5) * (1 / (128 : ℝ)))
  rw [rho2_100] at this ⊢
  norm_num at this ⊢
  linarith

theorem d100_s256_ev : (10 : ℝ) * blm 1 (rho2 100 (1 / 5) * (1 / (256 : ℝ))) ≤ -1.4 + 1 * 4.9 := by
  have := blm_one_le_sq (rho2 100 (1 / 5) * (1 / (256 : ℝ)))
  rw [rho2_100] at this ⊢
  norm_num at this ⊢
  linarith

theorem d100_s512_ev : (42 : ℝ) * blm 1 (rho2 100 (1 / 5) * (1 / (512 : ℝ))) ≤ -1.4 + 1 * 4.9 := by
  have := blm_one_le_sq (rho2 100 (1 / 5) * (1 / (512 : ℝ)))
  rw [rho2_100] at this ⊢
  norm_num at this ⊢
  linarith

end GwPaper.Tm
