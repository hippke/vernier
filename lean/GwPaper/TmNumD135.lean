-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmDefs

/-!
# Tm: numeric leaves of the certificate at D = 135 (cq = 1/5, Nstar = 3.8e13, x2 = 4.6, y0 = 1.35, σ = 1)

`rho2 135 (1/5) = 0.24 · 31536000 · 0.388 / 18225 = 161.13208888…`.
Family tops: coh 7; semi n = 2..32: none; semi 64: 2; semi 128: 8; semi 256: 32; semi 512: 129.
Checked at 50 digits (cells ratios 1.0092 to 4e8; evidence margins
0.053 to 0.081).

Proof plan: as in `TmNumD100`. The coh leaf (λ = 4.4059556 > 1) needs `log(8λ/π) ≥ 2.32`
(e^2.32 < 10.2 < 8λ/π = 11.22).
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

private lemma rho2_135 : rho2 135 (1 / 5) = 293663232 / 1822500 := by
  unfold rho2 gp Tobs; norm_num

theorem d135_coh_next : (3.8e13 : ℝ) ≤ cellsReal (St.coh 8) := by
  refine le_trans ?_ (cellsReal_coh_ge 8 0.000271 (by norm_num) ?_)
  · unfold VOLc TAUs Tobs; norm_num
  · unfold Ppoly; norm_num

theorem d135_coh_ev : blm 1 (rho2 135 (1 / 5) * ((7 : ℝ) / 256)) ≤ -1.35 + 1 * 4.6 := by
  have hl : rho2 135 (1 / 5) * ((7 : ℝ) / 256) = (293663232 / 1822500 * 7 / 256) := by
    rw [rho2_135]; norm_num
  rw [hl]
  have h1 : blm 1 ((293663232 / 1822500 * 7 / 256) : ℝ) ≤ lapl (293663232 / 1822500 * 7 / 256) := by
    unfold blm
    simp only [le_refl, ite_true]
    calc min (1 * lapl (293663232 / 1822500 * 7 / 256)) (1 * (1 + 1) * ((293663232 / 1822500 * 7 / 256) : ℝ) / 2)
        ≤ 1 * lapl (293663232 / 1822500 * 7 / 256) := min_le_left _ _
      _ = _ := one_mul _
  have h2 : lapl ((293663232 / 1822500 * 7 / 256) : ℝ) ≤
      (293663232 / 1822500 * 7 / 256) - Real.log (8 * (293663232 / 1822500 * 7 / 256) / π) / 2 := by
    unfold lapl
    rw [if_neg (by norm_num : ¬ (((293663232 / 1822500 * 7 / 256):ℝ) ≤ 1))]
    exact min_le_right _ _
  have hpi : π < 3.141593 := Real.pi_lt_d6
  have hpi0 : 0 < π := Real.pi_pos
  have hlog : (2.32 : ℝ) ≤ Real.log (8 * (293663232 / 1822500 * 7 / 256) / π) := by
    have hx : 0 < 8 * ((293663232 / 1822500 * 7 / 256) : ℝ) / π := by positivity
    rw [Real.le_log_iff_exp_le hx]
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2' : Real.exp 2 < 7.39 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      have := Real.exp_pos 1
      nlinarith
    have h3 : Real.exp 0.32 < 1 / (1 - 0.32) :=
      Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
    have h4 : Real.exp 2.32 = Real.exp 2 * Real.exp 0.32 := by
      rw [← Real.exp_add]; norm_num
    rw [h4]
    have h5 : (7.39 : ℝ) * (1 / (1 - 0.32)) ≤ 8 * (293663232 / 1822500 * 7 / 256) / π := by
      rw [le_div_iff₀ hpi0]
      norm_num
      nlinarith
    have := Real.exp_pos 0.32
    have := Real.exp_pos 2
    nlinarith
  linarith

theorem d135_semi_first (n : ℕ) (hn : n ∈ ({2, 4, 8, 16, 32} : Finset ℕ)) :
    (3.8e13 : ℝ) ≤ cellsReal (St.semi n 2) := by
  have hq : (0.0065 : ℝ) ^ 2 ≤ Ppoly (2 : ℕ) := by unfold Ppoly; norm_num
  have key := cellsReal_semi_ge n 2 0.0065 (by norm_num) hq
  refine le_trans ?_ key
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    (unfold VOLc TAUs Tobs; norm_num)

theorem d135_s64_next : (3.8e13 : ℝ) ≤ cellsReal (St.semi 64 3) := by
  refine le_trans ?_ (cellsReal_semi_ge 64 3 0.0411 (by norm_num) ?_)
  · unfold VOLc TAUs Tobs; norm_num
  · unfold Ppoly; norm_num

theorem d135_s128_next : (3.8e13 : ℝ) ≤ cellsReal (St.semi 128 9) := by
  refine le_trans ?_ (cellsReal_semi_ge 128 9 1.4646 (by norm_num) ?_)
  · unfold VOLc TAUs Tobs; norm_num
  · unfold Ppoly; norm_num

theorem d135_s256_next : (3.8e13 : ℝ) ≤ cellsReal (St.semi 256 33) := by
  refine le_trans ?_ (cellsReal_semi_ge 256 33 74.24 (by norm_num) ?_)
  · unfold VOLc TAUs Tobs; norm_num
  · unfold Ppoly; norm_num

theorem d135_s512_next : (3.8e13 : ℝ) ≤ cellsReal (St.semi 512 130) := by
  refine le_trans ?_ (cellsReal_semi_ge 512 130 4548 (by norm_num) ?_)
  · unfold VOLc TAUs Tobs; norm_num
  · unfold Ppoly; norm_num

theorem d135_s64_ev : (2 : ℝ) * blm 1 (rho2 135 (1 / 5) * (1 / (64 : ℝ))) ≤ -1.35 + 1 * 4.6 := by
  have := blm_one_le_sq (rho2 135 (1 / 5) * (1 / (64 : ℝ)))
  rw [rho2_135] at this ⊢
  norm_num at this ⊢
  linarith

theorem d135_s128_ev : (8 : ℝ) * blm 1 (rho2 135 (1 / 5) * (1 / (128 : ℝ))) ≤ -1.35 + 1 * 4.6 := by
  have := blm_one_le_sq (rho2 135 (1 / 5) * (1 / (128 : ℝ)))
  rw [rho2_135] at this ⊢
  norm_num at this ⊢
  linarith

theorem d135_s256_ev : (32 : ℝ) * blm 1 (rho2 135 (1 / 5) * (1 / (256 : ℝ))) ≤ -1.35 + 1 * 4.6 := by
  have := blm_one_le_sq (rho2 135 (1 / 5) * (1 / (256 : ℝ)))
  rw [rho2_135] at this ⊢
  norm_num at this ⊢
  linarith

theorem d135_s512_ev : (129 : ℝ) * blm 1 (rho2 135 (1 / 5) * (1 / (512 : ℝ))) ≤ -1.35 + 1 * 4.6 := by
  have := blm_one_le_sq (rho2 135 (1 / 5) * (1 / (512 : ℝ)))
  rw [rho2_135] at this ⊢
  norm_num at this ⊢
  linarith

end GwPaper.Tm
