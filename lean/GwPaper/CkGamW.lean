-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkRcov
import GwPaper.CkGamDeriv
import GwPaper.ChJetCov
import GwPaper.ChCoefs

/-!
# CkGamW: phase centring and whitening of the template correlation

With `Δ = ckStep s` (so `chMwᵀ Δ = s`) and `σ = 2t/T`: `φ_Δ(Tσ/2) = κ Δ₁ + s·l(σ)` (`ch_phase_eq`, `ch_psi_expand`,
`ch_C1_zero`, `ch_C1_succ`). Hence `ckRot(Δ) Rcov(γ(-Δ)) = Rcov(ckGm s)` (covariance of the rotated value at the step with
the value at 0, and the rotated signal) and the rotated cross covariance with the gradient is `Rcov(β_a(s))`.
Source: U6 Lemma R'1 (i)-(ii) (centred phases), the design notes of part Ci Sect. 5 item 2.

## Plan
* `ck_mw_step`: `fin_cases a <;> simp [ckStep, chMw, Fin.sum_univ_three]`, `field_simp` (the diagonal entries of `chMw` are
  positive: ``ci_Tspan_pos``, `Real.sqrt_pos`), `ring`.
* `ck_phase_step`: `ch_phase_eq`, then `ch_psi_expand` for each `k`, `ch_C1_zero` (`chC1 k 0 = κ [k = 1]`), regroup
  `Σ_k Δ_k Σ_a chMw k a p_{a+1} = Σ_a (Σ_k chMw k a Δ_k) p_{a+1}` (`Finset.sum_comm`) and `ck_mw_step`.
* `ck_avg_change`: substitution `t = T σ/2` in the interval integral (`intervalIntegral.integral_comp_mul_left`), as in
  `ch_avg_subst` but complex valued.
* `ck_rot_gam`: `ck_Rcov_mul`; `gam (-Δ)` by `ck_avg_change` and `ck_phase_step` (note `phase (-Δ) t = - phase Δ t`);
  `exp(iκΔ₁) · exp(-i(κΔ₁ + s·l)) = exp(-i s·l)` (`Complex.exp_add`), pull the constant into the average.
* `ck_rot_dgam`: `ck_gam_fderiv` at `-Δ`, `phase w_a (Tσ/2) = κ (w_a)₁ + l_a(σ)` (`ck_phase_step` with `s = e_a`,
  `ckLin (Pi.single a 1) σ = chLegN (a+1) σ`), subtract `iκ(w_a)₁ γ(-Δ)`, multiply by `exp(iκΔ₁)` as above.
Expected 120-220 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ck_mw_step (s : Fin 3 → ℝ) (a : Fin 3) : ∑ k, chMw k a * ckStep s k = s a := by
  have h0 : chMw 0 0 ≠ 0 := by
    have := Real.sqrt_pos.mpr (show (0:ℝ) < 3 by norm_num)
    have := (by norm_num [Tspan] : (0:ℝ) < Tspan)
    simp only [chMw]; simp; positivity
  have h1 : chMw 1 1 ≠ 0 := by
    have := Real.sqrt_pos.mpr (show (0:ℝ) < 5 by norm_num)
    have := (by norm_num [Tspan] : (0:ℝ) < Tspan)
    simp only [chMw]; simp; positivity
  have h2 : chMw 2 2 ≠ 0 := by
    have := Real.sqrt_pos.mpr (show (0:ℝ) < 7 by norm_num)
    have := (by norm_num [Tspan] : (0:ℝ) < Tspan)
    simp only [chMw]; simp; positivity
  have e01 : chMw 0 1 = 0 := by simp [chMw]
  have e02 : chMw 0 2 = 0 := by simp [chMw]
  have e10 : chMw 1 0 = 0 := by simp [chMw]
  have e12 : chMw 1 2 = 0 := by simp [chMw]
  have e21 : chMw 2 1 = 0 := by simp [chMw]
  fin_cases a <;> simp only [Fin.sum_univ_three, ckStep, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp [e01, e02, e10, e12, e21] <;> field_simp <;> ring

theorem ck_phase_step (s : Fin 3 → ℝ) (σ : ℝ) :
    phase (ckStep s) (Tspan / 2 * σ) = ckKc * ckStep s 1 + ckLin s σ := by
  rw [ch_phase_eq]
  simp_rw [ch_psi_expand, ch_C1_zero, mul_add, Finset.sum_add_distrib]
  have e1 : ∑ k : Fin 3, ckStep s k * (if k = 1 then π * Tspan ^ 2 / 12 else 0) =
      ckKc * ckStep s 1 := by
    simp [Fin.sum_univ_three, ckKc]; ring
  have e2 : ∑ k : Fin 3, ckStep s k * ∑ a : Fin 3, chMw k a * chLegN (a.val + 1) σ = ckLin s σ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold ckLin
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← ck_mw_step s a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e1, e2]

theorem ck_avg_change (f : ℝ → ℂ) (hf : Continuous f) :
    (Tspan : ℂ)⁻¹ * ∫ t in (-(Tspan / 2))..(Tspan / 2), f t = ckAvgC fun σ => f (Tspan / 2 * σ) := by
  have _ := hf
  have hT : (0 : ℝ) < Tspan := (by norm_num [Tspan] : (0:ℝ) < Tspan)
  have hc : Tspan / 2 ≠ 0 := by positivity
  unfold ckAvgC
  rw [intervalIntegral.integral_comp_mul_left (fun t => f t) hc]
  simp only [smul_eq_mul, mul_neg, mul_one]
  have hT' : (Tspan : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [Complex.real_smul]
  push_cast
  field_simp

private lemma ckgw_phase_neg (Δ : Θ) (t : ℝ) : phase (-Δ) t = - phase Δ t := by
  simp only [phase, Pi.neg_apply]; ring

private lemma ckgw_avg_mul (c : ℂ) (F : ℝ → ℂ) : c * ckAvgC F = ckAvgC fun σ => c * F σ := by
  unfold ckAvgC
  rw [intervalIntegral.integral_const_mul]; ring

private lemma ckgw_avg_comb (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) (c d : ℂ) :
    c * ckAvgC f - d * ckAvgC g = ckAvgC fun σ => c * f σ - d * g σ := by
  unfold ckAvgC
  have h := intervalIntegral.integral_sub (a := -1) (b := 1) (μ := volume)
    (f := fun σ => c * f σ) (g := fun σ => d * g σ)
    ((continuous_const.mul hf).intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _)
  simp only at h ⊢
  rw [h, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma ckgw_pt (s : Fin 3 → ℝ) (σ : ℝ) :
    Complex.exp (Complex.I * ((ckKc * ckStep s 1 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (phase (-(ckStep s)) (Tspan / 2 * σ) : ℂ)) =
      Complex.exp (-(Complex.I * (ckLin s σ : ℂ))) := by
  rw [← Complex.exp_add, ckgw_phase_neg, ck_phase_step]
  congr 1
  push_cast
  ring

private lemma ckgw_legN_cont (a : Fin 3) : Continuous (chLegN (a.val + 1)) := by
  unfold chLegN
  refine continuous_const.mul ?_
  fin_cases a <;> (eta_expand; simp [chLegP]; fun_prop)

private lemma ckgw_lin_cont (s : Fin 3 → ℝ) : Continuous fun σ : ℝ => ckLin s σ := by
  unfold ckLin
  exact continuous_finsetSum _ (fun a _ => continuous_const.mul (ckgw_legN_cont a))

private lemma ckgw_cont (s : Fin 3 → ℝ) : Continuous fun σ : ℝ =>
    Complex.exp (-(Complex.I * (ckLin s σ : ℂ))) := by
  have := ckgw_lin_cont s
  fun_prop

private lemma ckgw_phase_cont (v : Θ) : Continuous fun t : ℝ => phase v t := by
  unfold phase; fun_prop

/-- `E · γ(-Δ) = γ̃` -/
private lemma ckgw_E_gam (s : Fin 3 → ℝ) :
    Complex.exp (Complex.I * ((ckKc * ckStep s 1 : ℝ) : ℂ)) * gam (-(ckStep s)) = ckGm s := by
  have hc : Continuous fun t : ℝ => Complex.exp (Complex.I * (phase (-(ckStep s)) t : ℂ)) := by
    have := ckgw_phase_cont (-(ckStep s)); fun_prop
  unfold gam
  rw [ck_avg_change _ hc, ckgw_avg_mul]
  unfold ckGm
  congr 1
  funext σ
  exact ckgw_pt s σ

theorem ck_rot_gam (s : Fin 3 → ℝ) : ckRot (ckStep s) * Rcov (gam (-(ckStep s))) = Rcov (ckGm s) := by
  unfold ckRot
  rw [ck_Rcov_mul, ckgw_E_gam]

private lemma ckgw_E_dgam (s : Fin 3 → ℝ) (a : Fin 3) :
    Complex.exp (Complex.I * ((ckKc * ckStep s 1 : ℝ) : ℂ)) *
      fderiv ℝ gam (-(ckStep s)) (ckStep (Pi.single a 1)) =
    ckAvgC fun σ => Complex.I * (((ckKc * ckStep (Pi.single a 1) 1 : ℝ) : ℂ) + (chLegN (a.val + 1) σ : ℂ)) *
      Complex.exp (-(Complex.I * (ckLin s σ : ℂ))) := by
  have hc : Continuous fun t : ℝ => Complex.I * (phase (ckStep (Pi.single a 1)) t : ℂ) *
      Complex.exp (Complex.I * (phase (-(ckStep s)) t : ℂ)) := by
    have := ckgw_phase_cont (-(ckStep s))
    have := ckgw_phase_cont (ckStep (Pi.single a 1))
    fun_prop
  rw [ck_gam_fderiv, ck_avg_change _ hc, ckgw_avg_mul]
  congr 1
  funext σ
  rw [mul_left_comm, ckgw_pt s σ, ck_phase_step]
  have : ckLin (Pi.single a 1) σ = chLegN (a.val + 1) σ := by
    unfold ckLin
    simp [Pi.single_apply]
  rw [this]
  push_cast
  ring

theorem ck_rot_dgam (s : Fin 3 → ℝ) (a : Fin 3) :
    ckRot (ckStep s) * Rcov (fderiv ℝ gam (-(ckStep s)) (ckStep (Pi.single a 1)) -
      Complex.I * ((ckKc * ckStep (Pi.single a 1) 1 : ℝ) : ℂ) * gam (-(ckStep s))) = Rcov (ckBeta s a) := by
  unfold ckRot
  rw [ck_Rcov_mul]
  congr 1
  have h1 := ckgw_E_dgam s a
  have h2 := ckgw_E_gam s
  have hcont := ckgw_cont s
  have hL : Continuous fun σ : ℝ => (chLegN (a.val + 1) σ : ℂ) := Complex.continuous_ofReal.comp (ckgw_legN_cont a)
  have h3 : Complex.exp (Complex.I * ((ckKc * ckStep s 1 : ℝ) : ℂ)) *
      (fderiv ℝ gam (-(ckStep s)) (ckStep (Pi.single a 1)) -
        Complex.I * ((ckKc * ckStep (Pi.single a 1) 1 : ℝ) : ℂ) * gam (-(ckStep s))) =
      1 * (Complex.exp (Complex.I * ((ckKc * ckStep s 1 : ℝ) : ℂ)) *
        fderiv ℝ gam (-(ckStep s)) (ckStep (Pi.single a 1))) -
      (Complex.I * ((ckKc * ckStep (Pi.single a 1) 1 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((ckKc * ckStep s 1 : ℝ) : ℂ)) * gam (-(ckStep s))) := by ring
  rw [h3, h1, h2]
  have h4 : ckGm s = ckAvgC fun σ => Complex.exp (-(Complex.I * (ckLin s σ : ℂ))) := rfl
  rw [h4, ckgw_avg_comb _ _ (by fun_prop) hcont]
  unfold ckBeta
  congr 1
  funext σ
  ring

end GwPaper.Cr
