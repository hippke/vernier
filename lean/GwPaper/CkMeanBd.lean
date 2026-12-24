-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkK4
import GwPaper.CkTaylor

/-!
# CkMeanBd: lower bounds for the conditional mean (U6 Lemma R'1 (v))

For a unit `u` and `τ ≥ 0`, with `v = u·l`: `Re γ̃ = E cos(τ v) ≥ 1 - τ²/2`, `Σ_a Re β_a u_a = E[v sin(τ v)] ≥ τ - τ³K4/6`,
and `|Σ_a Re β_a w_a| = |E[(w·l) sin(τ v)]| ≤ τ |w|` (Cauchy-Schwarz, `sin² x ≤ x²`, `E (w·l)² = |w|²`, `E v² = 1`).

## Plan
* Real parts: `(ckGm s).re = chAvg (fun σ => cos (ckLin s σ))` and `(ckBeta s a).re = chAvg (fun σ => l_a σ * sin (ckLin s σ))`
  (`ckAvgC` of a complex continuous function: `intervalIntegral.integral_re`/`Complex.reCLM.intervalIntegral_comp_comm`,
  `Complex.exp_re`, `Complex.mul_re`). Note `ckLin (τ • u) = τ * ckLin u` (`Finset.mul_sum`).
* `ck_gm_re_ge`: `ck_cos_ge` pointwise + `intervalIntegral.integral_mono_on`, `ck_lin_sq u`, `chAvg 1 = 1`.
* `ck_beta_dir_ge`: `Σ_a sin(τv) l_a u_a = v sin(τ v)`; `ck_mul_sin_ge` pointwise; `ck_lin_sq u = 1`; `ck_K4 u hu`; `τ³ ≥ 0`.
* `ck_beta_re_abs`: `Σ_a Re β_a w_a = avg((w·l) sin(τ v))`; integral Cauchy-Schwarz (`integral_mul_le_Lp_mul_Lq_of_nonneg`
  with p = q = 2, or the discriminant argument with `avg ((w·l) - t sin(τv))² ≥ 0`), `ck_sin_sq_le`, `ck_lin_sq`.
Expected 120-220 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private theorem ckmb_legP_cont (k : ℕ) : Continuous (chLegP k) := by
  by_cases hk : k ≤ 6
  · interval_cases k <;> (eta_expand; simp only [chLegP]; fun_prop)
  · have : chLegP k = fun _ => 0 := by
      funext σ
      rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | simp [chLegP]
    rw [this]; exact continuous_const

private theorem ckmb_legN_cont (k : ℕ) : Continuous (chLegN k) := by
  unfold chLegN
  exact continuous_const.mul (ckmb_legP_cont k)

private theorem ckmb_lin_cont (u : Fin 3 → ℝ) : Continuous (ckLin u) := by
  unfold ckLin
  exact continuous_finsetSum _ fun a _ => continuous_const.mul (ckmb_legN_cont _)

private theorem ckmb_lin_smul (τ : ℝ) (u : Fin 3 → ℝ) (σ : ℝ) : ckLin (τ • u) σ = τ * ckLin u σ := by
  unfold ckLin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem ckmb_avg_mono (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (h : ∀ σ, f σ ≤ g σ) :
    chAvg f ≤ chAvg g := by
  unfold chAvg
  have := intervalIntegral.integral_mono_on (a := (-1 : ℝ)) (b := 1) (by norm_num)
    (hf.intervalIntegrable (μ := volume) _ _) (hg.intervalIntegrable (μ := volume) _ _) (fun σ _ => h σ)
  linarith

private theorem ckmb_avg_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    chAvg (fun σ => f σ + g σ) = chAvg f + chAvg g := by
  unfold chAvg
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

private theorem ckmb_avg_sub (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    chAvg (fun σ => f σ - g σ) = chAvg f - chAvg g := by
  unfold chAvg
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

private theorem ckmb_avg_const_mul (c : ℝ) (f : ℝ → ℝ) : chAvg (fun σ => c * f σ) = c * chAvg f := by
  unfold chAvg
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem ckmb_avg_one : chAvg (fun _ => (1 : ℝ)) = 1 := by
  unfold chAvg
  simp
  norm_num

private theorem ckmb_avg_sum (S : Finset (Fin 3)) (F : Fin 3 → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) :
    chAvg (fun s => ∑ i ∈ S, F i s) = ∑ i ∈ S, chAvg (F i) := by
  unfold chAvg
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hF i).intervalIntegrable _ _), Finset.mul_sum]

private theorem ckmb_avgC_re (f : ℝ → ℂ) (hf : Continuous f) :
    (ckAvgC f).re = chAvg (fun σ => (f σ).re) := by
  unfold ckAvgC chAvg
  have h := intervalIntegral.intervalIntegral_re (f := f) (a := (-1 : ℝ)) (b := 1) (μ := volume)
    (hf.intervalIntegrable _ _)
  simp only [RCLike.re_to_complex] at h
  simp only [Complex.mul_re, Complex.div_re, Complex.one_re, Complex.one_im, Complex.re_ofNat,
    Complex.im_ofNat]
  rw [← h]
  norm_num

private theorem ckmb_cont_gm (s : Fin 3 → ℝ) :
    Continuous fun σ : ℝ => Complex.exp (-(Complex.I * (ckLin s σ : ℂ))) := by
  have := ckmb_lin_cont s
  fun_prop

private theorem ckmb_cont_beta (s : Fin 3 → ℝ) (a : Fin 3) :
    Continuous fun σ : ℝ =>
      Complex.I * (chLegN (a.val + 1) σ : ℂ) * Complex.exp (-(Complex.I * (ckLin s σ : ℂ))) := by
  have := ckmb_lin_cont s
  have := ckmb_legN_cont (a.val + 1)
  fun_prop

private theorem ckmb_gm_re (s : Fin 3 → ℝ) : (ckGm s).re = chAvg (fun σ => Real.cos (ckLin s σ)) := by
  unfold ckGm
  rw [ckmb_avgC_re _ (ckmb_cont_gm s)]
  congr 1
  funext σ
  simp [Complex.exp_re]

private theorem ckmb_beta_re (s : Fin 3 → ℝ) (a : Fin 3) :
    (ckBeta s a).re = chAvg (fun σ => chLegN (a.val + 1) σ * Real.sin (ckLin s σ)) := by
  unfold ckBeta
  rw [ckmb_avgC_re _ (ckmb_cont_beta s a)]
  congr 1
  funext σ
  simp [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]

private theorem ckmb_lin_sum (u : Fin 3 → ℝ) (σ : ℝ) :
    ∑ a, chLegN (a.val + 1) σ * u a = ckLin u σ := by
  unfold ckLin
  exact Finset.sum_congr rfl fun a _ => by ring

theorem ck_gm_re_ge {τ : ℝ} (hτ : 0 ≤ τ) {u : Fin 3 → ℝ} (hu : ∑ a, u a ^ 2 = 1) :
    1 - τ ^ 2 / 2 ≤ (ckGm (τ • u)).re := by
  rw [ckmb_gm_re]
  have hc := ckmb_lin_cont u
  have h1 : chAvg (fun σ => 1 - (τ * ckLin u σ) ^ 2 / 2) = 1 - τ ^ 2 / 2 := by
    have e : (fun σ => 1 - (τ * ckLin u σ) ^ 2 / 2)
        = fun σ => (fun _ => (1 : ℝ)) σ - (τ ^ 2 / 2) * ckLin u σ ^ 2 := by
      funext σ; ring
    rw [e, ckmb_avg_sub, ckmb_avg_const_mul, ckmb_avg_one, ck_lin_sq, hu]
    all_goals try fun_prop
    ring
  rw [← h1]
  refine ckmb_avg_mono _ _ (by fun_prop) ?_ fun σ => ?_
  · have := ckmb_lin_cont (τ • u)
    fun_prop
  · rw [ckmb_lin_smul]
    exact ck_cos_ge _

theorem ck_beta_dir_ge {τ : ℝ} (hτ : 0 ≤ τ) {u : Fin 3 → ℝ} (hu : ∑ a, u a ^ 2 = 1) :
    τ - τ ^ 3 * (ckK4 : ℝ) / 6 ≤ ∑ a, (ckBeta (τ • u) a).re * u a := by
  have hc := ckmb_lin_cont u
  have hl := fun a : Fin 3 => ckmb_legN_cont (a.val + 1)
  have hsum : ∑ a, (ckBeta (τ • u) a).re * u a
      = chAvg (fun σ => ckLin u σ * Real.sin (τ * ckLin u σ)) := by
    have e : ∀ a : Fin 3, (ckBeta (τ • u) a).re * u a
        = chAvg (fun σ => u a * (chLegN (a.val + 1) σ * Real.sin (τ * ckLin u σ))) := by
      intro a
      rw [ckmb_beta_re, ckmb_avg_const_mul]
      simp only [ckmb_lin_smul]
      ring
    rw [Finset.sum_congr rfl fun a _ => e a, ← ckmb_avg_sum Finset.univ _ (fun a => by
      have := hl a; fun_prop)]
    congr 1
    funext σ
    have : ∀ a : Fin 3, u a * (chLegN (a.val + 1) σ * Real.sin (τ * ckLin u σ))
        = (chLegN (a.val + 1) σ * u a) * Real.sin (τ * ckLin u σ) := fun a => by ring
    rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.sum_mul, ckmb_lin_sum]
  rw [hsum]
  have h1 : chAvg (fun σ => τ * ckLin u σ ^ 2 - τ ^ 3 * ckLin u σ ^ 4 / 6) =
      τ - τ ^ 3 * (chAvg (fun σ => ckLin u σ ^ 4)) / 6 := by
    have e : (fun σ => τ * ckLin u σ ^ 2 - τ ^ 3 * ckLin u σ ^ 4 / 6)
        = fun σ => τ * ckLin u σ ^ 2 - (τ ^ 3 / 6) * ckLin u σ ^ 4 := by
      funext σ; ring
    rw [e, ckmb_avg_sub, ckmb_avg_const_mul, ckmb_avg_const_mul, ck_lin_sq, hu]
    all_goals try fun_prop
    ring
  have h4 := ck_K4 u hu
  have h3 : 0 ≤ τ ^ 3 := pow_nonneg hτ 3
  have hle : chAvg (fun σ => τ * ckLin u σ ^ 2 - τ ^ 3 * ckLin u σ ^ 4 / 6) ≤
      chAvg (fun σ => ckLin u σ * Real.sin (τ * ckLin u σ)) :=
    ckmb_avg_mono _ _ (by fun_prop) (by fun_prop) fun σ => ck_mul_sin_ge hτ _
  rw [h1] at hle
  nlinarith

theorem ck_beta_re_abs {τ : ℝ} (hτ : 0 ≤ τ) {u : Fin 3 → ℝ} (hu : ∑ a, u a ^ 2 = 1) (w : Fin 3 → ℝ) :
    |∑ a, (ckBeta (τ • u) a).re * w a| ≤ τ * ckNorm3 w := by
  have hc := ckmb_lin_cont u
  have hcw := ckmb_lin_cont w
  have hl := fun a : Fin 3 => ckmb_legN_cont (a.val + 1)
  set S : ℝ → ℝ := fun σ => Real.sin (τ * ckLin u σ) with hS
  have hSc : Continuous S := by simp only [hS]; fun_prop
  set m : ℝ := ∑ a, (ckBeta (τ • u) a).re * w a with hm
  have hmeq : m = chAvg (fun σ => ckLin w σ * S σ) := by
    have e : ∀ a : Fin 3, (ckBeta (τ • u) a).re * w a
        = chAvg (fun σ => w a * (chLegN (a.val + 1) σ * S σ)) := by
      intro a
      rw [ckmb_beta_re, ckmb_avg_const_mul]
      simp only [ckmb_lin_smul, hS]
      ring
    rw [hm, Finset.sum_congr rfl fun a _ => e a, ← ckmb_avg_sum Finset.univ _ (fun a => by
      have := hl a; simp only [hS]; fun_prop)]
    congr 1
    funext σ
    have : ∀ a : Fin 3, w a * (chLegN (a.val + 1) σ * S σ)
        = (chLegN (a.val + 1) σ * w a) * S σ := fun a => by ring
    rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.sum_mul, ckmb_lin_sum]
  set A : ℝ := ∑ a, w a ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun a _ => sq_nonneg _
  set C : ℝ := chAvg (fun σ => S σ ^ 2) with hC
  have hCle : C ≤ τ ^ 2 := by
    have : chAvg (fun σ => S σ ^ 2) ≤ chAvg (fun σ => τ ^ 2 * ckLin u σ ^ 2) :=
      ckmb_avg_mono _ _ (hSc.pow 2) (continuous_const.mul (hc.pow 2)) fun σ => by
        have := ck_sin_sq_le (τ * ckLin u σ)
        simp only [hS]; nlinarith
    rw [ckmb_avg_const_mul, ck_lin_sq, hu] at this
    linarith
  have hC0 : 0 ≤ C := by
    have := ckmb_avg_mono (fun _ => (0 : ℝ)) (fun σ => S σ ^ 2) continuous_const (hSc.pow 2)
      fun σ => sq_nonneg _
    have h0 : chAvg (fun _ => (0 : ℝ)) = 0 := by unfold chAvg; simp
    linarith
  have hdisc : ∀ t : ℝ, 0 ≤ C * (t * t) + (-2 * m) * t + A := by
    intro t
    have hq : 0 ≤ chAvg (fun σ => (ckLin w σ - t * S σ) ^ 2) :=
      le_trans (by unfold chAvg; simp) (ckmb_avg_mono (fun _ => (0 : ℝ)) _ continuous_const
        ((hcw.sub (continuous_const.mul hSc)).pow 2) fun σ => sq_nonneg _)
    have e : (fun σ => (ckLin w σ - t * S σ) ^ 2) =
        fun σ => (ckLin w σ ^ 2 - (2 * t) * (ckLin w σ * S σ)) + t ^ 2 * S σ ^ 2 := by
      funext σ; ring
    rw [e, ckmb_avg_add, ckmb_avg_sub, ckmb_avg_const_mul, ckmb_avg_const_mul, ck_lin_sq, ← hA, ← hmeq,
      ← hC] at hq
    all_goals try fun_prop
    nlinarith
  have hD := discrim_le_zero hdisc
  unfold discrim at hD
  have hm2 : m ^ 2 ≤ A * C := by nlinarith
  have hn : ckNorm3 w ^ 2 = A := by
    unfold ckNorm3; exact Real.sq_sqrt hA0
  have hn0 : 0 ≤ ckNorm3 w := Real.sqrt_nonneg _
  apply abs_le_of_sq_le_sq _ (mul_nonneg hτ hn0)
  rw [mul_pow, hn]
  nlinarith

end GwPaper.Cr
