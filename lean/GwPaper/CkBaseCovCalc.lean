-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkGamW
import GwPaper.ChMain
import GwPaper.ChCovMatch
import GwPaper.ChJetCov

/-!
# CkBaseCovCalc: explicit base covariances in the whitened, centred frame

Value-value `δ`, value-gradient and gradient-gradient from the jet covariance (`ch_jetCov_eq` / `ch_Amod_cov`: at 0
`DC(0)[v] = Rcov(iκ v₁)` and `-D²C(0)[v, w] = Rcov(E[ψ_v ψ_w])` with `E[ψ_k ψ_l] = Σ_a Mw_ka Mw_la + C1_k0 C1_l0`,
`ch_C2_zero`), value-at-step with value `Rcov(γ(-Δ))`, value-at-step with gradient `Rcov(Dγ(-Δ)[e_k])`.
The lemmas below are the combinations needed for `ckV` (rotated whitened gradient, rotated value at the step).

## Plan
* Express `ckBaseCov` entries through `fderiv` of `Δ ↦ Rcov (gam Δ) c c'` (linear in `gam`: `fderiv` of the
  `Rcov` entries = `Rcov` of `fderiv gam`, entrywise `re`/`im` of a complex derivative: `fderiv_re`-type, or `Rcov` is
  `ℝ`-linear in `g`: `ck_Rcov_add`, `ck_Rcov_real`).
* At 0: `fderiv gam 0 v = i Σ_k v_k chC1 k 0` (`ch_gam_iteratedFDeriv` with `n = 1`), second derivative
  `- E[ψ_v ψ_w]` (`n = 2`); then with `w_a = ckStep e_a`: `Σ_k (w_a)_k chMw k b = δ_ab` (`ck_mw_step`), so the rotated
  whitened gradient has identity covariance and is uncorrelated with the value (centring: `κ (w_a)₁` cancels `chC1 1 0`).
* At `-Δ`: `ck_rot_gam`, `ck_rot_dgam`.
Expected 150-260 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr



private lemma ckbcc_dir (k : Fin 3) : ckDirOf k.succ.castSucc = some (Pi.single k 1) := by
  fin_cases k <;> simp [ckDirOf]

private lemma ckbcc_pos (Δ : Θ) (k : Fin 3) : ckPos Δ k.succ.castSucc = 0 := by
  fin_cases k <;> simp [ckPos]

private lemma ckbcc_gam_zero : gam 0 = 1 := by
  have hT : (Tspan : ℂ) ≠ 0 := by exact_mod_cast (by norm_num [Tspan] : (0:ℝ) < Tspan).ne'
  simp [gam, phase]
  field_simp

private lemma ckbcc_V0 (c c' : Fin 4) : ckBaseCov 0 (c, 0) (c', 0) = if c = c' then 1 else 0 := by
  simp [ckBaseCov, ckPos, ckDirOf, ckC, ckbcc_gam_zero]
  fin_cases c <;> fin_cases c' <;> simp [Rcov]

private lemma ckbcc_legN0 (s : ℝ) : chLegN 0 s = 1 := by
  simp [chLegN, chLegP]

private lemma ckbcc_psi_single (k : Fin 3) (s : ℝ) : ∑ x, (Pi.single k 1 : Fin 3 → ℝ) x * chPsi x s = chPsi k s := by
  simp [Pi.single_apply]

private lemma ckbcc_Rcov_I_mul (x : ℝ) (c c' : Fin 4) : Rcov (Complex.I * (x : ℂ)) c c' = x * Rcov Complex.I c c' := by
  fin_cases c <;> fin_cases c' <;> simp [Rcov]

private lemma ckbcc_Rcov_mulr (x : ℝ) (g : ℂ) (c c' : Fin 4) : Rcov ((x : ℂ) * g) c c' = x * Rcov g c c' := by
  fin_cases c <;> fin_cases c' <;> simp [Rcov]

private lemma ckbcc_C1 (k : Fin 3) : chAvg (fun s => chPsi k s) = chC1 k 0 := by
  unfold chC1; simp [ckbcc_legN0]

private lemma ckbcc_C2 (k l : Fin 3) : chAvg (fun s => chPsi k s * chPsi l s) = chC2 k l 0 := by
  unfold chC2; simp [ckbcc_legN0]

private lemma ckbcc_prod_append {n m : ℕ} (u : Fin n → Θ) (v : Fin m → Θ) (s : ℝ) :
    ∏ r : Fin (n + m), ∑ k, Fin.append u v r k * chPsi k s =
      (∏ r : Fin n, ∑ k, u r k * chPsi k s) * ∏ r : Fin m, ∑ k, v r k * chPsi k s := by
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

private lemma ckbcc_dirs0 (s : ℝ) :
    ∏ r : Fin (jetOrd (Sum.inl ())), ∑ k, jetDirs (Sum.inl ()) r k * chPsi k s = 1 :=
  (Fin.prod_univ_zero _)

private lemma ckbcc_dirs1 (k : Fin 3) (s : ℝ) :
    ∏ r : Fin (jetOrd (Sum.inr (Sum.inl k))), ∑ j, jetDirs (Sum.inr (Sum.inl k)) r j * chPsi j s = chPsi k s :=
  (Fin.prod_univ_one _).trans (by simp [jetDirs, ckbcc_psi_single])

private lemma ckbcc_J1 (k : Fin 3) (c c' : Fin 4) : jetCov (c, Sum.inr (Sum.inl k)) (c', Sum.inl ()) = - (chC1 k 0 * Rcov Complex.I c c') := by
  rw [ch_jetCov_eq]
  simp_rw [ckbcc_prod_append, ckbcc_dirs0, ckbcc_dirs1]
  simp [jetOrd, ckbcc_Rcov_I_mul, ← ckbcc_C1]

private lemma ckbcc_J1' (k : Fin 3) (c c' : Fin 4) : jetCov (c, Sum.inl ()) (c', Sum.inr (Sum.inl k))  = chC1 k 0 * Rcov Complex.I c c' := by
  rw [ch_jetCov_eq]
  simp_rw [ckbcc_prod_append, ckbcc_dirs0, ckbcc_dirs1]
  simp [jetOrd, ckbcc_Rcov_I_mul, ← ckbcc_C1]

private lemma ckbcc_J2 (k l : Fin 3) (c c' : Fin 4) : jetCov (c, Sum.inr (Sum.inl k)) (c', Sum.inr (Sum.inl l))  = chC2 k l 0 * (if c = c' then 1 else 0) := by
  rw [ch_jetCov_eq]
  simp_rw [ckbcc_prod_append, ckbcc_dirs1]
  simp [jetOrd, ← ckbcc_C2]
  generalize chAvg (fun s => chPsi k s * chPsi l s) = x
  fin_cases c <;> fin_cases c' <;> simp [Rcov]

/-- `fun Δ => Rcov (gam Δ) c c'` is a real-linear functional of `gam`. -/
private def ckbcc_L (c c' : Fin 4) : ℂ →L[ℝ] ℝ :=
  Rcov 1 c c' • Complex.reCLM + Rcov Complex.I c c' • Complex.imCLM

private lemma ckbcc_L_apply (c c' : Fin 4) (g : ℂ) : ckbcc_L c c' g = Rcov g c c' := by
  simp only [ckbcc_L, add_apply, smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul]
  fin_cases c <;> fin_cases c' <;> simp [Rcov]

private lemma ckbcc_C_eq (c c' : Fin 4) : ckC c c' = (ckbcc_L c c') ∘ gam := by
  funext Δ; simp [ckC, ckbcc_L_apply]

private lemma ckbcc_C_cd (c c' : Fin 4) : ContDiff ℝ 2 (ckC c c') := by
  rw [ckbcc_C_eq]
  exact (ckbcc_L c c').contDiff.comp (ch_gam_contDiff 2)

private lemma ckbcc_V1a (k : Fin 3) (c c' : Fin 4) :
    ckBaseCov 0 (c, k.succ.castSucc) (c', 0) = -(chC1 k 0 * Rcov Complex.I c c') := by
  rw [← ckbcc_J1]
  simp only [ckBaseCov, ckbcc_dir, ckbcc_pos]
  simp [ckPos, ckDirOf]
  unfold jetCov
  simp [jetOrd, jetDirs]
  exact (iteratedFDeriv_one_apply (f := fun Δ => Rcov (gam Δ) c c') (x := 0) (fun _ => Pi.single k 1)).symm

private lemma ckbcc_V1b (k : Fin 3) (c c' : Fin 4) :
    ckBaseCov 0 (c, 0) (c', k.succ.castSucc) = chC1 k 0 * Rcov Complex.I c c' := by
  rw [← ckbcc_J1']
  simp only [ckBaseCov, ckbcc_dir, ckbcc_pos]
  simp [ckPos, ckDirOf]
  unfold jetCov
  simp [jetOrd, jetDirs]
  exact (iteratedFDeriv_one_apply (f := fun Δ => Rcov (gam Δ) c c') (x := 0) (fun _ => Pi.single k 1)).symm

private lemma ckbcc_V2 (k l : Fin 3) (c c' : Fin 4) :
    ckBaseCov 0 (c, k.succ.castSucc) (c', l.succ.castSucc) = chC2 k l 0 * (if c = c' then 1 else 0) := by
  rw [← ckbcc_J2]
  simp only [ckBaseCov, ckbcc_dir, ckbcc_pos]
  simp [ckPos, ckDirOf]
  unfold jetCov
  simp only [jetOrd, jetDirs]
  have hd : DifferentiableAt ℝ (fderiv ℝ (ckC c c')) 0 :=
    (((ckbcc_C_cd c c').fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) 0
  have h1 : fderiv ℝ (fun y => (fderiv ℝ (ckC c c') y) (Pi.single l 1)) 0 (Pi.single k 1) =
      fderiv ℝ (fderiv ℝ (ckC c c')) 0 (Pi.single k 1) (Pi.single l 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) (f := fun Δ => Rcov (gam Δ) c c') (z := 0)
    (Fin.append (fun _ : Fin 1 => (Pi.single k 1 : Θ)) fun _ : Fin 1 => (Pi.single l 1 : Θ))
  have m0 : Fin.append (fun _ : Fin 1 => (Pi.single k 1 : Θ)) (fun _ : Fin 1 => (Pi.single l 1 : Θ)) 0 = Pi.single k 1 :=
    Fin.append_left (fun _ : Fin 1 => (Pi.single k 1 : Θ)) (fun _ : Fin 1 => (Pi.single l 1 : Θ)) 0
  have m1 : Fin.append (fun _ : Fin 1 => (Pi.single k 1 : Θ)) (fun _ : Fin 1 => (Pi.single l 1 : Θ)) 1 = Pi.single l 1 :=
    Fin.append_right (fun _ : Fin 1 => (Pi.single k 1 : Θ)) (fun _ : Fin 1 => (Pi.single l 1 : Θ)) 0
  rw [m0, m1] at h2
  rw [h1]
  have h3 : (iteratedFDeriv ℝ (1 + 1) (fun Δ => Rcov (gam Δ) c c') 0)
        (Fin.append (fun _ : Fin 1 => (Pi.single k 1 : Θ)) fun _ : Fin 1 => (Pi.single l 1 : Θ)) =
      fderiv ℝ (fderiv ℝ (ckC c c')) 0 (Pi.single k 1) (Pi.single l 1) := h2
  exact (congrArg Neg.neg h3.symm).trans (by rw [pow_one, neg_one_mul]; rfl)

private lemma ckbcc_sumI (c c' : Fin 4) : ∑ e, Rcov Complex.I c e * (if e = c' then (1:ℝ) else 0) = Rcov Complex.I c c' := by
  simp [mul_ite]

private lemma ckbcc_C1k (k : Fin 3) : chC1 k 0 = if k = 1 then ckKc else 0 := by
  rw [ch_C1_zero]; rfl

private lemma ckbcc_quad (a b : Fin 3) :
    ∑ k : Fin 3, ∑ l : Fin 3, ckStep (Pi.single a 1) k * ckStep (Pi.single b 1) l * chC2 k l 0 =
      (if a = b then 1 else 0) + ckKc ^ 2 * ckStep (Pi.single a 1) 1 * ckStep (Pi.single b 1) 1 := by
  have e : ∀ k l : Fin 3, chC2 k l 0 = ∑ m, chMw k m * chMw l m + chC1 k 0 * chC1 l 0 := ch_C2_zero
  simp only [e, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin 3, ∑ l : Fin 3, ckStep (Pi.single a 1) k * ckStep (Pi.single b 1) l *
      ∑ m, chMw k m * chMw l m =
      ∑ m : Fin 3, (∑ k, chMw k m * ckStep (Pi.single a 1) k) * (∑ l, chMw l m * ckStep (Pi.single b 1) l) := by
    simp only [Fin.sum_univ_three]; ring
  have h2 : ∑ k : Fin 3, ∑ l : Fin 3, ckStep (Pi.single a 1) k * ckStep (Pi.single b 1) l *
      (chC1 k 0 * chC1 l 0) = ckKc ^ 2 * ckStep (Pi.single a 1) 1 * ckStep (Pi.single b 1) 1 := by
    simp only [ckbcc_C1k, Fin.sum_univ_three]; simp; ring
  rw [h1, h2]
  simp only [ck_mw_step]
  congr 1
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]

private lemma ckbcc_V3 (Δ : Θ) (e c' : Fin 4) :
    ckBaseCov Δ (e, 4) (c', 0) = Rcov (gam (-Δ)) e c' := by
  simp [ckBaseCov, ckPos, ckDirOf, ckC]

private lemma ckbcc_V5 (Δ : Θ) (e e' : Fin 4) :
    ckBaseCov Δ (e, 4) (e', 4) = if e = e' then 1 else 0 := by
  simp [ckBaseCov, ckPos, ckDirOf, ckC, ckbcc_gam_zero]
  fin_cases e <;> fin_cases e' <;> simp [Rcov]

private lemma ckbcc_V4 (Δ : Θ) (e c' : Fin 4) (k : Fin 3) :
    ckBaseCov Δ (e, 4) (c', k.succ.castSucc) = ckbcc_L e c' (fderiv ℝ gam (-Δ) (Pi.single k 1)) := by
  simp only [ckBaseCov, ckbcc_dir, ckbcc_pos]
  simp [ckPos, ckDirOf]
  rw [ckbcc_C_eq]
  have hg : DifferentiableAt ℝ gam (-Δ) := ((ch_gam_contDiff 1).differentiable (by norm_num)) _
  rw [((ckbcc_L e c').hasFDerivAt.comp (-Δ) hg.hasFDerivAt).fderiv]
  simp

/-- Combination of the derivative entry and the centring term. -/

private lemma ckbcc_comb (D γ : ℂ) (r : ℝ) (e c' : Fin 4) :
    Rcov D e c' + r * ∑ e', Rcov Complex.I c' e' * Rcov γ e e' = Rcov (D - Complex.I * (r : ℂ) * γ) e c' := by
  fin_cases e <;> fin_cases c' <;> simp [Rcov, Fin.sum_univ_four] <;> ring

private lemma ckbcc_single_sum (w : Θ) : ∑ k : Fin 3, w k • (Pi.single k 1 : Θ) = w := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

/-- Covariance of the rotated whitened gradient with the value: `E[J_a X(0)ᵀ] = 0`. -/
theorem ck_cov_J_val (a : Fin 3) (c c' : Fin 4) :
    ∑ k : Fin 3, ckStep (Pi.single a 1) k * ckBaseCov 0 (c, k.succ.castSucc) (c', 0) +
      ckKc * ckStep (Pi.single a 1) 1 * ∑ e, Rcov Complex.I c e * ckBaseCov 0 (e, 0) (c', 0) = 0 := by
  simp only [ckbcc_V1a, ckbcc_V0, ckbcc_sumI, ckbcc_C1k]
  simp [Fin.sum_univ_three]
  ring

/-- `E[J_a J_bᵀ] = δ_ab I`. -/
theorem ck_cov_J_J (a b : Fin 3) (c c' : Fin 4) :
    ∑ k : Fin 3, ∑ l : Fin 3, ckStep (Pi.single a 1) k * ckStep (Pi.single b 1) l *
        ckBaseCov 0 (c, k.succ.castSucc) (c', l.succ.castSucc) +
      ckKc * ckStep (Pi.single a 1) 1 * ∑ k : Fin 3, ckStep (Pi.single b 1) k *
        ∑ e, Rcov Complex.I c e * ckBaseCov 0 (e, 0) (c', k.succ.castSucc) +
      ckKc * ckStep (Pi.single b 1) 1 * ∑ k : Fin 3, ckStep (Pi.single a 1) k *
        ∑ e, Rcov Complex.I c' e * ckBaseCov 0 (c, k.succ.castSucc) (e, 0) +
      ckKc ^ 2 * ckStep (Pi.single a 1) 1 * ckStep (Pi.single b 1) 1 *
        ∑ e, ∑ e', Rcov Complex.I c e * Rcov Complex.I c' e' * ckBaseCov 0 (e, 0) (e', 0) =
      if a = b ∧ c = c' then 1 else 0 := by
  have hT1 : ∑ k : Fin 3, ∑ l : Fin 3, ckStep (Pi.single a 1) k * ckStep (Pi.single b 1) l *
        ckBaseCov 0 (c, k.succ.castSucc) (c', l.succ.castSucc) =
      ((if a = b then 1 else 0) + ckKc ^ 2 * ckStep (Pi.single a 1) 1 * ckStep (Pi.single b 1) 1) *
        (if c = c' then 1 else 0) := by
    rw [← ckbcc_quad, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ckbcc_V2]; ring
  rw [hT1]
  simp only [ckbcc_V1a, ckbcc_V1b, ckbcc_V0, ckbcc_C1k]
  simp [Fin.sum_univ_three, mul_ite]
  fin_cases c <;> fin_cases c' <;> fin_cases a <;> fin_cases b <;> simp [Rcov, Fin.sum_univ_four] <;> ring

/-- `E[X̃(Δ_s) X(0)ᵀ] = Rcov(ckGm s)` (rotation applied to the step value). -/
theorem ck_cov_step_val (s : Fin 3 → ℝ) (c c' : Fin 4) :
    ∑ e, ckRot (ckStep s) c e * ckBaseCov (ckStep s) (e, 4) (c', 0) = Rcov (ckGm s) c c' := by
  simp only [ckbcc_V3]
  rw [← ck_rot_gam s, Matrix.mul_apply]

/-- `E[X̃(Δ_s) J_aᵀ] = Rcov(β_a(s))`. -/
theorem ck_cov_step_J (s : Fin 3 → ℝ) (a : Fin 3) (c c' : Fin 4) :
    ∑ e, ckRot (ckStep s) c e * (∑ k : Fin 3, ckStep (Pi.single a 1) k * ckBaseCov (ckStep s) (e, 4) (c', k.succ.castSucc) +
      ckKc * ckStep (Pi.single a 1) 1 * ∑ e', Rcov Complex.I c' e' * ckBaseCov (ckStep s) (e, 4) (e', 0)) =
      Rcov (ckBeta s a) c c' := by
  have h1 : ∀ e, ∑ k : Fin 3, ckStep (Pi.single a 1) k * ckBaseCov (ckStep s) (e, 4) (c', k.succ.castSucc) +
      ckKc * ckStep (Pi.single a 1) 1 * ∑ e', Rcov Complex.I c' e' * ckBaseCov (ckStep s) (e, 4) (e', 0) =
      Rcov (fderiv ℝ gam (-(ckStep s)) (ckStep (Pi.single a 1)) -
        Complex.I * ((ckKc * ckStep (Pi.single a 1) 1 : ℝ) : ℂ) * gam (-(ckStep s))) e c' := by
    intro e
    rw [← ckbcc_comb]
    simp only [ckbcc_V3, ckbcc_V4, ← ckbcc_L_apply]
    congr 1
    set w := ckStep (Pi.single a 1) with hw
    have : ∑ k : Fin 3, w k * ckbcc_L e c' (fderiv ℝ gam (-(ckStep s)) (Pi.single k 1)) =
        ckbcc_L e c' (fderiv ℝ gam (-(ckStep s)) w) := by
      conv_rhs => rw [← ckbcc_single_sum w]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [this]
  simp only [h1]
  rw [← ck_rot_dgam s a, Matrix.mul_apply]

/-- `E[X̃(Δ_s) X̃(Δ_s)ᵀ] = I`. -/
theorem ck_cov_step_step (s : Fin 3 → ℝ) (c c' : Fin 4) :
    ∑ e, ∑ e', ckRot (ckStep s) c e * ckRot (ckStep s) c' e' * ckBaseCov (ckStep s) (e, 4) (e', 4) =
      if c = c' then 1 else 0 := by
  simp only [ckbcc_V5, mul_ite, mul_one, mul_zero]
  have h : ckRot (ckStep s) * (ckRot (ckStep s))ᵀ = 1 := mul_eq_one_comm.mp (ck_rot_orth _)
  have h2 := congrFun (congrFun h c) c'
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  simp only [Matrix.transpose_apply] at h2
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact h2

end GwPaper.Cr
