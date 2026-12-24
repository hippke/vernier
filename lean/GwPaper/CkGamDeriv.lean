-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDefs

/-!
# CkGamDeriv: derivative of the template correlation at any point

`Dγ(Δ)[v] = T⁻¹ ∫_{-T/2}^{T/2} i φ_v(t) e^{i φ_Δ(t)} dt` (differentiation under the integral; `φ` is linear in the
parameter). Needed for the cross covariance of the value at the step with the gradient at the source.

## Plan
* `phase` is linear in `θ`: `phase (Δ + h • v) t = phase Δ t + h * phase v t` (`unfold phase; simp; ring`).
* `HasFDerivAt` of `Δ ↦ ∫ exp(i φ_Δ(t)) dt` by `hasFDerivAt_integral_of_dominated_of_fderiv_le` on `Ι (-T/2) (T/2)`
  (`intervalIntegral` → set integral with `intervalIntegral.integral_of_le`), integrand derivative
  `t ↦ (exp(i φ_Δ t) * i) • (phaseCLM t)` with `‖·‖ ≤ 2π (T/2 + T²/8 + T³/48)` (bound `|phase v t| ≤ C ‖v‖` for `|t| ≤ T/2`),
  then `HasFDerivAt.const_mul`; finally `HasFDerivAt.fderiv` applied to `v` and `ContinuousLinearMap` evaluation under the
  integral (`ContinuousLinearMap.intervalIntegral_apply`). Alternatively reuse the proof of `ch_gam_iteratedFDeriv` (n = 1)
  at a general base point (the same dominated-convergence argument).
Expected 80-160 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-- The phase as a continuous linear functional of `Δ`. -/
def ckgdLt (t : ℝ) : Θ →L[ℝ] ℝ :=
  (2 * π * t) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
    (2 * π * (t ^ 2 / 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
    (2 * π * (t ^ 3 / 6)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2

lemma ckgdLt_apply (t : ℝ) (Δ : Θ) : ckgdLt t Δ = phase Δ t := by
  simp only [ckgdLt, phase, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

lemma ckgdLt_cont : Continuous ckgdLt := by
  unfold ckgdLt; fun_prop

def ckgdLc (t : ℝ) : Θ →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (ckgdLt t))

lemma ckgdLc_apply (t : ℝ) (Δ : Θ) : ckgdLc t Δ = Complex.I * (phase Δ t : ℂ) := by
  simp [ckgdLc, ckgdLt_apply]

lemma ckgdLc_cont : Continuous ckgdLc := by
  unfold ckgdLc
  exact ((Complex.ofRealCLM.compL ℝ Θ ℝ ℂ).continuous.comp ckgdLt_cont).const_smul Complex.I

def ckgdM (m : ℕ) (t : ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin m => Θ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℂ).compContinuousLinearMap (fun _ => ckgdLc t)

lemma ckgdM_apply (m : ℕ) (t : ℝ) (vs : Fin m → Θ) :
    ckgdM m t vs = ∏ r, Complex.I * (phase (vs r) t : ℂ) := by
  simp [ckgdM, ContinuousMultilinearMap.mkPiAlgebra_apply, ckgdLc_apply]

lemma ckgdM_cont (m : ℕ) : Continuous (ckgdM m) := by
  have : ckgdM m = fun t => ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin m => Θ) (fun _ : Fin m => ℂ) ℂ (fun _ => ckgdLc t)
      (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℂ) := by
    funext t; rfl
  rw [this]
  exact (ContinuousLinearMap.apply ℝ _ _).continuous.comp
    ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin m => Θ) (fun _ : Fin m => ℂ) ℂ).cont.comp (continuous_pi fun _ => ckgdLc_cont))

def ckgdF (m : ℕ) (Δ : Θ) (t : ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin m => Θ) ℂ :=
  Complex.exp (ckgdLc t Δ) • ckgdM m t

lemma ckgdF_cont (m : ℕ) (Δ : Θ) : Continuous (ckgdF m Δ) := by
  unfold ckgdF
  have h1 : Continuous fun t => ckgdLc t Δ :=
    (ContinuousLinearMap.apply ℝ ℂ Δ).continuous.comp ckgdLc_cont
  exact (Complex.continuous_exp.comp h1).smul (ckgdM_cont m)

lemma ckgdF_norm (m : ℕ) (Δ : Θ) (t : ℝ) : ‖ckgdF m Δ t‖ = ‖ckgdM m t‖ := by
  rw [ckgdF, norm_smul, ckgdLc_apply, Complex.norm_exp_I_mul_ofReal, one_mul]

lemma ckgdF_hasFDerivAt (m : ℕ) (t : ℝ) (x : Θ) :
    HasFDerivAt (fun y => ckgdF m y t) (ckgdF (m + 1) x t).curryLeft x := by
  have h0 : HasFDerivAt (fun y => ckgdLc t y) (ckgdLc t) x := (ckgdLc t).hasFDerivAt
  have h1 : HasFDerivAt (fun y => Complex.exp (ckgdLc t y)) (Complex.exp (ckgdLc t x) • ckgdLc t) x :=
    h0.cexp
  have h : HasFDerivAt (fun y => Complex.exp (ckgdLc t y) • ckgdM m t)
      ((Complex.exp (ckgdLc t x) • ckgdLc t).smulRight (ckgdM m t)) x := h1.smul_const (ckgdM m t)
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext; intro h
  apply ContinuousMultilinearMap.ext; intro vs
  simp only [ckgdF, ContinuousMultilinearMap.curryLeft_apply, ContinuousMultilinearMap.smul_apply,
    ckgdM_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, ckgdLc_apply]
  ring


lemma ckgdInt_apply {m : ℕ} (f : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin m => Θ) ℂ)
    (hf : Continuous f) (a b : ℝ) (v : Fin m → Θ) :
    (∫ t in a..b, f t) v = ∫ t in a..b, f t v :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Θ) ℂ v).intervalIntegral_comp_comm
    (hf.intervalIntegrable a b)).symm

/-- The Taylor series of `gam`. -/
def ckgdP (Δ : Θ) : FormalMultilinearSeries ℝ Θ ℂ := fun m =>
  (Tspan : ℂ)⁻¹ • ∫ t in (-(Tspan / 2))..(Tspan / 2), ckgdF m Δ t

/-- Directional derivative of the integrand. -/
lemma ckgdF_hasDerivAt_line (m : ℕ) (x h : Θ) (t s : ℝ) :
    HasDerivAt (fun s : ℝ => ckgdF m (x + s • h) t)
      ((Complex.exp (ckgdLc t (x + s • h)) * ckgdLc t h) • ckgdM m t) s := by
  have hline : HasDerivAt (fun s : ℝ => x + s • h) h s := by
    simpa using ((hasDerivAt_id s).smul_const h).const_add x
  have h0 : HasFDerivAt (fun y => ckgdLc t y) (ckgdLc t) (x + s • h) := (ckgdLc t).hasFDerivAt
  have h1 := (h0.cexp.comp_hasDerivAt s hline).smul_const (ckgdM m t)
  simpa [ckgdF] using h1

lemma ckgdP_hasDerivAt_line (m : ℕ) (x h : Θ) :
    HasDerivAt (fun s : ℝ => ckgdP (x + s • h) m) ((ckgdP x (m + 1)).curryLeft h) 0 := by
  have hc : ∀ s : ℝ, Continuous fun t => (Complex.exp (ckgdLc t (x + s • h)) * ckgdLc t h) • ckgdM m t := by
    intro s
    have hL : ∀ v : Θ, Continuous fun t => ckgdLc t v := fun v =>
      (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp ckgdLc_cont
    exact ((Complex.continuous_exp.comp (hL _)).mul (hL h)).smul (ckgdM_cont m)
  have hI := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := -(Tspan / 2)) (b := Tspan / 2)
    (F := fun s t => ckgdF m (x + s • h) t)
    (F' := fun s t => (Complex.exp (ckgdLc t (x + s • h)) * ckgdLc t h) • ckgdM m t) (x₀ := (0 : ℝ))
    (bound := fun t => ‖ckgdLc t h‖ * ‖ckgdM m t‖) (s := univ) univ_mem
    (Eventually.of_forall fun y => (ckgdF_cont m _).aestronglyMeasurable)
    ((ckgdF_cont m _).intervalIntegrable _ _)
    (hc 0).aestronglyMeasurable
    (ae_of_all _ fun t _ y _ => by
      rw [norm_smul, norm_mul, ckgdLc_apply t (x + y • h), Complex.norm_exp_I_mul_ofReal, one_mul])
    ((((ContinuousLinearMap.apply ℝ ℂ h).continuous.comp ckgdLc_cont).norm.mul
      (ckgdM_cont m).norm).intervalIntegrable _ _)
    (ae_of_all _ fun t _ y _ => ckgdF_hasDerivAt_line m x h t y)).2.const_smul ((Tspan : ℂ)⁻¹)
  convert hI using 1
  · funext s; rfl
  apply ContinuousMultilinearMap.ext; intro vs
  simp only [ckgdP, ContinuousMultilinearMap.curryLeft_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul]
  rw [ckgdInt_apply _ (ckgdF_cont (m + 1) x), ckgdInt_apply _ (hc 0)]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [ckgdF, ContinuousMultilinearMap.smul_apply, ckgdM_apply, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, smul_eq_mul, zero_smul, add_zero, ckgdLc_apply]
  ring

lemma ckgdP_hasFDerivAt (m : ℕ) (x : Θ) :
    HasFDerivAt (fun y => ckgdP y m) (ckgdP x (m + 1)).curryLeft x := by
  have hI := (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (a := -(Tspan / 2)) (b := Tspan / 2)
    (F := fun y t => ckgdF m y t) (F' := fun y t => (ckgdF (m + 1) y t).curryLeft) (x₀ := x)
    (bound := fun t => ‖ckgdM (m + 1) t‖) (s := univ) univ_mem
    (Eventually.of_forall fun y => (ckgdF_cont m y).aestronglyMeasurable)
    ((ckgdF_cont m x).intervalIntegrable _ _)
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Θ) ℂ).continuous.comp_aestronglyMeasurable
      (ckgdF_cont (m + 1) x).aestronglyMeasurable)
    (ae_of_all _ fun t _ y _ => by rw [ContinuousMultilinearMap.curryLeft_norm, ckgdF_norm])
    ((ckgdM_cont (m + 1)).norm.intervalIntegrable _ _)
    (ae_of_all _ fun t _ y _ => ckgdF_hasFDerivAt m t y)).const_smul ((Tspan : ℂ)⁻¹)
  obtain ⟨D, hD⟩ : ∃ D, HasFDerivAt (fun y => ckgdP y m) D x := ⟨_, hI⟩
  suffices e : D = (ckgdP x (m + 1)).curryLeft by rwa [e] at hD
  apply ContinuousLinearMap.ext; intro h
  have hline : HasDerivAt (fun s : ℝ => x + s • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hD hline (by simp)
  exact h1.unique (ckgdP_hasDerivAt_line m x h)

lemma ckgdP_taylor : HasFTaylorSeriesUpTo (⊤ : ℕ∞) gam ckgdP := by
  rw [hasFTaylorSeriesUpTo_top_iff' le_rfl]
  refine ⟨fun x => ?_, fun m x => ckgdP_hasFDerivAt m x⟩
  simp only [ContinuousMultilinearMap.curry0, ckgdP, ContinuousMultilinearMap.smul_apply]
  rw [ckgdInt_apply _ (ckgdF_cont 0 x)]
  simp [gam, ckgdF, ckgdM_apply, ckgdLc_apply]

theorem ck_gam_fderiv (Δ v : Θ) :
    fderiv ℝ gam Δ v = (Tspan : ℂ)⁻¹ * ∫ t in (-(Tspan / 2))..(Tspan / 2),
      Complex.I * (phase v t : ℂ) * Complex.exp (Complex.I * (phase Δ t : ℂ)) := by
  have h := HasFTaylorSeriesUpTo.hasFDerivAt ckgdP_taylor (by simp) Δ
  rw [h.fderiv]
  simp only [continuousMultilinearCurryFin1_apply, ckgdP, ContinuousMultilinearMap.smul_apply, smul_eq_mul]
  rw [ckgdInt_apply _ (ckgdF_cont 1 Δ)]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [ckgdF, ckgdM_apply, ckgdLc_apply]
  ring

end GwPaper.Cr
