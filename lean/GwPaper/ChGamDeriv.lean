-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: derivatives of the template correlation at 0

`γ(Δ) = T⁻¹ ∫_{-T/2}^{T/2} exp(i φ_Δ(t)) dt` with `φ_Δ(t)` LINEAR in `Δ`. Then `γ` is `C^n` for every `n` and
`Dⁿγ(0)[v₁, …, vₙ] = T⁻¹ ∫ Π_r (i φ_{v_r}(t)) dt`.

## Proof plan
* `phase` is linear in `Δ`: `phase Δ t = Σ_k Δ k * phase (Pi.single k 1) t`; write
  `Lt : Θ →L[ℝ] ℝ := fun Δ => phase Δ t` (`LinearMap.toContinuousLinearMap`, finite dimension).
* Integrand `F t Δ = exp(I * Lt Δ)` is smooth in `Δ` with `iteratedFDeriv ℝ n (F t) Δ vs = Π_r (I * Lt (vs r)) * F t Δ`
  (induction on `n`: `iteratedFDeriv_succ_apply_left`, `HasFDerivAt.cexp`, chain rule for `Complex.ofRealCLM ∘ Lt`);
  `‖·‖ ≤ Π_r ‖Lt‖ ‖vs r‖` uniformly for `t ∈ [-T/2, T/2]` (`‖Lt‖ ≤ 2π (T/2 + T²/8 + T³/48)`).
* Differentiation under the integral, by induction on `n`: `hasFDerivAt_integral_of_dominated_of_fderiv_le`
  (interval version `intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`) applied to the
  multilinear-map-valued integrand `t ↦ iteratedFDeriv ℝ n (F t) Δ` (continuous in `(t, Δ)`, bounded on compacts).
  Alternative: Mathlib's `VectorFourier.iteratedFDeriv_fourierIntegral` for the push-forward of the uniform law on
  `[-T/2, T/2]` under `t ↦ (t, t²/2, t³/6)` (a finite measure with all moments), with the bilinear pairing
  `(Δ, w) ↦ 2π ⟨Δ, w⟩`.
* `ch_gam_contDiff` follows from the same induction (`contDiff_iff_iteratedFDeriv` or `contDiff_succ_iff_hasFDerivAt`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-- The phase as a continuous linear functional of `Δ`. -/
def chLt (t : ℝ) : Θ →L[ℝ] ℝ :=
  (2 * π * t) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
    (2 * π * (t ^ 2 / 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
    (2 * π * (t ^ 3 / 6)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2

lemma chLt_apply (t : ℝ) (Δ : Θ) : chLt t Δ = phase Δ t := by
  simp only [chLt, phase, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

lemma chLt_cont : Continuous chLt := by
  unfold chLt; fun_prop

def chLc (t : ℝ) : Θ →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (chLt t))

lemma chLc_apply (t : ℝ) (Δ : Θ) : chLc t Δ = Complex.I * (phase Δ t : ℂ) := by
  simp [chLc, chLt_apply]

lemma chLc_cont : Continuous chLc := by
  unfold chLc
  exact ((Complex.ofRealCLM.compL ℝ Θ ℝ ℂ).continuous.comp chLt_cont).const_smul Complex.I

def chM (m : ℕ) (t : ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin m => Θ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℂ).compContinuousLinearMap (fun _ => chLc t)

lemma chM_apply (m : ℕ) (t : ℝ) (vs : Fin m → Θ) :
    chM m t vs = ∏ r, Complex.I * (phase (vs r) t : ℂ) := by
  simp [chM, ContinuousMultilinearMap.mkPiAlgebra_apply, chLc_apply]

lemma chM_cont (m : ℕ) : Continuous (chM m) := by
  have : chM m = fun t => ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin m => Θ) (fun _ : Fin m => ℂ) ℂ (fun _ => chLc t)
      (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℂ) := by
    funext t; rfl
  rw [this]
  exact (ContinuousLinearMap.apply ℝ _ _).continuous.comp
    ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin m => Θ) (fun _ : Fin m => ℂ) ℂ).cont.comp (continuous_pi fun _ => chLc_cont))

def chF (m : ℕ) (Δ : Θ) (t : ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin m => Θ) ℂ :=
  Complex.exp (chLc t Δ) • chM m t

lemma chF_cont (m : ℕ) (Δ : Θ) : Continuous (chF m Δ) := by
  unfold chF
  have h1 : Continuous fun t => chLc t Δ :=
    (ContinuousLinearMap.apply ℝ ℂ Δ).continuous.comp chLc_cont
  exact (Complex.continuous_exp.comp h1).smul (chM_cont m)

lemma chF_norm (m : ℕ) (Δ : Θ) (t : ℝ) : ‖chF m Δ t‖ = ‖chM m t‖ := by
  rw [chF, norm_smul, chLc_apply, Complex.norm_exp_I_mul_ofReal, one_mul]

lemma chF_hasFDerivAt (m : ℕ) (t : ℝ) (x : Θ) :
    HasFDerivAt (fun y => chF m y t) (chF (m + 1) x t).curryLeft x := by
  have h0 : HasFDerivAt (fun y => chLc t y) (chLc t) x := (chLc t).hasFDerivAt
  have h1 : HasFDerivAt (fun y => Complex.exp (chLc t y)) (Complex.exp (chLc t x) • chLc t) x :=
    h0.cexp
  have h : HasFDerivAt (fun y => Complex.exp (chLc t y) • chM m t)
      ((Complex.exp (chLc t x) • chLc t).smulRight (chM m t)) x := h1.smul_const (chM m t)
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext; intro h
  apply ContinuousMultilinearMap.ext; intro vs
  simp only [chF, ContinuousMultilinearMap.curryLeft_apply, ContinuousMultilinearMap.smul_apply,
    chM_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, chLc_apply]
  ring


lemma chInt_apply {m : ℕ} (f : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin m => Θ) ℂ)
    (hf : Continuous f) (a b : ℝ) (v : Fin m → Θ) :
    (∫ t in a..b, f t) v = ∫ t in a..b, f t v :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Θ) ℂ v).intervalIntegral_comp_comm
    (hf.intervalIntegrable a b)).symm

/-- The Taylor series of `gam`. -/
def chP (Δ : Θ) : FormalMultilinearSeries ℝ Θ ℂ := fun m =>
  (Tspan : ℂ)⁻¹ • ∫ t in (-(Tspan / 2))..(Tspan / 2), chF m Δ t

/-- Directional derivative of the integrand. -/
lemma chF_hasDerivAt_line (m : ℕ) (x h : Θ) (t s : ℝ) :
    HasDerivAt (fun s : ℝ => chF m (x + s • h) t)
      ((Complex.exp (chLc t (x + s • h)) * chLc t h) • chM m t) s := by
  have hline : HasDerivAt (fun s : ℝ => x + s • h) h s := by
    simpa using ((hasDerivAt_id s).smul_const h).const_add x
  have h0 : HasFDerivAt (fun y => chLc t y) (chLc t) (x + s • h) := (chLc t).hasFDerivAt
  have h1 := (h0.cexp.comp_hasDerivAt s hline).smul_const (chM m t)
  simpa [chF] using h1

lemma chP_hasDerivAt_line (m : ℕ) (x h : Θ) :
    HasDerivAt (fun s : ℝ => chP (x + s • h) m) ((chP x (m + 1)).curryLeft h) 0 := by
  have hc : ∀ s : ℝ, Continuous fun t => (Complex.exp (chLc t (x + s • h)) * chLc t h) • chM m t := by
    intro s
    have hL : ∀ v : Θ, Continuous fun t => chLc t v := fun v =>
      (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp chLc_cont
    exact ((Complex.continuous_exp.comp (hL _)).mul (hL h)).smul (chM_cont m)
  have hI := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := -(Tspan / 2)) (b := Tspan / 2)
    (F := fun s t => chF m (x + s • h) t)
    (F' := fun s t => (Complex.exp (chLc t (x + s • h)) * chLc t h) • chM m t) (x₀ := (0 : ℝ))
    (bound := fun t => ‖chLc t h‖ * ‖chM m t‖) (s := univ) univ_mem
    (Eventually.of_forall fun y => (chF_cont m _).aestronglyMeasurable)
    ((chF_cont m _).intervalIntegrable _ _)
    (hc 0).aestronglyMeasurable
    (ae_of_all _ fun t _ y _ => by
      rw [norm_smul, norm_mul, chLc_apply t (x + y • h), Complex.norm_exp_I_mul_ofReal, one_mul])
    ((((ContinuousLinearMap.apply ℝ ℂ h).continuous.comp chLc_cont).norm.mul
      (chM_cont m).norm).intervalIntegrable _ _)
    (ae_of_all _ fun t _ y _ => chF_hasDerivAt_line m x h t y)).2.const_smul ((Tspan : ℂ)⁻¹)
  convert hI using 1
  · funext s; rfl
  apply ContinuousMultilinearMap.ext; intro vs
  simp only [chP, ContinuousMultilinearMap.curryLeft_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul]
  rw [chInt_apply _ (chF_cont (m + 1) x), chInt_apply _ (hc 0)]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [chF, ContinuousMultilinearMap.smul_apply, chM_apply, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, smul_eq_mul, zero_smul, add_zero, chLc_apply]
  ring

lemma chP_hasFDerivAt (m : ℕ) (x : Θ) :
    HasFDerivAt (fun y => chP y m) (chP x (m + 1)).curryLeft x := by
  have hI := (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (a := -(Tspan / 2)) (b := Tspan / 2)
    (F := fun y t => chF m y t) (F' := fun y t => (chF (m + 1) y t).curryLeft) (x₀ := x)
    (bound := fun t => ‖chM (m + 1) t‖) (s := univ) univ_mem
    (Eventually.of_forall fun y => (chF_cont m y).aestronglyMeasurable)
    ((chF_cont m x).intervalIntegrable _ _)
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Θ) ℂ).continuous.comp_aestronglyMeasurable
      (chF_cont (m + 1) x).aestronglyMeasurable)
    (ae_of_all _ fun t _ y _ => by rw [ContinuousMultilinearMap.curryLeft_norm, chF_norm])
    ((chM_cont (m + 1)).norm.intervalIntegrable _ _)
    (ae_of_all _ fun t _ y _ => chF_hasFDerivAt m t y)).const_smul ((Tspan : ℂ)⁻¹)
  obtain ⟨D, hD⟩ : ∃ D, HasFDerivAt (fun y => chP y m) D x := ⟨_, hI⟩
  suffices e : D = (chP x (m + 1)).curryLeft by rwa [e] at hD
  apply ContinuousLinearMap.ext; intro h
  have hline : HasDerivAt (fun s : ℝ => x + s • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hD hline (by simp)
  exact h1.unique (chP_hasDerivAt_line m x h)

lemma chP_taylor : HasFTaylorSeriesUpTo (⊤ : ℕ∞) gam chP := by
  rw [hasFTaylorSeriesUpTo_top_iff' le_rfl]
  refine ⟨fun x => ?_, fun m x => chP_hasFDerivAt m x⟩
  simp only [ContinuousMultilinearMap.curry0, chP, ContinuousMultilinearMap.smul_apply]
  rw [chInt_apply _ (chF_cont 0 x)]
  simp [gam, chF, chM_apply, chLc_apply]

theorem ch_gam_contDiff (n : ℕ) : ContDiff ℝ n gam := by
  exact chP_taylor.contDiff.of_le (by exact_mod_cast le_top)

theorem ch_gam_iteratedFDeriv (n : ℕ) (vs : Fin n → Θ) :
    iteratedFDeriv ℝ n gam 0 vs =
      (Tspan : ℂ)⁻¹ * ∫ t in (-(Tspan / 2))..(Tspan / 2), ∏ r, (Complex.I * (phase (vs r) t : ℂ)) := by
  rw [← chP_taylor.eq_iteratedFDeriv (by exact_mod_cast le_top) 0]
  simp only [chP, ContinuousMultilinearMap.smul_apply, smul_eq_mul]
  rw [chInt_apply _ (chF_cont n 0)]
  simp [chF, chM_apply, chLc_apply, phase]

end GwPaper.Cr
