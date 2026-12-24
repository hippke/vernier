-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaParamInt

/-!
# Ca: the template correlation `γ` — smoothness, `γ(0) = 1`, symmetry, inner-product form

**Plan.**
* `ca_caE_contDiff`, `ca_caE1_contDiff`, `ca_caE2_contDiff`: `caE` is `exp` of a polynomial in `(θ, t)`
  (`phase` is `2π(θ 0 t + θ 1 t²/2 + θ 2 t³/6)`): `fun_prop`/`ContDiff.cexp`, `contDiff_apply`,
  `Complex.ofRealCLM.contDiff.comp`; `caE1`, `caE2` are products of polynomials and `caE`.
* `ca_gam_contDiff`: `gam Δ = T⁻¹ * ∫ 1 • exp(i φ_Δ t)`, `ca_contDiff_paramInt` with `K = 1`
  (`exp(i φ_Δ t) = caE (-Δ) t`, or directly `fun_prop` for the integrand).
* `ca_gam_zero`: `phase 0 t = 0`, `∫_{-T/2}^{T/2} 1 = T`, `T ≠ 0`.
* `ca_gam_neg`: `phase (-Δ) t = -phase Δ t`; `exp(-i x) = conj (exp(i x))` (`Complex.exp_conj`),
  `integral_conj` (`intervalIntegral.integral_conj` or `integral_conj` on `Ι`).
* `ca_gam_inner`: `phase` is linear in `θ` (`phase (θ' - θ) t = phase θ' t - phase θ t`), so
  `caE θ t * conj (caE θ' t) = exp(i φ_{θ'-θ}(t))` (`Complex.exp_add`, `Complex.exp_conj`).
* `ca_Rcov_zero`: `Rcov 1 = 1` (`ext i j; fin_cases i <;> fin_cases j <;> simp [Rcov]`).
* `ca_Rcov_contDiff`: entries are `±re`, `±im` of `gam` or `0`: `Complex.reCLM.contDiff.comp`.
* `ca_Rcov_neg`: from `ca_gam_neg`, `fin_cases`. About 150 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- The phase as a function of `(θ, t)` is polynomial. -/
theorem ca_phase_contDiff (n : ℕ) : ContDiff ℝ n (fun p : Θ × ℝ => phase p.1 p.2) := by
  unfold phase
  fun_prop

theorem ca_exp_phase_contDiff (n : ℕ) :
    ContDiff ℝ n (fun p : Θ × ℝ => Complex.exp (-(Complex.I * (phase p.1 p.2 : ℂ)))) := by
  have h1 : ContDiff ℝ n (fun p : Θ × ℝ => (phase p.1 p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ca_phase_contDiff n)
  exact ((contDiff_const.mul h1).neg).cexp

theorem ca_caE_contDiff (n : ℕ) : ContDiff ℝ n (Function.uncurry caE) := by
  exact ca_exp_phase_contDiff n

theorem ca_caE1_contDiff (n : ℕ) : ContDiff ℝ n (Function.uncurry caE1) := by
  have hp : ContDiff ℝ n (fun p : Θ × ℝ => (caPhase1 p.1 p.2 : ℂ)) := by
    have : ContDiff ℝ n (fun p : Θ × ℝ => caPhase1 p.1 p.2) := by
      unfold caPhase1
      fun_prop
    exact Complex.ofRealCLM.contDiff.comp this
  have h : Function.uncurry caE1 = fun p : Θ × ℝ =>
      -(Complex.I * (caPhase1 p.1 p.2 : ℂ)) * caE p.1 p.2 := rfl
  rw [h]
  exact ((contDiff_const.mul hp).neg).mul (ca_caE_contDiff n)

theorem ca_caE2_contDiff (n : ℕ) : ContDiff ℝ n (Function.uncurry caE2) := by
  have hp1 : ContDiff ℝ n (fun p : Θ × ℝ => (caPhase1 p.1 p.2 : ℂ)) := by
    have : ContDiff ℝ n (fun p : Θ × ℝ => caPhase1 p.1 p.2) := by
      unfold caPhase1
      fun_prop
    exact Complex.ofRealCLM.contDiff.comp this
  have hp2 : ContDiff ℝ n (fun p : Θ × ℝ => (caPhase2 p.1 p.2 : ℂ)) := by
    have : ContDiff ℝ n (fun p : Θ × ℝ => caPhase2 p.1 p.2) := by
      unfold caPhase2
      fun_prop
    exact Complex.ofRealCLM.contDiff.comp this
  have h : Function.uncurry caE2 = fun p : Θ × ℝ =>
      (-(Complex.I * (caPhase2 p.1 p.2 : ℂ)) - ((caPhase1 p.1 p.2 : ℂ)) ^ 2) * caE p.1 p.2 := rfl
  rw [h]
  exact (((contDiff_const.mul hp2).neg).sub (hp1.pow 2)).mul (ca_caE_contDiff n)

theorem ca_gam_contDiff (n : ℕ) : ContDiff ℝ n gam := by
  have hF : ContDiff ℝ n (Function.uncurry (fun (θ : Θ) (t : ℝ) => Complex.exp (Complex.I * (phase θ t : ℂ)))) := by
    have h1 : ContDiff ℝ n (fun p : Θ × ℝ => (phase p.1 p.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (ca_phase_contDiff n)
    exact (contDiff_const.mul h1).cexp
  have hF' : ∀ m : ℕ, ContDiff ℝ m (Function.uncurry (fun (θ : Θ) (t : ℝ) => Complex.exp (Complex.I * (phase θ t : ℂ)))) := by
    intro m
    have h1 : ContDiff ℝ m (fun p : Θ × ℝ => (phase p.1 p.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (ca_phase_contDiff m)
    exact (contDiff_const.mul h1).cexp
  have hI := ca_contDiff_paramInt_complex (fun (θ : Θ) (t : ℝ) => Complex.exp (Complex.I * (phase θ t : ℂ)))
    hF' (fun _ => 1) continuous_const (-(Tspan / 2)) (Tspan / 2) n
  have h2 : gam = fun Δ => (Tspan : ℂ)⁻¹ * ∫ t in (-(Tspan / 2))..(Tspan / 2),
      Complex.exp (Complex.I * (phase Δ t : ℂ)) * (1 : ℂ) := by
    funext Δ
    simp only [gam, mul_one]
  rw [h2]
  exact contDiff_const.mul hI

theorem ca_gam_zero : gam 0 = 1 := by
  have hT : (Tspan : ℂ) ≠ 0 := by
    unfold Tspan
    norm_num
  have hphase : ∀ t : ℝ, phase 0 t = 0 := by
    intro t
    simp [phase]
  unfold gam
  simp only [hphase, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hlen : Tspan / 2 - -(Tspan / 2) = Tspan := by ring
  rw [intervalIntegral.integral_const, hlen, Complex.real_smul, mul_one]
  field_simp

theorem ca_gam_neg (Δ : Θ) : gam (-Δ) = starRingEnd ℂ (gam Δ) := by
  have hphase : ∀ t : ℝ, phase (-Δ) t = -phase Δ t := by
    intro t
    unfold phase
    simp only [Pi.neg_apply]
    ring
  have hexp : ∀ t : ℝ, Complex.exp (Complex.I * (phase (-Δ) t : ℂ)) =
      starRingEnd ℂ (Complex.exp (Complex.I * (phase Δ t : ℂ))) := by
    intro t
    rw [← Complex.exp_conj, hphase]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  unfold gam
  simp only [hexp]
  rw [intervalIntegral, intervalIntegral, map_mul, map_inv₀, Complex.conj_ofReal, map_sub,
    integral_conj, integral_conj]

theorem ca_gam_inner (θ θ' : Θ) :
    gam (θ' - θ) = (Tspan : ℂ)⁻¹ * ∫ t in (-(Tspan / 2))..(Tspan / 2), caE θ t * starRingEnd ℂ (caE θ' t) := by
  have hphase : ∀ t : ℝ, phase (θ' - θ) t = phase θ' t - phase θ t := by
    intro t
    unfold phase
    simp only [Pi.sub_apply]
    ring
  have hpt : ∀ t : ℝ, caE θ t * starRingEnd ℂ (caE θ' t) =
      Complex.exp (Complex.I * (phase (θ' - θ) t : ℂ)) := by
    intro t
    unfold caE
    rw [← Complex.exp_conj, ← Complex.exp_add, hphase]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
    ring
  unfold gam
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only
  rw [hpt t]

theorem ca_Rcov_zero : Rcov (gam 0) = 1 := by
  rw [ca_gam_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rcov]

theorem ca_Rcov_contDiff (n : ℕ) (i j : Fin 4) : ContDiff ℝ n (fun Δ => Rcov (gam Δ) i j) := by
  have hre : ContDiff ℝ n (fun Δ => (gam Δ).re) :=
    Complex.reCLM.contDiff.comp (ca_gam_contDiff n)
  have him : ContDiff ℝ n (fun Δ => (gam Δ).im) :=
    Complex.imCLM.contDiff.comp (ca_gam_contDiff n)
  fin_cases i <;> fin_cases j <;> simp [Rcov]
  all_goals first
    | exact hre
    | exact him
    | exact him.neg
    | exact contDiff_const

theorem ca_Rcov_neg (Δ : Θ) (i j : Fin 4) : Rcov (gam (-Δ)) i j = Rcov (gam Δ) j i := by
  rw [ca_gam_neg]
  fin_cases i <;> fin_cases j <;> simp [Rcov]

end GwPaper.Cr
