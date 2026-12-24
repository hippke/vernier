-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs

/-!
# CiGam: elementary facts on the template correlation `gam` and the signal mean (package of part Ci)

Statements (all in the physical coordinates of `CrDefs`):
* `ci_Tspan_pos`: `0 < Tspan`.
* `ci_gam_zero`: `γ(0) = 1` (the phase of `Δ = 0` vanishes, `T⁻¹ ∫_{-T/2}^{T/2} 1 = 1`).
* `ci_Rcov_one`: `Rcov 1 = 1` (identity matrix).
* `ci_sigMean_self`: `sigMean θ₀ A θ₀ = A` (at the signal template the signal mean is the amplitude itself).
* `ci_gam_continuous`: `γ` is continuous.
* `ci_sigMean_continuous`: `θ ↦ sigMean θ₀ A θ` is continuous.
* `ci_sigMean_continuous_joint`: `(θ₀, A) ↦ sigMean θ₀ A θ` is continuous (for fixed `θ`).

Used by: `CiPointProb` (law of 2F at the signal template), `CiPowerMap` (continuity of the planted 2F path).

## Proof plan
* `ci_Tspan_pos`: `unfold Tspan; norm_num`.
* `ci_gam_zero`: `phase 0 t = 0` by `simp [phase]`; so the integrand is `Complex.exp 0 = 1`;
  `intervalIntegral.integral_const` gives `(T/2 - (-(T/2))) • 1 = T`; then `inv_mul_cancel₀` with `(Tspan:ℂ) ≠ 0`
  (`Complex.ofReal_ne_zero.2 ci_Tspan_pos.ne'`). Push casts with `push_cast; ring` where needed.
* `ci_Rcov_one`: `ext i j; fin_cases i <;> fin_cases j <;> simp [Rcov]` (`Complex.one_re`, `Complex.one_im`).
* `ci_sigMean_self`: `sigMean θ₀ A θ₀ = (Rcov (gam (θ₀ - θ₀))).mulVec A`; `sub_self`, `ci_gam_zero`, `ci_Rcov_one`,
  `Matrix.one_mulVec`.
* `ci_gam_continuous`: `Continuous.mul continuous_const` and
  `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'` applied to
  `f Δ t = Complex.exp (Complex.I * (phase Δ t : ℂ))`; joint continuity of `Function.uncurry f`: `phase` is a
  polynomial in `(Δ 0, Δ 1, Δ 2, t)` (`continuity`/`fun_prop` after `unfold phase`; coordinate maps
  `continuous_apply`), then `Complex.continuous_ofReal`, `Complex.continuous_exp`.
* `ci_sigMean_continuous`: `sigMean θ₀ A θ = Σ_j Rcov (gam (θ₀ - θ)) i j * A j` (`Matrix.mulVec`, `dotProduct`);
  `continuous_pi` then `continuous_finset_sum`; each entry of `Rcov g` is `±g.re`, `±g.im` or `0`
  (`fin_cases`, `simp [Rcov]`), continuous in `g` (`Complex.continuous_re`, `Complex.continuous_im`), composed with
  `ci_gam_continuous` and `continuous_const.sub continuous_id`.
* `ci_sigMean_continuous_joint`: same entrywise argument; the entry `(i, j)` is
  `(±re/±im/0)(gam (p.1 - θ)) * p.2 j`, continuous by `ci_gam_continuous.comp (continuous_fst.sub continuous_const)`
  and `(continuous_apply j).comp continuous_snd`.

-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem ci_Tspan_pos : 0 < Tspan := by
  unfold Tspan
  norm_num

theorem ci_gam_zero : gam 0 = 1 := by
  have hT : (Tspan : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ci_Tspan_pos.ne'
  have h0 : ∀ t : ℝ, Complex.exp (Complex.I * (phase 0 t : ℂ)) = 1 := by
    intro t
    simp [phase]
  unfold gam
  simp only [h0]
  rw [intervalIntegral.integral_const]
  have h2 : Tspan / 2 - -(Tspan / 2) = Tspan := by ring
  rw [h2, Complex.real_smul, mul_one, inv_mul_cancel₀ hT]

theorem ci_Rcov_one : Rcov 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rcov]

theorem ci_sigMean_self (θ₀ : Θ) (A : V4) : sigMean θ₀ A θ₀ = A := by
  unfold sigMean
  rw [sub_self, ci_gam_zero, ci_Rcov_one, Matrix.one_mulVec]

theorem ci_gam_continuous : Continuous gam := by
  have hphase : Continuous (fun p : Θ × ℝ => phase p.1 p.2) := by
    unfold phase
    fun_prop
  have hf : Continuous (Function.uncurry fun (Δ : Θ) (t : ℝ) =>
      Complex.exp (Complex.I * (phase Δ t : ℂ))) := by
    show Continuous (fun p : Θ × ℝ => Complex.exp (Complex.I * (phase p.1 p.2 : ℂ)))
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hphase))
  unfold gam
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _)

theorem ci_Rcov_continuous : Continuous Rcov := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Rcov] <;> fun_prop

theorem ci_sigMean_continuous (θ₀ : Θ) (A : V4) : Continuous (sigMean θ₀ A) := by
  have hM : Continuous (fun θ : Θ => Rcov (gam (θ₀ - θ))) :=
    ci_Rcov_continuous.comp (ci_gam_continuous.comp (continuous_const.sub continuous_id))
  show Continuous (fun θ : Θ => (Rcov (gam (θ₀ - θ))).mulVec A)
  exact hM.matrix_mulVec continuous_const

theorem ci_sigMean_continuous_joint (θ : Θ) : Continuous (fun p : Θ × V4 => sigMean p.1 p.2 θ) := by
  have hM : Continuous (fun p : Θ × V4 => Rcov (gam (p.1 - θ))) :=
    ci_Rcov_continuous.comp (ci_gam_continuous.comp (continuous_fst.sub continuous_const))
  show Continuous (fun p : Θ × V4 => (Rcov (gam (p.1 - θ))).mulVec p.2)
  exact hM.matrix_mulVec continuous_snd

end GwPaper.Cr
