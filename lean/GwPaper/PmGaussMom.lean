-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# PmGaussMom: moments of the standard Gaussian up to order 4

`E x = 0`, `E x² = 1`, `E x³ = 0`, `E x⁴ = 3` under `gaussianReal 0 1`; all powers integrable.

Proof plan:
* integrability: `memLp_id_gaussianReal (n : ℝ≥0)` gives `MemLp id n`; `MemLp.integrable_norm_pow`/`MemLp.integrable_pow`-style
  lemmas, or `(memLp_id_gaussianReal n).integrable_norm_pow'`; for `n = 0`: constants.
* `E x = 0`: `integral_id_gaussianReal`. `E x² = 1`: `variance_id_gaussianReal` + `variance_def'`/`variance_eq_integral`
  (mean 0).
* `E x³ = 0`: symmetry: `gaussianReal 0 1` is invariant under `x ↦ -x` (`gaussianReal_map_neg` / `gaussianReal_map_const_mul (-1)`:
  `(gaussianReal μ v).map (c * ·) = gaussianReal (c μ) (c² v)`), so `∫ x³ = ∫ (-x)³ = -∫ x³` (`integral_map`).
* `E x⁴ = 3`: either via the mgf (`mgf_fun_id_gaussianReal : mgf (fun x => x) (gaussianReal μ v) = fun t => exp(μ t + v t²/2)` and
  `iteratedDeriv_mgf_zero` (`iteratedDeriv n (mgf X μ) 0 = μ[X^n]`, needs `0 ∈ interior (integrableExpSet X μ)`, true since
  the mgf is finite everywhere), computing `iteratedDeriv 4 (fun t => exp(t²/2)) 0 = 3` by four `deriv` steps), or via the density
  `gaussianPDFReal 0 1` and Gaussian integrals (`integral_gaussianReal_eq_integral_smul`,
  `integral_rpow_mul_exp_neg_mul_sq` / Gamma values `Γ(5/2) = 3√π/4`), or integration by parts
  (`E x⁴ = 3 E x²` from `x · φ(x)` with `φ' = -x φ`).

Helper lemmas: `private` or prefix `pmGauss_`.
-/

open Real MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace GwPaper.Pm

private lemma pmgauss_deriv_aux (P Q : ℝ → ℝ) (P' : ℝ → ℝ) (hP : ∀ t, HasDerivAt P (P' t) t)
    (hQ : ∀ t, P' t + t * P t = Q t) :
    deriv (fun t => P t * rexp (t ^ 2 / 2)) = fun t => Q t * rexp (t ^ 2 / 2) := by
  ext t
  have h1 : HasDerivAt (fun t : ℝ => rexp (t ^ 2 / 2)) (rexp (t ^ 2 / 2) * (t)) t := by
    have := ((hasDerivAt_pow 2 t).div_const 2).exp
    convert this using 1
    simp
  have : HasDerivAt (fun t => P t * rexp (t ^ 2 / 2))
      (P' t * rexp (t ^ 2 / 2) + P t * (rexp (t ^ 2 / 2) * t)) t :=
    (hP t).mul h1
  rw [this.deriv, ← hQ t]; ring

theorem gauss_integrable_pow (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) n).integrable_norm_pow'
  refine this.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_pow]

theorem gauss_moment1 : ∫ x, x ∂(gaussianReal 0 1) = 0 := by
  simpa using integral_id_gaussianReal (μ := 0) (v := 1)

theorem gauss_moment2 : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at this
  simpa using this

theorem gauss_moment3 : ∫ x, x ^ 3 ∂(gaussianReal 0 1) = 0 := by
  have hmp : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by
      have h := gaussianReal_map_neg (μ := 0) (v := 1)
      rw [neg_zero] at h
      exact h⟩
  have := hmp.integral_comp (Homeomorph.neg ℝ).measurableEmbedding (fun x : ℝ => x ^ 3)
  have e : ∀ x : ℝ, (-x) ^ 3 = -(x ^ 3) := fun x => by ring
  simp only [e, integral_neg] at this
  linarith

theorem gauss_moment4 : ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h : ∫ x, x ^ 4 ∂gaussianReal 0 1 =
      iteratedDeriv 4 (mgf (fun x ↦ x) (gaussianReal 0 1)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  rw [h, mgf_fun_id_gaussianReal]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have e0 : (fun t : ℝ => rexp (0 * t + ((1:ℝ≥0):ℝ) * t ^ 2 / 2)) =
      fun t => (fun _ => (1:ℝ)) t * rexp (t ^ 2 / 2) := by
    ext t; simp
  rw [e0, pmgauss_deriv_aux (fun _ => 1) (fun t => t) (fun _ => 0)
      (fun t => hasDerivAt_const t 1) (by intro t; simp),
    pmgauss_deriv_aux (fun t => t) (fun t => 1 + t ^ 2) (fun _ => 1)
      (fun t => hasDerivAt_id t) (by intro t; ring),
    pmgauss_deriv_aux (fun t => 1 + t ^ 2) (fun t => 3 * t + t ^ 3) (fun t => 2 * t)
      (fun t => by simpa using (hasDerivAt_pow 2 t).const_add 1) (by intro t; ring),
    pmgauss_deriv_aux (fun t => 3 * t + t ^ 3) (fun t => 3 + 6 * t ^ 2 + t ^ 4)
      (fun t => 3 + 3 * t ^ 2)
      (fun t => by
        have h := ((hasDerivAt_id t).const_mul 3).fun_add (hasDerivAt_pow 3 t)
        convert h using 1 <;> norm_num) (by intro t; ring)]
  simp

end GwPaper.Pm
