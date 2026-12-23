-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RspShiftBound
import GwExponent.Algebra.RspProjNorm

/-!
# Thm E (a): a multilinear polynomial in r linear forms responds like its projected mean (package `RspThmE`)

Source: `RESPFORM.md` sect. 2.3, Thm E (a).
If `mlExt f y = mlExt f (P_V y)` for all real `y` (`RspFormPiece e f`, `e` orthonormal, `V = span e`), then for every label
  `shift² ≤ (∏ᵢ (1 + (P_V μ_θ)ᵢ²) - 1) Var₀ f ≤ (exp ‖P_V μ_θ‖² - 1) Var₀ f`,
whatever the internal cancellation of `f`. Deviation from the notes: proved on the cube (no Gaussian model, no Lemma M):
`F(μ) = F(P_V μ)` and the multilinear chi-square bound holds at every real point; the product form is sharper.

Proof plan.
* `rsp_thmE_prod`: `shift μ f θ = mlExt f (μ θ) - mlExt f 0 = mlExt f (rspProj e (μ θ)) - mlExt f 0` (`hf (μ θ)`);
  `rsp_chi2_point f (rspProj e (μ θ))`. (Needs no orthonormality.)
* `rsp_thmE_sq`: same rewrite, `rsp_chi2_exp`, then `rsp_projNorm he` to turn `∑ i, (P μ)ᵢ²` into `rspFormSq`.
* `rsp_thmE`: from `rsp_thmE_sq`: `Real.sqrt_le_sqrt`, `Real.sqrt_sq_eq_abs`, `Real.sqrt_mul'`/`Real.sqrt_mul`
  (`exp s - 1 ≥ 0` from `Real.add_one_le_exp` and `rsp_formSq_nonneg`; `nullVar_nonneg`).
* `rsp_thmE_level`: if `nullVar f = 0` then `shift = 0` (`rsp_shift_zero_of_nullVar`) contradicts `hτ'`
  (`τ² · 0 < 0`). Else `v > 0`, `τ² v < shift² ≤ (exp s - 1) v`, so `1 + τ² < exp s` (`lt_of_mul_lt_mul_right`),
  hence `log (1 + τ²) < s` (`Real.log_lt_iff_lt_exp`, `1 + τ² > 0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem rsp_thmE_prod (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} {f : (ι → Bool) → ℝ}
    (hf : RspFormPiece e f) (θ : Θ) :
    shift μ f θ ^ 2 ≤ (∏ i, (1 + rspProj e (μ θ) i ^ 2) - 1) * nullVar f := by
  have hs : shift μ f θ = mlExt f (rspProj e (μ θ)) - mlExt f 0 := by
    unfold shift
    rw [hf (μ θ)]
  rw [hs]
  exact rsp_chi2_point f (rspProj e (μ θ))

theorem rsp_thmE_sq (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) {f : (ι → Bool) → ℝ}
    (hf : RspFormPiece e f) (θ : Θ) :
    shift μ f θ ^ 2 ≤ (Real.exp (rspFormSq e (μ θ)) - 1) * nullVar f := by
  have hs : shift μ f θ = mlExt f (rspProj e (μ θ)) - mlExt f 0 := by
    unfold shift
    rw [hf (μ θ)]
  have h := rsp_chi2_exp f (rspProj e (μ θ))
  rw [rsp_projNorm he (μ θ)] at h
  rw [hs]
  exact h

theorem rsp_thmE (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) {f : (ι → Bool) → ℝ}
    (hf : RspFormPiece e f) (θ : Θ) :
    |shift μ f θ| ≤ Real.sqrt (nullVar f) * Real.sqrt (Real.exp (rspFormSq e (μ θ)) - 1) := by
  have h := rsp_thmE_sq μ he hf θ
  have hexp : 0 ≤ Real.exp (rspFormSq e (μ θ)) - 1 := by
    have h1 := Real.add_one_le_exp (rspFormSq e (μ θ))
    have h2 := rsp_formSq_nonneg e (μ θ)
    linarith
  calc |shift μ f θ| = Real.sqrt (shift μ f θ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((Real.exp (rspFormSq e (μ θ)) - 1) * nullVar f) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (nullVar f) * Real.sqrt (Real.exp (rspFormSq e (μ θ)) - 1) := by
      rw [Real.sqrt_mul hexp, mul_comm]

theorem rsp_thmE_level (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) {f : (ι → Bool) → ℝ}
    (hf : RspFormPiece e f) (θ : Θ) {τ : ℝ} (hτ' : τ ^ 2 * nullVar f < shift μ f θ ^ 2) :
    Real.log (1 + τ ^ 2) < rspFormSq e (μ θ) := by
  have h := rsp_thmE_sq μ he hf θ
  rcases (nullVar_nonneg f).eq_or_lt with hv | hv
  · -- `nullVar f = 0` forces `shift = 0`, contradicting `τ² · 0 < shift²`
    have h0 := rsp_shift_zero_of_nullVar μ hv.symm θ
    rw [← hv, h0] at hτ'
    norm_num at hτ'
  · -- `τ² v < shift² ≤ (exp s - 1) v` with `v > 0` gives `τ² < exp s - 1`
    have hlt : τ ^ 2 * nullVar f < (Real.exp (rspFormSq e (μ θ)) - 1) * nullVar f :=
      lt_of_lt_of_le hτ' h
    have hτe : τ ^ 2 < Real.exp (rspFormSq e (μ θ)) - 1 :=
      lt_of_mul_lt_mul_right hlt hv.le
    have hpos : 0 < 1 + τ ^ 2 := by positivity
    rw [Real.log_lt_iff_lt_exp hpos]
    linarith

end GwExponent.Algebra
