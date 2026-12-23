-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DsumWindow
import GwExponent.Algebra.RspThmE

/-!
# Stacking form pieces: Thm E per segment (package `DsumThmE`)

Source: `ATTACK4.md` sect. 3.1 (Prop SC) with RESPFORM Thm E (`rsp_thmE_sq`, `rsp_thmE_prod`).

Statements (pairwise disjoint `A q`, `f q` depending only on `A q` and a form piece in the orthonormal forms `e q`
(`r q` of them), every label `θ`):
* `dsum_thmE`: `shift(∑ f_q)² ≤ (∑_q (exp(E_q) - 1)) Var₀(∑ f_q)`, `E_q = rspFormSq (e q) (μ θ) = ∑_a ⟨e_{q,a}, μ_θ⟩²`.
* `dsum_thmE_prod`: sharper product form `shift(∑ f_q)² ≤ (∑_q (∏_i (1 + (P_{V_q} μ_θ)_i²) - 1)) Var₀(∑ f_q)`
  (no orthonormality needed).
The forms `e q` need not be supported in `A q`; `DepOn (A q) (f q)` is used only for the variance additivity.

Proof plan.
1. `dsum_thmE`: `rw [dsum_shift, dsum_nullVar hA hf]`; `dsum_cs_weights` with `w q = exp(E_q) - 1`,
   nonnegativity from `Real.add_one_le_exp (rspFormSq (e q) (μ θ))` and `rsp_formSq_nonneg (e q) (μ θ)` (`linarith`),
   `v q = nullVar (f q)` (`nullVar_nonneg`), bound `rsp_thmE_sq μ (he q) (hfe q) θ`.
2. `dsum_thmE_prod`: the same with `rsp_thmE_prod μ (hfe q) θ`, weights nonneg by `sub_nonneg.mpr (dsum_one_le_prod _ univ)`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*} [Fintype Θ]

/-- Stacked form pieces: `shift² ≤ (∑_q (exp E_q - 1)) Var₀`. -/
theorem dsum_thmE (μ : Θ → ι → ℝ) {A : κ → Finset ι} (hA : DsumDisj A) {f : κ → (ι → Bool) → ℝ}
    (hf : ∀ q, DepOn (A q) (f q)) {r : κ → ℕ} {e : ∀ q, Fin (r q) → ι → ℝ} (he : ∀ q, RspOrtho (e q))
    (hfe : ∀ q, RspFormPiece (e q) (f q)) (θ : Θ) :
    shift μ (dsumF f) θ ^ 2 ≤ (∑ q, (Real.exp (rspFormSq (e q) (μ θ)) - 1)) * nullVar (dsumF f) := by
  rw [dsum_shift, dsum_nullVar hA hf]
  refine dsum_cs_weights (fun q => ?_) (fun q => nullVar_nonneg _) (fun q => ?_)
  · have h1 := Real.add_one_le_exp (rspFormSq (e q) (μ θ))
    have h2 := rsp_formSq_nonneg (e q) (μ θ)
    linarith
  · exact rsp_thmE_sq μ (he q) (hfe q) θ

/-- Stacked form pieces, product form. -/
theorem dsum_thmE_prod (μ : Θ → ι → ℝ) {A : κ → Finset ι} (hA : DsumDisj A) {f : κ → (ι → Bool) → ℝ}
    (hf : ∀ q, DepOn (A q) (f q)) {r : κ → ℕ} {e : ∀ q, Fin (r q) → ι → ℝ}
    (hfe : ∀ q, RspFormPiece (e q) (f q)) (θ : Θ) :
    shift μ (dsumF f) θ ^ 2 ≤ (∑ q, (∏ i, (1 + rspProj (e q) (μ θ) i ^ 2) - 1)) * nullVar (dsumF f) := by
  rw [dsum_shift, dsum_nullVar hA hf]
  refine dsum_cs_weights (fun q => sub_nonneg.mpr (dsum_one_le_prod _ univ)) (fun q => nullVar_nonneg _)
    (fun q => ?_)
  exact rsp_thmE_prod μ (hfe q) θ

end GwExponent.Algebra
