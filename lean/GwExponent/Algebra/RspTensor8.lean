-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RspProjNorm

/-!
# The 16th moment of the projected mean through the frame bound at length 8 (package `RspTensor8`)

Source: `RESPFORM.md` sect. 2.3, Thm E (b), proof: `‖P_V μ‖¹⁶ = ∑ over r⁸ tensors
e_I of ⟨e_I, μ^{⊗8}⟩²`, then (F) at length 8. Statement: for orthonormal `e : Fin r → ℝ^ι` and `FrameBound μ 8 K8`,
  `E_θ (∑ₐ ⟨eₐ, μ_θ⟩²)⁸ ≤ r⁸ K8`.

Proof plan.
* `rsp_formSq_pow8`: write `c_a = ∑ k, e a k * y k`. `(∑ₐ c_a²)^8 = ∏_{t : Fin 8} ∑ₐ c_a²` (`Fin.prod_const`,
  `Finset.prod_const`, `Finset.card_univ`, `Fintype.card_fin`) `= ∑_{a : Fin 8 → Fin r} ∏_t c_{a t}²` (`Finset.prod_univ_sum`).
  For fixed `a`: `∏_t c_{a t}² = (∏_t c_{a t})²` (`Finset.prod_pow`) and `∏_t ∑_k e (a t) k y k = ∑_{w : Fin 8 → ι} ∏_t (e (a t) (w t) * y (w t))`
  (`Finset.prod_univ_sum` again) `= ∑_w (∏_t e (a t) (w t)) * ∏_t y (w t)` (`Finset.prod_mul_distrib`).
* `rsp_coef_norm`: `∑_w (∏_t e (a t) (w t))² = ∑_w ∏_t (e (a t) (w t))² = ∏_t ∑_k (e (a t) k)²` (`Finset.prod_pow`,
  `Finset.prod_univ_sum` backwards) `= ∏_t 1 = 1` (`he (a t) (a t)`, `if_pos rfl`, `sq`).
* `rsp_formSq_moment8`: rewrite with `rsp_formSq_pow8` under `eθ`; `eθ` of a finite sum is the sum of `eθ`
  (unfold `eθ`; `Finset.sum_comm`, `Finset.sum_div`); each term `≤ K8 * ∑_w c_w² = K8` by `hF (fun w => ∏ t, e (a t) (w t))` and
  `rsp_coef_norm`; `Finset.sum_le_sum`, `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fun`, `Fintype.card_fin`
  (card `(Fin 8 → Fin r) = r ^ 8`), `nsmul_eq_mul`, `Nat.cast_pow`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

omit [DecidableEq ι] in
/-- Sum over words of a product is the product of sums: `∑_w ∏_t f t (w t) = ∏_t ∑_k f t k`
(`Finset.prod_univ_sum` over the full product set `Fintype.piFinset_univ`). -/
private lemma rsp_sum_pi {n : ℕ} (f : Fin n → ι → ℝ) :
    ∑ w : Fin n → ι, ∏ t, f t (w t) = ∏ t, ∑ k, f t k := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [DecidableEq ι] in
/-- Product of the coordinates: `∏_t ⟨e_{a t}, y⟩ = ∑_w (∏_t e_{a t}(w t)) (∏_t y (w t))`. -/
private lemma rsp_prod_form {r : ℕ} (e : Fin r → ι → ℝ) (y : ι → ℝ) (a : Fin 8 → Fin r) :
    ∏ t, (∑ k, e (a t) k * y k) =
      ∑ w : Fin 8 → ι, (∏ t, e (a t) (w t)) * ∏ t, y (w t) := by
  rw [← rsp_sum_pi (fun t k => e (a t) k * y k)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]

/-- Fourth-power expansion of the response form: `(∑ₐ ⟨eₐ, y⟩²)⁸` as a sum over length-8 tensor
coefficients `a : Fin 8 → Fin r` of squared tensor pairings with `y^{⊗8}`. -/
theorem rsp_formSq_pow8 {r : ℕ} (e : Fin r → ι → ℝ) (y : ι → ℝ) :
    rspFormSq e y ^ 8 =
      ∑ a : Fin 8 → Fin r, (∑ w : Fin 8 → ι, (∏ t, e (a t) (w t)) * ∏ t, y (w t)) ^ 2 := by
  have h1 : rspFormSq e y ^ 8 = ∑ a : Fin 8 → Fin r, ∏ t, (∑ k, e (a t) k * y k) ^ 2 := by
    unfold rspFormSq
    rw [show (∑ a, (∑ k, e a k * y k) ^ 2) ^ 8
        = ∏ _t : Fin 8, ∑ a, (∑ k, e a k * y k) ^ 2 by simp [Finset.prod_const]]
    rw [← rsp_sum_pi (fun _ a => (∑ k, e a k * y k) ^ 2)]
  simp only [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_pow, rsp_prod_form]

/-- Coefficient norm of a product of orthonormal coordinates: `∑_w (∏_t e_{a t}(w t))² = 1`. -/
theorem rsp_coef_norm {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) (a : Fin 8 → Fin r) :
    ∑ w : Fin 8 → ι, (∏ t, e (a t) (w t)) ^ 2 = 1 := by
  have hs : ∀ b : Fin r, ∑ k, e b k ^ 2 = 1 := by
    intro b
    have := he b b
    simpa [sq] using this
  simp only [← Finset.prod_pow]
  calc ∑ w : Fin 8 → ι, ∏ t, e (a t) (w t) ^ 2
      = ∏ t, ∑ k, e (a t) k ^ 2 := rsp_sum_pi (fun t k => e (a t) k ^ 2)
    _ = 1 := by simp only [hs, Finset.prod_const_one]

/-- The 16th moment of the projected mean through the frame bound at length 8. -/
theorem rsp_formSq_moment8 (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) {K8 : ℝ}
    (hF : FrameBound μ 8 K8) :
    eθ (fun θ => rspFormSq e (μ θ) ^ 8) ≤ (r : ℝ) ^ 8 * K8 := by
  -- each coefficient block is bounded by `K8` (frame bound at length 8 and `rsp_coef_norm`)
  have hmain : ∀ a : Fin 8 → Fin r,
      eθ (fun θ => (∑ w : Fin 8 → ι, (∏ t, e (a t) (w t)) * ∏ t, μ θ (w t)) ^ 2) ≤ K8 := by
    intro a
    have h := hF (fun w => ∏ t, e (a t) (w t))
    simp only [rsp_coef_norm he a, mul_one] at h
    exact h
  have hsplit : eθ (fun θ => rspFormSq e (μ θ) ^ 8) =
      ∑ a : Fin 8 → Fin r,
        eθ (fun θ => (∑ w : Fin 8 → ι, (∏ t, e (a t) (w t)) * ∏ t, μ θ (w t)) ^ 2) := by
    unfold eθ
    simp only [rsp_formSq_pow8]
    rw [Finset.sum_comm, Finset.sum_div]
  rw [hsplit]
  calc ∑ a : Fin 8 → Fin r,
        eθ (fun θ => (∑ w : Fin 8 → ι, (∏ t, e (a t) (w t)) * ∏ t, μ θ (w t)) ^ 2)
      ≤ ∑ _a : Fin 8 → Fin r, K8 := Finset.sum_le_sum fun a _ => hmain a
    _ = (r : ℝ) ^ 8 * K8 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

end GwExponent.Algebra
