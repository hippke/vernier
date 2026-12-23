-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevDefs
import GwExponent.Algebra.ProdLR

/-!
# Projection form of the multi-output response

Source: LEVELSET.md Def 1.1: `u_v(θ) = E₀[v (L_θ - 1)]`, so `‖α_V(θ)‖ = ‖P_V (L_θ - 1)‖`.

Statements:
* `lev_shift_eq_nullIp`: for every cube function `f`, `u_f(θ) = E₀[f (L_θ - 1)]` with `L_θ = lrFun (μ θ)`.
* `lev_alphaSq_eq_proj`: `alphaSq μ v θ = ∑_r E₀[v_r (L_θ - 1)]²` (for an orthonormal `v` this is the squared
  norm of the orthogonal projection of `L_θ - 1` onto `span v`).

Plan. `mlExt_eq_null_lr` (ProdLR): `mlExt f y = mlExt (f · lrFun y) 0`; `shift = mlExt f (μ θ) - mlExt f 0`,
and `mlExt (f (L - 1)) 0 = mlExt (f L) 0 - mlExt f 0` (linearity of `mlExt` in the function: unfold
`mlExt`, `expect`, `Finset.sum_sub_distrib`, `mul_sub`). The second statement is `Finset.sum_congr`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- `mlExt` is linear in the integrand: `E₀[g - h] = E₀[g] - E₀[h]`. -/
private lemma mlExt_null_sub (g h : (ι → Bool) → ℝ) :
    mlExt (fun x => g x - h x) 0 = mlExt g 0 - mlExt h 0 := by
  unfold mlExt GwExponent.Streaming.expect
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Response as a null inner product with the centred likelihood ratio: `u_f(θ) = E₀[f (L_θ - 1)]`,
`L_θ = lrFun (μ θ)` (LEVELSET Def 1.1, via `mlExt_eq_null_lr`). -/
theorem lev_shift_eq_nullIp (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (θ : Θ) :
    shift μ f θ = nullIp f (fun x => lrFun (μ θ) x - 1) := by
  unfold shift nullIp
  rw [mlExt_eq_null_lr f (μ θ)]
  have h1 : (fun x => f x * (lrFun (μ θ) x - 1)) = fun x => f x * lrFun (μ θ) x - f x := by
    funext x
    ring
  show mlExt (fun x => f x * lrFun (μ θ) x) 0 - mlExt f 0 =
    mlExt (fun x => f x * (lrFun (μ θ) x - 1)) 0
  rw [h1, mlExt_null_sub]

/-- Projection form of the squared response: `‖α_V(θ)‖² = ∑_r E₀[v_r (L_θ - 1)]²`. -/
theorem lev_alphaSq_eq_proj (μ : Θ → ι → ℝ) {R : ℕ} (v : Fin R → (ι → Bool) → ℝ) (θ : Θ) :
    alphaSq μ v θ = ∑ r, nullIp (v r) (fun x => lrFun (μ θ) x - 1) ^ 2 := by
  unfold alphaSq
  exact Finset.sum_congr rfl fun r _ => by rw [lev_shift_eq_nullIp μ (v r) θ]

end GwExponent.Algebra
