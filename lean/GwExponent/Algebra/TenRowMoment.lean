-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenScalar
import GwExponent.Algebra.Walsh

/-!
# Row bound in second-moment form (package `TenRowMoment`)

If `RowBound W y e` (every `φ ∈ W` has `(E_y φ - E₀ φ)² ≤ e Var₀ φ`) and `e ≥ 0`, then for every `φ ∈ W`
  `(E_y φ)² ≤ (1 + e) E₀ φ²`.
In the notes this is `‖Π_W L‖² = 1 + e` (operator norm of `φ ↦ E_y φ` on `W` in `L²(null)`), written without the
projection. Any real `y`. Source: DETQ.md sect. 1, Thm T (a) and proof of (b).

Proof plan. Put `a = mlExt φ 0`, `u = mlExt φ y - a`, `v = nullVar φ` (`nullVar_nonneg`, Walsh). Then
`mlExt φ y = a + u` (`ring`) and `mlExt (φ²) 0 = a² + v` (`nullVar` unfolds to `expect nullLaw (φ²) - (expect nullLaw φ)²`,
and `mlExt f 0 = expect nullLaw f` is `rfl`, as used in `ProdBlock`). Apply `ten_row_sq` with `hrow φ hφ`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ten_row_moment {W : Submodule ℝ ((ι → Bool) → ℝ)} {y : ι → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hrow : RowBound W y e) {φ : (ι → Bool) → ℝ} (hφ : φ ∈ W) :
    mlExt φ y ^ 2 ≤ (1 + e) * mlExt (fun x => φ x ^ 2) 0 := by
  -- `mlExt f 0` is the expectation of `f` under `nullLaw` (definitional, as in `ProdLR`).
  have h0 : ∀ f : (ι → Bool) → ℝ, mlExt f 0 = GwExponent.Streaming.expect nullLaw f := fun f => rfl
  -- Second moment under the fair law: `E₀ φ² = (E₀ φ)² + Var₀ φ`.
  have hmom : mlExt (fun x => φ x ^ 2) 0 = mlExt φ 0 ^ 2 + nullVar φ := by
    unfold nullVar
    rw [h0 (fun x => φ x ^ 2), h0 φ]
    ring
  have hv : 0 ≤ nullVar φ := nullVar_nonneg φ
  have hu : (mlExt φ y - mlExt φ 0) ^ 2 ≤ e * nullVar φ := hrow φ hφ
  have key := ten_row_sq (a := mlExt φ 0) he hv hu
  have hsplit : mlExt φ y = mlExt φ 0 + (mlExt φ y - mlExt φ 0) := by ring
  rw [hmom]
  calc mlExt φ y ^ 2 = (mlExt φ 0 + (mlExt φ y - mlExt φ 0)) ^ 2 := by rw [← hsplit]
    _ ≤ (1 + e) * (mlExt φ 0 ^ 2 + nullVar φ) := key

end GwExponent.Algebra
