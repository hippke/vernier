-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TshDefs

/-!
# Quadratic-form frame bound: shared definitions (package `QfDefs`, no sorry)

Source: `CROSSCORR.md`, proof of Thm CC (ii), step "the frame estimate (F) with
`c = A^{⊗4}` has norm `‖A‖_F⁸` whatever the rank", and sect. 7 item 3 (`tensor_pow_norm`).
For an ARBITRARY real matrix `A` on the letters (no symmetry, no rank, no projection hypothesis):
`⟨A^{⊗4}, y^{⊗8}⟩ = (yᵀ A y)⁴` and `‖A^{⊗4}‖² = (‖A‖_F²)⁴`, with the same pair layout as `tshCoef`.

* `qfForm A y = ∑_{(i,j)} A i j (y i y j)` = `yᵀ A y`.
* `qfFrob A = ∑_{(i,j)} (A i j)²` = `‖A‖_F²` (NOT its square root).
* `qfCoef A w = ∏ₖ A (w(2k)) (w(2k+1))`: the coefficient tensor `A^{⊗4}` on words of length 8 (via `tshPairEquiv`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

/-- The quadratic form `yᵀ A y`, summed over ordered pairs. -/
def qfForm (A : ι → ι → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ p : ι × ι, A p.1 p.2 * (y p.1 * y p.2)

/-- Squared Frobenius norm `‖A‖_F² = ∑ (A i j)²`. -/
def qfFrob (A : ι → ι → ℝ) : ℝ :=
  ∑ p : ι × ι, A p.1 p.2 ^ 2

/-- The coefficient tensor `A^{⊗4}` on words of length 8 (pairs `(w 0, w 1), …, (w 6, w 7)`). -/
def qfCoef (A : ι → ι → ℝ) (w : Fin 8 → ι) : ℝ :=
  ∏ k : Fin 4, A (tshPairEquiv ι w k).1 (tshPairEquiv ι w k).2

end GwExponent.Algebra
