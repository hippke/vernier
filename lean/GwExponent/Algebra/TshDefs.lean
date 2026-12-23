-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RspDefs

/-!
# Lemma P4 (projection frame bound, R⁴ in place of R⁸): shared definitions (package `TshDefs`)

Source: `TREESHARED.md` sect. 2, Lemma P4: for the orthogonal projection `P` onto
`V = span(e₁..e_r)` (orthonormal), the 8-tensor `c = P ⊗ P ⊗ P ⊗ P` satisfies `⟨c, y^{⊗8}⟩ = ⟨y, P y⟩⁴` and
`‖c‖² = ‖P‖_F⁸ = r⁴`; one application of `FrameBound μ 8 K8` gives `E_θ ⟨μ_θ, P μ_θ⟩⁸ ≤ r⁴ K8`.
All definitions are complete (no sorry).

* `tshP e i j = ∑ₐ eₐ(i) eₐ(j)`: the matrix of the projection `P_V`.
* `tshPairEquiv : (Fin 8 → ι) ≃ (Fin 4 → ι × ι)`: groups a length-8 word into the 4 consecutive pairs
  `(w 0, w 1), (w 2, w 3), (w 4, w 5), (w 6, w 7)` (via `finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8`, `(k, b) ↦ b + 2k`).
* `tshCoef e w = ∏ₖ P(w(2k), w(2k+1))`: the coefficient tensor `P^{⊗4}` on words of length 8.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix of the projection onto `span(e)`: `P i j = ∑ₐ eₐ(i) eₐ(j)`. -/
def tshP {r : ℕ} (e : Fin r → ι → ℝ) (i j : ι) : ℝ :=
  ∑ a, e a i * e a j

/-- Grouping a length-8 word into 4 consecutive pairs. -/
def tshPairEquiv (ι : Type*) : (Fin 8 → ι) ≃ (Fin 4 → ι × ι) :=
  ((Equiv.arrowCongr (finProdFinEquiv (m := 4) (n := 2)).symm (Equiv.refl ι)).trans
    (Equiv.curry (Fin 4) (Fin 2) ι)).trans
    (Equiv.arrowCongr (Equiv.refl (Fin 4)) (finTwoArrowEquiv ι))

/-- The coefficient tensor `P^{⊗4}` on words of length 8. -/
def tshCoef {r : ℕ} (e : Fin r → ι → ℝ) (w : Fin 8 → ι) : ℝ :=
  ∏ k : Fin 4, tshP e (tshPairEquiv ι w k).1 (tshPairEquiv ι w k).2

end GwExponent.Algebra
