-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusGradeP
import GwExponent.Algebra.SpinePolML
import GwExponent.Algebra.SpinePolHom

/-!
# The graded circuit's degree-`j` tensors are the weight components of `P_j(C1)` (package `TorusGradeT`)

Source: DEBORDER.md Thm 2 (b): "`P^{(q)} := P_j(C1)^{(q)} = P_j(out^{(q)})`".

Statements.
* `torus_weight_sqMono`: `weight ω (sqMono (univ.image w)) = wt ω univ w` for injective `w : Fin j → ι`.
* `torus_polTensor_grCirc`: for multilinear `C1` and `q ≤ Q`: `polTensor (grCirc C1 ω Q q) j = wtComp ω q (polTensor C1 j)`.

Proof plan.
* `weight_sqMono`: `sqMono = ∑_{i ∈ S} single i 1`, `map_sum` (`Finsupp.weight` is an `AddMonoidHom`),
  `Finsupp.weight_single` (`= 1 • ω i`), `one_smul`; `Finset.sum_image` (injectivity of `w`) gives `∑_k ω (w k)`.
* `polTensor_grCirc`: `funext w`; `polTensor`, `polI_run_eq` (both circuits), `polMap_univ_of_ML` with
  `torus_isML_grCirc` resp. `hC1`; `torus_toPoly_grCirc`; `MvPolynomial.coeff_weightedHomogeneousComponent`;
  `wtComp`; `by_cases` injectivity, then `torus_weight_sqMono`; `split_ifs`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of the squarefree monomial on the image of an injective word is the word's weight. -/
theorem torus_weight_sqMono {j : ℕ} (ω : ι → ℕ) {w : Fin j → ι} (hw : Function.Injective w) :
    Finsupp.weight ω (sqMono (univ.image w)) = wt ω univ w := by
  unfold sqMono wt
  rw [map_sum, Finset.sum_image (fun a _ b _ h => hw h)]
  simp only [Finsupp.weight_single, one_smul]

theorem torus_polTensor_grCirc (C1 : Circuit ι) (hC1 : IsML (toPoly C1)) (ω : ι → ℕ) {Q q : ℕ}
    (hq : q ≤ Q) (j : ℕ) : polTensor (grCirc C1 ω Q q) j = wtComp ω q (polTensor C1 j) := by
  funext w
  simp only [polTensor, polI_run_eq]
  rw [polMap_univ_of_ML (torus_isML_grCirc C1 hC1 ω hq), torus_toPoly_grCirc C1 ω hq]
  unfold wtComp
  rw [polMap_univ_of_ML hC1]
  by_cases hw : Function.Injective w
  · simp only [hw, ite_true,MvPolynomial.coeff_weightedHomogeneousComponent,
      torus_weight_sqMono ω hw]
  · simp [hw]

end GwExponent.Algebra
