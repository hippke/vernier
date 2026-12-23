-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircCube

/-!
# Under H1 the colourful coefficient tensor is the colour-coded output (package `CircColour`)

LOWER sect. 3.2: "If the circuit computes a multilinear polynomial, `f_j^χ` is exactly the rows = colours output
of Lemma 3.3." Formally: `colCoef C χ = colTensor (cubeFn C) χ` when `toPoly C` is multilinear.

Proof plan.
1. `secOn_univ_iff`: `SecOn χ univ w ↔ IsSection χ w` (unfold both; `Finset.mem_univ`).
2. `colCoef_eq_colTensor`: `funext w`; unfold `colCoef`, `compMap`, `colTensor`; rewrite step 1;
   in the section case `sqCoef C (univ.image w) = coeff (sqMono _) (toPoly C)` (`coeff_toPoly`, CircPolyHom)
   `= walsh (cubeFn C) _` (`walsh_cubeFn_of_ML`, CircCube).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- A section on all rows is exactly a section in the sense of `IsSection`. -/
theorem secOn_univ_iff (χ : ι → Fin j) (w : Fin j → ι) : SecOn χ univ w ↔ IsSection χ w := by
  unfold SecOn IsSection
  simp only [Finset.mem_univ, forall_true_left]

/-- Under H1 the colourful coefficient tensor of the circuit is the colour-coded output tensor of its cube
function: on sections both equal the Walsh coefficient at the image of the section, elsewhere both vanish. -/
theorem colCoef_eq_colTensor {C : Circuit ι} (hC : IsML (toPoly C)) (χ : ι → Fin j) :
    colCoef C χ = colTensor (cubeFn C) χ := by
  funext w
  unfold colCoef compMap colTensor
  split_ifs with h1 h2 h2
  · rw [← coeff_toPoly, walsh_cubeFn_of_ML hC]
  · exact absurd ((secOn_univ_iff χ w).1 h1) h2
  · exact absurd ((secOn_univ_iff χ w).2 h2) h1
  · rfl

end GwExponent.Algebra
