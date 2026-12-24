-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgBennett
import GwPaper.QgHadLayer
import GwPaper.QgZeroTest
import GwPaper.QgProgDefs

/-!
# Gate counts of the Grover circuits (package `QgSearchCost`)

Statements.
* `groverCircuit Cf Cz … j` has `2 + n + j (2|Cf| + 2|Cz| + 2 + 2n)` gates;
* with the zero test (`2n + 1` gates) and one classical verification by `Cf`: `trialGates n |Cf| j` gates;
* `trialGates` and `searchGates` are monotone in the predicate size and the number of iterations.

Source: design target (3); the quantum-search notes, sect. 2 ("Padding indices, diffusion and reflections cost polylogarithmic
overhead" — here exactly `6n + 4` gates per iteration besides the two oracle copies `2(2G+1)`... i.e. `iterGates`).

Proof plan.
1. `groverCircuit = prep ++ flatten (replicate j iter)`: `List.length_append`, `List.length_flatten`,
   `List.map_replicate`, `List.sum_replicate`; `prep_length`, `hadLayer_length`, `CCircuit.toQ` length
   (`List.length_map`), `bennett_length`.
2. `zeroTest_length`; `iterGates`, `trialGates`, `ring`.
3. Monotonicity: `Nat.mul_le_mul`, `Nat.add_le_add`, `Nat.sub_le_sub_right`.
-/

namespace GwPaper.Qg

variable {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

theorem groverCircuit_length (Cf Cz : CCircuit (Fin n ⊕ A)) (of oz fl : A) (j : ℕ) :
    (groverCircuit Cf Cz of oz fl j).length = 2 + n + j * (2 * Cf.length + 2 * Cz.length + 2 + 2 * n) := by
  have hiter : (groverIter Cf Cz of oz fl).length = 2 * Cf.length + 2 * Cz.length + 2 + 2 * n := by
    simp only [groverIter, List.length_append, CCircuit.toQ, List.length_map, bennett_length, hadLayer_length]
    omega
  unfold groverCircuit
  rw [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate, prep_length, hiter,
    smul_eq_mul]
  ring

theorem trial_length (Cf : CCircuit (Fin n ⊕ A)) (w : Fin (n + 1) → A) (of fl : A) (j : ℕ) :
    (groverCircuit Cf (zeroTest w) of (w (Fin.last n)) fl j).length + Cf.length = trialGates n Cf.length j := by
  rw [groverCircuit_length, zeroTest_length]
  simp only [trialGates, iterGates]
  ring

theorem trialGates_mono (n G G' j j' : ℕ) (hG : G ≤ G') (hj : j ≤ j') : trialGates n G j ≤ trialGates n G' j' := by
  have h1 := Nat.mul_le_mul hj (show iterGates n G ≤ iterGates n G' by unfold iterGates; omega)
  unfold trialGates
  omega

theorem searchGates_mono (R n G G' K : ℕ) (hG : G ≤ G') : searchGates R n G K ≤ searchGates R n G' K := by
  unfold searchGates
  exact Nat.mul_le_mul le_rfl (trialGates_mono n G G' (K - 1) (K - 1) hG le_rfl)

end GwPaper.Qg
