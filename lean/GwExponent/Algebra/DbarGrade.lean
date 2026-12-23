-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarDefs

/-!
# Dbar: gradings pass to dimensions (MSR Lemma 3.1 (a))

Statement (`dbar_grade_card_le`): if a subspace `U` of coefficient vectors is closed under weight parts and
every weight `β ∈ B` is reached (some `g ∈ U` is nonzero at some `τ` of weight `β`), then `|B| ≤ dim U`.

Proof plan (about 80 lines).
* `choose` `g β ∈ U`, `τ β` with `dbarBlock (τ β) = β`, `g β (τ β) ≠ 0`; `v β = dbarHomPart (g β) β ∈ U`
  (hypothesis), `v β (τ β) = g β (τ β) ≠ 0`, and `v β' (τ β) = 0` for `β' ≠ β` (`dbarHomPart`, `if_neg`).
* Family `fun β : B => (⟨v β, _⟩ : U)` is linearly independent: `linearIndependent_iff'`, apply the relation
  (coerced to functions, `Submodule.coe_sum`, `Submodule.coe_smul`) at `τ β`; `Finset.sum_eq_single`.
* `LinearIndependent.fintype_card_le_finrank` (finite-dimensional: `Module.Finite` of a subspace of
  `Finset (DLet j) → ℚ`, by `inferInstance`), `Fintype.card_coe`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- For a weight `β`, a vector of `U` whose weight-`β` part is the only thing it sees: if `β ∈ B`, it is
nonzero at a witness `τ` of weight `β` and vanishes on every letter set of another weight. -/
private lemma dbar_grade_vec (U : Submodule ℚ (Finset (DLet j) → ℚ))
    (hgr : ∀ g ∈ U, ∀ β, dbarHomPart g β ∈ U)
    (B : Finset (Finset (Fin j) × Finset (Fin j)))
    (hB : ∀ β ∈ B, ∃ g ∈ U, ∃ τ : Finset (DLet j), dbarBlock τ = β ∧ g τ ≠ 0)
    (β : Finset (Fin j) × Finset (Fin j)) :
    ∃ v ∈ U, ∃ τ : Finset (DLet j), β ∈ B → (dbarBlock τ = β ∧ v τ ≠ 0 ∧
      ∀ τ' : Finset (DLet j), dbarBlock τ' ≠ β → v τ' = 0) := by
  by_cases hβ : β ∈ B
  · obtain ⟨g, hgU, τ, hτ, hgτ⟩ := hB β hβ
    refine ⟨dbarHomPart g β, hgr g hgU β, τ, fun _ => ⟨hτ, ?_, ?_⟩⟩
    · simp [dbarHomPart, hτ, hgτ]
    · intro τ' hne
      simp [dbarHomPart, hne]
  · exact ⟨0, U.zero_mem, ∅, fun h => absurd h hβ⟩

theorem dbar_grade_card_le (U : Submodule ℚ (Finset (DLet j) → ℚ))
    (hgr : ∀ g ∈ U, ∀ β, dbarHomPart g β ∈ U)
    (B : Finset (Finset (Fin j) × Finset (Fin j)))
    (hB : ∀ β ∈ B, ∃ g ∈ U, ∃ τ : Finset (DLet j), dbarBlock τ = β ∧ g τ ≠ 0) :
    B.card ≤ Module.finrank ℚ U := by
  choose v hvU τ hspec using dbar_grade_vec U hgr B hB
  -- the vectors `v β`, `β ∈ B`, are linearly independent: evaluate a relation at `τ i`
  have hli : LinearIndependent ℚ (fun β : B => v β.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := hspec i.1 i.2
    have hsum := congrFun hc (τ i.1)
    rw [Finset.sum_apply] at hsum
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
    rw [Finset.sum_eq_single i] at hsum
    · exact (mul_eq_zero.mp hsum).resolve_right hi.2.1
    · intro c' _ hc'
      have hne : c'.1 ≠ i.1 := fun h => hc' (Subtype.ext h)
      have hz := (hspec c'.1 c'.2).2.2 (τ i.1) (by rw [hi.1]; exact fun h => hne h.symm)
      simp [hz]
    · intro h
      exact absurd (Finset.mem_univ i) h
  -- the same family inside `U`
  have hU : LinearIndependent ℚ (fun β : B => (⟨v β.1, hvU β.1⟩ : U)) :=
    LinearIndependent.of_comp U.subtype hli
  have hcard := hU.fintype_card_le_finrank
  rw [Fintype.card_coe] at hcard
  exact hcard

end GwExponent.Algebra
