-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSDefs

/-!
# Union bound by counting (package `CCSUnion`)

If finitely many bad events `P k` on colourings `Fin n → Fin D` have total count `< D^n`, some colouring avoids all.

Proof plan. By contradiction (`by_contra`, `push_neg`): every `col` lies in some bad set, so
`univ ⊆ (univ : Finset κ).biUnion (fun k => univ.filter (P k))`; `Finset.card_le_card`, `Finset.card_biUnion_le`,
`Finset.card_univ`, `Fintype.card_fun`, `Fintype.card_fin`; cast to `ℝ` (`Nat.cast_le`, `Nat.cast_sum`,
`Nat.cast_pow`) and contradict the hypothesis (`not_lt`).
-/

open Finset

namespace GwExponent.Algebra

theorem exists_good_col {n D : ℕ} {κ : Type*} [Fintype κ] (P : κ → (Fin n → Fin D) → Prop)
    [∀ k, DecidablePred (P k)]
    (hsum : ∑ k, ((Finset.univ.filter (P k)).card : ℝ) < (D : ℝ) ^ n) :
    ∃ col : Fin n → Fin D, ∀ k, ¬ P k col := by
  by_contra h
  push Not at h
  -- every colouring lies in some bad set
  have hcov : (univ : Finset (Fin n → Fin D)) ⊆
      (univ : Finset κ).biUnion (fun k => univ.filter (P k)) := by
    intro col _
    obtain ⟨k, hk⟩ := h col
    exact mem_biUnion.2 ⟨k, mem_univ _, mem_filter.2 ⟨mem_univ _, hk⟩⟩
  have hcard : (univ : Finset (Fin n → Fin D)).card ≤ ∑ k, (univ.filter (P k)).card :=
    (card_le_card hcov).trans card_biUnion_le
  have hN : D ^ n ≤ ∑ k, (univ.filter (P k)).card := by
    simpa [card_univ, Fintype.card_fun, Fintype.card_fin] using hcard
  have hR : (D : ℝ) ^ n ≤ ∑ k, ((univ.filter (P k)).card : ℝ) := by
    exact_mod_cast hN
  exact absurd hR (not_le.mpr hsum)

end GwExponent.Algebra
