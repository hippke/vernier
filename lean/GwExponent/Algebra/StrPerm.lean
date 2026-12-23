-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrDefs

/-!
# Moving one row set onto another inside a fixed row set (package `StrPerm`)

For `R1, R ⊆ R0 ⊆ Fin k` with `|R1| = |R|` there is a permutation of `Fin k` that fixes every row outside `R0` and
maps `R1` onto `R`. Used by the placement count (`StrCount`).

Proof plan. Work in the subtype `R0` (`{r // r ∈ R0}`): `e : {x : R0 // x.1 ∈ R1} ≃ {x : R0 // x.1 ∈ R}` from
`Fintype.equivOfCardEq` (cards: `Fintype.card_subtype`, `Finset.filter` over `R0.attach`, equal to `|R1|`, `|R|`);
`τ := Equiv.extendSubtype e : Equiv.Perm R0` (`Equiv.extendSubtype_mem`); `σ := Equiv.Perm.ofSubtype τ`
(`Equiv.Perm.ofSubtype_apply_of_not_mem` for rows outside `R0`, `Equiv.Perm.ofSubtype_apply_coe` inside).
`R1.map σ = R`: `Finset.eq_of_subset_of_card_le` (image ⊆ `R` by `extendSubtype_mem`; cards by `Finset.card_map`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row set `R1 ⊆ R0`, viewed as a subtype of `R0`, has cardinality `|R1|`. -/
private lemma card_subtype_sub {k : ℕ} {R0 R1 : Finset (Fin k)} (h1 : R1 ⊆ R0) :
    Fintype.card {x : R0 // x.1 ∈ R1} = R1.card := by
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro b hb
    exact ⟨⟨b, h1 hb⟩, by simpa using hb, rfl⟩

/-- Moving `R1` onto `R` inside `R0`: a permutation of `Fin k` fixing all rows outside `R0`
and mapping `R1` onto `R` (proof plan in the file header). -/
theorem exists_perm_map {k : ℕ} {R0 R1 R : Finset (Fin k)} (h1 : R1 ⊆ R0) (h2 : R ⊆ R0)
    (hc : R1.card = R.card) :
    ∃ σ : Equiv.Perm (Fin k), (∀ r, r ∉ R0 → σ r = r) ∧ R1.map σ.toEmbedding = R := by
  classical
  have hcard : Fintype.card {x : R0 // x.1 ∈ R1} = Fintype.card {x : R0 // x.1 ∈ R} := by
    rw [card_subtype_sub h1, card_subtype_sub h2, hc]
  let e : {x : R0 // x.1 ∈ R1} ≃ {x : R0 // x.1 ∈ R} := Fintype.equivOfCardEq hcard
  let τ : Equiv.Perm R0 := e.extendSubtype
  refine ⟨Equiv.Perm.ofSubtype τ, ?_, ?_⟩
  · intro r hr
    exact Equiv.Perm.ofSubtype_apply_of_not_mem τ hr
  · apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hy
      have hr0 : r ∈ R0 := h1 hr
      have := e.extendSubtype_mem (⟨r, hr0⟩ : R0) (by simpa using hr)
      rw [Equiv.coe_toEmbedding, Equiv.Perm.ofSubtype_apply_of_mem τ hr0]
      exact this
    · rw [Finset.card_map, hc]

end GwExponent.Algebra
