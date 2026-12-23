-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarGraph

/-!
# Dbar: the row-aligned split has `binom(j, |R|)` weights

Statements.
* `dbar_exists_perm_image`: for `|C| = |R|` there is a permutation with `σ '' C = R`.
* `dbarBlocks_rows_card`: `|dbarBlocks (rows R)| = binom(j, |R|)`.

Proof plan (about 100 lines).
* `dbar_exists_perm_image`: `|Cᶜ| = |Rᶜ|` (`Finset.card_compl`); equivalences `e1 : C ≃ R`, `e2 : Cᶜ ≃ Rᶜ`
  (`Finset.equivOfCardEq`, or `Fintype.equivOfCardEq` on subtypes); glue with
  `Equiv.subtypeCongr`-style construction (`Equiv.Perm.subtypeCongr` needs the same predicate; instead use
  `(Equiv.sumCompl (· ∈ C)).symm.trans ((e1.sumCongr e2).trans (Equiv.sumCompl (· ∈ R)))` after rewriting
  `Cᶜ` as `{x // x ∉ C}`). Alternatively search Mathlib for transitivity of `Equiv.Perm` on `powersetCard`.
* Weights of `graph σ ∩ rows R` are `(R, σ⁻¹ R)` (rows: every row has one letter, `mem_dbarGraph`;
  columns: `c` with `σ c ∈ R`, i.e. `R.image σ⁻¹` or `R.preimage σ`).
* So `dbarBlocks (rows R) = (powersetCard |R| univ).image (fun C => (R, C))`: `⊆` by
  `Finset.card_image_of_injective` (`|σ⁻¹ R| = |R|`) and `mem_powersetCard`; `⊇` by `dbar_exists_perm_image`
  (take `σ` with `σ '' C = R`; then `σ⁻¹ R = C`).
* `Finset.card_image_of_injective` (injective in the second coordinate), `Finset.card_powersetCard`,
  `Finset.card_univ`, `Fintype.card_fin`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- Two finsets of equal size are carried onto each other by a permutation of `Fin j`:
`Equiv.Perm.exists_extending_pair` applied to the inclusion of `C` and to the bijection `C ≃ R`. -/
theorem dbar_exists_perm_image (C R : Finset (Fin j)) (h : C.card = R.card) :
    ∃ σ : Equiv.Perm (Fin j), C.image σ = R := by
  let e : C ≃ R := Finset.equivOfCardEq (by simpa using h)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun c : C => (c : Fin j))
    (fun c : C => ((e c : R) : Fin j)) Subtype.val_injective
    (fun a b hab => e.injective (Subtype.ext hab))
  refine ⟨σ, ?_⟩
  ext r
  constructor
  · intro hr
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hr
    have h1 : σ c = ((e ⟨c, hc⟩ : R) : Fin j) := hσ ⟨c, hc⟩
    rw [h1]
    exact (e ⟨c, hc⟩).2
  · intro hr
    refine Finset.mem_image.2 ⟨((e.symm ⟨r, hr⟩ : C) : Fin j), (e.symm ⟨r, hr⟩).2, ?_⟩
    have h2 : σ ((e.symm ⟨r, hr⟩ : C) : Fin j) = ((e (e.symm ⟨r, hr⟩) : R) : Fin j) :=
      hσ (e.symm ⟨r, hr⟩)
    rw [h2]
    simp

/-- Row block of a permutation graph restricted to the rows `R`: the rows are `R`, and the
columns are the `i` with `σ i ∈ R`. -/
theorem dbarBlock_graph_rows (σ : Equiv.Perm (Fin j)) (R : Finset (Fin j)) :
    dbarBlock (dbarGraph σ ∩ dbarRows R) = (R, univ.filter (fun i => σ i ∈ R)) := by
  unfold dbarBlock
  refine Prod.ext ?_ ?_
  · ext a
    simp only [Finset.mem_image, Finset.mem_inter, mem_dbarGraph, dbarRows, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨hxy, hx⟩, rfl⟩
      exact hx
    · intro ha
      exact ⟨a, σ.symm a, ⟨by simp, ha⟩, rfl⟩
  · ext i
    simp only [Finset.mem_image, Finset.mem_inter, mem_dbarGraph, dbarRows, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨hxy, hx⟩, rfl⟩
      subst hxy
      exact hx
    · intro hi
      exact ⟨σ i, i, ⟨rfl, hi⟩, rfl⟩

/-- Counting the columns of a row block: `i ↦ σ i` is a bijection, so `#{i | σ i ∈ R} = #R`. -/
theorem card_filter_perm_mem (σ : Equiv.Perm (Fin j)) (R : Finset (Fin j)) :
    (univ.filter (fun i => σ i ∈ R)).card = R.card := by
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro a _ b _ h
    exact σ.injective h
  · intro r hr
    exact ⟨σ.symm r, by simpa using hr, by simp⟩

/-- The row-aligned weights are the pairs `(R, C)` with `|C| = |R|`, so there are `binom(j, |R|)`
of them. -/
theorem dbarBlocks_rows_card (R : Finset (Fin j)) :
    (dbarBlocks (dbarRows R)).card = j.choose R.card := by
  have hset : dbarBlocks (dbarRows R) =
      (powersetCard R.card (univ : Finset (Fin j))).image (fun C => (R, C)) := by
    ext β
    simp only [dbarBlocks, Finset.mem_image, Finset.mem_univ, true_and, mem_powersetCard,
      subset_univ]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨univ.filter (fun i => σ i ∈ R), card_filter_perm_mem σ R,
        (dbarBlock_graph_rows σ R).symm⟩
    · rintro ⟨C, hC, rfl⟩
      obtain ⟨σ, hσ⟩ := dbar_exists_perm_image C R hC
      have hiff : ∀ i, σ i ∈ R ↔ i ∈ C := by
        intro i
        rw [← hσ]
        constructor
        · intro h
          obtain ⟨k, hk, hk'⟩ := Finset.mem_image.1 h
          rw [σ.injective hk'] at hk
          exact hk
        · intro h
          exact Finset.mem_image_of_mem σ h
      have hfilt : univ.filter (fun i => σ i ∈ R) = C := by
        ext i
        simp [hiff]
      exact ⟨σ, by rw [dbarBlock_graph_rows, hfilt]⟩
  rw [hset, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end GwExponent.Algebra
