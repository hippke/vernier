-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarGraph

/-!
# Dbar: weights of partial matchings and the permutation count `#{σ : σ(C) = R} ≤ k! (j-k)!`

Source: MSR.md sect. 3, Theorem D, "Flow" (the notes use the equality `k! (j-k)!`; only `≤` is needed).

Statements.
* `dbar_block_of_sub`: if `τ ⊆ graph σ` then rows of `τ` = `σ ''` (columns of `τ`), and `|columns of τ| = |τ|`.
* `dbar_perm_count_le`: `#{σ : C.image σ = R} ≤ |C|! (j - |C|)!`.

Proof plan (about 120 lines).
* `dbar_block_of_sub`: `Finset.ext` with `mem_dbarGraph` (`l ∈ τ → l.1 = σ l.2`); card: `Prod.snd` is injective on
  `τ` (`Finset.card_image_of_injOn`: two letters of `graph σ` with the same column are equal).
* `dbar_perm_count_le`: map `σ` in the filter to the pair of its restrictions
  `(C ≃ R, Cᶜ ≃ Rᶜ)` (`Equiv.subtypeEquiv σ`, with `σ x ∈ R ↔ x ∈ C` from `C.image σ = R`);
  the map is injective (`Equiv.ext`, case split `x ∈ C`); `Finset.card_le_card_of_injOn` into `univ` of
  `(C ≃ R) × (Cᶜ ≃ Rᶜ)`, `Fintype.card_prod`, `Fintype.card_equiv` (needs `|C| = |R|`; if `|C| ≠ |R|` the filter is
  empty since `|C.image σ| = |C|`), `Fintype.card_coe`, `Finset.card_compl`, `Fintype.card_fin`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- If `C.image σ = R`, then `x ∈ C` iff `σ x ∈ R`. -/
private lemma mem_iff_of_image {C R : Finset (Fin j)} {σ : Equiv.Perm (Fin j)} (h : C.image σ = R)
    (x : Fin j) : x ∈ C ↔ σ x ∈ R := by
  rw [← h, Finset.mem_image]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rw [σ.injective hyx] at hy
    exact hy

/-- The pair of restrictions of `σ` to `C ≃ R` and `Cᶜ ≃ Rᶜ`; a fixed pair of equivalences otherwise. -/
private def restrictPair (C R : Finset (Fin j)) (e0 : C ≃ R) (e1 : ↥(Cᶜ : Finset (Fin j)) ≃ ↥(Rᶜ : Finset (Fin j)))
    (σ : Equiv.Perm (Fin j)) :
    (C ≃ R) × (↥(Cᶜ : Finset (Fin j)) ≃ ↥(Rᶜ : Finset (Fin j))) :=
  if h : C.image σ = R then
    (Equiv.subtypeEquiv σ (fun x => mem_iff_of_image h x),
     Equiv.subtypeEquiv σ (fun x => by
       simp only [Finset.mem_compl]
       exact not_congr (mem_iff_of_image h x)))
  else (e0, e1)

theorem dbar_block_of_sub (σ : Equiv.Perm (Fin j)) (τ : Finset (DLet j)) (hτ : τ ⊆ dbarGraph σ) :
    (dbarBlock τ).1 = (dbarBlock τ).2.image σ ∧ (dbarBlock τ).2.card = τ.card := by
  have hmap : ∀ l ∈ τ, l.1 = σ l.2 := fun l hl => (mem_dbarGraph σ l).1 (hτ hl)
  refine ⟨?_, ?_⟩
  · show τ.image Prod.fst = (τ.image Prod.snd).image σ
    rw [Finset.image_image]
    exact Finset.image_congr (fun l hl => hmap l hl)
  · show (τ.image Prod.snd).card = τ.card
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ha' : a ∈ τ := Finset.mem_coe.1 ha
    have hb' : b ∈ τ := Finset.mem_coe.1 hb
    apply Prod.ext
    · rw [hmap a ha', hmap b hb']
      exact congrArg σ hab
    · exact hab

theorem dbar_perm_count_le (C R : Finset (Fin j)) :
    (univ.filter (fun σ : Equiv.Perm (Fin j) => C.image σ = R)).card ≤
      Nat.factorial C.card * Nat.factorial (j - C.card) := by
  by_cases hcard : C.card = R.card
  · have e0 : C ≃ R := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard)
    have e1 : ↥(Cᶜ : Finset (Fin j)) ≃ ↥(Rᶜ : Finset (Fin j)) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcard])
    calc (univ.filter (fun σ : Equiv.Perm (Fin j) => C.image σ = R)).card
        ≤ (univ : Finset ((C ≃ R) × (↥(Cᶜ : Finset (Fin j)) ≃ ↥(Rᶜ : Finset (Fin j))))).card := by
          apply Finset.card_le_card_of_injOn (restrictPair C R e0 e1)
          · intro σ _
            exact Finset.mem_coe.2 (Finset.mem_univ _)
          · intro σ hσ τ hτ hστ
            have hσ' : C.image σ = R := (Finset.mem_filter.1 (Finset.mem_coe.1 hσ)).2
            have hτ' : C.image τ = R := (Finset.mem_filter.1 (Finset.mem_coe.1 hτ)).2
            unfold restrictPair at hστ
            rw [dif_pos hσ', dif_pos hτ'] at hστ
            obtain ⟨h0, h1⟩ := Prod.mk.inj hστ
            apply Equiv.ext
            intro x
            by_cases hx : x ∈ C
            · exact congrArg (fun p : C ≃ R => ((p ⟨x, hx⟩ : R) : Fin j)) h0
            · have hx' : x ∈ (Cᶜ : Finset (Fin j)) := Finset.mem_compl.2 hx
              exact congrArg (fun p : ↥(Cᶜ : Finset (Fin j)) ≃ ↥(Rᶜ : Finset (Fin j)) =>
                ((p ⟨x, hx'⟩ : ↥(Rᶜ : Finset (Fin j))) : Fin j)) h1
      _ = Nat.factorial C.card * Nat.factorial (j - C.card) := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_equiv e0, Fintype.card_equiv e1]
          simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  · have hempty : univ.filter (fun σ : Equiv.Perm (Fin j) => C.image σ = R) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ h
      apply hcard
      rw [← h, Finset.card_image_of_injective _ σ.injective]
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

end GwExponent.Algebra
