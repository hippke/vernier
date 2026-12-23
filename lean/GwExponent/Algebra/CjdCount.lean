-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CjdDefs

/-!
# Cjd: permutations through a partial matching (CONJD sect. 6, "Count")

Statement (`cjd_count_sup`): `#{σ ∈ S_j : α ⊆ graph σ} ≤ (j - |α|)!` for every letter set `α`.
(Equality for partial matchings; `0` otherwise.) Source: CONJD sect. 2, proof of Lemma C2; sect. 6.

Proof plan (about 80 lines).
* If the set is empty, trivial (`Nat.factorial_pos`). Otherwise fix `σ₀` with `α ⊆ graph σ₀`.
  Let `C = α.image Prod.snd` (columns of `α`). Every letter of `α` is `(σ₀ c, c)` (`mem_dbarGraph`), so
  `C.card = α.card` (`card_image_of_injOn`: two letters of a graph with the same column are equal).
* For `σ` in the set, `σ c = σ₀ c` for `c ∈ C` (both graphs contain the letter of `α` in column `c`).
  Map `σ ↦ (fun c : {c // c ∉ C} => σ c)`. This is injective on the set (`Equiv.ext`, case split `c ∈ C`).
* Its image lies in the injective functions `{c // c ∉ C} → Fin j` with values outside `σ₀ '' C`
  (`σ` injective and agrees with `σ₀` on `C`); i.e. in `{c // c ∉ C} ↪ {r // r ∉ C.image σ₀}`, whose card is
  `(j - k)!` (`Fintype.card_embedding_eq`, `Nat.descFactorial_self`, `Fintype.card_subtype_compl`, `card_image_of_injective`).
  Alternative: copy the pattern of `DbarCount.dbar_perm_count_le` (injection into a type of equivalences,
  `Fintype.card_equiv`) with only the `Cᶜ ≃ Rᶜ` component.
* `Finset.card_le_card_of_injOn` closes.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- If `C.image σ = R`, then `x ∈ C` iff `σ x ∈ R`. -/
private lemma cjd_mem_iff {C R : Finset (Fin j)} {σ : Equiv.Perm (Fin j)} (h : C.image σ = R)
    (x : Fin j) : x ∈ C ↔ σ x ∈ R := by
  rw [← h, Finset.mem_image]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rw [σ.injective hyx] at hy
    exact hy

/-- The restriction of `σ` to `Cᶜ ≃ Rᶜ` when `C.image σ = R`; the fixed `e1` otherwise. -/
private def cjdRestr (C R : Finset (Fin j)) (e1 : ↥(Cᶜ : Finset (Fin j)) ≃ ↥(Rᶜ : Finset (Fin j)))
    (σ : Equiv.Perm (Fin j)) : ↥(Cᶜ : Finset (Fin j)) ≃ ↥(Rᶜ : Finset (Fin j)) :=
  if h : C.image σ = R then
    Equiv.subtypeEquiv σ (fun x => by
      simp only [Finset.mem_compl]
      exact not_congr (cjd_mem_iff h x))
  else e1

theorem cjd_count_sup (α : Finset (DLet j)) :
    (univ.filter (fun σ : Equiv.Perm (Fin j) => α ⊆ dbarGraph σ)).card ≤ Nat.factorial (j - α.card) := by
  by_cases hne : ∃ σ₀ : Equiv.Perm (Fin j), α ⊆ dbarGraph σ₀
  swap
  · have hempty : univ.filter (fun σ : Equiv.Perm (Fin j) => α ⊆ dbarGraph σ) = ∅ :=
      Finset.filter_eq_empty_iff.2 (fun σ _ h => hne ⟨σ, h⟩)
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨σ₀, hσ₀⟩ := hne
  -- every σ with α ⊆ graph σ has σ l.2 = l.1 for the letters l of α
  have hrow : ∀ σ : Equiv.Perm (Fin j), α ⊆ dbarGraph σ → ∀ l ∈ α, σ l.2 = l.1 :=
    fun σ hσ l hl => ((mem_dbarGraph σ l).1 (hσ hl)).symm
  -- columns and rows of α are injective labels of α
  have hinjC : Set.InjOn Prod.snd (α : Set (DLet j)) := by
    intro l hl l' hl' h
    have e1 := hrow σ₀ hσ₀ l (Finset.mem_coe.1 hl)
    have e2 := hrow σ₀ hσ₀ l' (Finset.mem_coe.1 hl')
    have h' : l.2 = l'.2 := h
    exact Prod.ext (e1.symm.trans ((congrArg σ₀ h').trans e2)) h'
  have hinjR : Set.InjOn Prod.fst (α : Set (DLet j)) := by
    intro l hl l' hl' h
    have e1 := hrow σ₀ hσ₀ l (Finset.mem_coe.1 hl)
    have e2 := hrow σ₀ hσ₀ l' (Finset.mem_coe.1 hl')
    have h' : l.1 = l'.1 := h
    have h2 : l.2 = l'.2 := σ₀.injective (e1.trans (h'.trans e2.symm))
    exact Prod.ext h' h2
  have hcardC : (α.image Prod.snd).card = α.card := Finset.card_image_of_injOn hinjC
  have hcardR : (α.image Prod.fst).card = α.card := Finset.card_image_of_injOn hinjR
  -- on the filter, σ maps the columns of α onto the rows of α
  have himg : ∀ σ : Equiv.Perm (Fin j), α ⊆ dbarGraph σ → (α.image Prod.snd).image σ = α.image Prod.fst := by
    intro σ hσ
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hc
      exact Finset.mem_image.2 ⟨l, hl, (hrow σ hσ l hl).symm⟩
    · intro hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_image.2 ⟨l.2, Finset.mem_image.2 ⟨l, hl, rfl⟩, hrow σ hσ l hl⟩
  let e1 : ↥((α.image Prod.snd)ᶜ : Finset (Fin j)) ≃ ↥((α.image Prod.fst)ᶜ : Finset (Fin j)) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcardC, hcardR])
  calc (univ.filter (fun σ : Equiv.Perm (Fin j) => α ⊆ dbarGraph σ)).card
      ≤ (univ : Finset (↥((α.image Prod.snd)ᶜ : Finset (Fin j)) ≃
          ↥((α.image Prod.fst)ᶜ : Finset (Fin j)))).card := by
        apply Finset.card_le_card_of_injOn (cjdRestr (α.image Prod.snd) (α.image Prod.fst) e1)
        · intro σ _
          exact Finset.mem_coe.2 (Finset.mem_univ _)
        · intro σ hσ τ hτ hστ
          have hσ' : α ⊆ dbarGraph σ := (Finset.mem_filter.1 (Finset.mem_coe.1 hσ)).2
          have hτ' : α ⊆ dbarGraph τ := (Finset.mem_filter.1 (Finset.mem_coe.1 hτ)).2
          unfold cjdRestr at hστ
          rw [dif_pos (himg σ hσ'), dif_pos (himg τ hτ')] at hστ
          apply Equiv.ext
          intro x
          by_cases hx : x ∈ α.image Prod.snd
          · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
            rw [hrow σ hσ' l hl, hrow τ hτ' l hl]
          · have hx' : x ∈ ((α.image Prod.snd)ᶜ : Finset (Fin j)) := Finset.mem_compl.2 hx
            exact congrArg (fun p : ↥((α.image Prod.snd)ᶜ : Finset (Fin j)) ≃
                ↥((α.image Prod.fst)ᶜ : Finset (Fin j)) =>
                ((p ⟨x, hx'⟩ : ↥((α.image Prod.fst)ᶜ : Finset (Fin j))) : Fin j)) hστ
    _ = Nat.factorial (j - α.card) := by
        rw [Finset.card_univ, Fintype.card_equiv e1]
        simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcardC]

end GwExponent.Algebra
