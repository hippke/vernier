-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# Counting colourings that are injective on a set (package `CutColCount`)

For `|S| = j`, exactly `j! · j^{|ι| - j}` maps `χ : ι → Fin j` are injective on `S`; so a uniformly random
colouring makes `S` colourful with probability `j!/j^j`.
Source: LOWER.md sect. 3.2 ("E_χ f_j^χ = (j!/j^j) f_j").

Proof plan (`classical`).
1. `Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin j)` splits `χ` into `χ|_S : S → Fin j` and
   `χ|_{Sᶜ}`. `Set.InjOn χ S ↔ Function.Injective χ|_S`.
2. The injective maps `S → Fin j` correspond to `S ↪ Fin j` (`Function.Embedding`, `Fintype.card_embedding_eq`:
   `(card (Fin j)).descFactorial (card S) = j.descFactorial j = j!`, `Nat.descFactorial_self`).
3. `Fintype.card ({i // i ∉ S} → Fin j) = j ^ (|ι| - j)` (`Fintype.card_fun`, `Fintype.card_subtype_compl`,
   `Fintype.card_coe`).
4. Combine with `Finset.card_filter`/`Fintype.card_subtype`, `Fintype.card_congr`, `Fintype.card_prod`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Splitting a colouring injective on `S` into its restriction to `S` (an injective map)
and its restriction to the complement of `S`. -/
private def splitEquiv {j : ℕ} (S : Finset ι) :
    {χ : ι → Fin j // Set.InjOn χ (↑S : Set ι)} ≃
      {f : S → Fin j // Function.Injective f} × ({i : ι // i ∉ S} → Fin j) where
  toFun χ := (⟨fun s => χ.1 s.1, fun a b h => Subtype.ext (χ.2 a.2 b.2 h)⟩,
    fun i => χ.1 i.1)
  invFun p := ⟨fun i => if h : i ∈ S then p.1.1 ⟨i, h⟩ else p.2 ⟨i, h⟩, by
    intro a ha b hb hab
    have h1 : ∀ x : ι, (hx : x ∈ S) → (if h : x ∈ S then p.1.1 ⟨x, h⟩ else p.2 ⟨x, h⟩) = p.1.1 ⟨x, hx⟩ :=
      fun x hx => by simp [hx]
    simp only [h1 a ha, h1 b hb] at hab
    have := p.1.2 hab
    simpa using congrArg Subtype.val this⟩
  left_inv χ := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ S
    · simp [h]
    · simp [h]
  right_inv p := by
    refine Prod.ext (Subtype.ext (funext fun s => ?_)) (funext fun i => ?_)
    · simp
    · simp [i.2]

theorem card_colourings {j : ℕ} (S : Finset ι) (hS : S.card = j) :
    ((univ : Finset (ι → Fin j)).filter (fun χ => Set.InjOn χ (↑S : Set ι))).card =
      j.factorial * j ^ (Fintype.card ι - j) := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (splitEquiv S), Fintype.card_prod,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding S (Fin j)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hS, Nat.descFactorial_self,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, hS]

end GwExponent.Algebra
