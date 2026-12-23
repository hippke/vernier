-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinDefs

/-!
# Interval windows: size, letters, disjointness (package `WinCard`)

Difficulty: easy.

Statements.
* `card_intL`: the window `[a, a + nA)` (`a + nA ≤ m³`) has `nA` samples.
* `mem_intSet`: `i ∈ intSet m a nA ↔ a ≤ i.1 ∧ i.1 < a + nA`.
* `intEmb_injective`, `mem_intSet_iff_emb`: `intSet m a nA` is exactly the image of the injective `intEmb`
  (the form of `frameBound_zeroOut_of_emb`, ProdZeroOut).
* `intSet_disjoint`: windows `[a₁, a₁ + n₁)`, `[a₂, a₂ + n₂)` with `a₁ + n₁ ≤ a₂` have disjoint letter sets
  (convenience for the product theorems of `WinMain`).

Proof plan.
1. `card_intL`: `Fintype.card_congr` with `IntL m a nA ≃ Fin nA`, `l ↦ ⟨l.1 - a, _⟩` (`omega` from `l.2`),
   inverse `k ↦ ⟨⟨a + k, _⟩, _⟩` (`a + k < a + nA ≤ m³`, `omega`); `left_inv`/`right_inv` by `Subtype.ext`,
   `Fin.ext`, `omega` (`Nat.add_sub_cancel'`); then `Fintype.card_fin`.
2. `mem_intSet`: `unfold intSet`; `Finset.mem_filter`, `Finset.mem_univ`, `true_and`.
3. `intEmb_injective`: `rintro ⟨⟨l, hl⟩, q⟩ ⟨⟨l', hl'⟩, q'⟩ h`; `Prod.mk.injEq` on `h` (`unfold intEmb`),
   `Prod.ext (Subtype.ext _) _`.
4. `mem_intSet_iff_emb`: `→`: `⟨(⟨i.1, (mem_intSet.1 h)⟩, i.2), rfl⟩`; `←`: `rintro ⟨l, rfl⟩`, `mem_intSet.2 l.1.2`.
5. `intSet_disjoint`: `Finset.disjoint_left`; `mem_intSet` twice; `omega`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The window `[a, a + nA)` has exactly `nA` sample indices (bijection with `Fin nA`). -/
theorem card_intL (m a nA : ℕ) (h : a + nA ≤ m ^ 3) : Fintype.card (IntL m a nA) = nA := by
  refine (Fintype.card_congr ?e).trans (Fintype.card_fin nA)
  exact
    { toFun := fun l => ⟨(l.1 : ℕ) - a, by have := l.2.2; omega⟩
      invFun := fun k =>
        have hk : (k : ℕ) < nA := k.2
        ⟨⟨a + (k : ℕ), by omega⟩, by
          show a ≤ a + (k : ℕ) ∧ a + (k : ℕ) < a + nA
          exact ⟨Nat.le_add_right _ _, by omega⟩⟩
      left_inv := fun l => by
        apply Subtype.ext
        apply Fin.ext
        show a + ((l.1 : ℕ) - a) = (l.1 : ℕ)
        have := l.2.1
        omega
      right_inv := fun k => by
        apply Fin.ext
        show a + (k : ℕ) - a = (k : ℕ)
        omega }

/-- Membership in the window is the pair of index bounds. -/
theorem mem_intSet {m a nA : ℕ} {i : CIdx m} : i ∈ intSet m a nA ↔ a ≤ (i.1 : ℕ) ∧ (i.1 : ℕ) < a + nA := by
  unfold intSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The embedding of the window letters into `CIdx m` is injective. -/
theorem intEmb_injective (m a nA : ℕ) : Function.Injective (intEmb m a nA) := by
  rintro ⟨⟨l, hl⟩, q⟩ ⟨⟨l', hl'⟩, q'⟩ h
  simp only [intEmb, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  subst h2
  rfl

/-- The window's letter set is exactly the image of the embedding. -/
theorem mem_intSet_iff_emb (m a nA : ℕ) (i : CIdx m) : i ∈ intSet m a nA ↔ ∃ l, intEmb m a nA l = i := by
  constructor
  · intro h
    exact ⟨(⟨i.1, mem_intSet.1 h⟩, i.2), rfl⟩
  · rintro ⟨l, rfl⟩
    exact mem_intSet.2 l.1.2

/-- Adjacent windows `[a₁, a₁ + n₁)` and `[a₂, a₂ + n₂)` with `a₁ + n₁ ≤ a₂` have disjoint letters. -/
theorem intSet_disjoint {m a₁ n₁ a₂ n₂ : ℕ} (h : a₁ + n₁ ≤ a₂) : Disjoint (intSet m a₁ n₁) (intSet m a₂ n₂) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  obtain ⟨h1, h1'⟩ := mem_intSet.1 hi1
  obtain ⟨h2, h2'⟩ := mem_intSet.1 hi2
  omega

end GwExponent.Algebra
