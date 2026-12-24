-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# TcFiber: counting points of `ℤ³` by fibres (package of sub-part Tc, group Ct)

Statement `tc_card_fiber3`: if the last coordinates of `S ⊆ ℤ³` take at most `n₂` values, for each value `b` of the
last coordinate the middle coordinates of the points with `c₂ = b` take at most `n₁` values, and for each `(a, b)`
the first coordinates of the points with `c₁ = a, c₂ = b` take at most `n₀` values, then `|S| ≤ n₀ n₁ n₂`.
Used by `TcRectCount` (upper-triangular generators: coordinate `d` of `A (c + s)` depends on `c_d, …, c_2` only).

Proof plan (30-60 lines). Let `π₁₂ c = (c 1, c 2)` and `π₂ c = c 2` (`classical` for `DecidableEq`).
1. Points with the same `π₁₂` and the same `c 0` are equal (`funext i; fin_cases i`), so for every `(a, b)`
   `(S.filter (fun c => c 1 = a ∧ c 2 = b)).card = ((S.filter ...).image (· 0)).card ≤ n₀`
   (`Finset.card_image_of_injOn`).
2. `S.card = ∑ p ∈ S.image π₁₂, (S.filter (π₁₂ · = p)).card` (`Finset.card_eq_sum_card_image`) `≤ n₀ · |S.image π₁₂|`
   (`Finset.sum_le_card_nsmul`), i.e. `Finset.card_le_mul_card_image S π₁₂ n₀`.
3. `|S.image π₁₂| ≤ n₁ · |S.image π₂|`: apply `Finset.card_le_mul_card_image (S.image π₁₂) Prod.snd n₁`; the fibre of
   `b` in `S.image π₁₂` is `((S.filter (· 2 = b)).image (· 1)).image (fun a => (a, b))`, of card `≤ n₁` (`h1 b`,
   `Finset.card_image_le`); and `(S.image π₁₂).image Prod.snd = S.image π₂` (`Finset.image_image`).
4. Combine: `S.card ≤ n₀ * (n₁ * n₂)`; `mul_assoc`, `Nat.mul_le_mul_left`.
-/

namespace GwPaper.Ct

theorem tc_card_fiber3 (S : Finset (Fin 3 → ℤ)) (n0 n1 n2 : ℕ)
    (h2 : (S.image (fun c => c 2)).card ≤ n2)
    (h1 : ∀ b : ℤ, ((S.filter (fun c => c 2 = b)).image (fun c => c 1)).card ≤ n1)
    (h0 : ∀ a b : ℤ, ((S.filter (fun c => c 1 = a ∧ c 2 = b)).image (fun c => c 0)).card ≤ n0) :
    S.card ≤ n0 * n1 * n2 := by
  classical
  -- step 1
  have hfib : ∀ p : ℤ × ℤ, (S.filter (fun c => (c 1, c 2) = p)).card ≤ n0 := by
    intro p
    have hinj : Set.InjOn (fun c : Fin 3 → ℤ => c 0) (S.filter (fun c => (c 1, c 2) = p) : Set (Fin 3 → ℤ)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      have h1x := hx.2
      have h1y := hy.2
      funext i
      fin_cases i
      · exact hxy
      · have := congrArg Prod.fst (h1x.trans h1y.symm); simpa using this
      · have := congrArg Prod.snd (h1x.trans h1y.symm); simpa using this
    have hfe : S.filter (fun c => (c 1, c 2) = p) = S.filter (fun c => c 1 = p.1 ∧ c 2 = p.2) := by
      apply Finset.filter_congr
      intro c _
      constructor
      · intro h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · intro h; exact Prod.ext h.1 h.2
    rw [← Finset.card_image_of_injOn (f := fun c : Fin 3 → ℤ => c 0) hinj, hfe]
    exact h0 p.1 p.2
  have step2 : S.card ≤ n0 * (S.image (fun c : Fin 3 → ℤ => (c 1, c 2))).card :=
    Finset.card_le_mul_card_image (f := fun c : Fin 3 → ℤ => (c 1, c 2)) S n0 (by
      intro p _; exact hfib p)
  have step3 : (S.image (fun c : Fin 3 → ℤ => (c 1, c 2))).card ≤ n1 * (S.image (fun c : Fin 3 → ℤ => c 2)).card := by
    have himg : (S.image (fun c : Fin 3 → ℤ => (c 1, c 2))).image Prod.snd = S.image (fun c : Fin 3 → ℤ => c 2) := by
      rw [Finset.image_image]; rfl
    rw [← himg]
    apply Finset.card_le_mul_card_image (f := Prod.snd) _ n1
    intro b _
    have : (S.image (fun c : Fin 3 → ℤ => (c 1, c 2))).filter (fun p => p.2 = b)
        ⊆ ((S.filter (fun c => c 2 = b)).image (fun c => c 1)).image (fun a => (a, b)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_image] at hp ⊢
      obtain ⟨⟨c, hc, rfl⟩, hb⟩ := hp
      exact ⟨c 1, ⟨c, ⟨hc, hb⟩, rfl⟩, by simp at hb; simp [hb]⟩
    exact (Finset.card_le_card this).trans ((Finset.card_image_le).trans (h1 b))
  calc S.card ≤ n0 * (S.image (fun c : Fin 3 → ℤ => (c 1, c 2))).card := step2
    _ ≤ n0 * (n1 * (S.image (fun c : Fin 3 → ℤ => c 2)).card) := Nat.mul_le_mul_left _ step3
    _ ≤ n0 * (n1 * n2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ = n0 * n1 * n2 := (mul_assoc _ _ _).symm

end GwPaper.Ct
