-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrPerm
import GwExponent.Algebra.CutDefs

/-!
# Placement count (package `StrCount`)

Let `Φ` be invariant under the row permutations that fix every row outside `R0`, and let every word with `Φ w ≠ 0` be
injective with a distinguished letter set `sel (image w)` of size `|R1|` lying on rows of `R0`. Then the sum of `Φ` equals
`C(|R0|, |R1|)` times the sum over the words whose rows `R1` carry exactly the distinguished letters. This turns TREE's
equivariant split maps into the class representatives of `SplitSys` (the multinomials `w1`, `w2`).

Proof plan. For `w` with `Φ w ≠ 0` the row set `ρ(w) := R0.filter (fun r => w r ∈ sel (image w))` is the unique
`R ⊆ R0` with `R.image w = sel (image w)`, and `|ρ(w)| = |R1|` (injectivity, `Finset.card_image_of_injective`). So
`∑_w Φ w = ∑_{R ∈ R0.powersetCard |R1|} ∑_w [R.image w = sel (image w)] Φ w` (`Finset.sum_comm`, `Finset.sum_ite_eq`).
For each such `R` take `σ` from `exists_perm_map` (`R1.map σ = R`, `σ` fixes the outside of `R0`); the bijection
`w ↦ w ∘ σ` (`Equiv.Perm` acting on words, `Fintype.sum_equiv`) maps the `R1`-sum onto the `R`-sum:
`R1.image (w ∘ σ) = (R1.map σ).image w`, `image (w ∘ σ) = image w`, `Φ (w ∘ σ) = Φ w`. Finally
`Finset.card_powersetCard`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem count_place {k : ℕ} (R0 R1 : Finset (Fin k)) (hR : R1 ⊆ R0) (Φ : (Fin k → ι) → ℝ)
    (sel : Finset ι → Finset ι)
    (hinv : ∀ σ : Equiv.Perm (Fin k), (∀ r, r ∉ R0 → σ r = r) → ∀ w, Φ (w ∘ σ) = Φ w)
    (hsel : ∀ w, Φ w ≠ 0 → Function.Injective w ∧ sel (univ.image w) ⊆ R0.image w ∧
      (sel (univ.image w)).card = R1.card) :
    ∑ w, Φ w = (R0.card.choose R1.card : ℝ) * ∑ w, (if R1.image w = sel (univ.image w) then Φ w else 0) := by
  -- For a word `w` with `Φ w ≠ 0`, exactly one row set `R ⊆ R0` of size `|R1|` satisfies
  -- `R.image w = sel (image w)`, namely `ρ = R0.filter (w · ∈ sel (image w))`.
  have hpt : ∀ w, Φ w = ∑ R ∈ R0.powersetCard R1.card,
      (if R.image w = sel (univ.image w) then Φ w else 0) := by
    intro w
    by_cases hΦw : Φ w = 0
    · simp [hΦw]
    · obtain ⟨hinj, hsub, hcard⟩ := hsel w hΦw
      have himg : (R0.filter (fun r => w r ∈ sel (univ.image w))).image w = sel (univ.image w) := by
        ext x
        constructor
        · intro hx
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hr).2
        · intro hx
          obtain ⟨r, hr, hrx⟩ := Finset.mem_image.mp (hsub hx)
          exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, by rw [hrx]; exact hx⟩, hrx⟩
      have hρcard : (R0.filter (fun r => w r ∈ sel (univ.image w))).card = R1.card := by
        rw [← Finset.card_image_of_injective _ hinj, himg, hcard]
      have hfilt : (R0.powersetCard R1.card).filter
          (fun R => R.image w = sel (univ.image w)) =
          {R0.filter (fun r => w r ∈ sel (univ.image w))} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        constructor
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.filter_subset _ _, hρcard⟩, himg⟩
        · intro R hR
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hR
          obtain ⟨⟨hRsub, hRcard⟩, hRimg⟩ := hR
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro r hr
            rw [Finset.mem_filter]
            exact ⟨hRsub hr, by rw [← hRimg]; exact Finset.mem_image_of_mem w hr⟩
          · rw [hρcard, hRcard]
      calc Φ w = ∑ R ∈ (R0.powersetCard R1.card).filter
            (fun R => R.image w = sel (univ.image w)), Φ w := by
            rw [hfilt, Finset.sum_singleton]
        _ = ∑ R ∈ R0.powersetCard R1.card,
            (if R.image w = sel (univ.image w) then Φ w else 0) := Finset.sum_filter _ _
  -- Transfer: for `R` of size `|R1|` in `R0`, the `R`-sum equals the `R1`-sum, via a permutation
  -- `σ` fixing the outside of `R0` with `R1.map σ = R` and the invariance of `Φ`.
  have htransfer : ∀ R ∈ R0.powersetCard R1.card,
      ∑ w, (if R.image w = sel (univ.image w) then Φ w else 0) =
        ∑ w, (if R1.image w = sel (univ.image w) then Φ w else 0) := by
    intro R hRS
    rw [Finset.mem_powersetCard] at hRS
    obtain ⟨hRsub, hRcard⟩ := hRS
    obtain ⟨σ, hσfix, hσR⟩ := exists_perm_map hR hRsub hRcard.symm
    have hσinv : ∀ r, r ∉ R0 → σ.symm r = r := fun r hr => by
      rw [Equiv.symm_apply_eq]
      exact (hσfix r hr).symm
    have hR' : ∀ w : Fin k → ι, R.image (w ∘ σ.symm) = R1.image w := by
      intro w
      rw [← hσR, Finset.map_eq_image, Finset.image_image]
      congr 1
      funext y
      simp
    have hS' : ∀ w : Fin k → ι, univ.image (w ∘ σ.symm) = univ.image w := by
      intro w
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨σ.symm a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨σ a, by simp⟩
    have hΦ' : ∀ w : Fin k → ι, Φ (w ∘ σ.symm) = Φ w := fun w => hinv σ.symm hσinv w
    let T : (Fin k → ι) ≃ (Fin k → ι) := Equiv.arrowCongr σ (Equiv.refl ι)
    have hTw : ∀ w, T w = w ∘ σ.symm := fun w => rfl
    refine (Equiv.sum_comp T _).symm.trans (Finset.sum_congr rfl fun w _ => ?_)
    simp only [hTw, hR', hS', hΦ']
  calc ∑ w, Φ w
      = ∑ w, ∑ R ∈ R0.powersetCard R1.card,
          (if R.image w = sel (univ.image w) then Φ w else 0) :=
        Finset.sum_congr rfl fun w _ => hpt w
    _ = ∑ R ∈ R0.powersetCard R1.card, ∑ w,
          (if R.image w = sel (univ.image w) then Φ w else 0) := Finset.sum_comm
    _ = ∑ R ∈ R0.powersetCard R1.card, ∑ w,
          (if R1.image w = sel (univ.image w) then Φ w else 0) :=
        Finset.sum_congr rfl htransfer
    _ = (R0.card.choose R1.card : ℝ) * ∑ w,
          (if R1.image w = sel (univ.image w) then Φ w else 0) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

end GwExponent.Algebra
