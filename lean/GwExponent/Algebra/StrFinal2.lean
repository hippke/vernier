-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrSlice
import GwExponent.Algebra.StrDatum

/-!
# Case-2 final slice (package `StrFinal2`)

For a fixed free letter set `F` (`|F| = f`) and child sizes `k1, k2 = k - f - k1 ≥ 8` there are coefficients `q_{g1 g2}`
such that for all `A, B` with `|A| = k1`, `|B| = k2`:
  `[F, A, B pairwise disjoint ∧ IsD2 (F ∪ (A ∪ B)) A B] · [x^{F ∪ A ∪ B}] p_g = ∑_{g1, g2} q_{g1 g2} [x^A] p_{g1} [x^B] p_{g2}`.
SPLIT Thm 1's range condition, case 2.

Proof plan. For pairwise disjoint `F, A, B`, `IsD2 (F ∪ (A ∪ B)) A B ↔ coreSet (F ∪ (A ∪ B)) = A ∪ B ∧ sp (A ∪ B) = A`
(given `|A|, |B| ≥ 8`; `B = (A ∪ B) \ A`). `slice hS (kc := k1 + k2) g F` (`θ = k - b < k1 + k2` because `f < b` is not
assumed: if `k1 + k2 ≤ θ` both sides are `0`, take `q = 0`; `coreSet_card`). Then
`[Stops (A ∪ B)] [sp (A ∪ B) = A] [x^{A ∪ B}] p_{g''} = [k1 ≤ θ ∧ k2 ≤ θ] ∑_t κ^{g''}_t mulPair C t A B` (`level_pair`,
second part, valid also when `A ∩ B ≠ ∅`: both sides `0`) and `mulPair_big2` (`|A|, |B| ≥ 2`). Collect
`q_{g1 g2} := [θ < k1 + k2] [k1 ≤ θ] [k2 ≤ θ] ∑_{g''} q^{slice}_{g''} ∑_t κ^{g''}_t mu2 C t g1 g2`.
When `A ∩ B ≠ ∅` the right side is `∑ … mulPair C t A B = 0` (`mulPair_absorb`); when `A ∪ B` meets `F` the `slice`
identity gives `0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `|A|, |B| ≥ 8`, disjoint `A, B` and a core of size `> θ ≥ 1`: the case-2 datum condition `IsD2` on
`M` with children `A, B` is equivalent to `coreSet M = A ∪ B` together with `sp (A ∪ B) = A`. -/
theorem isD2_iff' {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {θ : ℕ} (hθ1 : 1 ≤ θ) {M A B : Finset ι}
    (hθM : θ < M.card) (hAB : Disjoint A B) :
    IsD2 sp θ M A B ↔ (coreSet sp θ M = A ∪ B ∧ sp (A ∪ B) = A) ∧ 8 ≤ A.card ∧ 8 ≤ B.card := by
  have hcs : 2 ≤ (coreSet sp θ M).card := by
    have := coreSet_card hsp hθM
    omega
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hsub : sp (coreSet sp θ M) ⊆ coreSet sp θ M := (hsp _ hcs).1
    have hcov : A ∪ B = coreSet sp θ M := by
      rw [h1, h2]
      exact Finset.union_sdiff_of_subset hsub
    refine ⟨⟨hcov.symm, ?_⟩, h3, h4⟩
    rw [hcov]
    exact h1.symm
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨?_, ?_, h3, h4⟩
    · rw [h1]
      exact h2.symm
    · rw [h1, h2]
      exact (Finset.union_sdiff_cancel_left hAB).symm

/-- Permuting four summation indices: `(a, b, c, d) ↦ (c, d, a, b)`. -/
theorem sum4_perm (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n, ∑ d ∈ range n, f a b c d =
      ∑ c ∈ range n, ∑ d ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n, f a b c d := by
  calc ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n, ∑ d ∈ range n, f a b c d
      = ∑ a ∈ range n, ∑ c ∈ range n, ∑ b ∈ range n, ∑ d ∈ range n, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n, ∑ d ∈ range n, f a b c d := Finset.sum_comm
    _ = ∑ c ∈ range n, ∑ d ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n, f a b c d :=
        Finset.sum_congr rfl fun c _ => by
          calc ∑ a ∈ range n, ∑ b ∈ range n, ∑ d ∈ range n, f a b c d
              = ∑ a ∈ range n, ∑ d ∈ range n, ∑ b ∈ range n, f a b c d :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ d ∈ range n, ∑ a ∈ range n, ∑ b ∈ range n, f a b c d := Finset.sum_comm

/-- The pair coefficients `∑_{g'} c_{g'} ∑_t κ^{g'}_t mu2` reproduce the mulPair sums on `(A, B)` (`|A|, |B| ≥ 2`). -/
theorem swap_mulPair (C : Circuit ι) (κ : ℕ → ℕ → ℝ) (c : ℕ → ℝ) {A B : Finset ι} (hA : 2 ≤ A.card)
    (hB : 2 ≤ B.card) :
    ∑ g1 ∈ range C.size, ∑ g2 ∈ range C.size,
        (∑ g' ∈ range C.size, c g' * ∑ t ∈ range C.size, κ g' t * mu2 C t g1 g2) * sqVal C g1 A * sqVal C g2 B =
      ∑ g' ∈ range C.size, c g' * ∑ t ∈ range C.size, κ g' t * mulPair C t A B := by
  simp only [mulPair_big2 C _ hA hB, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact sum4_perm C.size (fun g1 g2 g' t => c g' * (κ g' t * (mu2 C t g1 g2 * (sqVal C g1 A * sqVal C g2 B))))

open Classical in
theorem final2 {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k f k1 : ℕ} (hb : 8 ≤ b)
    (hk : kLeaf b ≤ k) (hk1 : 8 ≤ k1) (hk2 : f + k1 + 8 ≤ k) (g : ℕ) (F : Finset ι) (hF : F.card = f) :
    ∃ q : ℕ → ℕ → ℝ, ∀ A B : Finset ι, A.card = k1 → B.card = k - f - k1 →
      (if Disjoint F A ∧ Disjoint F B ∧ Disjoint A B ∧ IsD2 sp (k - b) (F ∪ (A ∪ B)) A B
        then sqVal C g (F ∪ (A ∪ B)) else 0) =
        ∑ g1 ∈ range C.size, ∑ g2 ∈ range C.size, q g1 g2 * sqVal C g1 A * sqVal C g2 B := by
  have hθ1 : 1 ≤ k - b := by
    unfold kLeaf at hk
    omega
  have hθk : k - b < k := by
    unfold kLeaf at hk
    omega
  by_cases hc : k - b < k - f
  · obtain ⟨qs, hqs⟩ := slice hS hθ1 hc g F
    choose κ hκ using fun g' => level_pair hS g'
    refine ⟨fun g1 g2 => ∑ g' ∈ range C.size,
      (if k1 ≤ k - b ∧ k - f - k1 ≤ k - b then qs g' else 0) * ∑ t ∈ range C.size, κ g' t * mu2 C t g1 g2, ?_⟩
    intro A B hA hB
    have hA2 : 2 ≤ A.card := by omega
    have hB2 : 2 ≤ B.card := by omega
    have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hBne : B.Nonempty := Finset.card_pos.1 (by omega)
    have hsum : ∀ g', ∑ t ∈ range C.size, κ g' t * mulPair C t A B =
        if Disjoint A B ∧ sp (A ∪ B) = A then sqVal C g' (A ∪ B) else 0 :=
      fun g' => (hκ g').2 A B hAne hBne
    -- the left side: the datum condition reduces to the slice identity on `K = A ∪ B`
    have hL : (if Disjoint F A ∧ Disjoint F B ∧ Disjoint A B ∧ IsD2 sp (k - b) (F ∪ (A ∪ B)) A B
          then sqVal C g (F ∪ (A ∪ B)) else 0) =
        if Disjoint A B ∧ sp (A ∪ B) = A then
          ∑ g' ∈ range C.size, qs g' * (if Stops sp (k - b) (A ∪ B) then sqVal C g' (A ∪ B) else 0)
        else 0 := by
      by_cases hP : Disjoint A B ∧ sp (A ∪ B) = A
      · have hK : (A ∪ B).card = k - f := by
          rw [Finset.card_union_of_disjoint hP.1, hA, hB]
          omega
        rw [if_pos hP, ← hqs (A ∪ B) hK]
        by_cases hFK : Disjoint F (A ∪ B)
        · have hθM : k - b < (F ∪ (A ∪ B)).card := by
            rw [Finset.card_union_of_disjoint hFK, hF, hK]
            omega
          have hiff := isD2_iff' hS.1 hθ1 hθM hP.1
          have hF' := Finset.disjoint_union_right.1 hFK
          by_cases hcs : coreSet sp (k - b) (F ∪ (A ∪ B)) = A ∪ B
          · have hcond : Disjoint F A ∧ Disjoint F B ∧ Disjoint A B ∧
                IsD2 sp (k - b) (F ∪ (A ∪ B)) A B :=
              ⟨hF'.1, hF'.2, hP.1, hiff.2 ⟨⟨hcs, hP.2⟩, by omega, by omega⟩⟩
            have hcond' : Disjoint F (A ∪ B) ∧ coreSet sp (k - b) (F ∪ (A ∪ B)) = A ∪ B := ⟨hFK, hcs⟩
            rw [if_pos hcond, if_pos hcond']
          · have hcond : ¬ (Disjoint F A ∧ Disjoint F B ∧ Disjoint A B ∧
                IsD2 sp (k - b) (F ∪ (A ∪ B)) A B) := fun h => hcs (hiff.1 h.2.2.2).1.1
            have hcond' : ¬ (Disjoint F (A ∪ B) ∧ coreSet sp (k - b) (F ∪ (A ∪ B)) = A ∪ B) :=
              fun h => hcs h.2
            rw [if_neg hcond, if_neg hcond']
        · have hcond : ¬ (Disjoint F A ∧ Disjoint F B ∧ Disjoint A B ∧
              IsD2 sp (k - b) (F ∪ (A ∪ B)) A B) := fun h => hFK (Finset.disjoint_union_right.2 ⟨h.1, h.2.1⟩)
          have hcond' : ¬ (Disjoint F (A ∪ B) ∧ coreSet sp (k - b) (F ∪ (A ∪ B)) = A ∪ B) :=
            fun h => hFK h.1
          rw [if_neg hcond, if_neg hcond']
      · rw [if_neg hP]
        apply if_neg
        rintro ⟨h1, h2, h3, h4⟩
        have hFK : Disjoint F (A ∪ B) := Finset.disjoint_union_right.2 ⟨h1, h2⟩
        have hK : (A ∪ B).card = k - f := by
          rw [Finset.card_union_of_disjoint h3, hA, hB]
          omega
        have hθM : k - b < (F ∪ (A ∪ B)).card := by
          rw [Finset.card_union_of_disjoint hFK, hF, hK]
          omega
        exact hP ⟨h3, ((isD2_iff' hS.1 hθ1 hθM h3).1 h4).1.2⟩
    -- the right side: `Stops (A ∪ B)` is the size condition `k1 ≤ k - b ∧ k2 ≤ k - b` once `sp (A ∪ B) = A`
    rw [swap_mulPair C κ (fun g' => if k1 ≤ k - b ∧ k - f - k1 ≤ k - b then qs g' else 0) hA2 hB2]
    simp only [hsum]
    rw [hL]
    by_cases hP : Disjoint A B ∧ sp (A ∪ B) = A
    · have hStops : Stops sp (k - b) (A ∪ B) ↔ (k1 ≤ k - b ∧ k - f - k1 ≤ k - b) := by
        unfold Stops
        rw [hP.2, Finset.union_sdiff_cancel_left hP.1, hA, hB]
        simp only [not_lt]
      simp only [if_pos hP]
      refine Finset.sum_congr rfl fun g' _ => ?_
      by_cases hI : k1 ≤ k - b ∧ k - f - k1 ≤ k - b
      · rw [if_pos hI, if_pos (hStops.2 hI)]
      · rw [if_neg hI, if_neg (fun h => hI (hStops.1 h))]
        ring
    · simp only [if_neg hP, mul_zero, Finset.sum_const_zero]
  · refine ⟨fun _ _ => 0, fun A B hA hB => ?_⟩
    simp only [zero_mul, Finset.sum_const_zero]
    split_ifs with h
    · exfalso
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hFK : Disjoint F (A ∪ B) := Finset.disjoint_union_right.2 ⟨h1, h2⟩
      have hcardK : (A ∪ B).card = k - f := by
        rw [Finset.card_union_of_disjoint h3, hA, hB]
        omega
      have hθM : k - b < (F ∪ (A ∪ B)).card := by
        rw [Finset.card_union_of_disjoint hFK, hF, hcardK]
        omega
      have hiff := (isD2_iff' hS.1 hθ1 hθM h3).1 h4
      have hcard := coreSet_card hS.1 hθM
      rw [hiff.1.1, hcardK] at hcard
      omega
    · rfl

end GwExponent.Algebra
