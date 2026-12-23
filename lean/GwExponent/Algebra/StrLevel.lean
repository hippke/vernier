-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrLevelM

/-!
# One-level identity, bilinear form; big-operand expansions (package `StrLevel`)

`level_pair`: the same `κ` as in `level_M` satisfies, for all nonempty `A, B`,
  `∑_t κ_t · [x^A] a_t · [x^B] b_t = [A ∩ B = ∅ ∧ sp (A ∪ B) = A] · [x^{A ∪ B}] p_g`.
The indicator is absorbed by the structure condition (every nonzero product term of nonempty sets has `sp (A ∪ B) = A`);
this replaces TREE's parse-tree bookkeeping ("the datum is a function of the index tuple", SPLIT Lemma 2.1).

Proof plan.
- `mulPair_absorb`: unfold `mulPair`; match on `C.gates[t]?`; `none`/`add`: value `0`; `mul a b`: both factors nonzero,
  apply `Structured`.
- `level_pair`: take `κ` from `level_M`. If `Disjoint A B ∧ sp (A ∪ B) = A`: `M := A ∪ B`, `|M| ≥ 2`
  (`Finset.card_union_of_disjoint`, nonempty), `sp M = A`, `M \ sp M = B` (`Finset.union_sdiff_cancel_left`). Otherwise
  every term vanishes by `mulPair_absorb` (`Finset.sum_eq_zero`).
- `mulPair_left_big`, `mulPair_right_big`, `mulPair_big2`: unfold, match; `sqOpd_big` for the big operand(s);
  `Finset.sum_mul`, `Finset.mul_sum`; for `g' ∈ range C.size \ range t` the `if g' < t` is `0` (`Finset.sum_subset`,
  `t < C.size` from `List.getElem?_eq_some_iff`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A product gate sits at a position `t < C.size` (from `C.gates[t]? = some _`). -/
private theorem lt_size_of_getElem? {C : Circuit ι} {t : ℕ} {x : Gate ι} (h : C.gates[t]? = some x) :
    t < C.size := by
  obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.mp h
  exact h1

/-- A sum over `range n` whose terms vanish from index `t` on equals the sum over `range t` (`t ≤ n`). -/
private theorem sum_range_eq_of_zero {β : Type*} [AddCommMonoid β] {n t : ℕ} (htn : t ≤ n) {f : ℕ → β}
    (hf : ∀ x, t ≤ x → f x = 0) : ∑ x ∈ range n, f x = ∑ x ∈ range t, f x :=
  (Finset.sum_subset (Finset.range_subset_range.2 htn) (fun x _ hx => hf x (by simpa using hx))).symm

/-- The two operands of a product gate at a pair of nonzero letter sets: the factor values are nonzero. -/
theorem mulPair_absorb {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {t : ℕ}
    {A B : Finset ι} (hA : A.Nonempty) (hB : B.Nonempty) (h : mulPair C t A B ≠ 0) :
    Disjoint A B ∧ sp (A ∪ B) = A := by
  cases hg : C.gates[t]? with
  | none => simp [mulPair, hg] at h
  | some gt =>
    cases gt with
    | add a b => simp [mulPair, hg] at h
    | mul a b =>
      simp only [mulPair, hg] at h
      exact hS.2 t a b hg A B hA hB (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)

theorem level_pair {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) (g : ℕ) :
    ∃ κ : ℕ → ℝ, (∀ M : Finset ι, 2 ≤ M.card →
        sqVal C g M = ∑ t ∈ range C.size, κ t * mulPair C t (sp M) (M \ sp M)) ∧
      ∀ A B : Finset ι, A.Nonempty → B.Nonempty →
        ∑ t ∈ range C.size, κ t * mulPair C t A B =
          if Disjoint A B ∧ sp (A ∪ B) = A then sqVal C g (A ∪ B) else 0 := by
  obtain ⟨κ, hκ⟩ := level_M hS g
  refine ⟨κ, fun M hM => hκ M hM, fun A B hA hB => ?_⟩
  split_ifs with hc
  · obtain ⟨hdisj, hsp⟩ := hc
    have hcard : 2 ≤ (A ∪ B).card := by
      rw [Finset.card_union_of_disjoint hdisj]
      have := hA.card_pos
      have := hB.card_pos
      omega
    have hdiff : (A ∪ B) \ sp (A ∪ B) = B := by
      rw [hsp, Finset.union_sdiff_cancel_left hdisj]
    rw [hκ (A ∪ B) hcard, hdiff, hsp]
  · apply Finset.sum_eq_zero
    intro t _
    by_cases h0 : mulPair C t A B = 0
    · rw [h0, mul_zero]
    · exact absurd (mulPair_absorb hS hA hB h0) hc

theorem mulPair_left_big (C : Circuit ι) (t : ℕ) {T : Finset ι} (hT : 2 ≤ T.card) (S : Finset ι) :
    mulPair C t T S = ∑ g' ∈ range C.size, lamL C t g' S * sqVal C g' T := by
  cases hg : C.gates[t]? with
  | none => simp [mulPair, lamL, hg]
  | some gt =>
    cases gt with
    | add a b => simp [mulPair, lamL, hg]
    | mul a b =>
      have ht : t < C.size := lt_size_of_getElem? hg
      simp only [mulPair, lamL, hg]
      rw [sqOpd_big C t a hT, Finset.sum_mul]
      rw [sum_range_eq_of_zero ht.le (f := fun g' => (if g' < t then opdG a g' * sqOpd C t b S else 0) * sqVal C g' T)
        (fun x hx => by simp [not_lt.2 hx])]
      exact Finset.sum_congr rfl fun g' hg' => by
        simp only [Finset.mem_range.1 hg', ↓reduceIte]
        ring

theorem mulPair_right_big (C : Circuit ι) (t : ℕ) {T : Finset ι} (hT : 2 ≤ T.card) (S : Finset ι) :
    mulPair C t S T = ∑ g' ∈ range C.size, lamR C t g' S * sqVal C g' T := by
  cases hg : C.gates[t]? with
  | none => simp [mulPair, lamR, hg]
  | some gt =>
    cases gt with
    | add a b => simp [mulPair, lamR, hg]
    | mul a b =>
      have ht : t < C.size := lt_size_of_getElem? hg
      simp only [mulPair, lamR, hg]
      rw [sqOpd_big C t b hT, Finset.mul_sum]
      rw [sum_range_eq_of_zero ht.le (f := fun g' => (if g' < t then sqOpd C t a S * opdG b g' else 0) * sqVal C g' T)
        (fun x hx => by simp [not_lt.2 hx])]
      exact Finset.sum_congr rfl fun g' hg' => by
        simp only [Finset.mem_range.1 hg', ↓reduceIte]
        ring

theorem mulPair_big2 (C : Circuit ι) (t : ℕ) {A B : Finset ι} (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    mulPair C t A B = ∑ g1 ∈ range C.size, ∑ g2 ∈ range C.size, mu2 C t g1 g2 * sqVal C g1 A * sqVal C g2 B := by
  cases hg : C.gates[t]? with
  | none => simp [mulPair, mu2, hg]
  | some gt =>
    cases gt with
    | add a b => simp [mulPair, mu2, hg]
    | mul a b =>
      have ht : t < C.size := lt_size_of_getElem? hg
      have hL : mulPair C t A B = sqOpd C t a A * sqOpd C t b B := by simp [mulPair, hg]
      rw [hL, sqOpd_big C t a hA, sqOpd_big C t b hB, Finset.sum_mul_sum]
      rw [sum_range_eq_of_zero ht.le (f := fun g1 => ∑ g2 ∈ range C.size, mu2 C t g1 g2 * sqVal C g1 A * sqVal C g2 B)
        (fun x hx => by simp [mu2, hg, not_lt.2 hx])]
      refine Finset.sum_congr rfl fun g1 hg1 => ?_
      rw [sum_range_eq_of_zero ht.le (f := fun g2 => mu2 C t g1 g2 * sqVal C g1 A * sqVal C g2 B)
        (fun x hx => by simp [mu2, hg, not_lt.2 hx])]
      refine Finset.sum_congr rfl fun g2 hg2 => ?_
      simp [mu2, hg, Finset.mem_range.1 hg1, Finset.mem_range.1 hg2]
      ring

end GwExponent.Algebra
