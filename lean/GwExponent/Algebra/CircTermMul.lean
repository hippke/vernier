-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircTermSupp
import GwExponent.Algebra.CircSpan

/-!
# Term semantics: one product step stays in the span (package `CircTermMul`)

hamilton Lemma 3.3: "Group the trees by their stopping gate. Any parse below that gate fits each context in the
group ... The other factors in the context use the complementary rows. Summing the group thus gives one product
across its cut." One step of this, abstractly: if the two factors `p, q` of a product have the operand
properties of `CircTermOpd`, then every term of `tmul p q` lies in `InSpan U k A`.

Proof plan. Unfold `tmul`. If `¬ Large j I` the term is `0` (`inSpan_congr` of `inSpan_zero`). Otherwise
`inSpan_sum` over `I₁ ∈ I.powerset` (`Finset.mem_powerset`); in each summand `split_ifs`.
* Left branch (`|I \ I₁| ≤ |I₁|`), unfold `stopPart`:
  - `Large j I₁`: if `A ⊆ I₁`, `inSpan_mul_right` with `hp2 I₁ A`, `G = q.1 (I \ I₁)` (`hqr`), `B = I \ I₁`,
    `Disjoint A (I \ I₁)` (`Finset.disjoint_sdiff` after `A ⊆ I₁`). If `¬ A ⊆ I₁`, `hps` gives `p.2 I₁ A = 0`,
    the summand is `0`.
  - `¬ Large j I₁`, `A = I₁`: `2 ≤ I₁.card` (`omega` from `2j < 3|I|`, `|I| = |I₁| + |I \ I₁|`
    (`Finset.card_sdiff_add_card_eq_card`), `|I \ I₁| ≤ |I₁|`, `3 ≤ j`). By `hp1`: `p.1 I₁ = 0` (summand `0`) or
    `p.1 I₁ = U k' I₁` with `k' < k`: `inSpan_atom` with `G = q.1 (I \ I₁)`, `RowsDep I₁ᶜ` by `rowsDep_mono`
    (`I \ I₁ ⊆ I₁ᶜ`).
  - `¬ Large j I₁`, `A ≠ I₁`: summand `0`.
* Right branch (`|I₁| < |I \ I₁|`): the same with the roles swapped (`inSpan_mul_left`, `inSpan_atom` then
  `inSpan_congr` with `mul_comm`); `A ⊆ I \ I₁` gives `Disjoint A I₁`; `2 ≤ (I \ I₁).card` by `omega`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- Cardinality in the left branch: if `|I \ I1| ≤ |I1|`, `I1 ⊆ I`, `I` is large and `I1` is not, then `|I1| ≥ 2`. -/
private theorem card_two_left {j : ℕ} (hj : 3 ≤ j) {I I1 : Finset (Fin j)} (hsub : I1 ⊆ I)
    (hI : Large j I) (hle : (I \ I1).card ≤ I1.card) : 2 ≤ I1.card := by
  have h := Finset.card_sdiff_add_card_eq_card hsub
  unfold Large at hI
  omega

/-- Cardinality in the right branch: if `|I1| < |I \ I1|` and `I` is large, then `|I \ I1| ≥ 2`. -/
private theorem card_two_right {j : ℕ} (hj : 3 ≤ j) {I I1 : Finset (Fin j)} (hsub : I1 ⊆ I)
    (hI : Large j I) (hlt : I1.card < (I \ I1).card) : 2 ≤ (I \ I1).card := by
  have h := Finset.card_sdiff_add_card_eq_card hsub
  unfold Large at hI
  omega

/-- One summand of the product: for `I1 ⊆ I` with `I` large, the summand selected by the
branch condition lies in `InSpan U k A`. -/
private theorem inSpan_summand {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ} (hj : 3 ≤ j)
    (U : ℕ → Finset (Fin j) → (Fin j → ι) → ℝ) (k : ℕ) (p q : TVal ι j)
    (hp1 : ∀ I1 : Finset (Fin j), 2 ≤ I1.card → p.1 I1 = 0 ∨ ∃ k' < k, p.1 I1 = U k' I1)
    (hq1 : ∀ I1 : Finset (Fin j), 2 ≤ I1.card → q.1 I1 = 0 ∨ ∃ k' < k, q.1 I1 = U k' I1)
    (hpr : ∀ I, RowsDep I (p.1 I)) (hqr : ∀ I, RowsDep I (q.1 I))
    (hps : ∀ I A, ¬ (Large j I ∧ A ⊆ I ∧ Balanced A) → p.2 I A = 0)
    (hqs : ∀ I A, ¬ (Large j I ∧ A ⊆ I ∧ Balanced A) → q.2 I A = 0)
    (hp2 : ∀ I A, InSpan U k A (p.2 I A)) (hq2 : ∀ I A, InSpan U k A (q.2 I A))
    (A I I1 : Finset (Fin j)) (hsub : I1 ⊆ I) (hI : Large j I) :
    InSpan U k A (fun w => if (I \ I1).card ≤ I1.card then stopPart p I1 A w * q.1 (I \ I1) w
      else p.1 I1 w * stopPart q (I \ I1) A w) := by
  by_cases hle : (I \ I1).card ≤ I1.card
  · -- left branch: the stopping gate is taken from `p`
    simp only [hle, ite_true]
    by_cases hL1 : Large j I1
    · simp only [stopPart, hL1, ite_true]
      by_cases hA : A ⊆ I1
      · exact inSpan_mul_right U (hp2 I1 A) (hqr (I \ I1))
          (Finset.disjoint_of_subset_left hA Finset.disjoint_sdiff)
      · refine inSpan_congr U (inSpan_zero U k A) (fun w => ?_)
        simp [hps I1 A (fun h => hA h.2.1)]
    · simp only [stopPart, hL1, ite_false]
      by_cases hAI : A = I1
      · simp only [hAI, ite_true]
        have h2 := card_two_left hj hsub hI hle
        rcases hp1 I1 h2 with h0 | ⟨k', hk', heq⟩
        · rw [h0]
          exact inSpan_congr U (inSpan_zero U k I1) (fun w => by simp)
        · rw [heq]
          have hsubJ : I \ I1 ⊆ I1ᶜ := fun x hx => Finset.mem_compl.mpr (fun h1 => (Finset.mem_sdiff.mp hx).2 h1)
          exact inSpan_atom U hk' (rowsDep_mono hsubJ (hqr (I \ I1)))
      · refine inSpan_congr U (inSpan_zero U k A) (fun w => ?_)
        simp [hAI]
  · -- right branch: the stopping gate is taken from `q`
    simp only [hle, ite_false]
    by_cases hLJ : Large j (I \ I1)
    · simp only [stopPart, hLJ, ite_true]
      by_cases hA : A ⊆ I \ I1
      · exact inSpan_mul_left U (hq2 (I \ I1) A) (hpr I1)
          (Finset.disjoint_of_subset_left hA Finset.sdiff_disjoint)
      · refine inSpan_congr U (inSpan_zero U k A) (fun w => ?_)
        simp [hqs (I \ I1) A (fun h => hA h.2.1)]
    · simp only [stopPart, hLJ, ite_false]
      by_cases hAJ : A = I \ I1
      · simp only [hAJ, ite_true]
        have h2 := card_two_right hj hsub hI (not_le.mp hle)
        have hsubI : I1 ⊆ (I \ I1)ᶜ := fun x hx => Finset.mem_compl.mpr (fun h1 => (Finset.mem_sdiff.mp h1).2 hx)
        have hG := rowsDep_mono hsubI (hpr I1)
        rcases hq1 (I \ I1) h2 with h0 | ⟨k', hk', heq⟩
        · rw [h0]
          exact inSpan_congr U (inSpan_zero U k (I \ I1)) (fun w => by simp)
        · rw [heq]
          exact inSpan_congr U (inSpan_atom U hk' hG) (fun w => mul_comm _ _)
      · refine inSpan_congr U (inSpan_zero U k A) (fun w => ?_)
        simp [hAJ]

theorem inSpan_tmul (hj : 3 ≤ j) (U : ℕ → Finset (Fin j) → (Fin j → ι) → ℝ) (k : ℕ) (p q : TVal ι j)
    (hp1 : ∀ I1 : Finset (Fin j), 2 ≤ I1.card → p.1 I1 = 0 ∨ ∃ k' < k, p.1 I1 = U k' I1)
    (hq1 : ∀ I1 : Finset (Fin j), 2 ≤ I1.card → q.1 I1 = 0 ∨ ∃ k' < k, q.1 I1 = U k' I1)
    (hpr : ∀ I, RowsDep I (p.1 I)) (hqr : ∀ I, RowsDep I (q.1 I))
    (hps : ∀ I A, ¬ (Large j I ∧ A ⊆ I ∧ Balanced A) → p.2 I A = 0)
    (hqs : ∀ I A, ¬ (Large j I ∧ A ⊆ I ∧ Balanced A) → q.2 I A = 0)
    (hp2 : ∀ I A, InSpan U k A (p.2 I A)) (hq2 : ∀ I A, InSpan U k A (q.2 I A))
    (I A : Finset (Fin j)) : InSpan U k A ((tmul p q).2 I A) := by
  by_cases hL : Large j I
  · have hfun : (tmul p q).2 I A = fun w => ∑ I1 ∈ I.powerset,
        (if (I \ I1).card ≤ I1.card then stopPart p I1 A w * q.1 (I \ I1) w
          else p.1 I1 w * stopPart q (I \ I1) A w) := by
      funext w
      simp only [tmul, hL, ite_true]
    rw [hfun]
    exact inSpan_sum U I.powerset (fun I1 w => if (I \ I1).card ≤ I1.card
        then stopPart p I1 A w * q.1 (I \ I1) w else p.1 I1 w * stopPart q (I \ I1) A w)
      (fun I1 hI1 => inSpan_summand hj U k p q hp1 hq1 hpr hqr hps hqs hp2 hq2 A I I1
        (Finset.mem_powerset.mp hI1) hL)
  · have hfun : (tmul p q).2 I A = fun _ => 0 := by
      funext w
      simp only [tmul, hL, ite_false]
    rw [hfun]
    exact inSpan_zero U k A

end GwExponent.Algebra
