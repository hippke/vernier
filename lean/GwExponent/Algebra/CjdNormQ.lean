-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CjdDefs

/-!
# Cjd: the extractions of `Q` do not increase its norm (CONJD Thm C, "first factor")

Statement (`cjd_normQ`): for `Wn` of sizes `≤ j`,
`∑_{k ∈ Wn} ∑_{D : |D| = j-k} ‖cjdExt D Q‖² ≤ ‖Q‖²` (`‖g‖² = g ⬝ᵥ g = ∑_M g M ^ 2`).

Proof plan (about 90 lines).
* The filters `|D| = j - k` for distinct `k ∈ Wn` are disjoint (`k ≤ j`, `omega`): the double sum is a sum over the
  `D` in `Wn.biUnion (fun k => filter (|D| = j-k))` (`Finset.sum_biUnion`), `≤ ∑_{all D}` (nonnegative terms,
  `Finset.sum_le_sum_of_subset_of_nonneg`, `dotProduct_self_star_nonneg`/`mul_self_nonneg`).
* `∑_D ∑_α (if cond α D then Q(α ∪ D) else 0)^2 = ∑_{p ∈ S} Q(p.1 ∪ p.2)^2` with
  `S = (univ ×ˢ univ).filter (cond)` (`Finset.sum_product`, `Finset.sum_filter`, `ite_pow`, `sq` of `0`).
* `p ↦ p.1 ∪ p.2` is injective on `S`: `p.1 = cr(p.1 ∪ p.2)` (third conjunct) and `p.2 = (p.1 ∪ p.2) \ p.1`
  (disjointness, `Finset.union_sdiff_cancel_left`). `Finset.sum_image` then
  `Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)` (`sq_nonneg`).
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- A dot product of a vector with itself is nonnegative. -/
private theorem cjd_dot_self_nonneg (v : Finset (DLet j) → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

/-- The sum of the squared norms of the extractions over all `D` is at most `‖Q‖²`:
each monomial `M` of `Q` is counted once, at its split `(α, D)` with `α = cr M`, `D = M \ α`. -/
private theorem cjd_sum_dot_le (nx : Finset (DLet j) → Finset (DLet j)) (κ : ℕ)
    (Q : Finset (DLet j) → ℝ) :
    ∑ D : Finset (DLet j), cjdExt nx κ D Q ⬝ᵥ cjdExt nx κ D Q ≤ ∑ M : Finset (DLet j), Q M ^ 2 := by
  classical
  -- each term of the double sum is `Q (α ∪ D) ^ 2` on the split condition, `0` otherwise
  have hterm : ∀ D α : Finset (DLet j), cjdExt nx κ D Q α * cjdExt nx κ D Q α =
      if Disjoint α D ∧ (α ∪ D).card = j ∧ cjdCr nx κ (α ∪ D) = α then Q (α ∪ D) ^ 2 else 0 := by
    intro D α
    unfold cjdExt
    split_ifs <;> simp [sq]
  have hexp : ∑ D : Finset (DLet j), cjdExt nx κ D Q ⬝ᵥ cjdExt nx κ D Q
      = ∑ p : Finset (DLet j) × Finset (DLet j),
          if Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).card = j ∧ cjdCr nx κ (p.1 ∪ p.2) = p.1
          then Q (p.1 ∪ p.2) ^ 2 else 0 := by
    have h1 : ∑ D : Finset (DLet j), cjdExt nx κ D Q ⬝ᵥ cjdExt nx κ D Q
        = ∑ D : Finset (DLet j), ∑ α : Finset (DLet j),
            if Disjoint α D ∧ (α ∪ D).card = j ∧ cjdCr nx κ (α ∪ D) = α then Q (α ∪ D) ^ 2 else 0 :=
      Finset.sum_congr rfl (fun D _ => by
        unfold dotProduct
        exact Finset.sum_congr rfl (fun α _ => hterm D α))
    rw [h1, Finset.sum_comm, Fintype.sum_prod_type]
  -- the split conditions select a set `T` of pairs on which `p ↦ p.1 ∪ p.2` is injective
  have hinj : Set.InjOn (fun p : Finset (DLet j) × Finset (DLet j) => p.1 ∪ p.2)
      ↑(univ.filter (fun p : Finset (DLet j) × Finset (DLet j) =>
          Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).card = j ∧ cjdCr nx κ (p.1 ∪ p.2) = p.1)) := by
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hc
    simp only at hab
    have h1 : a = c := by
      have e1 := ha.2.2
      have e2 := hc.2.2
      rw [hab] at e1
      exact e1.symm.trans e2
    have h2 : b = d := by
      rw [← Finset.union_sdiff_cancel_left ha.1, ← Finset.union_sdiff_cancel_left hc.1, hab, h1]
    rw [h1, h2]
  rw [hexp, ← Finset.sum_filter]
  -- the image of the split set under `p ↦ p.1 ∪ p.2` reindexes the sum (injectivity)
  have himg : ∑ p ∈ univ.filter (fun p : Finset (DLet j) × Finset (DLet j) =>
          Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).card = j ∧ cjdCr nx κ (p.1 ∪ p.2) = p.1), Q (p.1 ∪ p.2) ^ 2
      = ∑ M ∈ (univ.filter (fun p : Finset (DLet j) × Finset (DLet j) =>
          Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).card = j ∧ cjdCr nx κ (p.1 ∪ p.2) = p.1)).image
            (fun p => p.1 ∪ p.2), Q M ^ 2 :=
    (Finset.sum_image (f := fun M => Q M ^ 2) hinj).symm
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem cjd_normQ (nx : Finset (DLet j) → Finset (DLet j)) (κ : ℕ)
    (Wn : Finset ℕ) (hWj : ∀ k ∈ Wn, k ≤ j) (Q : Finset (DLet j) → ℝ) :
    ∑ k ∈ Wn, ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k),
        cjdExt nx κ D Q ⬝ᵥ cjdExt nx κ D Q
      ≤ ∑ M : Finset (DLet j), Q M ^ 2 := by
  classical
  -- the level sets `{D : |D| = j - k}` are pairwise disjoint for distinct `k ≤ j`
  have hdisj : (Wn : Set ℕ).PairwiseDisjoint
      (fun k => univ.filter (fun D : Finset (DLet j) => D.card = j - k)) := by
    intro k hk k' hk' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro D hD hD'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD hD'
    have hk1 := hWj k (Finset.mem_coe.mp hk)
    have hk2 := hWj k' (Finset.mem_coe.mp hk')
    omega
  have hle : ∑ D ∈ Wn.biUnion (fun k => univ.filter (fun D : Finset (DLet j) => D.card = j - k)),
      cjdExt nx κ D Q ⬝ᵥ cjdExt nx κ D Q
      ≤ ∑ D : Finset (DLet j), cjdExt nx κ D Q ⬝ᵥ cjdExt nx κ D Q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun D _ _ => cjd_dot_self_nonneg (cjdExt nx κ D Q))
  exact (le_of_eq (Finset.sum_biUnion hdisj).symm).trans (hle.trans (cjd_sum_dot_le nx κ Q))

end GwExponent.Algebra
