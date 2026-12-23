-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# The pairing identity behind Lemma A (package `CutPairId`)

For finite sets `U, U'` with `I = U ∩ U'`:
`∑_{W ⊆ I} ∏_{l ∈ W}(1 - y_l²) · y^{U \ W} · y^{U' \ W} = y^{U Δ U'}`.
Source: CANCEL.md Lemma A (the `P_μ`-orthogonality of `∏_{l ∈ S}(X_l - μ_l)` in coordinates).

Proof plan.
1. For `W ⊆ I`: `y^{U \ W} y^{U' \ W} = y^{U Δ U'} · ∏_{l ∈ I \ W} y_l²`
   (`U \ W = (U \ U') ∪ (I \ W)` disjointly, same for `U'`; `Finset.prod_union`, `Finset.prod_mul_distrib`,
   `sq`).
2. Factor out `y^{U Δ U'}` (`Finset.mul_sum`) and use `Finset.prod_add`:
   `∏_{l ∈ I} ((1 - y_l²) + y_l²) = ∑_{W ⊆ I} ∏_{W} (1 - y²) ∏_{I \ W} y²`, and the left side is `1`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [DecidableEq ι]

/-- For `W ⊆ A ∩ B`, `A \ W` splits as `(A \ B) ∪ ((A ∩ B) \ W)`. -/
private lemma sdiff_split_helper (A B W : Finset ι) (hW : W ⊆ A ∩ B) :
    A \ W = (A \ B) ∪ ((A ∩ B) \ W) := by
  ext x
  simp only [mem_sdiff, mem_union, mem_inter]
  constructor
  · rintro ⟨ha, hw⟩
    by_cases hb : x ∈ B
    · exact Or.inr ⟨⟨ha, hb⟩, hw⟩
    · exact Or.inl ⟨ha, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨⟨ha, _⟩, hw⟩)
    · exact ⟨ha, fun hw => hb (mem_inter.1 (hW hw)).2⟩
    · exact ⟨ha, hw⟩

/-- The two parts of `sdiff_split_helper` are disjoint. -/
private lemma disjoint_sdiff_inter_helper (A B W : Finset ι) :
    Disjoint (A \ B) ((A ∩ B) \ W) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [mem_sdiff, mem_inter] at hx hx'
  exact hx.2 hx'.1.2

/-- The two differences `U \ U'` and `U' \ U` are disjoint. -/
private lemma disjoint_sdiff_sdiff_helper (U U' : Finset ι) :
    Disjoint (U \ U') (U' \ U) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [mem_sdiff] at hx hx'
  exact hx.2 hx'.1

/-- For `W ⊆ U ∩ U'`, the product of `y` over `U \ W` times the product over `U' \ W` equals
`y^{U Δ U'}` times `∏_{l ∈ (U ∩ U') \ W} y_l²`. -/
private lemma pair_term_helper (U U' W : Finset ι) (y : ι → ℝ) (hW : W ⊆ U ∩ U') :
    (∏ i ∈ U \ W, y i) * (∏ i ∈ U' \ W, y i) =
      (∏ i ∈ symmDiff U U', y i) * ∏ l ∈ (U ∩ U') \ W, y l ^ 2 := by
  have hU : U \ W = (U \ U') ∪ ((U ∩ U') \ W) := sdiff_split_helper U U' W hW
  have hU' : U' \ W = (U' \ U) ∪ ((U' ∩ U) \ W) :=
    sdiff_split_helper U' U W (by rw [inter_comm]; exact hW)
  rw [hU, hU', prod_union (disjoint_sdiff_inter_helper U U' W),
    prod_union (disjoint_sdiff_inter_helper U' U W), Finset.symmDiff_def,
    prod_union (disjoint_sdiff_sdiff_helper U U'), inter_comm U' U]
  simp only [sq, prod_mul_distrib]
  ring

/-- The sum over the powerset of `I` of `∏_{W}(1 - y²) ∏_{I \ W} y²` equals `1`. -/
private lemma sum_powerset_helper (I : Finset ι) (y : ι → ℝ) :
    ∑ W ∈ I.powerset, (∏ l ∈ W, (1 - y l ^ 2)) * ∏ l ∈ I \ W, y l ^ 2 = 1 := by
  have h := prod_add (fun l => 1 - y l ^ 2) (fun l => y l ^ 2) I
  simp only [sub_add_cancel, prod_const_one] at h
  exact h.symm

theorem pair_identity (U U' : Finset ι) (y : ι → ℝ) :
    ∑ W ∈ (U ∩ U').powerset,
        (∏ l ∈ W, (1 - y l ^ 2)) * (∏ i ∈ U \ W, y i) * (∏ i ∈ U' \ W, y i) =
      ∏ i ∈ symmDiff U U', y i := by
  have hterm : ∀ W ∈ (U ∩ U').powerset,
      (∏ l ∈ W, (1 - y l ^ 2)) * (∏ i ∈ U \ W, y i) * (∏ i ∈ U' \ W, y i) =
        (∏ i ∈ symmDiff U U', y i) *
          ((∏ l ∈ W, (1 - y l ^ 2)) * ∏ l ∈ (U ∩ U') \ W, y l ^ 2) := by
    intro W hW
    rw [mul_assoc, pair_term_helper U U' W y (mem_powerset.mp hW)]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_powerset_helper (U ∩ U') y, mul_one]

end GwExponent.Algebra
