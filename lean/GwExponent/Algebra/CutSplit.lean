-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# Flattening across a cut (package `CutSplit`)

`tEval T y = ∑_{a,b} flat A T a b · (∏_{c ∈ A} y (a c)) · (∏_{c ∉ A} y (b c))`, `‖T‖² = ∑_{a,b} flat² `,
a `CutRankLE` decomposition gives a matrix factorisation of `flat A T`, and the flattening of a
set-multilinear tensor is supported on (side section) × (side section).
Source: LOWER.md Lemma 3.1 (the SVD is taken of the flattening), CANCEL.md sect. 1 (`rk_κ`).

Proof plan.
1. `card_sideA`: `Fintype.card_coe`/`Fintype.card_subtype` (`A.card`). `card_sideB`:
   `Fintype.card_subtype_compl` and `Finset.card_compl`, or `Fintype.card_subtype` with
   `Finset.filter_not`, `Finset.card_compl`.
2. `tEval_eq_flat`, `tNormSq_eq_flat`: reindex `∑_w` along `splitW A` (`Equiv.sum_comp (splitW A).symm`),
   then `Fintype.sum_prod_type`. For the product use `Fintype.prod_subtype_mul_prod_subtype
   (fun c => c ∈ A)` and that `(splitW A).symm (a, b) c = a ⟨c, h⟩` for `c ∈ A` and `= b ⟨c, h⟩` else
   (`Equiv.piEquivPiSubtypeProd_symm_apply`, `dif_pos`/`dif_neg`).
3. `flat_of_cutRank`: from `hR` get `u, v`. If `SideB A → ι` is empty or `SideA A → ι` is empty the claim is
   vacuous (take `0`). Otherwise fix `a₀ : SideA A → ι`, `b₀ : SideB A → ι` (`Classical.arbitrary`) and put
   `u' r a := u r ((splitW A).symm (a, b₀))`, `v' r b := v r ((splitW A).symm (a₀, b))`. `RowsDep A (u r)`
   gives `u r ((splitW A).symm (a, b)) = u' r a` (the two words agree on `A`), likewise for `v`.
4. `flat_setML`: if one side is not a section, the glued word is not a section (`IsSection` fails at the
   offending row), so `hT` gives `0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- On a row `c ∈ A`, the word `(splitW A).symm (a, b)` reads the side-A value `a`. -/
private theorem splitW_symm_of_mem (A : Finset κ) (a : SideA A → ι) (b : SideB A → ι) (c : κ)
    (hc : c ∈ A) : (splitW A).symm (a, b) c = a ⟨c, hc⟩ := by
  simp [splitW, hc]

/-- On a row `c ∉ A`, the word `(splitW A).symm (a, b)` reads the side-B value `b`. -/
private theorem splitW_symm_of_not_mem (A : Finset κ) (a : SideA A → ι) (b : SideB A → ι) (c : κ)
    (hc : c ∉ A) : (splitW A).symm (a, b) c = b ⟨c, hc⟩ := by
  simp [splitW, hc]

/-- The product of `y` over the rows of a word splits into the two sides of the cut. -/
private theorem prod_splitW_symm (A : Finset κ) (y : ι → ℝ) (a : SideA A → ι) (b : SideB A → ι) :
    ∏ c, y ((splitW A).symm (a, b) c) = (∏ c : SideA A, y (a c)) * ∏ c : SideB A, y (b c) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun c => c ∈ A)
    (fun c => y ((splitW A).symm (a, b) c))]
  congr 1
  · exact Finset.prod_congr (by congr 1; exact Subsingleton.elim _ _) fun c _ =>
      congrArg y (splitW_symm_of_mem A a b c.1 c.2)
  · exact Finset.prod_congr (by congr 1) fun c _ =>
      congrArg y (splitW_symm_of_not_mem A a b c.1 c.2)

theorem card_sideA (A : Finset κ) : Fintype.card (SideA A) = A.card := by
  exact Fintype.card_coe A

theorem card_sideB (A : Finset κ) : Fintype.card (SideB A) = Aᶜ.card := by
  rw [Fintype.card_subtype]
  congr 1
  ext c
  simp

theorem tEval_eq_flat (A : Finset κ) (T : (κ → ι) → ℝ) (y : ι → ℝ) :
    tEval T y = ∑ a : SideA A → ι, ∑ b : SideB A → ι,
      flat A T a b * (∏ c, y (a c)) * (∏ c, y (b c)) := by
  unfold tEval
  rw [← Equiv.sum_comp (splitW A).symm (fun w => T w * ∏ c, y (w c)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [prod_splitW_symm A y a b]
  unfold flat
  ring

theorem tNormSq_eq_flat (A : Finset κ) (T : (κ → ι) → ℝ) :
    tNormSq T = ∑ a : SideA A → ι, ∑ b : SideB A → ι, flat A T a b ^ 2 := by
  unfold tNormSq
  rw [← Equiv.sum_comp (splitW A).symm (fun w => T w ^ 2), Fintype.sum_prod_type]
  rfl

theorem flat_of_cutRank (A : Finset κ) {R : ℕ} {T : (κ → ι) → ℝ} (hR : CutRankLE A R T) :
    ∃ u : Fin R → (SideA A → ι) → ℝ, ∃ v : Fin R → (SideB A → ι) → ℝ,
      ∀ a b, flat A T a b = ∑ r, u r a * v r b := by
  obtain ⟨u, v, hu, hv, hT⟩ := hR
  rcases isEmpty_or_nonempty (SideA A → ι) with hA | hA
  · exact ⟨0, 0, fun a _ => isEmptyElim a⟩
  rcases isEmpty_or_nonempty (SideB A → ι) with hB | hB
  · exact ⟨0, 0, fun _ b => isEmptyElim b⟩
  obtain ⟨a₀⟩ := hA
  obtain ⟨b₀⟩ := hB
  refine ⟨fun r a => u r ((splitW A).symm (a, b₀)), fun r b => v r ((splitW A).symm (a₀, b)),
    fun a b => ?_⟩
  rw [flat, hT]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e1 : u r ((splitW A).symm (a, b)) = u r ((splitW A).symm (a, b₀)) :=
    hu r _ _ fun c hc => by rw [splitW_symm_of_mem A a b c hc, splitW_symm_of_mem A a b₀ c hc]
  have e2 : v r ((splitW A).symm (a, b)) = v r ((splitW A).symm (a₀, b)) :=
    hv r _ _ fun c hc => by
      rw [splitW_symm_of_not_mem A a b c (Finset.mem_compl.mp hc),
        splitW_symm_of_not_mem A a₀ b c (Finset.mem_compl.mp hc)]
  rw [e1, e2]

theorem flat_setML (A : Finset κ) {χ : ι → κ} {T : (κ → ι) → ℝ} (hT : SetML χ T)
    (a : SideA A → ι) (b : SideB A → ι) (hab : flat A T a b ≠ 0) :
    IsSecOn χ Subtype.val a ∧ IsSecOn χ Subtype.val b := by
  have hsec : IsSection χ ((splitW A).symm (a, b)) := by
    by_contra h
    apply hab
    unfold flat
    exact hT _ h
  constructor
  · intro x
    have := hsec x.1
    rw [splitW_symm_of_mem A a b x.1 x.2] at this
    exact this
  · intro x
    have := hsec x.1
    rw [splitW_symm_of_not_mem A a b x.1 x.2] at this
    exact this

end GwExponent.Algebra
