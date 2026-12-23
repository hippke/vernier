-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineDefs
import GwExponent.Algebra.CircPolyHom

/-!
# Polarised components are coefficients of the substituted polynomial (package `SpinePolHom`)

`(polI j).run C = polMap j (toPoly C)`: the polarised component semantics computes, at the row set `I` and word `w`,
the coefficient of `∏_{k ∈ I} x_{(w k, k)}` in `p(∑_k x_{·,k})`, `p = toPoly C` (MLS sect. 2, definition of `P_j`).

Proof plan. `Interp.run_map polyI (polI j) (polMap j)` (CircInterp) with five obligations:
* add: `map_add` (`MvPolynomial.aeval` is an algebra hom), `MvPolynomial.coeff_add`;
* mul: `map_mul`, then `coeff_sqMono_mul` (CircPolyHom) on `ι × Fin j`; the subsets `T` of
  `I.image e` (`e k = (w k, k)`, injective) are exactly the images `I1.image e` of the subsets `I1 ⊆ I`
  (`Finset.powerset_image`/`Finset.sum_image` with `Finset.image_injective`-type lemma), and
  `I.image e \ I1.image e = (I \ I1).image e` (`Finset.image_sdiff` with injectivity);
* var: `MvPolynomial.aeval_X`, `polSub`, `MvPolynomial.coeff_sum`, `coeff_sqMono_X`: the sum over `k'` of
  `[I.image e = {(i, k')}]` is `[∃ k, I = {k} ∧ w k = i]` (`Finset.image_eq_singleton_iff`-type argument);
* const: `MvPolynomial.aeval_C`, `MvPolynomial.algebraMap_eq`, `coeff_sqMono_C`, `Finset.image_eq_empty`;
* zero: `map_zero`, `MvPolynomial.coeff_zero`.
`polI_val_eq` is the same with `Interp.val_map`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row map `k ↦ (w k, k)` is injective: each row carries its own copy of the letter. -/
private theorem rowMap_injective (j : ℕ) (w : Fin j → ι) : Function.Injective (fun k : Fin j => (w k, k)) := by
  intro a b h
  exact (Prod.ext_iff.mp h).2

/-- Polarised components vanish on the zero polynomial. -/
private theorem polMap_zero (j : ℕ) : polMap j (0 : MvPolynomial ι ℝ) = fun _ _ => 0 := by
  funext I w
  unfold polMap
  simp

/-- Sum over the copies of a letter in the rows: the indicator of `I.image e = {(i, k)}`, summed over `k`,
equals the polarised input `polVar i I w`. -/
private theorem sum_indicator_eq_polVar (j : ℕ) (i : ι) (I : Finset (Fin j)) (w : Fin j → ι) :
    ∑ k : Fin j, (if I.image (fun k => (w k, k)) = {(i, k)} then (1 : ℝ) else 0) = polVar i I w := by
  unfold polVar
  by_cases h : ∃ k, I = {k} ∧ w k = i
  · obtain ⟨k, rfl, hk⟩ := h
    have hex : ∃ k', ({k} : Finset (Fin j)) = {k'} ∧ w k' = i := ⟨k, rfl, hk⟩
    rw [if_pos hex, Finset.sum_eq_single k]
    · simp [hk]
    · intro k' _ hk'
      rw [if_neg]
      intro heq
      simp [hk] at heq
      exact hk' heq.symm
    · intro hk'
      exact absurd (Finset.mem_univ k) hk'
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k' _
    rw [if_neg]
    intro heq
    apply h
    have hc : I.card = 1 := by
      have := congrArg Finset.card heq
      rwa [Finset.card_image_of_injective _ (rowMap_injective j w), Finset.card_singleton] at this
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
    refine ⟨k, hk, ?_⟩
    subst hk
    simp [Prod.ext_iff] at heq
    exact heq.1

theorem polMap_add (j : ℕ) (p q : MvPolynomial ι ℝ) :
    polMap j (p + q) = fun I w => polMap j p I w + polMap j q I w := by
  funext I w
  unfold polMap
  rw [map_add]
  rfl

theorem polMap_mul (j : ℕ) (p q : MvPolynomial ι ℝ) :
    polMap j (p * q) = rconv (polMap j p) (polMap j q) := by
  funext I w
  unfold polMap rconv
  rw [map_mul, coeff_sqMono_mul, sconv, Finset.powerset_image,
    Finset.sum_image (fun _ _ _ _ h => Finset.image_injective (rowMap_injective j w) h)]
  refine Finset.sum_congr rfl (fun I1 _ => ?_)
  rw [← Finset.image_sdiff _ _ (rowMap_injective j w)]

theorem polMap_X (j : ℕ) (i : ι) : polMap j (MvPolynomial.X i) = polVar i := by
  funext I w
  unfold polMap polSub
  rw [MvPolynomial.aeval_X, MvPolynomial.coeff_sum]
  simp only [coeff_sqMono_X]
  exact sum_indicator_eq_polVar j i I w

theorem polMap_C (j : ℕ) (c : ℝ) : polMap j (MvPolynomial.C c : MvPolynomial ι ℝ) = polConst c := by
  funext I w
  unfold polMap polConst
  rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, coeff_sqMono_C]
  simp only [Finset.image_eq_empty]

theorem polI_run_eq (j : ℕ) (C : Circuit ι) : (polI j).run C = polMap j (toPoly C) := by
  unfold toPoly
  exact Interp.run_map polyI (polI j) (polMap j) (fun a b => polMap_add j a b)
    (fun a b => polMap_mul j a b) (fun i => polMap_X j i) (fun c => polMap_C j c) (polMap_zero j) C

theorem polI_val_eq (j : ℕ) (gs : List (Gate ι)) (k : ℕ) :
    (polI j).val gs k = polMap j (polyI.val gs k) := by
  exact Interp.val_map polyI (polI j) (polMap j) (fun a b => polMap_add j a b)
    (fun a b => polMap_mul j a b) (fun i => polMap_X j i) (fun c => polMap_C j c) (polMap_zero j) gs k

end GwExponent.Algebra
