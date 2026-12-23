-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwExponent.Algebra.NegDefs

/-!
# Part `Neg`, package 3: the coefficient norm

Source: `LSH3.md` sect. 1 (norm = coefficient `ℓ²` norm).

Plan.
* `negNormSq_nonneg`: `Finset.sum_nonneg` + `sq_nonneg`.
* `negNormSq_eq_sum_of_subset`: `Finset.sum_subset h`; outside the support the coefficient is `0` (`MvPolynomial.notMem_support_iff`),
  so the extra terms are `0 ^ 2 = 0`.
* `negNormSq_ge_sum`: `negNormSq p = ∑ m ∈ p.support ∪ T, …` (previous lemma with `Finset.subset_union_left`), then
  `Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right` with `sq_nonneg`.
* `negNormSq_ge_fin`: `∑ k, (m k)… = ∑ t ∈ Finset.univ.image m, …` (`Finset.sum_image` with `hm.injOn` / `fun _ _ _ _ h => hm h`),
  then `negNormSq_ge_sum`.
* `negNormSq_two`: support of `monomial m₁ c₁ + monomial m₂ c₂` is inside `{m₁, m₂}` (`support_add`, `support_monomial_subset`,
  `Finset.union_subset_union`); `negNormSq_eq_sum_of_subset`, `Finset.sum_pair h`, `coeff_add`, `coeff_monomial`, `if_neg h`, `if_neg h.symm`; `simp`.
-/

open MvPolynomial

namespace GwExponent.Algebra

/-- The squared coefficient norm is nonnegative (a sum of squares). -/
theorem negNormSq_nonneg (p : MvPolynomial (Fin 5) ℝ) : 0 ≤ negNormSq p := by
  unfold negNormSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The squared coefficient norm may be summed over any finite set containing the support. -/
theorem negNormSq_eq_sum_of_subset (p : MvPolynomial (Fin 5) ℝ) (T : Finset (Fin 5 →₀ ℕ)) (h : p.support ⊆ T) :
    negNormSq p = ∑ m ∈ T, p.coeff m ^ 2 := by
  unfold negNormSq
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.1 hm]
  norm_num

/-- Summing squared coefficients over any finite set lower-bounds the squared coefficient norm. -/
theorem negNormSq_ge_sum (p : MvPolynomial (Fin 5) ℝ) (T : Finset (Fin 5 →₀ ℕ)) :
    ∑ m ∈ T, p.coeff m ^ 2 ≤ negNormSq p := by
  rw [negNormSq_eq_sum_of_subset p (p.support ∪ T) Finset.subset_union_left]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ => sq_nonneg _

/-- Summing squared coefficients over an injective family of exponents lower-bounds the norm. -/
theorem negNormSq_ge_fin {r : ℕ} (p : MvPolynomial (Fin 5) ℝ) (m : Fin r → (Fin 5 →₀ ℕ)) (hm : Function.Injective m) :
    ∑ k, p.coeff (m k) ^ 2 ≤ negNormSq p := by
  have h : ∑ k, p.coeff (m k) ^ 2 = ∑ t ∈ Finset.univ.image m, p.coeff t ^ 2 :=
    (Finset.sum_image (s := Finset.univ) (g := m) (f := fun t => p.coeff t ^ 2) fun _ _ _ _ h => hm h).symm
  rw [h]
  exact negNormSq_ge_sum p _

/-- The squared coefficient norm of a two-term polynomial with distinct exponents. -/
theorem negNormSq_two {m₁ m₂ : Fin 5 →₀ ℕ} (h : m₁ ≠ m₂) (c₁ c₂ : ℝ) :
    negNormSq (monomial m₁ c₁ + monomial m₂ c₂) = c₁ ^ 2 + c₂ ^ 2 := by
  have hsub : (monomial m₁ c₁ + monomial m₂ c₂).support ⊆ {m₁, m₂} :=
    MvPolynomial.support_add.trans
      (Finset.union_subset_union MvPolynomial.support_monomial_subset MvPolynomial.support_monomial_subset)
  rw [negNormSq_eq_sum_of_subset _ _ hsub, Finset.sum_pair h]
  simp [MvPolynomial.coeff_monomial, h, h.symm]

end GwExponent.Algebra
