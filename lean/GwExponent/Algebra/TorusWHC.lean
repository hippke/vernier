-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusDefs

/-!
# Weight components of polynomials (package `TorusWHC`)

Source: DEBORDER.md sect. 1 ("Weight grading": `X^{(q)}` is the sum of the monomials of weight `q`) and
Construction 2.2 (`(a × b)^{(q)} = ∑_{q' ≤ q} a^{(q')} × b^{(q-q')}`, valid because weights are `≥ 0`).
Mathlib's `MvPolynomial.weightedHomogeneousComponent ω q` is `X^{(q)}` for the weight `ω : ι → ℕ`.

Statements.
* `torus_whc_X`: `(X i)^{(q)} = X i` if `ω i = q`, else `0`.
* `torus_whc_C`: `(C c)^{(q)} = C c` if `q = 0`, else `0`.
* `torus_whc_mul`: `(a b)^{(q)} = ∑_{l ≤ q} a^{(l)} b^{(q-l)}`.
* `torus_whc_isML`: weight components of a multilinear polynomial are multilinear.

Proof plan.
* `X`, `C`: `MvPolynomial.ext`; `coeff_weightedHomogeneousComponent`; `MvPolynomial.coeff_X'`, `coeff_C`;
  `Finsupp.weight_single` (`weight ω (single i 1) = ω i`, after `simp`), `map_zero` for `d = 0`. Split ifs.
* `mul`: `MvPolynomial.ext d`; LHS `coeff_weightedHomogeneousComponent` + `MvPolynomial.coeff_mul`
  (`∑ x ∈ antidiagonal d, coeff x.1 a * coeff x.2 b`). RHS `MvPolynomial.coeff_sum`, `coeff_mul`, `Finset.sum_comm`,
  then for each `x ∈ antidiagonal d` (`Finset.mem_antidiagonal`: `x.1 + x.2 = d`, so
  `weight ω d = weight ω x.1 + weight ω x.2` by `map_add`) the inner sum over `l` has the single term
  `l = weight ω x.1` if `weight ω d = q` (`Finset.sum_ite_eq`, `l ≤ q` by `omega`), and no term otherwise
  (`weight x.1 = l` and `weight x.2 = q - l` with `l ≤ q` force `weight d = q`). Use `Finset.sum_congr`, `split_ifs`, `omega`.
* `isML`: `support_weightedHomogeneousComponent` (support is a filter of the support), `Finset.mem_filter`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem torus_whc_X (ω : ι → ℕ) (q : ℕ) (i : ι) :
    MvPolynomial.weightedHomogeneousComponent ω q (MvPolynomial.X i : MvPolynomial ι ℝ) =
      if ω i = q then MvPolynomial.X i else 0 := by
  ext d
  rw [MvPolynomial.coeff_weightedHomogeneousComponent]
  by_cases h2 : ω i = q
  · rw [if_pos h2]
    by_cases h1 : Finsupp.weight ω d = q
    · rw [if_pos h1]
    · rw [if_neg h1, MvPolynomial.coeff_X, if_neg]
      intro e
      subst e
      apply h1
      simpa [Finsupp.weight_single] using h2
  · by_cases h1 : Finsupp.weight ω d = q
    · have hne : Finsupp.single i 1 ≠ d := by
        intro e
        subst e
        apply h2
        simpa [Finsupp.weight_single] using h1
      simp [h2, h1, MvPolynomial.coeff_X, hne]
    · simp [h2, h1]

theorem torus_whc_C (ω : ι → ℕ) (q : ℕ) (c : ℝ) :
    MvPolynomial.weightedHomogeneousComponent ω q (MvPolynomial.C c : MvPolynomial ι ℝ) =
      if q = 0 then MvPolynomial.C c else 0 := by
  ext d
  rw [MvPolynomial.coeff_weightedHomogeneousComponent]
  by_cases hq : q = 0
  · rw [if_pos hq, hq]
    by_cases hd : d = 0
    · subst hd
      simp [MvPolynomial.coeff_C]
    · simp [MvPolynomial.coeff_C, Ne.symm hd]
  · rw [if_neg hq]
    by_cases hd : d = 0
    · subst hd
      simp [Ne.symm hq]
    · simp [MvPolynomial.coeff_C, Ne.symm hd]

/-- Collapse of the inner sum over `l` in `torus_whc_mul`: for weights `w1`, `w2` of the two
factors of a monomial, only `l = w1` contributes, and only if `w1 + w2 = q`. -/
private lemma whc_sum_collapse (w1 w2 q : ℕ) (a b : ℝ) :
    ∑ l ∈ range (q + 1), (if w1 = l then a else 0) * (if w2 = q - l then b else 0) =
      if w1 + w2 = q then a * b else 0 := by
  by_cases h : w1 + w2 = q
  · rw [if_pos h, Finset.sum_eq_single w1]
    · simp [show w2 = q - w1 by omega]
    · intro l _ hl
      rw [if_neg (Ne.symm hl), zero_mul]
    · intro hn
      exfalso
      apply hn
      rw [Finset.mem_range]
      omega
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro l hl_mem
    by_cases hl : w1 = l
    · have hlq : l < q + 1 := by simpa using hl_mem
      have hne : w2 ≠ q - l := by omega
      rw [if_pos hl, if_neg hne, mul_zero]
    · rw [if_neg hl, zero_mul]

theorem torus_whc_mul (ω : ι → ℕ) (q : ℕ) (a b : MvPolynomial ι ℝ) :
    MvPolynomial.weightedHomogeneousComponent ω q (a * b) =
      ∑ l ∈ range (q + 1), MvPolynomial.weightedHomogeneousComponent ω l a *
        MvPolynomial.weightedHomogeneousComponent ω (q - l) b := by
  ext d
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_mul]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_mul,
    MvPolynomial.coeff_weightedHomogeneousComponent]
  rw [Finset.sum_comm]
  have key : ∀ x ∈ antidiagonal d,
      ∑ l ∈ range (q + 1), (if Finsupp.weight ω x.1 = l then a.coeff x.1 else 0) *
        (if Finsupp.weight ω x.2 = q - l then b.coeff x.2 else 0) =
        if Finsupp.weight ω d = q then a.coeff x.1 * b.coeff x.2 else 0 := by
    intro x hx
    have hw : Finsupp.weight ω d = Finsupp.weight ω x.1 + Finsupp.weight ω x.2 := by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, map_add]
    rw [whc_sum_collapse, hw]
  rw [Finset.sum_congr rfl key]
  by_cases hd : Finsupp.weight ω d = q
  · simp [hd]
  · simp [hd]

theorem torus_whc_isML (ω : ι → ℕ) (q : ℕ) {p : MvPolynomial ι ℝ} (hp : IsML p) :
    IsML (MvPolynomial.weightedHomogeneousComponent ω q p) := by
  intro m hm i
  rw [MvPolynomial.support_weightedHomogeneousComponent] at hm
  exact hp m (Finset.mem_filter.mp hm).1 i

end GwExponent.Algebra
