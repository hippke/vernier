-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QtDefs

/-!
# Linear forms: basic algebra (part `Qt`)

Source: QTERM.md sect. 1 (used throughout Lemma E3).

Plan.
* `qtLin_sub`, `qtLin_smul`, `qtLin_zero`: unfold `qtLin`; `Finset.sum_sub_distrib`, `Finset.mul_sum`, `map_sub`, `map_mul`
  (`C_mul`), `ring_nf`/`simp [sub_mul, mul_assoc]`.
* `qtLin_coeff`: `coeff (single y 1) (qtLin v) = v y`; `coeff_sum`, `coeff_C_mul`, `coeff_X'`, `Finsupp.single_left_inj`
  (`one_ne_zero`), `Finset.sum_ite_eq`.
* `qtLin_injective`: from `qtLin_coeff` (`funext`).
* `qtLin_ne_zero`: from `qtLin_injective` and `qtLin_zero`.
* `qtLin_isHomogeneous`: `IsHomogeneous.sum`, each `C a * X y` homogeneous of degree `0 + 1` (`isHomogeneous_C`, `isHomogeneous_X`, `IsHomogeneous.mul`).
* `qtLin_totalDegree`: `IsHomogeneous.totalDegree` with `qtLin_ne_zero`.
-/

open MvPolynomial

namespace GwExponent.Algebra

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]

theorem qtLin_zero : qtLin (0 : σ → k) = 0 := by
  unfold qtLin
  simp

theorem qtLin_sub (a b : σ → k) : qtLin (a - b) = qtLin a - qtLin b := by
  unfold qtLin
  simp [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem qtLin_smul (r : k) (a : σ → k) : qtLin (r • a) = C r * qtLin a := by
  unfold qtLin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

theorem qtLin_coeff (v : σ → k) (y : σ) : (qtLin v).coeff (Finsupp.single y 1) = v y := by
  unfold qtLin
  simp [coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]

theorem qtLin_injective : Function.Injective (qtLin : (σ → k) → MvPolynomial σ k) := by
  intro a b h
  funext y
  have h' := congrArg (fun p : MvPolynomial σ k => p.coeff (Finsupp.single y 1)) h
  simp only [qtLin_coeff] at h'
  exact h'

theorem qtLin_ne_zero {v : σ → k} (hv : v ≠ 0) : qtLin v ≠ 0 := by
  intro h
  apply hv
  apply qtLin_injective
  rw [qtLin_zero]
  exact h

theorem qtLin_isHomogeneous (v : σ → k) : (qtLin v).IsHomogeneous 1 := by
  unfold qtLin
  refine IsHomogeneous.sum _ _ _ fun y _ => ?_
  exact (isHomogeneous_X k y).C_mul (v y)

theorem qtLin_totalDegree {v : σ → k} (hv : v ≠ 0) : (qtLin v).totalDegree = 1 := by
  exact (qtLin_isHomogeneous v).totalDegree (qtLin_ne_zero hv)

end GwExponent.Algebra
