-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircInterp

/-!
# Squarefree coefficients of the formal polynomial (package `CircPolyHom`)

The coefficient of a squarefree monomial `X^S` in a product `p q` is the subset convolution
`∑_{T ⊆ S} [X^T] p · [X^{S \ T}] q`. Hence `sqCoef C S = [X^S] toPoly C` for every circuit.

Proof plan.
1. `sqMono_apply`: `(sqMono S) i = if i ∈ S then 1 else 0` (`Finsupp.finset_sum_apply`,
   `Finsupp.single_apply`, `Finset.sum_ite_eq`). `sqMono_injective`: compare values (step 1).
   `sqMono_union`: `sqMono T + sqMono (S \ T) = sqMono S` for `T ⊆ S` (`Finset.sum_sdiff`).
2. `coeff_sqMono_mul`: `MvPolynomial.coeff_mul` gives a sum over `Finset.antidiagonal (sqMono S)`
   (`Finset.mem_antidiagonal : x ∈ antidiagonal n ↔ x.1 + x.2 = n`). Reindex with
   `T ↦ (sqMono T, sqMono (S \ T))` from `S.powerset` (`Finset.sum_nbij'`; inverse `x ↦ x.1.support`).
   For `x.1 + x.2 = sqMono S`: `x.1 ≤ sqMono S`, so `x.1 i ≤ 1`, `x.1 i = 0` off `S`, and
   `x.1 = sqMono x.1.support` (`Finsupp.ext`, step 1), `x.2 = sqMono (S \ x.1.support)` (`tsub` / `Finsupp.ext`);
   `x.1.support ⊆ S`. Then `sum_nbij'` side conditions by step 1.
3. `coeff_sqMono_X`: `MvPolynomial.coeff_X'`; `Finsupp.single i 1 = sqMono S ↔ S = {i}` (step 1, `Finset.ext`).
   `coeff_sqMono_C`: `MvPolynomial.coeff_C`; `sqMono S = 0 ↔ S = ∅` (step 1).
4. `coeff_toPoly`: `Interp.run_map` with `I = polyI`, `J = sqI`, `φ p = fun S => coeff (sqMono S) p`:
   add `MvPolynomial.coeff_add`, mul step 2, var/const step 3, zero `MvPolynomial.coeff_zero`; `funext`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluation of a squarefree monomial: exponent `1` exactly on `S`. -/
theorem sqMono_apply (S : Finset ι) (i : ι) : sqMono S i = if i ∈ S then 1 else 0 := by
  unfold sqMono
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- The support of `sqMono S` is `S`. -/
private theorem sqMono_support (S : Finset ι) : (sqMono S).support = S := by
  ext i
  rw [Finsupp.mem_support_iff]
  simp only [sqMono_apply]
  by_cases hi : i ∈ S <;> simp [hi]

/-- An exponent vector with entries `≤ 1` is the squarefree monomial on its support. -/
private theorem sqMono_support_eq (m : ι →₀ ℕ) (hm : ∀ i, m i ≤ 1) : sqMono m.support = m := by
  ext i
  simp only [sqMono_apply, Finsupp.mem_support_iff]
  have := hm i
  split_ifs with h <;> omega

/-- `sqMono S = 0` exactly when `S` is empty. -/
private theorem sqMono_eq_zero_iff (S : Finset ι) : sqMono S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    have hs := sqMono_support S
    rw [h, Finsupp.support_zero] at hs
    exact hs.symm
  · rintro rfl
    simp [sqMono]

/-- `0 = sqMono S` exactly when `S` is empty (the form produced by `MvPolynomial.coeff_C`). -/
private theorem zero_eq_sqMono_iff (S : Finset ι) : (0 : ι →₀ ℕ) = sqMono S ↔ S = ∅ := by
  rw [eq_comm]
  exact sqMono_eq_zero_iff S

/-- `single i 1` is the squarefree monomial of `{i}`, and only of `{i}`. -/
private theorem single_eq_sqMono_iff (i : ι) (S : Finset ι) :
    Finsupp.single i 1 = sqMono S ↔ S = {i} := by
  constructor
  · intro h
    have hs := sqMono_support S
    rw [← h, Finsupp.support_single i one_ne_zero] at hs
    exact hs.symm
  · rintro rfl
    simp [sqMono]

/-- Squarefree monomials are determined by their supports. -/
theorem sqMono_injective : Function.Injective (sqMono : Finset ι → ι →₀ ℕ) := by
  intro S T h
  have := congrArg Finsupp.support h
  rwa [sqMono_support, sqMono_support] at this

/-- Splitting a squarefree monomial along a subset. -/
theorem sqMono_union {S T : Finset ι} (hT : T ⊆ S) : sqMono T + sqMono (S \ T) = sqMono S := by
  unfold sqMono
  rw [add_comm]
  exact Finset.sum_sdiff hT

/-- The entries of two exponent vectors summing to `sqMono S`. -/
private theorem add_apply_eq_sqMono {a b : ι →₀ ℕ} {S : Finset ι} (h : a + b = sqMono S) (i : ι) :
    a i + b i = if i ∈ S then 1 else 0 := by
  have := DFunLike.congr_fun h i
  rw [Finsupp.add_apply, sqMono_apply] at this
  exact this

/-- If `a + b = sqMono S`, the support of `a` lies in `S`. -/
private theorem support_subset_of_add_eq {a b : ι →₀ ℕ} {S : Finset ι} (h : a + b = sqMono S) :
    a.support ⊆ S := by
  intro i hi
  rw [Finsupp.mem_support_iff] at hi
  by_contra hS
  have := add_apply_eq_sqMono h i
  simp [hS] at this
  omega

/-- If `a + b = sqMono S`, then `a` is the squarefree monomial on its own support. -/
private theorem eq_sqMono_support_of_add_eq {a b : ι →₀ ℕ} {S : Finset ι} (h : a + b = sqMono S) :
    sqMono a.support = a := by
  apply sqMono_support_eq
  intro i
  have := add_apply_eq_sqMono h i
  split_ifs at this <;> omega

/-- If `a + b = sqMono S`, then `b` is the squarefree monomial on `S \ a.support`. -/
private theorem eq_sqMono_sdiff_of_add_eq {a b : ι →₀ ℕ} {S : Finset ι} (h : a + b = sqMono S) :
    sqMono (S \ a.support) = b := by
  have hU := sqMono_union (support_subset_of_add_eq h)
  have hA := eq_sqMono_support_of_add_eq h
  have h2 : a + sqMono (S \ a.support) = sqMono S := by
    rw [← hU, hA]
  exact (add_left_cancel (h.trans h2.symm)).symm

/-- Coefficient of a squarefree monomial in a product: the subset convolution of the coefficients. -/
theorem coeff_sqMono_mul (p q : MvPolynomial ι ℝ) (S : Finset ι) :
    (p * q).coeff (sqMono S) =
      sconv (fun T => p.coeff (sqMono T)) (fun T => q.coeff (sqMono T)) S := by
  rw [MvPolynomial.coeff_mul]
  unfold sconv
  symm
  refine Finset.sum_nbij' (fun T => (sqMono T, sqMono (S \ T)))
    (fun x => x.1.support) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rw [HasAntidiagonal.mem_antidiagonal]
    exact sqMono_union (Finset.mem_powerset.mp hT)
  · intro x hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    exact Finset.mem_powerset.mpr (support_subset_of_add_eq hx)
  · intro T _
    exact sqMono_support T
  · intro x hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    exact Prod.ext (eq_sqMono_support_of_add_eq hx) (eq_sqMono_sdiff_of_add_eq hx)
  · intro T _
    rfl

theorem coeff_sqMono_X (i : ι) (S : Finset ι) :
    (MvPolynomial.X i : MvPolynomial ι ℝ).coeff (sqMono S) = if S = {i} then 1 else 0 := by
  simp only [MvPolynomial.coeff_X, single_eq_sqMono_iff]

theorem coeff_sqMono_C (c : ℝ) (S : Finset ι) :
    (MvPolynomial.C c : MvPolynomial ι ℝ).coeff (sqMono S) = if S = ∅ then c else 0 := by
  simp only [MvPolynomial.coeff_C, zero_eq_sqMono_iff]

theorem coeff_toPoly (C : Circuit ι) (S : Finset ι) :
    (toPoly C).coeff (sqMono S) = sqCoef C S := by
  have hmap : sqI.run C = fun T => (polyI.run C).coeff (sqMono T) := by
    refine Interp.run_map polyI sqI (fun p T => p.coeff (sqMono T)) ?_ ?_ ?_ ?_ ?_ C
    · intro a b
      funext T
      rfl
    · intro a b
      funext T
      exact coeff_sqMono_mul a b T
    · intro i
      funext T
      exact coeff_sqMono_X i T
    · intro c
      funext T
      exact coeff_sqMono_C c T
    · funext T
      rfl
  show (polyI.run C).coeff (sqMono S) = sqI.run C S
  rw [hmap]

end GwExponent.Algebra
