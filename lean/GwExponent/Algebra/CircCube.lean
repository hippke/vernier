-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircPolyHom
import GwExponent.Algebra.ValWalshOrth

/-!
# The cube function of a circuit with multilinear output (package `CircCube`)

The circuit evaluates its formal polynomial (`cubeFn C x = (toPoly C)(sgn x)`), and a multilinear polynomial
restricted to the cube has Walsh coefficients equal to its coefficients: `f̂(S) = [X^S] p` (LOWER sect. 1.5:
"for circuits that compute a multilinear polynomial, `f_j = p_j`").

Proof plan.
1. `cubeFn_eq_eval`: `Interp.run_map` with `I = polyI`, `J = realI (sgn ∘ x)`,
   `φ = MvPolynomial.eval (fun i => sgn (x i))` (`map_add`, `map_mul`, `MvPolynomial.eval_X`,
   `MvPolynomial.eval_C`, `map_zero`); unfold `cubeFn`, `evalR`, `toPoly`.
2. `eval_sgn_of_ML`: `MvPolynomial.eval_eq`: `eval y p = ∑_{m ∈ p.support} coeff m p * ∏_{i ∈ m.support} y i ^ m i`.
   For `m ∈ p.support`, `m i ≤ 1` gives `m i = 1` on `m.support`, so the product is `chi m.support x`
   (`Finset.prod_congr`, `pow_one`), and `m = sqMono m.support` (`Finsupp.ext`, `sqMono_apply`).
   Then the sum over `p.support` equals `∑_{S : Finset ι} coeff (sqMono S) p * chi S x` (unfold `ofCoef`):
   `Finset.sum_bij_ne_zero` (or `Finset.sum_nbij'` onto `p.support.image Finsupp.support` followed by
   `Finset.sum_subset`, terms with `sqMono S ∉ p.support` vanish by `MvPolynomial.not_mem_support_iff`).
3. `walsh_eval_of_ML`: rewrite with step 2 and `walsh_ofCoef` (ValWalshOrth).
4. `walsh_cubeFn_of_ML`: steps 1 and 3 (`funext`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluation of the formal polynomial at `±1` inputs is the circuit's real evaluation (`run_map`). -/
theorem cubeFn_eq_eval (C : Circuit ι) (x : ι → Bool) :
    cubeFn C x = MvPolynomial.eval (fun i => sgn (x i)) (toPoly C) := by
  unfold cubeFn evalR toPoly
  exact (Interp.run_map polyI (realI (fun i => sgn (x i))) (MvPolynomial.eval (fun i => sgn (x i)))
    (fun a b => map_add _ a b) (fun a b => map_mul _ a b) (fun i => MvPolynomial.eval_X i)
    (fun c => MvPolynomial.eval_C c) (map_zero _) C)

/-- The support of a squarefree monomial `sqMono S` is `S`. -/
private lemma support_sqMono (S : Finset ι) : (sqMono S).support = S := by
  ext i
  rw [Finsupp.mem_support_iff, sqMono_apply]
  split_ifs with h <;> simp [h]

/-- A monomial of a multilinear polynomial is squarefree: `m = sqMono m.support`. -/
private lemma eq_sqMono_support {p : MvPolynomial ι ℝ} (hp : IsML p) {m : ι →₀ ℕ} (hm : m ∈ p.support) :
    m = sqMono m.support := by
  ext i
  rw [sqMono_apply]
  split_ifs with h
  · have h2 := hp m hm i
    have h3 : m i ≠ 0 := Finsupp.mem_support_iff.mp h
    omega
  · by_contra hne
    exact h (Finsupp.mem_support_iff.mpr hne)

/-- Evaluation of a multilinear polynomial at `±1` inputs is its squarefree-coefficient Walsh sum. -/
theorem eval_sgn_of_ML {p : MvPolynomial ι ℝ} (hp : IsML p) :
    (fun x : ι → Bool => MvPolynomial.eval (fun i => sgn (x i)) p) =
      ofCoef (fun S => p.coeff (sqMono S)) := by
  funext x
  -- on the support each monomial is `sqMono m.support`, so its value is `chi m.support x`
  have hprod : ∀ m ∈ p.support, (∏ i ∈ m.support, sgn (x i) ^ m i) = chi m.support x := by
    intro m hm
    unfold chi
    refine Finset.prod_congr rfl fun i hi => ?_
    have h1 : m i = 1 := by
      have h2 := hp m hm i
      have h3 : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
      omega
    rw [h1, pow_one]
  have hinj : Set.InjOn (fun m : ι →₀ ℕ => m.support) p.support := by
    intro m hm m' hm' h
    have h' : m.support = m'.support := h
    calc m = sqMono m.support := eq_sqMono_support hp hm
      _ = sqMono m'.support := by rw [h']
      _ = m' := (eq_sqMono_support hp hm').symm
  have hL : MvPolynomial.eval (fun i => sgn (x i)) p = ∑ m ∈ p.support, p.coeff m * chi m.support x := by
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun m hm => ?_
    congr 1
    exact hprod m hm
  have hS : ∑ m ∈ p.support, p.coeff m * chi m.support x =
      ∑ m ∈ p.support, p.coeff (sqMono m.support) * chi m.support x := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← eq_sqMono_support hp hm]
  have hI : ∑ m ∈ p.support, p.coeff (sqMono m.support) * chi m.support x =
      ∑ S ∈ p.support.image (fun m => m.support), p.coeff (sqMono S) * chi S x := by
    rw [Finset.sum_image hinj]
  have hU : ∑ S ∈ p.support.image (fun m => m.support), p.coeff (sqMono S) * chi S x =
      ∑ S : Finset ι, p.coeff (sqMono S) * chi S x := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro S _ hS'
    have hc : p.coeff (sqMono S) = 0 := by
      by_contra hc
      exact hS' (Finset.mem_image.mpr ⟨sqMono S, MvPolynomial.mem_support_iff.mpr hc, support_sqMono S⟩)
    rw [hc, zero_mul]
  rw [hL, hS, hI, hU]
  rfl

/-- Walsh coefficients of a multilinear polynomial evaluated on the cube are its coefficients. -/
theorem walsh_eval_of_ML {p : MvPolynomial ι ℝ} (hp : IsML p) (S : Finset ι) :
    walsh (fun x : ι → Bool => MvPolynomial.eval (fun i => sgn (x i)) p) S =
      p.coeff (sqMono S) := by
  rw [eval_sgn_of_ML hp, walsh_ofCoef]

/-- The circuit's cube function has Walsh coefficients equal to the squarefree coefficients of its
formal polynomial, when that polynomial is multilinear. -/
theorem walsh_cubeFn_of_ML {C : Circuit ι} (hC : IsML (toPoly C)) (S : Finset ι) :
    walsh (cubeFn C) S = (toPoly C).coeff (sqMono S) := by
  have h : cubeFn C = fun x : ι → Bool => MvPolynomial.eval (fun i => sgn (x i)) (toPoly C) :=
    funext (cubeFn_eq_eval C)
  rw [h]
  exact walsh_eval_of_ML hC S

end GwExponent.Algebra
