-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkDefs

/-!
# Word products and the power expansion (package `SpkWords`)

For square complex matrices `R : κ → Matrix n n ℂ` and real coefficients `y`:
  `(∑_k y_k R_k)^j = ∑_{w : Fin j → κ} (∏_t y_{w t}) · R_{w 0} ⋯ R_{w (j-1)}`,
plus the two ways of splitting a word (first letter, last letter).

Source: SPIKE.md Thm 1 step 3 (`M~(μ)⁸ = ∑_{|I|=8} μ_I D_I`, up to the normalisation `√2 σ`).
Model: `WordMatrix.lean` (`sum_wordMat_eq_pow`, real case, letters multiplied in the other order).

Proof plan.
1. `sum_fin_succ_cons`: `(Fin.consEquiv fun _ => κ).sum_comp`, `Fintype.sum_prod_type` (copy of the private
   lemma in `WordMatrix.lean`). `sum_fin_succ_snoc`: same with `Fin.snocEquiv` (or `Fin.snocEquiv`-free:
   `Fin.consEquiv` composed with `Fin.lastCases`; any equivalence `(Fin j → κ) × κ ≃ (Fin (j+1) → κ)` mapping
   `(w, a)` to `Fin.snoc w a` works, e.g. `Fin.snocEquiv`, `Equiv.sum_comp`).
2. `wprod_cons`: `List.ofFn_succ`, `Fin.cons_zero`, `Fin.cons_succ`, `List.prod_cons`.
3. `wprod_snoc`: `List.ofFn_succ'` (`List.ofFn f = (List.ofFn (fun i => f i.castSucc)).concat (f (Fin.last _))`),
   `Fin.snoc_castSucc`, `Fin.snoc_last`, `List.concat_eq_append`, `List.prod_append`, `List.prod_singleton`.
4. `pow_sum_smul`: induction on `j`; `j = 0`: `pow_zero`, the only `w : Fin 0 → κ` (`Fintype.sum_unique` /
   `Finset.univ_unique`), `wprod` of the empty list is `1`, empty product `1`.
   Step: `pow_succ'` (`M^(j+1) = M * M^j`), induction hypothesis, `Finset.sum_mul_sum`/`Finset.mul_sum`,
   `smul_mul_smul_comm`, step 1 (cons split), step 2, `Fin.prod_univ_succ`, `Complex.ofReal_mul`, `mul_comm`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {κ n : Type*} [Fintype κ] [Fintype n] [DecidableEq n]

/-- Splitting off the first letter of a word of length `j + 1`: a sum over all words is a double sum over the
first letter `a` and the tail `w`, written as `Fin.cons a w`. Same proof as the private `sum_fin_succ_cons`
in `WordMatrix.lean`. -/
theorem sum_fin_succ_cons {β : Type*} [AddCommMonoid β] (j : ℕ) (F : (Fin (j + 1) → κ) → β) :
    ∑ w : Fin (j + 1) → κ, F w = ∑ a : κ, ∑ w : Fin j → κ, F (Fin.cons a w) := by
  rw [← (Fin.consEquiv fun _ : Fin (j + 1) => κ).sum_comp F, Fintype.sum_prod_type]
  rfl

/-- Splitting off the last letter of a word of length `j + 1`: a sum over all words is a double sum over the
tail `w` and the last letter `a`, written as `Fin.snoc w a`. -/
theorem sum_fin_succ_snoc {β : Type*} [AddCommMonoid β] (j : ℕ) (F : (Fin (j + 1) → κ) → β) :
    ∑ w : Fin (j + 1) → κ, F w = ∑ w : Fin j → κ, ∑ a : κ, F (Fin.snoc w a) := by
  rw [← (Fin.snocEquiv fun _ : Fin (j + 1) => κ).sum_comp F, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1

omit [Fintype κ] in
/-- The word product of `Fin.cons a w` is the first letter times the product of the tail. -/
theorem wprod_cons (R : κ → Matrix n n ℂ) {j : ℕ} (a : κ) (w : Fin j → κ) :
    wprod R (Fin.cons a w : Fin (j + 1) → κ) = R a * wprod R w := by
  simp [wprod, List.ofFn_succ]

omit [Fintype κ] in
/-- The word product of `Fin.snoc w a` is the product of the head `w` times the last letter `a`. -/
theorem wprod_snoc (R : κ → Matrix n n ℂ) {j : ℕ} (w : Fin j → κ) (a : κ) :
    wprod R (Fin.snoc w a : Fin (j + 1) → κ) = wprod R w * R a := by
  unfold wprod
  rw [List.ofFn_succ']
  simp [List.concat_eq_append, List.prod_append]

/-- Power expansion of a real linear combination of matrices: `(∑_k y_k R_k)^j` is the sum over all words
`w : Fin j → κ` of `(∏_t y_{w t}) · R_{w 0} ⋯ R_{w (j-1)}`. Induction on `j`, splitting off the first letter. -/
theorem pow_sum_smul (R : κ → Matrix n n ℂ) (y : κ → ℝ) (j : ℕ) :
    (∑ k, (y k : ℂ) • R k) ^ j = ∑ w : Fin j → κ, ((∏ t, y (w t) : ℝ) : ℂ) • wprod R w := by
  induction j with
  | zero => simp [wprod]
  | succ j ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum]
    rw [sum_fin_succ_cons (F := fun w : Fin (j + 1) → κ => ((∏ t, y (w t) : ℝ) : ℂ) • wprod R w)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, wprod_cons]
    rw [smul_mul_smul_comm, Complex.ofReal_mul]

end GwExponent.Algebra
