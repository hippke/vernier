-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkFrob

/-!
# Real Gram matrix of complex vectors (package `SpkGram`)

For `u : κ → (n → ℂ)` and real coefficients `e`:
  `|∑_k e_k u_k|² = ∑_k ∑_k' e_k e_k' g(k,k')`, `g(k,k') = Re ⟨u_k, u_k'⟩`,
with `g(k,k) = |u_k|²`, `g` symmetric and `g(k,k')² ≤ |u_k|² |u_k'|²`.
(The `2n` signs of Lemma 0 (b) act on the real vectors `u_i ∈ ℝ^{2 d}`; `g` is their real Gram matrix.)

Source: SPIKE.md Lemma 0 (b) proof.

Proof plan.
1. `cnsq_eq_re_dot` (private): `cnsq v = (star v ⬝ᵥ v).re` (`dotProduct`, `Complex.re_sum`, `Pi.star_apply`,
   `Complex.star_def`, `Complex.conj_mul'` / `Complex.mul_conj`, `Complex.normSq_eq_norm_sq`, `Complex.ofReal_re`).
2. `gram_self`: step 1. `gram_symm`: `star (u k') ⬝ᵥ u k = star (star (u k) ⬝ᵥ u k')`
   (`Matrix.star_dotProduct`/`dotProduct_comm`, `star_star`), `Complex.conj_re`.
3. `gram_sq_le`: `|Re z| ≤ ‖z‖` (`Complex.abs_re_le_norm`), `sq_le_sq'`/`pow_le_pow_left₀` on `|·|`, `norm_dot_sq_le`.
4. `cnsq_real_comb`: step 1; `star (∑ e_k • u_k) = ∑ (e_k : ℂ) • star u_k` (`star_sum`, `star_smul`,
   `Complex.star_def`, `Complex.conj_ofReal`); `Matrix.sum_dotProduct`, `Matrix.dotProduct_sum`,
   `Matrix.smul_dotProduct`, `Matrix.dotProduct_smul`, `Complex.re_sum`, `smul_eq_mul`,
   `Complex.re_ofReal_mul` (twice), `mul_assoc`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {κ n : Type*} [Fintype κ] [Fintype n]

/-- `cnsq` is the real part of the Hermitian square `⟨v, v⟩`. -/
private theorem cnsq_eq_re_dot (v : n → ℂ) : cnsq v = (star v ⬝ᵥ v).re := by
  unfold cnsq dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Diagonal entries of the Gram matrix are the squared norms. -/
theorem gram_self (u : κ → n → ℂ) (k : κ) : gram u k k = cnsq (u k) := by
  unfold gram
  rw [cnsq_eq_re_dot]

/-- The Gram matrix is symmetric (the real part of a Hermitian product is symmetric). -/
theorem gram_symm (u : κ → n → ℂ) (k k' : κ) : gram u k k' = gram u k' k := by
  unfold gram
  rw [star_dotProduct, Complex.star_def, Complex.conj_re]

/-- Cauchy-Schwarz for the real Gram matrix: `g(k,k')² ≤ |u_k|² |u_k'|²`. -/
theorem gram_sq_le (u : κ → n → ℂ) (k k' : κ) : gram u k k' ^ 2 ≤ cnsq (u k) * cnsq (u k') := by
  unfold gram
  have h1 : |(star (u k) ⬝ᵥ u k').re| ≤ ‖star (u k) ⬝ᵥ u k'‖ := Complex.abs_re_le_norm _
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (norm_dot_sq_le (u k) (u k'))

theorem cnsq_real_comb (u : κ → n → ℂ) (e : κ → ℝ) :
    cnsq (∑ k, (e k : ℂ) • u k) = ∑ k, ∑ k', e k * e k' * gram u k k' := by
  have hs : star (∑ k, (e k : ℂ) • u k) = ∑ k, (e k : ℂ) • star (u k) := by
    simp [star_sum, star_smul]
  rw [cnsq_eq_re_dot, hs, sum_dotProduct]
  simp only [dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.re_sum,
    Complex.re_ofReal_mul, gram]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  ring

end GwExponent.Algebra
