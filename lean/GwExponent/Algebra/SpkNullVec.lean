-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkContract

/-!
# The lift applied to a complex sign sample, as a sign sum of vectors (package `SpkNullVec`)

With `z_l = sgn x(l,0) + i sgn x(l,1)` (`csample`):
* `M(z) y = ∑_{(l,q)} ε_{(l,q)} · phq q · A_l y`;
* `M(z)ᴴ v = ∑_{(l,q)} ε_{(l,q)} · conj(phq q) · A_lᴴ v` (`conj z_l = ε_{l,0} - i ε_{l,1}`);
* the squared norms of the vector families sum to `2 ∑_l |A_l y|²`, resp. `2 ∑_l |A_lᴴ v|²`.

Source: SPIKE.md Lemma 0 (b) proof ("Written in the 2n real Rademacher signs this is ‖∑ ε_i u_i‖²",
`E Y = 2 ‖∑ A Aᴴ‖`).

Proof plan.
1. `liftM_mulVec`: `liftM`, `Matrix.sum_mulVec`, `Matrix.smul_mulVec_assoc`.
2. `conjTranspose_liftM_mulVec`: `Matrix.conjTranspose_sum`, `Matrix.conjTranspose_smul`, then as step 1.
3. `csample_col`: step 1, `csample`, `add_smul`, `mul_smul` (`(a + b * I) • v = a • (1 • v) + b • (I • v)`);
   RHS: `Fintype.sum_prod_type`, `Fin.sum_univ_two`, `phq` (`if_pos rfl`, `if_neg`), `one_smul`, `Finset.sum_add_distrib`.
4. `csample_row`: step 2, `star (a + b I) = a - b I` for real `a, b` (`star_add`, `star_mul'`, `Complex.star_def`,
   `Complex.conj_ofReal`, `Complex.conj_I`), `star (phq 1) = -I`; as step 3.
5. `sum_cnsq_phq_col`, `sum_cnsq_phq_row`: `cnsq_smul`, `norm_phq`, `norm_star`, `one_pow`, `one_mul`,
   `Fintype.sum_prod_type`, `Fin.sum_univ_two`, `two_mul`.
-/

open Finset Matrix

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {L r c : Type*} [Fintype L] [Fintype r] [Fintype c]

theorem liftM_mulVec (A : L → Matrix r c ℂ) (w : L → ℂ) (y : c → ℂ) :
    liftM A w *ᵥ y = ∑ l, w l • (A l *ᵥ y) := by
  unfold liftM
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_mulVec]

theorem conjTranspose_liftM_mulVec (A : L → Matrix r c ℂ) (w : L → ℂ) (v : r → ℂ) :
    (liftM A w)ᴴ *ᵥ v = ∑ l, star (w l) • ((A l)ᴴ *ᵥ v) := by
  unfold liftM
  rw [Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul]
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_mulVec]

theorem csample_col (A : L → Matrix r c ℂ) (x : L × Fin 2 → Bool) (y : c → ℂ) :
    liftM A (csample x) *ᵥ y = ∑ k : L × Fin 2, (sgn (x k) : ℂ) • (phq k.2 • (A k.1 *ᵥ y)) := by
  rw [liftM_mulVec, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.sum_univ_two, csample, add_smul, mul_smul]
  simp [phq]

theorem csample_row (A : L → Matrix r c ℂ) (x : L × Fin 2 → Bool) (v : r → ℂ) :
    (liftM A (csample x))ᴴ *ᵥ v =
      ∑ k : L × Fin 2, (sgn (x k) : ℂ) • (star (phq k.2) • ((A k.1)ᴴ *ᵥ v)) := by
  rw [conjTranspose_liftM_mulVec, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.sum_univ_two, csample]
  simp [phq, star_add, star_mul', Complex.conj_ofReal, Complex.conj_I, add_smul, mul_smul]

theorem sum_cnsq_phq_col (A : L → Matrix r c ℂ) (y : c → ℂ) :
    ∑ k : L × Fin 2, cnsq (phq k.2 • (A k.1 *ᵥ y)) = 2 * ∑ l, cnsq (A l *ᵥ y) := by
  simp only [cnsq_smul, norm_phq, one_pow, one_mul]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.sum_univ_two, two_mul]

theorem sum_cnsq_phq_row (A : L → Matrix r c ℂ) (v : r → ℂ) :
    ∑ k : L × Fin 2, cnsq (star (phq k.2) • ((A k.1)ᴴ *ᵥ v)) = 2 * ∑ l, cnsq ((A l)ᴴ *ᵥ v) := by
  simp only [cnsq_smul, norm_star, norm_phq, one_pow, one_mul]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.sum_univ_two, two_mul]

end GwExponent.Algebra
