-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgRealExp

/-!
# Yg package: from the real expansion to the `2^l` complex sign patterns

Statements:
* `yg_re_cplx`: `(ygRe τ z : ℂ) = ∑_{e : Bool} ygC τ e / 2 · ygPow e z` (`Re z = (z + z̄)/2`, `Im z = (-i z + i z̄)/2`).
* `yg_cplx_expand`: `(Tm(Uw, …, Uw) : ℂ) = ∑_{ε : Fin l → Bool} ∑_{J : Fin l → Fin n} ygCoef U Tm ε J · ∏ᵢ ygPow (ε i) (w (J i))`.
Source:, plan item 4; EXTENSION.md sect. D ("split real quadratures into the finitely many sign
patterns"). Checked numerically for `l = 1, 2, 3` (`expansion_check.py`, error `< 5e-15`).
Difficulty: medium (sum manipulations).

Proof plan.
* `yg_re_cplx`: `cases τ`; `Fintype.sum_bool`, `ygRe`, `ygC`, `ygPow`; `Complex.ext_iff` with `Complex.conj_re`,
  `Complex.conj_im`, `Complex.mul_re`, `Complex.mul_im`, `Complex.I_re`, `Complex.I_im`; `simp; ring`.
* `yg_cplx_expand`:
  1. `rw [yg_multilin_expand]`, `push_cast` (`Complex.ofReal_sum`, `Complex.ofReal_mul`, `Complex.ofReal_prod`).
  2. Reindex `r : Fin l → Fin n × Bool` as `(J, τ)` with `Equiv.arrowProdEquivProdArrow` (`(Equiv.arrowProdEquivProdArrow
     _ _ _).symm.sum_comp`, then `Fintype.sum_prod_type'`); now the sum is `∑_J ∑_τ (∏ᵢ ygRe (τ i) (w (J i))) · Tm(J, τ)`.
  3. `yg_re_cplx` in each factor, then `Finset.prod_univ_sum` / `Fintype.prod_sum`:
     `∏ᵢ ∑ₑ ygC (τ i) e / 2 · ygPow e (w (J i)) = ∑_ε ∏ᵢ (ygC (τ i) (ε i) / 2 · ygPow (ε i) (w (J i)))`
     and `Finset.prod_mul_distrib`, `Finset.prod_div_distrib` / `Finset.prod_const` (`(1/2)^l`, `Finset.card_univ`,
     `Fintype.card_fin`).
  4. Exchange the sums (`Finset.sum_comm` twice: `∑_J ∑_τ ∑_ε = ∑_ε ∑_J ∑_τ`) and pull the factor `∏ᵢ ygPow (ε i) (w (J i))`
     out of the `τ`-sum (`Finset.sum_mul`); unfold `ygCoef` and close with `Finset.mul_sum`, `ring` termwise
     (`Finset.sum_congr rfl`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Real and imaginary parts as combinations of `z` and `z̄`. -/
theorem yg_re_cplx (τ : Bool) (z : ℂ) : ((ygRe τ z : ℝ) : ℂ) = ∑ e : Bool, ygC τ e / 2 * ygPow e z := by
  cases τ <;> simp [ygRe, ygC, ygPow, Complex.ext_iff] <;> ring_nf; simp

/-- Product of real parts as a sum over the `2^l` sign patterns. -/
private lemma yg_prod_re_cplx {l : ℕ} (τ : Fin l → Bool) (z : Fin l → ℂ) :
    ((∏ i, ygRe (τ i) (z i) : ℝ) : ℂ) =
      ∑ ε : Fin l → Bool, (1 / 2 : ℂ) ^ l * (∏ i, ygC (τ i) (ε i)) * ∏ i, ygPow (ε i) (z i) := by
  push_cast
  simp_rw [yg_re_cplx]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  simp only [div_eq_mul_inv, mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp [Finset.prod_const]
  ring

/-- The complex expansion of `Tm(Uw, …, Uw)` over the `2^l` sign patterns. -/
theorem yg_cplx_expand {n d l : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (Tm : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ) (w : Fin n → ℂ) :
    ((Tm (fun _ => U w) : ℝ) : ℂ) =
      ∑ ε : Fin l → Bool, ∑ J : Fin l → Fin n, ygCoef U Tm ε J * ∏ i, ygPow (ε i) (w (J i)) := by
  rw [yg_multilin_expand]
  push_cast
  have h : ∀ (J : Fin l → Fin n) (τ : Fin l → Bool),
      ((∏ i, ygRe (τ i) (w (J i)) : ℝ) : ℂ) *
        ((Tm (fun i => U (ygBasis n (τ i) (J i))) : ℝ) : ℂ) =
      ∑ ε : Fin l → Bool, (1 / 2 : ℂ) ^ l *
        (((Tm (fun i => U (ygBasis n (τ i) (J i))) : ℝ) : ℂ) * ∏ i, ygC (τ i) (ε i)) *
          ∏ i, ygPow (ε i) (w (J i)) := by
    intro J τ
    rw [yg_prod_re_cplx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ε _ => ?_
    ring
  rw [Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin l) (fun _ => Fin n) (fun _ => Bool))
    _ (fun p => ∑ ε : Fin l → Bool, (1 / 2 : ℂ) ^ l *
        (((Tm (fun i => U (ygBasis n (p.2 i) (p.1 i))) : ℝ) : ℂ) * ∏ i, ygC (p.2 i) (ε i)) *
          ∏ i, ygPow (ε i) (w (p.1 i))) (fun r => by
      have := h (fun i => (r i).1) (fun i => (r i).2)
      push_cast at this
      exact this)]
  rw [Fintype.sum_prod_type]
  simp only [ygCoef, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun J _ => Finset.sum_comm), Finset.sum_comm]

end GwExponent.Algebra
