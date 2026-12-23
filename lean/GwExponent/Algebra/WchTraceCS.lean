-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkFrob

/-!
# Cauchy-Schwarz for the trace of a product (package `WchTraceCS`)

Source: `TOEPLITZ.md` sect. 8 (`trace_holder`: `tr A^j = ⟨A^*, A^(j-1)⟩_F`).

Statement. For complex matrices `X : m × n`, `Y : n × m`: `|tr(XY)|² ≤ ‖X‖_F² ‖Y‖_F²` (`cfrob` is squared).

Proof plan.
1. `Matrix.trace (X * Y) = ∑ a, ∑ b, X a b * Y b a` (`Matrix.trace`, `Matrix.diag_apply`, `Matrix.mul_apply`).
2. `‖∑∑ X a b * Y b a‖ ≤ ∑∑ ‖X a b‖ * ‖Y b a‖` (`norm_sum_le` twice, `norm_mul`).
3. Cauchy-Schwarz on the product index: rewrite both double sums as sums over `univ ×ˢ univ`
   (`Finset.sum_product`) and use `Finset.sum_mul_sq_le_sq_mul_sq` (`(∑ f g)² ≤ (∑ f²)(∑ g²)`).
4. `∑ a ∑ b ‖Y b a‖² = cfrob Y` by `Finset.sum_comm`. Square step 2 with `pow_le_pow_left₀ (norm_nonneg _)`.
-/

open Finset Matrix

namespace GwExponent.Algebra

/-- Cauchy-Schwarz for a bilinear sum over an arbitrary finite index:
`|∑ p, f p * g p|² ≤ (∑ |f p|²) (∑ |g p|²)`. Steps 2 and 3 of the proof plan. -/
private theorem norm_sum_mul_sq_le_index {ι : Type*} [Fintype ι] (f g : ι → ℂ) :
    ‖∑ p, f p * g p‖ ^ 2 ≤ (∑ p, ‖f p‖ ^ 2) * ∑ p, ‖g p‖ ^ 2 := by
  have h1 : ‖∑ p, f p * g p‖ ≤ ∑ p, ‖f p‖ * ‖g p‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => norm_mul _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun p => ‖f p‖) (fun p => ‖g p‖)
  calc ‖∑ p, f p * g p‖ ^ 2 ≤ (∑ p, ‖f p‖ * ‖g p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ p, ‖f p‖ ^ 2) * ∑ p, ‖g p‖ ^ 2 := h2

/-- `tr(XY)` as a single sum over the index `m × n`: `∑ a ∑ b X a b * Y b a`. Step 1 of the proof plan. -/
private theorem trace_mul_eq_sum_prod {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ)
    (Y : Matrix n m ℂ) :
    Matrix.trace (X * Y) = ∑ p : m × n, X p.1 p.2 * Y p.2 p.1 := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- `|tr(XY)|² ≤ ‖X‖_F² ‖Y‖_F²`. -/
theorem wch_trace_mul_sq_le {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) (Y : Matrix n m ℂ) :
    ‖Matrix.trace (X * Y)‖ ^ 2 ≤ cfrob X * cfrob Y := by
  have hX : cfrob X = ∑ p : m × n, ‖X p.1 p.2‖ ^ 2 := by
    unfold cfrob
    rw [Fintype.sum_prod_type]
  have hY : cfrob Y = ∑ p : m × n, ‖Y p.2 p.1‖ ^ 2 := by
    unfold cfrob
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [trace_mul_eq_sum_prod, hX, hY]
  exact norm_sum_mul_sq_le_index (fun p : m × n => X p.1 p.2) (fun p : m × n => Y p.2 p.1)

end GwExponent.Algebra
