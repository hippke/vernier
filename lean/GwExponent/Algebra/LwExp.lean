-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LwCS
import GwExponent.Algebra.LwStab

/-!
# Prop LW, exponential form (package `LwExp`)

Statements:
* `lw_prod_one_add_le_exp`: `aᵢ ≥ 0` on `W` ⇒ `∏_{i∈W} (1 + aᵢ) ≤ exp(∑_{i∈W} aᵢ)`;
* `lw_shift_sq_le_exp`: `DepOn W f`, any real `y`, `r > 0`:
  `(F(y) - F(0))² ≤ Stab_r(f) · (exp((∑_{i∈W} yᵢ²)/r) - 1)`  (Prop LW (b) of the notes, with `t² = ∑_W yᵢ²`).

Source: SIGNDET.md sect. 2, Prop LW (b).

Proof plan.
1. `lw_prod_one_add_le_exp`: `Real.exp_sum` (`exp (∑ a) = ∏ exp a`), then `Finset.prod_le_prod`
   (`0 ≤ 1 + aᵢ` by `linarith [ha i hi]`; `1 + aᵢ ≤ exp aᵢ`: `by linarith [Real.add_one_le_exp (a i)]`).
2. `lw_shift_sq_le_exp`: `lw_shift_sq_le_prod hW y hr`, then step 1 with `aᵢ = yᵢ²/r` (`div_nonneg (sq_nonneg _) hr.le`),
   `Finset.sum_div` to rewrite `∑ yᵢ²/r = (∑ yᵢ²)/r`, subtract 1 (`sub_le_sub_right`), multiply by
   `lw_noiseStab_nonneg f hr.le` (`mul_le_mul_of_nonneg_left`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Elementary inequality `1 + x ≤ eˣ`, applied termwise and multiplied out with `Real.exp_sum`. -/
theorem lw_prod_one_add_le_exp (W : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ W, 0 ≤ a i) :
    ∏ i ∈ W, (1 + a i) ≤ Real.exp (∑ i ∈ W, a i) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i hi
    linarith [ha i hi]
  · intro i _
    linarith [Real.add_one_le_exp (a i)]

/-- Prop LW (b), exponential form: the product bound `lw_shift_sq_le_prod` with `1 + x ≤ eˣ`. -/
theorem lw_shift_sq_le_exp {W : Finset ι} {f : (ι → Bool) → ℝ} (hW : DepOn W f) (y : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (mlExt f y - mlExt f 0) ^ 2 ≤ noiseStab f r * (Real.exp ((∑ i ∈ W, y i ^ 2) / r) - 1) := by
  have h1 := lw_shift_sq_le_prod hW y hr
  have hns : 0 ≤ noiseStab f r := lw_noiseStab_nonneg f hr.le
  have hprod : ∏ i ∈ W, (1 + y i ^ 2 / r) ≤ Real.exp (∑ i ∈ W, y i ^ 2 / r) :=
    lw_prod_one_add_le_exp W (fun i => y i ^ 2 / r)
      (fun i _ => div_nonneg (sq_nonneg _) hr.le)
  rw [← Finset.sum_div] at hprod
  have hsub : ∏ i ∈ W, (1 + y i ^ 2 / r) - 1 ≤ Real.exp ((∑ i ∈ W, y i ^ 2) / r) - 1 := by
    linarith
  refine h1.trans ?_
  gcongr

end GwExponent.Algebra
