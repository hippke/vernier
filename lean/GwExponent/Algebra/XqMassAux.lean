-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqScalar

/-!
# Part Xq: the tilt split and the weight norms (package `XqMassAux`)

Source: `CROSSCORR.md` Thm CC Step 4 (b): for `|aᵢ| ≤ a0`, `4 t a0 ≤ 1`,
  `φ = ∑_{small} t aᵢ mᵢ²/(1 - 2taᵢ) ≤ t ∑_{small} aᵢ⁺ mᵢ² + 4t² ∑_{small} aᵢ² mᵢ²`
(`aᵢ/(1-2taᵢ) ≤ aᵢ + 4taᵢ²` and `aᵢ ≤ aᵢ⁺`), and the Frobenius norms of the two weight vectors:
`∑ (aᵢ⁺)² ≤ ∑ aᵢ²`, `∑_{small} (aᵢ²)² ≤ a0² ∑ aᵢ²`. Weights are written over all of `κ` with an `if` on
`xqSmall` so that they plug into `xqWMat` (package `XqRank1`).

Proof plan.
* `xq_phi_split`: `xqPhi` is a sum over `xqSmall`; rewrite the right side with `Finset.sum_ite_mem`-style
  (`Finset.sum_filter` / `Finset.sum_ite`, `if i ∈ xqSmall` with `Finset.inter_univ`) as sums over `xqSmall`;
  termwise (`Finset.sum_le_sum`): for `i ∈ xqSmall`, `|aᵢ| ≤ a0` (`Finset.mem_filter`, `not_lt`) so
  `4 t |aᵢ| ≤ 4 t a0 ≤ 1`; `t aᵢ mᵢ²/(1-2taᵢ) = t mᵢ² (aᵢ/(1-2taᵢ)) ≤ t mᵢ² (aᵢ + 4taᵢ²)` (`xq_frac_le`,
  `mul_le_mul_of_nonneg_left`, `t mᵢ² ≥ 0`), and `aᵢ ≤ max aᵢ 0` (`le_max_left`). `Finset.mul_sum`, `ring_nf`.
* `xq_wpos_sq`: termwise `(if _ then max aᵢ 0 else 0)² ≤ aᵢ²` (`max aᵢ 0 ^ 2 ≤ aᵢ ^ 2`: cases on the sign,
  `max_eq_left`/`max_eq_right`); `Finset.sum_le_sum`.
* `xq_wsq_sq`: termwise `(if _ then aᵢ² else 0)² ≤ a0² aᵢ²` (on `xqSmall`: `aᵢ² ≤ a0²` from `|aᵢ| ≤ a0`,
  `sq_le_sq'`/`abs_le_abs`, then `aᵢ⁴ = aᵢ² aᵢ² ≤ a0² aᵢ²`); `Finset.mul_sum`, `Finset.sum_le_sum`.
-/

open Finset

namespace GwExponent.Algebra

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem xq_phi_split (a m : κ → ℝ) {a0 t : ℝ} (ht : 0 ≤ t) (hta : 4 * t * a0 ≤ 1) :
    xqPhi a a0 t m ≤
      t * ∑ i, (if i ∈ xqSmall a a0 then max (a i) 0 else 0) * m i ^ 2 +
        4 * t ^ 2 * ∑ i, (if i ∈ xqSmall a a0 then a i ^ 2 else 0) * m i ^ 2 := by
  -- move both weighted sums from `univ` to the small set `xqSmall a a0`
  have hS1 : ∑ i, (if i ∈ xqSmall a a0 then max (a i) 0 else 0) * m i ^ 2 =
      ∑ i ∈ xqSmall a a0, max (a i) 0 * m i ^ 2 := by
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hS2 : ∑ i, (if i ∈ xqSmall a a0 then a i ^ 2 else 0) * m i ^ 2 =
      ∑ i ∈ xqSmall a a0, a i ^ 2 * m i ^ 2 := by
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hS1, hS2, xqPhi, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  -- for a small eigenvalue, |aᵢ| ≤ a0, hence 4 t |aᵢ| ≤ 1
  have hsmall : |a i| ≤ a0 := by
    simp only [xqSmall, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact not_lt.mp hi
  have ha0 : 0 ≤ a0 := le_trans (abs_nonneg _) hsmall
  have hab : 4 * t * |a i| ≤ 1 := by
    have h1 : 4 * t * |a i| ≤ 4 * t * a0 :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    linarith
  have hfrac := xq_frac_le ht hab
  have hmax : a i ≤ max (a i) 0 := le_max_left _ _
  have hw : 0 ≤ t * m i ^ 2 := by positivity
  have hmax' : (t * m i ^ 2) * a i ≤ (t * m i ^ 2) * max (a i) 0 :=
    mul_le_mul_of_nonneg_left hmax hw
  calc t * a i * m i ^ 2 / (1 - 2 * t * a i)
      = (t * m i ^ 2) * (a i / (1 - 2 * t * a i)) := by ring
    _ ≤ (t * m i ^ 2) * (a i + 4 * t * a i ^ 2) :=
        mul_le_mul_of_nonneg_left hfrac hw
    _ ≤ t * (max (a i) 0 * m i ^ 2) + 4 * t ^ 2 * (a i ^ 2 * m i ^ 2) := by
        nlinarith [hmax']

theorem xq_wpos_sq (a : κ → ℝ) (a0 : ℝ) :
    ∑ i, (if i ∈ xqSmall a a0 then max (a i) 0 else 0) ^ 2 ≤ ∑ i, a i ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · -- `max aᵢ 0 ≤ |aᵢ|` and `0 ≤ max aᵢ 0`, so its square is at most `|aᵢ|² = aᵢ²`
    have h1 : max (a i) 0 ≤ |a i| := max_le (le_abs_self _) (abs_nonneg _)
    have h2 : 0 ≤ max (a i) 0 := le_max_right _ _
    have h3 : |a i| ^ 2 = a i ^ 2 := sq_abs _
    nlinarith [abs_nonneg (a i)]
  · nlinarith [sq_nonneg (a i)]

theorem xq_wsq_sq (a : κ → ℝ) {a0 : ℝ} (ha0 : 0 ≤ a0) :
    ∑ i, (if i ∈ xqSmall a a0 then a i ^ 2 else 0) ^ 2 ≤ a0 ^ 2 * ∑ i, a i ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi
  · -- on the small set `|aᵢ| ≤ a0`, so `aᵢ² ≤ a0²` and `(aᵢ²)² ≤ a0² aᵢ²`
    have hsmall : |a i| ≤ a0 := by
      simp only [xqSmall, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact not_lt.mp hi
    have h1 : a i ^ 2 ≤ a0 ^ 2 := by
      have h3 : |a i| ^ 2 = a i ^ 2 := sq_abs _
      nlinarith [abs_nonneg (a i)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (a i))]
  · nlinarith [mul_nonneg (sq_nonneg a0) (sq_nonneg (a i))]

end GwExponent.Algebra
