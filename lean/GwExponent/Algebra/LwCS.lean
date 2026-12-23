-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LwExpand
import GwExponent.Algebra.LwShiftWin

/-!
# Prop LW, product form (package `LwCS`)

Statements (`f` depends only on `W`, any real `y`, any `r > 0`; no `|yᵢ| ≤ 1`, no `r ≤ 1` needed):
* `lw_sq_prod_div`: `(∏_{i∈S} yᵢ / (√r)^{|S|})² = ∏_{i∈S} (yᵢ²/r)` for `r > 0`;
* `lw_shift_sq_le_prod`: `(F(y) - F(0))² ≤ Stab_r(f) · (∏_{i ∈ W} (1 + yᵢ²/r) - 1)`.
At `r = 1` this is the window chi-square bound `wch_window_chi2` (`Stab_1 = Var₀`).

Source: SIGNDET.md sect. 2, Prop LW (b) and sect. 5 item 3 (`pointwise_level_bound`). The notes go through levels and
`e_j(μ²) ≤ t^{2j}/j!`; the product form is the same Cauchy-Schwarz done on subsets directly (sharper, and exact
for the window).

Proof plan.
1. `lw_sq_prod_div`: `div_pow`, `← Finset.prod_pow`, `← pow_mul`, `(√r)^(2k) = r^k`
   (`pow_mul`, `Real.sq_sqrt hr.le`, after `mul_comm` in the exponent), then
   `Finset.prod_div_distrib` and `Finset.prod_const`, `Finset.card` (`∏_{i∈S} r = r^{|S|}`).
2. `lw_shift_sq_le_prod`: `rw [lw_shift_window hW y]`; set `P := W.powerset.filter (·.Nonempty)`.
   Write `walsh f S * ∏ y = ((√r)^{|S|} * walsh f S) * (∏ y / (√r)^{|S|})` (`field_simp`, `(√r)^k ≠ 0` by
   `pow_ne_zero _ (Real.sqrt_pos.2 hr).ne'`), `Finset.sum_congr`.
   `Finset.sum_mul_sq_le_sq_mul_sq P u v`: `(∑ u v)² ≤ (∑ u²)(∑ v²)`.
   * `∑_P u² = ∑_P r^{|S|} walsh² ≤ noiseStab f r`: `mul_pow`, `(√r^k)² = r^k` as in 1, then
     `Finset.sum_le_sum_of_subset_of_nonneg` (`P ⊆ univ.filter (·.Nonempty)`: `Finset.mem_filter`) with nonneg terms
     (`mul_nonneg (pow_nonneg hr.le _) (sq_nonneg _)`).
   * `∑_P v² = ∑_P ∏ (yᵢ²/r) = ∏_{W} (1 + yᵢ²/r) - 1`: step 1 termwise, then `lw_sum_powerset_prod W (fun i => y i ^ 2 / r)`.
   * Combine with `mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)`.

CHECKED proof script (compiles against the frozen statement, designer probe):
`lean
-- lw_sq_prod_div
  rw [div_pow, ← Finset.prod_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hr.le,
    Finset.prod_div_distrib, Finset.prod_const]
-- lw_shift_sq_le_prod
  rw [lw_shift_window hW y]
  set P := W.powerset.filter (fun S => S.Nonempty) with hP
  have hs : ∀ k : ℕ, Real.sqrt r ^ k ≠ 0 := fun k => pow_ne_zero _ (Real.sqrt_pos.2 hr).ne'
  have hsq : ∀ k : ℕ, (Real.sqrt r ^ k) ^ 2 = r ^ k := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hr.le]
  have hterm : ∀ S ∈ P, walsh f S * ∏ i ∈ S, y i =
      (Real.sqrt r ^ S.card * walsh f S) * ((∏ i ∈ S, y i) / Real.sqrt r ^ S.card) := by
    intro S _; field_simp [hs S.card]
  rw [Finset.sum_congr rfl hterm]
  refine (Finset.sum_mul_sq_le_sq_mul_sq P _ _).trans ?_
  have h1 : ∑ S ∈ P, (Real.sqrt r ^ S.card * walsh f S) ^ 2 ≤ noiseStab f r := by
    unfold noiseStab
    simp_rw [mul_pow, hsq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro S hS
      simp only [hP, Finset.mem_filter] at hS
      simp [hS.2]
    · intro S _ _; exact mul_nonneg (pow_nonneg hr.le _) (sq_nonneg _)
  have h2 : ∑ S ∈ P, ((∏ i ∈ S, y i) / Real.sqrt r ^ S.card) ^ 2 = ∏ i ∈ W, (1 + y i ^ 2 / r) - 1 := by
    rw [Finset.sum_congr rfl (fun S _ => lw_sq_prod_div S y hr)]
    exact lw_sum_powerset_prod W (fun i => y i ^ 2 / r)
  rw [← h2]
  exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
`
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lw_sq_prod_div (S : Finset ι) (y : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ((∏ i ∈ S, y i) / Real.sqrt r ^ S.card) ^ 2 = ∏ i ∈ S, (y i ^ 2 / r) := by
  rw [div_pow, ← Finset.prod_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hr.le,
    Finset.prod_div_distrib, Finset.prod_const]

theorem lw_shift_sq_le_prod {W : Finset ι} {f : (ι → Bool) → ℝ} (hW : DepOn W f) (y : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (mlExt f y - mlExt f 0) ^ 2 ≤ noiseStab f r * (∏ i ∈ W, (1 + y i ^ 2 / r) - 1) := by
  rw [lw_shift_window hW y]
  set P := W.powerset.filter (fun S => S.Nonempty) with hP
  have hs : ∀ k : ℕ, Real.sqrt r ^ k ≠ 0 := fun k => pow_ne_zero _ (Real.sqrt_pos.2 hr).ne'
  have hsq : ∀ k : ℕ, (Real.sqrt r ^ k) ^ 2 = r ^ k := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hr.le]
  have hterm : ∀ S ∈ P, walsh f S * ∏ i ∈ S, y i =
      (Real.sqrt r ^ S.card * walsh f S) * ((∏ i ∈ S, y i) / Real.sqrt r ^ S.card) := by
    intro S _; field_simp [hs S.card]
  rw [Finset.sum_congr rfl hterm]
  refine (Finset.sum_mul_sq_le_sq_mul_sq P _ _).trans ?_
  have h1 : ∑ S ∈ P, (Real.sqrt r ^ S.card * walsh f S) ^ 2 ≤ noiseStab f r := by
    unfold noiseStab
    simp_rw [mul_pow, hsq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro S hS
      simp only [hP, Finset.mem_filter] at hS
      simp [hS.2]
    · intro S _ _; exact mul_nonneg (pow_nonneg hr.le _) (sq_nonneg _)
  have h2 : ∑ S ∈ P, ((∏ i ∈ S, y i) / Real.sqrt r ^ S.card) ^ 2 = ∏ i ∈ W, (1 + y i ^ 2 / r) - 1 := by
    rw [Finset.sum_congr rfl (fun S _ => lw_sq_prod_div S y hr)]
    exact lw_sum_powerset_prod W (fun i => y i ^ 2 / r)
  rw [← h2]
  exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end GwExponent.Algebra
