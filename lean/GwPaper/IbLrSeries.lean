-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IbDefs

/-!
# IbLrSeries: the series `Λ(y) = e^{-λ/2} Σ_j (λy/4)^j/(j!(j+1)!)` (package)

`GwQ1.ncx2LR λ y = Σ_j p_j(λ/2) (y⁺/2)^j/(j+1)!` with `p_j(μ) = e^{-μ} μ^j/j!` (`GwQ4/Density.lean`).
* `ib_ibA_nonneg`, `ib_ibA_le`, `ib_summable_ibA`: `0 ≤ ibA z j ≤ z^j/j!` for `z ≥ 0`, hence summable;
* `ib_poisW_term`: `p_j(λ/2) (y/2)^j/(j+1)! = e^{-λ/2} ibA (λy/4) j` for `y ≥ 0`;
* `ib_lrSeries_eq`: `ncx2LR λ y = e^{-λ/2} Σ' j, ibA (λy/4) j` for `y ≥ 0` (= `IbMain.ib_lr_series`);
* `ib_ncx2LR_max`: `ncx2LR λ y = ncx2LR λ (max y 0)` (the definition only sees `y⁺`).

## Proof plan
1. `ib_ibA_nonneg`: `unfold ibA; positivity`.
2. `ib_ibA_le`: `unfold ibA`; `div_le_div_of_nonneg_left (pow_nonneg hz j) (by positivity)` with
   `(j.factorial : ℝ) ≤ j.factorial * (j+1).factorial` from `le_mul_of_one_le_right` and
   `1 ≤ ((j+1).factorial : ℝ)` (`Nat.one_le_cast.2 (Nat.factorial_pos _)`).
3. `ib_summable_ibA`: `Summable.of_nonneg_of_le (ib_ibA_nonneg hz) (ib_ibA_le hz) (Real.summable_pow_div_factorial z)`.
4. `ib_poisW_term`: `unfold GwQ1.poisW ibA`, `rw [max_eq_left hy]`, then `mul_pow`/`div_pow`:
   `(λ/2)^j (y/2)^j = (λy/4)^j` (`← mul_pow`, `ring_nf`); `field_simp` and `ring`.
5. `ib_lrSeries_eq`: `unfold GwQ1.ncx2LR`, `simp_rw [ib_poisW_term _ hy]` (via `tsum_congr`), `tsum_mul_left`.
6. `ib_ncx2LR_max`: `unfold GwQ1.ncx2LR`; `max (max y 0) 0 = max y 0` (`max_eq_left (le_max_right y 0)`), `rfl`/`simp`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ib_ibA_nonneg {z : ℝ} (hz : 0 ≤ z) (j : ℕ) : 0 ≤ ibA z j := by
  unfold ibA
  exact div_nonneg (pow_nonneg hz j) (by positivity)

theorem ib_ibA_le {z : ℝ} (hz : 0 ≤ z) (j : ℕ) : ibA z j ≤ z ^ j / (j.factorial : ℝ) := by
  unfold ibA
  have h1 : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := Nat.one_le_cast.2 (Nat.factorial_pos _)
  have h2 : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have h3 : (j.factorial : ℝ) ≤ (j.factorial : ℝ) * ((j + 1).factorial : ℝ) :=
    le_mul_of_one_le_right h2.le h1
  exact div_le_div_of_nonneg_left (pow_nonneg hz j) h2 h3

theorem ib_summable_ibA {z : ℝ} (hz : 0 ≤ z) : Summable (ibA z) := by
  exact Summable.of_nonneg_of_le (ib_ibA_nonneg hz) (ib_ibA_le hz) (Real.summable_pow_div_factorial z)

theorem ib_poisW_term (lam : ℝ) {y : ℝ} (hy : 0 ≤ y) (j : ℕ) :
    GwQ1.poisW (lam / 2) j * (max y 0 / 2) ^ j / ((j + 1).factorial : ℝ) =
      Real.exp (-(lam / 2)) * ibA (lam * y / 4) j := by
  rw [max_eq_left hy]
  unfold GwQ1.poisW ibA
  have h1 : (j.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [show lam * y / 4 = (lam / 2) * (y / 2) by ring, mul_pow]
  field_simp

theorem ib_lrSeries_eq (lam : ℝ≥0) {y : ℝ} (hy : 0 ≤ y) :
    GwQ1.ncx2LR lam y = Real.exp (-((lam : ℝ) / 2)) * ∑' j : ℕ, ibA ((lam : ℝ) * y / 4) j := by
  unfold GwQ1.ncx2LR
  rw [tsum_congr (fun j => ib_poisW_term (lam : ℝ) hy j), tsum_mul_left]

theorem ib_ncx2LR_max (lam : ℝ≥0) (y : ℝ) : GwQ1.ncx2LR lam y = GwQ1.ncx2LR lam (max y 0) := by
  unfold GwQ1.ncx2LR
  rw [max_eq_left (le_max_right y 0)]

end GwPaper.Ik
