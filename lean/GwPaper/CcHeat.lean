-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcHeatSum
import GwPaper.CcCoefUniq

/-!
# CcHeat: Laguerre polynomials are eigenfunctions of the radial Mehler kernel (package)

Statement `cc_heat`: for `v, z ∈ ℝ⁴`, `r² + s² = 1`, `|v|² = r² |z|²` and every `n`:
`E_{W ~ eta4} L_n(|v + s W|²/2) = r^{2n} L_n(|z|²/2)`.
(With `v = Rcov(g)ᵀ z`, `r = |g|`: `E[L_n(x') | Z = z] = |g|^{2n} L_n(x)`, the Mehler relation behind U5 Lemma I2.)

## Proof plan
`CcCoefUniq.cc_coef_unique` with `δ = 1/4`, `a n = ∫ L_n(|v + s w|²/2) d eta4`, `b n = r^{2n} L_n(|z|²/2)`,
`F t = e^{-(y t r²)/(1-tr²)}/(1-tr²)²`, `y = twoF z / 2`:
* `ha`: CcHeatSum `cc_heat_sum` (`t ∈ Ioo (-1/4) (1/4)` gives `|t| < 1/4`, `abs_lt`).
* `hb`: CcGenFun `cc_lag_genfun y (t := t * r^2)` (`|t r²| ≤ |t| < 1` since `r² ≤ 1` from `hrs`), and
  `L_n(y) (t r²)^n = (r^{2n} L_n(y)) t^n` (`mul_pow`, `pow_mul`, `ring`) via `HasSum` congruence (`funext` + `ring`).
Then `congrFun` at `n`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cc_heat {v z : V4} {r s : ℝ} (hrs : r ^ 2 + s ^ 2 = 1) (hv : twoF v = r ^ 2 * twoF z) (n : ℕ) :
    ∫ w, lagL n (twoF (v + s • w) / 2) ∂eta4 = r ^ (2 * n) * lagL n (twoF z / 2) := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hr0 : 0 ≤ r ^ 2 := sq_nonneg r
  have ha : ∀ t ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4),
      HasSum (fun m : ℕ => (∫ w, lagL m (twoF (v + s • w) / 2) ∂eta4) * t ^ m)
        (Real.exp (-(twoF z / 2 * (t * r ^ 2)) / (1 - t * r ^ 2)) / (1 - t * r ^ 2) ^ 2) := by
    intro t ht
    have ht' : |t| < 1 / 4 := abs_lt.mpr ⟨ht.1, ht.2⟩
    exact cc_heat_sum hrs hv ht'
  have hb : ∀ t ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4),
      HasSum (fun m : ℕ => r ^ (2 * m) * lagL m (twoF z / 2) * t ^ m)
        (Real.exp (-(twoF z / 2 * (t * r ^ 2)) / (1 - t * r ^ 2)) / (1 - t * r ^ 2) ^ 2) := by
    intro t ht
    have ht' : |t| < 1 / 4 := abs_lt.mpr ⟨ht.1, ht.2⟩
    have habs : |t * r ^ 2| < 1 := by
      have h1 : |t * r ^ 2| ≤ |t| := by
        rw [abs_mul, abs_of_nonneg hr0]
        exact mul_le_of_le_one_right (abs_nonneg t) hr2
      linarith
    have hg := cc_lag_genfun (twoF z / 2) habs
    convert hg using 1
    funext m
    rw [mul_pow, pow_mul]
    ring
  have key := cc_coef_unique (a := fun m : ℕ => ∫ w, lagL m (twoF (v + s • w) / 2) ∂eta4)
    (b := fun m : ℕ => r ^ (2 * m) * lagL m (twoF z / 2)) (δ := 1 / 4)
    (F := fun t : ℝ => Real.exp (-(twoF z / 2 * (t * r ^ 2)) / (1 - t * r ^ 2)) / (1 - t * r ^ 2) ^ 2)
    (by norm_num) ha hb
  exact congrFun key n

end GwPaper.Cr
