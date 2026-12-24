-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs

/-!
# IbDefs: local definitions of sub-part Ib (group Ik)

Complete definitions (no `sorry`), used only inside the `Ib*` packages; the frozen interface `IbMain` states
everything with the definitions of `IkDefs` only.

* `ibA z j = z^j/(j!(j+1)!)`: the terms of `₀F₁(;2;z)`; `ncx2LR λ y = e^{-λ/2} Σ_j ibA (λy/4) j` for `y ≥ 0`.
* `ibSqTerm λ t n = cSq n (λ/2)^n (n+1)! (1 - chiSf (n+1) t)`: the `n`-th term of
  `e^{λ} ∫_{y ≤ t} Λ² dchi4`.
* `ibSqB λ t n = (λt)^n/((n+1)!(n+2)!)`: the dominating sequence of the tail of that series.
* `ibSqInt λ t = ∫_{y ≤ t} Λ² dchi4` (`Λ = ncx2LR λ`).

The `rfl` lemmas `ib_lrLo_eq`, `ib_lrUp_eq` restate `lrLo`, `lrUp` with `ibA`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

/-- Terms of `₀F₁(;2;z) = Σ_j z^j/(j!(j+1)!)`. -/
def ibA (z : ℝ) (j : ℕ) : ℝ := z ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))

/-- `n`-th term of the series of `e^{λ} ∫_{y ≤ t} Λ² dchi4`. -/
def ibSqTerm (lam t : ℝ) (n : ℕ) : ℝ :=
  cSq n * (lam / 2) ^ n * ((n + 1).factorial : ℝ) * (1 - GwQ1.chiSf (n + 1) t)

/-- Dominating sequence of the tail: `(λt)^n/((n+1)!(n+2)!)`. -/
def ibSqB (lam t : ℝ) (n : ℕ) : ℝ :=
  (lam * t) ^ n / (((n + 1).factorial : ℝ) * ((n + 2).factorial : ℝ))

/-- Truncated second moment `∫_{y ≤ t} Λ² dchi4`. -/
def ibSqInt (lam : ℝ≥0) (t : ℝ) : ℝ :=
  ∫ y in Set.Iic t, (GwQ1.ncx2LR lam y) ^ 2 ∂GwQ2.chi4

theorem ib_lrLo_eq (lam t : ℝ) (J : ℕ) :
    lrLo lam t J = Real.exp (-(lam / 2)) * ∑ j ∈ range J, ibA (lam * t / 4) j := rfl

theorem ib_lrUp_eq (lam t : ℝ) (J : ℕ) :
    lrUp lam t J = Real.exp (-(lam / 2)) * (∑ j ∈ range J, ibA (lam * t / 4) j +
      ibA (lam * t / 4) J / (1 - (lam * t / 4) / (((J : ℝ) + 1) * ((J : ℝ) + 2)))) := rfl

theorem ib_sqUp_eq (lam t : ℝ) (J : ℕ) :
    sqUp lam t J = Real.exp (-lam) * (∑ n ∈ range J, ibSqTerm lam t n +
      8 * Real.exp (-(t / 2)) * (t / 2) ^ 2 * ibSqB lam t J /
        (1 - lam * t / (((J : ℝ) + 2) * ((J : ℝ) + 3)))) := by
  unfold sqUp ibSqTerm ibSqB
  rw [mul_div_assoc (8 * Real.exp (-(t / 2)) * (t / 2) ^ 2)]

end GwPaper.Ik
