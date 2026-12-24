-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwQ2.Model
import GwQ2.Numbers
import GwQ4.Density
import GwQ6.Mono
import GwQ1.MaxTest

/-!
# Group Ik: shared definitions (independent-cell ceiling numbers and depth conventions)

Paper, Sect. 4.1, Table 1 rows 1-3, Sect. 2.1.

All definitions are complete (no `sorry`) and reuse the objects of the existing libraries, so that the group's
theorems connect to `GwQ1` (max test, `chiSf`, `poisW`, `Qtail`, `ncx2`, `lamOf`), `GwQ2`/`GwQ6` (the population
model `nullLaw nCells chi4`, `altLaw nCells chi4 (Qpop D)`, `bestPower`) and `GwQ4` (`ncx2LR`).

## The model (unchanged from GwQ2/GwQ6)
`n` independent cells, null law `chi4` per cell; alternative: a uniformly random cell carries the population law
`Qpop D` (non-central `χ²₄(λ(D,c))`, `c ~ U(0,1)`, `λ(D,c) = R(D) g(c)`). `altLam n λ` is the same model with the
orientation fixed (planted law `ncx2 λ`); the population power is the `c`-average of the `altLam` powers.

## Capped (Winsorised) likelihood ratio, Eq. (capped)
For the single-orientation model the likelihood ratio of one cell is `Λ = ncx2LR λ` (increasing in `y`).
For a cap point `t` the capped ratio is `capW λ t y = min (Λ y) (Λ t)` (cap level `τ = Λ t`),
`capMean = E₀ capW`, `capSq = E₀ capW²`, and
`capBound n α λ t = (1 - capMean) + α capMean + √(α(1-α)) √((capSq - capMean²)/n)`
is the right-hand side of `GWCeiling.integral_test_indepCellMixture_le_truncated_cov` for this `w`.
(The paper's displayed Eq. (capped), `α + E₀[(Λ-τ)₊] + …`, is weaker by `α E₀[(Λ-τ)₊]`; see the design notes of part Ik.)

## Explicit upper bound `capUpper` (finite sums, `exp`, `sqrt`)
`capUpper n α λ t J` replaces `capMean` by the finite lower bound `cdfLo + lrLo · chiSf 1 t` and `capSq` by the
finite upper bound `sqUp + lrUp² · chiSf 1 t` (series truncated at `J` with explicit geometric tail bounds);
when the side conditions of the tail bounds fail it is `1` (trivial). Group Ib proves
`min 1 (capBound …) ≤ min 1 (capUpper …)`; group Ic evaluates `capUpper` on orientation nodes by kernel computation.

## Max-statistic depth conventions (Sect. 2.1)
`maxSize n t` is the exact size of the max test `{∃ i, t < Y i}` on `n` null cells, `sigDet D t` the population
average of the signal-cell detection probability `P(ncx2 λ(D,c) > t)`, and `maxDepth n α x` the largest depth at
which some max test of size `≤ α` detects a fraction `x` of the population (as `sSup`).
`npDepth n α x` is the same for the best test of all (`GwQ6.bestPower`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

/-! ## Model -/

/-- Number of independent cells of the paper, `N = 4.1177·10^22` (`GwQ2.nCells`). -/
abbrev nCells : ℕ := GwQ2.nCells

/-- Single-orientation alternative: a uniformly random cell has law `ncx2 λ`, the others `chi4`. -/
abbrev altLam (n : ℕ) (lam : ℝ≥0) : Measure (Fin n → ℝ) :=
  GwQ2.altLaw n GwQ2.chi4 (GwQ1.ncx2 lam)

/-- The orientation node `λ(D, c)` as an `ℝ≥0` (it is `≥ 0` for every `D, c`). -/
def lamNN (D c : ℝ) : ℝ≥0 := ⟨GwQ1.lamOf D c, GwQ1.lamOf_nonneg D c⟩

/-! ## Capped likelihood ratio -/

/-- Capped one-cell likelihood ratio, cap level `Λ(t)`: `w(y) = min (Λ y) (Λ t)`, `Λ = ncx2LR λ`. -/
def capW (lam : ℝ≥0) (t y : ℝ) : ℝ := min (GwQ1.ncx2LR lam y) (GwQ1.ncx2LR lam t)

/-- `E₀[w]` under the null cell law `chi4`. -/
def capMean (lam : ℝ≥0) (t : ℝ) : ℝ := ∫ y, capW lam t y ∂GwQ2.chi4

/-- `E₀[w²]` under the null cell law `chi4`. -/
def capSq (lam : ℝ≥0) (t : ℝ) : ℝ := ∫ y, (capW lam t y) ^ 2 ∂GwQ2.chi4

/-- Right-hand side of the capped level-`α` covariance bound (sharp form of Eq. (capped)) for `n` cells. -/
def capBound (n : ℕ) (α : ℝ) (lam : ℝ≥0) (t : ℝ) : ℝ :=
  (1 - capMean lam t) + α * capMean lam t +
    Real.sqrt (α * (1 - α)) * Real.sqrt ((capSq lam t - capMean lam t ^ 2) / (n : ℝ))

/-! ## Explicit finite bounds -/

/-- Coefficients of `₀F₁(;2;z)²`: `cSq n = Σ_{j ≤ n} 1/(j!(j+1)!(n-j)!(n-j+1)!)`. -/
def cSq (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), 1 / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) *
    ((n - j).factorial : ℝ) * ((n - j + 1).factorial : ℝ))

/-- Lower bound of `ncx2LR λ t` (`t ≥ 0`): `e^{-λ/2} Σ_{j<J} z^j/(j!(j+1)!)`, `z = λt/4`. -/
def lrLo (lam t : ℝ) (J : ℕ) : ℝ :=
  Real.exp (-(lam / 2)) * ∑ j ∈ range J, (lam * t / 4) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))

/-- Upper bound of `ncx2LR λ t` (`t ≥ 0`, valid when `z < (J+1)(J+2)`):
`e^{-λ/2} (Σ_{j<J} z^j/(j!(j+1)!) + z^J/(J!(J+1)!) / (1 - z/((J+1)(J+2))))`. -/
def lrUp (lam t : ℝ) (J : ℕ) : ℝ :=
  Real.exp (-(lam / 2)) * (∑ j ∈ range J, (lam * t / 4) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) +
    (lam * t / 4) ^ J / ((J.factorial : ℝ) * ((J + 1).factorial : ℝ)) /
      (1 - (lam * t / 4) / (((J : ℝ) + 1) * ((J : ℝ) + 2))))

/-- Lower bound of the non-central CDF `P(ncx2 λ ≤ t) = 1 - Qtail t λ`: `Σ_{j<J} p_j(λ/2) (1 - chiSf (j+1) t)`. -/
def cdfLo (lam t : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ range J, GwQ1.poisW (lam / 2) j * (1 - GwQ1.chiSf (j + 1) t)

/-- Upper bound of `∫_{y ≤ t} Λ² dchi4` (valid when `t ≤ J + 3` and `λt < (J+2)(J+3)`):
`e^{-λ} (Σ_{n<J} cSq n (λ/2)^n (n+1)! (1 - chiSf (n+1) t) + tail)`,
`tail = 8 e^{-t/2} (t/2)² (λt)^J / ((J+1)!(J+2)!) / (1 - λt/((J+2)(J+3)))`. -/
def sqUp (lam t : ℝ) (J : ℕ) : ℝ :=
  Real.exp (-lam) * (∑ n ∈ range J, cSq n * (lam / 2) ^ n * ((n + 1).factorial : ℝ) *
      (1 - GwQ1.chiSf (n + 1) t) +
    8 * Real.exp (-(t / 2)) * (t / 2) ^ 2 * (lam * t) ^ J /
      (((J + 1).factorial : ℝ) * ((J + 2).factorial : ℝ)) / (1 - lam * t / (((J : ℝ) + 2) * ((J : ℝ) + 3))))

/-- Side conditions of the tail bounds in `lrUp` and `sqUp`. -/
def capCond (lam t : ℝ) (J : ℕ) : Prop :=
  0 ≤ lam ∧ 0 ≤ t ∧ lam * t / 4 < ((J : ℝ) + 1) * ((J : ℝ) + 2) ∧ t ≤ (J : ℝ) + 3 ∧
    lam * t < ((J : ℝ) + 2) * ((J : ℝ) + 3)

open Classical in
/-- Explicit upper bound for `capBound n α λ t` (finite sums, `exp`, `sqrt`); `1` if `capCond` fails. -/
def capUpper (n : ℕ) (α lam t : ℝ) (J : ℕ) : ℝ :=
  if capCond lam t J then
    (1 - (cdfLo lam t J + lrLo lam t J * GwQ1.chiSf 1 t)) +
      α * (cdfLo lam t J + lrLo lam t J * GwQ1.chiSf 1 t) +
      Real.sqrt (α * (1 - α)) * Real.sqrt ((sqUp lam t J + lrUp lam t J ^ 2 * GwQ1.chiSf 1 t) / (n : ℝ))
  else 1

/-! ## Depth conventions -/

/-- Exact size of the max test `{∃ i, t < Y i}` on `n` iid `chi4` cells (`GwQ1.nullLaw n`). -/
def maxSize (n : ℕ) (t : ℝ) : ℝ := (GwQ1.nullLaw n).real (GwQ1.maxTest n t)

/-- Population-averaged signal-cell detection probability of the threshold `t` at depth `D`:
`∫_0^1 P(ncx2 λ(D,c) > t) dc`. -/
def sigDet (D t : ℝ) : ℝ := ∫ c in (0 : ℝ)..1, (GwQ1.ncx2 (lamNN D c)).real (Set.Ioi t)

/-- Max-statistic depth `D_x(α)`: the largest depth at which some max test of size `≤ α` on `n` cells detects
the planted cell for a fraction `x` of the population. -/
def maxDepth (n : ℕ) (α x : ℝ) : ℝ :=
  sSup {D : ℝ | 0 < D ∧ ∃ t : ℝ, 0 ≤ t ∧ maxSize n t ≤ α ∧ x ≤ sigDet D t}

/-- Neyman-Pearson (best-test) depth: the largest depth at which some test of size `≤ α` reaches population
power `x` in the GwQ2/GwQ6 model (`GwQ6.bestPower`). -/
def npDepth (n : ℕ) (α x : ℝ) : ℝ :=
  sSup {D : ℝ | 0 < D ∧ x ≤ GwQ6.bestPower n D α}

end GwPaper.Ik
