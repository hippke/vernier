-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs
import GwQ4.Gauss

/-!
# Td: shared definitions of sub-part Td (group Ct; statistics of a stage, ladder power)

Fully defined, no `sorry`. Used by the `Td*` packages (plans in their headers and in the design notes of part Td).
* `tdProj e z`: the coordinates `(⟨e_j, z⟩)_j` of `z` in a finite family `e` (for an orthonormal family: the
  orthogonal projection onto its span, in coordinates). `td_law_proj` is the law of `‖tdProj e (Z + s)‖²`.
* `abelT a J μ`: the truncated Abel (summation-by-parts) form of the Poisson mixture `Σ_j poisW μ j · a_j`:
  `a_0 + Σ_{j<J} (a_{j+1} - a_j) · P(Pois(μ) > j)`. For nondecreasing `a` each term is nondecreasing in `μ`, and the
  forms converge to the mixture (`TdAbelForm`, `TdAbelLim`); this gives the monotonicity of the miss in the
  non-centrality without differentiating a series.
* `ladderInt`: the integrand `1 - Σ_k β_k(c)` of the ladder power (`β_k = ofReal (betaLat ...)`), in `ℝ≥0∞`.
-/

open MeasureTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

/-- Coordinates of `z` along the family `e`: `tdProj e z = (⟨e_j, z⟩)_j ∈ ℝ^k`. -/
def tdProj {M k : ℕ} (e : Fin k → EuclideanSpace ℝ (Fin M)) (z : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j => inner ℝ (e j) z)

/-- Truncated Abel form of the Poisson mixture `Σ_j poisW μ j · a j`:
`a 0 + Σ_{j<J} (a (j+1) - a j) · (1 - Σ_{i ≤ j} poisW μ i)`. -/
def abelT (a : ℕ → ℝ) (J : ℕ) (μ : ℝ) : ℝ :=
  a 0 + ∑ j ∈ range J, (a (j + 1) - a j) * (1 - ∑ i ∈ range (j + 1), GwQ1.poisW μ i)

/-- The ladder-power integrand at orientation `c`: `1 - Σ_{k ≤ K} ofReal (betaLat n (dk k) (x k) (L k) D c ...)`. -/
def ladderInt (K n : ℕ) (dk : ℕ → ℕ) (x L amp μ σ : ℕ → ℝ) (D c : ℝ) : ℝ≥0∞ :=
  1 - ∑ k ∈ range (K + 1), ENNReal.ofReal (betaLat n (dk k) (x k) (L k) D c (amp k) (μ k) (σ k))

end GwPaper.Ct
