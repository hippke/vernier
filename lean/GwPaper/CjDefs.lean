-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdDefs

/-!
# Cj: shared definitions for the outside-core facts of Cd (no sorry)

Normalised coordinates `y = (a, b, c)` of `CdDefs`: `cdG y = ½∫_{-1}^{1} e^{iφ_y(s)} ds`, `φ_y(s) = a s + b s² + c s³`,
`φ_y' = a + 2 b s + 3 c s²`, `φ_y'' = 2 b + 6 c s`.

* `cjm k y = ½ ∫_{-1}^{1} φ_y^k` (moments of the phase), `cjP16 y = Σ_{j ≤ 8} (-1)^j/(2j)! · E(φ_y(s) - φ_y(t))^{2j}`
  written through `cjm` (binomial expansion, `s, t` iid uniform): the directional main-lobe bound `‖cdG y‖² ≤ cjP16 y`
  (`cos ≤ T₁₆`).
* `CjPieceOK y α β ℓ`: the six piece types of Lemma S (the U6 overlap-integral notes, §1): on `[α, β]` the integral `∫_α^β e^{iφ_y}` has norm
  `≤ ℓ` (trivial; monotone `|φ'|` with a 2-sublevel certificate, four orientations; root piece with `|φ''| ≥ λ`,
  `λ ℓ² ≥ 16`). All conditions are explicit polynomial inequalities in `v` (no hidden input).
* `CjBoxSupCert lo hi`: on the closed box `[lo, hi]` every point is inside the radial shell bound region
  (`cdV ≤ 8613/10000`, covered by `cdP`) or has `‖cdG‖ ≤ 43/50`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Derivative of the phase in `s`. -/
def cjDPhi (y : Θ) (v : ℝ) : ℝ := y 0 + 2 * y 1 * v + 3 * y 2 * v ^ 2

/-- Second derivative of the phase in `s`. -/
def cjDDPhi (y : Θ) (v : ℝ) : ℝ := 2 * y 1 + 6 * y 2 * v

/-- Phase moments `½ ∫_{-1}^{1} φ_y(s)^k ds`. -/
def cjm (k : ℕ) (y : Θ) : ℝ := (1 / 2) * ∫ s in (-1 : ℝ)..1, cdPhi y s ^ k

/-- `E (φ_y(s) - φ_y(t))^n` for `s, t` iid uniform on `[-1,1]`, by the binomial formula in the moments. -/
def cjDmom (n : ℕ) (y : Θ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1) ^ k * cjm k y * cjm (n - k) y

/-- Directional main-lobe bound `E T₁₆(φ_y(s) - φ_y(t))`, `T₁₆(u) = Σ_{j ≤ 8} (-1)^j u^{2j}/(2j)!`. -/
def cjP16 (y : Θ) : ℝ :=
  ∑ j ∈ Finset.range 9, (-1) ^ j / ((2 * j).factorial : ℝ) * cjDmom (2 * j) y

/-- Taylor polynomial `T₁₆(u) = Σ_{j ≤ 8} (-1)^j u^{2j}/(2j)!` (an upper bound of `cos`). -/
def cjT16 (u : ℝ) : ℝ := ∑ j ∈ Finset.range 9, (-1) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ)

/-- The piece types of Lemma S on `[α, β]` with bound `ℓ` (see the header). -/
def CjPieceOK (y : Θ) (α β ℓ : ℝ) : Prop :=
  α ≤ β ∧ 0 ≤ ℓ ∧
  (β - α ≤ ℓ ∨
   -- `φ' > 0`, `φ'' ≥ 0`: `|φ'|` non-decreasing, 2-sublevel set from `α` shorter than `ℓ`
   ((∀ v ∈ Icc α β, 0 < cjDPhi y v ∧ 0 ≤ cjDDPhi y v) ∧ 2 ≤ cdPhi y (α + ℓ) - cdPhi y α) ∨
   -- `φ' < 0`, `φ'' ≤ 0`: `|φ'|` non-decreasing
   ((∀ v ∈ Icc α β, cjDPhi y v < 0 ∧ cjDDPhi y v ≤ 0) ∧ 2 ≤ cdPhi y α - cdPhi y (α + ℓ)) ∨
   -- `φ' > 0`, `φ'' ≤ 0`: `|φ'|` non-increasing, sublevel set measured from `β`
   ((∀ v ∈ Icc α β, 0 < cjDPhi y v ∧ cjDDPhi y v ≤ 0) ∧ 2 ≤ cdPhi y β - cdPhi y (β - ℓ)) ∨
   -- `φ' < 0`, `φ'' ≥ 0`: `|φ'|` non-increasing
   ((∀ v ∈ Icc α β, cjDPhi y v < 0 ∧ 0 ≤ cjDDPhi y v) ∧ 2 ≤ cdPhi y (β - ℓ) - cdPhi y β) ∨
   -- root piece: `|φ''| ≥ λ > 0` with constant sign, `λ ℓ² ≥ 16`
   (∃ lam : ℝ, 0 < lam ∧ 16 ≤ lam * ℓ ^ 2 ∧
      ((∀ v ∈ Icc α β, lam ≤ cjDDPhi y v) ∨ (∀ v ∈ Icc α β, cjDDPhi y v ≤ -lam))))

/-- Sup certificate of a closed box: every point is in the `cdP` shell region or has `‖cdG‖ ≤ 43/50`. -/
def CjBoxSupCert (lo hi : Θ) : Prop :=
  ∀ y : Θ, (∀ i, lo i ≤ y i ∧ y i ≤ hi i) → cdV y ≤ 8613 / 10000 ∨ ‖cdG y‖ ≤ 43 / 50

/-- Radius of the analytic shell: `cdP v ≤ (43/50)²` for `cdRc² ≤ v ≤ 8613/10000`. -/
def cjVsh : ℝ := 8613 / 10000

/-- Lower edge of the cubic far field (`c ≥ 9`: `|G| ≤ 2.495/(3c)^{1/3} ≤ 0.832`). -/
def cjC1 : ℝ := 9

end GwPaper.Cr
