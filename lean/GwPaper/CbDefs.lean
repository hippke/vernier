-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs

/-!
# Cb: auxiliary definitions (no sorry)

Part Cb (capped second-moment bound on the correlated field, monotonicity in `D`).

* `cbPath X ω`: the path `θ ↦ X θ ω` (an element of `Θ → V4`, product σ-algebra).
* `cbObsMap x`: the 2F observation of a path, so that `obs0 X ω = cbObsMap (cbPath X ω)`.
* `cbAvg h X ω = vol(K)⁻¹ ∫_K h(2F_θ(ω)) dθ`: the K-average of a radial function along the path
  (this is `g` of L-A before taking a measurable version on the observation space).
* `cbHtrBound`: a bound of the truncation `htr` on `[0, ∞)`.
* `cbGarb a b X`: the garbled field `a X(ω) + b X(ω')` on `Ω × Ω` (two independent copies).
* `cbRot a b`: the orthogonal map `(z, w) ↦ (a z + b w, b z - a w)` of `ℝ⁴ × ℝ⁴`.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

/-- The path of a field at the sample point `ω`. -/
def cbPath {Ω : Type*} (X : Θ → Ω → V4) (ω : Ω) : Θ → V4 := fun θ => X θ ω

/-- The 2F observation of a path (zero outside `Kbox`). -/
def cbObsMap (x : Θ → V4) : Obs := Kbox.indicator fun θ => twoF (x θ)

/-- K-average of `h(2F)` along the path of `ω`: `vol(K)⁻¹ ∫_K h(|X_θ(ω)|²) dθ`. -/
def cbAvg {Ω : Type*} (h : ℝ → ℝ) (X : Θ → Ω → V4) (ω : Ω) : ℝ :=
  ((volume Kbox).toReal)⁻¹ * ∫ θ in Kbox, h (twoF (X θ ω))

/-- Bound of `htr ystar what J` on `[0, ∞)` (for non-negative weights). -/
def cbHtrBound (ystar : ℝ) (what : ℕ → ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J, what j * (max ystar 0 / 2) ^ j / ((j + 1).factorial : ℝ)

/-- The garbled field on `Ω × Ω`: `a X_θ(ω) + b X_θ(ω')`. -/
def cbGarb {Ω : Type*} (a b : ℝ) (X : Θ → Ω → V4) : Θ → Ω × Ω → V4 :=
  fun θ q => a • X θ q.1 + b • X θ q.2

/-- The orthogonal map `(z, w) ↦ (a z + b w, b z - a w)` (an involution when `a² + b² = 1`). -/
def cbRot (a b : ℝ) (p : V4 × V4) : V4 × V4 := (a • p.1 + b • p.2, b • p.1 - a • p.2)

end GwPaper.Cr
