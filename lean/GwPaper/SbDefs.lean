-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs
import GwQ9.Radial
import GwQ9.NP
import GwQ4.Gauss

/-!
# Sb: shared definitions of part Sb (fully defined, no sorry)

Frozen interface: `GwPaper/SbMain.lean`. Shared model: `GwPaper/SgDefs.lean`
(`ell`, `rho4`, `obsF`, `capProf`, `capProfD`, `capH0`, `capE`, `sTan`).

## Functions defined here

* `sbBesF a z = Σ_k z^k / (k! (k+a)!)` (so `ell lam y = e^{-lam/2} sbBesF 1 (lam y/4)`, and
  `(sbBesF a)' = sbBesF (a+1)`; `sbBesF a (z²/4) = (2/z)^a I_a(z)`).
* `sbEll1 lam y = e^{-lam/2} (lam/4) sbBesF 2 (lam y/4)`: the derivative of `ell lam` (SbEll).
* `sbRay r = (√r, 0, 0, 0)` and `sbLr lam r = Lmix (isoPrior 4 lam) (sbRay r)`: the radial profile
  of the (real-valued, `GWCeiling.Q11`) mixture likelihood ratio.
* The smoothed cap (construction of `cap_exists` for `t > 0`, `0 < η ≤ t/2`, `t + η ≤ R`):
  - `sbClamp z = max 0 (min 1 z)`;
  - derivative profile `sbCapG = clamp((t-y)/η) ℓ'(y) + clamp((y-t)/η) clamp(R+1-y) s(y+2)/(2 max(y,t)²)`:
    equal to `capProfD` on `(0, t-η] ∪ [t+η, R]`, linear ramps to `0` at the kink `y = t`, cut off to `0`
    beyond `R + 1`; continuous, and `0 ≤ sbCapG ≤ capProfD` pointwise on `y > 0`;
  - radial profile `sbCapH y = ell lam 0 + ∫_0^y sbCapG` (a `C¹` function of `y`);
  - the cap `sbCapFun x = sbCapH (|x|²)`;
  - `sbCapM lam t s = ℓ'(t) + s (t+2)/(2t²)`: a bound for `capProfD` on `y > 0`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

/-- `sbBesF a z = Σ_k z^k / (k! (k+a)!)`. -/
def sbBesF (a : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, z ^ k / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))

/-- The derivative of `ell lam` in `y`. -/
def sbEll1 (lam y : ℝ) : ℝ := Real.exp (-lam / 2) * (lam / 4) * sbBesF 2 (lam * y / 4)

/-- The point `(√r, 0, 0, 0)` of squared norm `r` (for `r ≥ 0`). -/
def sbRay (r : ℝ) : Fin 4 → ℝ := fun i => if i = 0 then Real.sqrt r else 0

/-- Radial profile of the real-valued mixture likelihood ratio of `isoPrior 4 lam`. -/
def sbLr (lam r : ℝ) : ℝ := GWCeiling.Q11.Lmix (GwQ7.isoPrior 4 lam) (sbRay r)

/-- Clamp to `[0, 1]`. -/
def sbClamp (z : ℝ) : ℝ := max 0 (min 1 z)

/-- Continuous derivative profile of the smoothed cap. -/
def sbCapG (lam t s η R y : ℝ) : ℝ :=
  sbClamp ((t - y) / η) * sbEll1 lam y +
    sbClamp ((y - t) / η) * sbClamp (R + 1 - y) * (s * (y + 2) / (2 * max y t ^ 2))

/-- Radial profile of the smoothed cap. -/
def sbCapH (lam t s η R y : ℝ) : ℝ := ell lam 0 + ∫ u in (0 : ℝ)..y, sbCapG lam t s η R u

/-- The smoothed cap on `ℝ⁴`. -/
def sbCapFun (lam t s η R : ℝ) (x : Fin 4 → ℝ) : ℝ := sbCapH lam t s η R (∑ i, x i ^ 2)

/-- Bound for `capProfD` (and `sbCapG`) on `y > 0`. -/
def sbCapM (lam t s : ℝ) : ℝ := sbEll1 lam t + s * (t + 2) / (2 * t ^ 2)

end GwPaper.Sg
