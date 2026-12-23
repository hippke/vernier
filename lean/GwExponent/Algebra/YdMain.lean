-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs
import GwExponent.Algebra.YdSurface
import GwExponent.Algebra.YdFour
import GwExponent.Algebra.YdWmeas
import GwExponent.Algebra.YdWL2

/-!
# Part Yd: densities for the balanced fourth order (interface, frozen by the Ye architect)

Source: `EXTENSION.md` sect. A (opposite signs: "any surface `(h, hv, hv²/2 + g(h))`")
and sect. C (first paragraph: the density bound with the weight `W` and `‖W‖_{L²[-M,M]}`). Brief: the design notes.
Used by Yh. Do NOT change the statements.
The proofs are one-line calls of the Yd packages (designer Yd).

* `yd_surface_triple`: for ANY measurable `g`, the triple convolution of the image of `{h > 0}` under
  `yeSurf g` has density `≤ 4π²`. Plan: the proof of `Footprint/TripleDensity.lean` (`triple_density`, the case
  `g h = h³/24`) verbatim: at fixed `h₁, h₂, h₃` the term `∑ g(hᵢ)` is a translation of the third coordinate.
  Its private lemmas must be re-proved (copy them into Yd files under new names).
* `yd_four_density`: on `1 ≤ H ≤ 2` the image of Lebesgue measure on `ℝ⁴` under `yeF yeEps4` (pattern `(+,-,+,-)`)
  has density `≤ √2 H⁻² W(s) ≤ 2 W(s)`, `s = yeS y`. Plan (sect. C, checked by the architect): pair coordinates
  `hᵢ = x_{2i} - x_{2i+1}`, `vᵢ = (x_{2i} + x_{2i+1})/2` (Jacobian 1, `p(x₀) - p(x₁) = cubicP (h₁, v₁)`), `h₁ = h`,
  `h₂ = H - h`; eliminating the weighted mean, `Z - Y²/(2H) = (h₁h₂/(2H)) u² + (h₁³ + h₂³)/24` with `u = v₁ - v₂`,
  Jacobian `|H|` from `(v₁, v₂)` to `(Y, u)`; the `u`-integral of `δ(a - b u²)` is `1/√|ab|`; substitute `h = H z`.
  `(z³ + (1-z)³)/24 = 1/96 + (z - 1/2)²/8`.
* `yd_W_measurable`, `yd_W_L2`: `W` is measurable and `∫_{-M}^{M} W² ≤ C_w (1 + log M)³` (`M ≥ 2`). Plan (sect. C):
  `W(s) = c ∫_{v>0} [v |v - 1/32| |s - 1/96 - v|]^{-1/2} dv` after `v = (z - 1/2)²/8`; locally `L²` by Young's
  inequality with two `L^{4/3}` functions (or by a direct estimate of the log singularities at `s = 1/96`, `s = 1/24`);
  for `|s| > 10`, `W(s) = O(log(2+|s|)/√|s|)`. Numerics: `w_check.py`
  (`∫_{-M}^M W² ≈ 858, 1548, 2519, 3821` for `M = 1, 10, 100, 1000`; `W(s)√|s|` grows like `log |s|`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Triple convolution density `≤ 4π²` for every surface `(h, hv, hv²/2 + g h)`, `h > 0`. -/
theorem yd_surface_triple (g : ℝ → ℝ) (hg : Measurable g) (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ q₁ in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q₂ in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q₃ in {q : ℝ × ℝ | 0 < q.1},
      φ (yeSurf g q₁ + yeSurf g q₂ + yeSurf g q₃) ≤ ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ y, φ y :=
  yd_surface_triple' g hg φ hφ

/-- The balanced four-time density on `1 ≤ H ≤ 2` is at most `2 W(s)`. -/
theorem yd_four_density (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in {x : Fin 4 → ℝ | 1 ≤ yeH4 x ∧ yeH4 x ≤ 2}, φ (yeF yeEps4 x) ≤
      ENNReal.ofReal 2 * ∫⁻ y in {y : ℝ × ℝ × ℝ | 1 ≤ y.1 ∧ y.1 ≤ 2}, φ y * yeW (yeS y) :=
  yd_four_density' φ hφ

/-- `W` is measurable. -/
theorem yd_W_measurable : Measurable yeW :=
  yd_W_measurable'

/-- `‖W‖²_{L²[-M, M]} ≤ C_w (1 + log M)³`. -/
theorem yd_W_L2 : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ M : ℝ, 2 ≤ M →
    ∫⁻ s in Set.Icc (-M) M, yeW s ^ 2 ≤ ENNReal.ofReal (Cw * (1 + Real.log M) ^ 3) :=
  ⟨3 * 10 ^ 6, by norm_num, yd_W_L2'⟩

end GwExponent.Algebra
