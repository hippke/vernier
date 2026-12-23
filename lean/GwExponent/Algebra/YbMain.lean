-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs
import GwExponent.Algebra.YbAssemble

/-!
# Part Yb: local densities of the k-fold signed sums, `k = 3, 4, 5` (interface, frozen by the Ye architect)

Source: `EXTENSION.md` sect. B1 ("Local density"). Brief: the design notes.
The statements are the density bounds of B1 at every scale `R` (B1 works at `R ≈ 1`; the change of variables
`x = c' + R x'` is part of Yb). They are used by Yc. Do NOT change them.

Pieces `yePiece a b m R c δ` (see `YeDefs.lean`): `x a = min`, `x b = max`, diameter in `[R, 2R]`, left endpoint in
`[c, c+R)`, index `m` maximising the distance to the nearer endpoint, that distance in `[δR, 2δR]`.

* `yb_piece_density` (`k = 3, 4`, ANY signs): `F_*(1_piece dx) ≤ 36 R^{k-6} δ⁻¹ · Lebesgue`.
  Plan (B1, corrected): fix the `k - 3` coordinates other than `a, b, m` (range `[c, c+3R]`, length `3R` each). On the
  triple, `F` is `yeSgn·p` summed, a translate of `(x_a, x_b, x_m) ↦ ε_a p(x_a) + ε_b p(x_b) + ε_m p(x_m)`, whose Jacobian
  is `|V|/2` (Vandermonde `V`), and `|V| ≥ (x_b - x_a) · δR · (x_b - x_a)/2 ≥ δR³/2` on the piece. The triple map is
  injective on the ordered region off a null set (NO Bézout needed): for three equal signs the power sums determine the
  multiset (Newton/Vieta) and the order is fixed; for a pattern with one opposite sign `x_-` the elimination gives a
  polynomial of degree ONE in `x_-`, namely `(3y₂ - 3y₁²/2) x_- + (3y₁y₂ - y₁³/2 - 6y₃) = 0` (for the pattern `(+,+,-)`,
  `y` the output), so `x_-` is unique unless `y` lies on a curve, and then `{x₊, x₊'}` is determined by its sum and
  product. Then the area formula for injective maps (`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`).
  Constant: `4 · 3^{k-3} ≤ 36`.
* `yb_piece_density5` (`k = 5`, net sign `≠ 0`): `F_*(1_piece dx) ≤ 1000 R⁻¹ · Lebesgue` (no `δ⁻¹`). Plan (B1,
  "k = 5"): every index other than `m` has nearer-endpoint distance `≤ 2δR` (maximality of `m`); for the two free
  coordinates `u, v`: if both are near the same endpoint, `|u - v| ≤ 4δR`; otherwise `y₁ = s_a u + s_b v + O(20 δR)`
  with group sign sums `s_a + s_b = yeNet ε ≠ 0`, a strip of area `O(δR²)` in `[c, c+3R]²`. Total area `≤ 220 δR²`
  times the triple density `4/(δR³)`.
* `yb_piece_volume`: `|piece| ≤ 2 · 4^{k-3} R^k δ^{k-2}` (all indices other than `a, b` lie within `2δR` of an endpoint).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- B1 density bound for `k = 3, 4` (any signs). -/
theorem yb_piece_density {k : ℕ} (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (ε : Fin k → Bool) {a b m : Fin k}
    (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in yePiece a b m R c δ, φ (yeF ε x) ≤
      ENNReal.ofReal (36 * R ^ ((k : ℝ) - 6) / δ) * ∫⁻ y, φ y := by
  exact yb_piece_density_aux hk3 hk4 ε hab ham hbm hR hδ hδ2 φ hφ

/-- B1 density bound for `k = 5` with nonzero net sign (the strip gain removes `δ⁻¹`). -/
theorem yb_piece_density5 (ε : Fin 5 → Bool) (hε : yeNet ε ≠ 0) {a b m : Fin 5}
    (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in yePiece a b m R c δ, φ (yeF ε x) ≤ ENNReal.ofReal (1000 / R) * ∫⁻ y, φ y := by
  exact yb_piece_density5_aux ε hε hab ham hbm hR hδ hδ2 φ hφ

/-- B1 volume bound `|piece| ≤ 2 · 4^{k-3} R^k δ^{k-2}`. -/
theorem yb_piece_volume {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) {a b m : Fin k}
    (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    volume (yePiece a b m R c δ) ≤ ENNReal.ofReal (2 * 4 ^ (k - 3) * R ^ k * δ ^ (k - 2)) := by
  exact yb_piece_volume_aux hk3 hk5 hab ham hbm hR hδ hδ2

end GwExponent.Algebra
