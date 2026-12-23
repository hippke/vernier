-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs
import GwExponent.Algebra.YcFinal

/-!
# Part Yc: the extension estimate for `k = 3, 4, 5` with nonzero net sign (interface, frozen by the Ye architect)

Source: `EXTENSION.md` sect. B (B1 + B2), with the replacement of B2's machinery described
below. Brief: the design notes. Uses Ya (`YaMain`) and Yb (`YbMain`). Used by Yg. Do NOT change the statement.

* `yc_ext_nonbalanced`: for every source box `[-L, L]³` there are `C, a` such that for `k ∈ {3,4,5}`, every sign pattern
  with `∑ εᵢ ≠ 0`, every `T ≥ 2` and every `f ∈ L¹ ∩ L²` supported in `[-T, T]ᵏ`,
  `∫_{[-L,L]³} |E_k f|^{12/k} ≤ C (1 + log T)^a ‖f‖₂^{12/k}`.

Plan (deviates from the note: NO Hausdorff-Young, NO Fourier cut-offs, NO interpolation of `ℓ²(Lᵖ)` maps):
1. Decompose `[-T, T]ᵏ` (up to a null set) into the classes `(a, b, m, R = 2^r, δ = 2^{-s})` with
   `T^{-20} ≤ R ≤ 2T`, `T^{-20} ≤ δ ≤ 1/2`, each class the disjoint union over translations `c ∈ Rℤ` of the pieces
   `yePiece a b m R c δ` (disjointify with `disjointed`; subsets inherit Yb's bounds). The rest (diameter `< T^{-20}` or
   relative third-point distance `< T^{-20}`) has volume `≤ C T^{-15}` and is discarded by `ya_box_trivial`.
2. For one class `Q` with kernel `f_Q`: `‖E f_Q‖₂² ≤ sup ρ_Q ‖f_Q‖₂²` and `‖E f_Q‖₄⁴ = ‖E_{F⊕F}(f_Q⊗f_Q)‖₂² ≤
   sup (ρ_Q * ρ_Q) ‖f_Q‖₂⁴` (`ya_L2_of_density`, `ya_ext_mul`). Density of the class: on the piece with translation
   `c = jR` the first output coordinate is `s·jR + O(kR)` (`s = yeNet ε ≠ 0`), so at most `O(k)` pieces contribute at a
   point: `sup ρ_Q ≤ O(1) · (Yb bound)`. Pair sums: with `X = y₁/R`, `Y = y₂/R²`, a point of the sum of the pieces
   `j, l` has `X = s(j + l) + O(1)` and `Y - X²/(4s) = s(j - l)²/4 + O(1 + |j - l|)` (EXTENSION.md B2, checked), so
   `O(1)` pairs `(j, l)` contribute: `sup(ρ_Q * ρ_Q) ≤ O(1) · max_{j,l} sup(ρ_j * ρ_l) ≤ O(1) |piece| · sup ρ` (Yb).
3. `‖E f_Q‖_q ≤ ‖E f_Q‖₂^{1-θ} ‖E f_Q‖₄^θ` with `θ = 2 - k/3` (`ya_holder_two_four`); the powers of `R` cancel exactly
   (scale invariance) and the powers of `δ` cancel or are nonnegative: `k = 3`: `(δ·δ⁻¹)^{1/4}`; `k = 4`:
   `(δ⁻¹)^{1/6} (δ)^{1/6}`; `k = 5`: `1 · (δ³)^{1/12}`.
4. Sum the `O(k³ log² T)` classes (`ya_sum_pieces`): `(1 + log T)^a` with `a = 4` suffices for the `q`-th power.

Sub-part design (Yc designer): packages `YcMeas` ... `YcFinal`;
the proof below is `yc_final` (`YcFinal.lean`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The extension estimate (EXTENSION.md (1)) for `k = 3, 4, 5` and nonzero net sign, with a log loss. -/
theorem yc_ext_nonbalanced (L : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ a : ℕ, ∀ (k : ℕ), 3 ≤ k → k ≤ 5 → ∀ ε : Fin k → Bool, yeNet ε ≠ 0 →
      ∀ T : ℝ, 2 ≤ T → ∀ f : (Fin k → ℝ) → ℂ, Integrable f → MemLp f 2 →
        (∀ x, x ∉ yeCube k T → f x = 0) →
        ∫⁻ lam in yeBox L, ‖yeExt ε f lam‖ₑ ^ ((12 : ℝ) / k) ≤
          ENNReal.ofReal (C * (1 + Real.log T) ^ a) * (∫⁻ x, ‖f x‖ₑ ^ 2) ^ ((6 : ℝ) / k) := by
  exact yc_final L hL

end GwExponent.Algebra
