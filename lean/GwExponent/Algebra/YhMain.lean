-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs
import GwExponent.Algebra.YhFinal

/-!
# Part Yh: the extension estimate for the balanced fourth order (interface, frozen by the Ye architect)

Source: `EXTENSION.md` sect. C (second and third paragraphs). Brief: the design notes.
Uses Ya (`YaMain`) and Yd (`YdMain`). Used by Yg. Do NOT change the statement.

* `yh_ext_balanced`: for every source box `[-L, L]³` there are `C, a` such that for every `T ≥ 2` and every
  `f ∈ L¹ ∩ L²` supported in `[-T, T]⁴`, `∫_{[-L,L]³} |E_{(+,-,+,-)} f|³ ≤ C (1 + log T)^a ‖f‖₂³`.

Plan (sect. C, with the mixed-norm interpolation replaced by a level-set argument; a log loss is free):
1. Discard `|H| < T^{-20}` (`H = yeH4 x`, input volume `O(T³ T^{-20})`, `ya_box_trivial`). Split the rest by the sign of `H`
   (reflection `x ↦ -x` of all times maps `H ↦ -H` and the output by `(y₁, y₂, y₃) ↦ (-y₁, y₂, -y₃)`, a measure-preserving
   map of `ℝ³` and of the box) and dyadic `|H| ∈ [2^r, 2^{r+1})`, `O(log T)` classes; rescale `x ↦ x/2^r` to `1 ≤ H ≤ 2`
   (`k = 4`, `q = 3` is scale invariant: `t ↦ Rt` multiplies the input norm by `R²` and the output `L³` norm by `R²`).
   The scaled source box is `[-L 2^r, L 2^r] × ...`; the estimate below is global in `λ`, so the box only enters through
   the discarded pieces.
2. Coordinates `(H, v, s)` with `Y = Hv`, `Z = Hv²/2 + sH³` (Jacobian `H⁴ ∈ [1, 16]`). Let `G(H, v, s)` be the density of
   the image of `f dx` in these coordinates (in the duality form: test functions `φ̂`). By `yd_four_density` and fibre
   Cauchy-Schwarz, `∫ |G|²/W(s) ≤ 32 ‖f‖₂²`, and `|s| ≤ T^{O(1)}` on the support (time support `[-T, T]`, `H ≥ T^{-20}`).
3. `ℰ G := E` of `G` along the surfaces `S_s(H, v) = (H, Hv, Hv²/2 + sH³)`: `‖ℰ G‖₂ ≤ 4‖G‖_{L²}` (`ya_L2_of_density`, the map
   `(H,v,s) ↦ (H, Hv, Hv²/2 + sH³)` is injective with Jacobian `≥ 1`) and, at fixed `s`, `‖ℰ_s G_s‖₆ ≤ C ‖G_s‖_{L²}`
   (`yd_surface_triple` with `g h = s h³`, `ya_ext_mul`, `ya_L2_of_density` on the triple product), hence by Minkowski
   `‖ℰ G‖₆ ≤ C ∫ ‖G_s‖₂ ds`.
4. Level sets instead of mixed-norm interpolation: put `G = ∑_j G 1_{E_j}`, `E_j = {s : ‖G_s‖₂ ∈ [2^j, 2^{j+1})}`; for each
   level `‖ℰ(G1_{E_j})‖₃ ≤ ‖·‖₂^{1/2} ‖·‖₆^{1/2} ≤ C |E_j|^{3/4} 2^j ≤ C' (∫_{E_j} ‖G_s‖₂^{4/3} ds)^{3/4}`; only `O(log T)`
   levels matter (levels below `T^{-30} ‖f‖₂` by the trivial bound, above by `‖G_s‖₂ ≤ ...`); sum with `ya_sum_pieces`.
   Finally `∫ ‖G_s‖₂^{4/3} ds ≤ ‖√W‖_{L⁴[-M,M]}^{4/3} ‖G/√W‖₂^{4/3}` (Hölder) and `yd_W_L2` with `M = T^{O(1)}`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The extension estimate (EXTENSION.md (1)) for the balanced fourth order `(+, -, +, -)`, with a log loss. -/
theorem yh_ext_balanced (L : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ a : ℕ, ∀ T : ℝ, 2 ≤ T → ∀ f : (Fin 4 → ℝ) → ℂ, Integrable f → MemLp f 2 →
      (∀ x, x ∉ yeCube 4 T → f x = 0) →
      ∫⁻ lam in yeBox L, ‖yeExt yeEps4 f lam‖ₑ ^ (3 : ℝ) ≤
        ENNReal.ofReal (C * (1 + Real.log T) ^ a) * (∫⁻ x, ‖f x‖ₑ ^ 2) ^ ((3 : ℝ) / 2) :=
  yh_final L hL

end GwExponent.Algebra
