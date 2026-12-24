-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# TcOctAbs: the l¹ bound of the truncated octahedron (package of sub-part Tc, group Ct)

Statement `tc_truncOct_l1`: every `x ∈ truncOct` has `|x₀| + |x₁| + |x₂| ≤ 3/2` (the four hexagonal-face constraints
`|x₀ ± x₁ ± x₂| ≤ 3/2` cover all eight sign patterns, since `|-z| = |z|`).
Used by `TcOctSupp` (support function of `truncOct`).

Proof plan (10-25 lines): `obtain ⟨-, h1, h2, h3, h4⟩ := hx`; unfold with `abs_le` at `h1 h2 h3 h4` (each gives two
linear inequalities); case on the signs of `x 0, x 1, x 2` (`rcases le_total 0 (x i)` three times, `abs_of_nonneg`,
`abs_of_nonpos`); each of the 8 cases closes by `linarith` (e.g. `x₀, x₁ ≥ 0 ≥ x₂` uses `x₀ + x₁ - x₂ ≤ 3/2`).
Alternatively `cases abs_cases (x 0)` etc. then `linarith`.
-/

namespace GwPaper.Ct

theorem tc_truncOct_l1 (x : Fin 3 → ℝ) (hx : x ∈ truncOct) : |x 0| + |x 1| + |x 2| ≤ 3 / 2 := by
  obtain ⟨-, h1, h2, h3, h4⟩ := hx
  obtain ⟨p1, q1⟩ := abs_le.mp h1
  obtain ⟨p2, q2⟩ := abs_le.mp h2
  obtain ⟨p3, q3⟩ := abs_le.mp h3
  obtain ⟨p4, q4⟩ := abs_le.mp h4
  rcases abs_cases (x 0) with ⟨e0, f0⟩ | ⟨e0, f0⟩ <;>
    rcases abs_cases (x 1) with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;>
    rcases abs_cases (x 2) with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
    linarith

end GwPaper.Ct
