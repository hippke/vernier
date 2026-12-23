-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): equal power sums of two ordered triples (all signs equal)

Difficulty: medium.

Statement: if `x < z < y`, `x' < z' < y'` and `x^k + y^k + z^k = x'^k + y'^k + z'^k` for
`k = 1, 2, 3`, then `x = x'`, `y = y'`, `z = z'`.

Plan (Newton identities by hand). From the three power sums, the elementary symmetric functions
agree: `e₁ = p₁`, `e₂ = (p₁² - p₂)/2`, `e₃ = (p₁³ - 3 p₁ p₂ + 2 p₃)/6` (`ring_nf`/`linear_combination`).
Hence for every real `T`: `(T - x)(T - y)(T - z) = (T - x')(T - y')(T - z')` (`ring_nf` + the three
equalities, or `linear_combination`). At `T = x'` the right side vanishes, so `x' ∈ {x, y, z}`
(`mul_eq_zero`); similarly for `y'`, `z'`, and symmetrically `x, y, z ∈ {x', y', z'}`.
With the strict orders the only consistent assignment is the identity (case analysis + `linarith`).
-/

namespace GwExponent.Algebra

/-- A product `(t - a)(t - b)(t - c)` that vanishes means `t` is one of `a`, `b`, `c`. -/
private lemma mem_of_root_three {a b c t : ℝ} (h : (t - a) * (t - b) * (t - c) = 0) :
    t = a ∨ t = b ∨ t = c := by
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem eq_of_powsum_same {x y z x' y' z' : ℝ} (hxz : x < z) (hzy : z < y) (hxz' : x' < z')
    (hzy' : z' < y') (h1 : x + y + z = x' + y' + z')
    (h2 : x ^ 2 + y ^ 2 + z ^ 2 = x' ^ 2 + y' ^ 2 + z' ^ 2)
    (h3 : x ^ 3 + y ^ 3 + z ^ 3 = x' ^ 3 + y' ^ 3 + z' ^ 3) :
    x = x' ∧ y = y' ∧ z = z' := by
  -- Newton identities: the second and third elementary symmetric functions agree.
  have he2 : x * y + y * z + z * x = x' * y' + y' * z' + z' * x' := by
    linear_combination ((x + y + z) + (x' + y' + z')) / 2 * h1 - h2 / 2
  have he3 : x * y * z = x' * y' * z' := by
    linear_combination
      (((x + y + z) ^ 2 + (x + y + z) * (x' + y' + z') + (x' + y' + z') ^ 2
          - 3 * (x' ^ 2 + y' ^ 2 + z' ^ 2)) / 6) * h1
        - ((x + y + z) / 2) * h2 + (1 / 3) * h3
  -- Hence the two cubics in `T` coincide.
  have key : ∀ T : ℝ, (T - x) * (T - y) * (T - z) = (T - x') * (T - y') * (T - z') := by
    intro T
    linear_combination (-T ^ 2) * h1 + T * he2 - he3
  -- Each primed root is a root of the unprimed cubic.
  have hx'm : (x' - x) * (x' - y) * (x' - z) = 0 := by
    rw [key x']; ring
  have hy'm : (y' - x) * (y' - y) * (y' - z) = 0 := by
    rw [key y']; ring
  have hz'm : (z' - x) * (z' - y) * (z' - z) = 0 := by
    rw [key z']; ring
  -- Since x' < z' < y' and {x, z, y} is strictly ordered, only the identity matches.
  rcases mem_of_root_three hx'm with h4 | h4 | h4 <;>
    rcases mem_of_root_three hy'm with h5 | h5 | h5 <;>
    rcases mem_of_root_three hz'm with h6 | h6 | h6 <;>
    refine ⟨?_, ?_, ?_⟩ <;> linarith

end GwExponent.Algebra
