-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8InjSame
import GwExponent.Algebra.Box8InjMixed

/-!
# Box8 (part C): `G3 ε` is injective on the ordered region, for every sign triple

Difficulty: medium.

Statement: `Set.InjOn (G3 ε) {x | x 0 < x 2 ∧ x 2 < x 1}`.

Plan: write `G3 ε x d` with `Fin.sum_univ_three` (coordinates `d = 0, 1, 2` give the three power
sums; `congrFun h d`). Case split on `ε 0, ε 1, ε 2 : Bool` (8 cases; `esgn true = 1`,
`esgn false = -1`). If all three signs agree (after multiplying the equations by `-1` when they are
all `false`), apply `eq_of_powsum_same` with `(x, y, z) = (x 0, x 1, x 2)`. Otherwise exactly one
sign differs ("odd" variable), and `eq_of_powsum_mixed` applies (again up to a global sign) with:
* odd `x 2`: pair `(x 0, x 1)`, `z = x 2`;
* odd `x 1`: pair `(x 0, x 2)`, `z = x 1`;
* odd `x 0`: pair `(x 2, x 1)`, `z = x 0`;
the order of the pair and `(z - x)(z - y) ≠ 0` follow from `x 0 < x 2 < x 1` (`mul_ne_zero`,
`sub_ne_zero`). Finish with `funext i; fin_cases i`.
-/

namespace GwExponent.Algebra

/-- Three coordinate equalities give equality of the triples. -/
private lemma eq_of_coords {x x' : Fin 3 → ℝ} (h0 : x 0 = x' 0) (h1 : x 1 = x' 1)
    (h2 : x 2 = x' 2) : x = x' := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem G3_injOn (ε : Fin 3 → Bool) : Set.InjOn (G3 ε) {x | x 0 < x 2 ∧ x 2 < x 1} := by
  rintro x ⟨hx0, hx2⟩ x' ⟨hx0', hx2'⟩ h
  -- the three signed power sums, coordinate by coordinate
  have e1 : esgn (ε 0) * x 0 + esgn (ε 1) * x 1 + esgn (ε 2) * x 2
      = esgn (ε 0) * x' 0 + esgn (ε 1) * x' 1 + esgn (ε 2) * x' 2 := by
    simpa [G3, Fin.sum_univ_three] using congrFun h 0
  have e2 : esgn (ε 0) * x 0 ^ 2 + esgn (ε 1) * x 1 ^ 2 + esgn (ε 2) * x 2 ^ 2
      = esgn (ε 0) * x' 0 ^ 2 + esgn (ε 1) * x' 1 ^ 2 + esgn (ε 2) * x' 2 ^ 2 := by
    simpa [G3, Fin.sum_univ_three] using congrFun h 1
  have e3 : esgn (ε 0) * x 0 ^ 3 + esgn (ε 1) * x 1 ^ 3 + esgn (ε 2) * x 2 ^ 3
      = esgn (ε 0) * x' 0 ^ 3 + esgn (ε 1) * x' 1 ^ 3 + esgn (ε 2) * x' 2 ^ 3 := by
    simpa [G3, Fin.sum_univ_three] using congrFun h 2
  -- the eight sign patterns (in `Bool` order, `false` first)
  cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;>
    simp [esgn, h0, h1, h2] at e1 e2 e3
  · -- all signs negative: `Same` applied to the negated sums
    obtain ⟨a, b, c⟩ := eq_of_powsum_same (x := x 0) (y := x 1) (z := x 2)
      (x' := x' 0) (y' := x' 1) (z' := x' 2) hx0 hx2 hx0' hx2'
      (by linarith) (by linarith) (by linarith)
    exact eq_of_coords a b c
  · -- odd `x 2`: pair `(x 0, x 1)`, `z = x 2`
    obtain ⟨a, b, c⟩ := eq_of_powsum_mixed (x := x 0) (y := x 1) (z := x 2)
      (x' := x' 0) (y' := x' 1) (z' := x' 2) (by linarith) (by linarith)
      ((mul_neg_of_pos_of_neg (by linarith) (by linarith)).ne)
      ((mul_neg_of_pos_of_neg (by linarith) (by linarith)).ne)
      (by linarith) (by linarith) (by linarith)
    exact eq_of_coords a b c
  · -- odd `x 1`: pair `(x 0, x 2)`, `z = x 1`
    obtain ⟨a, b, c⟩ := eq_of_powsum_mixed (x := x 0) (y := x 2) (z := x 1)
      (x' := x' 0) (y' := x' 2) (z' := x' 1) hx0 hx0'
      ((mul_pos (by linarith) (by linarith)).ne')
      ((mul_pos (by linarith) (by linarith)).ne')
      (by linarith) (by linarith) (by linarith)
    exact eq_of_coords a c b
  · -- odd `x 0`: pair `(x 2, x 1)`, `z = x 0`
    obtain ⟨a, b, c⟩ := eq_of_powsum_mixed (x := x 2) (y := x 1) (z := x 0)
      (x' := x' 2) (y' := x' 1) (z' := x' 0) hx2 hx2'
      ((mul_pos_of_neg_of_neg (by linarith) (by linarith)).ne')
      ((mul_pos_of_neg_of_neg (by linarith) (by linarith)).ne')
      (by linarith) (by linarith) (by linarith)
    exact eq_of_coords c b a
  · -- odd `x 0`: pair `(x 2, x 1)`, `z = x 0`
    obtain ⟨a, b, c⟩ := eq_of_powsum_mixed (x := x 2) (y := x 1) (z := x 0)
      (x' := x' 2) (y' := x' 1) (z' := x' 0) hx2 hx2'
      ((mul_pos_of_neg_of_neg (by linarith) (by linarith)).ne')
      ((mul_pos_of_neg_of_neg (by linarith) (by linarith)).ne')
      (by linarith) (by linarith) (by linarith)
    exact eq_of_coords c b a
  · -- odd `x 1`: pair `(x 0, x 2)`, `z = x 1`
    obtain ⟨a, b, c⟩ := eq_of_powsum_mixed (x := x 0) (y := x 2) (z := x 1)
      (x' := x' 0) (y' := x' 2) (z' := x' 1) hx0 hx0'
      ((mul_pos (by linarith) (by linarith)).ne')
      ((mul_pos (by linarith) (by linarith)).ne')
      (by linarith) (by linarith) (by linarith)
    exact eq_of_coords a c b
  · -- odd `x 2`: pair `(x 0, x 1)`, `z = x 2`
    obtain ⟨a, b, c⟩ := eq_of_powsum_mixed (x := x 0) (y := x 1) (z := x 2)
      (x' := x' 0) (y' := x' 1) (z' := x' 2) (by linarith) (by linarith)
      ((mul_neg_of_pos_of_neg (by linarith) (by linarith)).ne)
      ((mul_neg_of_pos_of_neg (by linarith) (by linarith)).ne)
      (by linarith) (by linarith) (by linarith)
    exact eq_of_coords a b c
  · -- all signs positive: `Same`
    obtain ⟨a, b, c⟩ := eq_of_powsum_same (x := x 0) (y := x 1) (z := x 2)
      (x' := x' 0) (y' := x' 1) (z' := x' 2) hx0 hx2 hx0' hx2'
      (by linarith) (by linarith) (by linarith)
    exact eq_of_coords a b c

end GwExponent.Algebra
