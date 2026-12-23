-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcCoord

/-!
# Yc package `YcBox2Alg`: the output box of a pair sum (algebra of `Y - X²/(4s)`)

Statements (`s = yeNet ε ≠ 0`, `X = y₁/R`, `Y = y₂/R²`):
* `yc_box2_identity`: for reals with `s ≠ 0`, `X = s(j+l) + V`, `Y = s(j²+l²)/2 + j U + l U' + W`, `V = U + U'`:
  `Y - X²/(4s) - s(j-l)²/4 = (j-l)(U - U')/2 + W - V²/(4s)`.
* `yc_box2_mem`: for `k ≤ 5`, `R > 0`, `x ∈ yePiece a b m R (jR) δ`, `x' ∈ yePiece a b m R (lR) δ`:
  `yeF ε x + yeF ε x' ∈ ycBox2 ε R j l`, i.e. `|X - s(j+l)| ≤ 30` and
  `|Y - X²/(4s) - s(j-l)²/4| ≤ 15 |j - l| + 270`.

Source: EXTENSION.md B2 ("a point of the sum of boxes j and l has `X = s(j+l) + O(1)` and
`Y - X²/(4s) = s(j-l)²/4 + O(1 + |j-l|)`"), checked by the architect and here (exact identity above; numerics
`box_check.py`: worst ratio 0.79 of the bound).

Proof plan:
* `yc_box2_identity`: `subst` the two equations; `field_simp`; `ring`.
* `yc_box2_mem`: `simp only [ycBox2, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add]`. Apply `yc_piece_scaled` to `x`
  (with `j`) and to `x'` (with `l`): `y₁/R = (sj + U₁) + (sl + U₁')` (`add_div`) and
  `y₂/R² = (sj²/2 + jU₁ + U₂) + (sl²/2 + lU₁' + U₂')`, with `|U₁|, |U₁'| ≤ 3k ≤ 15`, `|U₂|, |U₂'| ≤ 9k/2 ≤ 45/2`.
  First conjunct: `X - s(j+l) = U₁ + U₁'`, `abs_add`, `linarith`.
  Second conjunct: by `yc_box2_identity` (with `U = U₁`, `U' = U₁'`, `W = U₂ + U₂'`) the quantity equals
  `(j-l)(U₁-U₁')/2 + (U₂+U₂') - (U₁+U₁')²/(4s)`. Bound the three terms:
  `|(j-l)(U₁-U₁')/2| ≤ |j-l| · 15` (`abs_mul`, `abs_sub`), `|U₂+U₂'| ≤ 45`,
  `(U₁+U₁')²/(4|s|) ≤ 900/4 = 225` (`|U₁+U₁'| ≤ 30`, `sq_abs`, `1 ≤ |s|` from `yc_net_abs`, `div_le_div_of_nonneg_left`).
  Total `≤ 15|j-l| + 270`; `abs_sub_le`/`abs_add` and `linarith`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_box2_identity {s j l U U' W X Y : ℝ} (hs : s ≠ 0) (hX : X = s * (j + l) + (U + U'))
    (hY : Y = s * (j ^ 2 + l ^ 2) / 2 + j * U + l * U' + W) :
    Y - X ^ 2 / (4 * s) - s * (j - l) ^ 2 / 4 = (j - l) * (U - U') / 2 + W - (U + U') ^ 2 / (4 * s) := by
  subst hX hY
  field_simp
  ring

/-- Real-arithmetic core of `yc_box2_mem`: with `|U₁|, |U₁'| ≤ 15` and `|U₂|, |U₂'| ≤ 45/2`, the pair sum
`(sj + U₁) + (sl + U₁')` (first coordinate) and `(sj²/2 + jU₁ + U₂) + (sl²/2 + lU₁' + U₂')` (second coordinate)
satisfy the two box inequalities. -/
private theorem yc_box2_arith {s j l U₁ U₁' U₂ U₂' : ℝ} (hs : 1 ≤ |s|) (hU₁ : |U₁| ≤ 15)
    (hU₁' : |U₁'| ≤ 15) (hU₂ : |U₂| ≤ 45 / 2) (hU₂' : |U₂'| ≤ 45 / 2) :
    |(s * j + U₁ + (s * l + U₁')) - s * (j + l)| ≤ 30 ∧
      |(s * j ^ 2 / 2 + j * U₁ + U₂ + (s * l ^ 2 / 2 + l * U₁' + U₂')) - (s * j + U₁ + (s * l + U₁')) ^ 2 / (4 * s)
        - s * (j - l) ^ 2 / 4| ≤ 15 * |j - l| + 270 := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, abs_zero] at hs
    linarith
  have hX : s * j + U₁ + (s * l + U₁') = s * (j + l) + (U₁ + U₁') := by ring
  have hY : s * j ^ 2 / 2 + j * U₁ + U₂ + (s * l ^ 2 / 2 + l * U₁' + U₂') =
      s * (j ^ 2 + l ^ 2) / 2 + j * U₁ + l * U₁' + (U₂ + U₂') := by ring
  have hid := yc_box2_identity hs0 hX hY
  have hU₁a := abs_le.mp hU₁
  have hU₁b := abs_le.mp hU₁'
  have hU₂a := abs_le.mp hU₂
  have hU₂b := abs_le.mp hU₂'
  refine ⟨?_, ?_⟩
  · have e1 : s * j + U₁ + (s * l + U₁') - s * (j + l) = U₁ + U₁' := by ring
    rw [e1, abs_le]
    constructor <;> linarith
  · rw [hid]
    -- the three terms
    have hd : |U₁ - U₁'| ≤ 30 := by
      rw [abs_le]
      constructor <;> linarith
    have hA : |(j - l) * (U₁ - U₁') / 2| ≤ 15 * |j - l| := by
      calc |(j - l) * (U₁ - U₁') / 2| = |j - l| * |U₁ - U₁'| / 2 := by
            rw [abs_div, abs_mul, abs_two]
        _ ≤ |j - l| * 30 / 2 := by gcongr
        _ = 15 * |j - l| := by ring
    have hB : |U₂ + U₂'| ≤ 45 := by
      rw [abs_le]
      constructor <;> linarith
    have hh : |U₁ + U₁'| ≤ 30 := by
      rw [abs_le]
      constructor <;> linarith
    have hsq : (U₁ + U₁') ^ 2 ≤ 900 := by
      have := sq_abs (U₁ + U₁')
      nlinarith [abs_nonneg (U₁ + U₁')]
    have h4s : |4 * s| = 4 * |s| := by
      rw [abs_mul]
      norm_num
    have hC : |(U₁ + U₁') ^ 2 / (4 * s)| ≤ 225 := by
      rw [abs_div, abs_of_nonneg (sq_nonneg _), h4s, div_le_iff₀ (by linarith)]
      linarith
    have hT : |(j - l) * (U₁ - U₁') / 2 + (U₂ + U₂') - (U₁ + U₁') ^ 2 / (4 * s)| ≤
        |(j - l) * (U₁ - U₁') / 2| + |U₂ + U₂'| + |(U₁ + U₁') ^ 2 / (4 * s)| := by
      have t1 := abs_add_le ((j - l) * (U₁ - U₁') / 2 + (U₂ + U₂')) (-((U₁ + U₁') ^ 2 / (4 * s)))
      have t2 := abs_add_le ((j - l) * (U₁ - U₁') / 2) (U₂ + U₂')
      rw [abs_neg, ← sub_eq_add_neg] at t1
      linarith
    linarith

theorem yc_box2_mem {k : ℕ} (hk5 : k ≤ 5) (ε : Fin k → Bool) (hε : yeNet ε ≠ 0) {a b m : Fin k}
    {R δ : ℝ} (hR : 0 < R) (j l : ℤ) {x x' : Fin k → ℝ} (hx : x ∈ yePiece a b m R ((j : ℝ) * R) δ)
    (hx' : x' ∈ yePiece a b m R ((l : ℝ) * R) δ) : yeF ε x + yeF ε x' ∈ ycBox2 ε R j l := by
  obtain ⟨h1, h2, h3, h4⟩ := yc_piece_scaled ε hR j hx
  obtain ⟨g1, g2, g3, g4⟩ := yc_piece_scaled ε hR l hx'
  have hk : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
  have hs : 1 ≤ |(yeNet ε : ℝ)| := yc_net_abs ε hε
  have hU₁ : |∑ i, yeSgn (ε i) * (x i / R - j)| ≤ 15 := by linarith
  have hU₁' : |∑ i, yeSgn (ε i) * (x' i / R - l)| ≤ 15 := by linarith
  have hU₂ : |∑ i, yeSgn (ε i) * ((x i / R - j) ^ 2 / 2)| ≤ 45 / 2 := by linarith
  have hU₂' : |∑ i, yeSgn (ε i) * ((x' i / R - l) ^ 2 / 2)| ≤ 45 / 2 := by linarith
  simp only [ycBox2, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, add_div]
  rw [h1, g1, h2, g2]
  exact yc_box2_arith hs hU₁ hU₁' hU₂ hU₂'

end GwExponent.Algebra
