-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Ta package `TaD4PolyA`: polynomial leaf near the minimum of the 4-tap capture

`80/9 ≤ (1 - c u²/2)² · (1/(1/2-u)² + 1/(1/2+u)² + 1/(3/2-u)² + 1/(3/2+u)²)` for `0 ≤ u ≤ 1/5`, `c = 9.8697 > π²`.
Equality at `u = 0` (the 4-tap minimum `80/(9π²)` at `del = 1/2`); the difference (right minus left) is
`4 u² q(u²) / (900000000 (2u-3)²(2u-1)²(2u+1)²(2u+3)²)` with
`q(s) = 5610872337984 s⁴ - 9799569302480 s³ + 13698502585852 s² - 3387700027355 s + 172308600000`
(exact sympy factorisation):
`q` has no root in `s ∈ [0, 1/25]`, `q(0) = 1.72e11`, `q(1/25) ≈ 5.8e10`; the bound's `u²`-coefficient at 0 is
`9.4545 > 0`. Plain real inequality; no `π`.

## Proof plan
`intro`-free: hypotheses `0 ≤ u`, `u ≤ 1/5`. Each denominator is positive (`1/2 - u ≥ 3/10`). Use
`1/(a-u)² + 1/(a+u)² = 2 (a² + u²)/(a² - u²)²` (`field_simp; ring`) and set `s = u²` (`0 ≤ s ≤ 1/25`). Then
`rw [div_add_div _ _ (ne) (ne), le_div_iff₀ (pos)]` (or `field_simp` and `rw [div_le_div_iff]`) to reach the
polynomial inequality `80/9 · den ≤ num`, i.e. `0 ≤ s · q(s)` up to the positive factor; prove `0 ≤ q(s)` on
`[0, 1/25]` by `nlinarith [mul_nonneg hs0 hs0, mul_nonneg hs0 (sub_nonneg.2 hs1), ...]`: e.g.
`q(s) ≥ 172308600000 - 3387700027355 s - 9799569302480 s³ ≥ 172308600000 - 135508001094 - 627172435 > 0` on
`[0, 1/25]` (drop the positive `s²`, `s⁴` terms; `s³ ≤ s²/25 ≤ s/625`; the bound is decreasing in `s`). Then `positivity` for the factor `s`.
-/

namespace GwPaper.Ct

theorem ta_d4_polyA (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 5) :
    80 / 9 ≤ (1 - 98697 / 10000 * u ^ 2 / 2) ^ 2 *
      (1 / (1 / 2 - u) ^ 2 + 1 / (1 / 2 + u) ^ 2 + 1 / (3 / 2 - u) ^ 2 + 1 / (3 / 2 + u) ^ 2) := by
  have ha : (1 / 2 - u) ≠ 0 := by intro h; linarith
  have hb : (1 / 2 + u) ≠ 0 := by intro h; linarith
  have hc : (3 / 2 - u) ≠ 0 := by intro h; linarith
  have hd : (3 / 2 + u) ≠ 0 := by intro h; linarith
  have hs0 : 0 ≤ u ^ 2 := sq_nonneg u
  have hs1 : u ^ 2 ≤ 1 / 25 := by nlinarith
  have hq : 0 ≤ 5610872337984 * (u ^ 2) ^ 4 - 9799569302480 * (u ^ 2) ^ 3
      + 13698502585852 * (u ^ 2) ^ 2 - 3387700027355 * (u ^ 2) + 172308600000 := by
    generalize u ^ 2 = s at hs0 hs1
    have h2 : 0 ≤ s ^ 2 := sq_nonneg s
    have h3 : s ^ 3 ≤ s / 625 := by nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs1), mul_nonneg h2 (sub_nonneg.2 hs1)]
    have h4 : 0 ≤ s ^ 4 := by positivity
    nlinarith
  have hden : 0 < (1 / 4 - u ^ 2) ^ 2 * (9 / 4 - u ^ 2) ^ 2 := by
    have : 0 < 1 / 4 - u ^ 2 := by linarith
    have : 0 < 9 / 4 - u ^ 2 := by linarith
    positivity
  have e : (1 - 98697 / 10000 * u ^ 2 / 2) ^ 2 *
      (1 / (1 / 2 - u) ^ 2 + 1 / (1 / 2 + u) ^ 2 + 1 / (3 / 2 - u) ^ 2 + 1 / (3 / 2 + u) ^ 2) - 80 / 9
      = u ^ 2 * (5610872337984 * (u ^ 2) ^ 4 - 9799569302480 * (u ^ 2) ^ 3
      + 13698502585852 * (u ^ 2) ^ 2 - 3387700027355 * (u ^ 2) + 172308600000)
        / (57600000000 * ((1 / 4 - u ^ 2) ^ 2 * (9 / 4 - u ^ 2) ^ 2)) := by
    have h1 : (1 / 4 - u ^ 2) ≠ 0 := by nlinarith
    have h2 : (9 / 4 - u ^ 2) ≠ 0 := by nlinarith
    have e1 : 1 / (1 / 2 - u) ^ 2 + 1 / (1 / 2 + u) ^ 2
        = 2 * (1 / 4 + u ^ 2) / (1 / 4 - u ^ 2) ^ 2 := by
      rw [div_add_div _ _ (pow_ne_zero 2 ha) (pow_ne_zero 2 hb),
        div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)) (pow_ne_zero 2 h1)]
      ring
    have e2 : 1 / (3 / 2 - u) ^ 2 + 1 / (3 / 2 + u) ^ 2
        = 2 * (9 / 4 + u ^ 2) / (9 / 4 - u ^ 2) ^ 2 := by
      rw [div_add_div _ _ (pow_ne_zero 2 hc) (pow_ne_zero 2 hd),
        div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hd)) (pow_ne_zero 2 h2)]
      ring
    rw [add_assoc, e1, e2]
    generalize u ^ 2 = s at h1 h2
    have hX : (1 / 4 - s) ^ 2 ≠ 0 := pow_ne_zero 2 h1
    have hY : (9 / 4 - s) ^ 2 ≠ 0 := pow_ne_zero 2 h2
    generalize hXd : (1 / 4 - s) ^ 2 = X at hX
    generalize hYd : (9 / 4 - s) ^ 2 = Y at hY
    field_simp
    subst hXd hYd
    ring
  have : 0 ≤ (1 - 98697 / 10000 * u ^ 2 / 2) ^ 2 *
      (1 / (1 / 2 - u) ^ 2 + 1 / (1 / 2 + u) ^ 2 + 1 / (3 / 2 - u) ^ 2 + 1 / (3 / 2 + u) ^ 2) - 80 / 9 := by
    rw [e]; positivity
  linarith

end GwPaper.Ct
