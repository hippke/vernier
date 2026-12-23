-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbDefs

/-!
# Yb: one opposite sign, the linear elimination (`YbElimMixed`)

Mathematics. Pattern `(+, +, -)` with plus variables `p < p'` and minus variable `q ∉ {p, p'}`, output
`Y₁ = p + p' - q`, `2Y₂ = p² + p'² - q²`, `6Y₃ = p³ + p'³ - q³`. With `A(Y) = 3Y₂ - 3Y₁²/2` and
`B(Y) = 3Y₁Y₂ - Y₁³/2 - 6Y₃` one has the polynomial identities
  `A(Y) = -3 (q - p)(q - p')`   and   `A(Y) q + B(Y) = 0`
(checked with sympy, `yb_check.py`). Hence `A ≠ 0` on configurations with distinct times, and `q`
is the unique root `-B/A` of the LINEAR equation; then `p + p' = Y₁ + q` and `p p' = (Y₁² + 2Y₁q - 2Y₂)/2` fix the pair.
Correction of the note/architect: the exceptional set `A = 0` does not meet the piece at all (`A = -3(q-p)(q-p')`), so
the triple map is injective on the whole ordered piece; no null set is needed.

Proof plan (about 80 lines). Write the hypotheses with the unnormalised sums (as stated: `h2`, `h3` without `/2`, `/6`).
1. Set `Y₁ := p + p' - q`, `S₂ := p² + p'² - q²`, `S₃ := p³ + p'³ - q³` (so `Y₂ = S₂/2`, `Y₃ = S₃/6`);
   `A := 3 * (S₂/2) - 3 * Y₁^2/2`, `B := 3 * Y₁ * (S₂/2) - Y₁^3/2 - 6 * (S₃/6)`.
2. `hA : A = -3 * (q - p) * (q - p')` and `hlin : A * q + B = 0`: `ring` after unfolding.
3. The same identities for `(P, P', Q)` give `A' * Q + B' = 0`, and `A' = A`, `B' = B` by `h1`, `h2`, `h3`
   (rewrite the capital sums into the small ones).
4. `A ≠ 0` (`mul_ne_zero`, `sub_ne_zero.2 hqp` ...); from `A q + B = 0 = A Q + B`: `q = Q` (`mul_left_cancel₀`).
5. `p + p' = P + P'` (`h1`, `q = Q`), `p² + p'² = P² + P'²` (`h2`), so `p p' = P P'` (square the sum, `nlinarith`).
6. `(P - p)(P - p') = P² - (p + p')P + pp' = P² - (P + P')P + PP' = 0` (`ring_nf`, `linear_combination`), so `P = p` or
   `P = p'` (`mul_eq_zero`). If `P = p'` then `P' = p` (sum) and `P < P'` gives `p' < p`, contradicting `p < p'`.
-/

namespace GwExponent.Algebra

/-- The two elimination identities of the pattern `(+, +, -)`: `A(Y) = -3(q - p)(q - p')` and `A(Y) q + B(Y) = 0`. -/
theorem yb_elim_identities (p p' q : ℝ) :
    3 * ((p ^ 2 + p' ^ 2 - q ^ 2) / 2) - 3 * (p + p' - q) ^ 2 / 2 = -3 * (q - p) * (q - p') ∧
    (3 * ((p ^ 2 + p' ^ 2 - q ^ 2) / 2) - 3 * (p + p' - q) ^ 2 / 2) * q +
      (3 * (p + p' - q) * ((p ^ 2 + p' ^ 2 - q ^ 2) / 2) - (p + p' - q) ^ 3 / 2 -
        6 * ((p ^ 3 + p' ^ 3 - q ^ 3) / 6)) = 0 := by
  constructor
  · ring
  · ring

/-- One opposite sign: the ordered plus pair and the minus variable are determined by the three signed power sums. -/
theorem yb_elim_mixed {p p' q P P' Q : ℝ} (hpp : p < p') (hPP : P < P') (hqp : q ≠ p) (hqp' : q ≠ p')
    (h1 : p + p' - q = P + P' - Q) (h2 : p ^ 2 + p' ^ 2 - q ^ 2 = P ^ 2 + P' ^ 2 - Q ^ 2)
    (h3 : p ^ 3 + p' ^ 3 - q ^ 3 = P ^ 3 + P' ^ 3 - Q ^ 3) :
    p = P ∧ p' = P' ∧ q = Q := by
  obtain ⟨hAp, hlin⟩ := yb_elim_identities p p' q
  obtain ⟨-, hlin'⟩ := yb_elim_identities P P' Q
  -- the coefficient A and the constant B written with the capital sums (rewritten by h1, h2, h3)
  have hAeq : 3 * ((p ^ 2 + p' ^ 2 - q ^ 2) / 2) - 3 * (p + p' - q) ^ 2 / 2 =
      3 * ((P ^ 2 + P' ^ 2 - Q ^ 2) / 2) - 3 * (P + P' - Q) ^ 2 / 2 := by
    rw [h1, h2]
  have hBeq : 3 * (p + p' - q) * ((p ^ 2 + p' ^ 2 - q ^ 2) / 2) - (p + p' - q) ^ 3 / 2 -
      6 * ((p ^ 3 + p' ^ 3 - q ^ 3) / 6) =
      3 * (P + P' - Q) * ((P ^ 2 + P' ^ 2 - Q ^ 2) / 2) - (P + P' - Q) ^ 3 / 2 -
      6 * ((P ^ 3 + P' ^ 3 - Q ^ 3) / 6) := by
    rw [h1, h2, h3]
  -- the coefficient A is nonzero, since A = -3 (q - p)(q - p') and q ≠ p, q ≠ p'
  have hne : 3 * ((P ^ 2 + P' ^ 2 - Q ^ 2) / 2) - 3 * (P + P' - Q) ^ 2 / 2 ≠ 0 := by
    rw [← hAeq, hAp]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.2 hqp)) (sub_ne_zero.2 hqp')
  -- A q + B = 0 and A Q + B = 0 give q = Q
  rw [hAeq, hBeq] at hlin
  have hkey : (3 * ((P ^ 2 + P' ^ 2 - Q ^ 2) / 2) - 3 * (P + P' - Q) ^ 2 / 2) * q =
      (3 * ((P ^ 2 + P' ^ 2 - Q ^ 2) / 2) - 3 * (P + P' - Q) ^ 2 / 2) * Q := by
    linear_combination hlin - hlin'
  have hq : q = Q := mul_left_cancel₀ hne hkey
  -- the sums of the plus pair and the product of the plus pair
  have hs : p + p' = P + P' := by linarith
  have hsq : p ^ 2 + p' ^ 2 = P ^ 2 + P' ^ 2 := by
    rw [hq] at h2
    linarith
  have hprod : p * p' = P * P' := by
    linear_combination ((p + p' + P + P') / 2) * hs - (1 / 2 : ℝ) * hsq
  -- (P - p)(P - p') = 0
  have hz : (P - p) * (P - p') = 0 := by
    linear_combination (-P) * hs + hprod
  rcases mul_eq_zero.1 hz with h | h
  · have hp : p = P := by linarith
    exact ⟨hp, by linarith, hq⟩
  · exfalso
    have hPp : P = p' := by linarith
    have hP'p : P' = p := by linarith
    linarith

end GwExponent.Algebra
