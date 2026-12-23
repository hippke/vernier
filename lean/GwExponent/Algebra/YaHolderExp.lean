-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs

/-!
# Part Ya, package YaHolderExp: exponent arithmetic for Hölder between `L²` and `L⁴`

Statements, for `0 ≤ θ ≤ 1` and `1/q = (1-θ)/2 + θ/4`: `q > 0`; `(1-θ)q/2 + θq/4 = 1`; `θ = 0 ⇒ q = 2`;
`θ = 1 ⇒ q = 4`; for `0 < θ < 1` the exponents `1/((1-θ)q/2)` and `1/(θq/4)` are Hölder conjugate.
Source: `EXTENSION.md` sect. B2 ("Hölder between L² and L⁴, θ = 2 - k/3").

Proof plans (each 3-8 lines).
* `yaHolder_q_pos`: `by_contra h; push_neg at h`; `one_div_nonpos.2 h : 1/q ≤ 0` contradicts `hq` and
  `(1-θ)/2 + θ/4 ≥ 1/4` (`linarith`).
* `yaHolder_exp_sum`: `have hq0 := yaHolder_q_pos ..`; `have : q * (1/q) = 1 := by field_simp`;
  `rw [hq] at this; linarith [this]` after `ring_nf` (the left side is `q * ((1-θ)/2 + θ/4)`).
* `yaHolder_q_zero`, `yaHolder_q_one`: `subst hθ; norm_num at hq`; then `1/q = 1/2` (resp. `1/4`) gives `q = 2` (resp. 4)
  via `one_div` and `inv_eq_iff_eq_inv` or `field_simp at hq; linarith`.
* `yaHolder_conj`: `Real.holderConjugate_one_div (by positivity) (by positivity) hsum`
  (positivity of `(1-θ)*q/2` uses `sub_pos.2 hθ1`, then `div_pos (mul_pos ..) two_pos`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yaHolder_q_pos (q θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hq : 1 / q = (1 - θ) / 2 + θ / 4) :
    0 < q := by
  have h : 0 < 1 / q := by rw [hq]; linarith
  exact one_div_pos.1 h

theorem yaHolder_exp_sum (q θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hq : 1 / q = (1 - θ) / 2 + θ / 4) :
    (1 - θ) * q / 2 + θ * q / 4 = 1 := by
  have hq0 : 0 < q := yaHolder_q_pos q θ hθ0 hθ1 hq
  have h1 : q * (1 / q) = 1 := mul_one_div_cancel hq0.ne'
  rw [hq] at h1
  linear_combination h1

theorem yaHolder_q_zero (q θ : ℝ) (hθ : θ = 0) (hq : 1 / q = (1 - θ) / 2 + θ / 4) : q = 2 := by
  subst hθ
  have h : (1 : ℝ) / q = 1 / 2 := by rw [hq]; norm_num
  have h' : q⁻¹ = (2 : ℝ)⁻¹ := by simpa [one_div] using h
  exact inv_inj.1 h'

theorem yaHolder_q_one (q θ : ℝ) (hθ : θ = 1) (hq : 1 / q = (1 - θ) / 2 + θ / 4) : q = 4 := by
  subst hθ
  have h : (1 : ℝ) / q = 1 / 4 := by rw [hq]; norm_num
  have h' : q⁻¹ = (4 : ℝ)⁻¹ := by simpa [one_div] using h
  exact inv_inj.1 h'

theorem yaHolder_conj (q θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hq0 : 0 < q)
    (hsum : (1 - θ) * q / 2 + θ * q / 4 = 1) :
    Real.HolderConjugate (1 / ((1 - θ) * q / 2)) (1 / (θ * q / 4)) := by
  have ha : 0 < (1 - θ) * q / 2 := div_pos (mul_pos (sub_pos.2 hθ1) hq0) two_pos
  have hb : 0 < θ * q / 4 := div_pos (mul_pos hθ0 hq0) (by norm_num)
  exact Real.holderConjugate_one_div ha hb hsum

end GwExponent.Algebra
