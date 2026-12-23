-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDefs

/-!
# VSTAT tolerances (package `SQVstat`)

Source: SQ.md sect. 2.2, Lemma 2.4, and sect. 3 (U1) ("valid answers deviate by ≤ max(1/t, 1/(2√t))").

Statements.
* `vstatTol_nonneg`, `inv_le_vstatTol`, `sqrt_le_vstatTol`: elementary.
* `vstatTol_le`: `vstatTol t p ≤ max (1/t) (1/(2√t))` for `t > 0` and every real `p` (`p(1-p) ≤ 1/4`).
* `vstat_half` (Lemma 2.4): for `p, p' ∈ [0,1]`, `t > 0`: `|p - p'| ≤ vstatTol t p / 2 → |p - p'| ≤ vstatTol t p'`.
  (SQ.md asks `t ≥ 1`; `t > 0` suffices. `p ∈ {0,1}` is covered: then `v = 0 ≤ 1/t`.)

Proof plan.
* `vstatTol_nonneg`: `le_max_of_le_right (Real.sqrt_nonneg _)`. The other two: `le_max_left`, `le_max_right`.
* `vstatTol_le`: `max_le_max le_rfl`; `p(1-p)/t ≤ (1/4)/t` (`div_le_div_of_nonneg_right`, `nlinarith [sq_nonneg (p - 1/2)]`),
  `Real.sqrt_le_sqrt`, and `√((1/4)/t) = 1/(2√t)` (`Real.sqrt_drev`, `Real.sqrt_inv`, `Real.sqrt_mul_self`, `field_simp`).
* `vstat_half`: `d = |p - p'|`, `v = p(1-p)`, `v' = p'(1-p')`, `|v - v'| = d |1 - p - p'| ≤ d`
  (`abs_mul`, `|1 - p - p'| ≤ 1` by `abs_le.2` and the interval bounds).
  Case `v ≤ 1/t`: `√(v/t) ≤ 1/t` (`Real.sqrt_le_left`/`Real.sqrt_le_sqrt` with `v/t ≤ 1/t²` and `√(1/t²) = 1/t`), so
  `vstatTol t p = 1/t` and `d ≤ 1/(2t) ≤ 1/t ≤ vstatTol t p'`.
  Case `v > 1/t`: then `√(v/t) ≥ 1/t`, `vstatTol t p = √(v/t)`, and `√(v/t) ≤ v` (square both sides: `v/t ≤ v²` iff
  `1/t ≤ v`). So `d ≤ v/2`, `v' ≥ v - d ≥ v/2`, `vstatTol t p' ≥ √(v'/t) ≥ √(v/(2t)) ≥ √(v/t)/2 ≥ d`
  (`Real.sqrt_le_sqrt`, `√(x/2) ≥ √x/2` from `(√x/2)² = x/4 ≤ x/2`, `Real.le_sqrt`).
-/

open Finset

namespace GwExponent.Algebra

/-- `√(v/t) ≤ v` once `1/t ≤ v` and `v ≥ 0`. -/
private lemma sqrt_div_le_self {t v : ℝ} (hv0 : 0 ≤ v) (hlt : 1 / t ≤ v) :
    Real.sqrt (v / t) ≤ v := by
  have h1 : v / t ≤ v ^ 2 := by
    calc v / t = v * (1 / t) := by ring
      _ ≤ v * v := mul_le_mul_of_nonneg_left hlt hv0
      _ = v ^ 2 := by ring
  calc Real.sqrt (v / t) ≤ Real.sqrt (v ^ 2) := Real.sqrt_le_sqrt h1
    _ = v := Real.sqrt_sq hv0

/-- `1/t ≤ √(v/t)` once `1/t ≤ v`. -/
private lemma inv_le_sqrt_div {t v : ℝ} (ht : 0 < t) (hlt : 1 / t ≤ v) :
    1 / t ≤ Real.sqrt (v / t) := by
  have hinv : 0 ≤ 1 / t := (one_div_pos.2 ht).le
  have h1 : (1 / t) ^ 2 ≤ v / t := by
    calc (1 / t) ^ 2 = (1 / t) / t := by ring
      _ ≤ v / t := div_le_div_of_nonneg_right hlt ht.le
  calc 1 / t = Real.sqrt ((1 / t) ^ 2) := (Real.sqrt_sq hinv).symm
    _ ≤ Real.sqrt (v / t) := Real.sqrt_le_sqrt h1

/-- `vstatTol t p ≤ √(p(1-p)/t)` once `1/t ≤ p(1-p)`. -/
private lemma vstatTol_le_sqrt {t p : ℝ} (ht : 0 < t) (hlt : 1 / t ≤ p * (1 - p)) :
    vstatTol t p ≤ Real.sqrt (p * (1 - p) / t) := by
  unfold vstatTol
  exact max_le (inv_le_sqrt_div ht hlt) le_rfl

theorem vstatTol_nonneg (t p : ℝ) : 0 ≤ vstatTol t p := by
  unfold vstatTol
  exact le_max_of_le_right (Real.sqrt_nonneg _)

theorem inv_le_vstatTol (t p : ℝ) : 1 / t ≤ vstatTol t p := by
  unfold vstatTol
  exact le_max_left _ _

theorem sqrt_le_vstatTol (t p : ℝ) : Real.sqrt (p * (1 - p) / t) ≤ vstatTol t p := by
  unfold vstatTol
  exact le_max_right _ _

theorem vstatTol_le {t : ℝ} (ht : 0 < t) (p : ℝ) :
    vstatTol t p ≤ max (1 / t) (1 / (2 * Real.sqrt t)) := by
  have h4 : p * (1 - p) / t ≤ (1 / (2 * Real.sqrt t)) ^ 2 := by
    have hp : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have e : (1 / (2 * Real.sqrt t)) ^ 2 = (1 / 4) / t := by
      rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
      ring
    rw [e]
    exact div_le_div_of_nonneg_right hp ht.le
  have hs : Real.sqrt (p * (1 - p) / t) ≤ 1 / (2 * Real.sqrt t) :=
    calc Real.sqrt (p * (1 - p) / t) ≤ Real.sqrt ((1 / (2 * Real.sqrt t)) ^ 2) := Real.sqrt_le_sqrt h4
      _ = 1 / (2 * Real.sqrt t) := Real.sqrt_sq (by positivity)
  unfold vstatTol
  exact max_le_max le_rfl hs

/-- SQ.md Lemma 2.4. -/
theorem vstat_half {t p p' : ℝ} (ht : 0 < t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ p') (hq1 : p' ≤ 1)
    (hd : |p - p'| ≤ vstatTol t p / 2) : |p - p'| ≤ vstatTol t p' := by
  -- `|v - v'| ≤ d`, where `v = p(1-p)` and `v' = p'(1-p')`
  have hv : |p * (1 - p) - p' * (1 - p')| ≤ |p - p'| := by
    have e : p * (1 - p) - p' * (1 - p') = (p - p') * (1 - p - p') := by ring
    have h1 : |1 - p - p'| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [e, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hvt : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  rcases le_or_gt (p * (1 - p)) (1 / t) with hA | hB
  · -- `v ≤ 1/t`: `vstatTol t p ≤ 1/t`, so `d ≤ 1/t ≤ vstatTol t p'`
    have hs : Real.sqrt (p * (1 - p) / t) ≤ 1 / t := by
      have h1 : p * (1 - p) / t ≤ (1 / t) ^ 2 := by
        calc p * (1 - p) / t ≤ (1 / t) / t := div_le_div_of_nonneg_right hA ht.le
          _ = (1 / t) ^ 2 := by ring
      calc Real.sqrt (p * (1 - p) / t) ≤ Real.sqrt ((1 / t) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 1 / t := Real.sqrt_sq (one_div_pos.2 ht).le
    have hle : vstatTol t p ≤ 1 / t := by
      unfold vstatTol
      exact max_le le_rfl hs
    linarith [vstatTol_nonneg t p, inv_le_vstatTol t p']
  · -- `v > 1/t`: `vstatTol t p ≤ √(v/t) ≤ v`, so `d ≤ v/2`, `v' ≥ v/2`
    have hup : vstatTol t p ≤ Real.sqrt (p * (1 - p) / t) := vstatTol_le_sqrt ht hB.le
    have hsv : Real.sqrt (p * (1 - p) / t) ≤ p * (1 - p) := sqrt_div_le_self hvt hB.le
    have hdv : |p - p'| ≤ p * (1 - p) / 2 := by linarith
    have hv' : p * (1 - p) / 2 ≤ p' * (1 - p') := by
      have h1 := le_abs_self (p * (1 - p) - p' * (1 - p'))
      linarith
    -- `√(v/t)/2 ≤ √(v'/t)`
    have hsq0 : 0 ≤ Real.sqrt (p * (1 - p) / t) / 2 := by positivity
    have h5 : (Real.sqrt (p * (1 - p) / t) / 2) ^ 2 ≤ p' * (1 - p') / t := by
      rw [div_pow, Real.sq_sqrt (div_nonneg hvt ht.le)]
      calc p * (1 - p) / t / 2 ^ 2 = (p * (1 - p) / 4) / t := by ring
        _ ≤ p' * (1 - p') / t := div_le_div_of_nonneg_right (by linarith) ht.le
    have h6 : Real.sqrt (p * (1 - p) / t) / 2 ≤ Real.sqrt (p' * (1 - p') / t) :=
      calc Real.sqrt (p * (1 - p) / t) / 2
          = Real.sqrt ((Real.sqrt (p * (1 - p) / t) / 2) ^ 2) := (Real.sqrt_sq hsq0).symm
        _ ≤ Real.sqrt (p' * (1 - p') / t) := Real.sqrt_le_sqrt h5
    linarith [sqrt_le_vstatTol t p']

end GwExponent.Algebra
