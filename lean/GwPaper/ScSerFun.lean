-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScDefs

/-!
# Sc package `ScSerFun`: the entire series `scSerFun a z = Σ_k z^k/(k!(k+a)!)`

Statements: summability of the terms (every real `z`), the termwise derivative
`HasDerivAt (scSerFun a) (scSerFun (a+1) z) z`, continuity, nonnegativity and monotonicity for `z ≥ 0`,
and the truncation bound `scSerPart a K z ≤ scSerFun a z` (`z ≥ 0`).

Source: `ScDefs.lean` header (series of `ℓ` and `ℓ'`), the S2 certificate verifier (Bessel `I₁`, `I₂` series).

## Proof plan
* `sc_serTerm_summable`: `|z^k/(k!(k+a)!)| ≤ |z|^k/k!` (because `(k+a)! ≥ 1`), and
  `Real.summable_pow_div_factorial |z|`; use `Summable.of_norm_bounded`.
* `sc_hasDerivAt_serFun`: `hasDerivAt_tsum_of_isPreconnected` (Mathlib, `Analysis/Calculus/SmoothSeries`)
  on `t = Metric.ball 0 R`, `R = |z| + 1`, with `g k w = w^k/(k!(k+a)!)`,
  `g' k w = k w^{k-1}/(k!(k+a)!)`, bound `u k = k R^{k-1}/(k!(k+a)!)` (summable: `≤ R^{k-1}/(k-1)!`,
  or ratio test). Then rewrite `∑' k, g' k z = scSerFun (a+1) z` by `tsum_eq_zero_add` (the `k = 0` term
  vanishes) and `k/k! = 1/(k-1)!`, `(j+1+a)! = (j+(a+1))!` (`Nat.factorial_succ`, `push_cast`, `ring`).
* `sc_continuous_serFun`: `continuous_iff_continuousAt` + `(sc_hasDerivAt_serFun a z).continuousAt`.
* `sc_serFun_nonneg`, `sc_serPart_le_serFun`: `tsum_nonneg`; `sum_le_tsum` with nonneg terms (`z ≥ 0`).
* monotonicity: termwise `pow_le_pow_left` + `Summable.tsum_le_tsum` / `Finset.sum_le_sum`.
-/

open Real Finset

namespace GwPaper.Sg

theorem sc_serTerm_summable (a : ℕ) (z : ℝ) :
    Summable (fun k : ℕ => z ^ k / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |z|) (fun k => ?_)
  have h1 : (1 : ℝ) ≤ ((k + a).factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h0 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (mul_pos h0 (by linarith))]
  apply div_le_div_of_nonneg_left (by positivity) h0
  nlinarith

private theorem sc_ser_deriv_term (a k : ℕ) (w : ℝ) :
    HasDerivAt (fun w : ℝ => w ^ k / ((k.factorial : ℝ) * ((k + a).factorial : ℝ)))
      ((k : ℝ) * w ^ (k - 1) / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))) w := by
  have := (hasDerivAt_pow k w).div_const ((k.factorial : ℝ) * ((k + a).factorial : ℝ))
  simpa [mul_div_assoc] using this

private theorem sc_ser_deriv_bound (a k : ℕ) {R w : ℝ} (hw : |w| ≤ R) :
    ‖(k : ℝ) * w ^ (k - 1) / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))‖
      ≤ R ^ (k - 1) / ((k - 1).factorial : ℝ) := by
  have hR : 0 ≤ R := le_trans (abs_nonneg _) hw
  rcases k with _ | j
  · simp
  · have h1 : (1 : ℝ) ≤ ((j + 1 + a).factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h0 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hf : (((j + 1).factorial : ℕ) : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    simp only [Nat.add_sub_cancel]
    rw [Real.norm_eq_abs, hf]
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have : ((↑(j + 1) : ℝ) * w ^ j / (((j : ℝ) + 1) * (j.factorial : ℝ) * ((j + 1 + a).factorial : ℝ)))
        = w ^ j / ((j.factorial : ℝ) * ((j + 1 + a).factorial : ℝ)) := by
      push_cast; field_simp
    rw [this, abs_div, abs_pow, abs_of_pos (mul_pos h0 (by linarith))]
    apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hw _) h0 (by nlinarith)

theorem sc_hasDerivAt_serFun (a : ℕ) (z : ℝ) : HasDerivAt (scSerFun a) (scSerFun (a + 1) z) z := by
  set R : ℝ := |z| + 1 with hRdef
  have hu : Summable (fun k : ℕ => R ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa using Real.summable_pow_div_factorial R
  have hz : z ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun (k : ℕ) (w : ℝ) =>
      w ^ k / ((k.factorial : ℝ) * ((k + a).factorial : ℝ)))
    (g' := fun (k : ℕ) (w : ℝ) => (k : ℝ) * w ^ (k - 1) / ((k.factorial : ℝ) * ((k + a).factorial : ℝ)))
    hu Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun k y _ => sc_ser_deriv_term a k y)
    (fun k y hy => sc_ser_deriv_bound a k (le_of_lt (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy; exact hy)))
    (Metric.mem_ball_self (by positivity : (0:ℝ) < R)) (sc_serTerm_summable a 0) hz
  have hs : Summable (fun k : ℕ => (k : ℝ) * z ^ (k - 1) / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))) :=
    Summable.of_norm_bounded hu (fun k => sc_ser_deriv_bound a k (by
      have : 0 ≤ |z| := abs_nonneg _
      rw [hRdef]; linarith))
  have e : ∑' k : ℕ, (k : ℝ) * z ^ (k - 1) / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))
      = scSerFun (a + 1) z := by
    rw [hs.tsum_eq_zero_add]
    simp only [scSerFun]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
    refine tsum_congr (fun j => ?_)
    have hf : (((j + 1).factorial : ℕ) : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h0 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have h2 : (j + 1 + a) = j + (a + 1) := by ring
    rw [hf, h2]
    simp only [Nat.add_sub_cancel]
    push_cast
    have : (0 : ℝ) < ((j + (a + 1)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp
  rw [e] at key
  exact key

theorem sc_continuous_serFun (a : ℕ) : Continuous (scSerFun a) := by
  exact continuous_iff_continuousAt.2 fun z => (sc_hasDerivAt_serFun a z).continuousAt

private theorem sc_serTerm_nonneg (a k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ z ^ k / ((k.factorial : ℝ) * ((k + a).factorial : ℝ)) := by positivity

theorem sc_serFun_nonneg (a : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ scSerFun a z := by
  exact tsum_nonneg fun k => sc_serTerm_nonneg a k hz

theorem sc_serPart_nonneg (a K : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ scSerPart a K z := by
  exact Finset.sum_nonneg fun k _ => sc_serTerm_nonneg a k hz

theorem sc_serPart_le_serFun (a K : ℕ) {z : ℝ} (hz : 0 ≤ z) : scSerPart a K z ≤ scSerFun a z := by
  exact (sc_serTerm_summable a z).sum_le_tsum _ (fun k _ => sc_serTerm_nonneg a k hz)

theorem sc_serFun_mono (a : ℕ) {z z' : ℝ} (hz : 0 ≤ z) (hzz : z ≤ z') : scSerFun a z ≤ scSerFun a z' := by
  exact (sc_serTerm_summable a z).tsum_le_tsum (fun k => by
    apply div_le_div_of_nonneg_right (pow_le_pow_left₀ hz hzz k) (by positivity))
    (sc_serTerm_summable a z')

theorem sc_serPart_mono (a K : ℕ) {z z' : ℝ} (hz : 0 ≤ z) (hzz : z ≤ z') :
    scSerPart a K z ≤ scSerPart a K z' := by
  exact Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ hz hzz k) (by positivity)

end GwPaper.Sg
