-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwTabPt
import GwPaper.YwDigitLaw
import GwExponent.Algebra.YoTail

/-!
# Yw: mean-square table error (package)

`∫ (|y| - L g(top_t k(y)))² dN(0,1) ≤ ywTab L t r = 12 e^{-L²/2}/L² + 3 (2^{-t}/(2φ(L)))² + 3 (2L/2^r)²` (`L > 0`).

Proof plan. Pointwise (`yw_tab_pt`): `0 ≤ X ≤ u + v + w` with `u = max(|y| - L, 0)`, `v`, `w` constants, so
`X² ≤ (u + v + w)² ≤ 3u² + 3v² + 3w²`. `u² = (clipL L y - y)²` (cases on `y ≤ -L`, `|y| ≤ L`, `y ≥ L`; unfold
`clipL`), and `∫ (clipL L y - y)² ≤ 4 e^{-L²/2}/L²` (`yo_tail_sq`, integrable by `yo_tail_integrable`); constants
integrate to themselves (`integral_const`, probability measure). Measurability of the integrand: `yw_measurable_digit`
(the index is a measurable function of `y`), `Measurable.comp`; integrable by domination `≤ 3u² + const`
(`Integrable.mono'`). Assemble with `integral_mono`, `integral_add`, `integral_mul_left`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

private lemma ywte_u_sq (L y : ℝ) (hL : 0 < L) : (max (|y| - L) 0) ^ 2 = (clipL L y - y) ^ 2 := by
  unfold clipL
  rcases le_or_gt y (-L) with h | h
  · have h1 : |y| = -y := abs_of_nonpos (by linarith)
    have h2 : min y L = y := min_eq_left (by linarith)
    rw [h1, h2, max_eq_left h, max_eq_left (by linarith)]
    ring
  rcases le_or_gt L y with h' | h'
  · have h1 : |y| = y := abs_of_nonneg (by linarith)
    have h2 : min y L = L := min_eq_right h'
    rw [h1, h2, max_eq_left (show (0:ℝ) ≤ y - L by linarith), max_eq_right (show -L ≤ L by linarith)]
    ring
  · have h1 : |y| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : min y L = y := min_eq_left h'.le
    rw [h2, max_eq_right h.le, max_eq_right (by linarith)]
    ring

private lemma ywte_meas (L : ℝ) (B t r : ℕ) :
    Measurable (fun y : ℝ => |y| - L * tabG L t r (topBits B t (pitIdx B y).val)) := by
  have h1 : Measurable (fun y : ℝ => (pitIdx B y).val) :=
    (measurable_of_finite (fun d : Bool × Fin (2 ^ B) => d.2.val)).comp (yw_measurable_digit B)
  have h2 : Measurable (fun k : ℕ => tabG L t r (topBits B t k)) := measurable_from_nat
  exact measurable_abs.sub (measurable_const.mul (h2.comp h1))

private lemma ywte_dom {L : ℝ} (hL : 0 < L) (B t r : ℕ) (ht : t ≤ B) (y : ℝ) :
    (|y| - L * tabG L t r (topBits B t (pitIdx B y).val)) ^ 2 ≤
      3 * (clipL L y - y) ^ 2 +
        (3 * (1 / (2 ^ t * (2 * (Real.exp (-(L ^ 2) / 2) / Real.sqrt (2 * Real.pi))))) ^ 2 +
          3 * (L * 2 / 2 ^ r) ^ 2) := by
  obtain ⟨h0, h1⟩ := yw_tab_pt hL B t r ht y
  rw [← ywte_u_sq L y hL]
  set X := |y| - L * tabG L t r (topBits B t (pitIdx B y).val)
  set u := max (|y| - L) 0
  set v := 1 / (2 ^ t * (2 * (Real.exp (-(L ^ 2) / 2) / Real.sqrt (2 * Real.pi))))
  set w := L * 2 / 2 ^ r
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := by positivity
  have hw : 0 ≤ w := by positivity
  have hX : X ^ 2 ≤ (u + v + w) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_nonneg (u - v), sq_nonneg (u - w), sq_nonneg (v - w)]

private lemma ywte_rhs_int {L : ℝ} (C : ℝ) :
    Integrable (fun y : ℝ => 3 * (clipL L y - y) ^ 2 + C) (gaussianReal 0 1) :=
  ((yo_tail_integrable L).const_mul 3).add (integrable_const C)

theorem yw_tab_integrable {L : ℝ} (hL : 0 < L) (B t r : ℕ) (ht : t ≤ B) :
    Integrable (fun y => (|y| - L * tabG L t r (topBits B t (pitIdx B y).val)) ^ 2) (gaussianReal 0 1) := by
  refine (ywte_rhs_int (L := L) (3 * (1 / (2 ^ t * (2 * (Real.exp (-(L ^ 2) / 2) / Real.sqrt (2 * Real.pi))))) ^ 2 + 3 * (L * 2 / 2 ^ r) ^ 2)).mono'
    ((ywte_meas L B t r).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact ywte_dom hL B t r ht y

theorem yw_tab_err {L : ℝ} (hL : 0 < L) (B t r : ℕ) (ht : t ≤ B) :
    ∫ y, (|y| - L * tabG L t r (topBits B t (pitIdx B y).val)) ^ 2 ∂(gaussianReal 0 1) ≤ ywTab L t r := by
  refine (integral_mono (yw_tab_integrable hL B t r ht) (ywte_rhs_int (L := L) (3 * (1 / (2 ^ t * (2 * (Real.exp (-(L ^ 2) / 2) / Real.sqrt (2 * Real.pi))))) ^ 2 + 3 * (L * 2 / 2 ^ r) ^ 2)) (fun y => ywte_dom hL B t r ht y)).trans ?_
  rw [integral_add ((yo_tail_integrable L).const_mul 3) (integrable_const (3 * (1 / (2 ^ t * (2 * (Real.exp (-(L ^ 2) / 2) / Real.sqrt (2 * Real.pi))))) ^ 2 + 3 * (L * 2 / 2 ^ r) ^ 2)), integral_const_mul,
    integral_const]
  have := yo_tail_sq hL
  simp only [probReal_univ, smul_eq_mul, one_mul]
  unfold ywTab
  have e : 3 * (4 * Real.exp (-(L ^ 2) / 2) / L ^ 2) = 12 * Real.exp (-(L ^ 2) / 2) / L ^ 2 := by ring
  linarith

end GwPaper.Yw
