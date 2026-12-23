-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XeRun

/-!
# The degree of `P_m` (package `XeDeg`)

Statements (every `a`, `m`; `D = 2^(dSel a m)`).
* `pmPoly_homog`: `P_m` is homogeneous of degree `D` (each term is a product of `D` linear forms).
* `pmPoly_totalDegree_le`: `totalDegree P_m ≤ D`.
* `pmPoly_ne_zero`: if the cube function `PmCube a m` has positive null variance then `P_m ≠ 0`.
* `pmPoly_totalDegree_eq`: if `P_m ≠ 0` then `totalDegree P_m = D` (actual degree exactly `D`).

Source: CCSPREAD sect. 1 (the detector is a product of `D` colour-class linear forms); elementary.

Proof plan.
* `pmPoly_homog`: `unfold PmPoly`; `apply MvPolynomial.IsHomogeneous.sum`; `intro θ _`.
  (checked to compile:)
  `have := MvPolynomial.IsHomogeneous.prod (range (2 ^ dSel a m))
     (fun c => ∑ i ∈ (univ : Finset (CIdx m)).filter (fun i => addrStar a m i / 2 ^ eSel m = c),
       MvPolynomial.C (chirpMean m (hPow a m) θ i) * MvPolynomial.X i) (fun _ => 1)
     (fun c _ => MvPolynomial.IsHomogeneous.sum _ _ 1 (fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i))`;
  `simpa [Finset.sum_const, Finset.card_range] using this` (`∑_{c < D} 1 = D`).
* `pmPoly_totalDegree_le`: `by_cases h0 : PmPoly a m = 0`; zero case `simp [h0]`; else
  `(pmPoly_homog a m).totalDegree h0 ▸ le_rfl` (Mathlib `MvPolynomial.IsHomogeneous.totalDegree`).
* `pmPoly_ne_zero`: `intro h0`; then `PmCube a m = fun _ => 0` (`funext x`, `pmCube_eq_eval`, `h0`, `map_zero`);
  `nullVar (fun _ => 0) = 0` (`unfold nullVar expect`, `simp`); contradiction with `hσ`.
* `pmPoly_totalDegree_eq`: `(pmPoly_homog a m).totalDegree h`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Each term of `P_m` is a product of `2 ^ dSel a m` linear forms, hence homogeneous of that degree. -/
theorem pmPoly_homog (a : ℝ) (m : ℕ) : (PmPoly a m).IsHomogeneous (2 ^ dSel a m) := by
  unfold PmPoly
  apply MvPolynomial.IsHomogeneous.sum
  intro θ _
  have := MvPolynomial.IsHomogeneous.prod (range (2 ^ dSel a m))
     (fun c => ∑ i ∈ (univ : Finset (CIdx m)).filter (fun i => addrStar a m i / 2 ^ eSel m = c),
       MvPolynomial.C (chirpMean m (hPow a m) θ i) * MvPolynomial.X i) (fun _ => 1)
     (fun c _ => MvPolynomial.IsHomogeneous.sum _ _ 1 (fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i))
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at this
  exact this

/-- The total degree of `P_m` is at most `2 ^ dSel a m`, by homogeneity. -/
theorem pmPoly_totalDegree_le (a : ℝ) (m : ℕ) : (PmPoly a m).totalDegree ≤ 2 ^ dSel a m := by
  by_cases h0 : PmPoly a m = 0
  · simp [h0]
  · exact le_of_eq ((pmPoly_homog a m).totalDegree h0)

/-- A positive null variance of the cube function forces `P_m ≠ 0`: otherwise the cube function is `0`
and its null variance vanishes. -/
theorem pmPoly_ne_zero (a : ℝ) (m : ℕ) (hσ : 0 < nullVar (PmCube a m)) : PmPoly a m ≠ 0 := by
  intro h0
  have hc : PmCube a m = fun _ => 0 := by
    funext x
    rw [pmCube_eq_eval, h0, map_zero]
  rw [hc] at hσ
  simp [nullVar, GwExponent.Streaming.expect] at hσ

/-- A nonzero `P_m` has actual total degree exactly `2 ^ dSel a m`. -/
theorem pmPoly_totalDegree_eq (a : ℝ) (m : ℕ) (h : PmPoly a m ≠ 0) :
    (PmPoly a m).totalDegree = 2 ^ dSel a m := by
  exact (pmPoly_homog a m).totalDegree h

end GwExponent.Algebra
