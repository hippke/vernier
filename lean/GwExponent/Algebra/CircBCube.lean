-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBPolarId
import GwExponent.Algebra.CircBDiag
import GwExponent.Algebra.CircDecomp
import GwExponent.Algebra.CircCube
import GwExponent.Algebra.CutProj

/-!
# The cube function as a sum of diagonal cut terms (package `CircBCube`)

For any circuit `C` (no multilinearity) with formal degree `totalDegree (toPoly C) ≤ D_max`:
* `D! · p_D(sgn x) = ∑_{A balanced cut of Fin D} B_{D,A}(x, x)` for `D ≥ 2`, with `B_{D,A}` the diagonal two-point
  form of the copy-level canonical term `polarTerm C D A`;
* `cubeFn C` has Walsh degree `≤ D_max`;
* for `j ≥ 2`: `F_j = ∑_{j ≤ D ≤ D_max} (1/D!) ∑_A [B_{D,A}(x,x)]_j` (degree-`j` parts; `F_j = degPart (cubeFn C) j`).
CANCEL Thm B proof, line 1: "On the cube `D! p_D = ∑_κ ∑_r α_r β_r`, since setting all copies equal to `X` turns
one-per-copy monomials into `p_D`", summed over `D`; components with `D < j` have no degree-`j` part.
Source: CANCEL.md sect. 3, Thm B.

Proof plan.
1. `polar_diag_sum`: `polar_colEval` (CircBPolarId) at `y = sgn ∘ x`; `colCoef = ∑_{A ∈ balList D} canonTerm`
   pointwise (`colCoef_eq_sum_canon`, CircDecomp, `2 ≤ D`); `tEval` of a finite sum (unfold `tEval`,
   `Finset.sum_mul`, `Finset.sum_comm`, or `tEval_sum` of CutProj after `sum_canonTs`); `diagB_diag` (CircBDiag).
2. `degLE_cubeFn`: `cubeFn_eq_eval` (CircCube), `degLE_eval_sgn`, `degLE_mono` (CircBDeg).
3. `degPart_cubeFn_polar`: `cubeFn C x = ∑_{D ∈ range (D_max + 1)} p_D(sgn x)` (`cubeFn_eq_eval`,
   `MvPolynomial.sum_homogeneousComponent`, extend the range with `homogeneousComponent_eq_zero`, `map_sum`);
   `degPart_sum`. Split `range (D_max + 1)` into `D < j` and `Icc j D_max` (`Finset.sum_filter_add_sum_filter_not`).
   For `D < j`: `degPart_eq_zero_of_degLE` with `degLE_eval_sgn` and `totalDegree (p_D) ≤ D`
   (`(homogeneousComponent_isHomogeneous D p).totalDegree_le`). For `D ≥ j ≥ 2`: `p_D(sgn x) = (1/D!) ∑_A B(x,x)`
   (step 1, `D! ≠ 0`), `degPart_smul`, `degPart_sum`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem polar_diag_sum {D : ℕ} (hD : 2 ≤ D) (hne : Nonempty ι) (C : Circuit ι) (x : ι → Bool) :
    (D.factorial : ℝ) *
        MvPolynomial.eval (fun i => sgn (x i)) (MvPolynomial.homogeneousComponent D (toPoly C)) =
      ∑ A ∈ balList D, diagB Prod.fst A (polarTerm C D A) x x := by
  rw [← polar_colEval (by omega : 1 ≤ D) hne C (fun i => sgn (x i))]
  simp only [diagB_diag]
  have hc : colCoef (polar D C) (Prod.snd : ι × Fin D → Fin D) =
      fun w => ∑ A ∈ balList D, polarTerm C D A w := by
    funext w
    exact colCoef_eq_sum_canon (polar D C) Prod.snd hD w
  rw [hc]
  unfold tEval
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

theorem degLE_cubeFn (C : Circuit ι) {Dmax : ℕ} (hdeg : (toPoly C).totalDegree ≤ Dmax) :
    DegLE (cubeFn C) Dmax := by
  have hfun : cubeFn C = fun x : ι → Bool => MvPolynomial.eval (fun i => sgn (x i)) (toPoly C) :=
    funext (cubeFn_eq_eval C)
  rw [hfun]
  exact degLE_mono (degLE_eval_sgn (toPoly C)) hdeg

theorem degPart_cubeFn_polar (hne : Nonempty ι) (C : Circuit ι) {j Dmax : ℕ} (hj : 2 ≤ j)
    (hdeg : (toPoly C).totalDegree ≤ Dmax) (y : ι → ℝ) :
    degPart (cubeFn C) j y =
      ∑ D ∈ Icc j Dmax, (1 / (D.factorial : ℝ)) *
        ∑ A ∈ balList D, degPart (fun x => diagB Prod.fst A (polarTerm C D A) x x) j y := by
  -- the cube function is the sum of its homogeneous components of degree at most `Dmax`
  have hsum : cubeFn C = fun x : ι → Bool =>
      ∑ D ∈ range (Dmax + 1),
        MvPolynomial.eval (fun i => sgn (x i)) (MvPolynomial.homogeneousComponent D (toPoly C)) := by
    have hp : ∑ D ∈ range (Dmax + 1), MvPolynomial.homogeneousComponent D (toPoly C) = toPoly C := by
      calc ∑ D ∈ range (Dmax + 1), MvPolynomial.homogeneousComponent D (toPoly C)
          = ∑ D ∈ range ((toPoly C).totalDegree + 1),
              MvPolynomial.homogeneousComponent D (toPoly C) := by
            refine (Finset.sum_subset ?_ ?_).symm
            · exact Finset.range_mono (Nat.add_le_add_right hdeg 1)
            · intro D _ hD
              apply MvPolynomial.homogeneousComponent_eq_zero
              simp only [Finset.mem_range] at hD
              omega
        _ = toPoly C := MvPolynomial.sum_homogeneousComponent _
    funext x
    rw [cubeFn_eq_eval]
    conv_lhs => rw [← hp]
    rw [map_sum]
  -- components of degree `D < j` have no degree-`j` part
  have hzero : ∀ D ∈ range (Dmax + 1), D ∉ Icc j Dmax →
      degPart (fun x : ι → Bool =>
        MvPolynomial.eval (fun i => sgn (x i)) (MvPolynomial.homogeneousComponent D (toPoly C))) j y = 0 := by
    intro D hD hnot
    have hDj : D < j := by
      rw [Finset.mem_Icc] at hnot
      rw [Finset.mem_range] at hD
      omega
    have hdeg' : DegLE (fun x : ι → Bool =>
        MvPolynomial.eval (fun i => sgn (x i)) (MvPolynomial.homogeneousComponent D (toPoly C))) D :=
      degLE_mono (degLE_eval_sgn _)
        (MvPolynomial.homogeneousComponent_isHomogeneous D (toPoly C)).totalDegree_le
    exact degPart_eq_zero_of_degLE hdeg' hDj y
  -- for `j ≤ D`, the component is the polarised sum divided by `D!`
  have hterm : ∀ D ∈ Icc j Dmax, (1 / (D.factorial : ℝ)) *
      ∑ A ∈ balList D, degPart (fun x => diagB Prod.fst A (polarTerm C D A) x x) j y =
      degPart (fun x : ι → Bool =>
        MvPolynomial.eval (fun i => sgn (x i)) (MvPolynomial.homogeneousComponent D (toPoly C))) j y := by
    intro D hD
    rw [Finset.mem_Icc] at hD
    have hD2 : 2 ≤ D := le_trans hj hD.1
    have hfac : (D.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero D)
    have hfun : (fun x : ι → Bool =>
        MvPolynomial.eval (fun i => sgn (x i)) (MvPolynomial.homogeneousComponent D (toPoly C))) =
        fun x => (1 / (D.factorial : ℝ)) * ∑ A ∈ balList D, diagB Prod.fst A (polarTerm C D A) x x := by
      funext x
      rw [← polar_diag_sum hD2 hne C x, ← mul_assoc, one_div, inv_mul_cancel₀ hfac, one_mul]
    rw [hfun, degPart_smul, degPart_sum]
  rw [hsum, degPart_sum, Finset.sum_congr rfl hterm]
  refine (Finset.sum_subset ?_ hzero).symm
  intro D hD
  rw [Finset.mem_Icc] at hD
  rw [Finset.mem_range]
  omega

end GwExponent.Algebra
