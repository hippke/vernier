-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmAvgPoly

/-!
# PmSegEntries: the metric of the cubic phase on a segment `[a, a+T]`

Source: paper Sect. 2.2 (segment metrics of the semicoherent metric). With `b = a - t0` (segment start relative to the
phase reference time) the entries are (sympy):
```
(0,0) π²T²/3
(0,1) π²T³/6 + π²T²b/3
(0,2) π²T⁴/20 + π²T³b/6 + π²T²b²/6
(1,1) 4π²T⁴/45 + π²T³b/3 + π²T²b²/3
(1,2) π²T⁵/36 + 5π²T⁴b/36 + π²T³b²/4 + π²T²b³/6
(2,2) π²T⁶/112 + π²T⁵b/18 + 5π²T⁴b²/36 + π²T³b³/6 + π²T²b⁴/12
```
Proof plan: `rw [PmAvgPoly.metricOn_shift]` (reduces to reference time 0 on `[b, b+T]`, since `a + T - t0 = b + T`), then as in
`PmCohEntries`: `ext i j; fin_cases i <;> fin_cases j`, `PmPhase.phaseGrad_eq`, products to monomials, `avg_const_mul`,
`avg_sub_pow` with `t0 = 0`, then `field_simp; ring` (the denominator is `(b + T) - b = T ≠ 0`).

Helper lemmas: `private` or prefix `pmSeg_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

theorem pmSeg_avg_pow (a T : ℝ) (n : ℕ) :
    avg a (a + T) (fun t => t ^ n) = ((a + T) ^ (n + 1) - a ^ (n + 1)) / (((n : ℝ) + 1) * T) := by
  have h := avg_sub_pow a (a + T) 0 n
  have hb : a + T - a = T := by ring
  simp only [sub_zero] at h
  rw [h, hb]

theorem pmSeg_avg_one (a T : ℝ) : avg a (a + T) (fun t => t) = ((a + T) ^ 2 - a ^ 2) / (2 * T) := by
  have h := pmSeg_avg_pow a T 1
  simp only [pow_one] at h
  rw [h]
  norm_num

theorem pmSeg_cov (a T : ℝ) (p q : ℕ) (c d : ℝ) :
    covOn a (a + T) (fun t => c * t ^ p) (fun t => d * t ^ q)
      = c * d * (avg a (a + T) (fun t => t ^ (p + q))
          - avg a (a + T) (fun t => t ^ p) * avg a (a + T) (fun t => t ^ q)) := by
  unfold covOn
  beta_reduce
  have h1 : (fun t : ℝ => (c * t ^ p) * (d * t ^ q)) = fun t => (c * d) * t ^ (p + q) :=
    funext fun t => by ring
  rw [h1]
  simp only [avg_const_mul]
  ring

theorem pmSeg_gen (b T : ℝ) (hT : 0 < T) :
    metricOn 2 0 b (b + T) =
      !![π ^ 2 * T ^ 2 / 3,
           π ^ 2 * T ^ 3 / 6 + π ^ 2 * T ^ 2 * b / 3,
           π ^ 2 * T ^ 4 / 20 + π ^ 2 * T ^ 3 * b / 6 + π ^ 2 * T ^ 2 * b ^ 2 / 6;
         π ^ 2 * T ^ 3 / 6 + π ^ 2 * T ^ 2 * b / 3,
           4 * π ^ 2 * T ^ 4 / 45 + π ^ 2 * T ^ 3 * b / 3 + π ^ 2 * T ^ 2 * b ^ 2 / 3,
           π ^ 2 * T ^ 5 / 36 + 5 * π ^ 2 * T ^ 4 * b / 36 + π ^ 2 * T ^ 3 * b ^ 2 / 4
             + π ^ 2 * T ^ 2 * b ^ 3 / 6;
         π ^ 2 * T ^ 4 / 20 + π ^ 2 * T ^ 3 * b / 6 + π ^ 2 * T ^ 2 * b ^ 2 / 6,
           π ^ 2 * T ^ 5 / 36 + 5 * π ^ 2 * T ^ 4 * b / 36 + π ^ 2 * T ^ 3 * b ^ 2 / 4
             + π ^ 2 * T ^ 2 * b ^ 3 / 6,
           π ^ 2 * T ^ 6 / 112 + π ^ 2 * T ^ 5 * b / 18 + 5 * π ^ 2 * T ^ 4 * b ^ 2 / 36
             + π ^ 2 * T ^ 3 * b ^ 3 / 6 + π ^ 2 * T ^ 2 * b ^ 4 / 12] := by
  have hT0 : T ≠ 0 := ne_of_gt hT
  have hg : ∀ i : Fin 3, phaseGrad 2 0 i = fun t => (2 * π / ((i.val + 1).factorial : ℝ)) * t ^ (i.val + 1) := by
    intro i
    funext t
    simp only [phaseGrad_eq, sub_zero]
    ring
  ext i j
  rw [show metricOn 2 0 b (b + T) i j = covOn b (b + T) (phaseGrad 2 0 i) (phaseGrad 2 0 j) from rfl,
    hg i, hg j, pmSeg_cov b T]
  fin_cases i <;> fin_cases j <;>
    norm_num [pmSeg_avg_one b T, pmSeg_avg_pow b T, Matrix.of_apply, Nat.factorial] <;>
    field_simp <;> ring

theorem metricOn_two_seg (t0 a T : ℝ) (hT : 0 < T) :
    metricOn 2 t0 a (a + T) =
      !![π ^ 2 * T ^ 2 / 3,
           π ^ 2 * T ^ 3 / 6 + π ^ 2 * T ^ 2 * (a - t0) / 3,
           π ^ 2 * T ^ 4 / 20 + π ^ 2 * T ^ 3 * (a - t0) / 6 + π ^ 2 * T ^ 2 * (a - t0) ^ 2 / 6;
         π ^ 2 * T ^ 3 / 6 + π ^ 2 * T ^ 2 * (a - t0) / 3,
           4 * π ^ 2 * T ^ 4 / 45 + π ^ 2 * T ^ 3 * (a - t0) / 3 + π ^ 2 * T ^ 2 * (a - t0) ^ 2 / 3,
           π ^ 2 * T ^ 5 / 36 + 5 * π ^ 2 * T ^ 4 * (a - t0) / 36 + π ^ 2 * T ^ 3 * (a - t0) ^ 2 / 4
             + π ^ 2 * T ^ 2 * (a - t0) ^ 3 / 6;
         π ^ 2 * T ^ 4 / 20 + π ^ 2 * T ^ 3 * (a - t0) / 6 + π ^ 2 * T ^ 2 * (a - t0) ^ 2 / 6,
           π ^ 2 * T ^ 5 / 36 + 5 * π ^ 2 * T ^ 4 * (a - t0) / 36 + π ^ 2 * T ^ 3 * (a - t0) ^ 2 / 4
             + π ^ 2 * T ^ 2 * (a - t0) ^ 3 / 6,
           π ^ 2 * T ^ 6 / 112 + π ^ 2 * T ^ 5 * (a - t0) / 18 + 5 * π ^ 2 * T ^ 4 * (a - t0) ^ 2 / 36
             + π ^ 2 * T ^ 3 * (a - t0) ^ 3 / 6 + π ^ 2 * T ^ 2 * (a - t0) ^ 4 / 12] := by
  rw [metricOn_shift, show a + T - t0 = (a - t0) + T by ring]
  exact pmSeg_gen (a - t0) T hT

end GwPaper.Pm
