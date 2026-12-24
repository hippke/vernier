-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TaMinkowski

/-!
# Ta package `TaSigmaParts`: the odd and even parts of the segment phase error (R5 Lemma S2)

On one segment (time `t` from the segment midpoint, length `T`), a bin read with frequency residual `δf`, fd residual
`δḟ` and fdd residual `δf̈` leaves the radian error
`2π (δf t + δḟ t²/2 + δf̈ t³/6) - 2π δḟ T²/24 = O + E`, with the odd part `O = 2π δf t + (π/3) δf̈ t³` and the even
part `E = π δḟ (t² - T²/12)`.
* `ta_sigma_odd`: `Σ w O² ≤ (π/(P√12) + π z/(6√448))²` (Minkowski `ta_ms_add1` with the second and sixth moments).
* `ta_sigma_even`: `Σ w E² ≤ (π y/(2√180))²` (fourth central moment).
Source: `plan_law.sigma_e`, `twins.sigma_e` (R5 Lemma S2).

## Proof plan
* `ta_sigma_odd`: `ta_ms_add1 s w (fun i => 2*π*df*t i) (fun i => π/3*dfdd*t i^3) hw0 a b` with
  `a = π/(P*√12)`, `b = π*z/(6*√448)` (both `≥ 0` by `positivity`). First moment term:
  `Σ w (2π df t)² = (2π df)² Σ w t²` (`Finset.mul_sum`, `ring` in `Finset.sum_congr`) `≤ (2π)² (1/(2PT))² (T²/12)`
  using `df² ≤ (1/(2PT))²` (`sq_le_sq'` from `abs_le.mp hdf`, or `pow_le_pow_left₀ (abs_nonneg _) hdf 2` and
  `sq_abs`) and `Σ w t² ≥ 0`; then `= a²`: `field_simp`, `Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)`, `ring`.
  Second term likewise with `Σ w t⁶ ≤ T⁶/448`, `dfdd² ≤ (z/(2T³))²`, `Real.sq_sqrt (0 ≤ 448)`:
  `(π/3)² z²/(4T⁶) · T⁶/448 = π² z²/(36·448) = b²`. Note `(t^3)^2 = t^6` (`ring`).
* `ta_sigma_even`: `Σ w (π dfd (t² - T²/12))² = (π dfd)² Σ w (t²-T²/12)² ≤ π² (y/(2T²))² T⁴/180`
  `= (π y/(2√180))²` (`Real.sq_sqrt (0 ≤ 180)`, `field_simp`, `ring`). Uses `hw0` only for `0 ≤ Σ w (..)²`.
-/

open Real Finset

namespace GwPaper.Ct

variable {ι : Type*}

theorem ta_sigma_odd (s : Finset ι) (w : ι → ℝ) (t : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (T P z : ℝ) (hT : 0 < T) (hP : 0 < P) (hz : 0 ≤ z)
    (hm2 : ∑ i ∈ s, w i * t i ^ 2 ≤ T ^ 2 / 12) (hm6 : ∑ i ∈ s, w i * t i ^ 6 ≤ T ^ 6 / 448)
    (df dfdd : ℝ) (hdf : |df| ≤ 1 / (2 * P * T)) (hdfdd : |dfdd| ≤ z / (2 * T ^ 3)) :
    ∑ i ∈ s, w i * (2 * π * df * t i + π / 3 * dfdd * t i ^ 3) ^ 2
      ≤ (π / (P * Real.sqrt 12) + π * z / (6 * Real.sqrt 448)) ^ 2 := by
  have hP0 : P ≠ 0 := hP.ne'
  have hT0 : T ≠ 0 := hT.ne'
  have hs12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hs448 : Real.sqrt 448 ^ 2 = 448 := Real.sq_sqrt (by norm_num)
  have hw2 : 0 ≤ ∑ i ∈ s, w i * t i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (sq_nonneg _)
  have hw6 : 0 ≤ ∑ i ∈ s, w i * t i ^ 6 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (by positivity)
  have ha : 0 ≤ π / (P * Real.sqrt 12) :=
    div_nonneg Real.pi_pos.le (mul_nonneg hP.le (Real.sqrt_nonneg _))
  have hb : 0 ≤ π * z / (6 * Real.sqrt 448) :=
    div_nonneg (mul_nonneg Real.pi_pos.le hz) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hdf2 : df ^ 2 ≤ (1 / (2 * P * T)) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg df) hdf 2
    rwa [sq_abs] at h
  have hdd2 : dfdd ^ 2 ≤ (z / (2 * T ^ 3)) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg dfdd) hdfdd 2
    rwa [sq_abs] at h
  have hY : ∑ i ∈ s, w i * (2 * π * df * t i) ^ 2 ≤ (π / (P * Real.sqrt 12)) ^ 2 := by
    have e1 : ∑ i ∈ s, w i * (2 * π * df * t i) ^ 2
        = (2 * π * df) ^ 2 * ∑ i ∈ s, w i * t i ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have e2 : (2 * π * df) ^ 2 ≤ (2 * π / (2 * P * T)) ^ 2 := by
      have h1 : (2 * π * df) ^ 2 = (2 * π) ^ 2 * df ^ 2 := by ring
      have h2 : (2 * π / (2 * P * T)) ^ 2 = (2 * π) ^ 2 * (1 / (2 * P * T)) ^ 2 := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hdf2 (by positivity)
    rw [e1]
    calc (2 * π * df) ^ 2 * ∑ i ∈ s, w i * t i ^ 2
        ≤ (2 * π / (2 * P * T)) ^ 2 * (T ^ 2 / 12) :=
          mul_le_mul e2 hm2 hw2 (by positivity)
      _ = (π / (P * Real.sqrt 12)) ^ 2 := by
          simp only [div_pow, mul_pow, hs12]
          field_simp
  have hZ : ∑ i ∈ s, w i * (π / 3 * dfdd * t i ^ 3) ^ 2 ≤ (π * z / (6 * Real.sqrt 448)) ^ 2 := by
    have e1 : ∑ i ∈ s, w i * (π / 3 * dfdd * t i ^ 3) ^ 2
        = (π / 3 * dfdd) ^ 2 * ∑ i ∈ s, w i * t i ^ 6 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have e2 : (π / 3 * dfdd) ^ 2 ≤ (π / 3 * (z / (2 * T ^ 3))) ^ 2 := by
      have h1 : (π / 3 * dfdd) ^ 2 = (π / 3) ^ 2 * dfdd ^ 2 := by ring
      have h2 : (π / 3 * (z / (2 * T ^ 3))) ^ 2 = (π / 3) ^ 2 * (z / (2 * T ^ 3)) ^ 2 := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hdd2 (by positivity)
    rw [e1]
    calc (π / 3 * dfdd) ^ 2 * ∑ i ∈ s, w i * t i ^ 6
        ≤ (π / 3 * (z / (2 * T ^ 3))) ^ 2 * (T ^ 6 / 448) :=
          mul_le_mul e2 hm6 hw6 (by positivity)
      _ = (π * z / (6 * Real.sqrt 448)) ^ 2 := by
          simp only [div_pow, mul_pow, hs448]
          field_simp
          ring
  have key := ta_ms_add1 s w (fun i => 2 * π * df * t i) (fun i => π / 3 * dfdd * t i ^ 3)
    hw0 _ _ ha hb hY hZ
  exact key

theorem ta_sigma_even (s : Finset ι) (w : ι → ℝ) (t : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (T y : ℝ) (hT : 0 < T) (hy : 0 ≤ y)
    (hm4 : ∑ i ∈ s, w i * (t i ^ 2 - T ^ 2 / 12) ^ 2 ≤ T ^ 4 / 180)
    (dfd : ℝ) (hdfd : |dfd| ≤ y / (2 * T ^ 2)) :
    ∑ i ∈ s, w i * (π * dfd * (t i ^ 2 - T ^ 2 / 12)) ^ 2 ≤ (π * y / (2 * Real.sqrt 180)) ^ 2 := by
  have hT0 : T ≠ 0 := hT.ne'
  have hs180 : Real.sqrt 180 ^ 2 = 180 := Real.sq_sqrt (by norm_num)
  have hS : 0 ≤ ∑ i ∈ s, w i * (t i ^ 2 - T ^ 2 / 12) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (sq_nonneg _)
  have hdd2 : dfd ^ 2 ≤ (y / (2 * T ^ 2)) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg dfd) hdfd 2
    rwa [sq_abs] at h
  have e1 : ∑ i ∈ s, w i * (π * dfd * (t i ^ 2 - T ^ 2 / 12)) ^ 2
      = (π * dfd) ^ 2 * ∑ i ∈ s, w i * (t i ^ 2 - T ^ 2 / 12) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have e2 : (π * dfd) ^ 2 ≤ (π * (y / (2 * T ^ 2))) ^ 2 := by
    have h1 : (π * dfd) ^ 2 = π ^ 2 * dfd ^ 2 := by ring
    have h2 : (π * (y / (2 * T ^ 2))) ^ 2 = π ^ 2 * (y / (2 * T ^ 2)) ^ 2 := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hdd2 (by positivity)
  rw [e1]
  calc (π * dfd) ^ 2 * ∑ i ∈ s, w i * (t i ^ 2 - T ^ 2 / 12) ^ 2
      ≤ (π * (y / (2 * T ^ 2))) ^ 2 * (T ^ 4 / 180) :=
        mul_le_mul e2 hm4 hS (by positivity)
    _ = (π * y / (2 * Real.sqrt 180)) ^ 2 := by
        simp only [div_pow, mul_pow, hs180]
        field_simp

end GwPaper.Ct
