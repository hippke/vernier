-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TaDefs
import GwPaper.TaFaulhaber

/-!
# Ta package `TaMidMoments`: moments of the uniform midpoint grid on `[-1/2, 1/2]`

`E τ^p = Σ_{i<n} (1/n) taTau n i ^ p` for `p = 1..6`: odd moments `0`, `E τ² = (n²-1)/(12n²)`,
`E τ⁴ = (n²-1)(3n²-7)/(240n⁴)`, `E τ⁶ = (n²-1)(3n⁴-18n²+31)/(1344n⁶)` (`n ≥ 1`).

## Proof plan
`taTau n i = (2i + 1 - n)/(2n)` for `n ≠ 0` (`unfold taTau; field_simp; ring`). Then
`Σ (1/n) τ^p = 1/(n (2n)^p) · Σ (2i+1-n)^p` (`div_pow`, `Finset.mul_sum`, `Finset.sum_congr`, `ring`), and
`ta_faul1..6`; finish with `field_simp` and `ring`. `hn : 1 ≤ n` gives `(n:ℝ) ≠ 0` (`Nat.cast_pos`, `positivity`).
-/

open Finset

namespace GwPaper.Ct

/-- Per-point identity: `(1/n) τ^p = (1/(n (2n)^p)) (2i+1-n)^p`. -/
private theorem ta_mid_key (n : ℕ) (hn : 1 ≤ n) (p i : ℕ) :
    (1 / (n : ℝ)) * taTau n i ^ p = (1 / ((n : ℝ) * (2 * (n : ℝ)) ^ p)) * (2 * (i : ℝ) + 1 - n) ^ p := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτ : taTau n i = (2 * (i : ℝ) + 1 - n) / (2 * (n : ℝ)) := by
    unfold taTau
    field_simp
  rw [hτ, div_pow]
  ring

theorem ta_mid_m1 (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i = 0 := by
  have h : ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i
      = (1 / ((n : ℝ) * (2 * (n : ℝ)) ^ 1)) * ∑ i ∈ range n, (2 * (i : ℝ) + 1 - n) ^ 1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by simpa only [pow_one] using ta_mid_key n hn 1 i)
  rw [h]
  simp only [pow_one, ta_faul1, mul_zero]

theorem ta_mid_m2 (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 2 = ((n : ℝ) ^ 2 - 1) / (12 * n ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 2
      = (1 / ((n : ℝ) * (2 * (n : ℝ)) ^ 2)) * ∑ i ∈ range n, (2 * (i : ℝ) + 1 - n) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => ta_mid_key n hn 2 i)
  rw [h, ta_faul2]
  field_simp
  ring

theorem ta_mid_m3 (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 3 = 0 := by
  have h : ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 3
      = (1 / ((n : ℝ) * (2 * (n : ℝ)) ^ 3)) * ∑ i ∈ range n, (2 * (i : ℝ) + 1 - n) ^ 3 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => ta_mid_key n hn 3 i)
  rw [h, ta_faul3, mul_zero]

theorem ta_mid_m4 (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 4 = ((n : ℝ) ^ 2 - 1) * (3 * n ^ 2 - 7) / (240 * n ^ 4) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 4
      = (1 / ((n : ℝ) * (2 * (n : ℝ)) ^ 4)) * ∑ i ∈ range n, (2 * (i : ℝ) + 1 - n) ^ 4 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => ta_mid_key n hn 4 i)
  rw [h, ta_faul4]
  field_simp
  ring

theorem ta_mid_m5 (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 5 = 0 := by
  have h : ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 5
      = (1 / ((n : ℝ) * (2 * (n : ℝ)) ^ 5)) * ∑ i ∈ range n, (2 * (i : ℝ) + 1 - n) ^ 5 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => ta_mid_key n hn 5 i)
  rw [h, ta_faul5, mul_zero]

theorem ta_mid_m6 (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 6 =
      ((n : ℝ) ^ 2 - 1) * (3 * n ^ 4 - 18 * n ^ 2 + 31) / (1344 * n ^ 6) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 6
      = (1 / ((n : ℝ) * (2 * (n : ℝ)) ^ 6)) * ∑ i ∈ range n, (2 * (i : ℝ) + 1 - n) ^ 6 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => ta_mid_key n hn 6 i)
  rw [h, ta_faul6]
  field_simp
  ring

end GwPaper.Ct
