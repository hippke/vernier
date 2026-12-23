-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.BBCalcEven

/-!
# Bonami's two-point inequality for the exponent `1 + r` (package `BBTwoPoint`, part BB)

Statement. For `0 < r ≤ 1`, `a ≥ 0`, `|b| ≤ a` (a nonnegative function on one bit with values `a ± b`):
* `bb_two_point_pow`: `(a² + r b²)^{(1+r)/2} ≤ ((a + b)^{1+r} + (a - b)^{1+r}) / 2`;
* `bb_two_point`:     `√(a² + r b²) ≤ (((a + b)^{1+r} + (a - b)^{1+r}) / 2)^{(1+r)⁻¹}`.
With `ρ = √r`, the left side is `‖T_ρ f‖₂` for `f = (a + b, a - b)`: the `(1 + ρ², 2)` hypercontractive inequality on
one bit. Numerics: `bb_numerics/check_bb.py` (`twoPoint`; equality at `b = 0`).

Proof plan.
* `bb_two_point_pow`. Case `a = 0`: then `b = 0` (`abs_nonpos_iff`), both sides `0`
  (`Real.zero_rpow`, exponents `(1+r)/2 ≠ 0`, `1 + r ≠ 0`). Case `a > 0`: put `x = |b| / a ∈ [0, 1]`
  (`div_le_one`, `abs_nonneg`). Then
  - `a² + r b² = a² (1 + r x²)` (`sq_abs`, `field_simp`), so LHS `= (a²)^{(1+r)/2} (1 + r x²)^{(1+r)/2}`
    (`Real.mul_rpow`) and `(a²)^{(1+r)/2} = a^{1+r}` (`Real.rpow_natCast`/`Real.sqrt`-free: `← Real.rpow_mul`,
    `(a²) = a^(2:ℝ)` by `Real.rpow_two`, `2 * ((1+r)/2) = 1 + r`);
  - Bernoulli: `(1 + r x²)^{(1+r)/2} ≤ 1 + (1+r)/2 · r x²` (`Real.rpow_one_add_le_one_add_mul_self`, `-1 ≤ r x²`,
    `0 ≤ (1+r)/2 ≤ 1`);
  - `bb_calc_even hr0 hr1`: `1 + (1+r) r x²/2 ≤ ((1+x)^{1+r} + (1-x)^{1+r})/2`;
  - `{a + b, a - b} = {a(1 + x), a(1 - x)}` as a multiset: case on the sign of `b` (`abs_of_nonneg`/`abs_of_neg`;
    in the negative case swap the two summands, `add_comm`); `(a (1 ± x))^{1+r} = a^{1+r} (1 ± x)^{1+r}`
    (`Real.mul_rpow`, `1 ± x ≥ 0`).
  Multiply through by `a^{1+r} > 0` (`mul_le_mul_of_nonneg_left`).
* `bb_two_point`: apply `Real.rpow_le_rpow` (base `≥ 0`, exponent `(1+r)⁻¹ ≥ 0`) to `bb_two_point_pow`, and
  `((a² + r b²)^{(1+r)/2})^{(1+r)⁻¹} = (a² + r b²)^{1/2} = √(a² + r b²)` (`← Real.rpow_mul`, `field_simp`,
  `Real.sqrt_eq_rpow`).
-/

namespace GwExponent.Algebra

/-- Right-hand side of the even-part inequality after pulling out `a ^ (1 + r)`:
for `a > 0` and `0 ≤ x ≤ 1`, `a ^ (1+r) (1 + (1+r) r x² / 2) ≤ ((a (1+x))^(1+r) + (a (1-x))^(1+r)) / 2`. -/
private lemma bb_scaled_bound {r a x : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    a ^ (1 + r) * (1 + (1 + r) * r / 2 * x ^ 2) ≤
      ((a * (1 + x)) ^ (1 + r) + (a * (1 - x)) ^ (1 + r)) / 2 := by
  have h1x : (0 : ℝ) ≤ 1 + x := by linarith
  have h1x' : (0 : ℝ) ≤ 1 - x := by linarith
  have hA : (0 : ℝ) ≤ a ^ (1 + r) := Real.rpow_nonneg ha _
  calc a ^ (1 + r) * (1 + (1 + r) * r / 2 * x ^ 2)
      ≤ a ^ (1 + r) * (((1 + x) ^ (1 + r) + (1 - x) ^ (1 + r)) / 2) :=
        mul_le_mul_of_nonneg_left (bb_calc_even hr0 hr1 hx0 hx1) hA
    _ = ((a * (1 + x)) ^ (1 + r) + (a * (1 - x)) ^ (1 + r)) / 2 := by
        rw [Real.mul_rpow ha h1x, Real.mul_rpow ha h1x']
        ring

theorem bb_two_point_pow {r a b : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hb : |b| ≤ a) :
    (a ^ 2 + r * b ^ 2) ^ ((1 + r) / 2) ≤ ((a + b) ^ (1 + r) + (a - b) ^ (1 + r)) / 2 := by
  rcases eq_or_lt_of_le ha with h0 | hapos
  · -- degenerate case a = 0: then b = 0 and both sides vanish
    subst h0
    have hb0 : b = 0 := abs_nonpos_iff.mp (by simpa using hb)
    subst hb0
    have hp : (1 + r) / 2 ≠ 0 := by linarith
    have hp' : (1 + r) ≠ 0 := by linarith
    simp [Real.zero_rpow hp, Real.zero_rpow hp']
  · -- main case a > 0, with x = |b| / a ∈ [0, 1]
    set x : ℝ := |b| / a with hxdef
    have hx0 : 0 ≤ x := div_nonneg (abs_nonneg b) ha
    have hx1 : x ≤ 1 := (div_le_one hapos).mpr hb
    have hx : a * x = |b| := by
      rw [hxdef]; field_simp
    -- a² + r b² = a² (1 + r x²)
    have hsq : a ^ 2 + r * b ^ 2 = a ^ 2 * (1 + r * x ^ 2) := by
      rw [← sq_abs b, ← hx]; ring
    -- (a²)^((1+r)/2) = a^(1+r)
    have hA : (a ^ 2) ^ ((1 + r) / 2) = a ^ (1 + r) := by
      rw [← Real.rpow_two, ← Real.rpow_mul ha]
      congr 1
      ring
    -- Bernoulli step
    have hs : (-1 : ℝ) ≤ r * x ^ 2 := by
      have : 0 ≤ r * x ^ 2 := by positivity
      linarith
    have hp1 : (0 : ℝ) ≤ (1 + r) / 2 := by linarith
    have hp2 : (1 + r) / 2 ≤ (1 : ℝ) := by linarith
    have hBern : (1 + r * x ^ 2) ^ ((1 + r) / 2) ≤ 1 + (1 + r) / 2 * (r * x ^ 2) := by
      have := rpow_one_add_le_one_add_mul_self hs hp1 hp2
      simpa [add_comm] using this
    -- symmetry in b: the two summands are a + |b| and a - |b|
    have hsym : (a + b) ^ (1 + r) + (a - b) ^ (1 + r) = (a + |b|) ^ (1 + r) + (a - |b|) ^ (1 + r) := by
      rcases abs_cases b with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, sub_neg_eq_add, ← sub_eq_add_neg]
        exact add_comm _ _
    have hm : a * (1 + x) = a + |b| := by rw [mul_add, mul_one, hx]
    have hm' : a * (1 - x) = a - |b| := by rw [mul_sub, mul_one, hx]
    have hkey := bb_scaled_bound hr0 hr1 ha hx0 hx1
    rw [hm, hm'] at hkey
    rw [hsq, Real.mul_rpow (by positivity) (by positivity), hA, hsym]
    calc a ^ (1 + r) * (1 + r * x ^ 2) ^ ((1 + r) / 2)
        ≤ a ^ (1 + r) * (1 + (1 + r) / 2 * (r * x ^ 2)) :=
          mul_le_mul_of_nonneg_left hBern (Real.rpow_nonneg ha _)
      _ = a ^ (1 + r) * (1 + (1 + r) * r / 2 * x ^ 2) := by ring
      _ ≤ ((a + |b|) ^ (1 + r) + (a - |b|) ^ (1 + r)) / 2 := hkey

theorem bb_two_point {r a b : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hb : |b| ≤ a) :
    Real.sqrt (a ^ 2 + r * b ^ 2) ≤ (((a + b) ^ (1 + r) + (a - b) ^ (1 + r)) / 2) ^ (1 + r)⁻¹ := by
  have hL : (0 : ℝ) ≤ a ^ 2 + r * b ^ 2 := by positivity
  have hne : (1 + r) ≠ 0 := by linarith
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hL _) (bb_two_point_pow hr0 hr1 ha hb)
    (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 1 + r))
  have e : ((a ^ 2 + r * b ^ 2) ^ ((1 + r) / 2)) ^ (1 + r)⁻¹ = Real.sqrt (a ^ 2 + r * b ^ 2) := by
    rw [← Real.rpow_mul hL, Real.sqrt_eq_rpow]
    congr 1
    field_simp
  rw [← e]
  exact h

end GwExponent.Algebra
