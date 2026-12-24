-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# PmCN: the constant `c(N)` of Eq. (cm)

Source: paper Sect. 2.2: `c(1) = 1`, `c(2) = 3`, `c(∞) = 5√21/3`. Extra facts used downstream: `1 ≤ c(N)² ≤ 175/3` for every
integer `N ≥ 1` (so `1 ≤ c(N) ≤ c(∞)`), and `c(2N)/c(N) → 1`.

Proof plan:
* values: `unfold cSq cN; norm_num` (`√9 = 3`: `Real.sqrt_eq_iff` or `show (9:ℝ) = 3^2; Real.sqrt_sq`).
* `cSq_pos`, `one_le_cSq`: with `x = N² ≥ 1` (cast), `3N⁶ cSq = 175x³ - 840x² + 1100x - 432`; `cSq ≥ 1` iff
  `172x³ - 840x² + 1100x - 432 ≥ 0`, which holds at `x = 1` (equality) and for `x ≥ 4` (case split `N = 1 ∨ 2 ≤ N`;
  `nlinarith` with `x ≥ 4`). Then `le_div_iff₀`.
* `cSq_le`: `175/3 - cSq N = (840x² - 1100x + 432)/(3x³) > 0` (discriminant `1100² - 4·840·432 < 0`; `nlinarith [sq_nonneg (x - 55/84)]`).
* `cInf_eq`: `cInf = √(175/3)`: `(5√21/3)² = 175/3`, `Real.sqrt_eq_iff_mul_self_eq` or `Real.sqrt_sq`.
* `cN_le_cInf`, `one_le_cN`: `Real.sqrt_le_sqrt`, `Real.one_le_sqrt`.
* `tendsto_cSq`: `cSq N = (5 - 4/x)(35 - 140/x + 108/x²)/3` with `x = N² → ∞`; `tendsto_natCast_atTop_atTop`,
  `Tendsto.inv_tendsto_atTop`, `Tendsto.mul`, `Tendsto.add`, `Tendsto.const_mul` (or `Filter.Tendsto.congr'` with the rewritten form).
* `tendsto_cN`: `(Real.continuous_sqrt.tendsto _).comp tendsto_cSq` and `cInf_eq`.
* `tendsto_cN_ratio`: `cN (2N) → cInf` (compose with `2N → ∞`: `tendsto_id.const_mul_atTop'`/`Filter.tendsto_atTop_mono`) and
  `cN N → cInf ≠ 0`; `Tendsto.div`, `div_self`.

Helper lemmas: `private` or prefix `pmCN_`.
-/

open Real Filter Topology

noncomputable section

namespace GwPaper.Pm

/-- Polynomial inequality behind `1 ≤ c(N)²`: `(5x-4)(35x²-140x+108) - 3x³ = (x-1)(512+708(x-4)+172(x-4)²) ≥ 0` for `x ≥ 4`. -/
private lemma pmCN_poly (x : ℝ) (hx : 4 ≤ x) : 3 * x ^ 3 ≤ (5 * x - 4) * (35 * x ^ 2 - 140 * x + 108) := by
  have h1 : 0 ≤ (x - 1) * (512 + 708 * (x - 4) + 172 * (x - 4) ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (x - 4)])
  nlinarith [h1]

theorem cSq_one : cSq 1 = 1 := by
  unfold cSq; norm_num

theorem cSq_two : cSq 2 = 9 := by
  unfold cSq; norm_num

theorem cN_one : cN 1 = 1 := by
  unfold cN; rw [cSq_one, Real.sqrt_one]

theorem cN_two : cN 2 = 3 := by
  unfold cN; rw [cSq_two, show (9:ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem one_le_cSq (N : ℕ) (hN : 1 ≤ N) : 1 ≤ cSq N := by
  rcases Nat.lt_or_ge N 2 with h | h
  · have h1 : N = 1 := by omega
    subst h1; norm_num [cSq]
  · have h2 : (2:ℝ) ≤ N := by exact_mod_cast h
    have hN0 : (0:ℝ) < N := by linarith
    have h6 : 0 < 3 * (N:ℝ) ^ 6 := by have := pow_pos hN0 6; linarith
    unfold cSq
    rw [le_div_iff₀ h6]
    have hx : (4:ℝ) ≤ (N:ℝ) ^ 2 := by nlinarith
    have key := pmCN_poly ((N:ℝ) ^ 2) hx
    nlinarith [key]

theorem cSq_pos (N : ℕ) (hN : 1 ≤ N) : 0 < cSq N := by
  linarith [one_le_cSq N hN]

theorem cSq_le (N : ℕ) (hN : 1 ≤ N) : cSq N ≤ 175 / 3 := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h6 : 0 < 3 * (N:ℝ) ^ 6 := by have := pow_pos hN0 6; linarith
  unfold cSq
  rw [div_le_iff₀ h6]
  nlinarith [sq_nonneg ((N:ℝ) ^ 2 - 55 / 84)]

theorem cInf_eq : cInf = √(175 / 3) := by
  unfold cInf
  rw [show (175 / 3 : ℝ) = (5 * √21 / 3) ^ 2 by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]; norm_num]
  rw [Real.sqrt_sq (by positivity)]

theorem one_le_cN (N : ℕ) (hN : 1 ≤ N) : 1 ≤ cN N := by
  unfold cN
  calc (1:ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ √(cSq N) := Real.sqrt_le_sqrt (one_le_cSq N hN)

theorem cN_le_cInf (N : ℕ) (hN : 1 ≤ N) : cN N ≤ cInf := by
  rw [cInf_eq]
  unfold cN
  exact Real.sqrt_le_sqrt (cSq_le N hN)

theorem tendsto_cSq : Tendsto cSq atTop (𝓝 (175 / 3)) := by
  have hi : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have a1 : Tendsto (fun y : ℝ => (5:ℝ) - 4 * y⁻¹) atTop (𝓝 ((5:ℝ) - 4 * 0)) :=
    tendsto_const_nhds.sub (hi.const_mul 4)
  have a2 : Tendsto (fun y : ℝ => (35:ℝ) - 140 * y⁻¹ + 108 * (y⁻¹) ^ 2) atTop
      (𝓝 ((35:ℝ) - 140 * 0 + 108 * 0 ^ 2)) :=
    (tendsto_const_nhds.sub (hi.const_mul 140)).add ((hi.pow 2).const_mul 108)
  have h := (a1.mul a2).div_const 3
  have hval : (175 / 3 : ℝ) = (5 - 4 * 0) * (35 - 140 * 0 + 108 * 0 ^ 2) / 3 := by norm_num
  rw [hval]
  have hsq : Tendsto (fun N : ℕ => (N:ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  refine Tendsto.congr' ?_ (Tendsto.comp h hsq)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp only [Function.comp]
  unfold cSq
  field_simp

theorem tendsto_cN : Tendsto cN atTop (𝓝 cInf) := by
  rw [cInf_eq]
  exact (Real.continuous_sqrt.tendsto _).comp tendsto_cSq

theorem tendsto_cN_ratio : Tendsto (fun N : ℕ => cN (2 * N) / cN N) atTop (𝓝 1) := by
  have hm : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have h2 : Tendsto (fun N : ℕ => cN (2 * N)) atTop (𝓝 cInf) := tendsto_cN.comp hm
  have hne : cInf ≠ 0 := by unfold cInf; positivity
  have h3 := h2.div tendsto_cN hne
  rw [div_self hne] at h3
  exact h3

end GwPaper.Pm
