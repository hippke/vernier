-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TaMidMoments

/-!
# Ta package `TaMidgrid`: the midpoint grid satisfies the moment hypotheses of `ta_sigmaE`

* `ta_moments_midgrid_core` (= `TaMain.ta_moments_midgrid`), `n ≥ 2`, `T > 0`, `t i = T * taTau n i`:
  `E t² = T²(n²-1)/(12n²) ≤ T²/12`;
  `E (t² - T²/12)² = T⁴ (1/180 - 1/(36n²) + 7/(240n⁴)) ≤ T⁴/180` (needs `20 n² ≥ 21`, false for `n = 1`);
  `E t⁶ = T⁶ (n²-1)(3n⁴-18n²+31)/(1344 n⁶) ≤ T⁶/448` (`(n²-1)(3n⁴-18n²+31) - 3n⁶ = -21n⁴ + 49n² - 31 < 0`);
  `E t (t² - T²/12) = T³ (E τ³ - E τ/12) = 0`, `E t³ (t² - T²/12) = T⁵ (E τ⁵ - E τ³/12) = 0`.
Checked for n = 1..5 and symbolically.

## Proof plan
`intro t`; the `let` unfolds to `t i = T * taTau n i` (`show` / `simp only []`; `taTau` is the same expression,
`rfl`). For each conjunct rewrite the summand as a combination of `(1/n) τ^p` (`Finset.sum_congr rfl` + `ring`),
split with `Finset.sum_add_distrib`, `← Finset.mul_sum`, and substitute `ta_mid_m1 .. ta_mid_m6` (with `1 ≤ n`).
Then the remaining inequalities in `N = (n:ℝ)` with `N ≥ 2`:
* `T²(N²-1)/(12N²) ≤ T²/12`: `div_le_div_iff`/`field_simp`, `nlinarith [sq_nonneg T]`.
* fourth: `T⁴ (m4 - m2/6 + 1/144) ≤ T⁴/180` ⇔ `7/(240N⁴) ≤ 1/(36N²)` ⇔ `252 ≤ 240 N²`; `rw [div_le_div_iff]`,
  `nlinarith [pow_pos hT 4]`.
* sixth: `(N²-1)(3N⁴-18N²+31) ≤ 3N⁶` ⇔ `0 ≤ 21N⁴ - 49N² + 31 = 21(N² - 7/6)² + 31 - 49²/84` (positive);
  `nlinarith [sq_nonneg (N^2 - 7/6)]`.
* odd: `ring_nf` after substitution gives `0`.
-/

open Finset

namespace GwPaper.Ct

theorem ta_moments_midgrid_core (n : ℕ) (hn : 2 ≤ n) (T : ℝ) (hT : 0 < T) :
    let t : ℕ → ℝ := fun i => T * (((i : ℝ) + 1 / 2) / n - 1 / 2)
    (∑ i ∈ range n, (1 / (n : ℝ)) * t i ^ 2 ≤ T ^ 2 / 12) ∧
    (∑ i ∈ range n, (1 / (n : ℝ)) * (t i ^ 2 - T ^ 2 / 12) ^ 2 ≤ T ^ 4 / 180) ∧
    (∑ i ∈ range n, (1 / (n : ℝ)) * t i ^ 6 ≤ T ^ 6 / 448) ∧
    (∑ i ∈ range n, (1 / (n : ℝ)) * t i * (t i ^ 2 - T ^ 2 / 12) = 0) ∧
    (∑ i ∈ range n, (1 / (n : ℝ)) * t i ^ 3 * (t i ^ 2 - T ^ 2 / 12) = 0) := by
  intro t
  have ht : ∀ i, t i = T * taTau n i := fun i => rfl
  have hn1 : 1 ≤ n := by omega
  have hN : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN0 : (n : ℝ) ≠ 0 := by linarith
  have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
  have hT4 : 0 ≤ T ^ 4 := by positivity
  have hT6 : 0 ≤ T ^ 6 := by positivity
  have hsum1 : ∑ i ∈ range n, (1 / (n : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  simp only [ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- second moment
    have e : ∀ i, (1 / (n : ℝ)) * (T * taTau n i) ^ 2
        = T ^ 2 * ((1 / (n : ℝ)) * taTau n i ^ 2) := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.mul_sum, ta_mid_m2 n hn1]
    have h1 : ((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hT2]
  · -- fourth central moment
    have e : ∀ i, (1 / (n : ℝ)) * ((T * taTau n i) ^ 2 - T ^ 2 / 12) ^ 2
        = T ^ 4 * ((1 / (n : ℝ)) * taTau n i ^ 4)
          - T ^ 4 / 6 * ((1 / (n : ℝ)) * taTau n i ^ 2) + T ^ 4 / 144 * (1 / (n : ℝ)) :=
      fun i => by ring
    have a1 : ∑ i ∈ range n, T ^ 4 * ((1 / (n : ℝ)) * taTau n i ^ 4)
        = T ^ 4 * ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 4 := (Finset.mul_sum _ _ _).symm
    have a2 : ∑ i ∈ range n, T ^ 4 / 6 * ((1 / (n : ℝ)) * taTau n i ^ 2)
        = T ^ 4 / 6 * ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 2 := (Finset.mul_sum _ _ _).symm
    have a3 : ∑ i ∈ range n, T ^ 4 / 144 * (1 / (n : ℝ)) = T ^ 4 / 144 * ∑ i ∈ range n, (1 / (n : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      a1, a2, a3, ta_mid_m4 n hn1, ta_mid_m2 n hn1, hsum1]
    have hm4 : ((n : ℝ) ^ 2 - 1) * (3 * (n : ℝ) ^ 2 - 7) / (240 * (n : ℝ) ^ 4)
        - 1 / 6 * (((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2)) + 1 / 144
        = 1 / 180 - 1 / (36 * (n : ℝ) ^ 2) + 7 / (240 * (n : ℝ) ^ 4) := by
      field_simp
      ring
    have hN2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h7 : 7 / (240 * (n : ℝ) ^ 4) ≤ 1 / (36 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hN2 (sq_nonneg (n : ℝ))]
    have hfac : T ^ 4 * (((n : ℝ) ^ 2 - 1) * (3 * (n : ℝ) ^ 2 - 7) / (240 * (n : ℝ) ^ 4))
        - T ^ 4 / 6 * (((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2)) + T ^ 4 / 144 * 1
        = T ^ 4 * (((n : ℝ) ^ 2 - 1) * (3 * (n : ℝ) ^ 2 - 7) / (240 * (n : ℝ) ^ 4)
          - 1 / 6 * (((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2)) + 1 / 144) := by
      ring
    rw [hfac, hm4]
    nlinarith [mul_le_mul_of_nonneg_left h7 hT4]
  · -- sixth moment
    have e : ∀ i, (1 / (n : ℝ)) * (T * taTau n i) ^ 6 = T ^ 6 * ((1 / (n : ℝ)) * taTau n i ^ 6) :=
      fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.mul_sum, ta_mid_m6 n hn1]
    have h6 : ((n : ℝ) ^ 2 - 1) * (3 * (n : ℝ) ^ 4 - 18 * (n : ℝ) ^ 2 + 31) / (1344 * (n : ℝ) ^ 6)
        ≤ 1 / 448 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 7 / 6)]
    nlinarith [mul_le_mul_of_nonneg_left h6 hT6]
  · -- odd: first moment times the centred second moment
    have e : ∀ i, (1 / (n : ℝ)) * (T * taTau n i) * ((T * taTau n i) ^ 2 - T ^ 2 / 12)
        = T ^ 3 * ((1 / (n : ℝ)) * taTau n i ^ 3) - T ^ 3 / 12 * ((1 / (n : ℝ)) * taTau n i) :=
      fun i => by ring
    have a1 : ∑ i ∈ range n, T ^ 3 * ((1 / (n : ℝ)) * taTau n i ^ 3)
        = T ^ 3 * ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 3 := (Finset.mul_sum _ _ _).symm
    have a2 : ∑ i ∈ range n, T ^ 3 / 12 * ((1 / (n : ℝ)) * taTau n i)
        = T ^ 3 / 12 * ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i := (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, a1, a2, ta_mid_m3 n hn1,
      ta_mid_m1 n hn1]
    ring
  · -- odd: cubic times the centred second moment
    have e : ∀ i, (1 / (n : ℝ)) * (T * taTau n i) ^ 3 * ((T * taTau n i) ^ 2 - T ^ 2 / 12)
        = T ^ 5 * ((1 / (n : ℝ)) * taTau n i ^ 5) - T ^ 5 / 12 * ((1 / (n : ℝ)) * taTau n i ^ 3) :=
      fun i => by ring
    have a1 : ∑ i ∈ range n, T ^ 5 * ((1 / (n : ℝ)) * taTau n i ^ 5)
        = T ^ 5 * ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 5 := (Finset.mul_sum _ _ _).symm
    have a2 : ∑ i ∈ range n, T ^ 5 / 12 * ((1 / (n : ℝ)) * taTau n i ^ 3)
        = T ^ 5 / 12 * ∑ i ∈ range n, (1 / (n : ℝ)) * taTau n i ^ 3 := (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, a1, a2, ta_mid_m5 n hn1,
      ta_mid_m3 n hn1]
    ring

end GwPaper.Ct
