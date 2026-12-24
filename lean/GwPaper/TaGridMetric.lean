-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TaMidMoments

/-!
# Ta package `TaGridMetric`: discrete vs continuous phase metric on one segment (extra statement)

The certificate's mismatch `μ` uses the planner's CONTINUOUS-time phase metric, while the statistic sees discrete
samples (`ta_ms_cubic` is exact for the samples). The continuous metric does NOT dominate the discrete one: for the
uniform midpoint grid of `n` samples the largest generalised eigenvalue is `≈ 1 + 0.916/n²` (2.09 at n = 2, 1.20 at
n = 3, 1.0157 at n = 8). This file proves the explicit factor `1 + 2/n²`
for `n ≥ 3`, for ANY cubic phase on the segment (the per-segment basis `τ, τ², τ³` spans every cubic modulo
constants, whatever the reference time; the continuous variance of `d0 τ + d1 τ² + d2 τ³`, `τ ~ U[-1/2,1/2]`, is
`d0²/12 + d1²/180 + d2²/448 + d0 d2/40`). Averaging over segments keeps the factor, so a certificate whose
amplification `amp` is at least `1 + 2/n_min²` covers the discrete samples (Tf's `hgen`).

* `ta_grid_metric`: `Var_disc(q) ≤ (1 + 2/n²) · Var_cont(q)`.
Exact check (sympy).

## Proof plan
1. With `E τ^p` from `ta_mid_m1..m6` (and `Σ 1/n = 1`): `Var_disc = E q² - (E q)²`
   (`Σ (1/n)(q - Q)² = Σ (1/n) q² - Q²` with `Q = Σ (1/n) q`, `Finset.sum_congr` + `ring`, `Finset.sum_const`,
   `card_range`), and `E q² = d0² m2 + d1² m4 + d2² m6 + 2 d0 d1 m3 + 2 d0 d2 m4 + 2 d1 d2 m5`, `E q = d0 m1 + d1 m2 + d2 m3`
   (expand `q²` with `ring`, distribute the sum). With odd moments `0`:
   `Var_disc = d0² m2 + d1² (m4 - m2²) + d2² m6 + 2 d0 d2 m4`.
2. With `N = n ≥ 3`, `f = 1 + 2/N²`, the difference `f·Var_cont - Var_disc` equals
   `d1² D + A d0² + 2 B d0 d2 + C d2²` with `D = (7N²-4)/(180N⁴)`, `A = 1/(4N²)`, `B = f/80 - m4`,
   `C = (27N⁴-49N²+31)/(1344N⁶)`, and `A C - B² = (233N⁴ - 2107N² + 1982)/(403200 N⁸)` (all sympy-checked).
3. `D ≥ 0`, `A > 0`, `AC - B² ≥ 0` for `N ≥ 3` (`233·81 - 2107·9 + 1982 = 1892 > 0` and the quartic increases for
   `N² ≥ 4.6`: write `233N⁴ - 2107N² + 1982 = 233 (N² - 9)² + (4194 - 2107 + ...)`; or `nlinarith` with `N² ≥ 9`).
   Then `A x² + 2Bxy + C y² ≥ 0` from `A (A x² + 2Bxy + Cy²) = (A x + B y)² + (AC - B²) y²`
   (`nlinarith [sq_nonneg (A*x + B*y), mul_nonneg hdet (sq_nonneg y)]`).
Suggested: clear denominators by multiplying with `N⁸` first (`field_simp`), then `nlinarith`/`positivity`.
-/

open Finset

namespace GwPaper.Ct

/-- Polynomial core: the PSD inequality in `t = 1/n²`, `0 < t ≤ 1/9`. -/
private theorem tagm_poly (t d0 d1 d2 : ℝ) (ht : 0 < t) (ht9 : t ≤ 1 / 9) :
    (d0 ^ 2 * ((1 - t) / 12) + d1 ^ 2 * ((1 - t) * (3 - 7 * t) / 240 - ((1 - t) / 12) ^ 2)
        + d2 ^ 2 * ((1 - t) * (3 - 18 * t + 31 * t ^ 2) / 1344)
        + 2 * d0 * d2 * ((1 - t) * (3 - 7 * t) / 240)) ≤
      (1 + 2 * t) * (d0 ^ 2 / 12 + d1 ^ 2 / 180 + d2 ^ 2 / 448 + d0 * d2 / 40) := by
  set A : ℝ := t / 4 with hA
  set B : ℝ := t * (16 - 7 * t) / 240 with hB
  set C : ℝ := t * (27 - 49 * t + 31 * t ^ 2) / 1344 with hC
  set D : ℝ := t * (7 - 4 * t) / 180 with hD
  have hApos : 0 < A := by rw [hA]; positivity
  have hDnn : 0 ≤ D := by
    rw [hD]; have : 0 ≤ 7 - 4 * t := by linarith
    positivity
  have hdet : 0 ≤ A * C - B ^ 2 := by
    rw [hA, hB, hC]
    have h1 : 0 ≤ t ^ 2 := sq_nonneg t
    have h2 : 0 ≤ t ^ 2 * (1 / 9 - t) := mul_nonneg h1 (by linarith)
    have h3 : 0 ≤ t ^ 3 * (1 / 9 - t) := mul_nonneg (pow_nonneg ht.le 3) (by linarith)
    nlinarith [h1, h2, h3, mul_nonneg h1 (sub_nonneg.2 ht9), mul_pos ht ht]
  have key : (1 + 2 * t) * (d0 ^ 2 / 12 + d1 ^ 2 / 180 + d2 ^ 2 / 448 + d0 * d2 / 40) -
      (d0 ^ 2 * ((1 - t) / 12) + d1 ^ 2 * ((1 - t) * (3 - 7 * t) / 240 - ((1 - t) / 12) ^ 2)
        + d2 ^ 2 * ((1 - t) * (3 - 18 * t + 31 * t ^ 2) / 1344)
        + 2 * d0 * d2 * ((1 - t) * (3 - 7 * t) / 240)) =
      d1 ^ 2 * D + (A * d0 ^ 2 + 2 * B * d0 * d2 + C * d2 ^ 2) := by
    rw [hA, hB, hC, hD]; ring
  have hq : 0 ≤ A * d0 ^ 2 + 2 * B * d0 * d2 + C * d2 ^ 2 := by
    have : 0 ≤ A * (A * d0 ^ 2 + 2 * B * d0 * d2 + C * d2 ^ 2) := by
      nlinarith [sq_nonneg (A * d0 + B * d2), mul_nonneg hdet (sq_nonneg d2)]
    exact nonneg_of_mul_nonneg_right (by linarith) hApos |>.trans_eq' rfl
  have := mul_nonneg (sq_nonneg d1) hDnn
  linarith

theorem ta_grid_metric (n : ℕ) (hn : 3 ≤ n) (d0 d1 d2 : ℝ) :
    let q : ℕ → ℝ := fun i => d0 * taTau n i + d1 * taTau n i ^ 2 + d2 * taTau n i ^ 3
    ∑ i ∈ range n, (1 / (n : ℝ)) * (q i - ∑ j ∈ range n, (1 / (n : ℝ)) * q j) ^ 2 ≤
      (1 + 2 / (n : ℝ) ^ 2) * (d0 ^ 2 / 12 + d1 ^ 2 / 180 + d2 ^ 2 / 448 + d0 * d2 / 40) := by
  intro q
  have hn1 : 1 ≤ n := by omega
  have hN0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have m1 := ta_mid_m1 n hn1
  have m2 := ta_mid_m2 n hn1
  have m3 := ta_mid_m3 n hn1
  have m4 := ta_mid_m4 n hn1
  have m5 := ta_mid_m5 n hn1
  have m6 := ta_mid_m6 n hn1
  have m0 : ∑ i ∈ range n, (1 / (n : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  -- t = 1/n²
  set t : ℝ := 1 / (n : ℝ) ^ 2 with ht
  have htpos : 0 < t := by rw [ht]; positivity
  have ht9 : t ≤ 1 / 9 := by
    rw [ht, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have e2 : ((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2) = (1 - t) / 12 := by
    rw [ht]; field_simp
  have e4 : ((n : ℝ) ^ 2 - 1) * (3 * (n : ℝ) ^ 2 - 7) / (240 * (n : ℝ) ^ 4) =
      (1 - t) * (3 - 7 * t) / 240 := by
    rw [ht]; field_simp
  have e6 : ((n : ℝ) ^ 2 - 1) * (3 * (n : ℝ) ^ 4 - 18 * (n : ℝ) ^ 2 + 31) / (1344 * (n : ℝ) ^ 6) =
      (1 - t) * (3 - 18 * t + 31 * t ^ 2) / 1344 := by
    rw [ht]; field_simp
  rw [e2] at m2
  rw [e4] at m4
  rw [e6] at m6
  have f2 : 2 / (n : ℝ) ^ 2 = 2 * t := by rw [ht]; ring
  rw [f2]
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℝ, ∀ k i, g k i = (1 / (n : ℝ)) * taTau n i ^ k :=
    ⟨fun k i => (1 / (n : ℝ)) * taTau n i ^ k, fun _ _ => rfl⟩
  have g0 : ∑ i ∈ range n, g 0 i = 1 := by simp only [hg, pow_zero, mul_one]; exact m0
  have g1 : ∑ i ∈ range n, g 1 i = 0 := by simp only [hg, pow_one]; exact m1
  have g2 : ∑ i ∈ range n, g 2 i = (1 - t) / 12 := by simp only [hg]; exact m2
  have g3 : ∑ i ∈ range n, g 3 i = 0 := by simp only [hg]; exact m3
  have g4 : ∑ i ∈ range n, g 4 i = (1 - t) * (3 - 7 * t) / 240 := by simp only [hg]; exact m4
  have g5 : ∑ i ∈ range n, g 5 i = 0 := by simp only [hg]; exact m5
  have g6 : ∑ i ∈ range n, g 6 i = (1 - t) * (3 - 18 * t + 31 * t ^ 2) / 1344 := by
    simp only [hg]; exact m6
  have hQ : ∑ j ∈ range n, (1 / (n : ℝ)) * q j = d1 * ((1 - t) / 12) := by
    have : ∀ j ∈ range n, (1 / (n : ℝ)) * q j =
        d0 * g 1 j + d1 * g 2 j + d2 * g 3 j := fun j _ => by simp only [q, hg]; ring
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [g1, g2, g3]; ring
  rw [hQ]
  set Q : ℝ := d1 * ((1 - t) / 12) with hQdef
  have hexp : ∀ i ∈ range n, (1 / (n : ℝ)) * (q i - Q) ^ 2 =
      Q ^ 2 * g 0 i + (-2 * Q * d0) * g 1 i
        + (d0 ^ 2 - 2 * Q * d1) * g 2 i
        + (2 * d0 * d1 - 2 * Q * d2) * g 3 i
        + (d1 ^ 2 + 2 * d0 * d2) * g 4 i
        + (2 * d1 * d2) * g 5 i
        + d2 ^ 2 * g 6 i := fun i _ => by simp only [q, hg]; ring
  rw [Finset.sum_congr rfl hexp]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [g0, g1, g2, g3, g4, g5, g6, hQdef]
  have := tagm_poly t d0 d1 d2 htpos ht9
  nlinarith [this]

end GwPaper.Ct
